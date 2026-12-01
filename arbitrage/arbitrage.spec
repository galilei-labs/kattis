(** * Arbitrage? *)

(** ** Description *)

(** Decide whether a cycle of currency exchanges can increase the starting
    amount, using the given exact exchange rates.

    [@kattis arbitrage]
    - Difficulty: 3.2
    - CPU time limit: 3 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Currency count: $1 \le C \le 200$; at most $C(C-1)$ exchange rates.
    - Each rate exchanges $1 \le A_i, B_i \le 100$ units of each of two distinct
      currencies. *)

(** ** Examples *)

(** - Input convention: Each case starts with a currency count $C$, followed by $C$ distinct currency names. Next comes an exchange-rate count $R$, followed by $R$ lines of the form [source destination A:B]. Each line means that paying $A$ units of [source] gives $B$ units of [destination]. A currency count of $0$ ends the input.
    - Output convention: Arbitrage if a profitable exchange cycle exists; Ok otherwise. *)
(* Input:
2
CZK EUR
2
CZK EUR 25:1
EUR CZK 1:25
2
GBP USD
2
USD GBP 8:5
GBP USD 5:9
3
BON DEM CZK
3
DEM BON 1:6
BON CZK 1:5
DEM CZK 1:20
3
CZK EUR GBP
3
CZK EUR 24:1
EUR GBP 5:4
GBP CZK 1:30
3
CZK USD GBP
4
CZK USD 28:1
CZK GBP 31:1
GBP CZK 1:31
USD GBP 1:1
0
Output:
Ok
Arbitrage
Ok
Ok
Arbitrage
*)

(** ** [@hide] Environment *)

(* @function        arbitrage
   @signature       uint -> array (exchange uint) -> bool
   @math_signature  N -> list (exchange N) -> bool
   @summary         One test case of "Arbitrage?": [currency_count]
                    currencies and a list of exchange records. Each exchange
                    pays [exchange_paid] units of [exchange_source] and receives
                    [exchange_received] units of [exchange_destination]. The answer is [true]
                    ("Arbitrage") exactly when some sequence of exchanges,
                    starting and ending in the same currency, turns a positive
                    amount into a strictly larger one, amounts computed exactly
                    over the rationals; [false] ("Ok") otherwise.
*)

From Stdlib Require Import ZArith NArith QArith List Uint63
  PArray.
From StdGalilei Require Import repr.
Import ListNotations.
Open Scope N_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** An exchange trades [exchange_paid] units of [exchange_source] for
    [exchange_received] units of [exchange_destination]. Fields use [uint]
    on the machine side and [N] on the mathematical side. *)
Record exchange (A : Type) := Exchange {
  exchange_source : A;
  exchange_destination : A;
  exchange_paid : A;
  exchange_received : A;
}.

(** [@hide] Constructor and projection argument declarations. *)
Arguments Exchange {A}.
Arguments exchange_source {A}.
Arguments exchange_destination {A}.
Arguments exchange_paid {A}.
Arguments exchange_received {A}.

(** [@hide] Machine exchanges represent each mathematical field. *)
Instance repr_exchange : Repr (exchange uint) (exchange N) :=
  fun rate_int rate =>
    repr (exchange_source rate_int) (exchange_source rate) /\
    repr (exchange_destination rate_int) (exchange_destination rate) /\
    repr (exchange_paid rate_int) (exchange_paid rate) /\
    repr (exchange_received rate_int) (exchange_received rate).

(** The exchange at zero-based index [k], or an all-zero exchange if absent.
    A profitable route must use only valid indices. *)
Definition exchange_at (rates : list (exchange N)) (k : N) :=
  nth (N.to_nat k) rates (Exchange 0 0 0 0).

(** The route follows the directions of the chosen exchanges. *)
Fixpoint leads (rates : list (exchange N)) (start finish : N) (route : list N) : Prop :=
  match route with
  | [] => start = finish
  | k :: rest =>
      let rate := exchange_at rates k in
      exchange_source rate = start /\ leads rates (exchange_destination rate) finish rest
  end.

(** A rate [A:B] multiplies an amount by [B/A]. *)
Fixpoint amount_after (rates : list (exchange N)) (route : list N) (amount : Q) : Q :=
  match route with
  | [] => amount
  | k :: rest =>
      let rate := exchange_at rates k in
      amount_after rates rest
        (amount * (inject_Z (Z.of_N (exchange_received rate)) /
          inject_Z (Z.of_N (exchange_paid rate))))%Q
  end.

(** [@inside arbitrage_correct] Bounds on currencies and exchange rates. *)
Record valid_input (currency_count : N) (rates : list (exchange N)) : Prop := {
  vi_c : 1 <= currency_count <= 200;
  vi_r : len rates <= currency_count * (currency_count - 1);
  vi_rates : Forall (fun rate =>
    exchange_source rate < currency_count /\ exchange_destination rate < currency_count /\
    exchange_source rate <> exchange_destination rate /\
    (1 <= exchange_paid rate <= 100) /\ (1 <= exchange_received rate <= 100)) rates;
}.

(** ** Correctness *)

(** A nonempty cycle of available exchanges grows a positive amount. *)
Definition profitable (rates : list (exchange N)) : Prop :=
  exists currency route (amount : Q),
    route <> [] /\ Forall (fun k => k < len rates) route /\
    leads rates currency currency route /\
    (0 < amount)%Q /\ (amount < amount_after rates route amount)%Q.

(** [@requirement] The output says whether a profitable exchange cycle exists. *)
Definition arbitrage_spec (currency_count : N)
  (rates : list (exchange N))
  (output : bool) : Prop :=
  output = true <-> profitable rates.

(** ** Interface *)

(** Decide whether a cycle of currency exchanges can increase the starting amount, using the
    given exact exchange rates.
    Currencies are numbered from zero in the order their names appear in the
    input. Each record in [rates] is one exchange-rate line. A rate [A:B]
    pays [A] units of the source currency and receives [B] units of the
    destination currency.
    - Input [currency_count]: Number of currencies.
    - Input [rates]: Exchange records in input order.
    - Output [output]: The output is [true] exactly when a cycle of exchanges strictly increases the initial amount of a currency. *)
Program arbitrage : uint -> array (exchange uint) -> bool.

(** [@example arbitrage]
    - Sample: 1
    - Case: 1
    - Input [currency_count]: 2
    - Input [rates]: [Exchange 0 1 25 1; Exchange 1 0 1 25]%N
    - Output [output]: false
*)

(** [@example arbitrage]
    - Sample: 1
    - Case: 2
    - Input [currency_count]: 2
    - Input [rates]: [Exchange 1 0 8 5; Exchange 0 1 5 9]%N
    - Output [output]: true
*)

(** [@example arbitrage]
    - Sample: 1
    - Case: 3
    - Input [currency_count]: 3
    - Input [rates]: [Exchange 1 0 1 6; Exchange 0 2 1 5; Exchange 1 2 1 20]%N
    - Output [output]: false
*)

(** [@example arbitrage]
    - Sample: 1
    - Case: 4
    - Input [currency_count]: 3
    - Input [rates]: [Exchange 0 1 24 1; Exchange 1 2 5 4; Exchange 2 0 1 30]%N
    - Output [output]: false
*)

(** [@example arbitrage]
    - Sample: 1
    - Case: 5
    - Input [currency_count]: 3
    - Input [rates]: [Exchange 0 1 28 1; Exchange 0 2 31 1; Exchange 2 0 1 31; Exchange 1 2 1 1]%N
    - Output [output]: true
*)

(** ** Bridge *)

(** [@requirement arbitrage_spec] [@fold full
    correctness statement] On valid represented inputs,
    the program returns a represented output satisfying
    [arbitrage_spec]. *)
Specification arbitrage_correct :
  forall (currency_count : N) (rates : list (exchange N))
         (currency_count_int : uint) (rates_arr : array (exchange uint)),
  valid_input currency_count rates ->
  repr currency_count_int currency_count -> repr rates_arr rates ->
  exists output : bool,
    repr (arbitrage currency_count_int rates_arr) output /\
    arbitrage_spec currency_count rates output.

(** [@hide] The kernel primitives (int, array, float,
    string) and their axioms. *)
Allowed Primitive Axioms.

(** [@hide] The four classical axioms Stdlib's reals
    rest on: the specification is not over R, but an
    accepted implementation proves through Stdlib's
    reals (decision of 2026-10-23). *)
Allowed Axioms ClassicalDedekindReals.sig_forall_dec
  ClassicalDedekindReals.sig_not_dec Classical_Prop.classic
  FunctionalExtensionality.functional_extensionality_dep.
