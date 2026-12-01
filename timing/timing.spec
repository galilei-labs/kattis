(** * Timing *)

(** ** Description *)

(** Enemy troops are stationed at forts connected by directed links. During
    each time step, every link transfers its specified fraction of the
    source fort's troop strength to the target. All transfers use the
    strengths at the beginning of the step and occur simultaneously;
    strength not sent away remains at its fort.

    After the given number of steps, choose a fort to attack. Its defenders
    include its own troops and reinforcements from every other fort directly
    linked to it in either direction. Each neighboring fort contributes once.
    Return the smallest combined defending strength over all possible targets.
    Strengths are real-valued indicators, not integer troop counts.

    [@kattis timing]
    - Difficulty: 3.5
    - CPU time limit: 2 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Vertex count: $1 \le n \le 100$; at most $(n-1)^2$ links; time steps: $0 \le t \le 5 \times 10^{3}$.
    - Initial quantities: $0 \le u_i \le 10^{3}$; each transfer fraction satisfies $0 < p_i \le 1$.
    - Outgoing transfers from a vertex total at most its available quantity. *)

(** ** Examples *)

(** - Input convention: Case count; each case gives graph size and step count, initial quantities and fractional transfer edges.
    - Output convention: The minimum final neighborhood sum, with absolute or relative error below $10^{-6}$. *)
(* Input:
3
4 3 1
100 200 10 305
0 1 0.25
1 2 0.1
2 0 0.75
4 3 1
100 200 10 312
0 1 0.25
1 2 0.1
2 0 0.75
4 4 5
100 200 300 400
0 1 0.2
1 2 0.2
2 3 0.3
3 0 0.2
Output:
305.000000000
310.000000000
659.879000000
*)

(** ** [@hide] Environment *)

(* @function        timing
   @signature       uint -> array float -> array (link uint float) -> float
   @math_signature  N -> list R -> list (link N R) -> R
   @summary         [timing attack_time initial_strengths links] takes the
                    initial strengths of the forts and their directed links.
                    Each link names a source, target, and transfer fraction.
                    It transfers that fraction of the source's strength at the start of each
                    time unit to the target. After [attack_time] time units an attack
                    on a fort faces its own strength plus that of every
                    other fort joined to it by a link, in either direction;
                    the result is the lowest such value over the forts, with
                    an absolute or relative error less than $10^{-6}$.
*)
From Stdlib Require Import ZArith NArith List Uint63 PArray
  Floats Reals.
From StdGalilei Require Import repr.
Import ListNotations.
Open Scope bool_scope.
Open Scope N_scope.

(* Each link line "s t p" supplies one directed link record.
   A strength or fraction is the real value represented by its float. *)

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The entry at zero-based index [k] in [l], or zero beyond the end. *)
Definition get_R (l : list R ) (k : N) : R := nth (N.to_nat
  k) l 0%R.
(** The entry at zero-based index [k] in [l], or zero beyond the end. *)
Definition get_N (l : list N ) (k : N) : N := nth (N.to_nat
  k) l 0.

(** The sum of [term] over zero-based indices below [count]. *)
Fixpoint sum_below (term : N -> R) (count : nat) : R :=
  match count with
  | O => 0%R
  | S count' =>
    (sum_below term count' + term (N.of_nat count'))%R
  end.

(** A directed link transfers its fraction of the source fort's strength
    at the start of each step to the target. *)
Record link (A B : Type) := Link {
  link_source : A;
  link_target : A;
  link_fraction : B;
}.

(** [@hide] Constructor and projection argument declarations. *)
Arguments Link {A B}.
Arguments link_source {A B}.
Arguments link_target {A B}.
Arguments link_fraction {A B}.

(** [@hide] Machine links represent each mathematical field. *)
Instance repr_link : Repr (link uint float) (link N R) :=
  fun row_int row =>
    repr (link_source row_int) (link_source row) /\
    repr (link_target row_int) (link_target row) /\
    repr (link_fraction row_int) (link_fraction row).

(** The link at zero-based index [j], or an all-zero link if absent. Transfer
    sums range only over the indices of the supplied links. *)
Definition link_at (links : list (link N R)) (j : N) :=
  nth (N.to_nat j) links (Link 0%N 0%N 0%R).

(** One simultaneous transfer step: add incoming transfers and subtract
    outgoing transfers, all computed from the current strengths. *)
Definition step
  (links : list (link N R))
  (current : N -> R) (fort : N) : R :=
  (current fort
    + sum_below (fun j =>
      if link_target (link_at links j) =? fort
      then link_fraction (link_at links j) * current (link_source (link_at links j))
      else 0)
      (List.length links)
    - sum_below (fun j =>
      if link_source (link_at links j) =? fort
      then link_fraction (link_at links j) * current fort
      else 0)
      (List.length links))%R.

(** The strength of each fort after the given number of time steps. *)
Fixpoint strength
  (initial_strengths : list R)
  (links : list (link N R))
  (time : nat) : N -> R :=
  match time with
  | O => get_R initial_strengths
  | S time => step links
                  (strength initial_strengths links time)
  end.

(** Whether two distinct forts are joined by a link in either direction. *)
Definition joined
  (links : list (link N R)) (fort other : N) : bool :=
  negb (fort =? other) &&
  existsb (fun j =>
    (link_source (link_at links j) =? fort) && (link_target (link_at links j) =? other)
    || (link_source (link_at links j) =? other) && (link_target (link_at links j) =? fort))
    (map N.of_nat (seq 0 (List.length links))).

(** The defending strength at a fort: its own strength plus that of each
    directly linked neighbor, counted once. *)
Definition faced
  (initial_strengths : list R)
  (links : list (link N R))
  (time : nat) (fort : N) : R :=
  (strength initial_strengths links time fort
    + sum_below (fun other =>
      if joined links fort other
      then strength initial_strengths links time other
      else 0)
      (List.length initial_strengths))%R.

(** The total fraction a fort sends to other forts in one time step. *)
Definition outflow
  (links : list (link N R))
  (fort : N) : R :=
  sum_below (fun j =>
    if (link_source (link_at links j) =? fort) && negb (link_target (link_at links j) =? fort)
    then link_fraction (link_at links j) else 0%R)
    (List.length links).

(** [@inside timing_correct] Bounds on strengths, transfers, and time.
    The outflow bound allows $10^{-9}$ of slack because rounding the input
    fractions to binary64 can make their represented sum exceed $1$. For
    example, the binary64 values for $0.2$ and $0.8$, interpreted as exact
    reals, sum to slightly more than $1$. *)
Record valid_input (attack_time : N) (initial_strengths : list R) (links : list (link N R)) : Prop := {
  vi_N : 1 <= len initial_strengths <= 100;
  vi_l : len links <= (len initial_strengths - 1) ^ 2;
  vi_t : attack_time <= 5000;
  vi_u : Forall (fun units => 0 <= units <= 1000)%R initial_strengths;
  vi_links : Forall (fun row =>
    link_source row < len initial_strengths /\ link_target row < len initial_strengths /\
    (0 < link_fraction row <= 1)%R) links;
  vi_outflow : forall fort, fort < len initial_strengths -> (outflow links fort <= 1 + / 1000000000)%R;
}.

(** ** Correctness *)

(** [@requirement]
    The output approximates the smallest defending strength faced at any fort
    after the specified troop-transfer steps, counting the target and each
    directly linked neighboring fort once, regardless of link direction,
    within the specified absolute or relative tolerance. *)
Definition timing_spec
  (attack_time : N) (initial_strengths : list R )
  (links : list (link N R))
  (output : R) : Prop :=
  exists fort,
    let weakest := faced initial_strengths links (N.to_nat attack_time) fort in
    fort < len initial_strengths /\
    (forall other, other < len initial_strengths ->
        (weakest <= faced initial_strengths links (N.to_nat attack_time) other)%R) /\
    (Rabs (output - weakest) < / 1000000 \/
     Rabs (output - weakest) < / 1000000 * Rabs weakest)%R.

(** ** Interface *)

(** Find the weakest fort to attack after the scheduled troop transfers,
    counting defenders at the target and all its directly linked neighbors,
    regardless of link direction.
    - Input [attack_time]: Number of simultaneous troop-transfer steps before the attack.
    - Input [initial_strengths]: Initial troop-strength indicator at each fort.
    - Input [links]: Directed records with source, target, and fraction fields. Each step
      transfers that fraction of the source fort's strength at the start of
      the step to the target.
    - Output [output]: Approximation of the minimum combined defending strength, within the specified absolute or relative tolerance. *)
Program timing : uint -> array float -> array (link uint float) -> float.

(** [@example timing]
    - Sample: 1
    - Case: 1
    - Input [attack_time]: 1
    - Input [initial_strengths]: [100; 200; 10; 305]%R
    - Input [links]: [Link 0%N 1%N (fval 0.25%float); Link 1%N 2%N (fval 0.1%float); Link 2%N 0%N (fval 0.75%float)]
    - Output [output]: 305%R
*)

(** [@example timing]
    - Sample: 1
    - Case: 2
    - Input [attack_time]: 1
    - Input [initial_strengths]: [100; 200; 10; 312]%R
    - Input [links]: [Link 0%N 1%N (fval 0.25%float); Link 1%N 2%N (fval 0.1%float); Link 2%N 0%N (fval 0.75%float)]
    - Output [output]: 310%R
*)

(** [@example timing]
    - Sample: 1
    - Case: 3
    - Input [attack_time]: 5
    - Input [initial_strengths]: [100; 200; 300; 400]%R
    - Input [links]: [Link 0%N 1%N (fval 0.2%float); Link 1%N 2%N (fval 0.2%float); Link 2%N 3%N (fval 0.3%float); Link 3%N 0%N (fval 0.2%float)]
    - Output [output]: fval 659.879%float
*)

(** ** Bridge *)

(** [@requirement timing_spec] [@fold full correctness
    statement] On valid represented inputs, the program
    returns a represented [output] satisfying
    [timing_spec]. *)
Specification timing_correct :
  forall (attack_time : N) (initial_strengths : list R) (links : list (link N R))
         (attack_time_int : uint) (initial_strengths_arr : array float)
         (links_arr : array (link uint float)),
  valid_input attack_time initial_strengths links ->
  repr attack_time_int attack_time ->
  repr initial_strengths_arr initial_strengths ->
  repr links_arr links ->
  exists output : R,
    repr (timing attack_time_int initial_strengths_arr links_arr) output /\
    timing_spec attack_time initial_strengths links output.

(** [@hide] The permitted kernel primitives and their
    axioms. *)
Allowed Primitive Axioms.

(** [@hide] The permitted kernel primitives and their
    axioms. *)
Allowed Axioms ClassicalDedekindReals.sig_forall_dec
  ClassicalDedekindReals.sig_not_dec Classical_Prop.classic
  FunctionalExtensionality.functional_extensionality_dep.
