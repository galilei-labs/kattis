(** * Worst Weather Ever *)

(** ** Description *)

(** For each queried pair of years, test whether the later rainfall is no
    greater than the earlier rainfall and exceeds every intervening year's
    rainfall. Classify the claim as confirmed, impossible or still possible
    when records are missing.

    [@kattis worstweather]
    - Difficulty: 6.6
    - CPU time limit: 1 second
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Recorded year count: $1 \le n \le 5 \times 10^{4}$ and Query count: $1 \le q \le 10^{4}$.
    - Years: $-10^{9} \le y \le 10^{9}$; recorded years are strictly
      increasing.
    - Rainfall: $1 \le r \le 10^{9}$; each query's first year precedes its
      second. *)

(** ** Examples *)

(** - Input convention: Per case: year-rainfall records followed by year-pair queries; zero record and query counts end input.
    - Output convention: true, false or maybe per query; a blank line separates cases. *)
(* Input:
4
2002 4920
2003 5901
2004 2832
2005 3890
2
2002 2005
2003 2005

3
1985 5782
1995 3048
2005 4890
2
1985 2005
2005 2015

0
0
Output:
false
true

maybe
maybe
*)

(** ** [@hide] Environment *)

(* @function        worstweather
   @signature       array (sint * uint) -> array (sint * sint) -> array answer
   @math_signature  list (Z * N) -> list (Z * Z) -> list answer
   @summary         One test case: recorded [(year, rainfall)] pairs in
                    increasing year order, and [(since_year, record_year)]
                    queries. Each query claims that [record_year] had the most
                    rain since [since_year]. Answer $k$ is [Ans_true] when every year in the
                    queried interval is known and the statement holds,
                    [Ans_maybe] when it is not confirmed but some nonnegative
                    amounts of rain for the unknown years make it hold, and
                    [Ans_false] otherwise.
                    It runs in at most $c_1 (n + m + 1) (\log_2 n + 1) + c_2$
                    steps of the cost model on a valid input, $n$ the number
                    of known years and $m$ of queries (the range-maximum
                    structure, then binary searches and lookups per query),
                    for two constants $c_1,c_2$.
*)
From Stdlib Require Import ZArith NArith List Uint63 PArray.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope Z_scope.

(** ** Definitions *)

(** A rainfall verdict: confirmed by complete records, contradicted by the records,
    or still possible given missing records. *)
Inductive answer := Ans_true | Ans_maybe | Ans_false.

(** [@hide] Machine and mathematical answers represent themselves. *)
Instance repr_answer : Repr answer answer :=
  fun x i => x = i.

(** [@hide] The cost translation of [answer], for the bound below. *)
Elpi complexity answer.

(* The mathematical helper predicates use views of the record fields. *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The entry at zero-based index [i] in [l], or [default] beyond the end. *)
Definition at_ {A} (l : list A) (default : A) (i : N) : A :=
  nth (N.to_nat i) l default.

(** A rainfall assignment agrees with all available readings. *)
Definition assignment (readings : list (Z * N)) (rain_of : Z -> N) : Prop :=
  forall year rain, In (year, rain) readings -> rain_of year = rain.

(** Rainfall in [record_year] is no greater than in [since_year], and is strictly
    greater than in every intervening year, according to [rain_of]. *)
Definition most_rain_since (rain_of : Z -> N)
  (since_year record_year : Z) : Prop :=
  (rain_of record_year <= rain_of since_year)%N /\
  (forall year, since_year < year < record_year ->
     (rain_of year < rain_of record_year)%N).

(** A claim is confirmed if every year in the inclusive interval is recorded
    and the claim follows from those readings. *)
Definition is_true readings since_year record_year : Prop :=
  (forall year, since_year <= year <= record_year -> exists rain, In (year, rain) readings) /\
  forall rain_of, assignment readings rain_of -> most_rain_since rain_of since_year record_year.

(** A claim is possible if some assignment of nonnegative rainfall to the
    missing years makes it hold without contradicting the recorded readings. *)
Definition might_be_true readings since_year record_year : Prop :=
  exists rain_of, assignment readings rain_of /\ most_rain_since rain_of since_year record_year.

(** Each query asks whether the later year had the most rain since the earlier
    one. The verdict is true when complete records confirm the claim, maybe
    when it is not confirmed but some assignment of the missing rainfall values
    makes it hold, and false when no assignment does. *)
Definition answers readings (query : Z * Z) (verdict : answer) : Prop :=
  let '(since_year, record_year) := query in
  (verdict = Ans_true <-> is_true readings since_year record_year) /\
  (verdict = Ans_maybe <-> ~ is_true readings since_year record_year /\
      might_be_true readings since_year record_year) /\
  (verdict = Ans_false <-> ~ might_be_true readings since_year record_year).

(** [@inside worstweather_correct] Bounds on ordered readings and queries. *)
Record valid_input (readings : list (Z * N)) (queries : list (Z * Z)) : Prop := {
  vi_n : (1 <= len readings <= 50000)%N;
  vi_readings : Forall (fun '(year, rain) => -10^9 <= year <= 10^9 /\ (1 <= rain <= 10^9)%N) readings;
  vi_increasing : forall i, (i + 1 < len readings)%N ->
    fst (at_ readings (0, 0%N) i) < fst (at_ readings (0, 0%N) (i + 1)%N);
  vi_m : (1 <= len queries <= 10000)%N;
  vi_queries : Forall (fun '(since, record) => -10^9 <= since /\ since < record /\ record <= 10^9) queries;
}.

(** ** Correctness *)

(** [@requirement] Classify each query against the recorded rainfall. *)
Definition worstweather_spec readings queries output : Prop :=
  Forall2 (answers readings) queries output.

(** ** Complexity *)

(** [@requirement] Runs in $O((n+q+1)\log(n+2))$ steps, where $n$ is the number of recorded years and $q$ the number of queries. *)
Definition worstweather_time_spec (c1 c2 n_years n_since_years steps : nat) : Prop :=
  (steps <= c1 * ((n_years + n_since_years + 1) * (Nat.log2 (n_years) + 1)) + c2)%nat.

(** ** Interface *)

(** For each queried pair of years, test whether the later rainfall is no greater than the
    earlier rainfall and exceeds every intervening year's rainfall. Classify the claim
    as confirmed, impossible or still possible when records are missing.
    - Input [readings]: [(year, rainfall)] pairs in strictly increasing year order.
    - Input [queries]: [(since_year, record_year)] pairs.
    - Output [output]: Each output entry classifies the rainfall claim as confirmed by complete records, contradicted by the records or possible given missing records. *)
Program worstweather : array (sint * uint) -> array (sint * sint) -> array answer.

(** [@example worstweather]
    - Sample: 1
    - Case: 1
    - Input [readings]: [(2002%Z, 4920%N); (2003%Z, 5901%N); (2004%Z, 2832%N); (2005%Z, 3890%N)]
    - Input [queries]: [(2002, 2005); (2003, 2005)]%Z
    - Output [output]: [Ans_false; Ans_true]
*)

(** [@example worstweather]
    - Sample: 1
    - Case: 2
    - Input [readings]: [(1985%Z, 5782%N); (1995%Z, 3048%N); (2005%Z, 4890%N)]
    - Input [queries]: [(1985, 2005); (2005, 2015)]%Z
    - Output [output]: [Ans_maybe; Ans_maybe]
*)

(** ** Bridge *)

(** [@requirement worstweather_spec] [@fold full
    correctness statement] On valid represented inputs,
    the program returns a represented [output] satisfying
    [worstweather_spec]. *)
Specification worstweather_correct :
  forall (readings : list (Z * N)) (queries : list (Z * Z))
         (readings_arr : array (sint * uint)) (queries_arr : array (sint * sint)),
  valid_input readings queries -> repr readings_arr readings ->
  repr queries_arr queries ->
  exists output : list answer,
    repr (worstweather readings_arr queries_arr)
      output /\
    worstweather_spec readings queries output.

(** ** Complexity *)

(** [@hide] [worstweather_cost] is the cost translation of [worstweather] (the judge
    recomputes it and compares) ... *)
Complexity worstweather_cost for worstweather.

(** [@fold complexity bound] ... and runs in at most $c_1 (n + m + 1) (\log_2 n + 1) + c_2$ steps of the cost model on a valid input, $n$ the number of known years and $m$ of queries (the range-maximum structure, then binary searches and lookups per query), for two constants
    quantified before the inputs, on every valid input. [@requirement worstweather_time_spec] *)
Specification worstweather_time : exists c1 c2 : nat,
  forall (readings : list (Z * N)) (queries : list (Z * Z))
         (readings_arr : array (sint * uint)) (queries_arr : array (sint * sint)),
  valid_input readings queries -> repr readings_arr readings ->
  repr queries_arr queries ->
  worstweather_time_spec c1 c2 (size readings_arr) (size queries_arr)
    (cost2 worstweather_cost readings_arr queries_arr).

(** [@hide] The permitted kernel primitives and their
    axioms. *)
Allowed Primitive Axioms.
