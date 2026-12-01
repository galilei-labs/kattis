(** * Interval Cover *)

(** ** Description *)

(** Find a smallest subset of given closed intervals whose union covers a
    target interval, or report that coverage is impossible.

    [@kattis intervalcover]
    - Difficulty: 4.3
    - CPU time limit: 2 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Interval count: $1 \le n \le 2 \times 10^{4}$; each left endpoint is no greater than its right
      endpoint.
    - Input coordinates have at most six digits after the decimal point. *)

(** ** Examples *)

(** - Input convention: Per case: target endpoints, interval count, then available interval endpoints.
    - Output convention: Minimum cover size and 0-based interval indices, or impossible if no cover exists. *)
(* Input:
-0.5 1
3
-0.9 -0.1
-0.2 2
-0.7 1
0 1
3
0 0.25
0.25 0.75
0.75 0.999
0 1
3
0 0.25
0.25 0.75
0.75 1
1 1
1
1 1
Output:
1
2
impossible
3
0 1 2
1
0
*)

(** ** [@hide] Environment *)
(* @function        cover
   @signature       float -> float -> array (float * float)
                    -> option (array uint)
   @math_signature  R -> R -> list (R * R) -> option (list N)
   @summary         [cover target_left target_right intervals] returns the indices
                    of a smallest selection of the available closed intervals
                    whose union covers the closed
                    interval from [target_left] to [target_right]. Any such
                    smallest selection is valid; [None] means no cover exists.
                    The harness prints the count and indices, or "impossible".
                    It runs in at most $c_1 (n + 1) (\log_2 n + 1) + c_2$
                    steps of the cost model on a valid input, $n$ the number
                    of intervals (the sort; the sweep is linear), for two
                    constants $c_1,c_2$.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray
  Floats Reals.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope N_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The entry at zero-based index [k] in [chosen], or zero beyond the end. *)
Definition get_list_N (chosen : list N) (k : N) : N :=
  nth (N.to_nat k) chosen 0.

(** Every listed index is the index of an interval. *)
Definition indices_valid (intervals : list (R * R))
  (chosen : list N) : Prop :=
  forall k, k < len chosen ->
    get_list_N chosen k < len intervals.

(** [point] lies between [low] and [high], inclusive. *)
Definition inside (low high point : R) : Prop :=
  (low <= point <= high)%R.

(** Every point between [target_left] and [target_right], inclusive, belongs to at
    least one listed interval. *)
Definition covers (target_left target_right : R)
  (intervals : list (R * R)) (chosen : list N) : Prop :=
  forall point : R, inside target_left target_right point ->
    exists k, k < len chosen /\
      let '(lo, hi) := nth (N.to_nat (get_list_N chosen k)) intervals (0%R, 0%R) in
      inside lo hi point.

(** [chosen] lists valid interval indices whose intervals cover the entire closed
    target interval. Repeated indices are not excluded by this predicate. *)
Definition covering (target_left target_right : R)
  (intervals : list (R * R)) (chosen : list N) : Prop :=
  indices_valid intervals chosen /\
  covers target_left target_right intervals chosen.

(** [@inside cover_correct] Bounds on the target and input intervals.
    The limit of six digits after the decimal point applies to the input text,
    not to the parsed binary64 endpoints. The algorithm only compares the
    parsed values, so the predicate does not impose a decimal-place limit. *)
Record valid_input (target_left target_right : R)
  (intervals : list (R * R)) : Prop := {
  input_target : (target_left <= target_right)%R;
  input_length : 1 <= len intervals <= 2 * 10 ^ 4;
  input_intervals : Forall (fun iv => (fst iv <= snd iv)%R) intervals;
}.

(** ** Correctness *)

(** [@requirement]
    The output identifies a minimum-cardinality set of intervals covering the target
    interval, or [None] exactly when no cover exists. *)
Definition cover_spec (target_left target_right : R)
  (intervals : list (R * R)) (output : option (list N)) : Prop :=
  let is_cover := covering target_left target_right intervals in
  match output with
  | None => forall chosen, ~ is_cover chosen
  | Some chosen =>
      is_cover chosen /\
      forall chosen', is_cover chosen' -> len chosen <= len chosen'
  end.

(** ** Complexity *)

(** [@requirement] Runs in $O(n \log(n+1))$ steps, where $n$ is the number of candidate intervals. *)
Definition cover_time_spec (c1 c2 n_intervals steps : nat) : Prop :=
  (steps <= c1 * ((n_intervals + 1) * (Nat.log2 (n_intervals) + 1)) + c2)%nat.

(** ** Interface *)

(** Find a smallest subset of given closed intervals whose union covers a target interval,
    or report that coverage is impossible.
    - Input [target_left]: Left endpoint of the interval to cover.
    - Input [target_right]: Right endpoint of the interval to cover.
    - Input [intervals]: Available closed intervals as [(left, right)] pairs.
    - Output [output]: The output identifies a minimum-cardinality set of intervals covering the target interval, or [None] exactly when no cover exists. *)
Program cover :
  float -> float -> array (float * float) -> option (array uint).

(** [@example cover]
    - Sample: 1
    - Case: 1
    - Input [target_left]: fval (-0.5)%float
    - Input [target_right]: 1%R
    - Input [intervals]: [(fval (-0.9)%float, fval (-0.1)%float); (fval (-0.2)%float, 2); (fval (-0.7)%float, 1)]%R
    - Output [output]: Some [2]
*)

(** [@example cover]
    - Sample: 1
    - Case: 2
    - Input [target_left]: 0%R
    - Input [target_right]: 1%R
    - Input [intervals]: [(0, fval 0.25%float); (fval 0.25%float, fval 0.75%float); (fval 0.75%float, fval 0.999%float)]%R
    - Output [output]: None
*)

(** [@example cover]
    - Sample: 1
    - Case: 3
    - Input [target_left]: 0%R
    - Input [target_right]: 1%R
    - Input [intervals]: [(0, fval 0.25%float); (fval 0.25%float, fval 0.75%float); (fval 0.75%float, 1)]%R
    - Output [output]: Some [0; 1; 2]
*)

(** [@example cover]
    - Sample: 1
    - Case: 4
    - Input [target_left]: 1%R
    - Input [target_right]: 1%R
    - Input [intervals]: [(1, 1)]%R
    - Output [output]: Some [0]
*)

(** ** Bridge *)

(** [@requirement cover_spec] [@fold full correctness statement] On
    valid represented inputs, [cover] returns a represented output
    satisfying [cover_spec]. *)
Specification cover_correct :
  forall (target_left target_right : R) (intervals : list (R * R))
         (target_left_float target_right_float : float)
         (intervals_arr : array (float * float)),
  valid_input target_left target_right intervals ->
  repr target_left_float target_left ->
  repr target_right_float target_right ->
  repr intervals_arr intervals ->
  exists output : option (list N),
    repr (cover target_left_float target_right_float intervals_arr) output /\
    cover_spec target_left target_right intervals output.

(** ** Complexity *)

(** [@hide] [cover_cost] is the cost translation of [cover] (the judge
    recomputes it and compares) ... *)
Complexity cover_cost for cover.

(** [@fold complexity bound] ... and runs in at most $c_1 (n + 1) (\log_2 n + 1) + c_2$ steps of the cost model on a valid input, $n$ the number of intervals (the sort; the sweep is linear), for two constants
    quantified before the inputs, on every valid input. [@requirement cover_time_spec] *)
Specification cover_time : exists c1 c2 : nat,
  forall (target_left target_right : R) (intervals : list (R * R))
         (target_left_float target_right_float : float)
         (intervals_arr : array (float * float)),
  valid_input target_left target_right intervals ->
  repr target_left_float target_left ->
  repr target_right_float target_right ->
  repr intervals_arr intervals ->
  cover_time_spec c1 c2 (size intervals_arr) (cost3 cover_cost target_left_float target_right_float intervals_arr).

(** [@hide] The kernel primitives (int, array, float, string) and their
    axioms. *)
Allowed Primitive Axioms.

(** [@hide] The four classical axioms Stdlib's reals rest on: the math
    side is over R. *)
Allowed Axioms ClassicalDedekindReals.sig_forall_dec
  ClassicalDedekindReals.sig_not_dec Classical_Prop.classic
  FunctionalExtensionality.functional_extensionality_dep.
