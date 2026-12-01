(** * Knapsack *)

(** ** Description *)

(** Choose a subset of items with maximum total value subject to a weight
    capacity. Return its value and the selected item indices.

    [@kattis knapsack]
    - Difficulty: 3.1
    - CPU time limit: 2 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Capacity and item count: $1 \le C, n \le 2 \times 10^{3}$.
    - Integer weights and values: $1 \le w_i, v_i \le 10^{4}$. *)

(** ** Examples *)

(** - Input convention: Per case: capacity and item count, followed by value-weight pairs.
    - Output convention: Selected-item count, followed by their 0-based indices in any order. *)
(* Input:
5 3
1 5
10 5
100 5
6 4
5 4
4 3
3 2
2 1
Output:
1
2
3
1 2 3
*)

(** ** [@hide] Environment *)
(* @function        knapsack
   @signature       uint -> array (uint * uint) -> uint * array uint
   @math_signature  N -> list (N * N) -> N * list N
   @summary         [knapsack capacity items] returns the greatest
                    total value of a set of items whose total weight is at
                    most [capacity], and the indices of such a set ; any one
                    when several exist.
                    It runs in at most $c_1 (n + 1) (C + 1) + c_2$ steps of
                    the cost model, $n$ the number of items and $C$ the capacity, for two constants
                    $c_1,c_2$.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope N_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The sum of a field over the selected zero-based item indices. *)
Fixpoint selected_total (field : N * N -> N) (items : list (N * N))
    (chosen : list N) : N :=
  match chosen with
  | [] => 0
  | index :: rest => field (nth (N.to_nat index) items (0, 0)) +
      selected_total field items rest
  end.

(** [chosen] lists distinct valid zero-based item indices. *)
Definition selection (items : list (N * N)) (chosen : list N) : Prop :=
  NoDup chosen /\ Forall (fun index => index < len items) chosen.

(** [@inside knapsack_correct] Input constraints based on the Kattis problem bounds, within which the implementation's correctness is guaranteed. *)
Record valid_input (capacity : N) (items : list (N * N)) : Prop := {
  vi_capacity : 1 <= capacity <= 2000;
  vi_items : 1 <= len items <= 2000;
  vi_item_bounds : Forall (fun '(value, weight) =>
    1 <= value <= 10000 /\ 1 <= weight <= 10000) items;
}.

(** ** Correctness *)

(** [@requirement]
    The output gives a maximum achievable total value and a corresponding subset of item
    indices whose total weight does not exceed the capacity. *)
Definition knapsack_spec (capacity : N) (items : list (N * N)) (output : N * list N) : Prop :=
  let '(best_value, chosen) := output in
  selection items chosen /\
  selected_total snd items chosen <= capacity /\
  best_value = selected_total fst items chosen /\
  forall other, selection items other -> selected_total snd items other <= capacity ->
    selected_total fst items other <= best_value.

(** ** Complexity *)

(** [@requirement] Runs in $O((n+1)(C+1))$ steps, where $n$ is the number of items and $C$ the capacity. *)
Definition knapsack_time_spec (c1 c2 n_items n_capacity steps : nat) : Prop :=
  (steps <= c1 * ((n_items + 1) * (n_capacity + 1)) + c2)%nat.


(** ** Interface *)

(** Choose a subset of items with maximum total value subject to a weight capacity. Return
    its value and the selected item indices.
    - Input [capacity]: Maximum permitted total weight.
    - Input [items]: [(value, weight)] pairs.
    - Output [output]: The output gives a maximum achievable total value and a corresponding subset of item indices whose total weight does not exceed the capacity. *)
Program knapsack : uint -> array (uint * uint) -> uint
  * array uint.

(** [@example knapsack]
    - Sample: 1
    - Case: 1
    - Input [capacity]: 5
    - Input [items]: [(1,5); (10,5); (100,5)]%N
    - Output [output]: (100, [2])
*)

(** [@example knapsack]
    - Sample: 1
    - Case: 2
    - Input [capacity]: 6
    - Input [items]: [(5,4); (4,3); (3,2); (2,1)]%N
    - Output [output]: (9, [1; 2; 3])
*)

(** ** Bridge *)

(** [@requirement knapsack_spec] [@fold full correctness statement] On
    valid represented inputs, [knapsack] returns a represented
    output satisfying [knapsack_spec]. *)
Specification knapsack_correct :
  forall (capacity : N) (items : list (N * N)) (capacity_int : uint)
         (items_arr : array (uint * uint)),
  valid_input capacity items -> repr capacity_int capacity ->
  repr items_arr items ->
  exists output : N * list N,
    repr (knapsack capacity_int items_arr) output /\ knapsack_spec capacity items output.

(** ** Complexity *)

(** [@hide] [knapsack_cost] is the cost translation of [knapsack] (the judge
    recomputes it and compares) ... *)
Complexity knapsack_cost for knapsack.

(** [@fold complexity bound] ... and runs in at most $c_1 (n + 1) (C + 1) + c_2$ steps of the cost model, $n$ the number of items and $C$ the capacity, for two constants
    quantified before the inputs. [@requirement knapsack_time_spec] *)
Specification knapsack_time : exists c1 c2 : nat, forall (capacity_int : uint) (items_arr : array (uint * uint)),
  knapsack_time_spec c1 c2 (size items_arr) (size capacity_int) (cost2 knapsack_cost capacity_int items_arr).

(** [@hide] The kernel primitives (int, array, float, string) and their
    axioms. *)
Allowed Primitive Axioms.
