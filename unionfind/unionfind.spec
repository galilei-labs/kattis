(** * Union-Find *)

(** ** Description *)

(** Maintain disjoint sets under union operations and answer whether two
    elements belong to the same set.

    [@kattis unionfind]
    - Difficulty: 2.6
    - CPU time limit: 1 second
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Element count: $1 \le N \le 10^{6}$; operation count: $0 \le Q \le 10^{6}$.
    - Element indices: $0 \le i < N$. *)

(** ** Examples *)

(** - Input convention: Element and operation counts, followed by = a b unions and ? a b connectivity queries.
    - Output convention: yes or no for each connectivity query, one result per line. *)
(* Input:
10 4
? 1 3
= 1 8
= 3 8
? 1 3
Output:
no
yes
*)

(** ** [@hide] Environment *)

(* @function        run_ops
   @signature       uint -> array (operation uint) ->
                    array bool
   @math_signature  N -> list (operation N) -> list bool
   @summary         [run_ops element_count operations] starts with all
                    [element_count] elements in separate sets, numbered from
                    zero. An operation [Union a b] joins their sets and
                    produces no answer. [Query a b] asks whether they are
                    currently in the same set. It returns one Boolean per
                    query, in order.
*)
From Stdlib Require Import ZArith NArith List Uint63 PArray.
From StdGalilei Require Import repr.
Import ListNotations.
Open Scope N_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** [Union a b] joins two sets; [Query a b] asks whether the elements
    already belong to the same set. *)
Inductive operation (A : Type) :=
| Union : A -> A -> operation A
| Query : A -> A -> operation A.

(** [@hide] Constructor argument declarations. *)
Arguments Union {A}.
Arguments Query {A}.

(** [@hide] Matching operation constructors represent their endpoints. *)
Instance repr_operation : Repr (operation uint) (operation N) :=
  fun op_int op => match op_int, op with
  | Union a_int b_int, Union a b
  | Query a_int b_int, Query a b => repr a_int a /\ repr b_int b
  | _, _ => False
  end.

(** Undirected connectivity after the unions preceding position [k]. *)
Inductive connected (ops : list (operation N)) (k : nat) : N -> N -> Prop :=
| conn_refl : forall a, connected ops k a a
| conn_union : forall j a b, (j < k)%nat -> nth_error ops j = Some (Union a b) -> connected ops k a b
| conn_sym : forall a b, connected ops k a b -> connected ops k b a
| conn_trans : forall a b c, connected ops k a b -> connected ops k b c -> connected ops k a c.

(** [@inside run_ops_correct] Input bounds. Although the problem statement
    calls the endpoints distinct, a sample queries an element against itself.
    Equal endpoints are allowed: such a query returns [true], and a self-union
    leaves the sets unchanged. *)
Record valid_input (element_count : N) (ops : list (operation N)) : Prop := {
  vi_n : 1 <= element_count <= 10 ^ 6;
  vi_q : len ops <= 10 ^ 6;
  vi_operations : Forall (fun op => match op with
    | Union a b | Query a b => a < element_count /\ b < element_count
    end) ops;
}.

(** Only connectivity queries produce output; union operations do not. *)
Definition is_query {A} (op : operation A) : bool :=
  match op with Union _ _ => false | Query _ _ => true end.

(** The zero-based output index for a query at operation index [k]. *)
Definition query_index (ops : list (operation N)) (k : nat) : nat :=
  List.length (filter is_query (firstn k ops)).

(** ** Correctness *)

(** [@requirement] The output contains one Boolean per query, in query order.
    An answer is true exactly when the preceding unions connect its endpoints.
    The output index of a query is the number of earlier queries, not the
    number of earlier operations. *)
Definition run_ops_spec (element_count : N) (ops : list (operation N)) (output : list bool) : Prop :=
  List.length output = List.length (filter is_query ops) /\
  forall k a b, nth_error ops k = Some (Query a b) ->
    (nth (query_index ops k) output false = true <->
     connected ops k a b).

(** ** Interface *)

(** Maintain disjoint sets under union operations and answer whether two elements belong to
    the same set. Return answers only for connectivity queries, in query order.
    - Input [element_count]: Number of elements, numbered from zero and initially in separate sets.
    - Input [operations]: [Union a b] joins sets; [Query a b] queries connectivity.
    - Output [output]: One Boolean per connectivity query, in query order, reporting whether preceding unions connect its two elements. Union operations produce no output entry. *)
Program run_ops : uint -> array (operation uint) -> array bool.

(** [@example run_ops]
    - Sample: 1
    - Input [element_count]: 10
    - Input [operations]: [Query 1 3; Union 1 8; Union 3 8; Query 1 3]%N
    - Output [output]: [false; true]
*)

(** ** Bridge *)

(** [@requirement run_ops_spec] [@fold full correctness
    statement] On valid represented inputs, the program
    returns a represented [output] satisfying
    [run_ops_spec]. *)
Specification run_ops_correct :
  forall (n : N) (ops : list (operation N)) (xn : uint)
         (xe : array (operation uint)),
  valid_input n ops -> repr xn n ->
  repr xe ops ->
  exists out : list bool, repr (run_ops xn xe) out /\ run_ops_spec n ops out.

(** [@hide] The permitted kernel primitives and their
    axioms. *)
Allowed Primitive Axioms.
