(** * YATP *)

(** ** Description *)

(** For each vertex $u$ of a weighted tree, minimize
    $\operatorname{distance}(u, v) + \operatorname{penalty}(u) \cdot \operatorname{penalty}(v)$
    over all vertices $v$, then sum these minimum
    costs.

    [@kattis yatp]
    - Difficulty: 4.3
    - CPU time limit: 5 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Vertex count: $1 \le n \le 2 \times 10^{5}$ forming a tree.
    - Vertex penalties and edge weights: $1 \le p_i, w_i \le 10^{6}$. *)

(** ** Examples *)

(** - Input convention: Vertex count, vertex penalties, then weighted tree edges with 1-based endpoints.
    - Output convention: The sum of the minimum path costs over all starting vertices. *)
(* Input:
5
9 7 1 1 9
3 2 8
5 2 10
4 3 10
2 1 2
Output:
63
*)

(** ** [@hide] Environment *)

(* @function        yatp
   @signature       array uint -> array (uint * uint * uint) -> uint
   @math_signature  list N -> list (N * N * N) -> N
   @summary         [yatp penalties edges]
                    takes a tree on the nodes 1..n (n the length of
                    penalties, node v of penalty the v-th entry of
                    penalties) with edge records [(source, target, weight)]. The cost of
                    a simple path is the sum of its edge weights plus the
                    product of the penalties of its two endpoints (the
                    square of the penalty for the path of 0 edges); the
                    result is the sum, over every node, of the smallest
                    cost of a simple path starting at that node.
*)
From Stdlib Require Import ZArith NArith List Uint63 PArray.
From StdGalilei Require Import repr.
Import ListNotations.
Open Scope N_scope.

(* Each of the $n-1$ lines "i j w" gives one weighted edge record.
   Nodes are numbered $1$ through $n$, as in the statement. *)

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The entry at zero-based index [k] in [l], or zero beyond the end. *)
Definition get (l : list N) (k : N) : N :=
  nth (N.to_nat k) l 0.

(** The penalty assigned to the one-based vertex [node]. *)
Definition penalty (penalties : list N) (node : N) : N :=
  get penalties (node - 1).

(** An undirected tree edge [(u, v, length)]. The length contributes to
    the distance along paths that use this edge. *)
Definition edge_record := (N * N * N)%type.

(** The edge at zero-based index [k], or [(0, 0, 0)] if absent. Walks
    record valid edge indices to identify the lengths they traverse. *)
Definition edge_at (graph : list edge_record) (k : N) := nth (N.to_nat k) graph (0, 0, 0).

(** The edge at index [k] connects [u] to [v] in either endpoint order.
    The walk relation separately checks the index bound. *)
Definition joins (graph : list edge_record) (k u v : N) : Prop :=
  let '(a,b,_) := edge_at graph k in (a = u /\ b = v) \/ (a = v /\ b = u).

(** A walk records both visited vertices and the indices of the edges taken. *)
Inductive walk (graph : list edge_record)
  : list N -> list N -> Prop :=
| walk_one : forall node, walk graph
  [node] []
| walk_step : forall node next k nodes edges,
    k < len graph -> joins graph k node next ->
    walk graph (next :: nodes) edges ->
    walk graph (node :: next :: nodes)
      (k :: edges).

(** A walk from [start] to [finish] with no repeated vertex. *)
Definition simple_path (graph : list edge_record)
  (start finish : N) (nodes edges : list N) : Prop :=
  walk graph nodes edges /\
  hd_error nodes = Some start /\ last nodes start = finish
    /\ NoDup nodes.

(** The sum of the weights of the listed path edges. *)
Fixpoint path_weight (graph : list edge_record) (edges : list N) : N :=
  match edges with
  | [] => 0
  | edge :: rest => snd (edge_at graph edge) + path_weight graph rest
  end.

(** The sum of path edge weights plus the product of the penalties at [start] and
    [finish]. *)
Definition cost (penalties : list N) (graph : list edge_record)
  (start finish : N) (edges : list N) : N :=
  path_weight graph edges
  + penalty penalties start * penalty penalties finish.

(** [best] is the minimum cost of any simple path beginning at [start]. *)
Definition min_cost (penalties : list N) (graph : list edge_record)
  (start best : N) : Prop :=
  (exists finish nodes edges,
     simple_path graph start finish nodes edges /\
     cost penalties graph start finish edges = best)
       /\
  (forall finish nodes edges,
     simple_path graph start finish nodes edges ->
     best <= cost penalties graph start finish edges).

(** The sum of [term] over one-based vertex indices from one through [count]. *)
Fixpoint sum_nodes (term : N -> N) (count : nat) : N :=
  match count with
  | O => 0
  | S count' => sum_nodes term count' + term (N.of_nat count)
  end.

(** [@inside yatp_correct] Bounds on penalties and weighted tree edges. *)
Record valid_input (penalties : list N) (graph : list edge_record) : Prop := {
  vi_n : 1 <= len penalties <= 200000;
  vi_p : Forall (fun value => 1 <= value <= 1000000) penalties;
  vi_m : len graph = len penalties - 1;
  vi_edges : Forall (fun '(u,v,w) => (1 <= u <= len penalties) /\
    (1 <= v <= len penalties) /\ u <> v /\ (1 <= w <= 1000000)) graph;
  (* Every two nodes are connected. Together with the edge count [vi_m],
     this makes the graph a tree. *)
  vi_tree : forall u v, 1 <= u <= len penalties -> 1 <= v <= len penalties ->
    exists nodes indices, walk graph nodes indices /\ hd_error nodes = Some u /\ last nodes u = v;
}.

(** ** Correctness *)

(** [@requirement] Sum the minimum path cost over all starting vertices. *)
Definition yatp_spec (penalties : list N) (graph : list edge_record) (output : N) : Prop :=
  exists best : N -> N,
    (forall u, 1 <= u <= len penalties -> min_cost penalties graph u (best u)) /\
    output = sum_nodes best (List.length penalties).

(** ** Interface *)

(** For each vertex u of a weighted tree, minimize distance[(u, v)] + penalty(u) * penalty(v)
    over all vertices v, then sum these minimum costs.
    - Input [penalties]: Penalty assigned to each vertex.
    - Input [edges]: One [(u, v, length)] record per tree edge.
    - Output [output]: The output sums, over all starting vertices, the minimum of path distance plus the product of endpoint penalties. *)
Program yatp : array uint -> array (uint * uint * uint) -> uint.

(** [@example yatp]
    - Sample: 1
    - Input [penalties]: [9; 7; 1; 1; 9]
    - Input [edges]: [(3,2,8); (5,2,10); (4,3,10); (2,1,2)]%N
    - Output [output]: 63
*)

(** ** Bridge *)

(** [@requirement yatp_spec] [@fold full correctness
    statement] On valid represented inputs, the program
    returns a represented [output] satisfying
    [yatp_spec]. *)
Specification yatp_correct :
  forall (penalties : list N) (edges : list edge_record)
         (penalties_arr : array uint) (edges_arr : array (uint * uint * uint)),
  valid_input penalties edges ->
  repr penalties_arr penalties ->
  repr edges_arr edges ->
  exists output : N,
    repr (yatp penalties_arr edges_arr)
      output /\
    yatp_spec penalties edges output.

(** [@hide] The permitted kernel primitives and their
    axioms. *)
Allowed Primitive Axioms.
