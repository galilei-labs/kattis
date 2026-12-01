(** * Minimum Spanning Tree *)

(** ** Description *)

(** Find a minimum spanning tree of an undirected weighted graph. Return its
    total weight and edge indices, or report that the graph is disconnected.

    [@kattis minspantree]
    - Difficulty: 2.5
    - CPU time limit: 2 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Vertex count: $1 \le n \le 2 \times 10^{4}$; Edge count: $0 \le m \le 3 \times 10^{4}$.
    - Edge weights: $-2 \times 10^{4} \le w_i \le 2 \times 10^{4}$. *)

(** ** Examples *)

(** - Input convention: Per case: vertex and edge counts, followed by weighted edges; 0 0 ends input.
    - Output convention: Minimum tree cost and lexicographically sorted endpoint pairs, or Impossible if disconnected. *)
(* Input:
4 4
0 1 1
1 2 2
1 3 3
2 3 0
2 1
0 1 100
3 0
0 0
Output:
3
0 1
1 2
2 3
100
0 1
Impossible
*)

(** ** [@hide] Environment *)
(* @function        mst
   @signature       uint -> array (uint * uint * sint)
                    -> option (sint * array uint)
   @math_signature  N -> list (N * N * Z) -> option (Z * list N)
   @summary         [mst vertex_count edges]
                    returns a minimum spanning tree of the undirected graph
                    on zero-based vertices with the edges
                    given as [(u, v, weight)] records, as its total weight and the indices of
                    its edges, or [None] when the graph is not connected ; any
                    minimum spanning tree when several exist.
                    It runs in at most $c_1((m+1)(\ell(m)+\ell(n)+1)+n)+c_2$
                    cost-model steps on a valid input, where $n$ is the number
                    of vertices, $m$ is the number of edges, and
                    $\ell(x)=\lfloor\log_2(\max\{1,x\})\rfloor$, so $\ell(0)=0$.
                    The bound covers sorting the edges and processing each edge
                    with union-find, whose depth is at most $\ell(n)$ by union by rank.
                    The constants $c_1,c_2$ are fixed.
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

(** The entry at zero-based index [k] in [l], or zero beyond the end. *)
Definition get_list_N (l : list N) (k : N) : N :=
  nth (N.to_nat k) l 0.
(** The integer at zero-based index [k] in [l], or zero beyond the end. *)
Definition get_list_Z (l : list Z) (k : N) : Z :=
  nth (N.to_nat k) l 0%Z.

(** [candidate] is a valid zero-based vertex index below [vertex_count]. *)
Definition vertex (vertex_count candidate : N) : Prop :=
  candidate < vertex_count.

(** An undirected edge [(u, v, weight)] with a signed weight. Parallel edges
    are distinguished by their positions in the input. *)
Definition edge_record := (N * N * Z)%type.

(** The edge at zero-based index [k], or [(0, 0, 0)] if absent. Selected
    tree edges must refer to valid input indices. *)
Definition edge_at (edges : list edge_record) (k : N) := nth (N.to_nat k) edges (0%N,0%N,0%Z).

(** The edge at index [k] joins [u] and [v] in either endpoint order. The
    caller checks that [k] is a valid edge index. *)
Definition joins (edges : list edge_record)
  (k u v : N) : Prop :=
  let '(a,b,_) := edge_at edges k in (a = u /\ b = v) \/ (a = v /\ b = u).

(** Vertices connected by walks using only the selected edges. *)
Inductive linked (edges : list edge_record) (selected : N -> Prop) (origin : N) : N -> Prop :=
| linked_here : linked edges selected origin origin
| linked_hop : forall u k v, linked edges selected origin u ->
    k < len edges -> selected k -> joins edges k u v -> linked edges selected origin v.

(** Every pair of valid vertices is connected using only edges whose
    indices satisfy [selected]. *)
Definition spans (n : N)
  (edges : list edge_record) (selected : N -> Prop) : Prop :=
  forall u v, vertex n u -> vertex n v -> linked edges selected u v.

(** A spanning tree selects exactly [n - 1] distinct input edge indices
    and connects every pair of vertices. *)
Definition spanning_tree n (edges : list edge_record) (tree : list N) : Prop :=
  Forall (fun k => k < len edges) tree /\ NoDup tree /\ len tree = n - 1 /\
  spans n edges (fun k => In k tree).

(** Sum the signed weights of the selected edges. *)
Fixpoint total_weight (edges : list edge_record) (tree : list N) : Z :=
  match tree with
  | [] => 0%Z
  | k :: rest => (snd (edge_at edges k) + total_weight edges rest)%Z
  end.

(** [@inside mst_correct] Bounds on vertices and signed edge weights. *)
Record valid_input (vertex_count : N) (edges : list edge_record) : Prop := {
  vi_n : 1 <= vertex_count <= 20000;
  vi_m : len edges <= 30000;
  vi_edges : Forall (fun '(u,v,w) => vertex vertex_count u /\ vertex vertex_count v /\ (-20000 <= w <= 20000)%Z) edges;
}.

(** ** Correctness *)

(** Every pair of vertices is connected when all input edges are available. *)
Definition graph_connected (vertex_count : N) (edges : list edge_record) : Prop :=
  spans vertex_count edges (fun _ => True).

(** The selected edges form a spanning tree with the stated weight, and no
    spanning tree has lower weight. *)
Definition minimum_spanning_tree (vertex_count : N)
  (edges : list edge_record)
    (weight : Z) (tree : list N) : Prop :=
  spanning_tree vertex_count edges tree /\
  weight = total_weight edges tree /\
  forall other, spanning_tree vertex_count edges other -> (weight <= total_weight edges other)%Z.

(** [@requirement] Return a minimum spanning tree and its weight, or [None] if disconnected. *)
Definition mst_spec (vertex_count : N) (edges : list edge_record) (output : option (Z * list N)) : Prop :=
  match output with
  | None => ~ graph_connected vertex_count edges
  | Some (weight, tree) => minimum_spanning_tree vertex_count edges weight tree
  end.

(** ** Complexity *)

(** [@requirement] Runs in $O((E+1)(\log(E+2)+\log(V+2))+V)$ steps, where $V$ is the vertex count and $E$ the edge count. *)
Definition mst_time_spec (c1 c2 n_edges n_vertex_count steps : nat) : Prop :=
  (steps <= c1 * ((n_edges + 1) * (Nat.log2 (n_edges) + Nat.log2 (n_vertex_count) + 1) + n_vertex_count) + c2)%nat.

(** ** Interface *)

(** Find a minimum spanning tree of an undirected weighted graph. Return its total weight
    and edge indices, or report that the graph is disconnected.
    - Input [vertex_count]: Number of graph vertices.
    - Input [edges]: Undirected [(u, v, weight)] records.
    - Output [output]: The output gives a minimum spanning tree and its total weight, or [None] exactly when the graph is disconnected. *)
Program mst : uint -> array (uint * uint * sint) -> option (sint * array uint).

(** [@example mst]
    - Sample: 1
    - Case: 1
    - Input [vertex_count]: 4
    - Input [edges]: [((0%N,1%N),(1)%Z); ((1%N,2%N),(2)%Z); ((1%N,3%N),(3)%Z); ((2%N,3%N),(0)%Z)]
    - Output [output]: Some (3%Z, [0; 1; 3])
*)

(** [@example mst]
    - Sample: 1
    - Case: 2
    - Input [vertex_count]: 2
    - Input [edges]: [((0%N,1%N),(100)%Z)]
    - Output [output]: Some (100%Z, [0])
*)

(** [@example mst]
    - Sample: 1
    - Case: 3
    - Input [vertex_count]: 3
    - Input [edges]: []
    - Output [output]: None
*)

(** ** Bridge *)

(** [@requirement mst_spec] [@fold full correctness statement] On valid
    represented inputs, [mst] returns a represented output
    satisfying [mst_spec]. *)
Specification mst_correct :
  forall (n : N) (es : list edge_record) (xn : uint) (xe : array (uint * uint * sint)),
  valid_input n es -> repr xn n ->
  repr xe es ->
  exists r : option (Z * list N), repr (mst xn xe) r /\ mst_spec n es r.

(** ** Complexity *)

(** [@hide] [mst_cost] is the cost translation of [mst] (the judge
    recomputes it and compares) ... *)
Complexity mst_cost for mst.

(** [@fold complexity bound] ... and runs in at most
    $c_1((m+1)(\ell(m)+\ell(n)+1)+n)+c_2$ cost-model steps on every valid input,
    for two constants quantified before the inputs. Here $n$ is the number
    of vertices, $m$ is the number of edges, and
    $\ell(x)=\lfloor\log_2(\max\{1,x\})\rfloor$, so $\ell(0)=0$. The bound covers
    sorting the edges and processing each edge with union-find, whose depth is
    at most $\ell(n)$ by union by rank.
    [@requirement mst_time_spec] *)
Specification mst_time : exists c1 c2 : nat,
  forall (n : N) (es : list edge_record)
         (xn : uint)
         (xe : array (uint * uint * sint)),
  valid_input n es -> repr xn n -> repr xe es ->
  mst_time_spec c1 c2 (size xe) (size xn) (cost2 mst_cost xn xe).

(** [@hide] The kernel primitives (int, array, float, string) and their
    axioms. *)
Allowed Primitive Axioms.
