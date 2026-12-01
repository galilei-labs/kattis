(** * Single source shortest path, non-negative weights *)

(** ** Description *)

(** Find the shortest distance from a source to every vertex of a directed
    graph with nonnegative edge weights, identifying unreachable vertices.

    [@kattis shortestpath1]
    - Difficulty: 2.0
    - CPU time limit: 3 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Vertex count: $1 \le n \le 10^{4}$; Edge count: $0 \le m \le 3 \times 10^{4}$.
    - Edge weights: $0 \le w_i \le 10^{3}$. *)

(** ** Examples *)

(** - Input convention: Per case: vertex, edge and query counts and source; weighted edges and query vertices; four zeros end input.
    - Output convention: One shortest distance or Impossible per query. *)
(* Input:
4 3 4 0
0 1 2
1 2 2
3 0 2
0
1
2
3
2 1 1 0
0 1 100
1
0 0 0 0
Output:
0
2
4
Impossible

100
*)

(** ** [@hide] Environment *)

(* @function        dijkstra
   @signature       uint -> array (uint * uint * uint) -> uint ->
                    array (option uint)
   @math_signature  N -> list (N * N * N) -> N -> list (option N)
   @summary         [dijkstra node_count edges source] takes a directed graph with
                    zero-based vertices and [(source, destination, weight)]
                    edge records. For each vertex it returns [Some distance]
                    for the minimum cost from [source], or [None] if the
                    vertex is unreachable.
                    It runs in at most $c_1 (n + m + 1) (\log_2 (n + m) + 1) + c_2$
                    steps of the cost model on a valid input, $n$ the
                    number of nodes and $m$ of edges (Dijkstra with a binary
                    heap), for two constants $c_1,c_2$.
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
Definition get_list_N (l : list N ) (k : N) : N := nth
  (N.to_nat k) l 0.
(** The optional distance at zero-based index [k] in [l], or [None] beyond the end. *)
Definition get_list_option (l : list (option N)) (k : N) :
  option N :=
  nth (N.to_nat k) l None.

(** [node] is a valid zero-based vertex index below [node_count]. *)
Definition vertex (node_count node : N) : Prop :=
  node < node_count.

(** A directed edge [(source, destination, weight)] with a nonnegative
    weight. The edge can be traversed only from source to destination. *)
Definition edge_record := (N * N * N)%type.

(** Walks may repeat vertices and edges. *)
Inductive path (edges : list edge_record)
  (source : N) : N -> N -> Prop :=
| path_refl : path edges source source 0
| path_step : forall u v weight distance,
    path edges source u distance -> In (u, v, weight) edges ->
    path edges source v (distance + weight).

(** A walk from [source] reaches [node], regardless of its total weight. *)
Definition reachable edges source node := exists distance, path edges source node distance.

(** Some walk from [source] to [node] attains [distance], and none has
    smaller total weight. *)
Definition shortest_distance edges source node distance :=
  path edges source node distance /\
  forall other, path edges source node other -> distance <= other.

(** [@inside dijkstra_correct] Bounds on the source and weighted edges. *)
Record valid_input (node_count : N)
  (edges : list edge_record) (source : N) : Prop := {
  vi_n : 1 <= node_count <= 10 ^ 4;
  vi_m : len edges <= 3 * 10 ^ 4;
  vi_edges : Forall (fun '(u, v, w) => vertex node_count u /\ vertex node_count v /\ w <= 1000) edges;
  vi_source : vertex node_count source;
}.

(** ** Correctness *)

(** [@requirement] The output contains the minimum distance to each vertex,
    or [None] if that vertex is unreachable. *)
Definition dijkstra_spec (node_count : N) (edges : list edge_record) (source : N)
  (output : list (option N)) : Prop :=
  len output = node_count /\
  forall node, vertex node_count node ->
    match get_list_option output node with
    | Some distance => shortest_distance edges source node distance
    | None => ~ reachable edges source node
    end.

(** ** Complexity *)

(** [@requirement] Runs in $O((V+E+1)\log(V+E+2))$ steps, where $V$ is the node count and $E$ the edge count. *)
Definition dijkstra_time_spec (c1 c2 n_node_count n_edges steps : nat) : Prop :=
  (steps <= c1 * ((n_node_count + n_edges + 1) * (Nat.log2 (n_node_count + n_edges) + 1)) + c2)%nat.

(** ** Interface *)

(** Find the shortest distance from a source to every vertex of a directed graph with
    nonnegative edge weights, identifying unreachable vertices. The Kattis text
    interface prints only the requested vertices from this complete result.
    - Input [node_count]: Number of graph vertices.
    - Input [edges]: Directed [(source, destination, weight)] records.
    - Input [source]: Zero-based vertex from which distances are measured.
    - Output [output]: One entry per vertex, in zero-based vertex order: [Some distance] for its shortest distance or [None] if unreachable. *)
Program dijkstra : uint -> array (uint * uint * uint) -> uint -> array (option uint).

(** [@example dijkstra]
    - Sample: 1
    - Case: 1
    - Input [node_count]: 4
    - Input [edges]: [(0,1,2); (1,2,2); (3,0,2)]%N
    - Input [source]: 0
    - Output [output]: [Some 0; Some 2; Some 4; None]
*)

(** [@example dijkstra]
    - Sample: 1
    - Case: 2
    - Input [node_count]: 2
    - Input [edges]: [(0,1,100)]%N
    - Input [source]: 0
    - Output [output]: [Some 0; Some 100]
*)

(** ** Bridge *)

(** [@requirement dijkstra_spec] [@fold full correctness
    statement] On valid represented inputs, the program
    returns a represented [output] satisfying
    [dijkstra_spec]. *)
Specification dijkstra_correct :
  forall (n : N) (edges : list edge_record) (s : N)
         (xn : uint) (xe : array (uint * uint * uint)) (xs : uint),
  valid_input n edges s ->
  repr xn n ->
  repr xe edges -> repr xs s ->
  exists output : list (option N),
    repr (dijkstra xn xe xs) output /\ dijkstra_spec n edges s output.

(** ** Complexity *)

(** [@hide] [dijkstra_cost] is the cost translation of [dijkstra] (the judge
    recomputes it and compares) ... *)
Complexity dijkstra_cost for dijkstra.

(** [@fold complexity bound] ... and runs in at most $c_1 (n + m + 1) (\log_2 (n + m) + 1) + c_2$ steps of the cost model on a valid input, $n$ the number of nodes and $m$ of edges (Dijkstra with a binary heap), for two constants
    quantified before the inputs, on every valid input. [@requirement dijkstra_time_spec] *)
Specification dijkstra_time : exists c1 c2 : nat,
  forall (n : N) (edges : list edge_record)
         (s : N)
         (xn : uint)
         (xe : array (uint * uint * uint)) (xs : uint),
  valid_input n edges s ->
  repr xn n ->
  repr xe edges -> repr xs s ->
  dijkstra_time_spec c1 c2 (size xn) (size xe) (cost3 dijkstra_cost xn xe xs).

(** [@hide] The permitted kernel primitives and their
    axioms. *)
Allowed Primitive Axioms.
