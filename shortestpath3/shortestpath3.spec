(** * Single source shortest path, negative weights *)

(** ** Description *)

(** Answer shortest-path queries from one source in a directed weighted
    graph, distinguishing unreachable vertices and costs unbounded below by
    negative cycles.

    [@kattis shortestpath3]
    - Difficulty: 2.0
    - CPU time limit: 3 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Vertex count: $1 \le n \le 10^{3}$; Edge count: $0 \le m \le 5 \times 10^{3}$; Query count: $1 \le q \le 100$.
    - Edge weights: $-2 \times 10^{3} \le w_i \le 2 \times 10^{3}$. *)

(** ** Examples *)

(** - Input convention: Per case: vertex, edge and query counts and source; weighted edges and query vertices; four zeros end input.
    - Output convention: One shortest distance, Impossible or -Infinity per query. *)
(* Input:
5 4 3 0
0 1 999
1 2 -2
2 1 1
0 3 2
1
3
4
2 1 1 0
0 1 -100
1
0 0 0 0
Output:
-Infinity
2
Impossible

-100
*)

(** ** [@hide] Environment *)

(* @function        shortestpath3
   @signature       uint -> uint -> array (uint * uint * sint) -> array uint -> array (answer sint)
   @math_signature  N -> N -> list (N * N * Z) -> list N -> list (answer Z)
   @summary         [shortestpath3 node_count source edges queries] takes a directed
                    graph with zero-based vertices and [(source, destination, weight)]
                    edge records. Each query gives a target vertex. The answer
                    describes walks from [source] to that target: [Impossible]
                    if there is no such walk, [MinusInfinity] if their costs are
                    unbounded below, or [Dist distance] for their minimum cost.
                    It runs in at most $c_1 ((n + 1) (m + 1) + q) + c_2$
                    steps of the cost model on a valid input, $n$ the number
                    of nodes, $m$ of edges and $q$ of queries (Bellman-Ford,
                    then one breadth-first search, then the queries), for
                    two constants $c_1,c_2$.
*)
From Stdlib Require Import ZArith NArith List Uint63 PArray.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope Z_scope.

(** ** Definitions *)

(** A query result: [Dist distance] gives a finite shortest distance, [Impossible]
    denotes an unreachable vertex, and [MinusInfinity] denotes costs unbounded
    below. Distances use [sint] in machine results and [Z] in mathematical results. *)
Inductive answer (D : Type) : Type :=
| Dist (distance : D)
| Impossible
| MinusInfinity.

(** [@hide] Constructor argument declarations and the representation relation
    between machine and mathematical answers. *)
Arguments Dist {D} distance.
Arguments Impossible {D}.
Arguments MinusInfinity {D}.

Instance repr_answer A M `{Repr A M} : Repr (answer A)
  (answer M) :=
  fun machine math => match machine, math with
  | Dist distance, Dist distance' => repr distance distance'
  | Impossible, Impossible => True
  | MinusInfinity, MinusInfinity => True
  | _, _ => False
  end.

(** [@hide] The cost translation of [answer], for the bound below. *)
Elpi complexity answer.

(** A directed edge [(source, destination, weight)] whose weight may be
    negative. *)
Definition edge := (N * N * Z)%type.
(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The entry at zero-based index [j] in [l], or [fallback] beyond the end. *)
Definition get {A} (l : list A) (fallback : A) (j : N) : A
  :=
  nth (N.to_nat j) l fallback.

(** Walks can repeat vertices and edges; an empty walk has weight zero. *)
Inductive walk (edges : list edge) : N -> N -> Z -> Prop :=
| walk_nil : forall node, walk edges node node 0
| walk_cons : forall u v target weight cost,
    In (u, v, weight) edges -> walk edges v target cost ->
    walk edges u target (weight + cost).

(** Some walk leads from [source] to [target], regardless of its cost. *)
Definition reachable edges source target := exists cost, walk edges source target cost.

(** For every integer bound there is a walk from [source] to [target] with
    cost strictly below it. This is the case reported as [MinusInfinity]. *)
Definition arbitrarily_short edges source target :=
  forall bound : Z, exists cost, walk edges source target cost /\ cost < bound.

(** A walk from [source] to [target] attains [distance], and no such walk
    has smaller cost. *)
Definition min_distance edges source target distance :=
  walk edges source target distance /\
  forall cost, walk edges source target cost -> distance <= cost.

(** [@inside shortestpath3_correct] Bounds on vertices, edges, and queries. *)
Record valid_input (node_count source : N) (edges : list edge) (queries : list N) : Prop := {
  vi_n : (1 <= node_count <= 1000)%N;
  vi_m : (len edges <= 5000)%N;
  vi_q : (1 <= len queries <= 100)%N;
  vi_s : (source < node_count)%N;
  vi_edges : Forall (fun '(u, v, w) => (u < node_count /\ v < node_count)%N /\ -2000 <= w <= 2000) edges;
  vi_qs : Forall (fun target => (target < node_count)%N) queries;
}.

(** ** Correctness *)

(** [@requirement]
    Each output entry gives the shortest distance to the queried vertex, or classifies
    it as unreachable or unbounded below. *)
Definition shortestpath3_spec
  (node_count source : N) (edges : list edge) (queries : list N)
  (output : list (answer Z)) : Prop :=
  len output = len queries /\
  forall i, (i < len queries)%N ->
    let target := get queries 0%N i in
    (get output Impossible i = Impossible <->
       ~ reachable edges
         source target) /\
    (get output Impossible i = MinusInfinity <->
       arbitrarily_short edges source
         target) /\
    (forall distance, get output Impossible i = Dist distance <->
       min_distance edges
         source target
         distance).

(** ** Complexity *)

(** [@requirement] Runs in $O((V+1)(E+1)+q)$ steps, where $V$ is the node count, $E$ the edge count, and $q$ the number of queries. *)
Definition shortestpath3_time_spec (c1 c2 n_node_count n_edges n_queries steps : nat) : Prop :=
  (steps <= c1 * ((n_node_count + 1) * (n_edges + 1) + n_queries) + c2)%nat.

(** ** Interface *)

(** Answer shortest-path queries from one source in a directed weighted graph,
    distinguishing unreachable vertices and costs unbounded below by negative cycles.
    - Input [node_count]: Number of graph vertices.
    - Input [source]: Vertex from which distances are measured.
    - Input [edges]: Directed edges, each with source, destination, and signed weight.
    - Input [queries]: Vertices whose shortest distances are requested.
    - Output [output]: Each output entry gives the shortest distance to the queried vertex, or classifies it as unreachable or unbounded below. *)
Program shortestpath3 :
  uint -> uint -> array (uint * uint * sint) -> array uint -> array (answer sint).

(** [@example shortestpath3]
    - Sample: 1
    - Case: 1
    - Input [node_count]: 5
    - Input [source]: 0
    - Input [edges]: [(0%N, 1%N, 999); (1%N, 2%N, -2); (2%N, 1%N, 1); (0%N, 3%N, 2)]%Z
    - Input [queries]: [1; 3; 4]
    - Output [output]: [MinusInfinity; Dist 2; Impossible]%Z
*)

(** [@example shortestpath3]
    - Sample: 1
    - Case: 2
    - Input [node_count]: 2
    - Input [source]: 0
    - Input [edges]: [(0%N, 1%N, -100)]%Z
    - Input [queries]: [1]
    - Output [output]: [Dist (-100)]%Z
*)

(** ** Bridge *)

(** [@requirement shortestpath3_spec] [@fold full
    correctness statement] On valid represented inputs,
    the program returns a represented [output] satisfying
    [shortestpath3_spec]. *)
Specification shortestpath3_correct :
  forall (node_count source : N) (edges : list edge) (queries : list N)
         (node_count_int source_int : uint)
         (edges_arr : array (uint * uint * sint)) (queries_arr : array uint),
  valid_input node_count source edges queries ->
  repr node_count_int node_count ->
  repr source_int source ->
  repr edges_arr edges ->
  repr queries_arr queries ->
  exists output : list (answer Z),
    repr (shortestpath3 node_count_int source_int edges_arr queries_arr)
      output /\
    shortestpath3_spec node_count source edges queries output.

(** ** Complexity *)

(** [@hide] [shortestpath3_cost] is the cost translation of [shortestpath3] (the judge
    recomputes it and compares) ... *)
Complexity shortestpath3_cost for shortestpath3.

(** [@fold complexity bound] ... and runs in at most $c_1 ((n + 1) (m + 1) + q) + c_2$ steps of the cost model on a valid input, $n$ the number of nodes, $m$ of edges and $q$ of queries (Bellman-Ford, then one breadth-first search, then the queries), for two constants
    quantified before the inputs, on every valid input. [@requirement shortestpath3_time_spec] *)
Specification shortestpath3_time : exists c1 c2 : nat,
  forall (node_count source : N) (edges : list edge) (queries : list N)
         (node_count_int source_int : uint)
         (edges_arr : array (uint * uint * sint)) (queries_arr : array uint),
  valid_input node_count source edges queries ->
  repr node_count_int node_count ->
  repr source_int source ->
  repr edges_arr edges ->
  repr queries_arr queries ->
  shortestpath3_time_spec c1 c2 (size node_count_int) (size edges_arr) (size queries_arr)
    (cost4 shortestpath3_cost node_count_int source_int edges_arr queries_arr).

(** [@hide] The permitted kernel primitives and their
    axioms. *)
Allowed Primitive Axioms.
