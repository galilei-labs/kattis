(** * All Pairs Shortest Path *)

(** ** Description *)

(** Find the minimum walk cost between every pair of vertices in a directed
    weighted graph, distinguishing unreachable pairs and costs unbounded
    below by negative cycles.

    [@kattis allpairspath]
    - Difficulty: 2.7
    - CPU time limit: 2 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Vertex count: $1 \le n \le 150$; Edge count: $0 \le m \le 5 \times 10^{3}$.
    - Edge weights: $-10^{3} \le w_i \le 10^{3}$. *)

(** ** Examples *)

(** - Input convention: Per case: vertex, edge and query counts; weighted directed edges; vertex-pair queries; 0 0 0 ends input.
    - Output convention: One minimum distance, Impossible or -Infinity per query; a blank line separates cases. *)
(* Input:
4 3 4
0 1 2
1 2 2
3 3 1
0 2
1 2
3 0
3 3
2 1 2
0 1 100
0 1
1 0
0 0 0
Output:
4
2
Impossible
0

100
Impossible
*)

(** ** [@hide] Environment *)

(* @function        allpairspath
   @signature       uint -> array (uint * uint * sint)
                    -> array (array (answer sint))
   @math_signature  N -> list (N * N * Z) -> list (list (answer Z))
   @summary         [allpairspath node_count edges] takes a directed graph with vertices
                    numbered from zero and [(source, destination, weight)]
                    edge records. The result at row $u$, column $v$ describes
                    walks from $u$ to $v$: [Distance distance] gives their
                    minimum cost, [Impossible] means there is no such walk,
                    and [NegInfinity] means their costs are unbounded below.
                    It runs in at most $c_1 (n + 1) (n + m + 1) (\log_2 (n + m) + 1) + c_2$ steps of the cost model on a valid input,
                    $n$ the number of nodes and $m$ of edges (Johnson's
                    algorithm: one Bellman-Ford pass in $nm$, then $n$ runs
                    of Dijkstra with a binary heap), for two constants $c_1,c_2$.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope Z_scope.

(** ** Definitions *)

(** A shortest-path result: a finite distance, an unreachable destination, or costs
    unbounded below. Distances use [sint] on the machine side and [Z] on the
    mathematical side. *)
Inductive answer (A : Type) : Type :=
  | Impossible : answer A
  | NegInfinity : answer A
  | Distance : A -> answer A.

(** [@hide] Constructor argument declarations. *)
Arguments Impossible {A}.
Arguments NegInfinity {A}.
Arguments Distance {A} _.

(** [@hide] A machine answer represents a math answer :
    the same case, and a represented distance. *)
Instance repr_answer A M `{Repr A M} : Repr (answer A)
  (answer M) :=
  fun machine math =>
    match machine, math with
    | Impossible, Impossible => True
    | NegInfinity, NegInfinity => True
    | Distance machine_distance, Distance math_distance =>
        repr machine_distance math_distance
    | _, _ => False
    end.

(** [@hide] The cost translation of [answer], for the bound below. *)
Elpi complexity answer.

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The entry at zero-based index [k] in [l], or [Impossible] beyond the end. *)
Definition get_list_answer (l : list (answer Z))
  (k : N) : answer Z :=
  nth (N.to_nat k) l Impossible.
(** The row at the given position, or an empty list
    beyond the matrix. *)
Definition get_list_row (rows : list (list (answer Z)))
  (node : N) : list (answer Z) :=
  nth (N.to_nat node) rows [].

(** [node] is a valid zero-based vertex index below [node_count]. *)
Definition vertex (node_count node : N) : Prop :=
  (node < node_count)%N.

(** A directed edge is a [(source, target, weight)] tuple. *)
Definition edge_record := (N * N * Z)%type.

(** The input contains a directed edge from [source] to [target] with weight
    [weight]. *)
Definition edge (edges : list edge_record) (source target : N) (weight : Z) : Prop :=
  In (source, target, weight) edges.

(** [walk edges source target cost] means that
    a directed walk from [source] to [target] has total weight [cost], using the
    given edges. Vertices and edges may repeat; an
    empty walk has weight zero. *)
Inductive walk (edges : list edge_record) (source : N) : N -> Z -> Prop :=
  | walk_refl : walk edges source source 0
  | walk_step : forall node next weight cost,
      walk edges source node cost ->
      edge edges node next weight ->
      walk edges source next (cost + weight).

(** Some walk leads from [source] to [target]. *)
Definition reachable (edges : list edge_record) (source target : N) : Prop :=
  exists cost, walk edges source target cost.

(** [distance] is attained by a walk from [source] to [target], and no such walk has
    smaller weight. *)
Definition shortest_distance (edges : list edge_record) (source target : N)
  (distance : Z) : Prop :=
  walk edges source target distance /\
  forall cost, walk edges source target cost -> distance <= cost.

(** For every integer bound, some walk from [source] to [target] has weight below
    that bound. *)
Definition arbitrarily_short (edges : list edge_record) (source target : N) : Prop :=
  forall bound, exists cost, walk edges source target cost /\ cost < bound.

(** [@inside allpairspath_correct] Input constraints based on the Kattis problem bounds, within which the implementation's correctness is guaranteed. *)
Record valid_input (node_count : N) (edges : list edge_record) : Prop := {
  (* 1 <= n <= 150, n the number of nodes *)
  vi_n : (1 <= node_count <= 150)%N;
  (* 0 <= m <= 5 * 10^3, m the number of edges *)
  vi_m : (len edges <= 5000)%N;
  (* Each edge connects two vertices and has weight between -10^3 and 10^3. *)
  vi_edges : forall source target weight, edge edges source target weight ->
    vertex node_count source /\ vertex node_count target /\
    -1000 <= weight <= 1000;
}.

(** Classify walks from [source] to [target] by their minimum distance, absence, or
    weights unbounded below. *)
Definition answer_of (edges : list edge_record) (source target : N)
  (pair_answer : answer Z) : Prop :=
  match pair_answer with
  | Impossible =>
      ~ reachable edges source target
  | NegInfinity =>
      arbitrarily_short edges source target
  | Distance distance =>
      shortest_distance edges source target distance
  end.

(** ** Correctness *)

(** [@requirement]
    The output is a square matrix indexed by source row and destination column,
    both zero-based. Each entry gives the minimum walk cost, or identifies an
    unreachable pair or a cost unbounded below. *)
Definition allpairspath_spec (node_count : N)
  (edges : list edge_record)
  (output : list (list (answer Z))) : Prop :=
  len output = node_count /\
  forall source, vertex node_count source ->
    len (get_list_row output source) = node_count /\
    forall target, vertex node_count target ->
      answer_of edges source target (get_list_answer (get_list_row output source) target).

(** ** Complexity *)

(** [@requirement] Runs in $O((V+1)(V+E+1)\log(V+E+2))$ steps, where $V$ is the number of nodes and $E$ the number of edges. *)
Definition allpairspath_time_spec (c1 c2 n_node_count n_edges steps : nat) : Prop :=
  (steps <= c1 * ((n_node_count + 1) * (n_node_count + n_edges + 1) * (Nat.log2 (n_node_count + n_edges) + 1)) + c2)%nat.

(** ** Interface *)

(** Find the minimum walk cost between every pair of vertices in a directed weighted graph,
    distinguishing unreachable pairs and costs unbounded below by negative cycles.
    The function returns all vertex pairs; the Kattis text interface selects
    the requested entries from this matrix.
    - Input [node_count]: Number of graph vertices.
    - Input [edges]: Directed [(source, destination, weight)] records.
    - Output [output]: A [node_count] by [node_count] matrix with zero-based source rows and destination columns. [Distance distance] gives the minimum cost, [Impossible] denotes no walk, and [NegInfinity] denotes costs unbounded below. *)
Program allpairspath : uint -> array (uint * uint * sint) -> array (array (answer sint)).

(** [@example allpairspath]
    - Sample: 1
    - Case: 1
    - Input [node_count]: 4
    - Input [edges]: [(0%N, 1%N, 2%Z); (1%N, 2%N, 2%Z); (3%N, 3%N, 1%Z)]
    - Output [output]: [[Distance 0; Distance 2; Distance 4; Impossible]; [Impossible; Distance 0; Distance 2; Impossible]; [Impossible; Impossible; Distance 0; Impossible]; [Impossible; Impossible; Impossible; Distance 0]]%Z
*)

(** [@example allpairspath]
    - Sample: 1
    - Case: 2
    - Input [node_count]: 2
    - Input [edges]: [(0%N, 1%N, 100%Z)]
    - Output [output]: [[Distance 0; Distance 100]; [Impossible; Distance 0]]%Z
*)

(** ** Bridge *)

(** [@requirement allpairspath_spec] [@fold full
    correctness statement] On valid represented inputs,
    the program returns a represented output satisfying
    [allpairspath_spec]. *)
Specification allpairspath_correct :
  forall (node_count : N) (edges : list edge_record)
         (node_count_int : uint) (edges_arr : array (uint * uint * sint)),
  valid_input node_count edges -> repr node_count_int node_count -> repr edges_arr edges ->
  exists output : list (list (answer Z)),
    repr (allpairspath node_count_int edges_arr) output /\ allpairspath_spec node_count edges output.

(** ** Complexity *)

(** [@hide] [allpairspath_cost] is the cost translation of [allpairspath] (the judge
    recomputes it and compares) ... *)
Complexity allpairspath_cost for allpairspath.

(** [@fold complexity bound] ... and runs in at most $c_1 (n + 1) (n + m + 1) (\log_2 (n + m) + 1) + c_2$ steps of the cost model on a valid input, $n$ the number of nodes and $m$ of edges (Johnson's algorithm: one Bellman-Ford pass in $nm$, then $n$ runs of Dijkstra with a binary heap), for two constants
    quantified before the inputs, on every valid input. [@requirement allpairspath_time_spec] *)
Specification allpairspath_time : exists c1 c2 : nat,
  forall (node_count : N) (edges : list edge_record)
         (node_count_int : uint) (edges_arr : array (uint * uint * sint)),
  valid_input node_count edges -> repr node_count_int node_count -> repr edges_arr edges ->
  allpairspath_time_spec c1 c2 (size node_count_int) (size edges_arr)
    (cost2 allpairspath_cost node_count_int edges_arr).

(** [@hide] The kernel primitives (int, array, float,
    string) and their axioms. *)
Allowed Primitive Axioms.
