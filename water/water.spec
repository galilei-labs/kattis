(** * Water *)

(** ** Description *)

(** A water company sends water from its pumping station (station one) to
    a mansion (station two) through a network of stations and pipes. A pipe
    can carry water in either direction, up to its capacity. Intermediate
    stations pass on all the water they receive.

    Find the greatest amount of water the mansion can receive initially
    and after each improvement. An improvement permanently adds capacity
    between two stations, installing a pipe if necessary. Improvements
    accumulate: each answer includes all preceding increases.

    [@kattis water]
    - Difficulty: 3.9
    - CPU time limit: 2 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Vertex count: $2 \le n \le 100$; at most $n(n-1)/2$ initial edges.
    - Update count: $1 \le k \le 10^{4}$; initial capacities and capacity increases satisfy
      $1 \le c \le 10^{3}$.
    - Initial edges have distinct endpoint pairs. *)

(** ** Examples *)

(** - Input convention: Vertex, edge and update counts, followed by initial capacities and capacity-increase triples.
    - Output convention: Maximum flow from vertex 1 to 2 initially and after each update, one value per line. *)
(* Input:
3 2 1
1 3 10
2 3 1
2 3 15
Output:
1
10
*)

(** ** [@hide] Environment *)

(* @function        water
   @signature       uint -> array (uint * uint * uint) -> array (uint * uint * uint) -> array uint
   @math_signature  N -> list (N * N * N) -> list (N * N * N) -> list N
   @summary         [water station_count pipes improvements] takes [station_count]
                    stations numbered from one ($1$ is the pump, $2$ the mansion),
                    the initial pipes [(u, v, capacity)]
                    and the $k$ improvements [(u, v, added_capacity)]. Pipes carry water in either direction.
                    An improvement may connect stations that had no pipe.
                    It returns $k+1$ values: value $t$ is
                    the maximum flow from station $1$ to station $2$ after
                    the first $t$ improvements.
                    It runs in at most $c_1((n+1)^2(C+k+1)+p+1)+c_2$ steps
                    of the cost model on a valid input, with $n$ the number
                    of stations, $p$ of pipes, $k$ of improvements and $C$
                    the total capacity of the pipes and improvements
                    (summing the third field of each record): every augmentation raises the flow by at
                    least one unit, the flow never exceeds the total
                    capacity, and an augmentation is one breadth-first
                    search over the $n \times n$ residual table plus a walk.
                    The same constants $c_1$ and $c_2$ work for every valid input.
*)
From Stdlib Require Import ZArith NArith List Bool Uint63
  PArray.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope N_scope.

(* Each "a b c" line supplies one pipe or improvement record. *)

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The entry at zero-based index [j] in [l], or zero beyond the end. *)
Definition get (l : list N) (j : N) : N :=
  nth (N.to_nat j) l 0.

(** [node] is a valid one-based station number. *)
Definition station (station_count node : N) : Prop :=
  1 <= node <= station_count.

(** The sum of [term] over zero-based indices below [count]. *)
Fixpoint sum_below (term : N -> N) (count : nat) : N :=
  match count with
  | O => 0
  | S count' => sum_below term count' + term
    (N.of_nat count')
  end.

(** A record [(a, b, amount)] for an undirected connection: [amount] is the
    initial capacity for a pipe or the capacity added by an improvement. *)
Definition pipe_record := (N * N * N)%type.

(** The pipe or improvement at zero-based index [j], or [(0, 0, 0)] if
    absent. The default contributes no capacity. *)
Definition pipe_at (pipes : list pipe_record) (j : N) := nth (N.to_nat j) pipes (0, 0, 0).

(** Parallel pipes contribute additively in either direction. *)
Definition cap_upto (pipes : list pipe_record) (count u v : N) : N :=
  sum_below (fun j => let '(a, b, c) := pipe_at pipes j in
    if (a =? u) && (b =? v)
      || (a =? v) && (b =? u)
    then c else 0)
    (N.to_nat count).

(** Capacity between two stations after adding the first [applied]
    improvements to the initial pipes. Later improvements do not count yet. *)
Definition capacity (pipes improvements : list pipe_record)
  (applied u v : N) : N :=
  cap_upto pipes (len pipes) u v + cap_upto improvements applied u v.

(** The sum of [term] over one-based station indices from one through [count]. *)
Fixpoint sum_stations (term : N -> Z) (count : nat) : Z :=
  match count with
  | O => 0%Z
  | S count' =>
    (sum_stations term count' + term (N.of_nat count))%Z
  end.

(** The net flow leaving station [node]. *)
Definition net_out (station_count : N) (flow : N -> N -> Z)
  (node : N) : Z :=
  sum_stations (flow node) (N.to_nat station_count).

(** [flow] assigns an antisymmetric net flow to each pair of stations, respecting
    capacity bounds and conserving flow at every station except source one and sink
    two. *)
Definition is_flow (station_count : N)
  (capacity_of : N -> N -> N) (flow : N -> N -> Z) : Prop :=
  (forall node other, station station_count node ->
     station station_count other ->
     flow node other = (- flow other node)%Z) /\
  (forall node other, station station_count node ->
     station station_count other ->
     (flow node other <= Z.of_N (capacity_of node other)) %Z) /\
  (forall node, station station_count node -> node <> 1 ->
    node <> 2 ->
     net_out station_count flow node = 0%Z).

(** Some valid flow attains [amount] at the sink, and no valid flow attains a
    greater amount. *)
Definition max_flow (station_count : N) (capacity_of : N -> N -> N)
  (amount : N) : Prop :=
  (exists flow, is_flow station_count capacity_of flow /\
     net_out station_count flow 1 = Z.of_N amount) /\
  (forall flow, is_flow station_count capacity_of flow ->
     (net_out station_count flow 1 <= Z.of_N amount)%Z).

(** A pipe or improvement names two of the [n] stations in increasing
    ID order, with an amount between $1$ and $1000$ inclusive. *)
Definition valid_pipe (n : N) (row : pipe_record) : Prop :=
  let '(a, b, c) := row in 1 <= a < b /\ b <= n /\ 1 <= c <= 1000.

(** [@inside water_correct] Bounds on the network and its improvements. *)
Record valid_input (station_count : N)
  (pipes improvements : list pipe_record) : Prop := {
  vi_n : 2 <= station_count <= 100;
  vi_p : len pipes <= station_count * (station_count - 1) / 2;
  vi_k : 1 <= len improvements <= 10000;
  vi_pipes : Forall (valid_pipe station_count) pipes;
  (* [fst] selects the endpoint pair of each initial pipe. There is at most one
     initial pipe between two stations, but improvements may repeat a pair. *)
  vi_distinct : NoDup (map fst pipes);
  vi_improvements : Forall (valid_pipe station_count) improvements;
}.

(** ** Correctness *)

(** [@requirement] Maximum flow initially and after each successive improvement. *)
Definition water_spec (station_count : N) (pipes improvements : list pipe_record)
    (output : list N) : Prop :=
  len output = len improvements + 1 /\
  forall t, t < len output -> max_flow station_count (capacity pipes improvements t) (get output t).

(** ** Complexity *)

(** [@requirement] Runs in $O((V+1)^2(C+A+q+1)+E)$ steps, where $V$ is the station count, $E$ the initial pipe count, $q$ the number of improvements, $C$ the sum of initial pipe capacities, and $A$ the sum of improvement amounts. *)
Definition water_time_spec (c1 c2 n_station_count total_pipe_capacities total_improvement_amounts n_improvements n_pipes steps : nat) : Prop :=
  (steps <= c1 * ((n_station_count + 1) * (n_station_count + 1) * (total_pipe_capacities + total_improvement_amounts + n_improvements + 1) + n_pipes + 1) + c2)%nat.

(** Sum the capacities or increases in [rows], counting each undirected
    record once. The time bound uses this sum to bound flow increases. *)
Definition total_amount (rows : list pipe_record) : nat :=
  N.to_nat (sum_below (fun j => snd (pipe_at rows j)) (List.length rows)).

(** ** Interface *)

(** Maximize water delivered from pumping station one to mansion station two,
    initially and after each permanent pipe-capacity improvement.
    - Input [station_count]: Number of water stations.
    - Input [pipes]: Original pipes as [(u, v, capacity)],
      with capacity usable in either direction.
    - Input [improvements]: Capacity increases as [(u, v, amount)]. The stations need not already be connected by a pipe.
    - Output [output]: Maximum water delivery initially, then after each improvement in order, including all increases so far. *)
Program water : uint -> array (uint * uint * uint) -> array (uint * uint * uint) -> array uint.

(** [@example water]
    - Sample: 1
    - Input [station_count]: 3
    - Input [pipes]: [(1,3,10); (2,3,1)]%N
    - Input [improvements]: [(2,3,15)]%N
    - Output [output]: [1; 10]
*)

(** ** Bridge *)

(** [@requirement water_spec] [@fold full correctness
    statement] On valid represented inputs, the program
    returns a represented [output] satisfying
    [water_spec]. *)
Specification water_correct :
  forall (n : N) (pipes improvements : list pipe_record)
         (xn : uint) (xp xi : array (uint * uint * uint)),
  valid_input n pipes improvements ->
  repr xn n -> repr xp pipes ->
  repr xi improvements ->
  exists output : list N,
    repr (water xn xp xi) output /\ water_spec n pipes improvements output.

(** ** Complexity *)

(** [@hide] [water_cost] is the cost translation of [water] (the judge
    recomputes it and compares) ... *)
Complexity water_cost for water.

(** [@fold complexity bound] ... and runs in at most
    $c_1((n+1)^2(C+k+1)+p+1)+c_2$ cost-model steps, where $n$ is the number of
    stations, $p$ the number of pipes, $k$ the number of improvements and $C$
    the total capacity of the pipes and improvements (the sum of their third
    fields). Each augmentation raises the flow by at least one unit, and the
    flow never exceeds $C$. An augmentation uses one breadth-first search over
    the $n\times n$ residual table plus a walk. The same constants $c_1$ and
    $c_2$ work for every valid input. [@requirement water_time_spec] *)
Specification water_time : exists c1 c2 : nat,
  forall (n : N) (pipes improvements : list pipe_record)
         (xn : uint)
         (xp xi : array (uint * uint * uint)),
  valid_input n pipes improvements ->
  repr xn n -> repr xp pipes ->
  repr xi improvements ->
  water_time_spec c1 c2 (size xn) (total_amount pipes) (total_amount improvements)
    (size xi) (size xp) (cost3 water_cost xn xp xi).

(** [@hide] The permitted kernel primitives and their
    axioms. *)
Allowed Primitive Axioms.
