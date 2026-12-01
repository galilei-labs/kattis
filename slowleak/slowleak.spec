(** * Slow Leak *)

(** ** Description *)

(** Ride a bicycle from school to home with a slowly leaking tire. A full
    tire lets you travel at most the given distance before it goes flat.
    Start with a full tire at school and refill it at any listed repair
    station along the way. Roads connect intersections in either direction.
    Find the shortest trip that reaches home without becoming stranded, or
    report that none exists. Reaching a station or home exactly as the tire
    goes flat is allowed.

    [@kattis slowleak]
    - Difficulty: 5.0
    - CPU time limit: 5 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Vertex count: $2 \le n \le 500$; road count: $1 \le m \le n(n-1)/2$, with no repeated pair.
    - Refill vertices are distinct and exclude the endpoints.
    - Positive road lengths, travel range and any feasible minimum total
      distance are below $2^{31}$. *)

(** ** Examples *)

(** - Input convention: Vertex/edge/refill counts and distance limit, refill vertices, then weighted undirected edges.
    - Output convention: Minimum feasible route length from vertex 1 to n, or stuck. *)
(* Input:
6 7 2 4
2 5
1 2 4
1 3 5
2 3 3
3 4 2
3 5 1
4 6 4
5 6 4
Output:
12
*)

(** ** [@hide] Environment *)

(* @function        slowleak
   @signature       uint -> uint -> array uint -> array (uint * uint * uint) -> option uint
   @math_signature  N -> N -> list N -> list (N * N * N) -> option N
   @summary         [slowleak intersection_count tire_range stations
                    roads] is the length of the
                    shortest trip from intersection 1 (school) to
                    intersection [intersection_count] (home) along roads given
                    as [(u, v, length)] records,
                    ridden in either direction, in which
                    the distance ridden since the last refill never exceeds
                    tire_range; the tire is refilled at the school and at
                    the repair stations.  None ("stuck") when no such trip
                    exists.
                    It runs in at most $c_1(n^3+m+t^2+1)+c_2$ cost-model steps
                    on a valid input, where $n$ is the number of intersections,
                    $m$ the number of roads, and $t$ the number of refill stations,
                    for two constants $c_1,c_2$.
*)
From Stdlib Require Import ZArith NArith List Uint63 PArray.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope N_scope.

(* Intersections are numbered from one, with [intersection_count] in total.
   Each road line "i j k" gives endpoints $i$ and $j$ and length $k$. *)

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The entry at zero-based index [e] in [l], or zero beyond the end. *)
Definition get (l : list N) (e : N) : N :=
  nth (N.to_nat e) l 0.

(** A road [(u, v, length)] between intersections [u] and [v], with the same
    length in either direction. *)
Definition road_record := (N * N * N)%type.

(** A road can be travelled in either direction. *)
Definition road (roads : list road_record)
  (u v distance : N) : Prop :=
  In (u,v,distance) roads \/ In (v,u,distance) roads.

(** Walks accumulate road lengths. *)
Inductive walk (roads : list road_record)
  : N -> N -> N -> Prop :=
  | walk_nil : forall start,
      walk roads start start 0
  | walk_cons : forall start next finish step_length rest_length,
      road roads start next step_length ->
      walk roads next finish rest_length ->
      walk roads start finish
        (step_length + rest_length).

(** The tire can be refilled at [intersection]: either the school or a listed repair
    station. *)
Definition refill (stations : list N) (intersection : N) :
  Prop :=
  intersection = 1 \/ In intersection stations.

(** [trip start distance]: leaving start with a full
    tire, home ([intersection_count]) is reached after a
    total length distance, each stretch between two
    refills, or from the last [refill] to home, being at
    most [tire_range] (arriving exactly as the tire goes
    flat is fine). *)
Inductive trip (intersection_count tire_range : N)
  (stations : list N) (roads : list road_record) : N -> N -> Prop :=
  | trip_home : forall start distance,
      walk roads start intersection_count
        distance ->
      distance <= tire_range ->
      trip intersection_count tire_range stations
        roads start distance
  | trip_refill : forall start station distance distance',
      walk roads start station distance ->
      distance <= tire_range -> refill stations station ->
      trip intersection_count tire_range stations
        roads station distance' ->
      trip intersection_count tire_range stations
        roads start (distance + distance').

(** [distance] is the minimum length of a feasible trip from the school to home. *)
Definition shortest (intersection_count tire_range : N)
  (stations : list N) (roads : list road_record)
  (distance : N) : Prop :=
  trip intersection_count tire_range stations roads 1 distance /\
  forall distance',
    trip intersection_count tire_range stations roads 1 distance' ->
    distance <= distance'.

(** [@inside slowleak_correct] Bounds on intersections, refill stations, and roads. *)
Record valid_input (n tire_range : N)
  (stations : list N) (roads : list road_record) : Prop := {
  vi_n : 2 <= n <= 500;
  vi_m : 0 < len roads <= n * (n - 1) / 2;
  vi_t : 0 < len stations < n;
  vi_d : 0 < tire_range < 2 ^ 31;
  vi_st : Forall (fun station => 2 <= station <= n - 1)
    stations;
  vi_st_unique : NoDup stations;
  vi_roads : Forall (fun '(u,v,d) =>
    1 <= u /\ u < v <= n /\ 0 < d < 2 ^ 31) roads;
  (* [fst] selects both endpoints of each road, listed in increasing order.
     There is at most one road between any two intersections. *)
  vi_simple : NoDup (map fst roads);
  (* If a feasible trip exists, its minimum distance fits in a positive
     signed 32-bit integer. This guarantee is only about the optimal answer. *)
  vi_answer : forall distance, shortest n tire_range stations roads distance -> 0 < distance < 2 ^ 31;
}.

(** ** Correctness *)

(** [@requirement] The shortest feasible trip, or [None] if no feasible trip exists. *)
Definition slowleak_spec n tire_range stations roads (output : option N) : Prop :=
  match output with
  | Some distance => shortest n tire_range stations roads distance
  | None => forall distance, ~ trip n tire_range stations roads 1 distance
  end.

(** ** Complexity *)

(** [@requirement] Runs in $O(V^3+E+S^2+1)$ steps, where $V$ is the intersection count, $E$ the road count, and $S$ the number of repair stations. *)
Definition slowleak_time_spec (c1 c2 n_intersection_count n_roads n_stations steps : nat) : Prop :=
  (steps <= c1 * (n_intersection_count * n_intersection_count * n_intersection_count + n_roads + n_stations * n_stations + 1) + c2)%nat.

(** ** Interface *)

(** Find the shortest bicycle trip from school (intersection one) to home
    (the last intersection), refilling the leaking tire at repair stations.
    Start with a full tire; each stretch between refills or to home must be
    no longer than [tire_range].
    - Input [intersection_count]: Number of road intersections, including school and home.
    - Input [tire_range]: Distance a full tire lasts, with equality allowed.
    - Input [stations]: Intersections with tire-refilling stations.
    - Input [roads]: One [(u, v, length)] tuple per undirected road.
    - Output [output]: [Some] shortest feasible trip length, or [None] exactly when home cannot be reached without becoming stranded. *)
Program slowleak :
  uint -> uint -> array uint -> array (uint * uint * uint) ->
  option uint.

(** [@example slowleak]
    - Sample: 1
    - Input [intersection_count]: 6
    - Input [tire_range]: 4
    - Input [stations]: [2; 5]
    - Input [roads]: [(1, 2, 4); (1, 3, 5); (2, 3, 3); (3, 4, 2); (3, 5, 1); (4, 6, 4); (5, 6, 4)]%N
    - Output [output]: Some 12
*)

(** ** Bridge *)

(** [@requirement slowleak_spec] [@fold full correctness
    statement] On valid represented inputs, the program
    returns a represented [output] satisfying
    [slowleak_spec]. *)
Specification slowleak_correct :
  forall (intersection_count tire_range : N)
         (stations : list N) (roads : list road_record)
         (intersection_count_int tire_range_int : uint)
         (stations_arr : array uint) (roads_arr : array (uint * uint * uint)),
  valid_input intersection_count tire_range stations roads ->
  repr intersection_count_int intersection_count ->
  repr tire_range_int tire_range ->
  repr stations_arr stations ->
  repr roads_arr roads ->
  exists output : option N,
    repr (slowleak intersection_count_int tire_range_int stations_arr roads_arr) output /\
    slowleak_spec intersection_count tire_range stations roads output.

(** ** Complexity *)

(** [@hide] [slowleak_cost] is the cost translation of [slowleak] (the judge
    recomputes it and compares) ... *)
Complexity slowleak_cost for slowleak.

(** [@fold complexity bound] ... and runs in at most $c_1(n^3+m+t^2+1)+c_2$
    cost-model steps, where $n$ is the number of intersections, $m$ the number
    of roads, and $t$ the number of refill stations, for two constants
    quantified before the inputs, on every valid input. [@requirement slowleak_time_spec] *)
Specification slowleak_time : exists c1 c2 : nat,
  forall (intersection_count tire_range : N)
         (stations : list N) (roads : list road_record)
         (intersection_count_int tire_range_int : uint)
         (stations_arr : array uint) (roads_arr : array (uint * uint * uint)),
  valid_input intersection_count tire_range stations roads ->
  repr intersection_count_int intersection_count ->
  repr tire_range_int tire_range ->
  repr stations_arr stations ->
  repr roads_arr roads ->
  slowleak_time_spec c1 c2 (size intersection_count_int) (size roads_arr) (size stations_arr)
    (cost4 slowleak_cost intersection_count_int tire_range_int stations_arr roads_arr).

(** [@hide] The permitted kernel primitives and their
    axioms. *)
Allowed Primitive Axioms.
