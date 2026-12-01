(** * Road Times *)

(** ** Description *)

(** Given a road network and observed journey durations, find the minimum
    and maximum possible duration of each queried journey. All journeys use
    their unique shortest-distance route, and each road has a fixed unknown
    speed between 30 and 60 km/h consistent with the observations.

    [@kattis roadtimes]
    - Difficulty: 6.9
    - CPU time limit: 5 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Vertex count: $1 \le n \le 30$ and at most $100$ roads.
    - Road lengths: $1 \le d_i \le 10^{3}$ km; speeds: $30 \le v_i \le 60$ km/h.
    - Observation count: $1 \le r \le 100$ and Query count: $1 \le q \le 100$; each pair has a unique
      shortest-distance route.
    - Some assignment of road speeds is consistent with all observations. *)

(** ** Examples *)

(** - Input convention: Distance matrix, observed source-destination-duration triples, then source-destination queries.
    - Output convention: Query endpoints followed by the tight lower and upper travel-time bounds. *)
(* Input:
3
0 50 -1
55 0 40
-1 40 0
1
0 2 120
3
0 1
1 2
1 0
Output:
0 1 50.0 80.0
1 2 40.0 70.0
1 0 55.0 110.0
*)

(** ** [@hide] Environment *)

(* @function        roadtimes
   @signature       array (array sint) -> array (observation uint) ->
                    array (uint * uint) -> array (float * float)
   @math_signature  list (list Z) -> list (observation N) -> list (N * N) -> list (R * R)
   @summary         [roadtimes distances observations queries]: [distances] is
                    the road-length matrix in kilometres ($-1$ means no road). Observations give
                    records with a source, destination, and observed minutes;
                    queries give [(source, destination)]. Each journey uses its unique shortest-distance
                    route, with a fixed unknown speed between $30$ and $60$ km/h
                    on each road.
                    Each answer gives the least and greatest possible durations
                    in minutes consistent with the deliveries, each within
                    absolute or relative error $10^{-6}$. The harness prints each query's
                    source and destination before its duration bounds.
*)
From Stdlib Require Import ZArith NArith List Uint63 PArray
  Floats Reals.
From StdGalilei Require Import repr.
Import ListNotations.
Open Scope N_scope.

(* Cities are numbered $0$ through $n-1$. Each delivery and query line
   supplies one record. A delivery time is a [uint]: the statement gives
   integer minutes, and a consistent delivery time ([vi_consistent]) is
   never negative. *)

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The entry at zero-based index [k] in [l], or zero beyond the end. *)
Definition get_list_N (l : list N) (k : N) : N :=
  nth (N.to_nat k) l 0.

(** The matrix entry at zero-based row [i] and column [j]. *)
Definition entry (distances : list (list Z)) (i j : N) : Z
  :=
  nth (N.to_nat j) (nth (N.to_nat i) distances []) 0%Z.

(** An input road leads from [source] to [destination]. Roads are directed. *)
Definition road (distances : list (list Z))
  (source destination : N) : Prop :=
  source < len distances /\ destination < len distances /\
  (0 < entry distances source destination)%Z.

(** The number of roads: the positive values of the
    matrix. *)
Definition road_count (distances : list (list Z)) : N :=
  len (filter (fun value => Z.ltb 0 value) (concat distances)).

(** [route distances source destination cities] means that [cities] lists a
    directed route from [source] to [destination] in the road matrix [distances],
    with a road between every consecutive pair. *)
Inductive route (distances : list (list Z)) : N -> N -> list
  N -> Prop :=
| route_here : forall source, source < len distances ->
    route distances source source [source]
| route_step : forall source next destination cities,
    road distances source next -> route distances next destination cities ->
    route distances source destination (source :: cities).

(** The total road distance along [cities], in kilometres. *)
Fixpoint distance (distances : list (list Z)) (cities : list N ) : Z :=
  match cities with
  | city :: (next :: _) as rest =>
      (entry distances city next + distance distances rest)%Z
  | _ => 0%Z
  end.

(** The route has minimum total road distance between its endpoints. *)
Definition shortest_route distances source destination
  cities : Prop :=
  route distances source destination cities /\
  forall cities', route distances source destination cities' ->
    (distance distances cities <= distance distances cities')%Z.

(** Exactly one route has minimum total road distance between the endpoints. *)
Definition unique_shortest_route distances source
  destination : Prop :=
  exists cities, shortest_route distances source destination cities /\
    forall cities', shortest_route distances source destination cities' ->
      cities' = cities.

(** The journey duration along [cities], in minutes, using the road speeds supplied
    by [speed] in kilometres per hour. *)
Fixpoint duration distances (speed : N -> N -> R)
  (cities : list N) : R :=
  match cities with
  | city :: (next :: _) as rest =>
      (60 * IZR (entry distances city next) / speed city next
       + duration distances speed rest)%R
  | _ => 0%R
  end.

(** Every [road] has a speed limit between 30 and 60
    km/h. *)
Definition speeds_ok distances (speed : N -> N -> R) : Prop
  :=
  forall source destination, road distances source destination ->
    (30 <= speed source destination <= 60)%R.

(** Every minimum-distance route from [source] to [destination] takes [minutes]
    minutes at the supplied road speeds. Valid inputs require the minimum-distance
    route to be unique. *)
Definition trip_takes distances speed source destination
  (minutes : R) : Prop :=
  forall cities, shortest_route distances source destination cities ->
    duration distances speed cities = minutes.

(** A past delivery with a source, destination, and observed
    duration in whole minutes. *)
Record observation (A : Type) := Observation {
  observation_source : A;
  observation_destination : A;
  observed_minutes : A;
}.

(** [@hide] Constructor and projection arguments. *)
Arguments Observation {A}.
Arguments observation_source {A}.
Arguments observation_destination {A}.
Arguments observed_minutes {A}.

(** [@hide] Machine observations represent each mathematical field. *)
Instance repr_observation : Repr (observation uint) (observation N) :=
  fun obs_int obs =>
    repr (observation_source obs_int) (observation_source obs) /\
    repr (observation_destination obs_int) (observation_destination obs) /\
    repr (observed_minutes obs_int) (observed_minutes obs).

(** Every observed duration must be reproduced by the same choice of speeds. *)
Definition matches_deliveries distances
  (observations : list (observation N)) speed : Prop :=
  Forall (fun obs => trip_takes distances speed
    (observation_source obs) (observation_destination obs)
    (IZR (Z.of_N (observed_minutes obs)))) observations.

(** The queried trip from [src] to [dst] can take [minutes] under a single
    choice of road speeds that respects the limits and fits every observation. *)
Definition possible distances observations src dst minutes : Prop :=
  exists speed, speeds_ok distances speed /\ matches_deliveries distances observations speed /\
    trip_takes distances speed src dst minutes.

(** Some choice of speeds consistent with all observations attains [minutes]
    for this trip, and no consistent choice yields a shorter duration. *)
Definition least_possible distances observations src dst minutes : Prop :=
  possible distances observations src dst minutes /\
  forall other, possible distances observations src dst other -> (minutes <= other)%R.

(** Some choice of speeds consistent with all observations attains [minutes]
    for this trip, and no consistent choice yields a longer duration. *)
Definition greatest_possible distances observations src dst minutes : Prop :=
  possible distances observations src dst minutes /\
  forall other, possible distances observations src dst other -> (other <= minutes)%R.

(** [approx] is within absolute or relative error $10^{-6}$ of [exact]. *)
Definition close (approx exact : R) : Prop :=
  (Rabs (approx - exact) <= / 1000000 \/
   Rabs (approx - exact) <= Rabs exact / 1000000)%R.

(** Both city indices are in range, and the shortest route by distance is
    unique. This fixes which roads the trip uses before speeds are considered. *)
Definition valid_route distances src dst : Prop :=
  src < len distances /\ dst < len distances /\ unique_shortest_route distances src dst.

(** [@inside roadtimes_correct] Bounds on the network, observed deliveries, and queries. *)
Record valid_input (distances : list (list Z))
  (observations : list (observation N)) (queries : list (N * N)) : Prop := {
  (* an integer n (1 <= n <= 30) indicating the number of
     cities *)
  vi_n : 1 <= len distances <= 30;
  (* n lines each containing n integers *)
  vi_rows : Forall (fun row => len row = len distances) distances;
  (* the distance from any city to itself is always 0 *)
  vi_diag : forall i, i < len distances -> entry distances i i = 0%Z;
  (* a value of -1 indicates there is no road ...; all
     other distances are positive and at most 10^3 *)
  vi_dist : forall i j, i < len distances -> j < len distances -> i <> j ->
    entry distances i j = (-1)%Z \/
      (1 <= entry distances i j <= 1000)%Z;
  (* there are at most 100 roads *)
  vi_roads : road_count distances <= 100;
  vi_r : 1 <= len observations <= 100;
  vi_q : 1 <= len queries <= 100;
  vi_observations : Forall (fun obs => valid_route distances
    (observation_source obs) (observation_destination obs)) observations;
  vi_queries : Forall (fun '(src, dst) => valid_route distances src dst) queries;
  vi_consistent : exists speed, speeds_ok distances speed /\ matches_deliveries distances observations speed;
}.

(** ** Correctness *)

(** [@requirement] Each answer approximates the tight lower and upper duration for its queried route. *)
Definition roadtimes_spec distances observations (queries : list (N * N)) (output : list (R * R)) : Prop :=
  len output = len queries /\
  forall j route, nth_error queries j = Some route ->
    let '(src, dst) := route in
    let '(lo, hi) := nth j output (0, 0)%R in
    exists least greatest,
      least_possible distances observations src dst least /\
      greatest_possible distances observations src dst greatest /\ close lo least /\ close hi greatest.

(** ** Interface *)

(** Given a road network and observed journey durations, find the minimum and maximum
    possible duration of each queried journey. All journeys use their unique
    shortest-distance route, and each road has a fixed unknown speed between 30 and 60 km/h
    consistent with the observations.
    - Input [distances]: Square matrix with zero-based source rows and destination columns. Positive entries are directed road lengths in kilometres; -1 denotes no road and diagonal entries are zero.
    - Input [observations]: Delivery records with source and destination cities (zero-based), and observed minutes.
    - Input [queries]: [(source, destination)] pairs with zero-based cities.
    - Output [output]: A pair [(minimum, maximum)] of travel times in minutes per query, in query order, approximating the tight bounds consistent with all observations within the specified tolerance. *)
Program roadtimes : array (array sint) -> array (observation uint) ->
  array (uint * uint) -> array (float * float).

(** [@example roadtimes]
    - Sample: 1
    - Input [distances]: [[0; 50; -1]; [55; 0; 40]; [-1; 40; 0]]%Z
    - Input [observations]: [Observation 0 2 120]%N
    - Input [queries]: [(0,1); (1,2); (1,0)]%N
    - Output [output]: [(50, 80); (40, 70); (55, 110)]%R
*)

(** ** Bridge *)

(** [@requirement roadtimes_spec] [@fold full correctness
    statement] On valid represented inputs, the program
    returns a represented [output] satisfying
    [roadtimes_spec]. *)
Specification roadtimes_correct :
  forall (distances : list (list Z)) (observations : list (observation N))
         (queries : list (N * N)) (distances_arr : array (array sint))
         (observations_arr : array (observation uint))
         (queries_arr : array (uint * uint)),
  valid_input distances observations queries ->
  repr distances_arr distances ->
  repr observations_arr observations ->
  repr queries_arr queries ->
  exists output : list (R * R),
    repr (roadtimes distances_arr observations_arr queries_arr) output /\
    roadtimes_spec distances observations queries output.

(** [@hide] The permitted kernel primitives and their
    axioms. *)
Allowed Primitive Axioms.

(** [@hide] The permitted kernel primitives and their
    axioms. *)
Allowed Axioms ClassicalDedekindReals.sig_forall_dec
  ClassicalDedekindReals.sig_not_dec Classical_Prop.classic
  FunctionalExtensionality.functional_extensionality_dep.
