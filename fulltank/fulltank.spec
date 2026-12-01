(** * Full Tank? *)

(** ** Description *)

(** Find the cheapest route in a road network with location-dependent fuel
    prices and a specified tank capacity. Start with an empty tank, buy
    whole fuel units, and consume one unit per unit of distance.

    [@kattis fulltank]
    - Difficulty: 4.1
    - CPU time limit: 2 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Vertex count: $1 \le n \le 10^{3}$; at most $10^{4}$ roads; Query count: $1 \le q \le 100$.
    - Fuel prices, road lengths and tank capacities are integers satisfying
      $1 \le x \le 100$. *)

(** ** Examples *)

(** - Input convention: Graph size, fuel prices and weighted roads, followed by capacity-source-destination queries.
    - Output convention: One minimum fuel cost per query, or impossible if no feasible route exists. *)
(* Input:
5 5
10 10 20 12 13
0 1 9
0 2 8
1 2 1
1 3 11
2 3 7
2
10 0 3
20 1 4
Output:
170
impossible
*)

(** ** [@hide] Environment *)
(* @function        fulltank
   @signature       uint -> array uint -> array (uint * uint * uint) ->
                    array uint -> array uint -> array uint -> array (option uint)
   @math_signature  N -> list N -> list (N * N * N) -> list N -> list N -> list N -> list (option N)
   @summary         [fulltank city_count prices roads capacities starts goals]: [city_count]
                    cities with fuel prices [prices], the two-way roads
                    given as [(u, v, fuel_used)] records,
                    and the queries whose capacities, starts and goals are given
                    at corresponding indices in [capacities], [starts] and
                    [goals]. An answer is [Some price] when [price] is the
                    cheapest trip cost for that query with a car
                    that starts empty, burns one unit of fuel per unit of
                    distance and buys whole units of fuel at the price of
                    the city it is in; [None] ("impossible") when there is
                    no such trip.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray.
From StdGalilei Require Import repr.
Import ListNotations.
Open Scope N_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The entry at zero-based index [j] in [l], or zero beyond the end. *)
Definition get (l : list N) (j : N) : N :=
  nth (N.to_nat j) l 0.

(** A road [(u, v, fuel)] between two cities, with [fuel] units consumed in
    either direction. *)
Definition road_record := (N * N * N)%type.

(** A road from [u] to [v] consumes [distance] units of fuel. Either endpoint
    order in the input represents the same connection. *)
Definition road (roads : list road_record)
  (u v distance : N) : Prop :=
  In (u,v,distance) roads \/ In (v,u,distance) roads.

(** The three indices of [trip] are the starting city, the fuel already in
    the tank, and the total additional cost of reaching [goal]. The trip buys
    fuel and follows roads without exceeding capacity or running out of fuel. *)
Inductive trip
  (prices : list N) (roads : list road_record)
  (capacity goal : N) : N -> N -> N -> Prop :=
  | trip_arrive : forall fuel,
      trip prices roads
        capacity goal goal fuel 0
  | trip_drive : forall city fuel bought next_city distance price,
      fuel + bought <= capacity ->
      road roads city next_city distance ->
      distance <= fuel + bought ->
      trip prices roads
        capacity goal next_city
        (fuel + bought - distance) price ->
      trip prices roads
        capacity goal city fuel
        (get prices city * bought + price).

(** [price] is the minimum cost of a trip from [start] to [goal], starting with an
    empty tank. *)
Definition cheapest
  (prices : list N) (roads : list road_record)
  (capacity start goal price : N) : Prop :=
  trip prices roads capacity goal start 0 price /\
  forall price',
    trip prices roads capacity goal start 0
      price' ->
    price <= price'.

(** [@inside fulltank_correct] Bounds on cities, fuel prices, roads, and queries. *)
Record valid_input (city_count : N)
  (prices : list N) (roads : list road_record)
  (capacities starts goals : list N) : Prop := {
  vi_n : 1 <= city_count <= 1000;
  vi_p_len : len prices = city_count;
  vi_p : Forall (fun price => 1 <= price <= 100) prices;
  vi_m : len roads <= 10000;
  vi_roads : Forall (fun '(u,v,d) => u < city_count /\ v < city_count /\ 1 <= d <= 100) roads;
  vi_q : 1 <= len capacities <= 100;
  vi_s_len : len starts = len capacities;
  vi_e_len : len goals = len capacities;
  vi_c : Forall (fun capacity => 1 <= capacity <= 100) capacities;
  vi_s : Forall (fun city => city < city_count) starts;
  vi_e : Forall (fun city => city < city_count) goals;
}.

(** A minimum feasible trip cost, or [None] exactly when no feasible trip exists. *)
Definition answer
  (prices : list N) (roads : list road_record)
  (capacity start goal : N) (result : option N) : Prop :=
  match result with
  | Some price =>
      cheapest prices roads
        capacity start goal
        price
  | None =>
      ~ exists price,
          trip prices roads
            capacity goal start 0
            price
  end.

(** ** Correctness *)

(** [@requirement]
    Each output entry is the minimum fuel cost of a feasible trip with the requested
    capacity and endpoints, starting with an empty tank, or [None] if no trip exists. *)
Definition fulltank_spec (city_count : N)
  (prices : list N) (roads : list road_record) (capacities starts goals : list N)
  (output : list (option N)) : Prop :=
  len output = len capacities /\
  forall i, i < len capacities ->
    answer prices roads (get capacities i)
      (get starts i) (get goals i) (nth (N.to_nat i) output None).

(** ** Interface *)

(** Find the cheapest route in a road network with location-dependent fuel prices and a
    specified tank capacity. Start with an empty tank, buy whole fuel units, and consume
    one unit per unit of distance.
    - Input [city_count]: Number of vertices in the road network.
    - Input [prices]: Fuel price per unit at each vertex.
    - Input [roads]: Undirected roads, each with two endpoints and fuel consumed.
    - Input [capacities]: Tank capacity for each query.
    - Input [starts]: Starting vertex for each query.
    - Input [goals]: Destination vertex for each query.
    - Output [output]: Each output entry is the minimum fuel cost of a feasible trip with the requested capacity and endpoints, starting with an empty tank, or [None] if no trip exists. *)
Program fulltank : uint -> array uint -> array (uint * uint * uint) ->
  array uint -> array uint -> array uint -> array (option uint).

(** [@example fulltank]
    - Sample: 1
    - Input [city_count]: 5
    - Input [prices]: [10; 10; 20; 12; 13]
    - Input [roads]: [(0, 1, 9); (0, 2, 8); (1, 2, 1); (1, 3, 11); (2, 3, 7)]%N
    - Input [capacities]: [10; 20]
    - Input [starts]: [0; 1]
    - Input [goals]: [3; 4]
    - Output [output]: [Some 170; None]
*)

(** ** Bridge *)

(** [@requirement fulltank_spec] [@fold full correctness statement] On
    valid represented inputs, [fulltank] returns a represented
    output satisfying [fulltank_spec]. *)
Specification fulltank_correct :
  forall (city_count : N)
         (prices : list N) (roads : list road_record)
         (capacities starts goals : list N)
         (city_count_int : uint)
         (prices_arr : array uint) (roads_arr : array (uint * uint * uint))
         (capacities_arr starts_arr goals_arr : array uint),
  valid_input city_count prices roads capacities starts goals ->
  repr city_count_int city_count ->
  repr prices_arr prices -> repr roads_arr roads ->
  repr capacities_arr capacities ->
  repr starts_arr starts ->
  repr goals_arr goals ->
  exists output : list (option N),
    repr (fulltank city_count_int prices_arr roads_arr capacities_arr starts_arr goals_arr) output /\
    fulltank_spec city_count prices roads capacities starts goals output.

(** [@hide] The kernel primitives (int, array, float, string) and their
    axioms. *)
Allowed Primitive Axioms.
