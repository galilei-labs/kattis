(** * Communications Satellite *)

(** ** Description *)

(** Connect nonoverlapping circles with straight segments of minimum total
    length. Segments must join circle boundaries without crossing each other
    or entering any circle's interior.

    [@kattis communicationssatellite]
    - Difficulty: 2.9
    - CPU time limit: 3 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Circle count: $1 \le n \le 2 \times 10^{3}$ with no overlaps.
    - Integer center coordinates: $-10^{3} \le x_i, y_i \le 10^{3}$; radii: $1 \le r_i \le 100$. *)

(** ** Examples *)

(** - Input convention: Circle count, followed by one center-coordinate pair and radius per line.
    - Output convention: Minimum total connection length, with absolute or relative error below $10^{-6}$. *)
(* Input:
4
3 4 3
0 0 2
4 -2 2
9 4 1
Output:
2.47213595
*)

(** ** [@hide] Environment *)

(* @function        communicationssatellite
   @signature       array (sint * sint * uint) -> float
   @math_signature  list (Z * Z * N) -> R
   @summary         Dish $i$ has centre $(x_i,y_i)$ and radius $r_i$; no two dishes
                    overlap.  A compliant design is a set of straight beams,
                    each joining a point on the circumference of one dish to a
                    point on the circumference of a different dish, such that
                    no two beams share a point, no beam enters the interior
                    of a dish, and dishes and beams form one connected
                    structure.  The result is the minimum total beam length
                    of a compliant design, with absolute or relative error
                    below $10^{-6}$.
                    It runs in at most $c_1 (n + 1)^2 + c_2$ steps of the cost
                    model on a valid input, $n$ the number of antennas (Prim's
                    algorithm in its dense form), for two constants $c_1,c_2$.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray
  Floats Reals.
From Stdlib Require Import Relation_Operators.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope R_scope.

(* The coordinates are signed
  (sint), the radii positive
   (uint) ; all geometry is exact, in R. *)

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** A point in the plane. *)
Definition point : Type := R * R.

(** A beam is the segment between its two end points. *)
Definition beam : Type := point * point.

(** The squared Euclidean distance between two points. *)
Definition sqdist (location location' : point) : R :=
  (fst location - fst location') ^ 2 +
    (snd location - snd location') ^ 2.

(** The point lies on the closed beam segment. *)
Definition on_beam (segment : beam)
  (location : point) : Prop :=
  exists fraction, 0 <= fraction <= 1 /\
    location =
      (fst (fst segment) + fraction * (fst (snd segment) - fst (fst segment)),
       snd (fst segment) + fraction * (snd (snd segment) - snd (fst segment))).

(** The Euclidean length of the beam. *)
Definition beam_length (segment : beam) : R :=
  sqrt (sqdist (fst segment) (snd segment)).

(** The sum of all beam lengths in the design. *)
Fixpoint total_length (design : list beam) : R :=
  match design with
  | [] => 0
  | segment :: rest => beam_length segment + total_length rest
  end.

Section Dishes.

Variable dishes : list (Z * Z * N).

(** The index names an input dish. *)
Definition is_dish (i : N) : Prop :=
  (i < len dishes)%N.

(** The input record [(x, y, radius)] at zero-based dish index [i], or
    [(0, 0, 0)] if absent. Geometric constraints use valid dish indices. *)
Definition dish_at (i : N) := nth (N.to_nat i) dishes (0%Z, 0%Z, 0%N).

(** The centre of dish [i], with its integer coordinates embedded in the
    reals for geometric comparisons. *)
Definition centre (i : N) : point :=
  let '(x, y, _) := dish_at i in (IZR x, IZR y).

(** The radius of dish [i]. *)
Definition radius (i : N) : R := IZR (Z.of_N (snd (dish_at i))).

(** The point lies on the circumference of dish [i]. *)
Definition on_circle (i : N) (location : point) : Prop :=
  sqdist location (centre i) = radius i ^ 2.
(** The point lies strictly inside dish [i]. *)
Definition in_interior (i : N) (location : point) : Prop :=
  sqdist location (centre i) < radius i ^ 2.

(** Two different dishes may touch but not overlap. *)
Definition no_overlap : Prop :=
  forall i j, is_dish i -> is_dish j -> i <> j ->
    (radius i + radius j) ^ 2 <= sqdist (centre i)
      (centre j).

(** The beam endpoints lie on two different dishes. *)
Definition joins_two_dishes (segment : beam) : Prop :=
  exists i j, is_dish i /\ is_dish j /\ i <> j /\
    on_circle i (fst segment) /\ on_circle j (snd segment).

(** The two closed beam segments have no common point: they neither cross nor meet
    at an endpoint. *)
Definition apart (segment segment' : beam) : Prop :=
  forall location, on_beam segment location ->
    ~ on_beam segment' location.

(** The beam does not pass through any dish interior. *)
Definition occludes_no_dish (segment : beam) : Prop :=
  forall i location, is_dish i -> on_beam segment location ->
    ~ in_interior i location.

(** The two distinct dishes touch externally. *)
Definition touch (i j : N) : Prop :=
  i <> j /\ sqdist (centre i) (centre j) =
    (radius i + radius j) ^ 2.

(** The beam intersects the closed disk of dish [i]. *)
Definition meets (segment : beam) (i : N) : Prop :=
  exists location, on_beam segment location /\
    sqdist location (centre i) <= radius i ^ 2.

(** Dishes [i] and [j] are directly connected: they touch, or a single beam meets
    both. *)
Definition linked (design : list beam) (i j : N) : Prop :=
  is_dish i /\ is_dish j /\
  (touch i j \/
   exists segment, In segment design /\ meets segment i
     /\ meets segment j).

(** As beams never meet one another, dishes and beams
    form one connected structure exactly when every two
    dishes are related through [linked]. *)
Definition connected (design : list beam) : Prop :=
  forall i j, is_dish i -> is_dish j -> clos_refl_trans N
    (linked design) i j.

(** The beams join dishes without crossing or occlusion,
    and connect all dishes. *)
Definition compliant (design : list beam) : Prop :=
  Forall joins_two_dishes design
    /\ ForallOrdPairs apart design /\
  Forall occludes_no_dish design /\ connected design.

(** [best_cost] is the least total beam length of a compliant design, and is
    reached. *)
Definition minimum_cost (best_cost : R) : Prop :=
  (exists design, compliant design
    /\ total_length design = best_cost) /\
  (forall design, compliant design ->
    best_cost <= total_length design).

End Dishes.

(** [@inside communicationssatellite_correct] Bounds on dishes; interiors do not overlap. *)
Record valid_input (dishes : list (Z * Z * N)) : Prop := {
  vi_n : (1 <= len dishes <= 2000)%N;
  vi_dishes : Forall (fun '(x, y, r) =>
    (-1000 <= x <= 1000)%Z /\ (-1000 <= y <= 1000)%Z /\ (1 <= r <= 100)%N) dishes;
  vi_no_overlap : no_overlap dishes;
}.

(** Absolute or relative error below $10^{-6}$. *)
Definition within_tolerance
  (printed_cost best_cost : R) : Prop :=
  Rabs (printed_cost - best_cost) < / 10 ^ 6 \/
  Rabs (printed_cost - best_cost) < Rabs best_cost / 10 ^ 6.

(** ** Correctness *)

(** [@requirement]
    The output approximates the minimum total length of a valid connection of the
    circles, within the specified absolute or relative tolerance. *)
Definition communicationssatellite_spec
  (dishes : list (Z * Z * N)) (output : R) : Prop :=
  exists best_cost, minimum_cost dishes best_cost /\
    within_tolerance output best_cost.

(** ** Complexity *)

(** [@requirement] Runs in $O(n^2)$ steps, where $n$ is the number of satellites. *)
Definition communicationssatellite_time_spec (c1 c2 n_dishes steps : nat) : Prop :=
  (steps <= c1 * ((n_dishes + 1) * (n_dishes + 1)) + c2)%nat.

(** ** Interface *)

(** Connect nonoverlapping circles with straight segments of minimum total length. Segments
    must join circle boundaries without crossing each other or entering any circle's
    interior.
    - Input [dishes]: Centre coordinates and radius of each dish, as [((x, y), radius)].
    - Output [output]: The output approximates the minimum total length of a valid connection of the circles, within the specified absolute or relative tolerance. *)
Program communicationssatellite :
  array (sint * sint * uint) -> float.

(** [@example communicationssatellite]
    - Sample: 1
    - Input [dishes]: [((3%Z, 4%Z), 3%N); ((0%Z, 0%Z), 2%N); ((4%Z, (-2)%Z), 2%N); ((9%Z, 4%Z), 1%N)]
    - Output [output]: fval 2.47213595%float
*)

(** ** Bridge *)

(** [@requirement communicationssatellite_spec] [@fold
    full correctness statement] On valid represented
    inputs, the program returns a represented output
    satisfying [communicationssatellite_spec]. *)
Specification communicationssatellite_correct :
  forall (dishes : list (Z * Z * N)) (dishes_arr : array (sint * sint * uint)),
  valid_input dishes ->
  repr dishes_arr dishes ->
  exists output : R,
    repr (communicationssatellite dishes_arr)
      output /\
    communicationssatellite_spec dishes output.

(** ** Complexity *)

(** [@hide] [communicationssatellite_cost] is the cost translation of [communicationssatellite] (the judge
    recomputes it and compares) ... *)
Complexity communicationssatellite_cost for communicationssatellite.

(** [@fold complexity bound] ... and runs in at most $c_1 (n + 1)^2 + c_2$ steps of the cost model on a valid input, $n$ the number of antennas (Prim's algorithm in its dense form), for two constants
    quantified before the inputs, on every valid input. [@requirement communicationssatellite_time_spec] *)
Specification communicationssatellite_time : exists c1 c2 : nat,
  forall (dishes : list (Z * Z * N)) (dishes_arr : array (sint * sint * uint)),
    valid_input dishes -> repr dishes_arr dishes ->
    communicationssatellite_time_spec c1 c2 (size dishes_arr) (cost1 communicationssatellite_cost dishes_arr).

(** [@hide] The kernel primitives (int, array, float,
    string) and their axioms. *)
Allowed Primitive Axioms.

(** [@hide] The four classical axioms Stdlib's reals
    rest on: the specification is over R. *)
Allowed Axioms ClassicalDedekindReals.sig_forall_dec
  ClassicalDedekindReals.sig_not_dec Classical_Prop.classic
  FunctionalExtensionality.functional_extensionality_dep.
