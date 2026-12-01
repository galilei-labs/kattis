(** * Robert Hood *)

(** ** Description *)

(** Arrows have landed at the given coordinates on a target. Find the
    greatest Euclidean distance between any two arrow landing points.

    [@kattis roberthood]
    - Difficulty: 2.8
    - CPU time limit: 3 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Arrow count: $2 \le n \le 10^{5}$.
    - Integer coordinates with absolute value at most $10^{3}$. *)

(** ** Examples *)

(** - Input convention: Arrow count, followed by integer landing-coordinate pairs.
    - Output convention: Maximum pairwise distance, with absolute or relative error below $10^{-6}$. *)
(* Input:
2
2 2
-1 -2
Output:
5.0
*)

(** ** [@hide] Environment *)

(* @function        roberthood
   @signature       array (sint * sint) -> float
   @math_signature  list (Z * Z) -> R
   @summary         [roberthood points] takes the arrows
                    hitting the target, arrow $k$ at the integer point
                    $(x_k,y_k)$, and returns
                    the longest Euclidean distance between any pair of
                    arrows, as a float whose absolute or relative error is
                    less than $10^{-6}$.
                    It runs in at most $c_1 (n + 1) (\log_2 n + 1) + c_2$
                    steps of the cost model on a valid input, $n$ the number
                    of points (the sort; the hull scans and the rotating
                    calipers are linear), for two constants $c_1,c_2$.
*)
From Stdlib Require Import ZArith NArith List Uint63 PArray
  Floats Reals.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope Z_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** [i] and [j] are distinct valid input-arrow indices. *)
Definition arrow_pair (points : list (Z * Z)) (i j : N) : Prop
  :=
  (i < len points)%N /\ (j < len points)%N /\ i <> j.

(** The exact real-valued Euclidean distance between arrows [i] and [j]. *)
Definition dist (points : list (Z * Z)) (i j : N) : R
  :=
  let p := nth (N.to_nat i) points (0, 0) in
  let q := nth (N.to_nat j) points (0, 0) in
  let delta_x := fst p - fst q in
  let delta_y := snd p - snd q in
  R_sqrt.sqrt (IZR (delta_x * delta_x + delta_y * delta_y)).

(** [longest] is attained by a pair of arrows, and no pair is farther apart. *)
Definition is_longest (points : list (Z * Z))
  (longest : R) : Prop :=
  (exists i j, arrow_pair points i j /\
     dist points i j = longest) /\
  (forall i j, arrow_pair points i j ->
     (dist points i j <= longest)%R).

(** [approx] has absolute or relative error strictly less than $10^{-6}$ from
    [exact]. *)
Definition within_tolerance (approx exact : R) : Prop :=
  (Rabs (approx - exact) < / 1000000 \/
   Rabs (approx - exact) < exact / 1000000)%R.

(** [@inside roberthood_correct] Input constraints based on the Kattis problem bounds, within which the implementation's correctness is guaranteed. *)
Record valid_input (points : list (Z * Z)) : Prop := {
  vi_n : (2 <= len points <= 100000)%N;
  vi_coordinates : Forall (fun p => Z.abs (fst p) <= 1000 /\ Z.abs (snd p) <= 1000) points;
}.

(** ** Correctness *)

(** [@requirement]
    The output approximates the maximum Euclidean distance between arrow landing points, within
    the specified absolute or relative tolerance. *)
Definition roberthood_spec
  (points : list (Z * Z)) (output : R) : Prop :=
  exists longest, is_longest points longest /\
    within_tolerance output longest.

(** ** Complexity *)

(** [@requirement] Runs in $O(n \log(n+1))$ steps, where $n$ is the number of points. *)
Definition roberthood_time_spec (c1 c2 n_points steps : nat) : Prop :=
  (steps <= c1 * ((n_points + 1) * (Nat.log2 (n_points) + 1)) + c2)%nat.

(** ** Interface *)

(** Find the greatest Euclidean distance between any two arrow landing points.
    - Input [points]: Arrow landing coordinates as [(x, y)] pairs.
    - Output [output]: Maximum distance between two arrows, within the specified absolute or relative tolerance. *)
Program roberthood : array (sint * sint) -> float.

(** [@example roberthood]
    - Sample: 1
    - Input [points]: [(2, 2); (-1, -2)]%Z
    - Output [output]: 5%R
*)

(** ** Bridge *)

(** [@requirement roberthood_spec] [@fold full
    correctness statement] On valid represented inputs,
    the program returns a represented [output] satisfying
    [roberthood_spec]. *)
Specification roberthood_correct :
  forall (points : list (Z * Z)) (points_arr : array (sint * sint)),
  valid_input points ->
  repr points_arr points ->
  exists output : R,
    repr (roberthood points_arr) output /\
    roberthood_spec points output.

(** ** Complexity *)

(** [@hide] [roberthood_cost] is the cost translation of [roberthood] (the judge
    recomputes it and compares) ... *)
Complexity roberthood_cost for roberthood.

(** [@fold complexity bound] ... and runs in at most $c_1 (n + 1) (\log_2 n + 1) + c_2$ steps of the cost model on a valid input, $n$ the number of points (the sort; the hull scans and the rotating calipers are linear), for two constants
    quantified before the inputs, on every valid input. [@requirement roberthood_time_spec] *)
Specification roberthood_time : exists c1 c2 : nat,
  forall (points : list (Z * Z)) (points_arr : array (sint * sint)),
  valid_input points -> repr points_arr points ->
  roberthood_time_spec c1 c2 (size points_arr) (cost1 roberthood_cost points_arr).

(** [@hide] The permitted kernel primitives and their
    axioms. *)
Allowed Primitive Axioms.

(** [@hide] The permitted kernel primitives and their
    axioms. *)
Allowed Axioms ClassicalDedekindReals.sig_forall_dec
  ClassicalDedekindReals.sig_not_dec Classical_Prop.classic
  FunctionalExtensionality.functional_extensionality_dep.
