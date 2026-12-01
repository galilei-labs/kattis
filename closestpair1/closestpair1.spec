(** * Closest Pair (Uniform) *)

(** ** Description *)

(** Find two distinct points with minimum Euclidean distance, comparing the
    exact real values represented by their floating-point coordinates.

    [@kattis closestpair1]
    - Difficulty: 3.4
    - CPU time limit: 2 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Point count: $2 \le n \le 10^{5}$.
    - Each coordinate has absolute value at most $10^{5}$. *)

(** ** Examples *)

(** - Input convention: Per case: point count and coordinate pairs; a zero count ends input.
    - Output convention: Four coordinates x1 y1 x2 y2 describing any closest pair, one line per case. *)
(* Input:
2
1.12 0
0 0.51
3
158 12
123 15
1859 -1489
3
21.12 -884.2
18.18 43.34
21.12 -884.2
0
Output:
0.0 0.51 1.12 0.00
123 15 158 12.00
21.12 -884.20 21.12 -884.20
*)

(** ** [@hide] Environment *)

(* @function        closestpair
   @signature       array (float * float) -> uint * uint
   @math_signature  list (R * R) -> N * N
   @summary         One test case: [closestpair points]
                    takes the $n \ge 2$ points $(x,y)$
                    of the case and returns the indices $i$ and $j$ of two distinct
                    points that no pair of distinct points is strictly closer
                    than, exactly over the reals the floats denote; any such
                    pair, in either order. The harness prints
                    the coordinates of points $i$ and $j$.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray
  Floats Reals.
From StdGalilei Require Import repr.
Import ListNotations.
Open Scope N_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The indices identify distinct positions, even if the points coincide. *)
Definition point_pair (points : list (R * R)) (i j : N) : Prop :=
  (i < len points /\ j < len points)%N /\ i <> j.

(** Squared Euclidean distance between two input positions. *)
Definition dist2 (points : list (R * R)) (i j : N) : R :=
  let p := nth (N.to_nat i) points (0, 0)%R in
  let q := nth (N.to_nat j) points (0, 0)%R in
  let dx := (fst p - fst q)%R in
  let dy := (snd p - snd q)%R in
  (dx * dx + dy * dy)%R.

(** [@inside closestpair_correct] Input constraints based on the Kattis problem bounds. *)
Record valid_input (points : list (R * R)) : Prop := {
  vi_n : (2 <= len points <= 100000)%N;
  vi_points : Forall (fun '(x, y) =>
    (Rabs x <= 100000)%R /\ (Rabs y <= 100000)%R) points;
}.

(** ** Correctness *)

(** [@requirement] The output gives distinct positions with minimum Euclidean distance. *)
Definition closestpair_spec (points : list (R * R)) (output : N * N) : Prop :=
  let '(first, second) := output in
  point_pair points first second /\
  forall i j, point_pair points i j -> (dist2 points first second <= dist2 points i j)%R.

(** ** Interface *)

(** Find two distinct points with minimum Euclidean distance, comparing the exact real
    values represented by their floating-point coordinates.
    - Input [points]: Points as [(x, y)] coordinate pairs, in input order.
    - Output [output]: The output identifies two distinct input positions attaining the minimum Euclidean distance, evaluated on the exact real values of the coordinates. *)
Program closestpair : array (float * float) -> uint * uint.

(** [@example closestpair]
    - Sample: 1
    - Case: 1
    - Input [points]: [(fval 1.12%float, 0); (0, fval 0.51%float)]%R
    - Output [output]: (1, 0)
*)

(** [@example closestpair]
    - Sample: 1
    - Case: 2
    - Input [points]: [(158, 12); (123, 15); (1859, -1489)]%R
    - Output [output]: (1, 0)
*)

(** [@example closestpair]
    - Sample: 1
    - Case: 3
    - Input [points]: [(fval 21.12%float, fval (-884.2)%float); (fval 18.18%float, fval 43.34%float); (fval 21.12%float, fval (-884.2)%float)]
    - Output [output]: (0, 2)
*)

(** ** Bridge *)

(** [@requirement closestpair_spec] [@fold full
    correctness statement] On valid represented inputs,
    the program returns a represented output satisfying
    [closestpair_spec]. *)
Specification closestpair_correct :
  forall (points : list (R * R)) (points_arr : array (float * float)),
  valid_input points ->
  repr points_arr points ->
  exists output : N * N,
    repr (closestpair points_arr) output /\
    closestpair_spec points output.

(** [@hide] The kernel primitives (int, array, float,
    string) and their axioms. *)
Allowed Primitive Axioms.

(** [@hide] The four classical axioms Stdlib's reals
    rest on: the specification is over R. *)
Allowed Axioms ClassicalDedekindReals.sig_forall_dec
  ClassicalDedekindReals.sig_not_dec Classical_Prop.classic
  FunctionalExtensionality.functional_extensionality_dep.
