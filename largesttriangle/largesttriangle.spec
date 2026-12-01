(** * Largest Triangle *)

(** ** Description *)

(** Find the maximum area of a triangle formed by three input points,
    returning zero if all such triangles are degenerate.

    [@kattis largesttriangle]
    - Difficulty: 6.3
    - CPU time limit: 2 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Point count: $3 \le n \le 5 \times 10^{3}$.
    - Integer coordinates: $0 \le x_i, y_i \le 4 \times 10^{7}$. *)

(** ** Examples *)

(** - Input convention: Point count, followed by integer coordinate pairs.
    - Output convention: Maximum triangle area, with absolute error at most $10^{-5}$. *)
(* Input:
7
0 0
0 5
7 7
0 10
0 0
20 0
10 10
Output:
100.00000
*)

(** ** [@hide] Environment *)
(* @function        largest_triangle
   @signature       array (uint * uint) -> float
   @math_signature  list (N * N) -> R
   @summary         [largest_triangle points] takes the
                    $N$ points $(x_k,y_k)$ and returns
                    the largest area of a triangle whose three corners are
                    three of the $N$ points (three distinct indices;
                    coincident or collinear corners give area 0, so the
                    answer is 0 when no proper triangle exists), as a
                    finite float within $10^{-5}$ of that area.
                    It runs in at most $c_1 (N + 1) (N + \log_2 N + 1) + c_2$
                    steps of the cost model on a valid input, $N$ the number
                    of points (the sort and the hull in $N\log N$, then the
                    two-pointer sweep over the $h$ hull vertices in $h^2 \le N^2$), for two constants $c_1,c_2$.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray
  Floats Reals.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope N_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** Three distinct valid input indices. The corresponding point coordinates need not
    be distinct. *)
Definition is_triple (points : list (N * N))
  (i j k : N) : Prop :=
  i < len points /\ j < len points /\ k < len points /\
  i <> j /\ j <> k /\ i <> k.

(** The area of the triangle at indices [i], [j], and [k]: half the absolute cross
    product of its edge vectors. *)
Definition area (points : list (N * N))
  (i j k : N) : R :=
  let point index := nth (N.to_nat index) points (0, 0) in
  let x_of index := Z.of_N (fst (point index)) in
  let y_of index := Z.of_N (snd (point index)) in
  (Rabs (IZR ((x_of j - x_of i) * (y_of k - y_of i)
    - (x_of k - x_of i) * (y_of j - y_of i))) / 2)%R.

(** [largest_area] is attained by a triple of points and is at least the area
    of every other triple. *)
Definition is_largest_area
  (points : list (N * N)) (largest_area : R) : Prop :=
  (exists i j k, is_triple points i j k /\
     area points i j k = largest_area)
       /\
  (forall i j k, is_triple points i j k ->
     (area points i j k <= largest_area)%R).

(** [@inside largest_triangle_correct] Input constraints based on the Kattis problem bounds, within which the implementation's correctness is guaranteed. *)
Record valid_input (points : list (N * N)) : Prop := {
  vi_n : 3 <= len points <= 5000;
  vi_coordinates : Forall (fun p => fst p <= 4 * 10 ^ 7 /\ snd p <= 4 * 10 ^ 7) points;
}.

(** ** Correctness *)

(** [@requirement]
    The output approximates the maximum area of a triangle formed by input points, with
    absolute error at most $10^{-5}$. *)
Definition largest_triangle_spec
  (points : list (N * N)) (output : R) : Prop :=
  exists largest_area,
    is_largest_area points largest_area
      /\
    (Rabs (output - largest_area) <= / 100000)%R.

(** ** Complexity *)

(** [@requirement] Runs in $O(n^2)$ steps, where $n$ is the number of points. *)
Definition largest_triangle_time_spec (c1 c2 n_points steps : nat) : Prop :=
  (steps <= c1 * ((n_points + 1) * (n_points + Nat.log2 (n_points) + 1)) + c2)%nat.

(** ** Interface *)

(** Find the maximum area of a triangle formed by three input points, returning zero if all
    such triangles are degenerate.
    - Input [points]: Input points as [(x, y)] pairs.
    - Output [output]: The output approximates the maximum area of a triangle formed by input points, with absolute error at most $10^{-5}$. *)
Program largest_triangle : array (uint * uint) ->
  float.

(** [@example largest_triangle]
    - Sample: 1
    - Input [points]: [(0, 0); (0, 5); (7, 7); (0, 10); (0, 0); (20, 0); (10, 10)]%N
    - Output [output]: 100%R
*)

(** ** Bridge *)

(** [@requirement largest_triangle_spec] [@fold full correctness
    statement] On valid represented inputs, [largest_triangle]
    returns a represented output satisfying [largest_triangle_spec]. *)
Specification largest_triangle_correct :
  forall (points : list (N * N)) (points_arr : array (uint * uint)),
  valid_input points ->
  repr points_arr points ->
  exists output : R,
    repr (largest_triangle points_arr) output /\
    largest_triangle_spec points output.

(** ** Complexity *)

(** [@hide] [largest_triangle_cost] is the cost translation of [largest_triangle] (the judge
    recomputes it and compares) ... *)
Complexity largest_triangle_cost for largest_triangle.

(** [@fold complexity bound] ... and runs in at most $c_1 (N + 1) (N + \log_2 N + 1) + c_2$ steps of the cost model on a valid input, $N$ the number of points (the sort and the hull in $N\log N$, then the two-pointer sweep over the $h$ hull vertices in $h^2 \le N^2$), for two constants
    quantified before the inputs, on every valid input. [@requirement largest_triangle_time_spec] *)
Specification largest_triangle_time : exists c1 c2 : nat,
  forall (points : list (N * N)) (points_arr : array (uint * uint)),
    valid_input points -> repr points_arr points ->
    largest_triangle_time_spec c1 c2 (size points_arr) (cost1 largest_triangle_cost points_arr).

(** [@hide] The kernel primitives (int, array, float, string) and their
    axioms. *)
Allowed Primitive Axioms.

(** [@hide] The four classical axioms Stdlib's reals rest on: the math
    side is over R. *)
Allowed Axioms ClassicalDedekindReals.sig_forall_dec
  ClassicalDedekindReals.sig_not_dec Classical_Prop.classic
  FunctionalExtensionality.functional_extensionality_dep.
