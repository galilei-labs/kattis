(** * Polygon Area *)

(** ** Description *)

(** Compute twice a polygon's signed area: positive for counterclockwise
    vertex order and negative for clockwise order.

    [@kattis polygonarea]
    - Difficulty: 1.8
    - CPU time limit: 1 second
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Vertex count: $3 \le n \le 10^{3}$.
    - Integer coordinates with absolute value at most $10^{4}$. *)

(** ** Examples *)

(** - Input convention: Per case: vertex count and polygon coordinates in boundary order; a zero count ends input.
    - Output convention: CW or CCW followed by the unsigned area with one decimal place. *)
(* Input:
3
0 0
10 0
0 10
5
41 -6
-24 -74
-51 -6
73 17
-30 -34
0
Output:
CCW 50.0
CW 3817.5
*)

(** ** [@hide] Environment *)
(* @function        signed_area2
   @signature       array (sint * sint) -> sint
   @math_signature  list (Z * Z) -> Z
   @summary         [signed_area2 vertices] returns twice
                    the signed area of the polygon whose vertices are
                    given in boundary order:
                    positive when they are given counterclockwise, negative
                    when clockwise.  The harness prints the direction from
                    the sign and the area, half the absolute value, with
                    one decimal place.
                    It runs in at most $c_1 (|vertices| + 1) + c_2$ steps of
                    the cost model (one pass over the vertices), for two
                    constants $c_1,c_2$.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope Z_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The vertex index following [i], wrapping from the last vertex to zero. *)
Definition next (vertex_count i : N) : N :=
  ((i + 1) mod vertex_count)%N.

(** The sum of [term] over zero-based indices below [count]. *)
Fixpoint sum_below (term : N -> Z) (count : nat) : Z :=
  match count with
  | O => 0
  | S below => sum_below term below + term (N.of_nat below)
  end.

(** Twice the signed polygon area, computed by the shoelace formula. The sign is
    positive for counterclockwise vertex order. *)
Definition shoelace (vertices : list (Z * Z)) : Z :=
  let vertex_count := len vertices in
  let point i := nth (N.to_nat i) vertices (0, 0) in
  sum_below (fun i =>
    let p := point i in
    let q := point (next vertex_count i) in
    fst p * snd q - fst q * snd p)
    (List.length vertices).

(** [@inside signed_area2_correct] Input constraints based on the Kattis problem bounds, within which the implementation's correctness is guaranteed. *)
Record valid_input (vertices : list (Z * Z)) : Prop := {
  vi_n : (3 <= len vertices <= 1000)%N;
  vi_coordinates : Forall (fun p =>
    (-10000 <= fst p <= 10000) /\ (-10000 <= snd p <= 10000)) vertices;
}.

(** ** Correctness *)

(** [@requirement]
    The output is twice the polygon's signed area, positive for counterclockwise order
    and negative for clockwise order. *)
Definition signed_area2_spec
  (vertices : list (Z * Z)) (output : Z) : Prop :=
  output = shoelace vertices.

(** ** Complexity *)

(** [@requirement] Runs in $O(n+1)$ steps, where $n$ is the vertex count. *)
Definition signed_area2_time_spec (c1 c2 vertex_count steps : nat) : Prop :=
  (steps <= c1 * (vertex_count + 1) + c2)%nat.

(** ** Interface *)

(** Compute twice a polygon's signed area: positive for counterclockwise vertex order and
    negative for clockwise order.
    - Input [vertices]: Polygon vertices as [(x, y)] pairs in boundary order.
    - Output [output]: The output is twice the polygon's signed area, positive for counterclockwise order and negative for clockwise order. *)
Program signed_area2 : array (sint * sint) -> sint.

(** [@example signed_area2]
    - Sample: 1
    - Case: 1
    - Input [vertices]: [(0, 0); (10, 0); (0, 10)]%Z
    - Output [output]: 100%Z
*)

(** [@example signed_area2]
    - Sample: 1
    - Case: 2
    - Input [vertices]: [(41, -6); (-24, -74); (-51, -6); (73, 17); (-30, -34)]%Z
    - Output [output]: (-7635)%Z
*)

(** ** Bridge *)

(** [@requirement signed_area2_spec] [@fold full correctness statement]
    On valid represented inputs, [signed_area2] returns a
    represented output satisfying [signed_area2_spec]. *)
Specification signed_area2_correct :
  forall (vertices : list (Z * Z)) (vertices_arr : array (sint * sint)),
  valid_input vertices ->
  repr vertices_arr vertices ->
  exists output : Z,
    repr (signed_area2 vertices_arr) output /\
    signed_area2_spec vertices output.

(** ** Complexity *)

(** [@hide] [signed_area2_cost] is the cost translation of [signed_area2] (the judge
    recomputes it and compares) ... *)
Complexity signed_area2_cost for signed_area2.

(** [@fold complexity bound] ... and runs in at most $c_1 (|vertices| + 1) + c_2$ steps of the cost model (one pass over the vertices), for two constants
    quantified before the inputs, on every valid input (the accepted
    program computes [length x - 1], which wraps on an empty array;
    [valid_input] has at least three vertices). [@requirement signed_area2_time_spec] *)
Specification signed_area2_time : exists c1 c2 : nat,
  forall (vertices : list (Z * Z)) (vertices_arr : array (sint * sint)),
  valid_input vertices ->
  repr vertices_arr vertices ->
  signed_area2_time_spec c1 c2 (size vertices_arr) (cost1 signed_area2_cost vertices_arr).

(** [@hide] The kernel primitives (int, array, float, string) and their
    axioms. *)
Allowed Primitive Axioms.
