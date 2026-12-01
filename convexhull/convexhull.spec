(** * Convex Hull *)

(** ** Description *)

(** Return the vertices of a point set's convex hull in counterclockwise
    order, omitting collinear intermediate vertices.

    [@kattis convexhull]
    - Difficulty: 2.4
    - CPU time limit: 1 second
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Point count: $1 \le n \le 10^{4}$.
    - Integer coordinates with absolute value at most $10^{4}$. *)

(** ** Examples *)

(** - Input convention: Per case: point count and integer coordinate pairs; a zero count ends input.
    - Output convention: Hull vertex count followed by counterclockwise coordinates, excluding collinear intermediate vertices. *)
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
2
50 50
50 50
0
Output:
3
0 0
10 0
0 10
3
-24 -74
73 17
-51 -6
1
50 50
*)

(** ** [@hide] Environment *)

(* @function        convex_hull
   @signature       array (sint * sint) -> array uint
   @math_signature  list (Z * Z) -> list N
   @summary         [convex_hull points] returns the
                    indices, in counterclockwise order, of the vertices of
                    the convex hull of the points $(x_i,y_i)$, no three consecutive vertices
                    collinear ; any cyclic shift, and any index among
                    duplicates of a vertex.
                    It runs in at most $c_1 (n + 1) (\log_2 n + 1) + c_2$
                    steps of the cost model on a valid input, $n$ the number
                    of points (the sort; the two chain scans are linear,
                    every index pushed once and popped at most once), for
                    two constants $c_1,c_2$.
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

(** A point in the plane. *)
Definition point : Type := Z * Z.

(** The vertex at zero-based index [k] in [polygon], or [(0, 0)] beyond the end. *)
Definition get_pt (polygon : list point) (k : N) : point :=
  nth (N.to_nat k) polygon (0, 0).

(** The index following [k] in [polygon], wrapping from the last vertex to the
    first. *)
Definition next (polygon : list point) (k : N) : N :=
  ((k + 1) mod len polygon)%N.

(** Twice the signed area of the triangle with vertices [origin], [target], and
    [probe]. The value is positive when [probe] lies to the left of the directed
    line from [origin] to [target], and zero when the points are collinear. *)
Definition cross (origin target probe : point) : Z :=
  (fst target - fst origin) * (snd probe - snd origin) -
  (snd target - snd origin) * (fst probe - fst origin).

(** [probe] lies on the closed segment from [origin] to [target]. *)
Definition on_segment
  (origin target probe : point) : Prop :=
  cross origin target probe = 0 /\
  Z.min (fst origin) (fst target) <= fst probe
    <= Z.max (fst origin) (fst target) /\
  Z.min (snd origin) (snd target) <= snd probe
    <= Z.max (snd origin) (snd target).

(** Every listed index is the index of an input point. *)
Definition indices_valid (points : list point)
  (hull_indices : list N) : Prop :=
  Forall (fun i => (i < len points)%N) hull_indices.

(** The input points selected by [hull_indices], in the listed order. *)
Definition vertices (points : list point)
  (hull_indices : list N) : list point :=
  map (get_pt points) hull_indices.

(** Every consecutive triple of vertices makes a strict left turn, including triples
    that wrap around the polygon. *)
Definition strictly_convex_ccw
  (polygon : list point) : Prop :=
  forall k, (k < len polygon)%N ->
    0 < cross (get_pt polygon k) (get_pt polygon (next polygon k))
      (get_pt polygon (next polygon (next polygon k))).

(** Every input point is on or to the left of every
    directed edge of the polygon. *)
Definition left_of_edges
  (points : list point) (polygon : list point) : Prop :=
  forall k i, (k < len polygon)%N ->
    (i < len points)%N ->
    0 <= cross (get_pt polygon k) (get_pt polygon (next polygon k))
      (get_pt points i).

(** All input points equal the sole vertex, lie on the segment between two vertices,
    or lie on or to the left of every directed polygon edge, according to the
    polygon size. *)
Definition encloses (points : list point)
  (polygon : list point) : Prop :=
  match polygon with
  | [vertex] => forall i, (i < len points)%N ->
      get_pt points i = vertex
  | [vertex; vertex'] => forall i,
    (i < len points)%N ->
      on_segment vertex vertex'
        (get_pt points i)
  | _ => left_of_edges points polygon
  end.

(** [@inside convex_hull_correct] Input constraints based on the Kattis problem bounds, within which the implementation's correctness is guaranteed. *)
Record valid_input (points : list point) : Prop := {
  vi_n : (1 <= len points <= 10000)%N;
  vi_coordinates : Forall (fun p => -10000 <= fst p <= 10000 /\ -10000 <= snd p <= 10000) points;
}.

(** ** Correctness *)

(** [@requirement]
    The output lists convex-hull vertices counterclockwise, without duplicate
    coordinates or intermediate collinear vertices, and encloses every input point. *)
Definition convex_hull_spec
  (points : list point) (output : list N) : Prop :=
  let polygon :=
    vertices points output in
  (1 <= len output)%N /\
  indices_valid points output /\
  NoDup polygon /\
  ((3 <= len polygon)%N -> strictly_convex_ccw polygon) /\
  encloses points polygon.

(** ** Complexity *)

(** [@requirement] Runs in $O(n \log(n+1))$ steps, where $n$ is the number of points. *)
Definition convex_hull_time_spec (c1 c2 n_points steps : nat) : Prop :=
  (steps <= c1 * ((n_points + 1) * (Nat.log2 (n_points) + 1)) + c2)%nat.

(** ** Interface *)

(** Return the vertices of a point set's convex hull in counterclockwise order, omitting
    collinear intermediate vertices.
    - Input [points]: Input points as [(x, y)] pairs.
    - Output [output]: The output lists convex-hull vertices counterclockwise, without duplicate coordinates or intermediate collinear vertices, and encloses every input point. *)
Program convex_hull : array (sint * sint) -> array uint.

(** [@example convex_hull]
    - Sample: 1
    - Case: 1
    - Input [points]: [(0, 0); (10, 0); (0, 10)]%Z
    - Output [output]: [0; 1; 2]
*)

(** [@example convex_hull]
    - Sample: 1
    - Case: 2
    - Input [points]: [(41, -6); (-24, -74); (-51, -6); (73, 17); (-30, -34)]%Z
    - Output [output]: [1; 3; 2]
*)

(** [@example convex_hull]
    - Sample: 1
    - Case: 3
    - Input [points]: [(50, 50); (50, 50)]%Z
    - Output [output]: [0]
*)

(** ** Bridge *)

(** [@requirement convex_hull_spec] [@fold full
    correctness statement] On valid represented inputs,
    the program returns a represented output satisfying
    [convex_hull_spec]. *)
Specification convex_hull_correct :
  forall (points : list point) (points_arr : array (sint * sint)),
    valid_input points -> repr points_arr points ->
    exists output : list N, repr (convex_hull points_arr) output /\ convex_hull_spec points output.

(** ** Complexity *)

(** [@hide] [convex_hull_cost] is the cost translation of [convex_hull] (the judge
    recomputes it and compares) ... *)
Complexity convex_hull_cost for convex_hull.

(** [@fold complexity bound] ... and runs in at most $c_1 (n + 1) (\log_2 n + 1) + c_2$ steps of the cost model on a valid input, $n$ the number of points (the sort; the two chain scans are linear, every index pushed once and popped at most once), for two constants
    quantified before the inputs, on every valid input. [@requirement convex_hull_time_spec] *)
Specification convex_hull_time : exists c1 c2 : nat,
  forall (points : list point)
         (points_arr : array (sint * sint)),
    valid_input points -> repr points_arr points ->
    convex_hull_time_spec c1 c2 (size points_arr) (cost1 convex_hull_cost points_arr).

(** [@hide] The kernel primitives (int, array, float,
    string) and their axioms. *)
Allowed Primitive Axioms.
