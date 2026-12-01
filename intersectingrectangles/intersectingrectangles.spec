(** * Intersecting Rectangles *)

(** ** Description *)

(** Decide whether any two axis-aligned rectangles have intersecting
    boundaries. Strict containment without boundary contact does not count.

    [@kattis intersectingrectangles]
    - Difficulty: 5.4
    - CPU time limit: 2 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Rectangle count: $1 \le n \le 10^{5}$.
    - Integer coordinates: $-10^{9} \le x \le 10^{9}$; each rectangle has positive
      width and height.
    - All horizontal coordinates are distinct, as are all vertical
      coordinates. *)

(** ** Examples *)

(** - Input convention: Rectangle count, followed by lower-left and upper-right corner coordinates.
    - Output convention: 1 if any rectangle boundaries intersect; 0 otherwise. *)
(* Input:
3
0 0 2 2
1 1 3 4
5 7 6 8
Output:
1
*)

(** ** [@hide] Environment *)
(* @function        intersecting_rectangles
   @signature       array (rectangle sint) -> bool
   @math_signature  list (rectangle Z) -> bool
   @summary         [intersecting_rectangles rectangles] takes each rectangle as a
                    record with left, bottom, right, and top coordinates. It returns [true]
                    exactly when the boundaries of two distinct rectangles
                    share a point. Strict containment without boundary
                    contact does not count.
                    It runs in at most $c_1 (n + 1) (\log_2 n + 1) + c_2$
                    steps of the cost model on a valid input, $n$ the number
                    of rectangles (the sort of the events, then one
                    balanced-tree operation per event, each within its
                    depth, logarithmic by the balance invariant), for two
                    constants $c_1,c_2$.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray
  Reals.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope Z_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** An axis-aligned rectangle given by the coordinates of its four sides. *)
Record rectangle (A : Type) := Rectangle {
  (** The x-coordinate of the left vertical side. *)
  left_of : A;
  (** The y-coordinate of the bottom horizontal side. *)
  bottom_of : A;
  (** The x-coordinate of the right vertical side. *)
  right_of : A;
  (** The y-coordinate of the top horizontal side. *)
  top_of : A;
}.

(** [@hide] Constructor and projection arguments. *)
Arguments Rectangle {A}.
Arguments left_of {A}.
Arguments bottom_of {A}.
Arguments right_of {A}.
Arguments top_of {A}.

(** [@hide] Machine rectangles represent each mathematical coordinate. *)
Instance repr_rectangle : Repr (rectangle sint) (rectangle Z) :=
  fun rect_int rect =>
    repr (left_of rect_int) (left_of rect) /\
    repr (bottom_of rect_int) (bottom_of rect) /\
    repr (right_of rect_int) (right_of rect) /\
    repr (top_of rect_int) (top_of rect).

(** [@hide] Cost translations and witnesses for machine rectangles. *)
Elpi complexity rectangle.
Elpi complexity left_of.
Elpi complexity bottom_of.
Elpi complexity right_of.
Elpi complexity top_of.
Instance witness_rectangle : Witness (rectangle sint)
  (fun CM rect => rectangle_cost CM sint (int_cost CM) rect) :=
  fun rect => match rect with
    | Rectangle x1 y1 x2 y2 =>
        Rectangle_cost stepsCM sint (int_cost stepsCM)
          x1 (witness x1) y1 (witness y1)
          x2 (witness x2) y2 (witness y2)
    end.

(** A point is on the boundary if it lies in the closed rectangle and on one of its sides. *)
Definition on_boundary (r : rectangle Z) (x y : R) : Prop :=
  let x1 := IZR (left_of r) in let x2 := IZR (right_of r) in
  let y1 := IZR (bottom_of r) in let y2 := IZR (top_of r) in
  (x1 <= x <= x2)%R /\ (y1 <= y <= y2)%R /\
  (x = x1 \/ x = x2 \/ y = y1 \/ y = y2).

(** The two rectangle boundaries share a point. *)
Definition intersect (r s : rectangle Z) : Prop :=
  exists x y, on_boundary r x y /\ on_boundary s x y.

(** Two distinct input rectangles have intersecting boundaries. *)
Definition some_pair_intersects (rectangles : list (rectangle Z)) : Prop :=
  exists i j r s, (i < j)%nat /\ nth_error rectangles i = Some r /\
    nth_error rectangles j = Some s /\ intersect r s.

(** [@inside intersecting_rectangles_correct] The input bounds and distinct side coordinates. *)
Record valid_input (rectangles : list (rectangle Z)) : Prop := {
  vi_n : (1 <= len rectangles <= 100000)%N;
  vi_rectangles : Forall (fun r =>
    -10^9 <= left_of r < right_of r /\ right_of r <= 10^9 /\
    -10^9 <= bottom_of r < top_of r /\ top_of r <= 10^9) rectangles;
  (* All x-coordinates of vertical sides are distinct, even across left and right sides. *)
  vi_x_distinct : NoDup (flat_map (fun r => [left_of r; right_of r]) rectangles);
  (* The same holds for the y-coordinates of bottom and top sides. *)
  vi_y_distinct : NoDup (flat_map (fun r => [bottom_of r; top_of r]) rectangles);
}.

(** ** Correctness *)

(** [@requirement] Return [true] exactly when two boundaries intersect. Strict containment
    without boundary contact does not count. *)
Definition intersecting_rectangles_spec (rectangles : list (rectangle Z)) (output : bool) : Prop :=
  output = true <-> some_pair_intersects rectangles.

(** ** Complexity *)

(** [@requirement] Runs in $O(n \log(n+1))$ steps, where $n$ is the number of rectangles. *)
Definition intersecting_rectangles_time_spec (c1 c2 n_rectangles steps : nat) : Prop :=
  (steps <= c1 * ((n_rectangles + 1) * (Nat.log2 (n_rectangles) + 1)) + c2)%nat.

(** ** Interface *)

(** Test whether two distinct rectangles have a point in common on their
    boundaries. Containment alone, without boundary contact, does not count.
    - Input [rectangles]: One record per rectangle, with left, bottom, right, and top coordinates.
    - Output [output]: The output is [true] exactly when two rectangle boundaries intersect; strict containment without boundary contact is excluded. *)
Program intersecting_rectangles :
  array (rectangle sint) -> bool.

(** [@example intersecting_rectangles]
    - Sample: 1
    - Input [rectangles]: [Rectangle 0 0 2 2; Rectangle 1 1 3 4; Rectangle 5 7 6 8]%Z
    - Output [output]: true
*)

(** ** Bridge *)

(** [@requirement intersecting_rectangles_spec] [@fold full correctness
    statement] On valid represented inputs,
    [intersecting_rectangles] returns a represented output
    satisfying [intersecting_rectangles_spec]. *)
Specification intersecting_rectangles_correct :
  forall (rectangles : list (rectangle Z)) (rectangles_arr : array (rectangle sint)),
    valid_input rectangles -> repr rectangles_arr rectangles ->
    exists output : bool,
      repr (intersecting_rectangles rectangles_arr) output /\
      intersecting_rectangles_spec rectangles output.

(** ** Complexity *)

(** [@hide] [intersecting_rectangles_cost] is the cost translation of [intersecting_rectangles] (the judge
    recomputes it and compares) ... *)
Complexity intersecting_rectangles_cost for intersecting_rectangles.

(** [@fold complexity bound] ... and runs in at most $c_1 (n + 1) (\log_2 n + 1) + c_2$ steps of the cost model on a valid input, $n$ the number of rectangles (the sort of the events, then one balanced-tree operation per event, each within its depth, logarithmic by the balance invariant), for two constants
    quantified before the inputs, on every valid input. [@requirement intersecting_rectangles_time_spec] *)
Specification intersecting_rectangles_time : exists c1 c2 : nat,
  forall (rectangles : list (rectangle Z)) (rectangles_arr : array (rectangle sint)),
    valid_input rectangles -> repr rectangles_arr rectangles ->
    intersecting_rectangles_time_spec c1 c2 (size rectangles_arr) (cost1 intersecting_rectangles_cost rectangles_arr).

(** [@hide] The kernel primitives (int, array, float, string) and their
    axioms. *)
Allowed Primitive Axioms.

(** [@hide] The four classical axioms Stdlib's reals rest on: the math
    side is over R. *)
Allowed Axioms ClassicalDedekindReals.sig_forall_dec
  ClassicalDedekindReals.sig_not_dec Classical_Prop.classic
  FunctionalExtensionality.functional_extensionality_dep.
