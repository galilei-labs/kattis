(** * Closest Pair *)

(** ** Description *)

(** Find two distinct points with minimum Euclidean distance, using exact
    decimal coordinates.

    [@kattis closestpair2]
    - Difficulty: 5.2
    - CPU time limit: 1 second
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Point count: $2 \le n \le 10^{5}$.
    - Coordinates have at most two decimal places and absolute value at most
      $10^{5}$. *)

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
   @signature       array (sint * sint) -> uint * uint
   @math_signature  list (Q * Q) -> N * N
   @summary         [closestpair points] takes $n \ge 2$ points with exact decimal
                    coordinates, each with at most two fractional digits. It
                    returns distinct indices $i$ and $j$ minimising squared
                    Euclidean distance. Any minimising pair in either order
                    is valid. The harness prints the two points' coordinates.
                    It runs in at most $c_1 (n + 1) (\log_2 n + 1) + c_2$
                    steps of the cost model on a valid input, $n$ the number
                    of points (the presort, then the divide and conquer with
                    a linear merge and strip per level), for two constants
                    $c_1,c_2$.
*)

From Stdlib Require Import ZArith NArith QArith Qabs List
  Uint63 Sint63 PArray.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope Q_scope.

(** ** Definitions *)

(** [@hide] Machine coordinates. The OCaml harness
    parses each coordinate text exactly ("1.12",
    "-884.2", "158" become 112, -88420, 15800): a
    machine coordinate is a [sint] word counting
    hundredths, and it represents the rational number of
    that many hundredths. [Q] rather than [Z] hundredths
    in the specification so that the contract speaks of the
    statement's coordinates themselves, in the
    statement's unit. *)
Instance repr_hundredths : Repr sint Q :=
  fun coordinate_int coordinate =>
    coordinate == (Sint63.to_Z coordinate_int # 100).

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The indices identify distinct positions, even if the points coincide. *)
Definition point_pair (points : list (Q * Q)) (i j : N) : Prop :=
  (i < len points /\ j < len points)%N /\ i <> j.

(** Squared Euclidean distance between two input positions. *)
Definition dist2 (points : list (Q * Q)) (i j : N) : Q :=
  let p := nth (N.to_nat i) points (0, 0)%Q in
  let q := nth (N.to_nat j) points (0, 0)%Q in
  let dx := (fst p - fst q)%Q in
  let dy := (snd p - snd q)%Q in
  (dx * dx + dy * dy)%Q.

(** [coordinate] is an integer multiple of one hundredth. *)
Definition two_decimals (coordinate : Q) : Prop :=
  exists hundredths : Z, coordinate == hundredths # 100.

(** [@inside closestpair_correct] Input constraints based on the Kattis problem bounds. *)
Record valid_input (points : list (Q * Q)) : Prop := {
  vi_n : (2 <= len points <= 100000)%N;
  vi_points : Forall (fun '(x, y) => two_decimals x /\ two_decimals y /\
    (Qabs x <= 100000)%Q /\ (Qabs y <= 100000)%Q) points;
}.

(** ** Correctness *)

(** [@requirement] The output gives distinct positions with minimum Euclidean distance. *)
Definition closestpair_spec (points : list (Q * Q)) (output : N * N) : Prop :=
  let '(first, second) := output in
  point_pair points first second /\
  forall i j, point_pair points i j -> (dist2 points first second <= dist2 points i j)%Q.

(** ** Complexity *)

(** [@requirement] Runs in $O(n \log(n+1))$ steps, where $n$ is the number of points. *)
Definition closestpair_time_spec (c1 c2 n_x_coordinates steps : nat) : Prop :=
  (steps <= c1 * ((n_x_coordinates + 1) * (Nat.log2 (n_x_coordinates) + 1)) + c2)%nat.

(** ** Interface *)

(** Find two distinct points with minimum Euclidean distance, using exact decimal
    coordinates.
    - Input [points]: Exact decimal point coordinates as [(x, y)] pairs.
    - Output [output]: The output identifies two distinct input positions attaining the minimum Euclidean distance between the exact decimal coordinates. *)
Program closestpair : array (sint * sint) -> uint * uint.

(** [@example closestpair]
    - Sample: 1
    - Case: 1
    - Input [points]: [(1.12, 0); (0, 0.51)]%Q
    - Output [output]: (1, 0)
*)

(** [@example closestpair]
    - Sample: 1
    - Case: 2
    - Input [points]: [(158, 12); (123, 15); (1859, -1489)]%Q
    - Output [output]: (1, 0)
*)

(** [@example closestpair]
    - Sample: 1
    - Case: 3
    - Input [points]: [(21.12, -884.2); (18.18, 43.34); (21.12, -884.2)]%Q
    - Output [output]: (0, 2)
*)

(** ** Bridge *)

(** [@requirement closestpair_spec] [@fold full
    correctness statement] On valid represented inputs,
    the program returns a represented output satisfying
    [closestpair_spec]. *)
Specification closestpair_correct :
  forall (points : list (Q * Q)) (points_arr : array (sint * sint)),
  valid_input points ->
  repr points_arr points ->
  exists output : N * N,
    repr (closestpair points_arr) output /\
    closestpair_spec points output.

(** ** Complexity *)

(** [@hide] [closestpair_cost] is the cost translation of [closestpair] (the judge
    recomputes it and compares) ... *)
Complexity closestpair_cost for closestpair.

(** [@fold complexity bound] ... and runs in at most $c_1 (n + 1) (\log_2 n + 1) + c_2$ steps of the cost model on a valid input, $n$ the number of points (the presort, then the divide and conquer with a linear merge and strip per level), for two constants
    quantified before the inputs, on every valid input. [@requirement closestpair_time_spec] *)
Specification closestpair_time : exists c1 c2 : nat,
  forall (points : list (Q * Q)) (points_arr : array (sint * sint)),
    valid_input points -> repr points_arr points ->
    closestpair_time_spec c1 c2 (size points_arr) (cost1 closestpair_cost points_arr).

(** [@hide] The kernel primitives (int, array, float,
    string) and their axioms. *)
Allowed Primitive Axioms.
