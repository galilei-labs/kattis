(** * Chicken Joggers *)

(** ** Description *)

(** Trails connect intersections in a tree, with the campus at intersection
    1. Joggers start and finish at the campus, running exactly the specified
    distance; they may turn around inside a trail. Add the fewest lamps so
    every trail that any such jogger can use has a lamp at one of its ends.

    [@kattis joggers]
    - Difficulty: 5.2
    - CPU time limit: 1 second
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - $2 \le n \le 5 \times 10^{4}$ intersections forming a tree; trail lengths: $1 \le d_i \le 100$ metres.
    - Jogging distance: $1 \le S \le 10^{4}$ metres; at most one existing lamp per intersection. *)

(** ** Examples *)

(** - Input convention: Intersection count and jogging distance, trail endpoints and lengths, then the count and intersection numbers of existing lamps.
    - Output convention: The minimum number of additional lamps. *)
(* Input:
5 6
1 2 1
1 3 1
4 3 3
3 5 2
1
1
Output:
1
*)

(** ** [@hide] Environment *)
(* @function        joggers
   @signature       uint -> uint -> array (uint * uint * uint) -> array uint -> uint
   @math_signature  N -> N -> list (N * N * N) -> list N -> N
   @summary         [joggers intersection_count jog_distance trails lamps]: the woods have
                    [intersection_count] intersections numbered from one, with
                    the campus at $1$,
                    each trail record $(a,b,d)$ joins $a$ and $b$ and is $d$ metres long, and lamps already stand at
                    the intersections listed in [lamps]. A jogger runs
                    exactly [jog_distance] metres from the campus back to
                    the campus, turning around anywhere, even inside a
                    trail. The result is the least number of new lamps,
                    placed at intersections, such that every trail some
                    jogger may run on has a lamp at one of its two ends.
                    It runs in at most $c_1 (n + t + l + 1) + c_2$ steps of
                    the cost model on a valid input, $n$ the number of
                    intersections, $t$ of trails and $l$ of lamps (one
                    traversal, then the tree dynamic programming), for two
                    constants $c_1,c_2$.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray
  Reals.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope N_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The entry at zero-based index [k] in [l], or zero beyond the end. *)
Definition get (l : list N) (k : N) : N :=
  nth (N.to_nat k) l 0.

(** Embed the natural number [value] in the real numbers. *)
Definition rN (value : N) : R := IZR (Z.of_N value).

(** [intersection] is a valid one-based intersection number. *)
Definition inter
  (intersection_count intersection : N) : Prop :=
  1 <= intersection <= intersection_count.

(** An undirected trail [(u, v, length)] between intersections [u] and [v],
    with its length in metres. *)
Definition trail_record := (N * N * N)%type.

(** The trail at zero-based index [j], or [(0, 0, 0)] if absent. Trail
    positions refer to this index, not to an intersection ID. *)
Definition trail_at (network : list trail_record) (j : N) := nth (N.to_nat j) network (0,0,0).

(** Following the trails [trails] in order leads from [from_node] to
    [to_node]. *)
Fixpoint chain (network : list trail_record)
  (from_node : N) (trails : list N) (to_node : N) : Prop :=
  match trails with
  | [] => from_node = to_node
  | j :: rest => j < len network /\
      let a := fst (fst (trail_at network j)) in
      let b := snd (fst (trail_at network j)) in
      (a = from_node /\ chain network b rest to_node) \/
      (b = from_node /\ chain network a rest to_node)
  end.

(** A route from [from_node] to [to_node]: adjacent trails, none used
    twice. *)
Definition route (network : list trail_record)
  (from_node : N) (trails : list N) (to_node : N) : Prop :=
  chain network from_node trails to_node /\
    NoDup trails.

(** A position on a trail: its zero-based trail index and the distance in metres
    from that trail's first endpoint. *)
Definition place : Type := (N * R)%type.

(** [spot] names an existing trail and a distance between zero and that trail's
    length, inclusive. *)
Definition in_woods (network : list trail_record)
  (spot : place) : Prop :=
  fst spot < len network /\
  (0 <= snd spot <= rN (snd (trail_at network (fst spot))))%R.

(** The place [spot] is the intersection [intersection]. *)
Definition at_inter
  (network : list trail_record)
  (spot : place) (intersection : N) : Prop :=
  (snd spot = 0%R /\ fst (fst (trail_at network (fst spot))) = intersection) \/
  (snd spot = rN (snd (trail_at network (fst spot))) /\
   snd (fst (trail_at network (fst spot))) = intersection).

(** One leg of a run goes straight along one trail, or switches trails
    at an intersection; its length is the distance covered on the
    trail. *)
Definition leg_ok
  (network : list trail_record)
  (spot next_spot : place) : Prop :=
  fst spot = fst next_spot \/
  exists intersection,
    at_inter network spot intersection /\
    at_inter network next_spot intersection.

(** The distance between two positions on the same trail; zero for positions on
    different trails. A valid change of trails occurs at a shared intersection. *)
Definition leg_len (spot next_spot : place) : R :=
  if fst spot =? fst next_spot then Rabs (snd spot - snd next_spot)
  else 0%R.

(** Every consecutive pair of positions, beginning at [spot] and continuing through
    [turns], satisfies [leg_ok]. *)
Fixpoint legs_ok
  (network : list trail_record)
  (spot : place) (turns : list place) : Prop :=
  match turns with
  | [] => True
  | next_spot :: turns' =>
      leg_ok network spot next_spot /\
      legs_ok network
        next_spot turns'
  end.

(** The total length of the legs from [spot] through [turns], computed using
    [leg_len]. *)
Fixpoint run_len (spot : place) (turns : list place) : R :=
  match turns with
  | [] => 0%R
  | next_spot :: turns' =>
      (leg_len spot next_spot + run_len next_spot turns')%R
  end.

(** A jogger's run: from [spot] through the turning points [turns],
    starting and finishing at the campus (intersection 1), exactly [jog_distance]
    metres long. *)
Definition jog
  (network : list trail_record)
  (jog_distance : N) (spot : place) (turns : list place) : Prop :=
  Forall (in_woods network) (spot :: turns) /\
  at_inter network spot 1 /\
  at_inter network (last turns spot) 1 /\
  legs_ok network spot turns
    /\
  run_len spot turns = rN jog_distance.

(** Some leg of the run covers a stretch of trail [j]. *)
Fixpoint runs_on (j : N) (spot : place)
  (turns : list place) : Prop :=
  match turns with
  | [] => False
  | next_spot :: turns' =>
      (fst spot = j /\ fst next_spot = j /\ snd spot <> snd next_spot) \/
      runs_on j next_spot turns'
  end.

(** Trail [j] may be used by some jogger. *)
Definition used
  (network : list trail_record)
  (jog_distance j : N) : Prop :=
  exists spot turns,
    jog network jog_distance spot turns /\
    runs_on j spot turns.

(** New lamps: distinct intersections. *)
Definition placement (intersection_count : N)
  (new_lamps : list N) : Prop :=
  NoDup new_lamps /\ Forall (inter intersection_count) new_lamps.

(** [intersection] has either an existing lamp or one of [new_lamps]. *)
Definition lit (lamps new_lamps : list N)
  (intersection : N) : Prop :=
  In intersection lamps \/ In intersection new_lamps.

(** Every trail a jogger may use has a lamp at one of its ends. *)
Definition safe (jog_distance : N)
  (network : list trail_record) (lamps new_lamps : list N) : Prop :=
  forall j, j < len network ->
    used network jog_distance j ->
    lit lamps new_lamps (fst (fst (trail_at network j))) \/
    lit lamps new_lamps (snd (fst (trail_at network j))).

(** [@inside joggers_correct] Bounds on the trail tree and existing lamps. *)
Record valid_input (intersection_count jog_distance : N)
  (network : list trail_record) (lamps : list N) : Prop := {
  vi_n : 2 <= intersection_count <= 50000;
  vi_s : 1 <= jog_distance <= 10 ^ 4;
  vi_trails : len network = intersection_count - 1;
  vi_edges : Forall (fun '(a,b,d) => inter intersection_count a /\ inter intersection_count b /\ 1 <= d <= 100) network;
  (* Together these two fields guarantee exactly one route between any pair of intersections. *)
  vi_route : forall a b, inter intersection_count a -> inter intersection_count b -> exists indices, route network a indices b;
  vi_route_unique : forall a b indices other, route network a indices b -> route network a other b -> indices = other;
  vi_L : len lamps <= intersection_count;
  vi_l : Forall (inter intersection_count) lamps;
  vi_l_distinct : NoDup lamps;
}.

(** ** Correctness *)

(** [@requirement] The minimum number of additional lamps needed to light all usable trails. *)
Definition joggers_spec n s (network : list trail_record) lamps output : Prop :=
  (exists added, placement n added /\ safe s network lamps added /\ len added = output) /\
  forall added, placement n added -> safe s network lamps added -> output <= len added.

(** ** Complexity *)

(** [@requirement] Runs in $O(V+E+L+1)$ steps, where $V$ is the intersection count, $E$ the trail count, and $L$ the number of lamps. *)
Definition joggers_time_spec (c1 c2 n_intersection_count n_trails n_lamps steps : nat) : Prop :=
  (steps <= c1 * (n_intersection_count + n_trails + n_lamps + 1) + c2)%nat.

(** ** Interface *)

(** Add the fewest lamps so every trail usable by an allowed jog has a lamp
    at one of its ends. Each jog starts and finishes at the campus, intersection
    1, and may turn around inside trails.
    - Input [intersection_count]: Number of intersections, numbered from one.
    - Input [jog_distance]: Exact length of each jog, in metres.
    - Input [trails]: [(u, v, length)] records giving two intersections and
      the trail length in metres.
    - Input [lamps]: Intersection numbers with existing lamps.
    - Output [output]: Minimum number of additional lamps making every trail usable by such a jog lit at an endpoint. *)
Program joggers : uint -> uint -> array (uint * uint * uint) -> array uint -> uint.

(** [@example joggers]
    - Sample: 1
    - Input [intersection_count]: 5
    - Input [jog_distance]: 6
    - Input [trails]: [(1,2,1); (1,3,1); (4,3,3); (3,5,2)]%N
    - Input [lamps]: [1]
    - Output [output]: 1
*)

(** ** Bridge *)

(** [@requirement joggers_spec] [@fold full correctness statement] On
    valid represented inputs, [joggers] returns a represented output
    satisfying [joggers_spec]. *)
Specification joggers_correct :
  forall (n s : N) (trails : list trail_record) (lamps : list N)
    (xn xs : uint) (xe : array (uint * uint * uint)) (xl : array uint),
  valid_input n s trails lamps -> repr xn n -> repr xs s -> repr xe trails ->
  repr xl lamps ->
  exists o : N, repr (joggers xn xs xe xl) o /\ joggers_spec n s trails lamps o.

(** ** Complexity *)

(** [@hide] [joggers_cost] is the cost translation of [joggers] (the judge
    recomputes it and compares) ... *)
Complexity joggers_cost for joggers.

(** [@fold complexity bound] ... and runs in at most $c_1 (n + t + l + 1) + c_2$ steps of the cost model on a valid input, $n$ the number of intersections, $t$ of trails and $l$ of lamps (one traversal, then the tree dynamic programming), for two constants
    quantified before the inputs, on every valid input. [@requirement joggers_time_spec] *)
Specification joggers_time : exists c1 c2 : nat,
  forall (n s : N)
         (trails : list trail_record) (lamps : list N)
         (xn xs : uint)
         (xe : array (uint * uint * uint)) (xl : array uint),
  valid_input n s trails lamps -> repr xn n -> repr xs s -> repr xe trails -> repr xl lamps ->
  joggers_time_spec c1 c2 (size xn) (size xe) (size xl) (cost4 joggers_cost xn xs xe xl).

(** [@hide] The kernel primitives (int, array, float, string) and their
    axioms. *)
Allowed Primitive Axioms.

(** [@hide] The four classical axioms Stdlib's reals rest on: the math
    side is over R. *)
Allowed Axioms ClassicalDedekindReals.sig_forall_dec
  ClassicalDedekindReals.sig_not_dec Classical_Prop.classic
  FunctionalExtensionality.functional_extensionality_dep.
