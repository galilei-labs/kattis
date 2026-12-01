(** * Security Badge *)

(** ** Description *)

(** Rooms in an office are connected by electronic door locks. Each lock
    permits passage in one direction only and accepts badges whose ID numbers
    lie between its lower and upper bounds, inclusive. Permission to pass in
    the reverse direction is separate.

    Count the badge numbers from one through the given badge count that let
    a person travel from the starting room to the destination. The person
    must use the same badge at every lock along the route.

    [@kattis securitybadge]
    - Difficulty: 7.0
    - CPU time limit: 3 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Vertex count: $2 \le n \le 10^{3}$; Directed edge count: $1 \le m \le 5 \times 10^{3}$.
    - Labels: $1 \le b \le B \le 10^{9}$.
    - Source and destination differ; each ordered vertex pair has at most
      one edge, with an allowed interval whose endpoints satisfy $1 \le l \le r \le B$. *)

(** ** Examples *)

(** - Input convention: Vertex, edge and label counts; source and destination; then edges with inclusive label ranges.
    - Output convention: The count of labels permitting a source-to-destination path. *)
(* Input:
4 5 10
3 2
1 2 4 7
3 1 1 6
3 4 7 10
2 4 3 5
4 2 8 9
Output:
5
*)

(** ** [@hide] Environment *)

(* @function        securitybadge
   @signature       uint -> uint -> uint -> uint -> array (lock_record uint) -> uint
   @math_signature  N -> N -> N -> N -> list (lock_record N) -> N
   @summary         [securitybadge room_count badge_count start
                    destination locks] counts the badge numbers badge in
                    1 .. badge_count that can get from room start to room
                    destination, the rooms being 1 .. room_count. Each lock
                    leads from [lock_source] to [lock_target] and accepts badges
                    [lowest_badge] .. [highest_badge] (inclusive). A
                    badge gets from start to destination when some
                    sequence of locks it passes leads from start to
                    destination.
                    It runs in at most $c_1(L+1)(n+L+\lfloor\log_2 L\rfloor+1)+c_2$
                    steps of the cost model on a valid input, $n$ the
                    number of rooms and $L$ of locks (the sort of the interval
                    bounds, then one reachability search per elementary
                    interval), for two constants $c_1,c_2$.
*)
From Stdlib Require Import ZArith NArith List Uint63 PArray
  Relations.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope N_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** A directed lock from [lock_source] to [lock_target], accepting every
    badge from [lowest_badge] through [highest_badge], inclusive. Fields use
    [uint] on the machine side and [N] on the mathematical side. *)
Record lock_record (A : Type) := Lock {
  lock_source : A;
  lock_target : A;
  lowest_badge : A;
  highest_badge : A;
}.

(** [@hide] Constructor and projection argument declarations. *)
Arguments Lock {A}.
Arguments lock_source {A}.
Arguments lock_target {A}.
Arguments lowest_badge {A}.
Arguments highest_badge {A}.

(** [@hide] Machine locks represent each mathematical field. *)
Instance repr_lock_record : Repr (lock_record uint) (lock_record N) :=
  fun lock_int lock =>
    repr (lock_source lock_int) (lock_source lock) /\
    repr (lock_target lock_int) (lock_target lock) /\
    repr (lowest_badge lock_int) (lowest_badge lock) /\
    repr (highest_badge lock_int) (highest_badge lock).

(** [@hide] The cost translation and machine-record witness for the bound below. *)
Elpi complexity lock_record.
Elpi complexity lock_source.
Elpi complexity lock_target.
Elpi complexity lowest_badge.
Elpi complexity highest_badge.
Instance witness_lock_record : Witness (lock_record uint)
  (fun CM lock => lock_record_cost CM uint (int_cost CM) lock) :=
  fun lock => match lock with
    | Lock src dst lo hi => Lock_cost stepsCM uint (int_cost stepsCM)
        src (witness src) dst (witness dst) lo (witness lo) hi (witness hi)
    end.

(** A directed lock allows the same badge throughout its inclusive range. *)
Definition step
  (locks : list (lock_record N))
  (badge room next : N) : Prop :=
  exists lo hi, In (Lock room next lo hi) locks /\ lo <= badge <= hi.

(** [badge] is a valid ID from $1$ through [badge_count] and opens every
    lock along some walk from [start] to [destination]. *)
Definition good (badge_count start destination : N)
  (locks : list (lock_record N))
  (badge : N) : Prop :=
  1 <= badge <= badge_count /\ clos_refl_trans N (step locks badge) start
    destination.

(** [@inside securitybadge_correct] Bounds and uniqueness of directed locks. *)
Record valid_input (room_count badge_count start destination : N)
  (locks : list (lock_record N)) : Prop := {
  vi_n : 2 <= room_count <= 1000;
  vi_l : 1 <= len locks <= 5000;
  vi_b : 1 <= badge_count <= 10 ^ 9;
  vi_s : 1 <= start <= room_count;
  vi_d : 1 <= destination <= room_count;
  vi_sd : start <> destination;
  vi_locks : Forall (fun lock =>
    (1 <= lock_source lock <= room_count) /\ (1 <= lock_target lock <= room_count) /\
    lock_source lock <> lock_target lock /\
    1 <= lowest_badge lock <= highest_badge lock /\ highest_badge lock <= badge_count) locks;
  (* At most one lock leads from room [a] to room [b], regardless of its badge range. *)
  vi_pairs : NoDup (map (fun lock => (lock_source lock, lock_target lock)) locks);
}.

(** ** Correctness *)

(** [@requirement] Count badge IDs that allow travel from the start to the destination. *)
Definition securitybadge_spec (badge_count start destination : N) (locks : list (lock_record N)) (output : N) : Prop :=
  exists badges, NoDup badges /\ (forall badge, In badge badges <-> good badge_count start destination locks badge) /\
    output = len badges.

(** ** Complexity *)

(** [@requirement] Runs in $O((E+1)(V+E+\log(E+2)))$ steps, where $V$ is the room count and $E$ the number of locks. *)
Definition securitybadge_time_spec (c1 c2 n_locks n_room_count steps : nat) : Prop :=
  (steps <= c1 * ((n_locks + 1) * (n_room_count + n_locks + Nat.log2 (n_locks) + 1)) + c2)%nat.

(** ** Interface *)

(** Count the badge IDs that permit travel from the starting room to the
    destination using the same badge at every directed lock along the route.
    - Input [room_count]: Number of rooms.
    - Input [badge_count]: Largest badge ID; IDs start at one.
    - Input [start]: Starting room.
    - Input [destination]: Room to reach.
    - Input [locks]: Directed lock records in input order. Both badge limits are inclusive.
    - Output [output]: Number of badge IDs for which such a route exists. *)
Program securitybadge : uint -> uint -> uint -> uint -> array (lock_record uint) -> uint.

(** [@example securitybadge]
    - Sample: 1
    - Input [room_count]: 4
    - Input [badge_count]: 10
    - Input [start]: 3
    - Input [destination]: 2
    - Input [locks]: [Lock 1 2 4 7; Lock 3 1 1 6; Lock 3 4 7 10; Lock 2 4 3 5; Lock 4 2 8 9]%N
    - Output [output]: 5
*)

(** ** Bridge *)

(** [@requirement securitybadge_spec] [@fold full
    correctness statement] On valid represented inputs,
    the program returns a represented [output] satisfying
    [securitybadge_spec]. *)
Specification securitybadge_correct :
  forall (n b s d : N) (locks : list (lock_record N))
         (xn xb xs xd : uint) (xe : array (lock_record uint)),
  valid_input n b s d locks -> repr xn n ->
  repr xb b -> repr xs s ->
  repr xd d ->
  repr xe locks ->
  exists output : N,
    repr (securitybadge xn xb xs xd xe)
      output /\ securitybadge_spec b s d locks output.

(** ** Complexity *)

(** [@hide] [securitybadge_cost] is the cost translation of [securitybadge] (the judge
    recomputes it and compares) ... *)
Complexity securitybadge_cost for securitybadge.

(** [@fold complexity bound] ... and runs in at most
    $c_1(L+1)(n+L+\lfloor\log_2 L\rfloor+1)+c_2$ cost-model steps, where $n$ is
    the number of rooms and $L$ the number of locks (sorting the interval bounds,
    then one reachability search per elementary interval), for two constants
    quantified before the inputs, on every valid input. [@requirement securitybadge_time_spec] *)
Specification securitybadge_time : exists c1 c2 : nat,
  forall (n b s d : N)
         (locks : list (lock_record N))
         (xn xb xs xd : uint)
         (xe : array (lock_record uint)),
  valid_input n b s d locks -> repr xn n ->
  repr xb b -> repr xs s ->
  repr xd d ->
  repr xe locks ->
  securitybadge_time_spec c1 c2 (size xe) (size xn) (cost5 securitybadge_cost xn xb xs xd xe).

(** [@hide] The permitted kernel primitives and their
    axioms. *)
Allowed Primitive Axioms.
