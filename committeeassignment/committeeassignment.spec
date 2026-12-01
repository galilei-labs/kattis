(** * Committee Assignment *)

(** ** Description *)

(** Assign every department member to exactly one committee. Some pairs of
    members do not get along and must be assigned to different committees.
    Find the fewest committees needed to separate all such pairs. Members
    not named in an incompatible pair can join any committee.

    [@kattis committeeassignment]
    - Difficulty: 7.0
    - CPU time limit: 1 second
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Vertex count: $1 \le n \le 15$; at most $n(n-1)/2$ incompatible pairs.
    - Names contain at most $20$ uppercase or lowercase letters. *)

(** ** Examples *)

(** - Input convention: Per case: vertex and edge counts, followed by pairs of names; 0 0 ends input.
    - Output convention: One minimum number of independent groups per case. *)
(* Input:
5 0
5 2
wally alice
wally dilbert
5 3
greg don
greg bill
don bill
0 0
Output:
1
2
3
*)

(** ** [@hide] Environment *)

(* @function        committees
   @signature       uint -> array (PrimString.string * PrimString.string) -> uint
   @math_signature  N -> list (String.string * String.string) -> N
   @summary         [committees member_count conflicts] returns the minimum
                    number of committees needed to assign every department
                    member to exactly one committee, with the two members
                    in each conflict pair assigned to different committees.
                    It indexes member names, then uses iterative deepening to
                    find a colouring with the fewest colours.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray
  PrimString.
From Stdlib Require String Ascii.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope N_scope.

(* Each conflict line gives a pair of member names. *)

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** A letter a-z or A-Z, read through its byte code. *)
Definition is_letter (character : Ascii.ascii) : Prop :=
  let code := Ascii.N_of_ascii character in
  (65 <= code <= 90) \/ (97 <= code <= 122).

(** A name: a sequence of up to 20 lowercase and/or
    uppercase letters. *)
Definition name (candidate : String.string) : Prop :=
  N.of_nat (String.length candidate) <= 20 /\
  Forall is_letter (String.list_ascii_of_string candidate).

(** A member occurs on either side of an incompatible pair. *)
Definition listed (conflicts : list (String.string * String.string))
  (member : String.string) : Prop :=
  exists a b, In (a, b) conflicts /\ (member = a \/ member = b).

(** Incompatible members belong to different committees. *)
Definition separates (conflicts : list (String.string * String.string))
    (committee_of : String.string -> N) : Prop :=
  Forall (fun '(a, b) => committee_of a <> committee_of b) conflicts.

(** The members in the input can be assigned to the given number of committees,
    with each incompatible pair assigned to different committees. Unlisted members
    have no separation constraints. *)
Definition feasible (conflicts : list (String.string * String.string))
  (committee_count : N) : Prop :=
  exists committee_of : String.string -> N,
    0 < committee_count /\
    (forall member, listed conflicts member -> committee_of member < committee_count) /\
    separates conflicts committee_of.

(** [@inside committees_correct] Input constraints based on the Kattis problem bounds. *)
Record valid_input (member_count : N)
  (conflicts : list (String.string * String.string)) : Prop := {
  vi_n : 1 <= member_count <= 15;
  vi_m : len conflicts <= member_count * (member_count - 1) / 2;
  vi_conflicts : Forall (fun '(a, b) => a <> b /\ name a /\ name b) conflicts;
  (* The roster contains every name mentioned in a conflict and may also include
     members who have no conflicts. *)
  vi_members : exists members : list String.string,
    len members = member_count /\ NoDup members /\
    forall member, listed conflicts member ->
      In member members;
}.

(** ** Correctness *)

(** [@requirement] The output is the minimum number of committees separating every incompatible pair. *)
Definition committees_spec (member_count : N)
  (conflicts : list (String.string * String.string)) (output : N) : Prop :=
  feasible conflicts output /\ forall other, feasible conflicts other -> output <= other.

(** ** Complexity *)

(** [@requirement] Runs in $O((n+1)^{n+3}+(m+1)(n+\log(m+2)))$ steps, where $n$ is the member count and $m$ the number of incompatible pairs. *)
Definition committees_time_spec (c1 c2 n_member_count n_conflicts steps : nat) : Prop :=
  (steps <= c1 * ((n_member_count + 1) ^ (n_member_count + 3) + (n_conflicts + 1) * (n_member_count + Nat.log2 (n_conflicts) + 1)) + c2)%nat.

(** ** Interface *)

(** Assign department members to the fewest committees so that no incompatible
    pair serves on the same committee.
    - Input [member_count]: Total number of department members.
    - Input [conflicts]: Pairs of members who cannot serve together.
    - Output [output]: Minimum number of committees needed. *)
Program committees : uint -> array (PrimString.string * PrimString.string) -> uint.

(** [@example committees]
    - Sample: 1
    - Case: 1
    - Input [member_count]: 5
    - Input [conflicts]: []
    - Output [output]: 1
*)

(** [@example committees]
    - Sample: 1
    - Case: 2
    - Input [member_count]: 5
    - Input [conflicts]: [("wally", "alice"); ("wally", "dilbert")]%string
    - Output [output]: 2
*)

(** [@example committees]
    - Sample: 1
    - Case: 3
    - Input [member_count]: 5
    - Input [conflicts]: [("greg", "don"); ("greg", "bill"); ("don", "bill")]%string
    - Output [output]: 3
*)

(** ** Bridge *)

(** [@requirement committees_spec] [@fold full
    correctness statement] On valid represented inputs,
    the program returns a represented output satisfying
    [committees_spec]. *)
Specification committees_correct :
  forall (n : N) (rows : list (String.string * String.string))
         (x : uint) (y : array (PrimString.string * PrimString.string)),
  valid_input n rows -> repr x n ->
  repr y rows ->
  exists k : N, repr (committees x y) k /\ committees_spec n rows k.

(** ** Complexity *)

(** [@hide] [committees_cost] is the cost translation of [committees] (the judge
    recomputes it and compares) ... *)
Complexity committees_cost for committees.

(** [@fold complexity bound] ... and runs in at most
    $c_1((n+1)^{n+3}+(m+1)(n+\lfloor\log_2(\max\{1,m\})\rfloor+1))+c_2$
    cost-model steps, where $n$ is the number of members and $m$ the number of
    incompatible pairs. Names are assigned by binary search and insertion in
    a sorted table. The iterative-deepening colouring search visits at most
    $k^p$ nodes for $k$ colours and $p\le n$ members, checking at most $p$ earlier
    neighbours per node. The bound holds for two constants
    quantified before the inputs, on every valid input. [@requirement committees_time_spec] *)
Specification committees_time : exists c1 c2 : nat,
  forall (n : N) (rows : list (String.string * String.string))
         (x : uint)
         (y : array (PrimString.string * PrimString.string)),
  valid_input n rows -> repr x n ->
  repr y rows ->
  committees_time_spec c1 c2 (size x) (size y) (cost2 committees_cost x y).

(** [@hide] The kernel primitives (int, array, float,
    string) and their axioms. *)
Allowed Primitive Axioms.
