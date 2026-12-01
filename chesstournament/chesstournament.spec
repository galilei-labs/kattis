(** * Chess Tournament *)

(** ** Description *)

(** Decide whether reported wins and draws admit consistent numerical skill
    levels: a win requires a strictly higher level, and a draw requires
    equal levels.

    [@kattis chesstournament]
    - Difficulty: 5.0
    - CPU time limit: 4 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Player count: $2 \le n \le 5 \times 10^{4}$; Match count: $1 \le m \le 2.5 \times 10^{5}$.
    - At most one match per pair; every player appears in at least one
      match. *)

(** ** Examples *)

(** - Input convention: Participant and relation counts, followed by relations of the form K = L or K > L.
    - Output convention: consistent if the relations admit skill levels; inconsistent otherwise. *)
(* Input:
3 3
0 > 1
1 = 2
0 = 2
Output:
inconsistent
*)

(** ** [@hide] Environment *)

(* @function        chess_consistent
   @signature       uint -> array (match_result uint) -> bool
   @math_signature  N -> list (match_result N) -> bool
   @summary         [chess_consistent player_count matches] takes reports about
                    players numbered from zero, with [player_count] players
                    in total. [Win a b] says [a] beat [b]; [Draw a b] says they drew.
                    It returns [true] exactly when one assignment of skill
                    levels explains every report: each winner has strictly
                    greater skill than the loser, and drawn players have equal
                    skill. The text output is "consistent" or "inconsistent".
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray.
From StdGalilei Require Import repr.
Import ListNotations.
Open Scope N_scope.

(* Each match line "K s L" becomes [Win K L] for '>' or [Draw K L] for '='. *)

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** A reported win or draw between zero-based player IDs. *)
Inductive match_result (A : Type) :=
| Win : A -> A -> match_result A
| Draw : A -> A -> match_result A.

(** [@hide] Constructor argument declarations. *)
Arguments Win {A}.
Arguments Draw {A}.

(** [@hide] Matching report constructors represent their player IDs. *)
Instance repr_match_result : Repr (match_result uint) (match_result N) :=
  fun game_int game => match game_int, game with
  | Win a_int b_int, Win a b
  | Draw a_int b_int, Draw a b => repr a_int a /\ repr b_int b
  | _, _ => False
  end.

(** The two players, in increasing order, regardless of who won. *)
Definition player_pair (game : match_result N) : N * N :=
  match game with
  | Win a b | Draw a b => (N.min a b, N.max a b)
  end.

(** A win requires strictly greater skill; a draw requires equal skill. *)
Definition explains (skills : N -> Z) (game : match_result N) : Prop :=
  match game with
  | Win a b => (skills a > skills b)%Z
  | Draw a b => skills a = skills b
  end.

(** [@inside chess_consistent_correct] The tournament limits and match constraints. *)
Record valid_input (player_count : N) (matches : list (match_result N)) : Prop := {
  vi_n : 2 <= player_count <= 50000;
  vi_m : 1 <= len matches <= 250000;
  vi_players : Forall (fun game => match game with
    | Win a b | Draw a b => a < player_count /\ b < player_count
    end) matches;
  (* At most one report per unordered pair of players, regardless of their order
     in the report or the outcome of the match. *)
  vi_one_match : NoDup (map player_pair matches);
  (* Every player appears in at least one report. *)
  vi_every_player : forall player, player < player_count ->
    exists game, In game matches /\
      match game with Win a b | Draw a b => a = player \/ b = player end;
}.

(** ** Correctness *)

(** Skill levels can satisfy every reported result. *)
Definition consistent (matches : list (match_result N)) : Prop :=
  exists skills : N -> Z, Forall (explains skills) matches.

(** [@requirement] The output says whether the reported results are consistent. *)
Definition chess_consistent_spec (player_count : N) (matches : list (match_result N))
  (output : bool) : Prop :=
  output = true <-> consistent matches.

(** ** Interface *)

(** Decide whether reported wins and draws admit consistent numerical skill levels: a win
    requires a strictly higher level, and a draw requires equal levels.
    - Input [player_count]: Number of participants, numbered from zero.
    - Input [matches]: [Win winner loser] reports a win; [Draw player_a player_b] reports a draw.
    - Output [output]: [true] exactly when numerical skill levels can satisfy every equality and strict-order relation. *)
Program chess_consistent :
  uint -> array (match_result uint) -> bool.

(** [@example chess_consistent]
    - Sample: 1
    - Input [player_count]: 3
    - Input [matches]: [Win 0 1; Draw 1 2; Draw 0 2]%N
    - Output [output]: false
*)

(** ** Bridge *)

(** [@requirement chess_consistent_spec] [@fold full
    correctness statement] On valid represented inputs,
    the program returns a represented output satisfying
    [chess_consistent_spec]. *)
Specification chess_consistent_correct :
  forall (n : N) (matches : list (match_result N)) (xn : uint) (rows : array (match_result uint)),
  valid_input n matches -> repr xn n ->
  repr rows matches ->
  exists b : bool, repr (chess_consistent xn rows) b /\ chess_consistent_spec n matches b.

(** [@hide] The kernel primitives (int, array, float,
    string) and their axioms. *)
Allowed Primitive Axioms.
