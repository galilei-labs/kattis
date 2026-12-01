(** * Cuboid Slicing Game *)

(** ** Description *)

(** Determine the winner under optimal play in a game on integer-sized
    cuboids. Each move removes one unit-thick slice perpendicular to each
    axis from one cuboid, leaving up to eight smaller cuboids. The player
    making the last move wins.

    [@kattis cuboidslicinggame]
    - Difficulty: 4.2
    - CPU time limit: 3 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Cuboid count: $1 \le n \le 100$.
    - Each integer side length satisfies $1 \le s \le 30$. *)

(** ** Examples *)

(** - Input convention: Starting player, cuboid count, then three integer dimensions per cuboid.
    - Output convention: RUBEN or ALBERT, identifying the winning player under optimal play. *)
(* Input:
RUBEN
1
4 1 7
Output:
RUBEN
*)

(** ** [@hide] Environment *)

(* @function        winner
   @signature       player -> array (uint * uint * uint) -> player
   @math_signature  player -> list (N * N * N) -> player
   @summary         [winner first_player cuboids] returns the winner under optimal
                    play when [first_player] moves first. Each cuboid is given
                    by its three side lengths. A move cuts one cuboid along
                    three planes through it, leaving up to eight smaller
                    cuboids; the player who removes the last cuboid wins.
                    It runs in at most $c_1 ((M + 1)^6 + N) + c_2$ steps of
                    the cost model on a valid input, $M$ the largest side
                    ([largest_side] of the cuboids) and $N$ the number of
                    cuboids (the Grundy table over the canonical cuboids up
                    to M, $M^3$ of them with at most $M^3$ cuts each, and two folds over the input), for two constants $c_1,c_2$.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope N_scope.

(** ** Definitions *)

(** The two players, using the same player type in machine and mathematical results. *)
Inductive player := Ruben | Albert.

(** [@hide] Machine and mathematical player values are
    identical. *)
Instance repr_player : Repr player player :=
  fun machine_player math_player => machine_player = math_player.

(** [@hide] The cost translation of [player] and the witness of a machine
    player (the vocabulary of [KattisLib.Cost]), for the bound below. *)
Elpi complexity player.
Instance witness_player : Witness player (fun CM p => player_cost CM p) :=
  fun p => match p with
  | Ruben => Ruben_cost stepsCM
  | Albert => Albert_cost stepsCM
  end.

(** The other player. *)
Definition opponent (who : player) : player :=
  match who with Ruben => Albert | Albert => Ruben end.

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The three side lengths of a cuboid. *)
Definition cuboid : Type := (N * N * N)%type.
(** The cuboids remaining in the game. *)
Definition position : Type := list cuboid.

(** Cutting a side of length [side] at plane [cut] leaves lengths [cut - 1] and
    [side - cut]. *)
Definition sides (side cut : N) : list N :=
  [cut - 1; side - cut].

(** The cuboids remaining after cuts at [x_cut], [y_cut], and [z_cut] along
    the three sides. All combinations of the remaining side lengths are included;
    pieces with a zero side length are discarded. *)
Definition pieces
  (x_side y_side z_side x_cut y_cut z_cut : N) : position :=
  filter (fun '(x_rest, y_rest, z_rest) =>
    ((0 <? x_rest) && (0 <? y_rest) && (0 <? z_rest))%bool)
    (flat_map (fun x_rest =>
      flat_map (fun y_rest =>
        map (fun z_rest => (x_rest, y_rest, z_rest)) (sides z_side z_cut))
        (sides y_side y_cut))
      (sides x_side x_cut)).

(** [move position_before position_after] means that a legal move transforms
    [position_before] into [position_after]: choose a cuboid and three cutting
    planes, and replace that cuboid by its pieces. *)
Inductive move : position -> position -> Prop :=
  | move_cut :
    forall before after x_side y_side z_side x_cut y_cut z_cut,
      1 <= x_cut <= x_side -> 1 <= y_cut <= y_side ->
        1 <= z_cut <= z_side ->
      move (before ++ (x_side, y_side, z_side) :: after)
        (before ++ pieces x_side y_side z_side x_cut y_cut z_cut ++ after).

(** [wins state] means that the player to move in [state] has a winning strategy;
    [loses state] means that every legal move leaves the next player a winning
    position. A position is winning exactly when some legal move leaves a losing
    position. A position with no legal move is losing. *)
Inductive wins : position -> Prop :=
  | wins_move : forall state next_state,
      move state next_state -> loses next_state ->
        wins state
with loses : position -> Prop :=
  | loses_all : forall state,
      (forall next_state, move state next_state ->
        wins next_state) ->
      loses state.

(** [@inside winner_correct] Input constraints from the Kattis statement. *)
Record valid_input (first_player : player) (cuboids : position) : Prop := {
  vi_n : 1 <= len cuboids <= 100;
  vi_sides : Forall (fun c => 1 <= fst (fst c) <= 30 /\
    1 <= snd (fst c) <= 30 /\ 1 <= snd c <= 30) cuboids;
}.

(** ** Correctness *)

(** [@requirement]
    The output identifies the winner under optimal play from the initial cuboid
    configuration and starting player. *)
Definition winner_spec (first_player : player)
  (cuboids : position) (output : player) : Prop :=
  (output = first_player <-> wins cuboids) /\
  (output = opponent first_player <-> loses cuboids).

(** ** Complexity *)

(** The longest side of [c], independent of the order of its dimensions. *)
Definition cuboid_max_side (c : cuboid) : nat :=
  let '(x, y, z) := c in N.to_nat (N.max x (N.max y z)).

(** The largest dimension of any cuboid in the position, or $0$ for an
    empty position. This bounds the dimensions needed in the Grundy table. *)
Fixpoint largest_side (cuboids : position) : nat :=
  match cuboids with
  | [] => 0%nat
  | c :: rest => Nat.max (cuboid_max_side c) (largest_side rest)
  end.

(** [@requirement] Runs in $O((M+1)^6+n)$ steps for $n$ cuboids with largest side $M$. *)
Definition winner_time_spec (c1 c2 m n steps : nat) : Prop :=
  (steps <= c1 * ((m + 1) ^ 6 + n) + c2)%nat.

(** ** Interface *)

(** Determine the winner under optimal play in a game on integer-sized cuboids. Each move
    removes one unit-thick slice perpendicular to each axis from one cuboid, leaving up
    to eight smaller cuboids. The player making the last move wins.
    - Input [first_player]: Player making the first move.
    - Input [cuboids]: Side lengths of each cuboid, as [((x, y), z)].
    - Output [output]: The output identifies the winner under optimal play from the initial cuboid configuration and starting player. *)
Program winner : player -> array (uint * uint * uint) -> player.

(** [@example winner]
    - Sample: 1
    - Input [first_player]: Ruben
    - Input [cuboids]: [(4, 1, 7)]%N
    - Output [output]: Ruben
*)

(** ** Bridge *)

(** [@requirement winner_spec] [@fold full correctness
    statement] On valid represented inputs, the program
    returns a represented output satisfying
    [winner_spec]. *)
Specification winner_correct :
  forall (first_player : player) (cuboids : position)
    (first_player_arg : player) (cuboids_arr : array (uint * uint * uint)),
  valid_input first_player cuboids -> repr first_player_arg first_player -> repr cuboids_arr cuboids ->
  exists output : player, repr (winner first_player_arg cuboids_arr) output /\
    winner_spec first_player cuboids output.

(** ** Complexity *)

(** [@hide] [winner_cost] is the cost translation of [winner] (the judge
    recomputes it and compares) ... *)
Complexity winner_cost for winner.

(** [@fold complexity bound] ... and runs in at most $c_1 ((M + 1)^6 + N) + c_2$ steps of the cost model on a valid input, $M$ the largest side ([largest_side] of the cuboids) and $N$ the number of cuboids (the Grundy table over the canonical cuboids up to $M$, $M^3$ of them with at most $M^3$ cuts each, and two folds over the input), for two constants
    quantified before the inputs, on every valid input. [@requirement winner_time_spec] *)
Specification winner_time : exists c1 c2 : nat,
  forall (first_player : player) (cuboids : position)
         (first_player_arg : player)
         (cuboids_arr : array (uint * uint * uint)),
  valid_input first_player cuboids -> repr first_player_arg first_player -> repr cuboids_arr cuboids ->
  winner_time_spec c1 c2 (largest_side cuboids) (size cuboids_arr)
    (cost2 winner_cost first_player_arg cuboids_arr).

(** [@hide] The kernel primitives (int, array, float,
    string) and their axioms. *)
Allowed Primitive Axioms.
