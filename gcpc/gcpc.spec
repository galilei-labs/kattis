(** * Galactic Collegiate Programming Contest *)

(** ** Description *)

(** Follow team one's rank in a programming contest. Initially every team
    has solved no problems and has zero penalty. Each event reports that a
    team solved one problem and gives the penalty added to its total.
    More solved problems rank ahead; among teams with the same solved count,
    lower total penalty ranks ahead. A team's rank is one plus the number
    of teams strictly ahead of it, so tied scores share a rank. Report team
    one's rank after every event, including events for other teams.

    [@kattis gcpc]
    - Difficulty: 4.7
    - CPU time limit: 2 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Team count: $1 \le n \le 10^{5}$ and Event count: $1 \le m \le 10^{5}$.
    - Each event's penalty: $1 \le p \le 10^{3}$. *)

(** ** Examples *)

(** - Input convention: Team and event counts, followed by team-penalty pairs in chronological order.
    - Output convention: Team 1's rank after each event, one rank per line. *)
(* Input:
3 4
2 7
3 5
1 6
1 9
Output:
2
3
2
1
*)

(** ** [@hide] Environment *)
(* @function        gcpc
   @signature       uint -> array (uint * uint) -> array uint
   @math_signature  N -> list (N * N) -> list N
   @summary         [gcpc team_count events] replays [(team, penalty)] events
                    in order. Each event credits [team] with one solved problem
                    and adds [penalty] to its total. Teams are numbered from one
                    through [team_count] and all start at score $(0,0)$.
                    The program returns, for each $i$, the rank of team $1$ after the
                    first $i$ events: one plus the number of teams with more
                    solved problems, or as many and a smaller total
                    penalty.
                    It runs in at most $c_1 (n + m + 1) (\log_2 n + 1) + c_2$
                    steps of the cost model on a valid input, $n$ the number
                    of teams and $m$ of events (one deletion, one insertion
                    and one rank query per event on the balanced order-
                    statistic tree, each within its depth, logarithmic by
                    the balance invariant), for two constants $c_1,c_2$.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope N_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** Sum the penalties of the supplied events. To score a single team,
    first keep only that team's events. *)
Fixpoint total_penalty (events : list (N * N)) : N :=
  match events with
  | [] => 0
  | (_, penalty) :: rest => penalty + total_penalty rest
  end.

(** The score [(solved, penalty)] of [team] after the supplied events. Each
    of that team's events adds one solved problem and its recorded penalty. *)
Definition score (team : N) (events : list (N * N)) : N * N :=
  let own_events := filter (fun event => fst event =? team) events in
  (len own_events, total_penalty own_events).

(** [score1] ranks ahead of [score2]: more solved problems, or equal solved counts
    and a smaller total penalty. *)
Definition better (score1 score2 : N * N) : bool :=
  let '(solved1, penalty1) := score1 in
  let '(solved2, penalty2) := score2 in
  (solved2 <? solved1) || ((solved1 =? solved2) && (penalty1
    <? penalty2)).

(** The teams 1, 2, ..., [team_count]. *)
Definition teams (team_count : N) : list N :=
  map N.of_nat (seq 1 (N.to_nat team_count)).

(** One plus the number of teams ahead of team one. *)
Definition rank (team_count : N) (events : list (N * N)) : N :=
  1 + len (filter (fun team => better (score team events) (score 1 events))
    (teams team_count)).

(** [@inside gcpc_correct] The contest limits on teams and events. *)
Record valid_input (team_count : N) (events : list (N * N)) : Prop := {
  vi_n : 1 <= team_count <= 100000;
  vi_m : 1 <= len events <= 100000;
  vi_events : Forall (fun '(team, penalty) =>
    1 <= team <= team_count /\ 1 <= penalty <= 1000) events;
}.

(** ** Correctness *)

(** [@requirement] Each output is team one's rank after the corresponding event. *)
Definition gcpc_spec (team_count : N) (events : list (N * N)) (output : list N) : Prop :=
  len output = len events /\
  forall i : nat, (i < List.length events)%nat ->
    nth i output 0 = rank team_count (firstn (S i) events).

(** ** Complexity *)

(** [@requirement] Runs in $O((n+m+1)\log(n+2))$ steps, where $n$ is the number of teams and $m$ the number of events. *)
Definition gcpc_time_spec (c1 c2 n_team_count n_events steps : nat) : Prop :=
  (steps <= c1 * ((n_team_count + n_events + 1) * (Nat.log2 (n_team_count) + 1)) + c2)%nat.


(** ** Interface *)

(** Report team one's contest rank after each solved-problem event. More
    solved problems rank ahead, then lower total penalty; tied scores share
    a rank, equal to one plus the number of teams strictly ahead.
    - Input [team_count]: Number of teams in the ranking.
    - Input [events]: [(team, penalty)] pairs giving the team credited with
      the solution and the penalty added to its score.
    - Output [output]: Each output entry is team 1's rank after the corresponding event, ordered by decreasing solved count and increasing penalty. *)
Program gcpc : uint -> array (uint * uint) -> array uint.

(** [@example gcpc]
    - Sample: 1
    - Input [team_count]: 3
    - Input [events]: [(2,7); (3,5); (1,6); (1,9)]%N
    - Output [output]: [2; 3; 2; 1]
*)

(** ** Bridge *)

(** [@requirement gcpc_spec] [@fold full correctness statement] On valid
    represented inputs, [gcpc] returns a represented output
    satisfying [gcpc_spec]. *)
Specification gcpc_correct :
  forall (n : N) (events : list (N * N)) (xn : uint) (xt : array (uint * uint)),
  valid_input n events -> repr xn n ->
  repr xt events ->
  exists output : list N, repr (gcpc xn xt) output /\ gcpc_spec n events output.

(** ** Complexity *)

(** [@hide] [gcpc_cost] is the cost translation of [gcpc] (the judge
    recomputes it and compares) ... *)
Complexity gcpc_cost for gcpc.

(** [@fold complexity bound] ... and runs in at most $c_1 (n + m + 1) (\log_2 n + 1) + c_2$ steps of the cost model on a valid input, $n$ the number of teams and $m$ of events (one deletion, one insertion and one rank query per event on the balanced order-statistic tree, each within its depth, logarithmic by the balance invariant), for two constants
    quantified before the inputs, on every valid input. [@requirement gcpc_time_spec] *)
Specification gcpc_time : exists c1 c2 : nat,
  forall (n : N) (events : list (N * N)) (xn : uint) (xt : array (uint * uint)),
  valid_input n events -> repr xn n -> repr xt events ->
  gcpc_time_spec c1 c2 (size xn) (size xt) (cost2 gcpc_cost xn xt).

(** [@hide] The kernel primitives (int, array, float, string) and their
    axioms. *)
Allowed Primitive Axioms.
