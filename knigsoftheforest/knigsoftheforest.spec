(** * Knigs of the Forest *)

(** ** Description *)

(** A moose tribe holds an annual tournament. The strongest competing moose
    wins and permanently leaves; a newcomer replaces the winner for the next
    tournament, keeping the pool size constant. Karl wants to know when he
    will win. Given his entry year and strength, together with the other
    moose's strengths and entry years, determine his winning year. If he
    does not win during the years covered by the supplied arrivals, report
    that the information is insufficient; this does not mean he never wins.

    [@kattis knigsoftheforest]
    - Difficulty: 3.4
    - CPU time limit: 1 second
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Pool size and observed year count: $1 \le k, T \le 10^{5}$.
    - Entry years $y$ satisfy $2011 \le y \le 2011 + T - 1$, where $T$ is the year count.
    - Distinct strengths: $0 \le p_i \le 2^{31} - 1$; a full pool enters initially
      and one new participant enters each subsequent year. *)

(** ** Examples *)

(** - Input convention: Pool size and year count, then entry-year/strength pairs with the designated participant first.
    - Output convention: The designated participant's winning year, or unknown. *)
(* Input:
2 4
2013 2
2011 1
2011 3
2014 4
2012 6
Output:
2013
*)

(** ** [@hide] Environment *)
(* @function        knigsoftheforest
   @signature       uint -> uint -> uint -> uint -> array (uint * uint)
                    -> option uint
   @math_signature  N -> N -> N -> N -> list (N * N) -> option N
   @summary         [knigsoftheforest pool_size year_count karl_year
                    karl_strength other_moose]: Karl-Algtav
                    enters the tournament in year [karl_year] with strength
                    [karl_strength], the other moose given as [(year, strength)] pairs.  Every year
                    from $2011$ on, the strongest moose that has entered and
                    not yet won wins and leaves.  The result is [Some year]
                    when Karl wins in that year, one of the [year_count] years covered by
                    the data starting in $2011$, and [None]
                    ("unknown") otherwise.
                    It runs in at most $c_1 (n + k + y + 1) (\log_2 k + 1) + c_2$
                    steps of the cost model on a valid input, $n$ the
                    number of other moose, $k$ the pool size and $y$ the number
                    of years (one heap extraction per year and one insertion
                    per newcomer, on a heap of at most $k$ moose), for two
                    constants $c_1,c_2$.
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

(** [year] is one of the [year_count] years for which the data are sufficient. *)
Definition data_year (year_count year : N) : Prop :=
  2011 <= year <= 2011 + year_count - 1.

(** A contestant [(entry_year, strength)]. The year determines when the
    moose joins the pool; strength determines which eligible contestant wins. *)
Definition moose := (N * N)%type.

(** A contender has arrived and has not won before this year. *)
Definition contender (herd : list moose) (winner : N -> N) (year i : N) : Prop :=
  i < len herd /\ fst (nth (N.to_nat i) herd (0, 0)) <= year /\
  forall earlier, 2011 <= earlier < year -> winner earlier <> i.

(** Each year's winner is a strongest contender and then leaves the pool. *)
Definition schedule (year_count : N) (herd : list moose) (winner : N -> N) : Prop :=
  let strength i := snd (nth (N.to_nat i) herd (0, 0)) in
  forall year, data_year year_count year ->
    contender herd winner year (winner year) /\
    forall i, contender herd winner year i -> strength i <= strength (winner year).

(** [@inside knigsoftheforest_correct] Input bounds for the known arrivals. *)
Record valid_input (pool_size year_count karl_year karl_strength : N)
  (others : list moose) : Prop := {
  vi_k : 1 <= pool_size <= 10 ^ 5;
  vi_n : 1 <= year_count <= 10 ^ 5;
  vi_y : data_year year_count karl_year;
  vi_p : karl_strength <= 2 ^ 31 - 1;
  vi_count : len others = year_count + pool_size - 2;
  vi_moose : Forall (fun '(year, strength) => data_year year_count year /\ strength <= 2 ^ 31 - 1) others;
  (* The initial pool enters in 2011; the other moose enter in distinct
     later years. Both counts include Karl according to his entry year. *)
  vi_pool : len (filter (fun m => fst m =? 2011) ((karl_year, karl_strength) :: others)) = pool_size;
  (* Entry years are unique among moose joining after 2011, including Karl if he joins later. *)
  vi_newcomers : NoDup (map fst (filter (fun m => negb (fst m =? 2011))
    ((karl_year, karl_strength) :: others)));
  (* Strengths are distinct across all moose, including Karl. *)
  vi_strengths : NoDup (map snd ((karl_year, karl_strength) :: others));
}.

(** ** Correctness *)

(** [@requirement] Return Karl's winning year, or [None] if he does not win in the known years. *)
Definition knigsoftheforest_spec
  (pool_size year_count karl_year karl_strength : N)
  (others : list moose) (output : option N) : Prop :=
  let herd := (karl_year, karl_strength) :: others in
  (exists winner, schedule year_count herd winner) /\
  forall winner, schedule year_count herd winner ->
    forall year, output = Some year <-> data_year year_count year /\ winner year = 0.

(** ** Complexity *)

(** [@requirement] Runs in $O((m+k+y+1)\log(k+2))$ steps, where $m$ is the number of other moose, $k$ the pool size, and $y$ the number of years. *)
Definition knigsoftheforest_time_spec (c1 c2 n_other_moose n_pool_size n_year_count steps : nat) : Prop :=
  (steps <= c1 * ((n_other_moose + n_pool_size + n_year_count + 1) * (Nat.log2 (n_pool_size) + 1)) + c2)%nat.

(** ** Interface *)

(** Determine when Karl becomes the winning moose, as each year's strongest
    contender wins and leaves the tournament pool.
    - Input [pool_size]: Number of moose competing each year.
    - Input [year_count]: Number of tournament years covered by the known arrivals, starting in 2011.
    - Input [karl_year]: Year Karl enters the tournament pool.
    - Input [karl_strength]: Karl's strength.
    - Input [other_moose]: [(year, strength)] pairs for the other moose.
    - Output [output]: [Some] year when Karl wins, or [None] if he does not win within the known years and later results cannot be determined. *)
Program knigsoftheforest :
  uint -> uint -> uint -> uint -> array (uint * uint) -> option uint.

(** [@example knigsoftheforest]
    - Sample: 1
    - Input [pool_size]: 2
    - Input [year_count]: 4
    - Input [karl_year]: 2013
    - Input [karl_strength]: 2
    - Input [other_moose]: [(2011,1); (2011,3); (2014,4); (2012,6)]%N
    - Output [output]: Some 2013
*)

(** ** Bridge *)

(** [@requirement knigsoftheforest_spec] [@fold full correctness
    statement] On valid represented inputs, [knigsoftheforest]
    returns a represented output satisfying [knigsoftheforest_spec]. *)
Specification knigsoftheforest_correct :
  forall (k n y p : N) (rows : list (N * N)) (kx nx yx px : uint) (ysx : array (uint * uint)),
  valid_input k n y p rows ->
  repr kx k ->
  repr nx n -> repr yx y ->
  repr px p -> repr ysx rows ->
  exists o : option N, repr (knigsoftheforest kx nx yx px ysx) o /\ knigsoftheforest_spec k n y p rows o.

(** ** Complexity *)

(** [@hide] [knigsoftheforest_cost] is the cost translation of [knigsoftheforest] (the judge
    recomputes it and compares) ... *)
Complexity knigsoftheforest_cost for knigsoftheforest.

(** [@fold complexity bound] ... and runs in at most $c_1 (n + k + y + 1) (\log_2 k + 1) + c_2$ steps of the cost model on a valid input, $n$ the number of other moose, $k$ the pool size and $y$ the number of years (one heap extraction per year and one insertion per newcomer, on a heap of at most $k$ moose), for two constants
    quantified before the inputs, on every valid input. [@requirement knigsoftheforest_time_spec] *)
Specification knigsoftheforest_time : exists c1 c2 : nat,
  forall (k n y p : N)
         (rows : list (N * N)) (kx nx yx px : uint)
         (ysx : array (uint * uint)),
  valid_input k n y p rows ->
  repr kx k -> repr nx n -> repr yx y -> repr px p -> repr ysx rows ->
  knigsoftheforest_time_spec c1 c2 (size ysx) (size kx) (size nx)
    (cost5 knigsoftheforest_cost kx nx yx px ysx).

(** [@hide] The kernel primitives (int, array, float, string) and their
    axioms. *)
Allowed Primitive Axioms.
