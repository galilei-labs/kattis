(** * Another Substring Query Problem *)

(** ** Description *)

(** Each query gives a pattern and a positive occurrence rank. Find the starting
    position of that occurrence in the text, ordering occurrences from left to
    right and counting overlaps. Both occurrence ranks and reported positions
    start at one. Return -1 if the pattern has fewer occurrences than requested.

    [@kattis anothersubstringqueryproblem]
    - Difficulty: 7.7
    - CPU time limit: 6 seconds
    - Memory limit: 2048 MB

    **Kattis Bounds**
    - Text length and query count: $1 \le n, q \le 2 \times 10^{5}$.
    - Nonempty lowercase patterns, with total length at most $2 \times 10^{5}$.
    - Occurrence ranks: $1 \le k \le n$. *)

(** ** Examples *)

(** - Input convention: Text, query count, then one pattern and occurrence rank per query.
    - Output convention: One 1-based starting position per query, or -1 if the occurrence does not exist. *)
(* Input:
abacabadabacaba
4
a 7
e 3
bac 2
abada 1
Output:
13
-1
10
5
*)

(** ** [@hide] Environment *)

(* @function        kth_occurrences
   @signature       PrimString.string -> array (PrimString.string * uint) ->
                    array sint
   @math_signature  String.string -> list (String.string * N) -> list Z
   @summary         [kth_occurrences text queries] answers each [(pattern, rank)]
                    query in input order. An answer is the 1-based starting
                    position of the requested occurrence from the left, or -1
                    if the pattern occurs fewer than rank times.
                    Occurrences may overlap.
                    It runs in at most
                    $c_1((n+1)(\lfloor\log_2 n\rfloor+1)^2+(P+q+1)(\lfloor\log_2 n\rfloor+1))+c_2$
                    cost-model steps on a valid input, where $n$ is the text length,
                    $q$ is the number of queries, and $P$ is the sum of their pattern
                    lengths. The bound covers suffix-array construction by prefix
                    doubling with a merge sort per round, building a persistent
                    segment tree, and two binary searches and one rank selection
                    per query, for fixed constants $c_1,c_2$.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray
  String Ascii.
From Stdlib Require PrimString.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope N_scope.

(* Each query line supplies one [(pattern, rank)] pair. The mathematical
   model uses zero-based text positions; a successful answer adds one. *)

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).
(** The number of characters in [word]. *)
Definition slen (word : string) : N :=
  N.of_nat (String.length word).

(** Every character of [word] is a lowercase English letter, from 'a' (ASCII 97)
    through 'z' (ASCII 122). *)
Definition lowercase (word : string) : Prop :=
  Forall (fun character => 97 <= N_of_ascii character <= 122)
    (list_ascii_of_string word).

(** The sum of the character counts of all strings in [patterns]. *)
Fixpoint total_len (patterns : list string) : N :=
  match patterns with
  | [] => 0
  | pattern :: rest => slen pattern + total_len rest
  end.

(** Test whether [pattern] occurs in [text] starting at the zero-based character
    index [position], with the whole pattern contained in the text. *)
Definition starts_at (text pattern : string)
  (position : nat) : bool :=
  ((position + String.length pattern <=? String.length text)%nat &&
   String.eqb (substring position (String.length pattern) text) pattern)%bool.

(** All zero-based starting indices of [pattern] in [text], in increasing order,
    including overlapping occurrences. *)
Definition occurrences (text pattern : string) : list N :=
  map N.of_nat
    (filter (starts_at text pattern) (seq 0
      (String.length text))).

(** [answer text pattern rank] is the one-based starting position of occurrence
    number [rank] of [pattern] in [text]. Occurrences are ordered by starting
    position from left to right, including overlaps. Return -1 if there are fewer
    than [rank] occurrences. Valid queries have [rank] at least one; this helper
    treats a zero rank as one. *)
Definition answer (text pattern : string) (rank : N) : Z :=
  match nth_error (occurrences text pattern)
    (N.to_nat rank - 1) with
  | Some position => Z.of_N position + 1
  | None => -1
  end.

(** [@inside kth_occurrences_correct] Input constraints based on the Kattis problem bounds, within which the implementation's correctness is guaranteed. *)
Record valid_input (text : string) (queries : list (string * N)) : Prop := {
  vi_s_length : 1 <= slen text <= 2 * 10 ^ 5;
  vi_s_lower : lowercase text;
  vi_q : 1 <= len queries <= 2 * 10 ^ 5;
  vi_queries : Forall (fun '(pattern, rank) =>
    1 <= slen pattern /\ lowercase pattern /\ 1 <= rank <= slen text) queries;
  vi_t_sum : total_len (map fst queries) <= 2 * 10 ^ 5;
}.

(** ** Correctness *)

(** [@requirement]
    Each query returns the one-based starting position of the requested occurrence,
    including overlaps and counting from left to right, or -1 if it does not exist. *)
Definition kth_occurrences_spec (text : string) (queries : list (string * N))
    (output : list Z) : Prop :=
  output = map (fun '(pattern, rank) => answer text pattern rank) queries.

(** ** Complexity *)

(** [@requirement] Runs in $O((n+1)\log^2(n+2)+(P+q+1)\log(n+2))$ steps, where $n$ is the text length, $q$ the number of queries, and $P$ the sum of their pattern lengths. *)
Definition kth_occurrences_time_spec (c1 c2 n_text total_patterns n_patterns steps : nat) : Prop :=
  (steps <= c1 * ((n_text + 1) * (Nat.log2 (n_text) + 1) * (Nat.log2 (n_text) + 1) + (total_patterns + n_patterns + 1) * (Nat.log2 (n_text) + 1)) + c2)%nat.

(** Sum the lengths of [count] patterns starting at array index [index].
    The requested occurrence ranks do not contribute to this measure. *)
Fixpoint pattern_sizes_from (queries : array (PrimString.string * uint))
    (index : Z) (count : nat) : nat :=
  match count with
  | O => O
  | S rest => (size (fst queries.[Uint63.of_Z index]) +
      pattern_sizes_from queries (index + 1)%Z rest)%nat
  end.

(** The total pattern length across all queries, counting repeated patterns
    once per query. *)
Definition pattern_sizes (queries : array (PrimString.string * uint)) : nat :=
  pattern_sizes_from queries 0%Z (size queries).

(** ** Interface *)

(** Occurrences are ordered from left to right and may overlap.
    - Input [text]: Lowercase text to search.
    - Input [queries]: [(pattern, rank)] pairs with a nonempty lowercase
      pattern and a one-based occurrence rank.
    - Output [output]: One answer per query, in query order: the one-based
      starting position, or $-1$ if the requested occurrence is absent. *)
Program kth_occurrences : PrimString.string -> array (PrimString.string * uint) -> array sint.

(** [@example kth_occurrences]
    - Sample: 1
    - Input [text]: "abacabadabacaba"%string
    - Input [queries]: [("a"%string,7%N); ("e"%string,3%N); ("bac"%string,2%N); ("abada"%string,1%N)]
    - Output [output]: [13; -1; 10; 5]%Z
*)

(** ** Bridge *)

(** [@requirement kth_occurrences_spec] [@fold full correctness statement]
    On valid represented inputs, the program returns a represented output
    satisfying [kth_occurrences_spec]: one answer for each [(pattern, rank)]
    query, in input order. *)
Specification kth_occurrences_correct :
  forall (text : string) (queries : list (string * N))
         (x : PrimString.string) (qs : array (PrimString.string * uint)),
  valid_input text queries -> repr x text ->
  repr qs queries ->
  exists output : list Z,
    repr (kth_occurrences x qs) output /\ kth_occurrences_spec text queries output.

(** ** Complexity *)

(** [@hide] [kth_occurrences_cost] is the cost-model translation of
    [kth_occurrences]. *)
Complexity kth_occurrences_cost for kth_occurrences.

(** [@fold complexity bound] The program runs in at most
    $c_1((n+1)(\lfloor\log_2 n\rfloor+1)^2+(P+q+1)(\lfloor\log_2 n\rfloor+1))+c_2$
    cost-model steps on every valid input, for fixed constants $c_1,c_2$.
    Here $n$ is the text length, $q$ is the number of queries, and $P$ is the sum
    of their pattern lengths, measured by [pattern_sizes]. The program builds
    a suffix array by prefix doubling with a merge sort in each round, then
    builds a persistent segment tree. For a pattern $t$, two binary searches
    find the matching suffix range. Each search makes $O(\log(n+2))$ comparisons
    of up to $|t|$ characters, accounting for the total pattern-length term.
    Rank selection then finds the requested occurrence in text order in
    $O(\log(n+2))$ steps.
    [@requirement kth_occurrences_time_spec] *)
Specification kth_occurrences_time : exists c1 c2 : nat,
  forall (text : string) (queries : list (string * N))
         (x : PrimString.string) (qs : array (PrimString.string * uint)),
  valid_input text queries -> repr x text ->
  repr qs queries ->
  kth_occurrences_time_spec c1 c2 (size x) (pattern_sizes qs) (size qs)
    (cost2 kth_occurrences_cost x qs).

(** [@hide] The kernel primitives (int, array, float,
    string) and their axioms. *)
Allowed Primitive Axioms.
