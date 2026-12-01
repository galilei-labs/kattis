(** * Join Strings *)

(** ** Description *)

(** Process operations that append one string to another and empty the
    source. Return the single string remaining after all operations.

    [@kattis joinstrings]
    - Difficulty: 3.6
    - CPU time limit: 1 second
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - String count: $1 \le N \le 10^{5}$; nonempty lowercase strings total at most $10^{6}$
      characters.
    - Exactly $N-1$ operations on distinct source and target indices; an
      emptied source is never accessed again. *)

(** ** Examples *)

(** - Input convention: String count and strings, followed by 1-based destination-source pairs for concatenation.
    - Output convention: The single remaining concatenated string. *)
(* Input:
4
cute
cat
kattis
is
3 2
4 1
3 4
Output:
kattiscatiscute
*)

(** ** [@hide] Environment *)
(* @function        joinstrings
   @signature       array PrimString.string -> array (uint * uint) ->
                    PrimString.string
   @math_signature  list String.string -> list (N * N) -> String.string
   @summary         [joinstrings strings operations] applies $N-1$ operations in
                    input order to $N$ strings. Each pair $(a,b)$ gives
                    one-based indices: append string $b$ to string $a$, then
                    clear string $b$. The result is the one remaining string,
                    whose index never occurs as a source.
                    It runs in at most $c_1 (N + 1) + c_2$ steps of the cost
                    model on a valid input, $N$ the number of strings ($O(1)$
                    per splice, one concatenation pass at the end; the
                    primitive string operations count one step each), for
                    two constants $c_1,c_2$.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray.
From Stdlib Require Import String Ascii.
From Stdlib Require PrimString.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope N_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).
(** The number of characters in [word]. *)
Definition slen (word : string) : N :=
  N.of_nat (String.length word).

(** The string at one-based index [k] in [state]. *)
Definition str (state : list string) (k : N) : string :=
  nth (N.to_nat (k - 1)) state ""%string.

(** Replace the string at one-based index [k] in [state] with [replacement]. *)
Definition set_str (state : list string) (k : N)
  (replacement : string) : list string :=
  firstn (N.to_nat (k - 1)) state ++ replacement :: skipn
    (N.to_nat k) state.

(** Append the source string to the target string, then clear the source string. *)
Definition join (state : list string)
  (target source : N) : list string :=
  set_str (set_str state target (str state target ++ str state source)) source
    ""%string.

(** The strings after all operations, executed in the order given. *)
Fixpoint run (strings : list string) (operations : list (N * N)) : list string :=
  match operations with
  | [] => strings
  | (target, source) :: rest => run (join strings target source) rest
  end.

(** Every character of [word] is a lowercase English letter. *)
Definition lowercase (word : string) : Prop :=
  forall k letter, String.get k word = Some letter ->
    97 <= N_of_ascii letter <= 122.

(** The total number of characters over all the strings. *)
Fixpoint total (strings : list string) : N :=
  match strings with
  | [] => 0
  | word :: rest => slen word + total rest
  end.

(** [@inside joinstrings_correct] Input constraints based on the Kattis problem bounds, within which the implementation's correctness is guaranteed. *)
Record valid_input (strings : list string) (operations : list (N * N)) : Prop := {
  vi_n : 1 <= len strings <= 100000;
  vi_nonempty : Forall (fun word => 1 <= slen word) strings;
  vi_lower : Forall lowercase strings;
  vi_total : total strings <= 1000000;
  vi_ops : len operations = len strings - 1;
  vi_indices : Forall (fun '(target, source) =>
    1 <= target <= len strings /\ 1 <= source <= len strings /\ target <> source) operations;
  (* A cleared source may not be accessed again. *)
  vi_future : forall i j target source target' source', (i < j)%nat ->
    nth_error operations i = Some (target, source) ->
    nth_error operations j = Some (target', source') ->
    target' <> source /\ source' <> source;
}.

(** ** Correctness *)

(** [@requirement] The output is the string that remains after the append-and-clear operations. *)
Definition joinstrings_spec (strings : list string) (operations : list (N * N)) (output : string) : Prop :=
  exists survivor, 1 <= survivor <= len strings /\
    (forall target, ~ In (target, survivor) operations) /\
    output = str (run strings operations) survivor.

(** ** Complexity *)

(** [@requirement] Runs in $O(n)$ steps, where $n$ is the number of input strings. *)
Definition joinstrings_time_spec (c1 c2 n_strings steps : nat) : Prop :=
  (steps <= c1 * (n_strings + 1) + c2)%nat.


(** ** Interface *)

(** Process operations that append one string to another and empty the source. Return the
    single string remaining after all operations.
    - Input [strings]: Initial strings indexed by the operations.
    - Input [operations]: Append operations in [(target, source)] order.
    - Output [output]: The output is the single string remaining after the append-and-clear operations are executed in order. *)
Program joinstrings :
  array PrimString.string -> array (uint * uint) -> PrimString.string.

(** [@example joinstrings]
    - Sample: 1
    - Input [strings]: ["cute"; "cat"; "kattis"; "is"]%string
    - Input [operations]: [(3,2); (4,1); (3,4)]%N
    - Output [output]: "kattiscatiscute"%string
*)

(** ** Bridge *)

(** [@requirement joinstrings_spec] [@fold full correctness statement]
    On valid represented inputs, [joinstrings] returns a represented
    output satisfying [joinstrings_spec]. *)
Specification joinstrings_correct :
  forall (strings : list string) (operations : list (N * N))
         (strings_arr : array PrimString.string) (operations_arr : array (uint * uint)),
  valid_input strings operations -> repr strings_arr strings ->
  repr operations_arr operations ->
  exists output : string, repr (joinstrings strings_arr operations_arr) output /\
    joinstrings_spec strings operations output.

(** ** Complexity *)

(** [@hide] [joinstrings_cost] is the cost translation of [joinstrings] (the judge
    recomputes it and compares) ... *)
Complexity joinstrings_cost for joinstrings.

(** [@fold complexity bound] ... and runs in at most $c_1 (N + 1) + c_2$ steps of the cost model on a valid input, $N$ the number of strings ($O(1)$ per splice, one concatenation pass at the end; the primitive string operations count one step each), for two constants
    quantified before the inputs, on every valid input. [@requirement joinstrings_time_spec] *)
Specification joinstrings_time : exists c1 c2 : nat,
  forall (strings : list string) (operations : list (N * N))
         (strings_arr : array PrimString.string)
         (operations_arr : array (uint * uint)),
  valid_input strings operations -> repr strings_arr strings ->
  repr operations_arr operations ->
  joinstrings_time_spec c1 c2 (size strings_arr) (cost2 joinstrings_cost strings_arr operations_arr).

(** [@hide] The kernel primitives (int, array, float, string) and their
    axioms. *)
Allowed Primitive Axioms.
