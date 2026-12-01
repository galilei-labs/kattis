(** * Doublets *)

(** ** Description *)

(** For each pair of words, find a shortest chain of dictionary words
    changing exactly one letter at each step, or report that no chain
    exists. Both endpoints must belong to the dictionary.

    [@kattis doublets]
    - Difficulty: 7.8
    - CPU time limit: 1 second
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - At most $2.5143 \times 10^{4}$ dictionary words; word length: $1 \le \ell \le 16$ lowercase letters.
    - At most $10$ query pairs. *)

(** ** Examples *)

(** - Input convention: Dictionary words, a blank line, then source-destination word pairs.
    - Output convention: One shortest chain with a word per line, or No solution.; blank lines separate cases. *)
(* Input:
booster
rooster
roaster
coasted
roasted
coastal
postal

booster roasted
coastal postal
Output:
booster
rooster
roaster
roasted

No solution.
*)

(** ** [@hide] Environment *)
(* @function        doublets
   @signature       array PrimString.string -> array (PrimString.string * PrimString.string) ->
                    array (option (array PrimString.string))
   @math_signature  list string -> list (string * string) ->
                    list (option (list string))
   @summary         [doublets dictionary queries] answers every
                    query in order: each entry is a shortest chain of
                    dictionary words from the first word to the second in
                    which consecutive words differ in exactly one letter, or
                    [None] when no such chain exists.  Every word of a chain,
                    endpoints included, is in [dictionary]; when
                    both words are the same dictionary word the chain is
                    that one word.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray
  String Ascii.
From Stdlib Require PrimString.
From StdGalilei Require Import repr.
Import ListNotations.
Open Scope N_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The number of characters in [word]. *)
Definition slen (word : string) : N :=
  N.of_nat (String.length word).

(** Every character of [word] is a lowercase English letter. *)
Definition lower (word : string) : Prop :=
  forall k letter, String.get k word = Some letter ->
    97 <= N_of_ascii letter <= 122.

(** [word] and [word'] have equal length and differ at exactly one character
    position. *)
Definition doublet (word word' : string) : Prop :=
  String.length word = String.length word' /\
  exists k, (k < String.length word)%nat /\
    String.get k word <> String.get k word' /\
    forall j, (j < String.length word)%nat -> j <> k ->
      String.get j word = String.get j word'.

(** [chain] begins with [start_word], ends with [end_word], and consists of
    dictionary words with each adjacent pair satisfying [doublet]. *)
Definition is_chain (dictionary : list string)
  (start_word end_word : string) (chain : list string) : Prop :=
  nth_error chain 0 = Some start_word /\
  nth_error chain (List.length chain - 1) = Some end_word /\
  Forall (fun word => In word dictionary) chain /\
  forall k word word', nth_error chain k = Some word ->
    nth_error chain (S k) = Some word' ->
      doublet word word'.

(** A shortest dictionary-word chain between the endpoints, or [None] exactly
    when no chain exists. *)
Definition answer (dictionary : list string)
  (start_word end_word : string) (chain_option : option (list string)) : Prop :=
  match chain_option with
  | Some chain => is_chain dictionary start_word end_word chain /\
      forall chain', is_chain dictionary start_word end_word chain' ->
        len chain <= len chain'
  | None => forall chain, ~ is_chain dictionary start_word end_word chain
  end.

(** [@inside doublets_correct] Input constraints based on the Kattis problem bounds, within which the implementation's correctness is guaranteed. *)
Record valid_input
  (dictionary : list string) (queries : list (string * string)) : Prop := {
  (* a dictionary of up to 2.5143 * 10^4 words *)
  vi_dict_len : len dictionary <= 25143;
  (* words not exceeding 16 letters each; one per line,
     the dictionary being terminated by an empty line, so
     no word is empty *)
  vi_word_len : Forall (fun word => 1 <= slen word <= 16) dictionary;
  (* lower case words *)
  vi_lower : Forall lower dictionary;
  (* a number of word pairs (at most 10) *)
  vi_queries : len queries <= 10;
  (* The statement gives no length bound for query words; use the
     representability limit of PrimString.string. *)
  vi_query_words : Forall (fun '(start, target) =>
    slen start <= 16777211 /\ slen target <= 16777211) queries;
}.

(** ** Correctness *)

(** [@requirement]
    Each output entry is a shortest dictionary-word chain between the corresponding
    endpoints, changing one letter at each step, or [None] if no chain exists.
    There is exactly one entry per query, in query order. *)
Definition doublets_spec
  (dictionary : list string) (queries : list (string * string))
  (output : list (option (list string))) : Prop :=
  Forall2 (fun query chain_option =>
    answer dictionary (fst query) (snd query) chain_option)
    queries output.

(** ** Interface *)

(** For each pair of words, find a shortest chain of dictionary words changing exactly one
    letter at each step, or report that no chain exists. Both endpoints must belong to
    the dictionary.
    - Input [dictionary]: Words permitted in transformation chains.
    - Input [queries]: [(start_word, destination_word)] pairs.
    - Output [output]: Each output entry is a shortest dictionary-word chain between the corresponding endpoints, changing one letter at each step, or [None] if no chain exists. *)
Program doublets :
  array PrimString.string -> array (PrimString.string * PrimString.string) ->
  array (option (array PrimString.string)).

(** [@example doublets]
    - Sample: 1
    - Input [dictionary]: ["booster"; "rooster"; "roaster"; "coasted"; "roasted"; "coastal"; "postal"]%string
    - Input [queries]: [("booster", "roasted"); ("coastal", "postal")]%string
    - Output [output]: [Some ["booster"; "rooster"; "roaster"; "roasted"]; None]%string
*)

(** ** Bridge *)

(** [@requirement doublets_spec] [@fold full correctness statement] On
    valid represented inputs, [doublets] returns a represented
    output satisfying [doublets_spec]. *)
Specification doublets_correct :
  forall (dictionary : list string) (queries : list (string * string))
         (dictionary_arr : array PrimString.string)
         (queries_arr : array (PrimString.string * PrimString.string)),
  valid_input dictionary queries ->
  repr dictionary_arr dictionary ->
  repr queries_arr queries ->
  exists output : list (option (list string)),
    repr (doublets dictionary_arr queries_arr) output /\
    doublets_spec dictionary queries output.

(** [@hide] The kernel primitives (int, array, float, string) and their
    axioms. *)
Allowed Primitive Axioms.
