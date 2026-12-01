(** * Babelfish *)

(** ** Description *)

(** Translate each query word using a dictionary of word pairs, reporting
    words that have no translation.

    [@kattis babelfish]
    - Difficulty: 2.0
    - CPU time limit: 3 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - At most $10^{5}$ dictionary entries and $10^{5}$ query words.
    - Word length: $1 \le \ell \le 10$ lowercase letters; dictionary keys are unique. *)

(** ** Examples *)

(** - Input convention: Translation pairs, a blank line, then one query word per line.
    - Output convention: One translation per line, or eh for a word absent from the dictionary. *)
(* Input:
dog ogday
cat atcay
pig igpay
froot ootfray
loops oopslay

atcay
ittenkay
oopslay
Output:
cat
eh
loops
*)

(** ** [@hide] Environment *)

(* @function        babelfish
   @signature       array (PrimString.string * PrimString.string) ->
                    array PrimString.string -> array (option PrimString.string)
   @math_signature  list (string * string) -> list string -> list (option string)
   @summary         [babelfish dictionary message_words] looks up each foreign
                    word in the dictionary of [(english, foreign)] pairs. It
                    returns one answer per message word in message order:
                    [Some translation] for a dictionary hit, or [None] (printed
                    as "eh") when the word is absent.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray.
From Stdlib Require PrimString.
From Stdlib Require Import String Ascii.
From StdGalilei Require Import repr.
Import ListNotations.
Open Scope N_scope.

(* Each dictionary line "english foreign" supplies one [(english, foreign)] pair. *)

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** A word of the input: a non-empty sequence of at most
    10 lowercase letters (character codes 97 'a' to 122
    'z'). *)
Definition word (text : string) : Prop :=
  1 <= N.of_nat (String.length text) <= 10 /\
  forall k character, String.get k text = Some character ->
    97 <= N_of_ascii character <= 122.

(** [translates dictionary foreign english] means that the dictionary contains
    the given [(english, foreign)] pair. *)
Definition translates (dictionary : list (string * string))
    (foreign english : string) : Prop :=
  In (english, foreign) dictionary.

(** [@inside babelfish_correct] Input constraints based on the Kattis problem bounds, within which the implementation's correctness is guaranteed. *)
Record valid_input (dictionary : list (string * string)) (message : list string) : Prop := {
  vi_dict_length : len dictionary <= 100000;
  vi_message_length : len message <= 100000;
  vi_entries : Forall (fun '(english, foreign) => word english /\ word foreign) dictionary;
  vi_message_words : Forall word message;
  (* Foreign words are lookup keys and cannot repeat. English translations may repeat. *)
  vi_distinct : NoDup (map snd dictionary);
}.

(** Some translation when the dictionary contains the query word; None otherwise. *)
Definition answer (dictionary : list (string * string)) (foreign : string)
  (translation : option string) : Prop :=
  forall english, translation = Some english <-> translates dictionary foreign english.

(** ** Correctness *)

(** [@requirement]
    Each output entry is the dictionary translation of the corresponding query, or None
    if the word is absent. *)
Definition babelfish_spec
  (dictionary : list (string * string))
  (message : list string)
  (output : list (option string)) : Prop :=
  Forall2 (answer dictionary) message output.

(** ** Interface *)

(** Translate each query word using a dictionary of word pairs, reporting words that have no
    translation.
    - Input [dictionary]: Dictionary entries in [(english, foreign)] order.
    - Input [message_words]: Words to translate, in query order.
    - Output [output]: Each output entry is the dictionary translation of the corresponding query, or None if the word is absent. *)
Program babelfish : array (PrimString.string * PrimString.string) ->
  array PrimString.string -> array (option PrimString.string).

(** [@example babelfish]
    - Sample: 1
    - Input [dictionary]: [("dog", "ogday"); ("cat", "atcay"); ("pig", "igpay"); ("froot", "ootfray"); ("loops", "oopslay")]%string
    - Input [message_words]: ["atcay"; "ittenkay"; "oopslay"]%string
    - Output [output]: [Some "cat"; None; Some "loops"]%string
*)

(** ** Bridge *)

(** [@requirement babelfish_spec] [@fold full
    correctness statement] On valid represented inputs,
    the program returns a represented output satisfying
    [babelfish_spec]. *)
Specification babelfish_correct :
  forall (dictionary : list (string * string)) (message : list string)
         (dict : array (PrimString.string * PrimString.string))
         (msg : array PrimString.string),
  valid_input dictionary message -> repr dict dictionary -> repr msg message ->
  exists output : list (option string),
    repr (babelfish dict msg) output /\ babelfish_spec dictionary message output.

(** [@hide] The kernel primitives (int, array, float,
    string) and their axioms. *)
Allowed Primitive Axioms.
