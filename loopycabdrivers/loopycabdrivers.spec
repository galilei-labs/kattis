(** * Loopy Cab Drivers *)

(** ** Description *)

(** A cab driver waiting outside a store must drive around and return to
    pick up the passenger. The streets are one-way, so returning is not
    always possible. Find the maximal groups of at least two stores in which
    every store can be reached from every other by following the streets.
    These are the regions in which the driver can circulate and return.
    Sort store names within each group and the groups lexicographically;
    list all stores outside these groups separately in sorted order.

    [@kattis loopycabdrivers]
    - Difficulty: 5.1
    - CPU time limit: 1 second
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Directed edge count: $0 \le m \le 10^{4}$, with no repeated edge or self-loop.
    - Vertex name length: $1 \le \ell \le 20$ uppercase or lowercase letters. *)

(** ** Examples *)

(** - Input convention: Directed edge count, followed by source-destination name pairs.
    - Output convention: Sorted multi-vertex components prefixed by okay; remaining names on a final avoid line. *)
(* Input:
6
Starbucks HEB
BahamaBucks CVS
CVS HEB
CVS BahamaBucks
HEB Starbucks
BahamaBucks OfficeDepot
Output:
okay BahamaBucks CVS
okay HEB Starbucks
avoid OfficeDepot
*)

(** ** [@hide] Environment *)
(* @function        loopy_regions
   @signature       array (PrimString.string * PrimString.string) ->
                    array (array PrimString.string) * array PrimString.string
   @math_signature  list (String.string * String.string) ->
                    list (list String.string) * list String.string
   @summary         [loopy_regions streets] takes the city's one-way streets
                    as [(origin, destination)] pairs and returns
                    the groups of two or more stores that can be
                    visited together indefinitely (each reaches every other
                    one and back), each group in lexicographic order and the
                    groups in lexicographic order, and, in lexicographic
                    order, the stores in no group.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray.
From Stdlib Require Import String Ascii Relations Sorting.
From Stdlib Require PrimString.
From StdGalilei Require Import repr.
Import ListNotations.
Open Scope N_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The number of characters in [name]. *)
Definition slen (name : string) : N :=
  N.of_nat (String.length name).

(** Every character of [name] is an uppercase or lowercase English letter. *)
Definition letters (name : string) : Prop :=
  forall k letter, String.get k name = Some letter ->
    (65 <= N_of_ascii letter <= 90) \/ (97 <= N_of_ascii letter <= 122).

(** Lexicographic order: character codes, a proper prefix first ('Z' <
    'a'). *)
Definition str_lt (name name' : string) : Prop :=
  String.compare name name' = Lt.

(** Lexicographic order on lists of names, element by element, a proper
    prefix first. *)
Fixpoint lex_lt (names names' : list string) : Prop :=
  match names, names' with
  | _, [] => False
  | [], _ :: _ => True
  | name :: rest, name' :: rest' =>
      str_lt name name' \/ (name = name' /\ lex_lt rest rest')
  end.

(** A directed input street leads from [name] to [name']. *)
Definition street (streets : list (string * string))
  (name name' : string) : Prop :=
  In (name, name') streets.

(** [name] appears as an endpoint of some input street. *)
Definition store (streets : list (string * string))
  (name : string) : Prop :=
  exists a b, In (a, b) streets /\ (name = a \/ name = b).

(** A walk of zero or more streets leads from [name] to [name']. *)
Definition reaches (streets : list (string * string))
  : string -> string -> Prop :=
  clos_refl_trans string (street streets).

(** [name] and [name'] are mutually reachable by directed streets. *)
Definition together (streets : list (string * string))
  (name name' : string) : Prop :=
  reaches streets name name' /\
  reaches streets name' name.

(** [name] belongs to a mutually reachable group containing at least one other
    store. *)
Definition loopy (streets : list (string * string))
  (name : string) : Prop :=
  exists other, other <> name /\ together streets name other.

(** [members] lists a maximal mutually reachable group of at least two stores. *)
Definition group (streets : list (string * string))
  (members : list string) : Prop :=
  2 <= len members /\
  exists name, forall other,
    In other members <-> together streets name other.

(** [@inside loopy_regions_correct] Bounds and distinctness of street records. *)
Record valid_input (streets : list (string * string)) : Prop := {
  vi_n : len streets <= 10000;
  vi_streets : Forall (fun '(a,b) => a <> b /\
    (1 <= slen a <= 20 /\ letters a) /\ (1 <= slen b <= 20 /\ letters b)) streets;
  (* Each directed street is listed at most once; the reverse street is distinct. *)
  vi_no_repeat : NoDup streets;
}.

(** ** Correctness *)

(** [@requirement]
    The output lists the maximal mutually reachable groups of at least two
    stores, with names within groups and the groups themselves in lexicographic
    order. It separately lists all remaining store names in lexicographic order. *)
Definition loopy_regions_spec
  (streets : list (string * string))
  (output : list (list string) * list string) : Prop :=
  match output with
  | (groups, avoid) =>
      (forall members, In members groups ->
         group streets members /\
         StronglySorted str_lt members) /\
      (forall name, loopy streets name ->
         exists members, In members groups /\ In name members) /\
      StronglySorted lex_lt groups /\
      StronglySorted str_lt avoid /\
      (forall name, In name avoid <->
         store streets name /\ ~ loopy streets name)
  end.

(** ** Interface *)

(** Find maximal mutually reachable groups of at least two stores connected
    by one-way streets, and separately list stores outside these groups.
    - Input [streets]: One [(origin, destination)] pair per one-way street.
    - Output [output]: Groups with names and groups sorted lexicographically, paired with the sorted list of remaining stores. *)
Program loopy_regions :
  array (PrimString.string * PrimString.string) ->
  array (array PrimString.string) * array PrimString.string.

(** [@example loopy_regions]
    - Sample: 1
    - Input [streets]: [("Starbucks", "HEB"); ("BahamaBucks", "CVS"); ("CVS", "HEB"); ("CVS", "BahamaBucks"); ("HEB", "Starbucks"); ("BahamaBucks", "OfficeDepot")]%string
    - Output [output]: ([["BahamaBucks"; "CVS"]; ["HEB"; "Starbucks"]], ["OfficeDepot"])%string
*)

(** ** Bridge *)

(** [@requirement loopy_regions_spec] [@fold full correctness statement]
    On valid represented inputs, [loopy_regions] returns a
    represented output satisfying [loopy_regions_spec]. *)
Specification loopy_regions_correct :
  forall (streets : list (string * string))
         (streets_arr : array (PrimString.string * PrimString.string)),
  valid_input streets -> repr streets_arr streets ->
  exists output : list (list string) * list string,
    repr (loopy_regions streets_arr) output /\ loopy_regions_spec streets output.

(** [@hide] The kernel primitives (int, array, float, string) and their
    axioms. *)
Allowed Primitive Axioms.
