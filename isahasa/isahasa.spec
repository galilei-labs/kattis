(** * Is-A? Has-A? Who Knowz-A? *)

(** ** Description *)

(** Given facts about classes, determine which inheritance and containment
    relationships follow. A class A is-a B when A is a subclass of B; A has-a
    B when it has a field of type B. These relationships also propagate:
    subclasses inherit fields, and a contained object may itself contain
    other objects or belong to a subclass.

    An is-a query follows a chain of zero or more is-a relationships. A has-a
    query follows a chain of either kind containing at least one has-a step.
    For example, if A has-a B and B is-a C, then A has-a C.

    [@kattis isahasa]
    - Difficulty: 6.4
    - CPU time limit: 3 seconds
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Relationship count: $1 \le n \le 10^{4}$ and Query count: $1 \le q \le 10^{4}$.
    - At most $500$ distinct class names; query names occur in the given
      relationships.
    - No nontrivial is-a cycles. *)

(** ** Examples *)

(** - Input convention: Fact and query counts, followed by name is-a name or name has-a name relations.
    - Output convention: One Query number: true/false result per query, numbered from 1. *)
(* Input:
5 5
Day is-a Time
Appointment is-a Datebook
Appointment is-a Reminder
Appointment has-a Day
Datebook has-a Year
Day is-a Time
Time is-a Day
Appointment has-a Time
Appointment has-a Year
Day is-a Day
Output:
Query 1: true
Query 2: false
Query 3: true
Query 4: true
Query 5: true
*)

(** ** [@hide] Environment *)
(* @function        isahasa
   @signature       relation_array -> relation_array -> array bool
   @math_signature  list (relationship String.string) ->
                    list (relationship String.string) -> list bool
   @summary         Given facts and queries contain records with a subject,
                    relationship kind, and object. Answer $j$ is [true] exactly
                    when query $j$ follows from the given relationships: $x$
                    is-a $y$ iff a chain of zero or more given is-a steps
                    leads from $x$ to $y$; $x$ has-a $y$ iff a chain of given
                    steps of either kind, at least one of them has-a,
                    does.
                    It runs in at most $c_1 ((n + m + 1) (n + 1)^2 + L) + c_2$
                    steps on a valid input, with $n$ the number of given lines,
                    $m$ the number of queries and $L$ the total
                    length of the names ([name_sizes]): the worst case of the
                    chained name table (a chain may hold every name) and the
                    bit-packed transitive closure over the $k \le 2n$ names,
                    $k^3/63$ word operations; the expected time of the
                    hashing is not stated, for two constants $c_1,c_2$.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray.
From Stdlib Require Import Relations String Ascii.
From Stdlib Require PrimString.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope N_scope.

(** ** Definitions *)

(** The relationship kind, is-a or has-a, shared by the machine and mathematical
    interfaces. *)
Inductive relkind := IsA | HasA.

(** [@hide] Machine and mathematical relationship kinds represent themselves. *)
Instance repr_relkind : Repr relkind relkind :=
  fun kind kind' => kind = kind'.

(** [@hide] The cost translation of [relkind] and the witness of a machine
    relationship kind, for the bound below. *)
Elpi complexity relkind.
Instance witness_relkind : Witness relkind (fun CM r => relkind_cost CM r) :=
  fun r => match r with IsA => IsA_cost stepsCM | HasA => HasA_cost stepsCM end.

(** A directed fact or query from [subject] to [object]. *)
Record relationship (A : Type) := Relationship {
  subject : A;
  relationship_kind : relkind;
  object : A;
}.

(** [@hide] Constructor and projection argument declarations. *)
Arguments Relationship {A}.
Arguments subject {A}.
Arguments relationship_kind {A}.
Arguments object {A}.

(** [@hide] Machine relationships represent each mathematical field. *)
Instance repr_relationship : Repr (relationship PrimString.string) (relationship String.string) :=
  fun row_int row =>
    repr (subject row_int) (subject row) /\
    repr (relationship_kind row_int) (relationship_kind row) /\
    repr (object row_int) (object row).

(** [@hide] Record cost translations and witnesses. *)
Elpi complexity relationship.
Elpi complexity subject.
Elpi complexity relationship_kind.
Elpi complexity object.
Instance witness_relationship : Witness (relationship PrimString.string)
  (fun CM row => relationship_cost CM PrimString.string (string_cost CM) row) :=
  fun row => match row with
  | Relationship src kind dst => Relationship_cost stepsCM PrimString.string (string_cost stepsCM)
      src (witness src) kind (witness kind) dst (witness dst)
  end.

(** [@hide] Mathematical relationship records. *)
Definition relation_record := relationship String.string.

(** The machine representation of a relationship record, using primitive
    strings for the two class names. *)
Definition relation_cell := relationship PrimString.string.
Elpi complexity relation_cell.

(** Facts or queries stored in input order, with one relationship per cell. *)
Definition relation_array := array relation_cell.
Elpi complexity relation_array.
Instance witness_relation_array : Witness relation_array _ :=
  @witness_array relation_cell _
    witness_relationship.

(** Sum the lengths of the names in [count] rows starting at [index].
    If [source] is [true], count the source names; otherwise count the targets. *)
Fixpoint name_sizes_from (a : relation_array) (source : bool) (index count : nat) : nat :=
  match count with
  | O => O
  | S rest =>
      let row := a.[Uint63.of_Z (Z.of_nat index)] in
      let name := if source then subject row else object row in
      (Cost.size name + name_sizes_from a source (S index) rest)%nat
  end.

(** The total length of one endpoint column, counting repeated names in
    every row where they occur. *)
Definition name_sizes (a : relation_array) (source : bool) : nat :=
  name_sizes_from a source 0 (Cost.size a).

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** A single-word class name: not empty, and no space, tab, newline,
    carriage return, vertical tab or form feed. *)
Definition single_word (name : string) : Prop :=
  name <> EmptyString /\
  forall k character, String.get k name = Some character ->
    ~ (N_of_ascii character = 32 \/ (9 <= N_of_ascii character <= 13)).

(** A relationship explicitly stated in the input. *)
Definition given (facts : list relation_record) (kind : relkind)
  (from_class to_class : string) : Prop :=
  In (Relationship from_class kind to_class) facts.

(** An input relationship of either kind goes from [from_class] to [to_class]. *)
Definition any_given facts
    (from_class to_class : string) : Prop :=
  given facts IsA from_class to_class \/
  given facts HasA from_class to_class.

(** A chain of zero or more given is-a relationships leads from [from_class] to
    [to_class]. *)
Definition is_a facts :
  relation string :=
  clos_refl_trans string (given facts IsA).

(** A chain of given relationships leads from [from_class] to [to_class] and
    contains at least one has-a step. *)
Definition has_a facts
    (from_class to_class : string) : Prop :=
  exists has_owner has_part,
    clos_refl_trans string
      (any_given facts)
      from_class has_owner /\
    given facts HasA has_owner has_part /\
    clos_refl_trans string
      (any_given facts)
      has_part to_class.

(** The relationship of kind [kind] from [from_class] to [to_class] follows from the
    given relationships. *)
Definition follows facts
  (kind : relkind) (from_class to_class : string) : Prop :=
  match kind with
  | IsA => is_a facts
    from_class to_class
  | HasA => has_a facts
    from_class to_class
  end.

(** All class names occurring as endpoints. *)
Definition class_names (rows : list relation_record) : list string :=
  flat_map (fun row => [subject row; object row]) rows.

(** [@inside isahasa_correct] Bounds on the facts, queries, and class names. *)
Record valid_input (facts queries : list relation_record) : Prop := {
  vi_n : 1 <= len facts <= 10000;
  vi_m : 1 <= len queries <= 10000;
  vi_words : Forall single_word (class_names facts ++ class_names queries);
  (* The limit is on the distinct class names across facts and queries together. *)
  vi_distinct : exists names : list string, len names <= 500 /\
    forall name, In name (class_names facts ++ class_names queries) -> In name names;
  (* A query cannot introduce a class name absent from the facts. *)
  vi_query_names : forall name, In name (class_names queries) -> In name (class_names facts);
  (* Distinct classes cannot be is-a ancestors of each other. Reflexive is-a is allowed. *)
  vi_acyclic : forall a b, is_a facts a b -> is_a facts b a -> a = b;
}.

(** ** Correctness *)

(** [@requirement] Each result says whether its queried relationship follows from the facts. *)
Definition isahasa_spec (facts queries : list relation_record) (output : list bool) : Prop :=
  len output = len queries /\
  forall j query, nth_error queries j = Some query ->
    nth j output false = true <->
      follows facts (relationship_kind query) (subject query) (object query).

(** ** Complexity *)

(** [@requirement] Runs in $O((g+q+1)(g+1)^2+L)$ steps, where $g$ is the number of given relations, $q$ the number of queries, and $L$ the total length of their source and target names. *)
Definition isahasa_time_spec (c1 c2 n_given_sources n_query_sources total_given_sources total_given_targets total_query_sources total_query_targets steps : nat) : Prop :=
  (steps <= c1 * ((n_given_sources + n_query_sources + 1) * (n_given_sources + 1) * (n_given_sources + 1) + total_given_sources + total_given_targets + total_query_sources + total_query_targets + 1) + c2)%nat.

(** ** Interface *)

(** Decide which subclass (is-a) and field-containment (has-a) relationships
    follow from the given class facts. An is-a relationship follows along
    zero or more is-a links; a has-a relationship follows along a chain of
    either kind containing at least one has-a link.
    - Input [facts]: Given relationships with named subject, kind, and object fields.
    - Input [queries]: Queried relationships with the same fields.
    - Output [output]: Each output entry is [true] exactly when the corresponding relationship follows from the given is-a and has-a facts. *)
Program isahasa : relation_array -> relation_array -> array bool.

(** [@example isahasa]
    - Sample: 1
    - Input [facts]: [Relationship "Day" IsA "Time"; Relationship "Appointment" IsA "Datebook"; Relationship "Appointment" IsA "Reminder"; Relationship "Appointment" HasA "Day"; Relationship "Datebook" HasA "Year"]%string
    - Input [queries]: [Relationship "Day" IsA "Time"; Relationship "Time" IsA "Day"; Relationship "Appointment" HasA "Time"; Relationship "Appointment" HasA "Year"; Relationship "Day" IsA "Day"]%string
    - Output [output]: [true; false; true; true; true]
*)

(** ** Bridge *)

(** [@requirement isahasa_spec] [@fold full correctness statement] On
    valid represented inputs, [isahasa] returns a represented output
    satisfying [isahasa_spec]. *)
Specification isahasa_correct :
  forall (facts queries : list relation_record) (xf xq : relation_array),
  valid_input facts queries -> repr xf facts ->
  repr xq queries ->
  exists output : list bool, repr (isahasa xf xq) output /\ isahasa_spec facts queries output.

(** ** Complexity *)

(** [@hide] [isahasa_cost] is the cost translation of [isahasa] (the judge
    recomputes it and compares) ... *)
Complexity isahasa_cost for isahasa.

(** [@fold complexity bound] ... and runs in at most $c_1 ((n + m + 1) (n + 1)^2 + L) + c_2$ steps of the cost model on a valid input, $n$ the number of given lines, $m$ of queries and $L$ the total length of the names ([name_sizes]): the worst case of the chained name table (a chain may hold every name) and the bit-packed transitive closure over the $k \le 2n$ names, $k^3/63$ word operations; the expected time of the hashing is not stated, for two constants
    quantified before the inputs, on every valid input. [@requirement isahasa_time_spec] *)
Specification isahasa_time : exists c1 c2 : nat,
  forall (facts queries : list relation_record) (xf xq : relation_array),
  valid_input facts queries -> repr xf facts -> repr xq queries ->
  isahasa_time_spec c1 c2 (size xf) (size xq)
    (name_sizes xf true) (name_sizes xf false) (name_sizes xq true) (name_sizes xq false)
    (cost2 isahasa_cost xf xq).

(** [@hide] The kernel primitives (int, array, float, string) and their
    axioms. *)
Allowed Primitive Axioms.
