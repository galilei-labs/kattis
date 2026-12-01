(* Implementation of unionfind (unionfind.spec): disjoint-set union with
   union by rank and full path compression, over one left-to-right scan of
   the operations.

   Code.  [run_ops n is_union a b] builds the parent array [par] (cell i
   holds i) and a rank array [rk] (all 0), both flat arrays of n cells, and
   an answer array of Q cells (all false).  Operation k finds the roots ra
   of a[k] and rb of b[k] (each [find] compresses the path it walks: every
   node on it is re-pointed at the root); a union links the root of lower
   rank under the other one (ties: ra under rb, rank of rb + 1), a query
   writes [ra =? rb] into answer cell k.  All three arrays are threaded
   linearly; [find] is recursive (depth = length of the path, O(log n)
   under union by rank) and returns the root with the new parent array.

   Termination.  [init_loop] and [scan] recurse on an erased
   [Acc (Zwf 0) (gap m i)] as in template/polymul1.  [find] recurses on an
   erased [Acc (R par) x], where [R par y x] says y is the parent of the
   non-root x: the scan carries, as an erased argument, the proof
   [wf_par par] that every element is accessible (no parent cycle), and
   re-establishes it after every find and every link from Prop lemmas
   ([find_wf], [link_wf]).  No runtime guard, no fuel, no nat.

   Proof.  A root path [path par x r] (follow parents from x until the
   fixpoint r); [sameroot par x y] when x and y reach the same root.  The
   scan invariant [Inv k par] says: par has n cells all pointing into
   [0, n); every union among the first k operations joined its two
   elements (they have the same root); two elements with the same root are
   column_connected by the first k operations.  The converse direction of the
    query answer is an induction on [column_connected].

    Query-only output. The scan's Q-cell array is internal. Two additional
    tail-recursive linear passes count the queries and pack their answers
    into an exactly sized array, preserving query order. [Packed] connects
    each original query position to its prefix-count output position; the
    final theorem establishes the revised [run_ops_spec]. *)

From Unionfind.spec Require Import Prelude.
From StdGalilei Require Import repr.
From Stdlib Require Import ZArith NArith List Uint63 PArray ZifyUint63 Lia Zwf.
From Stdlib Require Import Relations Transitive_Closure.
Import ListNotations.

Open Scope uint63_scope.
Open Scope array_scope.

Unset Lia Cache.

Ltac sia := zify; Z.to_euclidean_division_equations; lia.

Local Open Scope N_scope.

(** The entry at zero-based index [k] in [l], or zero beyond the end. *)
Definition get_list_N (l : list N ) (k : N) : N := nth
  (N.to_nat k) l 0%N.
(** The Boolean at zero-based index [k] in [l], or [false] beyond the end. *)
Definition get_list_bool (l : list bool) (k : N) : bool :=
  nth (N.to_nat k) l false.

(** The operation at zero-based index [k] is a union. *)
Definition union_op (is_union : list bool) (k : N) : Prop :=
  get_list_bool is_union k = true.

(** The operation at zero-based index [k] is a query. *)
Definition query_op (is_union : list bool) (k : N) : Prop :=
  get_list_bool is_union k = false.

(** [column_connected is_union first_elements second_elements k element other] means
    that [element] and [other] are in the same set after the unions among the first
    [k] operations. The three parallel lists give the operation kinds and their
    two element arguments. *)
Inductive column_connected (is_union : list bool)
  (first_elements second_elements : list N) (k : N) : N -> N
    -> Prop :=
  | column_conn_refl : forall element,
      column_connected is_union first_elements second_elements k
        element element
  | column_conn_union : forall m,
      m < k ->
      union_op is_union m ->
      column_connected is_union first_elements second_elements k
        (get_list_N first_elements m)
          (get_list_N second_elements m)
  | column_conn_sym : forall element other,
      column_connected is_union first_elements second_elements k
        element other ->
      column_connected is_union first_elements second_elements k
        other element
  | column_conn_trans : forall element middle other,
      column_connected is_union first_elements second_elements k
        element middle ->
      column_connected is_union first_elements second_elements k
        middle other ->
      column_connected is_union first_elements second_elements k
        element other.

(** Number of query operations in [ops]; [false] denotes a query. *)
Definition query_count (ops : list bool) : N :=
  len (filter negb ops).

(** Output position of a query at operation index [k]: the number of preceding
    queries. *)
Definition query_index (is_union : list bool) (k : N) : N :=
  query_count (firstn (N.to_nat k) is_union).

(** At operation index [k], the corresponding query answer is true exactly when
    earlier unions connect its two elements. *)
Definition answers_query (is_union : list bool)
  (first_elements second_elements : list N)
    (answers : list bool) (k : N)
  : Prop :=
  get_list_bool answers (query_index is_union k) = true
  <-> column_connected is_union first_elements second_elements k
        (get_list_N first_elements k)
          (get_list_N second_elements k).

(* Private column views keep the connectivity proof independent of storage. *)
Definition operation_kind {A} (op : operation A) : bool :=
  match op with Union _ _ => true | Query _ _ => false end.
Definition operation_first {A} (op : operation A) : A :=
  match op with Union a _ | Query a _ => a end.
Definition operation_second {A} (op : operation A) : A :=
  match op with Union _ b | Query _ b => b end.
Definition operation_of_bool {A} (is_union : bool) (a b : A) : operation A :=
  if is_union then Union a b else Query a b.

Definition op_kinds (ops : list (operation N)) := map operation_kind ops.
Definition op_first (ops : list (operation N)) := map operation_first ops.
Definition op_second (ops : list (operation N)) := map operation_second ops.
Local Close Scope N_scope.


(* ------------------------------------------------------------------ *)
(* Uint63 / PArray plumbing                                            *)
(* ------------------------------------------------------------------ *)

Lemma max_length_val : (φ PArray.max_length) = 4194303%Z.
Proof. reflexivity. Qed.

Lemma alength_bound : forall A (t : array A), ((φ (PArray.length t)) <= 4194303)%Z.
Proof.
  intros A t. pose proof (leb_length A t) as H.
  rewrite leb_spec, max_length_val in H. exact H.
Qed.

Lemma aget_set_same : forall (t : array int) (i : int) (b : int),
  (i <? PArray.length t) = true -> t.[i <- b].[i] = b.
Proof. intros t i b H. exact (get_set_same int t i b H). Qed.

Lemma aget_set_other : forall (t : array int) (i j : int) (b : int),
  i <> j -> t.[i <- b].[j] = t.[j].
Proof. intros t i j b H. exact (get_set_other int t i j b H). Qed.

Lemma alength_set : forall (t : array int) (i : int) (b : int),
  PArray.length t.[i <- b] = PArray.length t.
Proof. intros t i b. exact (length_set int t i b). Qed.

Lemma aget_make : forall (n i b : int), (PArray.make n b).[i] = b.
Proof. intros n i b. exact (get_make int b n i). Qed.

Lemma alength_make : forall (n : int) (b : int),
  PArray.length (PArray.make n b)
  = if n <=? PArray.max_length then n else PArray.max_length.
Proof. intros n b. exact (length_make int n b). Qed.

Lemma bget_set_same : forall (t : array bool) (i : int) (b : bool),
  (i <? PArray.length t) = true -> t.[i <- b].[i] = b.
Proof. intros t i b H. exact (get_set_same bool t i b H). Qed.

Lemma bget_set_other : forall (t : array bool) (i j : int) (b : bool),
  i <> j -> t.[i <- b].[j] = t.[j].
Proof. intros t i j b H. exact (get_set_other bool t i j b H). Qed.

Lemma blength_set : forall (t : array bool) (i : int) (b : bool),
  PArray.length t.[i <- b] = PArray.length t.
Proof. intros t i b. exact (length_set bool t i b). Qed.

Lemma blength_make : forall (n : int) (b : bool),
  PArray.length (PArray.make n b)
  = if n <=? PArray.max_length then n else PArray.max_length.
Proof. intros n b. exact (length_make bool n b). Qed.

Lemma get_set_cases : forall (t : array int) (i j : int) (v : int),
  (i = j /\ t.[i <- v].[j] = v) \/ t.[i <- v].[j] = t.[j].
Proof.
  intros t i j v.
  destruct (i =? j) eqn:E.
  - apply eqb_spec in E. subst j.
    destruct (i <? PArray.length t) eqn:L.
    + left. split; [reflexivity|]. apply aget_set_same. exact L.
    + right.
      assert (L' : (i <? PArray.length t.[i <- v]) = false)
        by (rewrite alength_set; exact L).
      transitivity (default t.[i <- v]); [exact (get_out_of_bounds int t.[i <- v] i L')|].
      transitivity (default t); [exact (default_set int t i v)|].
      symmetry. exact (get_out_of_bounds int t i L).
  - apply eqb_false_spec in E. right. apply aget_set_other. exact E.
Qed.

Definition toN (x : int) : N := Z.to_N (φ x).

Lemma toN_inj : forall x y, toN x = toN y -> x = y.
Proof.
  intros x y H. unfold toN in H. apply to_Z_inj.
  pose proof (to_Z_bounded x). pose proof (to_Z_bounded y). lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The termination devices                                             *)
(* ------------------------------------------------------------------ *)

Definition bdec (b : bool) : {b = true} + {b = false} :=
  match b as b0 return {b0 = true} + {b0 = false} with
  | true => left eq_refl
  | false => right eq_refl
  end.

Definition gap (m j : int) : Z := ((φ m) - (φ j))%Z.

Lemma dec_step : forall m i : int,
  (i <? m) = true -> Zwf 0 (gap m (i + 1)) (gap m i).
Proof.
  intros m i H. rewrite ltb_spec in H.
  assert (H1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
  unfold Zwf, gap. lia.
Qed.

(* y is the parent of the non-root x. *)
Definition R (par : array int) (y x : int) : Prop := par.[x] = y /\ y <> x.

(* No parent cycle: every element is accessible. *)
Definition wf_par (par : array int) : Prop := forall x, Acc (R par) x.

Lemma find_step : forall par x, (par.[x] =? x) = false -> R par par.[x] x.
Proof. intros par x H. split; [reflexivity|]. apply eqb_false_spec. exact H. Qed.

(* ------------------------------------------------------------------ *)
(* The program, part 1: find with path compression                     *)
(* ------------------------------------------------------------------ *)

(* The root of x, and par with every node of the path re-pointed at it. *)
Fixpoint find (par : array int) (x : int) (H : Acc (R par) x) {struct H}
    : int * array int :=
  let p := par.[x] in
  match bdec (p =? x) with
  | left _ => (x, par)
  | right Hne =>
      let rp := find par p (Acc_inv H (find_step par x Hne)) in
      (fst rp, (snd rp).[x <- fst rp])
  end.

Lemma find_eq : forall par x H,
  find par x H =
  match bdec (par.[x] =? x) with
  | left _ => (x, par)
  | right Hne =>
      let rp := find par par.[x] (Acc_inv H (find_step par x Hne)) in
      (fst rp, (snd rp).[x <- fst rp])
  end.
Proof. intros. destruct H. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Root paths                                                          *)
(* ------------------------------------------------------------------ *)

Inductive path (p : array int) : int -> int -> Prop :=
| path_root : forall x, p.[x] = x -> path p x x
| path_step : forall x r, p.[x] <> x -> path p p.[x] r -> path p x r.

Definition sameroot (p : array int) (x y : int) : Prop :=
  exists r, path p x r /\ path p y r.

Lemma path_fix : forall p x r, path p x r -> p.[r] = r.
Proof. intros p x r H. induction H; auto. Qed.

Lemma path_of_root : forall p x r, p.[x] = x -> path p x r -> r = x.
Proof.
  intros p x r Hx H. inversion H as [x' Hx' | x' r' Hne Hr]; subst; auto.
  contradiction.
Qed.

Lemma path_det : forall p x r1 r2, path p x r1 -> path p x r2 -> r1 = r2.
Proof.
  intros p x r1 r2 H1. revert r2. induction H1 as [x Hx | x r Hne H IH];
    intros r2 H2.
  - symmetry. exact (path_of_root p x r2 Hx H2).
  - inversion H2 as [x' Hx' | x' r' Hne' Hr']; subst.
    + contradiction.
    + apply IH. exact Hr'.
Qed.

Lemma path_exists : forall p x, Acc (R p) x -> exists r, path p x r.
Proof.
  intros p x A. induction A as [x _ IH].
  destruct (p.[x] =? x) eqn:E.
  - apply eqb_spec in E. exists x. apply path_root. exact E.
  - destruct (IH p.[x] (find_step p x E)) as [r Hr].
    exists r. apply path_step; [apply eqb_false_spec; exact E | exact Hr].
Qed.

Lemma path_range : forall p (nn : Z),
  (forall y, ((φ y) < nn)%Z -> ((φ (p.[y])) < nn)%Z) ->
  forall x r, path p x r -> ((φ x) < nn)%Z -> ((φ r) < nn)%Z.
Proof.
  intros p nn B x r H. induction H as [x Hx | x r Hne H IH]; intros Hl; auto.
Qed.

Lemma path_tc : forall p y z, path p y z -> z <> y -> clos_trans _ (R p) z y.
Proof.
  intros p y z H. induction H as [x Hx | x r Hne H IH]; intros Hzy.
  - contradiction.
  - destruct (r =? p.[x]) eqn:E.
    + apply eqb_spec in E. subst r. apply t_step. split; [reflexivity|].
      exact Hne.
    + apply eqb_false_spec in E.
      apply (t_trans _ _ r p.[x] x); [apply IH; exact E|].
      apply t_step. split; [reflexivity|]. exact Hne.
Qed.

Lemma sameroot_sym : forall p x y, sameroot p x y -> sameroot p y x.
Proof. intros p x y (r & H1 & H2). exists r. auto. Qed.

Lemma sameroot_trans : forall p x y z,
  sameroot p x y -> sameroot p y z -> sameroot p x z.
Proof.
  intros p x y z (r & H1 & H2) (r' & H3 & H4).
  rewrite (path_det p y r r' H2 H3) in H1. exists r'. auto.
Qed.

Lemma sameroot_refl : forall p x, wf_par p -> sameroot p x x.
Proof. intros p x W. destruct (path_exists p x (W x)) as [r Hr]. exists r. auto. Qed.

(* x reaches the root r *)
Lemma sameroot_root : forall p x r, path p x r -> sameroot p x r.
Proof.
  intros p x r H. exists r. split; [exact H|].
  apply path_root. exact (path_fix p x r H).
Qed.

Lemma sameroot_to_root : forall p x r, p.[r] = r -> sameroot p x r -> path p x r.
Proof.
  intros p x r Hr (r' & H1 & H2). rewrite (path_of_root p r r' Hr H2) in H1. exact H1.
Qed.

(* ------------------------------------------------------------------ *)
(* Well-foundedness transfer                                           *)
(* ------------------------------------------------------------------ *)

(* Every new parent edge is an old path, or leads to a new root. *)
Lemma wf_transfer : forall p p', wf_par p ->
  (forall x y, R p' y x -> clos_trans _ (R p) y x \/ p'.[y] = y) ->
  wf_par p'.
Proof.
  intros p p' W Hs x.
  pose proof (wf_clos_trans _ (R p) W) as Wt.
  induction (Wt x) as [x _ IH].
  constructor. intros y Hy.
  destruct (Hs x y Hy) as [T | Rt].
  - apply IH. exact T.
  - constructor. intros z [Hz Hne]. rewrite Rt in Hz. contradiction Hne.
    symmetry. exact Hz.
Qed.

(* p' agrees with p, except for cells re-pointed at their root. *)
Definition compat (p p' : array int) : Prop :=
  forall y, p'.[y] = p.[y] \/ path p y p'.[y].

Lemma compat_root : forall p p' z, compat p p' -> p.[z] = z -> p'.[z] = z.
Proof.
  intros p p' z C Hz. destruct (C z) as [E | P].
  - rewrite E. exact Hz.
  - exact (path_of_root p z _ Hz P).
Qed.

Lemma compat_path : forall p p', compat p p' ->
  forall y r, path p y r -> path p' y r.
Proof.
  intros p p' C y r H. induction H as [x Hx | x r Hne H IH].
  - apply path_root. exact (compat_root p p' x C Hx).
  - destruct (C x) as [E | P].
    + apply path_step; rewrite E; [exact Hne | exact IH].
    + assert (Hxr : path p x r) by (apply path_step; auto).
      pose proof (path_det p x _ _ P Hxr) as Er.
      pose proof (path_fix p _ _ H) as Fr.
      assert (Nr : r <> x) by (intro F; rewrite F in Fr; exact (Hne Fr)).
      apply path_step; rewrite Er; [exact Nr|].
      apply path_root. exact (compat_root p p' r C Fr).
Qed.

Lemma compat_path_inv : forall p p', wf_par p -> compat p p' ->
  forall y r, path p' y r -> path p y r.
Proof.
  intros p p' W C y r H.
  destruct (path_exists p y (W y)) as [r0 H0].
  rewrite (path_det p' y r r0 H (compat_path p p' C y r0 H0)). exact H0.
Qed.

Lemma compat_wf : forall p p', wf_par p -> compat p p' -> wf_par p'.
Proof.
  intros p p' W C. apply (wf_transfer p p' W).
  intros x y [Hy Hne]. left. destruct (C x) as [E | P].
  - apply t_step. split; [rewrite <- E; exact Hy | exact Hne].
  - rewrite Hy in P. apply path_tc; assumption.
Qed.

Lemma compat_range : forall p p' (nn : Z), compat p p' ->
  (forall y, ((φ y) < nn)%Z -> ((φ (p.[y])) < nn)%Z) ->
  (forall y, ((φ y) < nn)%Z -> ((φ (p'.[y])) < nn)%Z).
Proof.
  intros p p' nn C B y Hy. destruct (C y) as [E | P].
  - rewrite E. apply B. exact Hy.
  - exact (path_range p nn B y _ P Hy).
Qed.

Lemma compat_sameroot : forall p p', wf_par p -> compat p p' ->
  forall x y, sameroot p x y <-> sameroot p' x y.
Proof.
  intros p p' W C x y. split; intros (r & H1 & H2); exists r.
  - split; apply (compat_path p p' C); assumption.
  - split; apply (compat_path_inv p p' W C); assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* What find computes                                                  *)
(* ------------------------------------------------------------------ *)

Lemma find_spec_aux : forall p x, Acc (R p) x -> forall H : Acc (R p) x,
  path p x (fst (find p x H)) /\ compat p (snd (find p x H)) /\
  PArray.length (snd (find p x H)) = PArray.length p.
Proof.
  intros p x A. induction A as [x _ IH]. intros H.
  rewrite find_eq. destruct (bdec (p.[x] =? x)) as [E | E].
  - cbn [fst snd]. split; [apply path_root; apply eqb_spec; exact E|].
    split; [intros y; left; reflexivity | reflexivity].
  - cbv zeta.
    destruct (IH p.[x] (find_step p x E) (Acc_inv H (find_step p x E)))
      as (P1 & C1 & L1).
    set (rp := find p p.[x] (Acc_inv H (find_step p x E))) in *.
    cbn [fst snd].
    assert (Px : path p x (fst rp))
      by (apply path_step; [apply eqb_false_spec; exact E | exact P1]).
    split; [exact Px|]. split.
    + intros y. destruct (get_set_cases (snd rp) x y (fst rp)) as [[Exy G] | G].
      * subst y. rewrite G. right. exact Px.
      * rewrite G. exact (C1 y).
    + rewrite alength_set. exact L1.
Qed.

Lemma find_spec : forall p x H,
  path p x (fst (find p x H)) /\ compat p (snd (find p x H)) /\
  PArray.length (snd (find p x H)) = PArray.length p.
Proof. intros p x H. exact (find_spec_aux p x H H). Qed.

Lemma find_wf : forall p x H, wf_par p -> wf_par (snd (find p x H)).
Proof.
  intros p x H W. destruct (find_spec p x H) as (_ & C & _).
  exact (compat_wf p _ W C).
Qed.

Lemma find_root : forall p x H,
  (snd (find p x H)).[fst (find p x H)] = fst (find p x H).
Proof.
  intros p x H. destruct (find_spec p x H) as (P & C & _).
  exact (compat_root p _ _ C (path_fix p x _ P)).
Qed.

Lemma find_keeps_root : forall p x H z, p.[z] = z -> (snd (find p x H)).[z] = z.
Proof.
  intros p x H z Hz. destruct (find_spec p x H) as (_ & C & _).
  exact (compat_root p _ z C Hz).
Qed.

(* ------------------------------------------------------------------ *)
(* The program, part 2: link by rank                                   *)
(* ------------------------------------------------------------------ *)

(* Union by rank of the two roots ra and rb. *)
Definition link (par rk : array int) (ra rb : int) : array int * array int :=
  if ra =? rb then (par, rk)
  else
    let ka := rk.[ra] in
    let kb := rk.[rb] in
    if ka <? kb then (par.[ra <- rb], rk)
    else if kb <? ka then (par.[rb <- ra], rk)
    else (par.[ra <- rb], rk.[rb <- kb + 1]).

Lemma set_root_wf : forall p u v, wf_par p -> p.[v] = v -> wf_par p.[u <- v].
Proof.
  intros p u v W Hv. apply (wf_transfer p _ W).
  intros x y [Hy Hne]. destruct (get_set_cases p u x v) as [[Eux G] | G].
  - right. subst x. rewrite G in Hy. subst y.
    destruct (get_set_cases p u v v) as [[E G'] | G']; [symmetry in E; contradiction|].
    rewrite G'. exact Hv.
  - left. apply t_step. split; [rewrite <- G; exact Hy | exact Hne].
Qed.

Lemma link_cases : forall p rk ra rb,
  (ra = rb /\ fst (link p rk ra rb) = p) \/
  (ra <> rb /\ (fst (link p rk ra rb) = p.[ra <- rb] \/
                fst (link p rk ra rb) = p.[rb <- ra])).
Proof.
  intros p rk ra rb. unfold link.
  destruct (ra =? rb) eqn:E.
  - left. split; [apply eqb_spec; exact E | reflexivity].
  - right. split; [apply eqb_false_spec; exact E|].
    cbv zeta. destruct (rk.[ra] <? rk.[rb]); [left; reflexivity|].
    destruct (rk.[rb] <? rk.[ra]); [right | left]; reflexivity.
Qed.

Lemma link_wf : forall p rk ra rb, wf_par p -> p.[ra] = ra -> p.[rb] = rb ->
  wf_par (fst (link p rk ra rb)).
Proof.
  intros p rk ra rb W Ha Hb.
  destruct (link_cases p rk ra rb) as [[_ ->] | [_ [-> | ->]]];
    [exact W | apply set_root_wf; auto | apply set_root_wf; auto].
Qed.

(* ------------------------------------------------------------------ *)
(* The program, part 3: initialisation and the scan                    *)
(* ------------------------------------------------------------------ *)

(* Cells i, i+1, ..., n-1 of p point at themselves. *)
Fixpoint init_loop (n i : int) (p : array int)
    (H : Acc (Zwf 0) (gap n i)) {struct H} : array int :=
  match bdec (i <? n) with
  | left Hi => init_loop n (i + 1) p.[i <- i] (Acc_inv H (dec_step n i Hi))
  | right _ => p
  end.

Lemma init_loop_eq : forall n i p H,
  init_loop n i p H =
  match bdec (i <? n) with
  | left Hi => init_loop n (i + 1) p.[i <- i] (Acc_inv H (dec_step n i Hi))
  | right _ => p
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma make_wf : forall n, wf_par (PArray.make n 0).
Proof.
  intros n x. constructor. intros y [Hy _]. rewrite aget_make in Hy. subst y.
  constructor. intros z [Hz Hne]. rewrite aget_make in Hz. subst z.
  contradiction Hne. reflexivity.
Qed.

Lemma set_self_wf : forall p i, wf_par p -> wf_par p.[i <- i].
Proof.
  intros p i W. apply (wf_transfer p _ W).
  intros x y [Hy Hne]. left. destruct (get_set_cases p i x i) as [[Eix G] | G].
  - subst x. rewrite G in Hy. subst y. contradiction Hne. reflexivity.
  - apply t_step. split; [rewrite <- G; exact Hy | exact Hne].
Qed.

Lemma init_loop_wf_aux : forall n z i p H, gap n i = z ->
  wf_par p -> wf_par (init_loop n i p H).
Proof.
  intros n z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i p H Hz W. rewrite init_loop_eq.
  destruct (bdec (i <? n)) as [Hi | Hi].
  - eapply IH; [ | reflexivity | apply set_self_wf; exact W ].
    rewrite <- Hz. apply dec_step. exact Hi.
  - exact W.
Qed.

Lemma init_loop_wf : forall n i p H, wf_par p -> wf_par (init_loop n i p H).
Proof. intros n i p H. exact (init_loop_wf_aux n _ i p H eq_refl). Qed.

Definition init_par (n : int) : array int :=
  init_loop n 0 (PArray.make n 0) (Zwf_well_founded 0 (gap n 0)).

Lemma init_wf : forall n, wf_par (init_par n).
Proof. intros n. apply init_loop_wf. apply make_wf. Qed.

(* Operations k, k+1, ..., q-1, on the parent array par (no cycle: W),
   the rank array rk and the answer array out. *)
Definition operation_array := array (operation uint).

Fixpoint scan (xu : operation_array) (q k : int)
    (par rk : array int) (out : array bool) (W : wf_par par)
    (H : Acc (Zwf 0) (gap q k)) {struct H} : array bool :=
  match bdec (k <? q) with
  | left Hk =>
      let a := operation_first xu.[k] in
      let b := operation_second xu.[k] in
      let fa := find par a (W a) in
      let Wa := find_wf par a (W a) W in
      let fb := find (snd fa) b (Wa b) in
      let Wb := find_wf (snd fa) b (Wa b) Wa in
      if operation_kind xu.[k] then
        let l := link (snd fb) rk (fst fa) (fst fb) in
        scan xu q (k + 1) (fst l) (snd l) out
          (link_wf (snd fb) rk (fst fa) (fst fb) Wb
             (find_keeps_root (snd fa) b (Wa b) (fst fa) (find_root par a (W a)))
             (find_root (snd fa) b (Wa b)))
          (Acc_inv H (dec_step q k Hk))
      else
        scan xu q (k + 1) (snd fb) rk out.[k <- fst fa =? fst fb] Wb
          (Acc_inv H (dec_step q k Hk))
  | right _ => out
  end.

Lemma scan_eq : forall xu q k par rk out W H,
  scan xu q k par rk out W H =
  match bdec (k <? q) with
  | left Hk =>
      let a := operation_first xu.[k] in
      let b := operation_second xu.[k] in
      let fa := find par a (W a) in
      let Wa := find_wf par a (W a) W in
      let fb := find (snd fa) b (Wa b) in
      let Wb := find_wf (snd fa) b (Wa b) Wa in
      if operation_kind xu.[k] then
        let l := link (snd fb) rk (fst fa) (fst fb) in
        scan xu q (k + 1) (fst l) (snd l) out
          (link_wf (snd fb) rk (fst fa) (fst fb) Wb
             (find_keeps_root (snd fa) b (Wa b) (fst fa) (find_root par a (W a)))
             (find_root (snd fa) b (Wa b)))
          (Acc_inv H (dec_step q k Hk))
      else
        scan xu q (k + 1) (snd fb) rk out.[k <- fst fa =? fst fb] Wb
          (Acc_inv H (dec_step q k Hk))
  | right _ => out
  end.
Proof. intros. destruct H. reflexivity. Qed.

Definition run_ops_raw (xn : uint) (xu : operation_array)
    : array bool :=
  let q := PArray.length xu in
  scan xu q 0 (init_par xn) (PArray.make xn 0) (PArray.make q false)
    (init_wf xn) (Zwf_well_founded 0 (gap q 0)).

(* Two tail-recursive passes: count queries, then copy only their answers.
   Counters are Uint63; termination proofs erase during extraction. *)
Fixpoint count_queries (xu : operation_array) (q k c : int)
    (H : Acc (Zwf 0) (gap q k)) {struct H} : int :=
  match bdec (k <? q) with
  | left Hk => count_queries xu q (k + 1) (if operation_kind xu.[k] then c else c + 1)
      (Acc_inv H (dec_step q k Hk))
  | right _ => c
  end.

Lemma count_queries_eq : forall xu q k c H,
  count_queries xu q k c H =
  match bdec (k <? q) with
  | left Hk => count_queries xu q (k + 1) (if operation_kind xu.[k] then c else c + 1)
      (Acc_inv H (dec_step q k Hk))
  | right _ => c
  end.
Proof. intros. destruct H. reflexivity. Qed.

Fixpoint pack_queries (xu : operation_array) (raw : array bool) (q k c : int) (out : array bool)
    (H : Acc (Zwf 0) (gap q k)) {struct H} : array bool :=
  match bdec (k <? q) with
  | left Hk =>
      if operation_kind xu.[k] then pack_queries xu raw q (k + 1) c out (Acc_inv H (dec_step q k Hk))
      else pack_queries xu raw q (k + 1) (c + 1) out.[c <- raw.[k]]
        (Acc_inv H (dec_step q k Hk))
  | right _ => out
  end.

Lemma pack_queries_eq : forall xu raw q k c out H,
  pack_queries xu raw q k c out H =
  match bdec (k <? q) with
  | left Hk =>
      if operation_kind xu.[k] then pack_queries xu raw q (k + 1) c out (Acc_inv H (dec_step q k Hk))
      else pack_queries xu raw q (k + 1) (c + 1) out.[c <- raw.[k]]
        (Acc_inv H (dec_step q k Hk))
  | right _ => out
  end.
Proof. intros. destruct H. reflexivity. Qed.

Definition compact_queries (xu : operation_array) (raw : array bool) : array bool :=
  let q := PArray.length xu in
  let count := count_queries xu q 0 0 (Zwf_well_founded 0 (gap q 0)) in
  pack_queries xu raw q 0 0 (PArray.make count false)
    (Zwf_well_founded 0 (gap q 0)).

Definition run_ops_impl (xn : uint) (xu : operation_array)
    : array bool := compact_queries xu (run_ops_raw xn xu).

(* Internal scan contract; union cells are discarded by compact_queries. *)
Definition raw_answers_query (is_union : list bool)
    (elt_a elt_b : list N) (out : list bool) (k : N) : Prop :=
  get_list_bool out k = true <->
  column_connected is_union elt_a elt_b k (get_list_N elt_a k) (get_list_N elt_b k).

Definition raw_spec (n : N) (is_union : list bool)
    (elt_a elt_b : list N) (out : list bool) : Prop :=
  len out = len is_union /\
  forall k, (k < len is_union)%N -> query_op is_union k ->
    raw_answers_query is_union elt_a elt_b out k.

(* ------------------------------------------------------------------ *)
(* Prop side: linking two roots                                        *)
(* ------------------------------------------------------------------ *)

(* The root r of p becomes, after p.[u <- v], relink u v r. *)
Definition relink (u v r : int) : int := if r =? u then v else r.

Lemma link_path : forall p u v, p.[u] = u -> p.[v] = v -> u <> v ->
  (u <? PArray.length p) = true ->
  forall y r, path p y r -> path p.[u <- v] y (relink u v r).
Proof.
  intros p u v Hu Hv Huv Hl y r H. induction H as [x Hx | x r Hne H IH].
  - unfold relink. destruct (x =? u) eqn:E.
    + apply eqb_spec in E. subst x. apply path_step.
      * rewrite aget_set_same by exact Hl. intro F. apply Huv. symmetry. exact F.
      * rewrite aget_set_same by exact Hl. apply path_root.
        rewrite aget_set_other by exact Huv. exact Hv.
    + apply eqb_false_spec in E. apply path_root.
      rewrite aget_set_other by (intro F; apply E; symmetry; exact F). exact Hx.
  - assert (Hxu : u <> x) by (intro F; rewrite <- F in Hne; exact (Hne Hu)).
    apply path_step; rewrite aget_set_other by exact Hxu; [exact Hne | exact IH].
Qed.

Lemma link_sameroot1 : forall p u v, p.[u] = u -> p.[v] = v -> u <> v ->
  (u <? PArray.length p) = true ->
  forall x y, sameroot p x y -> sameroot p.[u <- v] x y.
Proof.
  intros p u v Hu Hv Huv Hl x y (r & P1 & P2). exists (relink u v r).
  split; apply link_path; assumption.
Qed.

Lemma link_sameroot2 : forall p u v, p.[u] = u -> p.[v] = v -> u <> v ->
  (u <? PArray.length p) = true -> sameroot p.[u <- v] u v.
Proof.
  intros p u v Hu Hv Huv Hl. exists v. split.
  - pose proof (link_path p u v Hu Hv Huv Hl u u (path_root p u Hu)) as P.
    unfold relink in P. rewrite eqb_refl in P. exact P.
  - pose proof (link_path p u v Hu Hv Huv Hl v v (path_root p v Hv)) as P.
    unfold relink in P.
    assert (E : (v =? u) = false) by (apply eqb_false_spec; intro F; apply Huv; symmetry; exact F).
    rewrite E in P. exact P.
Qed.

Lemma link_sameroot3 : forall p u v, wf_par p -> p.[u] = u -> p.[v] = v -> u <> v ->
  (u <? PArray.length p) = true ->
  forall x y, sameroot p.[u <- v] x y ->
  sameroot p x y \/ (sameroot p x u /\ sameroot p y v) \/
  (sameroot p x v /\ sameroot p y u).
Proof.
  intros p u v W Hu Hv Huv Hl x y (r & Q1 & Q2).
  destruct (path_exists p x (W x)) as [rx Px].
  destruct (path_exists p y (W y)) as [ry Py].
  pose proof (path_det _ _ _ _ Q1 (link_path p u v Hu Hv Huv Hl x rx Px)) as E1.
  pose proof (path_det _ _ _ _ Q2 (link_path p u v Hu Hv Huv Hl y ry Py)) as E2.
  rewrite E1 in E2. unfold relink in E2.
  destruct (rx =? u) eqn:A; destruct (ry =? u) eqn:B.
  - apply eqb_spec in A, B. subst rx ry. left. exists u. auto.
  - apply eqb_spec in A. subst rx. subst ry. right. left.
    split; apply sameroot_root; assumption.
  - apply eqb_spec in B. subst ry. subst rx. right. right.
    split; apply sameroot_root; assumption.
  - subst ry. left. exists rx. auto.
Qed.

(* ------------------------------------------------------------------ *)
(* Prop side: the initial parent array                                 *)
(* ------------------------------------------------------------------ *)

Lemma init_spec : forall nn, ((φ nn) <= 4194303)%Z ->
  forall z i p H, gap nn i = z -> PArray.length p = nn -> ((φ i) <= (φ nn))%Z ->
  (forall y, ((φ y) < (φ i))%Z -> p.[y] = y) ->
  PArray.length (init_loop nn i p H) = nn /\
  forall y, ((φ y) < (φ nn))%Z -> (init_loop nn i p H).[y] = y.
Proof.
  intros nn Hnn z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i p H Hz Hl Hi Hc. rewrite init_loop_eq.
  destruct (bdec (i <? nn)) as [Hin | Hin].
  - pose proof Hin as Hin'. rewrite ltb_spec in Hin'.
    assert (Hi1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
    eapply IH; [ | reflexivity | rewrite alength_set; exact Hl | lia | ].
    + rewrite <- Hz. apply dec_step. exact Hin.
    + intros y Hy. destruct (Z.eq_dec (φ y) (φ i)) as [E | E].
      * assert (y = i) by (apply to_Z_inj; exact E). subst y.
        apply aget_set_same. rewrite Hl. exact Hin.
      * rewrite aget_set_other by (intro F; apply E; rewrite F; reflexivity).
        apply Hc. lia.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hin.
    split; [exact Hl|]. intros y Hy. apply Hc. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Prop side: the scan                                                 *)
(* ------------------------------------------------------------------ *)

Section Correct.

Variables (n : N) (is_union : list bool) (elt_a elt_b : list N).
Variables (xn : int) (xu : operation_array).
Hypothesis Hsize : (1 <= n <= 10 ^ 6)%N.
Hypothesis Hcount : (len is_union <= 10 ^ 6)%N.
Hypothesis HA_length : len elt_a = len is_union.
Hypothesis HB_length : len elt_b = len is_union.
Hypothesis Hendpoints : forall k, (k < len is_union)%N ->
  (get_list_N elt_a k < n /\ get_list_N elt_b k < n)%N.
Hypothesis Hn : repr (xn : uint) n.
Hypothesis Lops : φ (PArray.length xu) = Z.of_nat (List.length is_union).
Hypothesis getU : forall j, (φ j < φ (PArray.length xu))%Z -> get_list_bool is_union (toN j) = operation_kind xu.[j].
Hypothesis getA : forall j, (φ j < φ (PArray.length xu))%Z -> get_list_N elt_a (toN j) = toN (operation_first xu.[j]).
Hypothesis getB : forall j, (φ j < φ (PArray.length xu))%Z -> get_list_N elt_b (toN j) = toN (operation_second xu.[j]).

Local Notation conn := (column_connected is_union elt_a elt_b).
Local Notation q := (PArray.length xu).

Lemma xn_val : (φ xn) = Z.of_N n.
Proof. pose proof Hn as H. unfold repr, repr_uint in H. pose proof (to_Z_bounded xn). lia. Qed.

Lemma xn_bounds : (1 <= (φ xn) <= 1000000)%Z.
Proof. pose proof Hsize. rewrite xn_val. lia. Qed.

Lemma q_val : (φ q) = Z.of_nat (List.length is_union).
Proof. exact Lops. Qed.

Lemma q_bound : ((φ q) <= 1000000)%Z.
Proof. pose proof Hcount. unfold len in *. rewrite q_val. lia. Qed.

Lemma lenA : List.length elt_a = List.length is_union.
Proof. pose proof HA_length. unfold len in *. lia. Qed.

Lemma lenB : List.length elt_b = List.length is_union.
Proof. pose proof HB_length. unfold len in *. lia. Qed.



Lemma toN_lt_len : forall j, ((φ j) < (φ q))%Z -> (toN j < len is_union)%N.
Proof.
  intros j Hj. pose proof (to_Z_bounded j). rewrite q_val in Hj.
  unfold toN, len. lia.
Qed.

Lemma rangeA : forall j, ((φ j) < (φ q))%Z -> ((φ (operation_first xu.[j])) < (φ xn))%Z.
Proof.
  intros j Hj. pose proof (proj1 (Hendpoints (toN j) (toN_lt_len j Hj))) as H.
  rewrite getA in H by exact Hj. unfold toN in H. rewrite xn_val.
  pose proof (to_Z_bounded (operation_first xu.[j])). lia.
Qed.

Lemma rangeB : forall j, ((φ j) < (φ q))%Z -> ((φ (operation_second xu.[j])) < (φ xn))%Z.
Proof.
  intros j Hj. pose proof (proj2 (Hendpoints (toN j) (toN_lt_len j Hj))) as H.
  rewrite getB in H by exact Hj. unfold toN in H. rewrite xn_val.
  pose proof (to_Z_bounded (operation_second xu.[j])). lia.
Qed.

Lemma toN_succ : forall k, ((φ k) < (φ q))%Z -> toN (k + 1) = (toN k + 1)%N.
Proof.
  intros k Hk. pose proof q_bound. pose proof (to_Z_bounded k).
  assert (E : (φ (k + 1)) = ((φ k) + 1)%Z) by sia.
  unfold toN. rewrite E. lia.
Qed.

Lemma conn_mono : forall k a b, conn k a b -> forall k', (k <= k')%N -> conn k' a b.
Proof.
  intros k a b H. induction H as [a | m Hm Hum | a b _ IH | a b c _ IH1 _ IH2];
    intros k' Hk'.
  - apply column_conn_refl.
  - apply column_conn_union; [lia | exact Hum].
  - apply column_conn_sym. apply IH. exact Hk'.
  - apply (column_conn_trans _ _ _ _ a b c); [apply IH1 | apply IH2]; exact Hk'.
Qed.

(* The scan invariant after the first k operations. *)
Definition Inv (k : int) (p : array int) : Prop :=
  PArray.length p = xn /\
  (forall y, ((φ y) < (φ xn))%Z -> ((φ (p.[y])) < (φ xn))%Z) /\
  (forall m, ((φ m) < (φ k))%Z -> operation_kind xu.[m] = true -> sameroot p (operation_first xu.[m]) (operation_second xu.[m])) /\
  (forall x y, ((φ x) < (φ xn))%Z -> ((φ y) < (φ xn))%Z -> sameroot p x y ->
     conn (toN k) (toN x) (toN y)).

(* The answers of the first k operations. *)
Definition OutInv (k : int) (out : array bool) : Prop :=
  PArray.length out = q /\
  forall j, ((φ j) < (φ k))%Z -> operation_kind xu.[j] = false ->
    (out.[j] = true <->
     conn (toN j) (get_list_N elt_a (toN j)) (get_list_N elt_b (toN j))).

Lemma inv_transfer : forall k p p', wf_par p -> compat p p' ->
  PArray.length p' = PArray.length p -> Inv k p -> Inv k p'.
Proof.
  intros k p p' W C L (L0 & B & C1 & C2).
  split; [rewrite L; exact L0|]. split; [exact (compat_range p p' _ C B)|]. split.
  - intros m Hm Hum. apply (compat_sameroot p p' W C). apply C1; assumption.
  - intros x y Hx Hy S. apply C2; [exact Hx | exact Hy|].
    apply (compat_sameroot p p' W C). exact S.
Qed.

(* Two elements column_connected by the first k operations. *)
Definition Srel (p : array int) (a b : N) : Prop :=
  a = b \/ exists x y, ((φ x) < (φ xn))%Z /\ ((φ y) < (φ xn))%Z /\
                       toN x = a /\ toN y = b /\ sameroot p x y.

Lemma conn_to_S : forall k p, Inv k p -> ((φ k) <= (φ q))%Z ->
  forall a b, conn (toN k) a b -> Srel p a b.
Proof.
  intros k p (_ & _ & C1 & _) Hk a b Hc.
  induction Hc as [a | m Hm Hum | a b _ IH | a b c _ IH1 _ IH2].
  - left. reflexivity.
  - pose proof q_bound. pose proof (to_Z_bounded k).
    set (j := of_Z (Z.of_N m)).
    assert (Hj : (φ j) = Z.of_N m).
    { unfold j. rewrite of_Z_spec. apply Z.mod_small. unfold toN in Hm. lia. }
    assert (Hjq : ((φ j) < (φ q))%Z) by (unfold toN in Hm; lia).
    assert (Tj : toN j = m) by (unfold toN; rewrite Hj; lia).
    right. exists (operation_first xu.[j]), (operation_second xu.[j]).
    split; [exact (rangeA j Hjq)|]. split; [exact (rangeB j Hjq)|].
    split; [rewrite <- (getA j Hjq), Tj; reflexivity|].
    split; [rewrite <- (getB j Hjq), Tj; reflexivity|].
    apply C1; [unfold toN in Hm; lia|].
    rewrite <- (getU j Hjq), Tj. exact Hum.
  - destruct IH as [E | (x & y & Hx & Hy & Ex & Ey & S)].
    + left. symmetry. exact E.
    + right. exists y, x. repeat split; auto. apply sameroot_sym. exact S.
  - destruct IH1 as [E1 | (x1 & y1 & Hx1 & Hy1 & Ex1 & Ey1 & S1)];
    destruct IH2 as [E2 | (x2 & y2 & Hx2 & Hy2 & Ex2 & Ey2 & S2)].
    + left. rewrite E1. exact E2.
    + right. exists x2, y2. repeat split; auto. rewrite Ex2. symmetry. exact E1.
    + right. exists x1, y1. repeat split; auto. rewrite Ey1. exact E2.
    + right. exists x1, y2. repeat split; auto.
      assert (y1 = x2) by (apply toN_inj; rewrite Ey1, Ex2; reflexivity). subst x2.
      exact (sameroot_trans p _ _ _ S1 S2).
Qed.

Lemma query_correct : forall k p ra rb, Inv k p -> wf_par p -> ((φ k) < (φ q))%Z ->
  path p (operation_first xu.[k]) ra -> path p (operation_second xu.[k]) rb ->
  ((ra =? rb) = true <->
   conn (toN k) (get_list_N elt_a (toN k)) (get_list_N elt_b (toN k))).
Proof.
  intros k p ra rb I W Hk Pa Pb.
  rewrite (getA k Hk), (getB k Hk).
  pose proof (rangeA k Hk). pose proof (rangeB k Hk).
  split.
  - intros E. apply eqb_spec in E. subst rb.
    destruct I as (_ & _ & _ & C2). apply C2; auto. exists ra. auto.
  - intros Hc. apply eqb_spec.
    destruct (conn_to_S k p I ltac:(lia) _ _ Hc)
      as [E | (x & y & _ & _ & Ex & Ey & (r & P1 & P2))].
    + apply toN_inj in E. rewrite E in Pa. exact (path_det _ _ _ _ Pa Pb).
    + apply toN_inj in Ex. apply toN_inj in Ey. subst x y.
      rewrite (path_det _ _ _ _ Pa P1). exact (path_det _ _ _ _ P2 Pb).
Qed.

Lemma query_inv : forall k p, Inv k p -> ((φ k) < (φ q))%Z -> operation_kind xu.[k] = false ->
  Inv (k + 1) p.
Proof.
  intros k p (L & B & C1 & C2) Hk U.
  pose proof q_bound. pose proof (to_Z_bounded k).
  assert (E1 : (φ (k + 1)) = ((φ k) + 1)%Z) by sia.
  split; [exact L|]. split; [exact B|]. split.
  - intros m Hm Hum. destruct (Z.eq_dec (φ m) (φ k)) as [E | E].
    + assert (m = k) by (apply to_Z_inj; exact E). subst m. congruence.
    + apply C1; [lia | exact Hum].
  - intros x y Hx Hy S. rewrite (toN_succ k Hk).
    apply (conn_mono (toN k)); [apply C2; assumption | lia].
Qed.

Lemma union_inv_uv : forall k p ra rb u v, Inv k p -> wf_par p -> ((φ k) < (φ q))%Z ->
  operation_kind xu.[k] = true -> path p (operation_first xu.[k]) ra -> path p (operation_second xu.[k]) rb -> ra <> rb ->
  ((u = ra /\ v = rb) \/ (u = rb /\ v = ra)) ->
  Inv (k + 1) p.[u <- v].
Proof.
  intros k p ra rb u v I W Hk U Pa Pb Nab Huv.
  pose proof I as (L & B & C1 & C2).
  pose proof q_bound. pose proof (to_Z_bounded k).
  assert (E1 : (φ (k + 1)) = ((φ k) + 1)%Z) by sia.
  pose proof (rangeA k Hk) as RA. pose proof (rangeB k Hk) as RB.
  pose proof (path_range p _ B _ _ Pa RA) as Rra.
  pose proof (path_range p _ B _ _ Pb RB) as Rrb.
  pose proof (path_fix p _ _ Pa) as Fa. pose proof (path_fix p _ _ Pb) as Fb.
  assert (Fu : p.[u] = u /\ p.[v] = v /\ u <> v /\ ((φ u) < (φ xn))%Z /\ ((φ v) < (φ xn))%Z)
    by (destruct Huv as [[-> ->] | [-> ->]]; repeat split; auto).
  destruct Fu as (Fu & Fv & Nuv & Ru & Rv).
  assert (Hl : (u <? PArray.length p) = true) by (rewrite ltb_spec, L; exact Ru).
  assert (Sab : sameroot p.[u <- v] (operation_first xu.[k]) (operation_second xu.[k])).
  { assert (Sr : sameroot p.[u <- v] ra rb).
    { destruct Huv as [[-> ->] | [-> ->]].
      - exact (link_sameroot2 p ra rb Fu Fv Nuv Hl).
      - apply sameroot_sym. exact (link_sameroot2 p rb ra Fu Fv Nuv Hl). }
    apply (sameroot_trans _ _ ra).
    - apply link_sameroot1; auto. apply sameroot_root. exact Pa.
    - apply (sameroot_trans _ _ rb); [exact Sr|].
      apply sameroot_sym. apply link_sameroot1; auto. apply sameroot_root. exact Pb. }
  assert (Cab : conn (toN (k + 1)) (toN (operation_first xu.[k])) (toN (operation_second xu.[k]))).
  { rewrite <- (getA k Hk), <- (getB k Hk). apply column_conn_union.
    - rewrite (toN_succ k Hk). lia.
    - unfold union_op. rewrite (getU k Hk). exact U. }
  assert (Hxy : forall x y, ((φ x) < (φ xn))%Z -> ((φ y) < (φ xn))%Z ->
            sameroot p x ra -> sameroot p y rb -> conn (toN (k + 1)) (toN x) (toN y)).
  { intros x y Hx Hy Sx Sy.
    apply (column_conn_trans _ _ _ _ _ (toN (operation_first xu.[k]))).
    - apply (conn_mono (toN k)); [| rewrite (toN_succ k Hk); lia].
      apply C2; [exact Hx|exact RA|]. apply (sameroot_trans _ _ ra); [exact Sx|].
      apply sameroot_sym. apply sameroot_root. exact Pa.
    - apply (column_conn_trans _ _ _ _ _ (toN (operation_second xu.[k]))); [exact Cab|].
      apply (conn_mono (toN k)); [| rewrite (toN_succ k Hk); lia].
      apply C2; [exact RB|exact Hy|]. apply (sameroot_trans _ _ rb).
      + apply sameroot_root. exact Pb.
      + apply sameroot_sym. exact Sy. }
  split; [rewrite alength_set; exact L|]. split.
  - intros y Hy. destruct (get_set_cases p u y v) as [[_ G] | G]; rewrite G;
      [exact Rv | apply B; exact Hy].
  - split.
    + intros m Hm Hum. destruct (Z.eq_dec (φ m) (φ k)) as [E | E].
      * assert (m = k) by (apply to_Z_inj; exact E). subst m. exact Sab.
      * apply link_sameroot1; auto. apply C1; [lia | exact Hum].
    + intros x y Hx Hy S.
      destruct (link_sameroot3 p u v W Fu Fv Nuv Hl x y S)
        as [S0 | [[S1 S2] | [S1 S2]]].
      * rewrite (toN_succ k Hk). apply (conn_mono (toN k)); [apply C2; auto | lia].
      * destruct Huv as [[-> ->] | [-> ->]].
        -- apply Hxy; auto.
        -- apply column_conn_sym. apply Hxy; auto.
      * destruct Huv as [[-> ->] | [-> ->]].
        -- apply column_conn_sym. apply Hxy; auto.
        -- apply Hxy; auto.
Qed.

Lemma union_inv : forall k p rk ra rb, Inv k p -> wf_par p -> ((φ k) < (φ q))%Z ->
  operation_kind xu.[k] = true -> path p (operation_first xu.[k]) ra -> path p (operation_second xu.[k]) rb ->
  Inv (k + 1) (fst (link p rk ra rb)).
Proof.
  intros k p rk ra rb I W Hk U Pa Pb.
  destruct (link_cases p rk ra rb) as [[E ->] | [Ne [-> | ->]]].
  - subst rb. pose proof I as (L & B & C1 & C2).
    pose proof q_bound. pose proof (to_Z_bounded k).
    assert (E1 : (φ (k + 1)) = ((φ k) + 1)%Z) by sia.
    split; [exact L|]. split; [exact B|]. split.
    + intros m Hm Hum. destruct (Z.eq_dec (φ m) (φ k)) as [E | E].
      * assert (m = k) by (apply to_Z_inj; exact E). subst m. exists ra. auto.
      * apply C1; [lia | exact Hum].
    + intros x y Hx Hy S. rewrite (toN_succ k Hk).
      apply (conn_mono (toN k)); [apply C2; assumption | lia].
  - apply (union_inv_uv k p ra rb); auto.
  - apply (union_inv_uv k p ra rb); auto.
Qed.

Lemma scan_spec : forall z k p rk out W H,
  gap q k = z -> ((φ k) <= (φ q))%Z -> Inv k p -> OutInv k out ->
  OutInv q (scan xu q k p rk out W H).
Proof.
  intros z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros k p rk out W H Hz Hk I O.
  rewrite scan_eq. destruct (bdec (k <? q)) as [Hkq | Hkq].
  - pose proof Hkq as Hkq'. rewrite ltb_spec in Hkq'.
    pose proof q_bound. pose proof (to_Z_bounded k).
    assert (E1 : (φ (k + 1)) = ((φ k) + 1)%Z) by sia.
    cbv zeta.
    destruct (find_spec p (operation_first xu.[k]) (W (operation_first xu.[k]))) as (Pa & Ca & La).
    set (fa := find p (operation_first xu.[k]) (W (operation_first xu.[k]))) in *.
    set (Wa := find_wf p (operation_first xu.[k]) (W (operation_first xu.[k])) W) in *.
    pose proof (inv_transfer k p (snd fa) W Ca La I) as I1.
    destruct (find_spec (snd fa) (operation_second xu.[k]) (Wa (operation_second xu.[k]))) as (Pb & Cb & Lb).
    set (fb := find (snd fa) (operation_second xu.[k]) (Wa (operation_second xu.[k]))) in *.
    set (Wb := find_wf (snd fa) (operation_second xu.[k]) (Wa (operation_second xu.[k])) Wa) in *.
    pose proof (inv_transfer k (snd fa) (snd fb) Wa Cb Lb I1) as I2.
    pose proof (compat_path _ _ Cb _ _ (compat_path _ _ Ca _ _ Pa)) as Pa2.
    pose proof (compat_path _ _ Cb _ _ Pb) as Pb2.
    destruct O as [Lo O].
    destruct (operation_kind xu.[k]) eqn:U.
    + eapply IH; [ | reflexivity | lia | | ].
      * rewrite <- Hz. apply dec_step. exact Hkq.
      * apply union_inv; assumption.
      * split; [exact Lo|]. intros j Hj Uj.
        destruct (Z.eq_dec (φ j) (φ k)) as [E | E].
        -- assert (j = k) by (apply to_Z_inj; exact E). subst j. congruence.
        -- apply O; [lia | exact Uj].
    + eapply IH; [ | reflexivity | lia | | ].
      * rewrite <- Hz. apply dec_step. exact Hkq.
      * apply query_inv; assumption.
      * split; [rewrite blength_set; exact Lo|]. intros j Hj Uj.
        destruct (Z.eq_dec (φ j) (φ k)) as [E | E].
        -- assert (j = k) by (apply to_Z_inj; exact E). subst j.
           rewrite bget_set_same by (rewrite Lo; exact Hkq).
           exact (query_correct k (snd fb) (fst fa) (fst fb) I2 Wb Hkq' Pa2 Pb2).
        -- rewrite bget_set_other by (intro F; apply E; rewrite F; reflexivity).
           apply O; [lia | exact Uj].
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hkq.
    assert (k = q) by (apply to_Z_inj; lia). subst k. exact O.
Qed.

Lemma init_inv : Inv 0 (init_par xn).
Proof.
  pose proof xn_bounds as Bn.
  assert (Lm : PArray.length (PArray.make xn 0) = xn).
  { rewrite alength_make.
    replace (xn <=? PArray.max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec, max_length_val. lia. }
  destruct (init_spec xn ltac:(lia) _ 0 (PArray.make xn 0)
              (Zwf_well_founded 0 (gap xn 0)) eq_refl Lm
              ltac:(change (φ 0) with 0%Z; lia)
              ltac:(intros y Hy; change (φ 0) with 0%Z in Hy;
                    pose proof (to_Z_bounded y); lia))
    as [L P].
  unfold init_par. split; [exact L|]. split.
  - intros y Hy. rewrite (P y Hy). exact Hy.
  - split.
    + intros m Hm. change (φ 0) with 0%Z in Hm. pose proof (to_Z_bounded m). lia.
    + intros x y Hx Hy (r & P1 & P2).
      rewrite (path_of_root _ x r (P x Hx) P1) in P2.
      rewrite <- (path_of_root _ y x (P y Hy) P2). apply column_conn_refl.
Qed.

Lemma run_ops_raw_main : exists out : list bool,
  repr (run_ops_raw xn xu) out /\ raw_spec n is_union elt_a elt_b out.
Proof.
  unfold run_ops_raw. cbv zeta.
  pose proof q_bound as Bq.
  assert (O0 : OutInv 0 (PArray.make q false)).
  { split.
    - rewrite blength_make.
      replace (q <=? PArray.max_length) with true; [reflexivity|].
      symmetry. rewrite leb_spec, max_length_val. lia.
    - intros j Hj. change (φ 0) with 0%Z in Hj. pose proof (to_Z_bounded j). lia. }
  pose proof (scan_spec _ 0 (init_par xn) (PArray.make xn 0) (PArray.make q false)
                (init_wf xn) (Zwf_well_founded 0 (gap q 0)) eq_refl
                ltac:(change (φ 0) with 0%Z; pose proof (to_Z_bounded q); lia)
                init_inv O0) as [Lr Or].
  set (r := scan xu q 0 (init_par xn) (PArray.make xn 0) (PArray.make q false)
                (init_wf xn) (Zwf_well_founded 0 (gap q 0))) in *.
  exists (map (fun i => r.[of_nat i]) (seq 0 (List.length is_union))).
  assert (Hnth : forall i, (i < List.length is_union)%nat ->
            nth_error (map (fun i => r.[of_nat i]) (seq 0 (List.length is_union))) i
            = Some (r.[of_nat i])).
  { intros i Hi. rewrite nth_error_map, nth_error_seq.
    destruct (Nat.ltb_spec i (List.length is_union)); [reflexivity | lia]. }
  split.
  - split.
    + rewrite length_map, length_seq.
      exact (eq_trans (eq_sym q_val) (f_equal to_Z (eq_sym Lr))).
    + intros i Hi. rewrite length_map, length_seq in Hi.
      exists (r.[of_nat i]). split; [exact (Hnth i Hi) | reflexivity].
  - split.
    + unfold len. rewrite length_map, length_seq. reflexivity.
    + intros k Hk Hq. unfold len in Hk.
      set (j := of_nat (N.to_nat k)).
      assert (Hj : (φ j) = Z.of_N k).
      { unfold j. rewrite of_Z_spec. rewrite N_nat_Z. apply Z.mod_small. pose proof q_val. lia. }
      assert (Hjq : ((φ j) < (φ q))%Z) by (rewrite q_val; lia).
      assert (Tj : toN j = k) by (unfold toN; rewrite Hj; lia).
       unfold raw_answers_query, get_list_bool at 1.
      erewrite nth_error_nth; [| apply Hnth; lia].
      fold j. rewrite <- Tj.
      assert (Uj : operation_kind xu.[j] = false) by (rewrite <- (getU j Hjq), Tj; exact Hq).
      exact (Or j Hjq Uj).
Qed.

End Correct.



(* ------------------------------------------------------------------ *)
(* The spec's items, at top level                                      *)
(* ------------------------------------------------------------------ *)

(* Prefix counts are proof-only: no lists or unary counters are extracted. *)
Definition prefix_queries (ops : list bool) (k : nat) : nat :=
  List.length (filter negb (firstn k ops)).

Lemma prefix_queries_bound : forall ops k, (prefix_queries ops k <= k)%nat.
Proof.
  induction ops as [|b ops IH]; intros [|k]; unfold prefix_queries in *; simpl; try lia.
  specialize (IH k). destruct b; simpl in *; lia.
Qed.

Lemma prefix_queries_step : forall ops k, (k < List.length ops)%nat ->
  prefix_queries ops (S k) =
    if nth k ops false then prefix_queries ops k else S (prefix_queries ops k).
Proof.
  induction ops as [|b ops IH]; intros [|k] H; simpl in H; try lia.
  - unfold prefix_queries. simpl. destruct b; reflexivity.
  - unfold prefix_queries in *. simpl. specialize (IH k ltac:(lia)).
    destruct b; simpl in *; rewrite IH; destruct (nth k ops false); reflexivity.
Qed.

Lemma prefix_queries_mono : forall ops i j,
  (i <= j)%nat -> (prefix_queries ops i <= prefix_queries ops j)%nat.
Proof.
  induction ops as [|b ops IH]; intros [|i] [|j] H;
    unfold prefix_queries in *; simpl in *; try lia.
  specialize (IH i j ltac:(lia)). destruct b; simpl in *; lia.
Qed.

Section CompactCorrect.
Variables (ops : list bool) (xu : operation_array).
Hypothesis Lops : φ (PArray.length xu) = Z.of_nat (List.length ops).
Hypothesis Uops : forall k, (φ k < φ (PArray.length xu))%Z ->
  nth (Z.to_nat (φ k)) ops false = operation_kind xu.[k].
Hypothesis Bq : ((φ (PArray.length xu)) <= 1000000)%Z.
Local Notation q := (PArray.length xu).
Local Notation total := (List.length (filter negb ops)).
Local Notation pref k := (prefix_queries ops (Z.to_nat (φ k))).

Lemma compact_q_val : (φ q) = Z.of_nat (List.length ops).
Proof. exact Lops. Qed.

Lemma compact_get : forall k, ((φ k) < (φ q))%Z ->
  nth (Z.to_nat (φ k)) ops false = operation_kind xu.[k].
Proof. exact Uops. Qed.

Lemma compact_next : forall k, ((φ k) < (φ q))%Z ->
  pref (k + 1) = if operation_kind xu.[k] then pref k else S (pref k).
Proof.
  intros k Hk. pose proof (to_Z_bounded k).
  assert (E : (φ (k + 1)) = ((φ k) + 1)%Z) by sia.
  rewrite E, Z2Nat.inj_add by lia. change (Z.to_nat 1) with 1%nat.
  rewrite Nat.add_1_r, prefix_queries_step.
  - rewrite compact_get by exact Hk. reflexivity.
  - rewrite compact_q_val in Hk. lia.
Qed.

Lemma compact_total : pref q = total.
Proof. rewrite compact_q_val, Nat2Z.id. unfold prefix_queries. rewrite firstn_all. reflexivity. Qed.

Lemma compact_prefix_bound : forall k, ((φ k) <= (φ q))%Z ->
  (Z.of_nat (pref k) <= (φ k))%Z.
Proof. intros k H. pose proof (prefix_queries_bound ops (Z.to_nat (φ k))). pose proof (to_Z_bounded k). lia. Qed.

Lemma count_queries_spec : forall z k c H,
  gap q k = z -> ((φ k) <= (φ q))%Z ->
  (φ c) = Z.of_nat (pref k) ->
  (φ (count_queries xu q k c H)) = Z.of_nat total.
Proof.
  intros z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros k c H Hz Hk Hc. rewrite count_queries_eq.
  destruct (bdec (k <? q)) as [Hlt|Hlt].
  - pose proof Hlt as L. rewrite ltb_spec in L.
    pose proof (compact_prefix_bound k Hk) as C.
    pose proof (to_Z_bounded k).
    assert (E : (φ (k + 1)) = ((φ k) + 1)%Z) by sia.
    eapply IH; [rewrite <- Hz; apply dec_step; exact Hlt|reflexivity|lia|].
    rewrite compact_next by exact L. destruct (operation_kind xu.[k]); [exact Hc|].
    assert (Ec : (φ (c + 1)) = ((φ c) + 1)%Z) by sia.
    rewrite Ec, Nat2Z.inj_succ. lia.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hlt.
    assert (k = q) by (apply to_Z_inj; lia). subst k.
    rewrite compact_total in Hc. exact Hc.
Qed.

Definition query_slot (k : int) : int := of_Z (Z.of_nat (pref k)).

Lemma query_slot_val : forall k, ((φ k) <= (φ q))%Z ->
  (φ (query_slot k)) = Z.of_nat (pref k).
Proof.
  intros k Hk. unfold query_slot. rewrite of_Z_spec. apply Z.mod_small.
  pose proof (compact_prefix_bound k Hk). split; [lia|].
  change wB with 9223372036854775808%Z. lia.
Qed.

Definition Packed (raw : array bool) (k : int) (out : array bool) : Prop :=
  (φ (PArray.length out)) = Z.of_nat total /\
  forall j, ((φ j) < (φ k))%Z -> operation_kind xu.[j] = false ->
    out.[query_slot j] = raw.[j].

Lemma pack_queries_spec : forall raw z k c out H,
  gap q k = z -> ((φ k) <= (φ q))%Z ->
  (φ c) = Z.of_nat (pref k) -> Packed raw k out ->
  Packed raw q (pack_queries xu raw q k c out H).
Proof.
  intros raw z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros k c out H Hz Hk Hc [Lout O]. rewrite pack_queries_eq.
  destruct (bdec (k <? q)) as [Hlt|Hlt].
  - pose proof Hlt as L. rewrite ltb_spec in L.
    pose proof (compact_prefix_bound k Hk) as C.
    pose proof (to_Z_bounded k).
    assert (E : (φ (k + 1)) = ((φ k) + 1)%Z) by sia.
    pose proof (compact_next k L) as Next.
    destruct (operation_kind xu.[k]) eqn:U.
    + eapply IH; [rewrite <- Hz; apply dec_step; exact Hlt|reflexivity|lia|rewrite Next; exact Hc|].
      split; [exact Lout|]. intros j Hj Uj.
      destruct (Z.eq_dec (φ j) (φ k)) as [Ej|Ej].
      * assert (j = k) by (apply to_Z_inj; exact Ej). subst j. congruence.
      * apply O; [lia|exact Uj].
    + assert (Ec : (φ (c + 1)) = ((φ c) + 1)%Z) by sia.
      eapply IH; [rewrite <- Hz; apply dec_step; exact Hlt|reflexivity|lia|rewrite Next, Ec, Nat2Z.inj_succ; lia|].
      split; [rewrite blength_set; exact Lout|]. intros j Hj Uj.
      destruct (Z.eq_dec (φ j) (φ k)) as [Ej|Ej].
      * assert (j = k) by (apply to_Z_inj; exact Ej). subst j.
        assert (Slot : query_slot k = c) by (apply to_Z_inj; rewrite query_slot_val by exact Hk; lia).
        rewrite Slot. apply bget_set_same. rewrite ltb_spec, Lout.
        pose proof (prefix_queries_mono ops (Z.to_nat (φ (k + 1))) (Z.to_nat (φ q)) ltac:(lia)) as M.
        rewrite compact_total, Next in M. lia.
      * assert (Jk : ((φ j) < (φ k))%Z) by lia.
        rewrite bget_set_other; [apply O; assumption|].
        intro Eq. apply (f_equal to_Z) in Eq.
        rewrite query_slot_val in Eq by lia.
        pose proof (compact_next j ltac:(lia)) as Jnext. rewrite Uj in Jnext.
        assert (Ejnext : (φ (j + 1)) = ((φ j) + 1)%Z) by sia.
        pose proof (prefix_queries_mono ops (Z.to_nat (φ (j + 1))) (Z.to_nat (φ k)) ltac:(lia)) as M.
        rewrite Jnext in M. lia.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hlt.
    assert (k = q) by (apply to_Z_inj; lia). subst k. split; assumption.
Qed.

Lemma compact_queries_spec : forall raw,
  Packed raw q (compact_queries xu raw).
Proof.
  intros raw. unfold compact_queries.
  pose proof (to_Z_bounded q).
  pose proof (count_queries_spec _ 0 0 (Zwf_well_founded 0 (gap q 0)) eq_refl
    ltac:(change (φ 0) with 0%Z; lia) eq_refl) as Count.
  eapply pack_queries_spec; [reflexivity|change (φ 0) with 0%Z; lia|reflexivity|].
  split.
  - rewrite blength_make.
    replace (count_queries xu q 0 0 (Zwf_well_founded 0 (gap q 0)) <=? PArray.max_length) with true.
    + exact Count.
    + symmetry. rewrite leb_spec, max_length_val, Count.
      pose proof (compact_prefix_bound q ltac:(lia)) as Bound. rewrite compact_total in Bound. lia.
  - intros j Hj. change (φ 0) with 0%Z in Hj. pose proof (to_Z_bounded j). lia.
Qed.
End CompactCorrect.

Lemma bool_repr_nth : forall (a : array bool) (l : list bool) i,
  repr a l -> (i < List.length l)%nat -> a.[of_nat i] = nth i l false.
Proof.
  intros a l i [_ Cells] Hi.
  destruct (Cells i Hi) as (v & Hv & Hr).
  unfold repr, repr_bool in Hr.
  erewrite nth_error_nth; [exact Hr|exact Hv].
Qed.

Lemma operation_field {A B} `{RAB : Repr A B} (xu : operation_array) (rows : list (operation N))
    (p : operation uint -> A) (f : operation N -> B) (d : B) :
  repr xu rows -> (forall c r, repr c r -> repr (p c) (f r)) ->
  forall k : int, (φ k < φ (PArray.length xu))%Z ->
  repr (p xu.[k]) (nth (Z.to_nat (φ k)) (map f rows) d).
Proof.
  intros [L H] F k K. pose proof (to_Z_bounded k) as W.
  assert (I : (Z.to_nat (φ k) < List.length rows)%nat)
    by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by exact (proj1 W);
        exact (eq_ind_r (fun z => (φ k < z)%Z) K L)).
  destruct (H _ I) as (r & E & R).
  rewrite Z2Nat.id, of_to_Z in R by lia.
  pose proof (eq_trans (nth_error_map f _ rows) (f_equal (option_map f) E)) as G.
  rewrite (nth_error_nth _ _ d G). exact (F _ _ R).
Qed.

Lemma operation_fields ops k u a b : nth_error ops (N.to_nat k) = Some (operation_of_bool u a b) ->
  get_list_bool (op_kinds ops) k = u /\ get_list_N (op_first ops) k = a /\ get_list_N (op_second ops) k = b.
Proof.
  intros E. unfold get_list_bool, get_list_N, op_kinds, op_first, op_second.
  destruct u; split; [|split| |split]; eapply nth_error_nth; rewrite nth_error_map, E; reflexivity.
Qed.

Lemma operation_bounds n ops : valid_input n ops ->
  forall k, (k < len (op_kinds ops))%N ->
    (get_list_N (op_first ops) k < n /\ get_list_N (op_second ops) k < n)%N.
Proof.
  intros [_ _ HR] k Hk. unfold len, op_kinds in Hk. rewrite length_map in Hk.
  destruct (nth_error ops (N.to_nat k)) as [[a b|a b]|] eqn:E.
  - destruct (operation_fields ops k true a b E) as (_ & -> & ->).
    rewrite Forall_forall in HR. exact (HR _ (nth_error_In _ _ E)).
  - destruct (operation_fields ops k false a b E) as (_ & -> & ->).
    rewrite Forall_forall in HR. exact (HR _ (nth_error_In _ _ E)).
  - exfalso. apply nth_error_None in E. apply (proj2 (Nat.nlt_ge _ _) E).
    apply Nat2Z.inj_lt. rewrite <- !nat_N_Z, N2Nat.id.
    exact (proj1 (N2Z.inj_lt _ _) Hk).
Qed.

Lemma connectivity_fields ops k a b : (k <= len ops)%N ->
  column_connected (op_kinds ops) (op_first ops) (op_second ops) k a b <-> connected ops (N.to_nat k) a b.
Proof.
  intros K. split.
  - intro H. induction H.
    + apply conn_refl.
    + unfold len in K. destruct (nth_error ops (N.to_nat m)) as [[a b|a b]|] eqn:E.
      * destruct (operation_fields ops m true a b E) as (U & -> & ->).
        eapply conn_union; [|exact E]. lia.
      * destruct (operation_fields ops m false a b E) as (U & _).
        unfold union_op in H0. rewrite U in H0. discriminate.
      * exfalso. apply nth_error_None in E. lia.
    + now apply conn_sym.
    + eapply conn_trans; eassumption.
  - intro H. induction H.
    + apply column_conn_refl.
    + assert (E : nth_error ops (N.to_nat (N.of_nat j)) = Some (Union a b)) by now rewrite Nat2N.id.
      destruct (operation_fields ops (N.of_nat j) true a b E) as (U & A & B).
      rewrite <- A, <- B. apply column_conn_union; [lia|exact U].
    + now apply column_conn_sym.
    + eapply column_conn_trans; eassumption.
Qed.

Lemma query_fields ops : List.length (filter negb (op_kinds ops)) = List.length (filter is_query ops).
Proof. unfold op_kinds. induction ops as [|[a b|a b] xs IH]; simpl; now rewrite ?IH.
Qed.

Theorem run_ops_impl_correct :
  forall (n : N) (rows : list (operation N)) (xn : uint) (xu : operation_array),
  valid_input n rows -> repr xn n -> repr xu rows ->
  exists out : list bool, repr (run_ops_impl xn xu) out /\ run_ops_spec n rows out.
Proof.
  intros n rows xn xu Hv Hn Hr. pose proof (operation_bounds n rows Hv) as Bounds.
  destruct Hv as [Hsize Hcount0 _]. unfold run_ops_spec, Prelude.query_index.
  set (ops := op_kinds rows) in *. set (elt_a := op_first rows) in *. set (elt_b := op_second rows) in *.
  assert (Hcount : (len ops <= 10 ^ 6)%N) by (unfold len, ops, op_kinds; now rewrite length_map).
  assert (L_a : len elt_a = len ops) by (unfold len, elt_a, ops, op_first, op_kinds; now rewrite !length_map).
  assert (L_b : len elt_b = len ops) by (unfold len, elt_b, ops, op_second, op_kinds; now rewrite !length_map).
  assert (Qval : φ (PArray.length xu) = Z.of_nat (List.length ops))
    by (unfold ops, op_kinds; rewrite length_map; symmetry; exact (proj1 Hr)).
  pose proof (operation_field xu rows operation_kind operation_kind false Hr
    ltac:(intros [a b|a b] [c d|c d] R; cbn in R |- *; try contradiction; reflexivity)) as U.
  pose proof (operation_field xu rows operation_first operation_first 0%N Hr
    ltac:(intros [a b|a b] [c d|c d] R; cbn in R |- *; try contradiction; exact (proj1 R))) as A.
  pose proof (operation_field xu rows operation_second operation_second 0%N Hr
    ltac:(intros [a b|a b] [c d|c d] R; cbn in R |- *; try contradiction; exact (proj2 R))) as B.
  fold (op_kinds rows) in U. fold (op_first rows) in A. fold (op_second rows) in B.
  fold ops in U. fold elt_a in A. fold elt_b in B.
  assert (Uops : forall k, (φ k < φ (PArray.length xu))%Z ->
    nth (Z.to_nat (φ k)) ops false = operation_kind xu.[k]) by (intros k K; symmetry; exact (U k K)).
  assert (GU : forall k, (φ k < φ (PArray.length xu))%Z -> get_list_bool ops (toN k) = operation_kind xu.[k])
    by (intros k K; unfold get_list_bool, toN; rewrite Z_N_nat; exact (Uops k K)).
  assert (GA : forall k, (φ k < φ (PArray.length xu))%Z -> get_list_N elt_a (toN k) = toN (operation_first xu.[k]))
    by (intros k K; unfold get_list_N, toN; rewrite Z_N_nat; symmetry; exact (A k K)).
  assert (GB : forall k, (φ k < φ (PArray.length xu))%Z -> get_list_N elt_b (toN k) = toN (operation_second xu.[k]))
    by (intros k K; unfold get_list_N, toN; rewrite Z_N_nat; symmetry; exact (B k K)).
  destruct (run_ops_raw_main n ops elt_a elt_b xn xu Hsize Hcount L_a L_b Bounds Hn Qval GU GA GB)
    as (raw & Hraw & RawLen & RawAnswers).
  assert (Qbound : ((φ (PArray.length xu)) <= 1000000)%Z).
  { pose proof Hcount. unfold len in H. rewrite Qval. lia. }
  pose proof (compact_queries_spec ops xu Qval Uops Qbound (run_ops_raw xn xu)) as [Lr Pr].
  set (r := compact_queries xu (run_ops_raw xn xu)) in *.
  set (total := List.length (filter negb ops)) in *.
  exists (map (fun i => r.[of_nat i]) (seq 0 total)).
  assert (Hnth : forall i, (i < total)%nat ->
    nth_error (map (fun i => r.[of_nat i]) (seq 0 total)) i = Some (r.[of_nat i])).
  { intros i Hi. rewrite nth_error_map, nth_error_seq.
    destruct (Nat.ltb_spec i total); [reflexivity|lia]. }
  split.
  - change (repr r (map (fun i => r.[of_nat i]) (seq 0 total))). split.
    + rewrite length_map, length_seq. symmetry. exact Lr.
    + intros i Hi. rewrite length_map, length_seq in Hi.
      exists (r.[of_nat i]). split; [apply Hnth; exact Hi|reflexivity].
  - split.
    + rewrite length_map, length_seq. apply query_fields.
    + intros i a b E.
      set (k := N.of_nat i).
      assert (K : N.to_nat k = i) by (unfold k; apply Nat2N.id).
      assert (E' : nth_error rows (N.to_nat k) = Some (Query a b)) by now rewrite K.
      destruct (operation_fields rows k false a b E') as (Hquery & Ea & Eb).
      assert (Ib : (i < List.length rows)%nat).
      { apply nth_error_Some. intro F. discriminate (eq_trans (eq_sym E) F). }
      assert (C' : (k < len rows)%N).
      { unfold k, len. apply (proj2 (N2Z.inj_lt _ _)). rewrite !nat_N_Z.
        now apply Nat2Z.inj_lt. }
      assert (Hk : (k < len ops)%N) by (unfold len, ops, op_kinds; rewrite length_map; exact C').
      assert (C : (k <= len rows)%N) by (apply N.lt_le_incl; exact C').
      rewrite <- K, <- (connectivity_fields rows k a b C), <- Ea, <- Eb.
      assert (I : List.length (filter is_query (firstn (N.to_nat k) rows)) = prefix_queries ops (N.to_nat k)).
      { unfold prefix_queries, ops, op_kinds. rewrite firstn_map. symmetry. apply query_fields. }
      rewrite I. fold ops elt_a elt_b in Hquery, Ea, Eb |- *.
      set (i' := N.to_nat k).
      assert (Hi : (i' < List.length ops)%nat) by (unfold i', ops, op_kinds; rewrite K, length_map; exact Ib).
      assert (Ui : nth i' ops false = false) by exact Hquery.
      assert (Pi : (prefix_queries ops i' < total)%nat).
      { pose proof (prefix_queries_step ops i' Hi) as Step. rewrite Ui in Step.
        pose proof (prefix_queries_mono ops (S i') (List.length ops) ltac:(lia)) as Mono.
        unfold prefix_queries at 2 in Mono. rewrite firstn_all in Mono. fold total in Mono. lia. }
      set (j := of_nat i').
      assert (Jval : (φ j) = Z.of_nat i').
      { unfold j. rewrite of_Z_spec. apply Z.mod_small.
        change wB with 9223372036854775808%Z. rewrite Qval in Qbound. lia. }
      assert (Jq : ((φ j) < (φ (PArray.length xu)))%Z) by (rewrite Jval, Qval; lia).
      assert (Jnat : Z.to_nat (φ j) = i') by (rewrite Jval, Nat2Z.id; reflexivity).
      assert (Uj : operation_kind xu.[j] = false).
      { rewrite <- (Uops j Jq), Jval, Nat2Z.id. exact Ui. }
      erewrite nth_error_nth; [|apply Hnth; exact Pi].
      replace (of_nat (prefix_queries ops i')) with (query_slot ops j)
        by (unfold query_slot; rewrite Jnat; reflexivity).
      rewrite (Pr j Jq Uj) at 1.
      unfold j.
      rewrite (bool_repr_nth (run_ops_raw xn xu) raw i' Hraw) at 1.
      * specialize (RawAnswers k Hk Hquery).
        unfold answers_query, get_list_bool, query_index, query_count, len in RawAnswers.
        exact RawAnswers.
      * unfold len in RawLen. lia.
Qed.

Definition run_ops : uint -> operation_array -> array bool := run_ops_impl.
Definition run_ops_correct := run_ops_impl_correct.
