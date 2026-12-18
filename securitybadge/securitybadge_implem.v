(* Implementation of securitybadge (securitybadge.spec): DFS repeated over
   the elementary badge intervals.

   Code.  The boundaries 1, b+1, x_i, y_i+1 (2L+2 values) are sorted once by
   a bottom-up merge sort (two flat buffers in turn); on each interval
   [S[j-1], S[j]) with S[j-1] < S[j] the set of open locks is constant, so
   one search from s with badge S[j-1] decides the whole interval, whose
   length is added when d is reached.  The adjacency is CSR-style: lock i
   is keyed (a_i << 13) + i, the keys sorted by the same merge sort, and
   st[u] is the first position of room u's keys (one downward pass).  The
   search is an iterative DFS with an explicit stack in a flat array and a
   visited table stamped with the interval index (no clearing between
   searches).  Every array is threaded linearly; no nat, no Z, no list in
   the code.

   Termination: erased [Acc (Zwf 0) _] on a Z measure everywhere; the DFS
   measure is 2 * (unstamped cells) + stack height, the count of unstamped
   cells being a Prop-side function ([unm]).  See README.md. *)

From Securitybadge.spec Require Import Prelude.
From StdGalilei Require Import repr.
From Stdlib Require Import ZArith NArith List Uint63 PArray ZifyUint63 Lia Zwf
  Relations.
From KattisLib Require Import Cost.
Import ListNotations.

Open Scope uint63_scope.
Open Scope array_scope.
Open Scope bool_scope.

Local Open Scope N_scope.
(** The entry at zero-based index [i] in [l], or zero beyond the end. *)
Definition list_get (l : list N) (i : N) : N :=
  nth (N.to_nat i) l 0.

(** A directed lock from [room] to [room'] permits [badge]. *)
Definition column_step
    (lock_sources lock_targets lowest_badges highest_badges
      : list N)
    (badge room room' : N) : Prop :=
  exists i, i < len lock_sources /\ list_get lock_sources i =
    room /\
            list_get lock_targets i = room' /\
            list_get lowest_badges i <= badge <= list_get
            highest_badges i.

(** [badge] permits a walk of zero or more locks from [room] to [room']. *)
Definition column_walks
    (lock_sources lock_targets lowest_badges highest_badges
      : list N)
    (badge room room' : N) : Prop :=
  clos_refl_trans N
    (column_step lock_sources lock_targets lowest_badges
      highest_badges badge)
    room room'.

(** [badge] is in the allowed range from one through [badge_count] and permits a
    walk from [start] to [destination]. *)
Definition column_good (badge_count start destination : N)
    (lock_sources lock_targets lowest_badges highest_badges
      : list N )
    (badge : N) : Prop :=
  1 <= badge <= badge_count /\
  column_walks lock_sources lock_targets lowest_badges
    highest_badges badge
    start destination.

Definition lock_low (r : lock_record N) := lowest_badge r.
Definition lock_high (r : lock_record N) := highest_badge r.


Local Close Scope N_scope.


Unset Lia Cache.

Ltac sia := zify; Z.to_euclidean_division_equations; lia.

(* ------------------------------------------------------------------ *)
(* PArray plumbing at array int                                        *)
(* ------------------------------------------------------------------ *)

Lemma alength_set : forall (t : array int) (i : int) (b : int),
  PArray.length t.[i <- b] = PArray.length t.
Proof. intros t i b. exact (length_set int t i b). Qed.

Lemma aget_set_same : forall (t : array int) (i : int) (b : int),
  (i <? PArray.length t) = true -> t.[i <- b].[i] = b.
Proof. intros t i b H. exact (get_set_same int t i b H). Qed.

Lemma aget_set_other : forall (t : array int) (i j : int) (b : int),
  i <> j -> t.[i <- b].[j] = t.[j].
Proof. intros t i j b H. exact (get_set_other int t i j b H). Qed.

Lemma aget_make : forall (n : int) (b i : int), (PArray.make n b).[i] = b.
Proof. intros n b i. exact (get_make int b n i). Qed.

Lemma alength_make : forall (n : int) (b : int),
  PArray.length (PArray.make n b)
  = if n <=? PArray.max_length then n else PArray.max_length.
Proof. intros n b. exact (length_make int n b). Qed.

Lemma alength_bound : forall (t : array int), ((φ (PArray.length t)) <= 4194303)%Z.
Proof.
  intros t. pose proof (leb_length int t) as H.
  rewrite leb_spec in H. exact H.
Qed.

(* ------------------------------------------------------------------ *)
(* The termination device                                              *)
(* ------------------------------------------------------------------ *)

Definition bdec (b : bool) : {b = true} + {b = false} :=
  match b as b0 return {b0 = true} + {b0 = false} with
  | true => left eq_refl
  | false => right eq_refl
  end.
Elpi complexity sumbool.
Elpi complexity bdec.
Arguments bdec_cost : simpl never.
Elpi complexity andb.
Arguments andb_cost : simpl never.
Elpi complexity negb.
Arguments negb_cost : simpl never.
Elpi complexity fst.

Elpi complexity snd.


Definition gap (m j : int) : Z := ((φ m) - (φ j))%Z.

Lemma dec_step : forall m i : int,
  (i <? m) = true -> Zwf 0 (gap m (i + 1)) (gap m i).
Proof.
  intros m i H. rewrite ltb_spec in H.
  assert (H1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
  unfold Zwf, gap. lia.
Qed.

Lemma dec_down : forall p : int,
  (0 <? p) = true -> Zwf 0 (φ (p - 1)) (φ p).
Proof. intros p H. rewrite ltb_spec in H. unfold Zwf. sia. Qed.

(* ------------------------------------------------------------------ *)
(* Bottom-up merge sort on a flat array, two buffers in turn            *)
(* ------------------------------------------------------------------ *)

Definition mgap (mid hi i j : int) : Z :=
  (Z.max 0 ((φ mid) - (φ i)) + Z.max 0 ((φ hi) - (φ j)))%Z.

Lemma mdec_i : forall mid hi i j : int,
  (i <? mid) = true -> Zwf 0 (mgap mid hi (i + 1) j) (mgap mid hi i j).
Proof. intros mid hi i j H. rewrite ltb_spec in H. unfold Zwf, mgap. sia. Qed.

Lemma mdec_j : forall mid hi i j : int,
  (j <? hi) = true -> Zwf 0 (mgap mid hi i (j + 1)) (mgap mid hi i j).
Proof. intros mid hi i j H. rewrite ltb_spec in H. unfold Zwf, mgap. sia. Qed.

(* src[i..mid) and src[j..hi) merged into dst[k..). *)
Fixpoint merge (src : array int) (mid hi i j k : int) (dst : array int)
    (H : Acc (Zwf 0) (mgap mid hi i j)) {struct H} : array int :=
  match bdec (i <? mid) with
  | left Hi =>
      match bdec (j <? hi) with
      | left Hj =>
          if src.[i] <=? src.[j]
          then merge src mid hi (i + 1) j (k + 1) dst.[k <- src.[i]]
                 (Acc_inv H (mdec_i mid hi i j Hi))
          else merge src mid hi i (j + 1) (k + 1) dst.[k <- src.[j]]
                 (Acc_inv H (mdec_j mid hi i j Hj))
      | right _ =>
          merge src mid hi (i + 1) j (k + 1) dst.[k <- src.[i]]
            (Acc_inv H (mdec_i mid hi i j Hi))
      end
  | right _ =>
      match bdec (j <? hi) with
      | left Hj =>
          merge src mid hi i (j + 1) (k + 1) dst.[k <- src.[j]]
            (Acc_inv H (mdec_j mid hi i j Hj))
      | right _ => dst
      end
  end.
Elpi complexity merge.
Arguments merge_cost : simpl never.

(* min(lo + w, m), without overflow when lo <= m *)
Definition mid_of (m w lo : int) : int := if w <? m - lo then lo + w else m.
Elpi complexity mid_of.
Arguments mid_of_cost : simpl never.

Lemma pdec : forall m w lo : int, (0 <? w) = true -> (lo <? m) = true ->
  Zwf 0 (gap m (mid_of m w (mid_of m w lo))) (gap m lo).
Proof.
  intros m w lo Hw Hl. rewrite ltb_spec in Hw, Hl. unfold Zwf, gap, mid_of.
  destruct (w <? m - lo) eqn:E1; rewrite ?ltb_spec in E1;
    [ | rewrite <- Bool.not_true_iff_false, ltb_spec in E1].
  - destruct (w <? m - (lo + w)) eqn:E2; rewrite ?ltb_spec in E2;
      [ | rewrite <- Bool.not_true_iff_false, ltb_spec in E2]; sia.
  - destruct (w <? m - m) eqn:E2; rewrite ?ltb_spec in E2;
      [ | rewrite <- Bool.not_true_iff_false, ltb_spec in E2]; sia.
Qed.

(* One pass: the runs of width w of src, merged pairwise into dst. *)
Fixpoint pass (src : array int) (m w lo : int) (dst : array int)
    (Hw : (0 <? w) = true) (H : Acc (Zwf 0) (gap m lo)) {struct H}
    : array int :=
  match bdec (lo <? m) with
  | left Hl =>
      let mid := mid_of m w lo in
      let hi := mid_of m w mid in
      pass src m w hi
        (merge src mid hi lo mid lo dst (Zwf_well_founded 0 (mgap mid hi lo mid)))
        Hw (Acc_inv H (pdec m w lo Hw Hl))
  | right _ => dst
  end.
Elpi complexity pass.
Arguments pass_cost : simpl never.

Lemma sdec : forall m w : int, (m <=? PArray.max_length) = true ->
  (0 <? w) = true -> (w <? m) = true -> Zwf 0 (gap m (w + w)) (gap m w).
Proof.
  intros m w Hm Hw Hl. rewrite leb_spec in Hm. rewrite ltb_spec in Hw, Hl.
  change (φ PArray.max_length) with 4194303%Z in Hm. unfold Zwf, gap. sia.
Qed.

Lemma spos : forall m w : int, (m <=? PArray.max_length) = true ->
  (0 <? w) = true -> (w <? m) = true -> (0 <? w + w) = true.
Proof.
  intros m w Hm Hw Hl. rewrite leb_spec in Hm. rewrite ltb_spec in Hw, Hl |- *.
  change (φ PArray.max_length) with 4194303%Z in Hm. sia.
Qed.

Fixpoint sort_loop (m w : int) (src dst : array int)
    (Hm : (m <=? PArray.max_length) = true) (Hw : (0 <? w) = true)
    (H : Acc (Zwf 0) (gap m w)) {struct H} : array int :=
  match bdec (w <? m) with
  | left Hl =>
      sort_loop m (w + w)
        (pass src m w 0 dst Hw (Zwf_well_founded 0 (gap m 0))) src
        Hm (spos m w Hm Hw Hl) (Acc_inv H (sdec m w Hm Hw Hl))
  | right _ => src
  end.
Elpi complexity sort_loop.
Arguments sort_loop_cost : simpl never.

Definition msort (a : array int) : array int :=
  sort_loop (PArray.length a) 1 a (PArray.make (PArray.length a) 0)
    (leb_length int a) eq_refl (Zwf_well_founded 0 (gap (PArray.length a) 1)).
Elpi complexity msort.
Arguments msort_cost : simpl never.

(* ------------------------------------------------------------------ *)
(* The adjacency: lock i keyed (a_i << 13) + i, the keys sorted, and    *)
(* st[u] the first position of room u's keys                           *)
(* ------------------------------------------------------------------ *)

Definition src_of (key : int) : int := key >> 13.
Elpi complexity src_of.
Arguments src_of_cost : simpl never.
Definition idx_of (key : int) : int := key - ((key >> 13) << 13).
Elpi complexity idx_of.
Arguments idx_of_cost : simpl never.

Definition lock_array := array (lock_record uint).
Elpi complexity lock_array.
#[local] Instance witness_lock_array : Witness lock_array lock_array_cost :=
  @witness_array (lock_record uint)
    (fun CM lock => lock_record_cost CM uint (int_cost CM) lock)
    witness_lock_record.
Definition source_at (a : lock_array) i : int := lock_source a.[i].
Definition target_at (a : lock_array) i : int := lock_target a.[i].
Definition low_at (a : lock_array) i : int := lowest_badge a.[i].
Definition high_at (a : lock_array) i : int := highest_badge a.[i].
Elpi complexity source_at.
Elpi complexity target_at.
Elpi complexity low_at.
Elpi complexity high_at.
Arguments source_at_cost : simpl never.
Arguments target_at_cost : simpl never.
Arguments low_at_cost : simpl never.
Arguments high_at_cost : simpl never.

Lemma lock_length_bound (a : lock_array) : (φ (PArray.length a) <= 4194303)%Z.
Proof. pose proof (leb_length (lock_record uint) a) as H. rewrite leb_spec in H. exact H. Qed.

Fixpoint keys_loop (xe : lock_array) (L i : int) (K : array int)
    (H : Acc (Zwf 0) (gap L i)) {struct H} : array int :=
  match bdec (i <? L) with
  | left Hi =>
      keys_loop xe L (i + 1) K.[i <- ((source_at xe (i)) << 13) + i]
        (Acc_inv H (dec_step L i Hi))
  | right _ => K
  end.
Elpi complexity keys_loop.
Arguments keys_loop_cost : simpl never.

Fixpoint st_loop (K : array int) (p : int) (st : array int)
    (H : Acc (Zwf 0) (φ p)) {struct H} : array int :=
  match bdec (0 <? p) with
  | left Hp =>
      st_loop K (p - 1) st.[src_of K.[p - 1] <- p - 1]
        (Acc_inv H (dec_down p Hp))
  | right _ => st
  end.
Elpi complexity st_loop.
Arguments st_loop_cost : simpl never.

(* ------------------------------------------------------------------ *)
(* The badge boundaries: 1, b + 1, and x_i, y_i + 1 for every lock      *)
(* ------------------------------------------------------------------ *)

Fixpoint bnd_loop (xe : lock_array) (L i : int) (B : array int)
    (H : Acc (Zwf 0) (gap L i)) {struct H} : array int :=
  match bdec (i <? L) with
  | left Hi =>
      bnd_loop xe L (i + 1)
        B.[i + i + 2 <- (low_at xe (i))].[i + i + 3 <- (high_at xe (i)) + 1]
        (Acc_inv H (dec_step L i Hi))
  | right _ => B
  end.
Elpi complexity bnd_loop.
Arguments bnd_loop_cost : simpl never.

(* ------------------------------------------------------------------ *)
(* The search: visited table stamped, explicit stack                   *)
(* ------------------------------------------------------------------ *)

(* Room u's keys from position p on: every open lock leading to an
   unvisited room pushes it. *)
Fixpoint scan (K : array int) (xe : lock_array) (L u k stamp p : int)
    (vis stk : array int) (sp : int)
    (H : Acc (Zwf 0) (gap L p)) {struct H} : array int * array int * int :=
  match bdec (p <? L) with
  | left Hp =>
      let key := K.[p] in
      if src_of key =? u then
        let i := idx_of key in
        let lock := xe.[i] in
        let v := lock_target lock in
        if (lowest_badge lock <=? k) && (k <=? highest_badge lock) && negb (vis.[v] =? stamp)
           && (v <? PArray.length vis)
        then scan K xe L u k stamp (p + 1) vis.[v <- stamp]
               stk.[sp <- v] (sp + 1) (Acc_inv H (dec_step L p Hp))
        else scan K xe L u k stamp (p + 1) vis stk sp
               (Acc_inv H (dec_step L p Hp))
      else (vis, stk, sp)
  | right _ => (vis, stk, sp)
  end.
Elpi complexity scan.
Arguments scan_cost : simpl never.

(* Prop side of the termination: the number of unstamped cells. *)
Fixpoint csum (f : nat -> Z) (c : nat) : Z :=
  match c with
  | O => 0%Z
  | S c' => (csum f c' + f c')%Z
  end.

Definition unm (stamp : int) (vis : array int) : Z :=
  csum (fun t => if vis.[of_Z (Z.of_nat t)] =? stamp then 0%Z else 1%Z)
       (Z.to_nat (φ (PArray.length vis))).

Definition meas (stamp : int) (vis : array int) (sp : int) : Z :=
  (2 * unm stamp vis + (φ sp))%Z.

Lemma csum_nonneg : forall f c,
  (forall t, (0 <= f t)%Z) -> (0 <= csum f c)%Z.
Proof.
  intros f c Hf. induction c as [| c IH]; simpl; [lia|]. specialize (Hf c). lia.
Qed.

Lemma csum_ext : forall f g c,
  (forall t, (t < c)%nat -> f t = g t) -> csum f c = csum g c.
Proof.
  intros f g c. induction c as [| c IH]; intros E; simpl; [reflexivity|].
  rewrite IH by (intros t Ht; apply E; lia). rewrite E by lia. reflexivity.
Qed.

Lemma csum_point : forall f g c v,
  (v < c)%nat -> (forall t, (t < c)%nat -> t <> v -> f t = g t) ->
  csum g c = (csum f c - f v + g v)%Z.
Proof.
  intros f g c v. induction c as [| c IH]; intros Hv E; simpl; [lia|].
  destruct (Nat.eq_dec c v) as [-> | Ne].
  - rewrite (csum_ext g f) by (intros t Ht; symmetry; apply E; lia). lia.
  - rewrite IH by (auto; lia). rewrite (E c ltac:(lia) Ne). lia.
Qed.

Lemma csum_ge : forall f c v,
  (v < c)%nat -> (forall t, (0 <= f t)%Z) -> (f v <= csum f c)%Z.
Proof.
  intros f c v. induction c as [| c IH]; intros Hv Hf; simpl; [lia|].
  destruct (Nat.eq_dec c v) as [-> | Ne].
  - pose proof (csum_nonneg f v Hf). lia.
  - pose proof (Hf c). specialize (IH ltac:(lia) Hf). lia.
Qed.

Lemma csum_const : forall c, csum (fun _ => 1%Z) c = Z.of_nat c.
Proof. induction c as [| c IH]; simpl; lia. Qed.

Lemma of_Z_nat_to : forall v : int, of_Z (Z.of_nat (Z.to_nat (φ v))) = v.
Proof.
  intros v. pose proof (to_Z_bounded v).
  rewrite Z2Nat.id by lia. apply of_to_Z.
Qed.

Lemma unm_nonneg : forall stamp vis, (0 <= unm stamp vis)%Z.
Proof.
  intros. unfold unm. apply csum_nonneg. intros t.
  match goal with |- context [if ?c then _ else _] => destruct c end; lia.
Qed.

Lemma unm_set : forall stamp (vis : array int) v,
  (v <? PArray.length vis) = true -> (vis.[v] =? stamp) = false ->
  unm stamp vis.[v <- stamp] = (unm stamp vis - 1)%Z.
Proof.
  intros stamp vis v Hv Hs. unfold unm. rewrite alength_set.
  pose proof Hv as Hv'. rewrite ltb_spec in Hv. pose proof (to_Z_bounded v).
  rewrite (csum_point
    (fun t => if vis.[of_Z (Z.of_nat t)] =? stamp then 0%Z else 1%Z) _ _
    (Z.to_nat (φ v))); [ | lia | ].
  - cbv beta. rewrite !of_Z_nat_to, aget_set_same, Hs, eqb_refl by exact Hv'.
    lia.
  - intros t Htc Ht. cbv beta. rewrite aget_set_other; [reflexivity|].
    intros E. apply Ht. rewrite E. rewrite of_Z_spec.
    rewrite Z.mod_small; [lia|]. pose proof (alength_bound vis). lia.
Qed.

Lemma unm_pos : forall stamp (vis : array int) v,
  (v <? PArray.length vis) = true -> (vis.[v] =? stamp) = false ->
  (1 <= unm stamp vis)%Z.
Proof.
  intros stamp vis v Hv Hs. unfold unm. rewrite ltb_spec in Hv.
  pose proof (to_Z_bounded v).
  eapply Z.le_trans; [ | apply (csum_ge _ _ (Z.to_nat (φ v))) ].
  - cbv beta. rewrite of_Z_nat_to, Hs. lia.
  - lia.
  - intros t. match goal with |- context [if ?c then _ else _] => destruct c end;
    lia.
Qed.

Lemma scan_eq : forall K xe L u k stamp p vis stk sp H,
  scan K xe L u k stamp p vis stk sp H =
  match bdec (p <? L) with
  | left Hp =>
      let key := K.[p] in
      if src_of key =? u then
        let i := idx_of key in
        let v := (target_at xe (i)) in
        if ((low_at xe (i)) <=? k) && (k <=? (high_at xe (i))) && negb (vis.[v] =? stamp)
           && (v <? PArray.length vis)
        then scan K xe L u k stamp (p + 1) vis.[v <- stamp]
               stk.[sp <- v] (sp + 1) (Acc_inv H (dec_step L p Hp))
        else scan K xe L u k stamp (p + 1) vis stk sp
               (Acc_inv H (dec_step L p Hp))
      else (vis, stk, sp)
  | right _ => (vis, stk, sp)
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma scan_meas_aux : forall K xe L u k stamp z p vis stk sp H,
  gap L p = z ->
  (meas stamp (fst (fst (scan K xe L u k stamp p vis stk sp H)))
        (snd (scan K xe L u k stamp p vis stk sp H))
   <= meas stamp vis sp)%Z.
Proof.
  intros K xe L u k stamp z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros p vis stk sp H Hz.
  rewrite scan_eq. destruct (bdec (p <? L)) as [Hp | Hp]; [ | simpl; lia].
  cbv zeta. destruct (src_of K.[p] =? u); [ | simpl; lia].
  destruct (((low_at xe (idx_of K.[p])) <=? k) && (k <=? (high_at xe (idx_of K.[p])))
            && negb (vis.[(target_at xe (idx_of K.[p]))] =? stamp)
            && ((target_at xe (idx_of K.[p])) <? PArray.length vis)) eqn:E.
  - eapply Z.le_trans; [eapply IH; [rewrite <- Hz; apply (dec_step L p Hp) | reflexivity]|].
    rewrite !Bool.andb_true_iff, Bool.negb_true_iff in E.
    destruct E as [[[_ E1] E2]].
    unfold meas. rewrite unm_set by assumption.
    pose proof (to_Z_bounded sp). sia.
  - eapply IH; [rewrite <- Hz; apply (dec_step L p Hp) | reflexivity].
Qed.

Lemma scan_meas : forall K xe L u k stamp p vis stk sp H,
  (meas stamp (fst (fst (scan K xe L u k stamp p vis stk sp H)))
        (snd (scan K xe L u k stamp p vis stk sp H))
   <= meas stamp vis sp)%Z.
Proof. intros. eapply scan_meas_aux. reflexivity. Qed.

Lemma ddec : forall K st xe L k stamp (vis stk : array int) sp,
  (0 <? sp) = true ->
  Zwf 0
    (meas stamp
       (fst (fst (scan K xe L stk.[sp - 1] k stamp st.[stk.[sp - 1]]
                   vis stk (sp - 1)
                   (Zwf_well_founded 0 (gap L st.[stk.[sp - 1]])))))
       (snd (scan K xe L stk.[sp - 1] k stamp st.[stk.[sp - 1]]
               vis stk (sp - 1)
               (Zwf_well_founded 0 (gap L st.[stk.[sp - 1]])))))
    (meas stamp vis sp).
Proof.
  intros. unfold Zwf. split.
  - unfold meas. pose proof (unm_nonneg stamp vis).
    pose proof (to_Z_bounded sp). lia.
  - eapply Z.le_lt_trans; [apply scan_meas|].
    unfold meas. rewrite ltb_spec in H. sia.
Qed.

Fixpoint dfs (K st : array int) (xe : lock_array) (L k stamp : int)
    (vis stk : array int) (sp : int)
    (H : Acc (Zwf 0) (meas stamp vis sp)) {struct H} : array int * array int :=
  match bdec (0 <? sp) with
  | left Hs =>
      let u := stk.[sp - 1] in
      let r := scan K xe L u k stamp st.[u] vis stk (sp - 1)
                 (Zwf_well_founded 0 (gap L st.[u])) in
      dfs K st xe L k stamp (fst (fst r)) (snd (fst r)) (snd r)
        (Acc_inv H (ddec K st xe L k stamp vis stk sp Hs))
  | right _ => (vis, stk)
  end.
Elpi complexity dfs.
Arguments dfs_cost : simpl never.

(* ------------------------------------------------------------------ *)
(* The intervals [S[j-1], S[j]) of the sorted boundaries, j = 1 .. m-1  *)
(* ------------------------------------------------------------------ *)

Fixpoint count_loop (K st : array int) (xe : lock_array) (S : array int) (L m s d j : int)
    (vis stk : array int) (acc : int)
    (H : Acc (Zwf 0) (gap m j)) {struct H} : int :=
  match bdec (j <? m) with
  | left Hj =>
      let p := S.[j - 1] in
      let q := S.[j] in
      if p <? q then
        let r := dfs K st xe L p j vis.[s <- j] stk.[0 <- s] 1
                   (Zwf_well_founded 0 (meas j vis.[s <- j] 1)) in
        count_loop K st xe S L m s d (j + 1) (fst r) (snd r)
          (if (fst r).[d] =? j then acc + (q - p) else acc)
          (Acc_inv H (dec_step m j Hj))
      else
        count_loop K st xe S L m s d (j + 1) vis stk acc
          (Acc_inv H (dec_step m j Hj))
  | right _ => acc
  end.
Elpi complexity count_loop.
Arguments count_loop_cost : simpl never.

Definition securitybadge_core (n b s d : int) (xe : lock_array)
    : int :=
  let L := PArray.length xe in
  let K := msort (keys_loop xe L 0 (PArray.make L 0)
                    (Zwf_well_founded 0 (gap L 0))) in
  let st := st_loop K L (PArray.make (n + 2) L) (Zwf_well_founded 0 (φ L)) in
  let m := L + L + 2 in
  let S := msort (bnd_loop xe L 0
                    (PArray.make m 0).[0 <- 1].[1 <- b + 1]
                    (Zwf_well_founded 0 (gap L 0))) in
  count_loop K st xe S L m s d 1
    (PArray.make (n + 1) 0) (PArray.make (n + 1) 0) 0
    (Zwf_well_founded 0 (gap m 1)).
Elpi complexity securitybadge_core.
Arguments securitybadge_core_cost : simpl never.

Definition securitybadge_impl (n b s d : uint) (xe : lock_array)
    : uint :=
  securitybadge_core n b s d xe.
Elpi complexity securitybadge_impl.
Arguments securitybadge_impl_cost : simpl never.

(* ================================================================== *)
(* Prop side                                                           *)
(* ================================================================== *)

Ltac neq_tac := let F := fresh in intro F; apply (f_equal to_Z) in F; sia.

Lemma add_sub1 : forall k : int, k + 1 - 1 = k.
Proof. intros k. apply to_Z_inj. sia. Qed.

Lemma int_cases : forall a b : int, a = b \/ ((φ a) <> (φ b))%Z.
Proof.
  intros a b. destruct (Z.eq_dec (φ a) (φ b)) as [E | E]; [left; apply to_Z_inj; exact E | right; exact E].
Qed.

(* ------------------------------------------------------------------ *)
(* merge                                                               *)
(* ------------------------------------------------------------------ *)

Section Merge.
  Variables (src dst0 : array int) (lo mid hi : int).
  Hypothesis Hlm : ((φ lo) <= (φ mid) <= (φ hi))%Z.
  Hypothesis Hhi : ((φ hi) <= (φ (PArray.length dst0)))%Z.
  Hypothesis Hs1 : forall t : int, ((φ lo) <= (φ t))%Z -> ((φ t) + 1 < (φ mid))%Z ->
    ((φ (src.[t])) <= (φ (src.[t + 1])))%Z.
  Hypothesis Hs2 : forall t : int, ((φ mid) <= (φ t))%Z -> ((φ t) + 1 < (φ hi))%Z ->
    ((φ (src.[t])) <= (φ (src.[t + 1])))%Z.

  Definition MInv (i j k : int) (dst : array int) : Prop :=
    ((φ lo) <= (φ i) <= (φ mid))%Z /\ ((φ mid) <= (φ j) <= (φ hi))%Z /\
    (φ k) = ((φ i) + (φ j) - (φ mid))%Z /\
    PArray.length dst = PArray.length dst0 /\
    (forall t, ((φ t) < (φ lo))%Z -> dst.[t] = dst0.[t]) /\
    (forall t, ((φ lo) <= (φ t))%Z -> ((φ t) + 1 < (φ k))%Z -> ((φ (dst.[t])) <= (φ (dst.[t + 1])))%Z) /\
    (((φ lo) < (φ k))%Z -> ((φ i) < (φ mid))%Z -> ((φ (dst.[k - 1])) <= (φ (src.[i])))%Z) /\
    (((φ lo) < (φ k))%Z -> ((φ j) < (φ hi))%Z -> ((φ (dst.[k - 1])) <= (φ (src.[j])))%Z) /\
    (forall t, ((φ lo) <= (φ t) < (φ k))%Z -> exists t',
       (((φ lo) <= (φ t') < (φ i))%Z \/ ((φ mid) <= (φ t') < (φ j))%Z) /\ dst.[t] = src.[t']) /\
    (forall t', (((φ lo) <= (φ t') < (φ i))%Z \/ ((φ mid) <= (φ t') < (φ j))%Z) ->
       exists t, ((φ lo) <= (φ t) < (φ k))%Z /\ dst.[t] = src.[t']).

  Lemma minv_take_i : forall i j k dst, MInv i j k dst ->
    ((φ i) < (φ mid))%Z -> (((φ j) < (φ hi))%Z -> ((φ (src.[i])) <= (φ (src.[j])))%Z) ->
    MInv (i + 1) j (k + 1) dst.[k <- src.[i]].
  Proof.
    intros i j k dst (Hi & Hj & Hk & Hl & Hlo & Hso & Hli & Hlj & H4 & H5) Hlt Hij.
    pose proof (alength_bound dst0).
    assert (Ei : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
    assert (Ek : (φ (k + 1)) = ((φ k) + 1)%Z) by sia.
    assert (Kin : (k <? PArray.length dst) = true) by (rewrite ltb_spec, Hl; lia).
    unfold MInv. rewrite Ei, Ek. rewrite add_sub1.
    split; [lia|]. split; [lia|]. split; [lia|].
    split; [rewrite alength_set; exact Hl|].
    split; [intros t Ht; rewrite aget_set_other by neq_tac; apply Hlo; lia|].
    split.
    { intros t Ht1 Ht2. destruct (int_cases (t + 1) k) as [E | E].
      - rewrite E, aget_set_same by exact Kin.
        assert (t = k - 1) by (rewrite <- E, add_sub1; reflexivity). subst t.
        rewrite aget_set_other by neq_tac. apply Hli; sia.
      - assert ((φ (t + 1)) = ((φ t) + 1)%Z) by sia.
        rewrite !aget_set_other by neq_tac. apply Hso; lia. }
    split.
    { intros _ Hi1. rewrite aget_set_same by exact Kin.
      replace (src.[i + 1]) with (src.[i + 1]) by reflexivity.
      apply Hs1; lia. }
    split.
    { intros _ Hj1. rewrite aget_set_same by exact Kin. apply Hij; lia. }
    split.
    { intros t Ht. destruct (int_cases t k) as [E | E].
      - subst t. rewrite aget_set_same by exact Kin. exists i. split; [lia | reflexivity].
      - rewrite aget_set_other by neq_tac.
        destruct (H4 t ltac:(lia)) as (t' & Ht' & Et'). exists t'. split; [lia | exact Et']. }
    { intros t' Ht'. destruct (int_cases t' i) as [E | E].
      - subst t'. exists k. split; [lia|]. rewrite aget_set_same by exact Kin. reflexivity.
      - destruct (H5 t' ltac:(lia)) as (t & Ht & Et). exists t. split; [lia|].
        rewrite aget_set_other by neq_tac. exact Et. }
  Qed.

  Lemma minv_take_j : forall i j k dst, MInv i j k dst ->
    ((φ j) < (φ hi))%Z -> (((φ i) < (φ mid))%Z -> ((φ (src.[j])) <= (φ (src.[i])))%Z) ->
    MInv i (j + 1) (k + 1) dst.[k <- src.[j]].
  Proof.
    intros i j k dst (Hi & Hj & Hk & Hl & Hlo & Hso & Hli & Hlj & H4 & H5) Hlt Hij.
    pose proof (alength_bound dst0).
    assert (Ej : (φ (j + 1)) = ((φ j) + 1)%Z) by sia.
    assert (Ek : (φ (k + 1)) = ((φ k) + 1)%Z) by sia.
    assert (Kin : (k <? PArray.length dst) = true) by (rewrite ltb_spec, Hl; lia).
    unfold MInv. rewrite Ej, Ek. rewrite add_sub1.
    split; [lia|]. split; [lia|]. split; [lia|].
    split; [rewrite alength_set; exact Hl|].
    split; [intros t Ht; rewrite aget_set_other by neq_tac; apply Hlo; lia|].
    split.
    { intros t Ht1 Ht2. destruct (int_cases (t + 1) k) as [E | E].
      - rewrite E, aget_set_same by exact Kin.
        assert (t = k - 1) by (rewrite <- E, add_sub1; reflexivity). subst t.
        rewrite aget_set_other by neq_tac. apply Hlj; sia.
      - assert ((φ (t + 1)) = ((φ t) + 1)%Z) by sia.
        rewrite !aget_set_other by neq_tac. apply Hso; lia. }
    split.
    { intros _ Hi1. rewrite aget_set_same by exact Kin. apply Hij; lia. }
    split.
    { intros _ Hj1. rewrite aget_set_same by exact Kin. apply Hs2; lia. }
    split.
    { intros t Ht. destruct (int_cases t k) as [E | E].
      - subst t. rewrite aget_set_same by exact Kin. exists j. split; [lia | reflexivity].
      - rewrite aget_set_other by neq_tac.
        destruct (H4 t ltac:(lia)) as (t' & Ht' & Et'). exists t'. split; [lia | exact Et']. }
    { intros t' Ht'. destruct (int_cases t' j) as [E | E].
      - subst t'. exists k. split; [lia|]. rewrite aget_set_same by exact Kin. reflexivity.
      - destruct (H5 t' ltac:(lia)) as (t & Ht & Et). exists t. split; [lia|].
        rewrite aget_set_other by neq_tac. exact Et. }
  Qed.

  Definition merged (r : array int) : Prop :=
    PArray.length r = PArray.length dst0 /\
    (forall t, ((φ t) < (φ lo))%Z -> r.[t] = dst0.[t]) /\
    (forall t, ((φ lo) <= (φ t))%Z -> ((φ t) + 1 < (φ hi))%Z -> ((φ (r.[t])) <= (φ (r.[t + 1])))%Z) /\
    (forall t, ((φ lo) <= (φ t) < (φ hi))%Z -> exists t',
       ((φ lo) <= (φ t') < (φ hi))%Z /\ r.[t] = src.[t']) /\
    (forall t', ((φ lo) <= (φ t') < (φ hi))%Z ->
       exists t, ((φ lo) <= (φ t) < (φ hi))%Z /\ r.[t] = src.[t']).

  Lemma merge_spec_aux : forall z i j k dst H, mgap mid hi i j = z ->
    MInv i j k dst -> merged (merge src mid hi i j k dst H).
  Proof.
    intro z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
    intros i j k dst H Hz HI. destruct H as [Hacc]. simpl.
    pose proof HI as (Hi & Hj & Hk & Hl & Hlo & Hso & Hli & Hlj & H4 & H5).
    destruct (bdec (i <? mid)) as [Ci | Ci];
      [pose proof Ci as Ci'; rewrite ltb_spec in Ci'
      | pose proof Ci as Ci'; rewrite <- Bool.not_true_iff_false, ltb_spec in Ci'];
    (destruct (bdec (j <? hi)) as [Cj | Cj];
      [pose proof Cj as Cj'; rewrite ltb_spec in Cj'
      | pose proof Cj as Cj'; rewrite <- Bool.not_true_iff_false, ltb_spec in Cj']).
    - destruct (src.[i] <=? src.[j]) eqn:Cs.
      + rewrite leb_spec in Cs.
        eapply IH; [rewrite <- Hz; apply mdec_i; exact Ci | reflexivity |].
        apply minv_take_i; [exact HI | lia | intros; lia].
      + rewrite <- Bool.not_true_iff_false, leb_spec in Cs.
        eapply IH; [rewrite <- Hz; apply mdec_j; exact Cj | reflexivity |].
        apply minv_take_j; [exact HI | lia | intros; lia].
    - eapply IH; [rewrite <- Hz; apply mdec_i; exact Ci | reflexivity |].
      apply minv_take_i; [exact HI | lia | intros; lia].
    - eapply IH; [rewrite <- Hz; apply mdec_j; exact Cj | reflexivity |].
      apply minv_take_j; [exact HI | lia | intros; lia].
    - assert ((φ i) = (φ mid)) by lia. assert ((φ j) = (φ hi)) by lia.
      split; [exact Hl|]. split; [exact Hlo|]. split.
      { intros t Ht1 Ht2. apply Hso; lia. }
      split.
      { intros t Ht. destruct (H4 t ltac:(lia)) as (t' & Ht' & E).
        exists t'. split; [lia | exact E]. }
      { intros t' Ht'. destruct (H5 t' ltac:(lia)) as (t & Ht & E).
        exists t. split; [lia | exact E]. }
  Qed.

  Lemma merge_spec : forall H, merged (merge src mid hi lo mid lo dst0 H).
  Proof.
    intros H. eapply merge_spec_aux; [reflexivity|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity|].
    split; [reflexivity|]. split; [intros; lia|].
    split; [intros; lia|]. split; [intros; lia|].
    split; [intros; lia|]. intros; lia.
  Qed.
End Merge.

(* ------------------------------------------------------------------ *)
(* pass, sort_loop, msort                                              *)
(* ------------------------------------------------------------------ *)

Lemma mod2_mod : forall a w : Z, (0 < w)%Z -> (a mod (2 * w) = 0)%Z -> (a mod w = 0)%Z.
Proof.
  intros a w Hw H. apply Z.mod_divide in H; [|lia]. apply Z.mod_divide; [lia|].
  eapply Z.divide_trans; [|exact H]. exists 2%Z. lia.
Qed.

Lemma mod_add_self : forall a w : Z, (0 < w)%Z -> (a mod w = 0)%Z -> ((a + w) mod w = 0)%Z.
Proof.
  intros a w Hw H. apply Z.mod_divide in H; [|lia]. apply Z.mod_divide; [lia|].
  apply Z.divide_add_r; [exact H | apply Z.divide_refl].
Qed.

Lemma mod_between : forall a w x : Z, (0 < w)%Z -> (a mod w = 0)%Z ->
  (a < x < a + w)%Z -> (x mod w <> 0)%Z.
Proof.
  intros a w x Hw Ha Hx Hx0.
  apply Z.mod_divide in Ha; [|lia]. apply Z.mod_divide in Hx0; [|lia].
  assert (D : (w | x - a)%Z) by (apply Z.divide_sub_r; assumption).
  apply Z.divide_pos_le in D; lia.
Qed.

Lemma mid_of_val : forall m w lo : int, ((φ lo) <= (φ m))%Z ->
  (φ (mid_of m w lo)) = Z.min ((φ lo) + (φ w)) (φ m).
Proof.
  intros m w lo H. unfold mid_of.
  destruct (w <? m - lo) eqn:E;
    [rewrite ltb_spec in E | rewrite <- Bool.not_true_iff_false, ltb_spec in E]; sia.
Qed.

Definition runs (a : array int) (m : int) (w : Z) : Prop :=
  forall t : int, ((φ t) + 1 < (φ m))%Z -> (((φ t) + 1) mod w <> 0)%Z ->
    ((φ (a.[t])) <= (φ (a.[t + 1])))%Z.

Definition subm (a b : array int) (m : int) : Prop :=
  forall t : int, ((φ t) < (φ m))%Z -> exists t', ((φ t') < (φ m))%Z /\ a.[t] = b.[t'].

Lemma pass_eq : forall src m w lo dst Hw H,
  pass src m w lo dst Hw H =
  match bdec (lo <? m) with
  | left Hl =>
      let mid := mid_of m w lo in
      let hi := mid_of m w mid in
      pass src m w hi
        (merge src mid hi lo mid lo dst (Zwf_well_founded 0 (mgap mid hi lo mid)))
        Hw (Acc_inv H (pdec m w lo Hw Hl))
  | right _ => dst
  end.
Proof. intros. destruct H. reflexivity. Qed.

Section Pass.
  Variables (src : array int) (m w : int).
  Hypothesis Hm : ((φ m) <= 4194303)%Z.
  Hypothesis Hw : (0 < (φ w))%Z.
  Hypothesis Hrun : runs src m (φ w).

  Definition PInv (lo : int) (dst : array int) : Prop :=
    (((φ lo) mod (2 * (φ w)) = 0)%Z \/ (φ lo) = (φ m)) /\ ((φ lo) <= (φ m))%Z /\
    (φ (PArray.length dst)) = (φ m) /\
    (forall t, ((φ t) + 1 < (φ lo))%Z -> (((φ t) + 1) mod (2 * (φ w)) <> 0)%Z ->
       ((φ (dst.[t])) <= (φ (dst.[t + 1])))%Z) /\
    (forall t, ((φ t) < (φ lo))%Z -> exists t', ((φ t') < (φ m))%Z /\ dst.[t] = src.[t']) /\
    (forall t', ((φ t') < (φ lo))%Z -> exists t, ((φ t) < (φ lo))%Z /\ dst.[t] = src.[t']).

  Lemma pass_spec_aux : forall z lo dst Hw' H, gap m lo = z -> PInv lo dst ->
    PInv m (pass src m w lo dst Hw' H).
  Proof.
    intro z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
    intros lo dst Hw' H Hz HP. rewrite pass_eq.
    destruct (bdec (lo <? m)) as [Hl | Hl].
    2:{ rewrite <- Bool.not_true_iff_false, ltb_spec in Hl.
        destruct HP as (H1 & H2 & HP). assert (Em : lo = m) by (apply to_Z_inj; lia).
        subst lo. split; [right; reflexivity|]. split; [lia|]. exact HP. }
    cbv zeta. pose proof Hl as Hl'. rewrite ltb_spec in Hl'.
    destruct HP as (Hmod & Hle & Hlen & Hso & Hf & Hb).
    destruct Hmod as [Hmod | Hmod]; [|lia].
    set (mid := mid_of m w lo). set (hi := mid_of m w mid).
    assert (Emid : (φ mid) = Z.min ((φ lo) + (φ w)) (φ m)) by (apply mid_of_val; lia).
    assert (Ehi : (φ hi) = Z.min ((φ mid) + (φ w)) (φ m)) by (apply mid_of_val; lia).
    assert (Hlow : ((φ lo) mod (φ w) = 0)%Z) by (apply (mod2_mod _ _ Hw Hmod)).
    pose proof (merge_spec src dst lo mid hi ltac:(lia) ltac:(lia)) as MS.
    assert (S1 : forall t : int, ((φ lo) <= (φ t))%Z -> ((φ t) + 1 < (φ mid))%Z ->
      ((φ (src.[t])) <= (φ (src.[t + 1])))%Z).
    { intros t Ht1 Ht2. apply Hrun; [lia|]. apply (mod_between (φ lo)); lia. }
    assert (S2 : forall t : int, ((φ mid) <= (φ t))%Z -> ((φ t) + 1 < (φ hi))%Z ->
      ((φ (src.[t])) <= (φ (src.[t + 1])))%Z).
    { intros t Ht1 Ht2. apply Hrun; [lia|].
      assert ((φ mid) = ((φ lo) + (φ w))%Z) by lia.
      apply (mod_between (φ mid)); [lia | | lia].
      rewrite H0. apply mod_add_self; lia. }
    destruct (MS S1 S2 (Zwf_well_founded 0 (mgap mid hi lo mid)))
      as (Ml & Mlo & Mso & Mf & Mb).
    eapply IH; [rewrite <- Hz; apply (pdec m w lo Hw' Hl) | reflexivity |].
    fold mid hi.
    split.
    { destruct (Z.eq_dec (φ hi) (φ m)) as [E | E]; [right; exact E | left].
      assert ((φ hi) = ((φ lo) + 2 * (φ w))%Z) by lia. rewrite H0.
      replace ((φ lo) + 2 * (φ w))%Z with ((φ lo) + (2 * (φ w)))%Z by lia.
      apply mod_add_self; lia. }
    split; [lia|]. split; [rewrite Ml; exact Hlen|].
    split.
    { intros t Ht1 Ht2. pose proof (to_Z_bounded t).
      destruct (Z_lt_le_dec ((φ t) + 1) (φ lo)) as [C | C].
      - rewrite !Mlo by sia. apply Hso; lia.
      - destruct (Z.eq_dec ((φ t) + 1) (φ lo)) as [C' | C']; [rewrite C' in Ht2; contradiction|].
        apply Mso; lia. }
    split.
    { intros t Ht. destruct (Z_lt_le_dec (φ t) (φ lo)) as [C | C].
      - rewrite Mlo by exact C. apply Hf; exact C.
      - destruct (Mf t ltac:(lia)) as (t' & Ht' & E). exists t'. split; [lia | exact E]. }
    { intros t' Ht'. destruct (Z_lt_le_dec (φ t') (φ lo)) as [C | C].
      - destruct (Hb t' C) as (t & Ht & E). exists t. split; [lia|].
        rewrite Mlo by exact Ht. exact E.
      - destruct (Mb t' ltac:(lia)) as (t & Ht & E). exists t. split; [lia | exact E]. }
  Qed.
End Pass.

Lemma sort_loop_eq : forall m w src dst Hm Hw H,
  sort_loop m w src dst Hm Hw H =
  match bdec (w <? m) with
  | left Hl =>
      sort_loop m (w + w)
        (pass src m w 0 dst Hw (Zwf_well_founded 0 (gap m 0))) src
        Hm (spos m w Hm Hw Hl) (Acc_inv H (sdec m w Hm Hw Hl))
  | right _ => src
  end.
Proof. intros. destruct H. reflexivity. Qed.

Definition sorted_upto (r : array int) (m : int) : Prop :=
  forall t1 t2 : int, ((φ t1) <= (φ t2) < (φ m))%Z -> ((φ (r.[t1])) <= (φ (r.[t2])))%Z.

Lemma adjacent_sorted : forall (r : array int) (m : int),
  (forall t : int, ((φ t) + 1 < (φ m))%Z -> ((φ (r.[t])) <= (φ (r.[t + 1])))%Z) ->
  sorted_upto r m.
Proof.
  intros r m Hadj t1 t2 Ht.
  assert (Hgen : forall d : nat, forall t : int, ((φ t) + Z.of_nat d < (φ m))%Z ->
            ((φ (r.[t])) <= (φ (r.[of_Z ((φ t) + Z.of_nat d)])))%Z).
  { induction d as [| d IH]; intros t H.
    - rewrite Z.add_0_r, of_to_Z. lia.
    - pose proof (to_Z_bounded t). pose proof (to_Z_bounded m).
      eapply Z.le_trans; [apply (IH t); lia|].
      set (u := of_Z ((φ t) + Z.of_nat d)).
      assert (Eu : (φ u) = ((φ t) + Z.of_nat d)%Z)
        by (unfold u; rewrite of_Z_spec; apply Z.mod_small; lia).
      replace (of_Z ((φ t) + Z.of_nat (S d))) with (u + 1)
        by (apply to_Z_inj; rewrite of_Z_spec, Z.mod_small by lia; sia).
      apply Hadj. lia. }
  pose proof (Hgen (Z.to_nat ((φ t2) - (φ t1))) t1 ltac:(lia)) as G.
  replace (of_Z ((φ t1) + Z.of_nat (Z.to_nat ((φ t2) - (φ t1))))) with t2 in G; [exact G|].
  rewrite Z2Nat.id by lia. replace ((φ t1) + ((φ t2) - (φ t1)))%Z with (φ t2) by lia.
  symmetry. apply of_to_Z.
Qed.

Lemma sort_loop_spec_aux : forall (a0 : array int) (m : int) z w src dst Hm Hw H,
  gap m w = z ->
  (φ (PArray.length src)) = (φ m) -> (φ (PArray.length dst)) = (φ m) ->
  runs src m (φ w) -> subm src a0 m -> subm a0 src m ->
  let r := sort_loop m w src dst Hm Hw H in
  (φ (PArray.length r)) = (φ m) /\ sorted_upto r m /\ subm r a0 m /\ subm a0 r m.
Proof.
  intros a0 m z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros w src dst Hm Hw H Hz Ls Ld Hr S1 S2. cbv zeta. rewrite sort_loop_eq.
  pose proof Hm as Hm'. rewrite leb_spec in Hm'. change (φ PArray.max_length) with 4194303%Z in Hm'.
  pose proof Hw as Hw'. rewrite ltb_spec in Hw'. change (φ 0) with 0%Z in Hw'.
  destruct (bdec (w <? m)) as [Hl | Hl].
  - pose proof Hl as Hl'. rewrite ltb_spec in Hl'.
    pose proof (pass_spec_aux src m w Hw' Hr _ 0 dst Hw
                  (Zwf_well_founded 0 (gap m 0)) eq_refl) as P.
    destruct P as (_ & _ & Pl & Pso & Pf & Pb).
    { split; [left; reflexivity|]. change (φ 0) with 0%Z. pose proof (to_Z_bounded m).
      split; [lia|]. split; [exact Ld|].
      split; [intros t Ht; pose proof (to_Z_bounded t); lia|].
      split; intros t Ht; pose proof (to_Z_bounded t); lia. }
    eapply IH; [rewrite <- Hz; apply (sdec m w Hm Hw Hl) | reflexivity | exact Pl | exact Ls | | | ].
    + intros t Ht1 Ht2. assert ((φ (w + w)) = (2 * (φ w))%Z) by sia. rewrite H0 in Ht2.
      apply Pso; lia.
    + intros t Ht. destruct (Pf t Ht) as (t' & Ht' & E).
      destruct (S1 t' Ht') as (t'' & Ht'' & E'). exists t''. split; [exact Ht''|]. congruence.
    + intros t Ht. destruct (S2 t Ht) as (t' & Ht' & E).
      destruct (Pb t' Ht') as (t'' & Ht'' & E'). exists t''. split; [lia|]. congruence.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hl.
    split; [exact Ls|]. split; [|split; assumption].
    apply adjacent_sorted. intros t Ht. apply Hr; [exact Ht|].
    pose proof (to_Z_bounded t). rewrite Z.mod_small by lia. lia.
Qed.

Lemma msort_spec : forall a : array int,
  let r := msort a in
  PArray.length@{Set} r = PArray.length@{Set} a /\ sorted_upto r (PArray.length@{Set} a) /\
  subm r a (PArray.length@{Set} a) /\ subm a r (PArray.length@{Set} a).
Proof.
  intros a. cbv zeta. unfold msort.
  pose proof (alength_bound a) as Ba.
  destruct (sort_loop_spec_aux a (PArray.length a) _ 1 a
     (PArray.make (PArray.length a) 0) (leb_length int a) eq_refl
     (Zwf_well_founded 0 (gap (PArray.length a) 1)) eq_refl)
     as (L1 & L2 & L3 & L4).
  - reflexivity.
  - rewrite alength_make. rewrite (leb_length int a). reflexivity.
  - intros t _ Ht. exfalso. apply Ht. change (φ 1) with 1%Z. apply Z.mod_1_r.
  - intros t Ht. exists t. split; [exact Ht | reflexivity].
  - intros t Ht. exists t. split; [exact Ht | reflexivity].
  - split; [apply to_Z_inj; exact L1|]. split; [exact L2|]. split; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* keys_loop, bnd_loop, st_loop                                        *)
(* ------------------------------------------------------------------ *)

Lemma keys_loop_eq : forall xe L i K H,
  keys_loop xe L i K H =
  match bdec (i <? L) with
  | left Hi =>
      keys_loop xe L (i + 1) K.[i <- ((source_at xe (i)) << 13) + i]
        (Acc_inv H (dec_step L i Hi))
  | right _ => K
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma keys_loop_spec : forall xe L z i K H, gap L i = z ->
  ((φ i) <= (φ L))%Z -> PArray.length K = L ->
  (forall t, ((φ t) < (φ i))%Z -> K.[t] = ((source_at xe (t)) << 13) + t) ->
  PArray.length (keys_loop xe L i K H) = L /\
  (forall t, ((φ t) < (φ L))%Z -> (keys_loop xe L i K H).[t] = ((source_at xe (t)) << 13) + t).
Proof.
  intros xe L z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i K H Hz Hi HK Hc. rewrite keys_loop_eq.
  destruct (bdec (i <? L)) as [Hl | Hl].
  - pose proof Hl as Hl'. rewrite ltb_spec in Hl'.
    eapply IH; [rewrite <- Hz; apply dec_step; exact Hl | reflexivity | sia | | ].
    + rewrite alength_set. exact HK.
    + intros t Ht. destruct (int_cases t i) as [E | E].
      * subst t. apply aget_set_same. rewrite HK. exact Hl.
      * rewrite aget_set_other by neq_tac. apply Hc. sia.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hl.
    split; [exact HK|]. intros t Ht. apply Hc. lia.
Qed.

Lemma bnd_loop_eq : forall xe L i B H,
  bnd_loop xe L i B H =
  match bdec (i <? L) with
  | left Hi =>
      bnd_loop xe L (i + 1)
        B.[i + i + 2 <- (low_at xe (i))].[i + i + 3 <- (high_at xe (i)) + 1]
        (Acc_inv H (dec_step L i Hi))
  | right _ => B
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma bnd_loop_spec : forall xe L (c0 c1 : int) z i B H, gap L i = z ->
  ((φ L) <= 5000)%Z -> ((φ i) <= (φ L))%Z ->
  (φ (PArray.length B)) = (2 * (φ L) + 2)%Z ->
  B.[0] = c0 -> B.[1] = c1 ->
  (forall t, ((φ t) < (φ i))%Z -> B.[t + t + 2] = (low_at xe (t)) /\ B.[t + t + 3] = (high_at xe (t)) + 1) ->
  let r := bnd_loop xe L i B H in
  (φ (PArray.length r)) = (2 * (φ L) + 2)%Z /\ r.[0] = c0 /\ r.[1] = c1 /\
  (forall t, ((φ t) < (φ L))%Z -> r.[t + t + 2] = (low_at xe (t)) /\ r.[t + t + 3] = (high_at xe (t)) + 1).
Proof.
  intros xe L c0 c1 z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i B H Hz HL Hi HB H0 H1 Hc. cbv zeta. rewrite bnd_loop_eq.
  destruct (bdec (i <? L)) as [Hl | Hl].
  - pose proof Hl as Hl'. rewrite ltb_spec in Hl'.
    assert (In2 : (i + i + 2 <? PArray.length B) = true) by (rewrite ltb_spec; sia).
    assert (In3 : (i + i + 3 <? PArray.length B.[i + i + 2 <- (low_at xe (i))]) = true)
      by (rewrite alength_set, ltb_spec; sia).
    eapply IH; [rewrite <- Hz; apply dec_step; exact Hl | reflexivity | exact HL | sia | | | | ].
    + rewrite !alength_set. exact HB.
    + rewrite !aget_set_other by neq_tac. exact H0.
    + rewrite !aget_set_other by neq_tac. exact H1.
    + intros t Ht. destruct (int_cases t i) as [E | E].
      * subst t. rewrite aget_set_same by exact In3. split; [|reflexivity].
        rewrite aget_set_other by neq_tac. apply aget_set_same. exact In2.
      * destruct (Hc t ltac:(sia)) as [E2 E3].
        rewrite !(aget_set_other _ (i + i + 3)) by neq_tac.
        rewrite !(aget_set_other _ (i + i + 2)) by neq_tac. split; assumption.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hl.
    split; [exact HB|]. split; [exact H0|]. split; [exact H1|].
    intros t Ht. apply Hc. lia.
Qed.

Lemma st_loop_eq : forall K p st H,
  st_loop K p st H =
  match bdec (0 <? p) with
  | left Hp =>
      st_loop K (p - 1) st.[src_of K.[p - 1] <- p - 1]
        (Acc_inv H (dec_down p Hp))
  | right _ => st
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma st_loop_spec : forall (K : array int) (L : int) (st0 : array int),
  (forall q, ((φ q) < (φ L))%Z -> (src_of K.[q] <? PArray.length st0) = true) ->
  forall z p st H, (φ p) = z ->
  ((φ p) <= (φ L))%Z -> PArray.length st = PArray.length st0 ->
  (forall q, ((φ p) <= (φ q) < (φ L))%Z ->
     ((φ p) <= (φ (st.[src_of K.[q]])) <= (φ q))%Z /\
     src_of K.[st.[src_of K.[q]]] = src_of K.[q]) ->
  forall q, ((φ q) < (φ L))%Z ->
     ((φ ((st_loop K p st H).[src_of K.[q]])) <= (φ q))%Z /\
     src_of K.[(st_loop K p st H).[src_of K.[q]]] = src_of K.[q].
Proof.
  intros K L st0 Hsrc z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros p st H Hz Hp Hl Hc. rewrite st_loop_eq.
  destruct (bdec (0 <? p)) as [Hq | Hq].
  - pose proof Hq as Hq'. rewrite ltb_spec in Hq'. change (φ 0) with 0%Z in Hq'.
    assert (Ep : (φ (p - 1)) = ((φ p) - 1)%Z) by sia.
    eapply IH; [rewrite <- Hz; apply dec_down; exact Hq | reflexivity | lia | | ].
    + rewrite alength_set. exact Hl.
    + intros q Hq2. rewrite Ep in Hq2.
      assert (Inb : (src_of K.[p - 1] <? PArray.length st) = true)
        by (rewrite Hl; apply Hsrc; lia).
      destruct (int_cases (src_of K.[q]) (src_of K.[p - 1])) as [E | E].
      * rewrite E, aget_set_same by exact Inb. rewrite Ep.
        split; [|reflexivity].
        destruct (int_cases q (p - 1)) as [E2 | E2]; [subst q; lia|].
        assert ((φ p) <= (φ q))%Z by sia. lia.
      * rewrite aget_set_other by (intro F; apply E; rewrite F; reflexivity).
        destruct (int_cases q (p - 1)) as [E2 | E2]; [subst q; exfalso; apply E; reflexivity|].
        destruct (Hc q ltac:(sia)) as [C1 C2]. split; [lia | exact C2].
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hq. change (φ 0) with 0%Z in Hq.
    intros q Hq2. destruct (Hc q ltac:(pose proof (to_Z_bounded q); lia)) as [C1 C2].
    split; [lia | exact C2].
Qed.

(* ------------------------------------------------------------------ *)
(* The search                                                          *)
(* ------------------------------------------------------------------ *)

Lemma dfs_eq : forall K st xe L k stamp vis stk sp H,
  dfs K st xe L k stamp vis stk sp H =
  match bdec (0 <? sp) with
  | left Hs =>
      let u := stk.[sp - 1] in
      let r := scan K xe L u k stamp st.[u] vis stk (sp - 1)
                 (Zwf_well_founded 0 (gap L st.[u])) in
      dfs K st xe L k stamp (fst (fst r)) (snd (fst r)) (snd r)
        (Acc_inv H (ddec K st xe L k stamp vis stk sp Hs))
  | right _ => (vis, stk)
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma mark_mono : forall (vis : array int) v w stamp,
  (v <? PArray.length vis) = true -> vis.[w] = stamp -> vis.[v <- stamp].[w] = stamp.
Proof.
  intros vis v w stamp Hv Hw. destruct (int_cases v w) as [E | E].
  - subst. apply aget_set_same. exact Hv.
  - rewrite aget_set_other by (intro F; apply E; rewrite F; reflexivity). exact Hw.
Qed.

Section Search.
  Variables (K st : array int) (xe : lock_array) (L N1 k stamp s : int).
  Hypothesis HN1 : ((φ N1) <= 4194303)%Z.
  Hypothesis E1 : forall q, ((φ q) < (φ L))%Z -> exists i, ((φ i) < (φ L))%Z /\
    src_of K.[q] = (source_at xe (i)) /\ idx_of K.[q] = i.
  Hypothesis E2 : forall i, ((φ i) < (φ L))%Z -> exists q, ((φ q) < (φ L))%Z /\
    src_of K.[q] = (source_at xe (i)) /\ idx_of K.[q] = i.
  Hypothesis E3 : forall q1 q2, ((φ q1) <= (φ q2) < (φ L))%Z ->
    ((φ (src_of K.[q1])) <= (φ (src_of K.[q2])))%Z.
  Hypothesis E4 : forall q, ((φ q) < (φ L))%Z ->
    ((φ (st.[src_of K.[q]])) <= (φ q))%Z /\
    src_of K.[st.[src_of K.[q]]] = src_of K.[q].
  Hypothesis Hlb : forall i, ((φ i) < (φ L))%Z -> ((φ ((target_at xe (i)))) < (φ N1))%Z.

  Definition opn (i : int) : Prop := ((φ ((low_at xe (i)))) <= (φ k) <= (φ ((high_at xe (i)))))%Z.

  Definition mstep (u w : int) : Prop :=
    exists t, ((φ t) < (φ L))%Z /\ (source_at xe (t)) = u /\ (target_at xe (t)) = w /\ opn t.

  Definition reach (v : int) : Prop := clos_refl_trans int mstep s v.

  Definition instack (stk : array int) (sp v : int) : Prop :=
    exists t, ((φ t) < (φ sp))%Z /\ stk.[t] = v.

  Definition closed (vis : array int) (v : int) : Prop :=
    forall w, mstep v w -> vis.[w] = stamp.

  Definition CI (vis stk : array int) (sp : int) : Prop :=
    (φ (PArray.length vis)) = (φ N1) /\ (φ (PArray.length stk)) = (φ N1) /\
    (forall v, vis.[v] = stamp -> reach v) /\
    (forall t, ((φ t) < (φ sp))%Z -> vis.[stk.[t]] = stamp) /\
    ((φ sp) + unm stamp vis <= (φ N1))%Z /\
    (forall v, ((φ (vis.[v])) <= (φ stamp))%Z).

  Section Scan.
    Variables (u p0 : int).

    Definition SInv (p : int) (vis stk : array int) (sp : int) : Prop :=
      CI vis stk sp /\ vis.[u] = stamp /\ vis.[s] = stamp /\
      (forall v, vis.[v] = stamp -> v = u \/ instack stk sp v \/ closed vis v) /\
      ((φ p0) <= (φ p))%Z /\
      (forall q, ((φ p0) <= (φ q) < (φ p))%Z -> src_of K.[q] = u /\
         (opn (idx_of K.[q]) -> vis.[(target_at xe (idx_of K.[q]))] = stamp)).

    Lemma scan_spec_aux : forall z p vis stk sp H, gap L p = z ->
      SInv p vis stk sp ->
      exists pe, SInv pe
        (fst (fst (scan K xe L u k stamp p vis stk sp H)))
        (snd (fst (scan K xe L u k stamp p vis stk sp H)))
        (snd (scan K xe L u k stamp p vis stk sp H)) /\
      (((φ L) <= (φ pe))%Z \/ src_of K.[pe] <> u).
    Proof.
      intro z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
      intros p vis stk sp H Hz HS. rewrite scan_eq.
      destruct (bdec (p <? L)) as [Hp | Hp].
      2:{ rewrite <- Bool.not_true_iff_false, ltb_spec in Hp.
          exists p. split; [exact HS | left; lia]. }
      pose proof Hp as Hp'. rewrite ltb_spec in Hp'. cbv zeta.
      destruct (src_of K.[p] =? u) eqn:Hu.
      2:{ exists p. split; [exact HS|]. right. intro F. rewrite F, eqb_refl in Hu.
          discriminate. }
      rewrite eqb_spec in Hu.
      destruct (E1 p Hp') as (i & Hi & Ei & Ii).
      rewrite Ii.
      pose proof (Hlb i Hi) as Hv.
      destruct HS as (HC & Hmu & Hms & Hcl & Hp0 & Hpr).
      pose proof HC as (Lv & Ls & Hre & Hst & Hun & Hval).
      assert (Ep : (φ (p + 1)) = ((φ p) + 1)%Z) by sia.
      destruct (((low_at xe (i)) <=? k) && (k <=? (high_at xe (i))) && negb (vis.[(target_at xe (i))] =? stamp)
                && ((target_at xe (i)) <? PArray.length vis)) eqn:Ok.
      - rewrite !Bool.andb_true_iff, Bool.negb_true_iff in Ok.
        destruct Ok as [[[O1 O2] O3] O4].
        rewrite leb_spec in O1, O2.
        set (v := (target_at xe (i))) in *.
        pose proof (unm_pos stamp vis v O4 O3) as Up.
        pose proof (unm_set stamp vis v O4 O3) as Us.
        pose proof (unm_nonneg stamp vis).
        pose proof (to_Z_bounded sp).
        assert (Insp : (sp <? PArray.length stk) = true) by (rewrite ltb_spec; lia).
        assert (Esp : (φ (sp + 1)) = ((φ sp) + 1)%Z) by sia.
        assert (Vneq : vis.[v] <> stamp) by (intro F; rewrite F, eqb_refl in O3; discriminate).
        assert (Mv : vis.[v <- stamp].[v] = stamp) by (apply aget_set_same; exact O4).
        assert (Rv : reach v).
        { eapply rt_trans; [apply Hre; exact Hmu|]. apply rt_step.
          exists i. split; [exact Hi|]. split; [rewrite <- Ei; exact Hu|].
          split; [reflexivity|]. unfold opn. lia. }
        eapply IH; [rewrite <- Hz; apply dec_step; exact Hp | reflexivity |].
        split; [split|].
        { rewrite alength_set. exact Lv. }
        split; [rewrite alength_set; exact Ls|].
        split.
        { intros w Hw. destruct (int_cases v w) as [E | E]; [subst w; exact Rv|].
          rewrite aget_set_other in Hw by (intro F; apply E; rewrite F; reflexivity).
          apply Hre; exact Hw. }
        split.
        { intros t Ht. rewrite Esp in Ht. destruct (int_cases t sp) as [E | E].
          - subst t. rewrite aget_set_same by exact Insp. exact Mv.
          - rewrite (aget_set_other stk sp t v) by neq_tac.
            apply mark_mono; [exact O4|]. apply Hst. lia. }
        split; [rewrite Esp, Us; lia|].
        { intros w. destruct (int_cases v w) as [E | E].
          - subst w. rewrite Mv. lia.
          - rewrite aget_set_other by (intro F; apply E; rewrite F; reflexivity). apply Hval. }
        split; [apply mark_mono; assumption|].
        split; [apply mark_mono; assumption|].
        split.
        { intros w Hw. destruct (int_cases v w) as [E | E].
          - subst w. right; left. exists sp. split; [lia|].
            apply aget_set_same. exact Insp.
          - rewrite aget_set_other in Hw by (intro F; apply E; rewrite F; reflexivity).
            destruct (Hcl w Hw) as [Hw1 | [(t & Ht & Et) | Hw3]].
            + left; exact Hw1.
            + right; left. exists t. split; [lia|].
              rewrite aget_set_other by neq_tac. exact Et.
            + right; right. intros x Hx. apply mark_mono; [exact O4|]. apply Hw3; exact Hx. }
        split; [lia|].
        { intros q Hq. rewrite Ep in Hq. destruct (int_cases q p) as [E | E].
          - subst q. split; [exact Hu|]. rewrite Ii. intros _. exact Mv.
          - destruct (Hpr q ltac:(lia)) as [Q1 Q2]. split; [exact Q1|].
            intros Ho. apply mark_mono; [exact O4|]. apply Q2; exact Ho. }
      - eapply IH; [rewrite <- Hz; apply dec_step; exact Hp | reflexivity |].
        split; [exact HC|]. split; [exact Hmu|]. split; [exact Hms|]. split; [exact Hcl|].
        split; [lia|].
        intros q Hq. rewrite Ep in Hq. destruct (int_cases q p) as [E | E].
        + subst q. split; [exact Hu|]. rewrite Ii. intros [Ho1 Ho2].
          destruct (vis.[(target_at xe (i))] =? stamp) eqn:Em; [apply eqb_spec; exact Em|].
          exfalso. assert (Hlt : ((target_at xe (i)) <? PArray.length vis) = true)
            by (rewrite ltb_spec; lia).
          rewrite Hlt in Ok.
          assert (B1 : ((low_at xe (i)) <=? k) = true) by (rewrite leb_spec; exact Ho1).
          assert (B2 : (k <=? (high_at xe (i))) = true) by (rewrite leb_spec; exact Ho2).
          rewrite B1, B2 in Ok. discriminate.
        + apply Hpr. lia.
    Qed.
  End Scan.

  Definition DInv (vis stk : array int) (sp : int) : Prop :=
    CI vis stk sp /\ vis.[s] = stamp /\
    (forall v, vis.[v] = stamp -> instack stk sp v \/ closed vis v).

  Lemma dfs_spec_aux : forall z vis stk sp H, meas stamp vis sp = z ->
    DInv vis stk sp ->
    let r := dfs K st xe L k stamp vis stk sp H in
    (forall v, (fst r).[v] = stamp <-> reach v) /\
    (φ (PArray.length (fst r))) = (φ N1) /\ (φ (PArray.length (snd r))) = (φ N1) /\
    (forall v, ((φ ((fst r).[v])) <= (φ stamp))%Z).
  Proof.
    intro z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
    intros vis stk sp H Hz HD. cbv zeta. rewrite dfs_eq.
    destruct HD as (HC & Hms & Hcl).
    pose proof HC as (Lv & Ls & Hre & Hst & Hun & Hval).
    destruct (bdec (0 <? sp)) as [Hs | Hs].
    - pose proof Hs as Hs'. rewrite ltb_spec in Hs'. change (φ 0) with 0%Z in Hs'.
      cbv zeta.
      set (u := stk.[sp - 1]).
      assert (Esp : (φ (sp - 1)) = ((φ sp) - 1)%Z) by sia.
      assert (Hmu : vis.[u] = stamp) by (apply Hst; lia).
      destruct (scan_spec_aux u st.[u] _ st.[u] vis stk (sp - 1)
                 (Zwf_well_founded 0 (gap L st.[u])) eq_refl) as (pe & HS & Hend).
      { split; [|split; [exact Hmu|split; [exact Hms|]]].
        - split; [exact Lv|]. split; [exact Ls|]. split; [exact Hre|].
          split; [intros t Ht; apply Hst; lia|]. split; [lia | exact Hval].
        - split; [|split; [lia | intros q Hq; lia]].
          intros v Hv. destruct (Hcl v Hv) as [(t & Ht & Et) | Hc].
          + destruct (int_cases t (sp - 1)) as [E | E].
            * left. subst t. rewrite <- Et. reflexivity.
            * right; left. exists t. split; [sia | exact Et].
          + right; right; exact Hc. }
      set (r := scan K xe L u k stamp st.[u] vis stk (sp - 1)
                  (Zwf_well_founded 0 (gap L st.[u]))) in *.
      destruct HS as (HC' & Hmu' & Hms' & Hcl' & Hp0 & Hpr).
      eapply IH; [rewrite <- Hz; apply ddec; exact Hs | reflexivity |].
      split; [exact HC'|]. split; [exact Hms'|].
      intros v Hv. destruct (Hcl' v Hv) as [Ev | [Hv2 | Hv3]];
        [ | left; exact Hv2 | right; exact Hv3].
      right. subst v. intros w (t & Ht & Eu & Ew & Ho).
      destruct (E2 t Ht) as (q & Hq & Sq & Iq).
      rewrite Eu in Sq.
      destruct (E4 q Hq) as [Q1 Q2]. rewrite Sq in Q1, Q2.
      destruct (Z_lt_le_dec (φ q) (φ pe)) as [C | C].
      + destruct (Hpr q ltac:(lia)) as [_ P2]. rewrite Iq in P2.
        rewrite <- Ew. apply P2. exact Ho.
      + destruct Hend as [Hend | Hend]; [lia|]. exfalso. apply Hend.
        apply to_Z_inj. pose proof (E3 st.[u] pe ltac:(lia)) as M1.
        pose proof (E3 pe q ltac:(lia)) as M2. rewrite Q2 in M1. rewrite Sq in M2. lia.
    - rewrite <- Bool.not_true_iff_false, ltb_spec in Hs. change (φ 0) with 0%Z in Hs.
      simpl. split; [|split; [exact Lv | split; [exact Ls | exact Hval]]].
      intros v. split; [apply Hre|].
      assert (Gen : forall x y, clos_refl_trans int mstep x y -> vis.[x] = stamp ->
                vis.[y] = stamp).
      { intros x y Hxy. induction Hxy as [x y Hxy | x | x y z' _ IH1 _ IH2].
        - intros Hx. destruct (Hcl x Hx) as [(t & Ht & _) | Hc]; [lia|].
          apply Hc. exact Hxy.
        - auto.
        - auto. }
      intros Hv. apply (Gen s v Hv Hms).
  Qed.
End Search.

(* ------------------------------------------------------------------ *)
(* The interval loop                                                   *)
(* ------------------------------------------------------------------ *)

Lemma count_loop_eq : forall K st xe S L m s d j vis stk acc H,
  count_loop K st xe S L m s d j vis stk acc H =
  match bdec (j <? m) with
  | left Hj =>
      let p := S.[j - 1] in
      let q := S.[j] in
      if p <? q then
        let r := dfs K st xe L p j vis.[s <- j] stk.[0 <- s] 1
                   (Zwf_well_founded 0 (meas j vis.[s <- j] 1)) in
        count_loop K st xe S L m s d (j + 1) (fst r) (snd r)
          (if (fst r).[d] =? j then acc + (q - p) else acc)
          (Acc_inv H (dec_step m j Hj))
      else
        count_loop K st xe S L m s d (j + 1) vis stk acc
          (Acc_inv H (dec_step m j Hj))
  | right _ => acc
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma unm_full : forall stamp (vis : array int),
  (forall v, vis.[v] <> stamp) -> unm stamp vis = (φ (PArray.length vis)).
Proof.
  intros stamp vis Hv. unfold unm.
  rewrite (csum_ext _ (fun _ => 1%Z)).
  - rewrite csum_const. pose proof (to_Z_bounded (PArray.length vis)). lia.
  - intros t _. destruct (vis.[of_Z (Z.of_nat t)] =? stamp) eqn:E; [|reflexivity].
    rewrite eqb_spec in E. exfalso. exact (Hv _ E).
Qed.

Definition mstepZ (xe : lock_array) (L : int) (kk : Z) (u w : int) : Prop :=
  exists t, ((φ t) < (φ L))%Z /\ (source_at xe (t)) = u /\ (target_at xe (t)) = w /\
    ((φ ((low_at xe (t)))) <= kk <= (φ ((high_at xe (t)))))%Z.

Lemma crt_iff : forall (R R' : int -> int -> Prop),
  (forall u w, R u w -> R' u w) ->
  forall x y, clos_refl_trans int R x y -> clos_refl_trans int R' x y.
Proof.
  intros R R' HR x y H. induction H as [x y H | x | x y z _ IH1 _ IH2].
  - apply rt_step. apply HR. exact H.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

Definition rangeN (p q : Z) : list N :=
  map N.of_nat (seq (Z.to_nat p) (Z.to_nat (q - p))).

Lemma rangeN_in : forall p q x, (0 <= p)%Z ->
  In x (rangeN p q) <-> (p <= Z.of_N x < q)%Z.
Proof.
  intros p q x Hp. unfold rangeN. rewrite in_map_iff. split.
  - intros (y & Ey & Hy). apply in_seq in Hy. subst x. lia.
  - intros Hx. exists (N.to_nat x). split; [lia|]. apply in_seq. lia.
Qed.

Lemma rangeN_nodup : forall p q, NoDup (rangeN p q).
Proof.
  intros p q. unfold rangeN. apply NoDup_map_inv with (f := N.to_nat).
  rewrite map_map. rewrite (map_ext _ (fun x => x)) by (intros; lia).
  rewrite map_id. apply seq_NoDup.
Qed.

Lemma rangeN_length : forall p q, List.length (rangeN p q) = Z.to_nat (q - p).
Proof. intros. unfold rangeN. rewrite length_map, length_seq. reflexivity. Qed.

Section Count.
  Variables (K st S : array int) (xe : lock_array) (L m N1 s d : int).
  Hypothesis HN1 : ((φ N1) <= 4194303)%Z.
  Hypothesis E1 : forall q, ((φ q) < (φ L))%Z -> exists i, ((φ i) < (φ L))%Z /\
    src_of K.[q] = (source_at xe (i)) /\ idx_of K.[q] = i.
  Hypothesis E2 : forall i, ((φ i) < (φ L))%Z -> exists q, ((φ q) < (φ L))%Z /\
    src_of K.[q] = (source_at xe (i)) /\ idx_of K.[q] = i.
  Hypothesis E3 : forall q1 q2, ((φ q1) <= (φ q2) < (φ L))%Z ->
    ((φ (src_of K.[q1])) <= (φ (src_of K.[q2])))%Z.
  Hypothesis E4 : forall q, ((φ q) < (φ L))%Z ->
    ((φ (st.[src_of K.[q]])) <= (φ q))%Z /\
    src_of K.[st.[src_of K.[q]]] = src_of K.[q].
  Hypothesis Hlb : forall i, ((φ i) < (φ L))%Z -> ((φ ((target_at xe (i)))) < (φ N1))%Z.
  Hypothesis Hs : ((φ s) < (φ N1))%Z.
  Hypothesis HN1pos : (0 < (φ N1))%Z.
  Hypothesis Hm : (1 <= (φ m) <= 4194303)%Z.
  Hypothesis F1 : sorted_upto S m.
  Hypothesis F2 : forall c, ((φ c) < (φ m))%Z -> (1 <= (φ (S.[c])) <= 1000000001)%Z.
  Hypothesis F4x : forall t, ((φ t) < (φ L))%Z -> exists c, ((φ c) < (φ m))%Z /\ S.[c] = (low_at xe (t)).
  Hypothesis F4y : forall t, ((φ t) < (φ L))%Z -> exists c, ((φ c) < (φ m))%Z /\
    (φ (S.[c])) = ((φ ((high_at xe (t)))) + 1)%Z.

  Definition W (x : N) : Prop :=
    clos_refl_trans int (mstepZ xe L (Z.of_N x)) s d.

  Definition CLI (j : int) (vis stk : array int) (acc : int) : Prop :=
    (1 <= (φ j) <= (φ m))%Z /\
    (φ (PArray.length vis)) = (φ N1) /\ (φ (PArray.length stk)) = (φ N1) /\
    (forall v, ((φ (vis.[v])) < (φ j))%Z) /\
    ((φ acc) <= (φ (S.[j - 1])) - 1)%Z /\
    exists ks : list N, NoDup ks /\
      (forall x, In x ks <-> (1 <= x)%N /\ (Z.of_N x < (φ (S.[j - 1])))%Z /\ W x) /\
      (φ acc) = Z.of_nat (List.length ks).

  (* no boundary strictly inside [S[j-1], S[j]) *)
  Lemma flat_interval : forall j kk, (1 <= (φ j) < (φ m))%Z ->
    ((φ (S.[j - 1])) <= kk < (φ (S.[j])))%Z ->
    forall u w, mstepZ xe L kk u w <->
                mstepZ xe L (φ (S.[j - 1])) u w.
  Proof.
    intros j kk Hj Hk u w.
    assert (Ej : (φ (j - 1)) = ((φ j) - 1)%Z) by sia.
    unfold mstepZ. split; intros (t & Ht & E1' & E2' & Hx & Hy);
      exists t; (split; [exact Ht|]); (split; [exact E1'|]); (split; [exact E2'|]);
      destruct (F4x t Ht) as (c1 & Hc1 & Ec1);
      destruct (F4y t Ht) as (c2 & Hc2 & Ec2);
      rewrite <- Ec1 in *;
      (destruct (Z_lt_le_dec (φ c1) (φ j)) as [C1 | C1];
        [pose proof (F1 c1 (j - 1) ltac:(lia)) | pose proof (F1 j c1 ltac:(lia))]);
      (destruct (Z_lt_le_dec (φ c2) (φ j)) as [C2 | C2];
        [pose proof (F1 c2 (j - 1) ltac:(lia)) | pose proof (F1 j c2 ltac:(lia))]);
      lia.
  Qed.

  Lemma count_spec_aux : forall z j vis stk acc H, gap m j = z ->
    CLI j vis stk acc ->
    exists ks : list N, NoDup ks /\
      (forall x, In x ks <-> (1 <= x)%N /\ (Z.of_N x < (φ (S.[m - 1])))%Z /\ W x) /\
      (φ (count_loop K st xe S L m s d j vis stk acc H))
      = Z.of_nat (List.length ks).
  Proof.
    intro z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
    intros j vis stk acc H Hz HI. rewrite count_loop_eq.
    destruct HI as (Hj & Lv & Ls & Hval & Hacc & ks & Nks & Iks & Aks).
    destruct (bdec (j <? m)) as [Hjm | Hjm].
    2:{ rewrite <- Bool.not_true_iff_false, ltb_spec in Hjm.
        assert (j = m) by (apply to_Z_inj; lia). subst j.
        exists ks. split; [exact Nks|]. split; [exact Iks | exact Aks]. }
    pose proof Hjm as Hjm'. rewrite ltb_spec in Hjm'. cbv zeta.
    assert (Ej : (φ (j - 1)) = ((φ j) - 1)%Z) by sia.
    assert (Ej1 : (φ (j + 1)) = ((φ j) + 1)%Z) by sia.
    assert (Ej1' : j + 1 - 1 = j) by apply add_sub1.
    set (p := S.[j - 1]). set (q := S.[j]).
    pose proof (F1 (j - 1) j ltac:(lia)) as Hpq. fold p q in Hpq.
    pose proof (F2 (j - 1) ltac:(lia)) as Bp. pose proof (F2 j Hjm') as Bq.
    fold p in Bp. fold q in Bq.
    destruct (p <? q) eqn:Cpq.
    - rewrite ltb_spec in Cpq.
      set (vis1 := vis.[s <- j]). set (stk1 := stk.[0 <- s]).
      assert (Ins : (s <? PArray.length vis) = true) by (rewrite ltb_spec; lia).
      assert (In0 : (0 <? PArray.length stk) = true) by (rewrite ltb_spec; change (φ 0) with 0%Z; lia).
      assert (M1 : forall v, vis1.[v] = j -> v = s).
      { intros v Hv. destruct (int_cases s v) as [E | E]; [symmetry; exact E|].
        unfold vis1 in Hv. rewrite aget_set_other in Hv by (intro F; apply E; rewrite F; reflexivity).
        specialize (Hval v). rewrite Hv in Hval. lia. }
      assert (Ms : vis1.[s] = j) by (apply aget_set_same; exact Ins).
      assert (HD : DInv xe L N1 p j s vis1 stk1 1).
      { split; [split|].
        - unfold vis1. rewrite alength_set. exact Lv.
        - split; [unfold stk1; rewrite alength_set; exact Ls|].
          split; [intros v Hv; rewrite (M1 v Hv); apply rt_refl|].
          split.
          { intros t Ht. change (φ 1) with 1%Z in Ht.
            assert (t = 0) by (apply to_Z_inj; change (φ 0) with 0%Z; pose proof (to_Z_bounded t); lia).
            subst t. unfold stk1. rewrite aget_set_same by exact In0. exact Ms. }
          split.
          { unfold vis1. rewrite unm_set; [ | exact Ins | ].
            - rewrite unm_full; [change (φ 1) with 1%Z; lia|].
              intros v Ev. specialize (Hval v). rewrite Ev in Hval. lia.
            - destruct (vis.[s] =? j) eqn:E; [|reflexivity].
              rewrite eqb_spec in E. specialize (Hval s). rewrite E in Hval. lia. }
          { intros v. destruct (int_cases s v) as [E | E].
            - subst v. rewrite Ms. lia.
            - unfold vis1. rewrite aget_set_other by (intro F; apply E; rewrite F; reflexivity).
              specialize (Hval v). lia. }
        - split; [exact Ms|]. intros v Hv. left. exists 0. split; [change (φ 0) with 0%Z; change (φ 1) with 1%Z; lia|].
          rewrite (M1 v Hv). unfold stk1. apply aget_set_same. exact In0. }
      destruct (dfs_spec_aux K st xe L N1 p j s HN1 E1 E2 E3 E4 Hlb _
                 vis1 stk1 1 (Zwf_well_founded 0 (meas j vis1 1)) eq_refl HD)
        as (R1 & R2 & R3 & R4).
      set (r := dfs K st xe L p j vis1 stk1 1 (Zwf_well_founded 0 (meas j vis1 1))) in *.
      (* W x on the interval is the reachability computed *)
      assert (WI : forall x, ((φ p) <= Z.of_N x < (φ q))%Z ->
                 W x <-> reach xe L p s d).
      { intros x Hx. unfold W, reach. split; apply crt_iff; intros u w Huw.
        - apply (flat_interval j (Z.of_N x) ltac:(lia) Hx). exact Huw.
        - apply (flat_interval j (Z.of_N x) ltac:(lia) Hx). exact Huw. }
      destruct ((fst r).[d] =? j) eqn:Rd.
      + rewrite eqb_spec in Rd. apply R1 in Rd.
        eapply IH; [rewrite <- Hz; apply dec_step; exact Hjm | reflexivity |].
        unfold CLI. rewrite Ej1'. fold q.
        split; [lia|]. split; [exact R2|]. split; [exact R3|].
        split; [intros v; specialize (R4 v); lia|].
        split; [sia|].
        exists (ks ++ rangeN (φ p) (φ q)). split; [|split].
        * apply NoDup_app; [exact Nks | apply rangeN_nodup |].
          intros x H1 H2. apply Iks in H1. apply rangeN_in in H2; lia.
        * intros x. rewrite in_app_iff, rangeN_in by lia. rewrite Iks. split.
          { intros [(X1 & X2 & X3) | X]; [split; [lia|]; split; [lia | exact X3]|].
            split; [lia|]. split; [lia|]. apply (WI x X). exact Rd. }
          { intros (X1 & X2 & X3). destruct (Z_lt_le_dec (Z.of_N x) (φ p)) as [C | C].
            - left. split; [exact X1|]. split; [exact C | exact X3].
            - right. lia. }
        * rewrite length_app, rangeN_length. sia.
      + eapply IH; [rewrite <- Hz; apply dec_step; exact Hjm | reflexivity |].
        unfold CLI. rewrite Ej1'. fold q.
        split; [lia|]. split; [exact R2|]. split; [exact R3|].
        split; [intros v; specialize (R4 v); lia|].
        split; [lia|].
        exists ks. split; [exact Nks|]. split; [|exact Aks].
        intros x. rewrite Iks. split.
        { intros (X1 & X2 & X3). split; [exact X1|]. split; [lia | exact X3]. }
        { intros (X1 & X2 & X3). split; [exact X1|]. split; [|exact X3].
          destruct (Z_lt_le_dec (Z.of_N x) (φ p)) as [C | C]; [exact C|].
          exfalso. apply (WI x ltac:(lia)) in X3. apply R1 in X3.
          rewrite X3, eqb_refl in Rd. discriminate. }
    - rewrite <- Bool.not_true_iff_false, ltb_spec in Cpq.
      eapply IH; [rewrite <- Hz; apply dec_step; exact Hjm | reflexivity |].
      unfold CLI. rewrite Ej1'. fold q.
      split; [lia|]. split; [exact Lv|]. split; [exact Ls|].
      split; [intros v; specialize (Hval v); lia|].
      split; [lia|].
      exists ks. split; [exact Nks|]. split; [|exact Aks].
      intros x. rewrite Iks. split; intros (X1 & X2 & X3); (split; [exact X1|]);
        (split; [lia | exact X3]).
  Qed.
End Count.

(* ------------------------------------------------------------------ *)
(* From the math side to the machine side                              *)
(* ------------------------------------------------------------------ *)

Lemma repr_len (xe : lock_array) (locks : list (lock_record N)) : repr xe locks ->
  φ (PArray.length xe) = Z.of_nat (List.length locks).
Proof. intros [Hl _]. symmetry. exact Hl. Qed.

Definition field_repr (g : lock_array -> int -> int) xe a : Prop :=
  forall t, (φ t < Z.of_nat (List.length a))%Z ->
  Z.to_N (φ (g xe t)) = list_get a (Z.to_N (φ t)).

Lemma repr_cell (g : lock_array -> int -> int) xe a : field_repr g xe a ->
  forall t, (φ t < Z.of_nat (List.length a))%Z ->
  Z.to_N (φ (g xe t)) = list_get a (Z.to_N (φ t)).
Proof. exact (fun H => H). Qed.

Lemma repr_cell_Z (g : lock_array -> int -> int) xe a : field_repr g xe a ->
  forall t, (φ t < Z.of_nat (List.length a))%Z ->
  φ (g xe t) = Z.of_N (list_get a (Z.to_N (φ t))).
Proof.
  intros H t Ht. rewrite <- (H t Ht). symmetry.
  apply Z2N.id, to_Z_bounded.
Qed.

Lemma lock_field (xe : lock_array) (locks : list (lock_record N))
    (f : lock_record N -> N) (g : lock_array -> int -> int) :
  (forall t r, repr xe.[t] r -> Z.to_N (φ (g xe t)) = f r) ->
  repr xe locks -> field_repr g xe (map f locks).
Proof.
  intros F R t Ht. rewrite length_map in Ht.
  pose proof (to_Z_bounded t) as B.
  assert (Hk : (Z.to_nat (φ t) < List.length locks)%nat).
  { apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. exact Ht. }
  destruct (proj2 R _ Hk) as (r & E & Hr). rewrite of_Z_nat_to in Hr.
  transitivity (f r); [exact (F t r Hr)|].
  unfold list_get. rewrite Z_N_nat.
  pose proof (nth_error_map f (Z.to_nat (φ t)) locks) as M.
  rewrite E in M. simpl in M. symmetry. apply nth_error_nth. exact M.
Qed.

Ltac lock_fields xe locks R :=
  pose proof (lock_field xe locks lock_source source_at (fun _ _ H => proj1 H) R) as Ra;
  pose proof (lock_field xe locks lock_target target_at (fun _ _ H => proj1 (proj2 H)) R) as Rb;
  pose proof (lock_field xe locks lock_low low_at (fun _ _ H => proj1 (proj2 (proj2 H))) R) as Rx;
  pose proof (lock_field xe locks lock_high high_at (fun _ _ H => proj2 (proj2 (proj2 H))) R) as Ry.

Lemma repr_N : forall (x : uint) (n : N), repr x n -> (φ x) = Z.of_N n.
Proof. intros x n H. unfold repr, repr_uint in H. pose proof (to_Z_bounded x). lia. Qed.

Section Bridge.
  Variables (la lb lx ly : list N) (xe : lock_array).
  Hypothesis HLa : φ (PArray.length xe) = Z.of_nat (List.length la).
  Hypothesis Ra : field_repr source_at xe la.
  Hypothesis Rb : field_repr target_at xe lb.
  Hypothesis Rx : field_repr low_at xe lx.
  Hypothesis Ry : field_repr high_at xe ly.
  Hypothesis Lb : len lb = len la.
  Hypothesis Lx : len lx = len la.
  Hypothesis Ly : len ly = len la.

  Lemma step_iff : forall x (u w : int),
    column_step la lb lx ly x (Z.to_N (φ u)) (Z.to_N (φ w)) <->
    mstepZ xe (PArray.length xe) (Z.of_N x) u w.
  Proof.
    unfold len in *.
    assert (HLb : List.length lb = List.length la) by lia.
    assert (HLx : List.length lx = List.length la) by lia.
    assert (HLy : List.length ly = List.length la) by lia.
    pose proof (lock_length_bound xe).
    intros x u w. unfold column_step, mstepZ. split.
    - intros (i & Hi & Ea & Eb & Ex). unfold len in Hi.
      set (t := of_Z (Z.of_N i)).
      assert (Et : (φ t) = Z.of_N i) by (unfold t; rewrite of_Z_spec, Z.mod_small; lia).
      assert (Nt : Z.to_N (φ t) = i) by lia.
      exists t. split; [lia|].
      pose proof (repr_cell_Z _ _ _ Ra t ltac:(lia)) as Ca.
      pose proof (repr_cell_Z _ _ _ Rb t ltac:(lia)) as Cb.
      pose proof (repr_cell_Z _ _ _ Rx t ltac:(lia)) as Cx.
      pose proof (repr_cell_Z _ _ _ Ry t ltac:(lia)) as Cy.
      rewrite Nt in Ca, Cb, Cx, Cy.
      pose proof (to_Z_bounded u). pose proof (to_Z_bounded w).
      split; [apply to_Z_inj; rewrite Ca, Ea; lia|].
      split; [apply to_Z_inj; rewrite Cb, Eb; lia|].
      rewrite Cx, Cy. lia.
    - intros (t & Ht & Ea & Eb & Ex).
      exists (Z.to_N (φ t)).
      pose proof (repr_cell _ _ _ Ra t ltac:(lia)) as Ca.
      pose proof (repr_cell _ _ _ Rb t ltac:(lia)) as Cb.
      pose proof (repr_cell_Z _ _ _ Rx t ltac:(lia)) as Cx.
      pose proof (repr_cell_Z _ _ _ Ry t ltac:(lia)) as Cy.
      split; [unfold len; lia|]. rewrite <- Ca, <- Cb, Ea, Eb.
      split; [reflexivity|]. split; [reflexivity|]. lia.
  Qed.

  Lemma walks_iff : forall x (u w : int),
    column_walks la lb lx ly x (Z.to_N (φ u)) (Z.to_N (φ w)) <->
    clos_refl_trans int (mstepZ xe (PArray.length xe) (Z.of_N x)) u w.
  Proof.
    intros x u w. unfold column_walks. split.
    - intros H. apply clos_rt_rt1n_iff in H.
      remember (Z.to_N (φ u)) as a eqn:Ea. remember (Z.to_N (φ w)) as c eqn:Ec.
      revert u w Ea Ec.
      induction H as [a | a y c Hay Hyc IH]; intros u w Ea Ec.
      + assert (u = w) by (apply to_Z_inj; pose proof (to_Z_bounded u);
                           pose proof (to_Z_bounded w); lia).
        subst. apply rt_refl.
      + destruct Hay as (i & Hi & Ea' & Eb' & Ex').
        unfold len in Hi.
        unfold len in *.
        pose proof (lock_length_bound xe).
        set (t := of_Z (Z.of_N i)).
        assert (Et : (φ t) = Z.of_N i) by (unfold t; rewrite of_Z_spec, Z.mod_small; lia).
        set (v := (target_at xe (t))).
        assert (Ev : Z.to_N (φ v) = y).
        { unfold v. rewrite (repr_cell _ _ _ Rb t ltac:(lia)).
          rewrite <- Eb'. f_equal. lia. }
        eapply rt_trans; [apply rt_step | apply (IH v w); [symmetry; exact Ev | exact Ec]].
        apply step_iff. rewrite <- Ea, Ev. exists i. split; [unfold len; lia|].
        split; [exact Ea'|]. split; [exact Eb' | exact Ex'].
    - intros H. induction H as [u w H | u | u v w _ IH1 _ IH2].
      + apply rt_step. apply step_iff. exact H.
      + apply rt_refl.
      + eapply rt_trans; eassumption.
  Qed.
End Bridge.

Lemma wB_val : wB = 9223372036854775808%Z.
Proof. reflexivity. Qed.

Lemma decode : forall a t : int, ((φ a) < 2 ^ 40)%Z -> ((φ t) < 8192)%Z ->
  src_of ((a << 13) + t) = a /\ idx_of ((a << 13) + t) = t.
Proof.
  intros a t Ha Ht. pose proof (to_Z_bounded a). pose proof (to_Z_bounded t).
  assert (E1 : (φ (a << 13)) = ((φ a) * 8192)%Z).
  { rewrite lsl_spec. change (2 ^ (φ 13))%Z with 8192%Z. apply Z.mod_small. rewrite wB_val. lia. }
  assert (E2 : (φ ((a << 13) + t)) = ((φ a) * 8192 + (φ t))%Z).
  { rewrite add_spec, E1. apply Z.mod_small. rewrite wB_val. lia. }
  assert (E3 : src_of ((a << 13) + t) = a).
  { apply to_Z_inj. unfold src_of. rewrite lsr_spec, E2. change (2 ^ (φ 13))%Z with 8192%Z.
    Z.to_euclidean_division_equations; lia. }
  split; [exact E3|].
  apply to_Z_inj. unfold idx_of. fold (src_of ((a << 13) + t)). rewrite E3.
  rewrite sub_spec, E2, E1. rewrite Z.mod_small; [lia|]. rewrite wB_val. lia.
Qed.

Lemma bnd_cells : forall (xe : lock_array) (B : array int) (L c0 c1 : int),
  ((φ L) <= 5000)%Z -> B.[0] = c0 -> B.[1] = c1 ->
  (forall t, ((φ t) < (φ L))%Z -> B.[t + t + 2] = (low_at xe (t)) /\ B.[t + t + 3] = (high_at xe (t)) + 1) ->
  forall c, ((φ c) < 2 * (φ L) + 2)%Z ->
  B.[c] = c0 \/ B.[c] = c1 \/
  exists t, ((φ t) < (φ L))%Z /\ (B.[c] = (low_at xe (t)) \/ B.[c] = (high_at xe (t)) + 1).
Proof.
  intros xe B L c0 c1 HL H0 H1 Hc c Hcl. pose proof (to_Z_bounded c).
  destruct (Z.eq_dec (φ c) 0) as [E | E].
  { left. replace c with 0 by (apply to_Z_inj; exact (eq_sym E)). exact H0. }
  destruct (Z.eq_dec (φ c) 1) as [E' | E'].
  { right; left. replace c with 1 by (apply to_Z_inj; exact (eq_sym E')). exact H1. }
  right; right. set (t := of_Z (((φ c) - 2) / 2)).
  assert (Et : (φ t) = (((φ c) - 2) / 2)%Z).
  { unfold t. rewrite of_Z_spec. apply Z.mod_small. rewrite wB_val.
    split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
  exists t. split; [rewrite Et; apply Z.div_lt_upper_bound; lia|].
  destruct (Hc t ltac:(rewrite Et; apply Z.div_lt_upper_bound; lia)) as [C2 C3].
  destruct (Z.even (φ c)) eqn:Ev.
  - left. replace c with (t + t + 2); [exact C2|].
    apply to_Z_inj. apply Z.even_spec in Ev. destruct Ev as [h Eh].
    rewrite Eh in Et. sia.
  - right. replace c with (t + t + 3); [exact C3|].
    apply to_Z_inj. assert (Od : Z.odd (φ c) = true) by (rewrite <- Z.negb_even, Ev; reflexivity).
    apply Z.odd_spec in Od. destruct Od as [h Eh].
    rewrite Eh in Et. sia.
Qed.

Local Open Scope N_scope.
Lemma lock_values locks k a b lo hi : nth_error locks (N.to_nat k) = Some (Lock a b lo hi) ->
  list_get (map lock_source locks) k = a /\ list_get (map lock_target locks) k = b /\
  list_get (map lock_low locks) k = lo /\ list_get (map lock_high locks) k = hi.
Proof.
  intros E. unfold list_get. repeat split; eapply nth_error_nth;
    rewrite nth_error_map; setoid_rewrite E; reflexivity.
Qed.

Lemma lock_index (locks : list (lock_record N)) k : k < len locks -> exists a b lo hi,
  nth_error locks (N.to_nat k) = Some (Lock a b lo hi).
Proof.
  intro H. destruct (nth_error locks (N.to_nat k)) as [[a b lo hi]|] eqn:E.
  - eauto.
  - exfalso. apply nth_error_None in E. apply (proj2 (Nat.nlt_ge _ _) E).
    apply Nat2Z.inj_lt. rewrite <- !nat_N_Z, N2Nat.id. exact (proj1 (N2Z.inj_lt _ _) H).
Qed.

Lemma lock_count (locks : list (lock_record N)) : len (map lock_source locks) = len locks.
Proof. unfold len. now rewrite length_map. Qed.

Lemma lock_bounds n b locks :
  Forall (fun lock => (1 <= lock_source lock <= n) /\ (1 <= lock_target lock <= n) /\
    lock_source lock <> lock_target lock /\
    1 <= lowest_badge lock <= highest_badge lock /\ highest_badge lock <= b) locks ->
  forall k, k < len (map lock_source locks) ->
    1 <= list_get (map lock_source locks) k <= n /\
    1 <= list_get (map lock_target locks) k <= n /\
    1 <= list_get (map lock_low locks) k <= b /\
    1 <= list_get (map lock_high locks) k <= b.
Proof.
  intro F.
  intros k K. rewrite lock_count in K. destruct (lock_index locks k K) as (a & a' & lo & hi & E).
    destruct (lock_values locks k a a' lo hi E) as (-> & -> & -> & ->).
    rewrite Forall_forall in F. specialize (F _ (nth_error_In _ _ E)).
    cbn in F. destruct F as (A & A' & Diff & [Lo Hi] & Bhi). repeat split; try assumption; lia.
Qed.

Lemma step_fields locks badge a b : column_step (map lock_source locks) (map lock_target locks) (map lock_low locks) (map lock_high locks) badge a b <-> Prelude.step locks badge a b.
Proof.
  split.
  - intros (k & K & U & V & B). rewrite lock_count in K.
    destruct (lock_index locks k K) as (c & d & lo & hi & E).
    destruct (lock_values locks k c d lo hi E) as (C & D & L & H).
    rewrite C in U. rewrite D in V. rewrite L, H in B. subst c d.
    exists lo, hi. exact (conj (nth_error_In _ _ E) B).
  - intros (lo & hi & I & B). apply In_nth_error in I as (k & E).
    assert (K : (k < List.length locks)%nat).
    { apply nth_error_Some. intro F. discriminate (eq_trans (eq_sym E) F). }
    exists (N.of_nat k). rewrite lock_count. split.
    + unfold len. apply (proj2 (N2Z.inj_lt _ _)). rewrite !nat_N_Z. now apply Nat2Z.inj_lt.
    + destruct (lock_values locks (N.of_nat k) a b lo hi ltac:(now rewrite Nat2N.id)) as (-> & -> & -> & ->). auto.
Qed.

Lemma good_fields badge_count s d locks badge : column_good badge_count s d (map lock_source locks) (map lock_target locks) (map lock_low locks) (map lock_high locks) badge <-> good badge_count s d locks badge.
Proof.
  unfold column_good, good, column_walks.
  assert (W : forall u v, clos_refl_trans N (column_step (map lock_source locks) (map lock_target locks) (map lock_low locks) (map lock_high locks) badge) u v <-> clos_refl_trans N (Prelude.step locks badge) u v).
  { intros u v. split; intro H; induction H;
      try (apply rt_step; now apply step_fields); try apply rt_refl; eapply rt_trans; eassumption. }
  now rewrite W.
Qed.
Local Close Scope N_scope.

Theorem securitybadge_core_correct :
  forall (n b s d : N) (locks : list (lock_record N))
         (xn xb xs xd : uint) (xe : lock_array),
  valid_input n b s d locks -> repr xn n -> repr xb b -> repr xs s -> repr xd d ->
  repr xe locks ->
  exists o : N, @repr uint N _ (securitybadge_core xn xb xs xd xe) o /\
    securitybadge_spec b s d locks o.
Proof.
  intros n b s d locks xn xb xs xd xe Hv Rn Rb' Rs Rd Re.
  destruct Hv as [Vn Vl Vb Vs Vd Vsd Locks _].
  pose proof (lock_bounds n b locks Locks) as Vlock.
  unfold securitybadge_spec.
  lock_fields xe locks Re.
  set (la := map lock_source locks) in *. set (lb := map lock_target locks) in *.
  set (lx := map lock_low locks) in *. set (ly := map lock_high locks) in *.
  apply repr_N in Rn, Rb', Rs, Rd.
  assert (HLa : φ (PArray.length xe) = Z.of_nat (List.length la)).
  { unfold la. rewrite length_map. exact (repr_len xe locks Re). }
  assert (VLb : List.length lb = List.length la) by (unfold lb, la; now rewrite !length_map).
  assert (VLx : List.length lx = List.length la) by (unfold lx, la; now rewrite !length_map).
  assert (VLy : List.length ly = List.length la) by (unfold ly, la; now rewrite !length_map).
  unfold len in Vl. rewrite <- (length_map lock_source locks) in Vl. fold la in Vl.
  unfold securitybadge_core. cbv zeta.
  set (L := PArray.length xe) in *.
  assert (BL : (1 <= (φ L) <= 5000)%Z) by lia.
  assert (CA : forall t, ((φ t) < (φ L))%Z ->
     (1 <= (φ ((source_at xe (t)))) <= (φ xn))%Z /\ (1 <= (φ ((target_at xe (t)))) <= (φ xn))%Z /\
     (1 <= (φ ((low_at xe (t)))) <= (φ xb))%Z /\ (1 <= (φ ((high_at xe (t)))) <= (φ xb))%Z).
  { intros t Ht. pose proof (to_Z_bounded t).
    destruct (Vlock (Z.to_N (φ t)) ltac:(unfold len; lia)) as (A1 & A2 & A4 & A5).
    rewrite (repr_cell_Z _ _ _ Ra t ltac:(lia)), (repr_cell_Z _ _ _ Rb t ltac:(lia)),
      (repr_cell_Z _ _ _ Rx t ltac:(lia)), (repr_cell_Z _ _ _ Ry t ltac:(lia)).
    lia. }
  (* the sorted keys *)
  assert (MkL : PArray.length (PArray.make L 0) = L).
  { rewrite alength_make. replace (L <=? PArray.max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec. change (φ PArray.max_length) with 4194303%Z. lia. }
  destruct (keys_loop_spec xe L _ 0 (PArray.make L 0) (Zwf_well_founded 0 (gap L 0))
              eq_refl ltac:(change (φ 0) with 0%Z; lia) MkL
              ltac:(intros t Ht; change (φ 0) with 0%Z in Ht; pose proof (to_Z_bounded t); lia))
    as [KL KC].
  set (K0 := keys_loop xe L 0 (PArray.make L 0) (Zwf_well_founded 0 (gap L 0))) in *.
  destruct (msort_spec K0) as (ML & MS & MS1 & MS2).
  set (K := msort K0) in *. rewrite KL in MS, MS1, MS2.
  assert (Dk : forall t, ((φ t) < (φ L))%Z ->
            src_of K0.[t] = (source_at xe (t)) /\ idx_of K0.[t] = t).
  { intros t Ht. rewrite (KC t Ht). apply decode; [|lia].
    destruct (CA t Ht) as (C1 & _). lia. }
  assert (E1 : forall q, ((φ q) < (φ L))%Z -> exists i, ((φ i) < (φ L))%Z /\
            src_of K.[q] = (source_at xe (i)) /\ idx_of K.[q] = i).
  { intros q Hq. destruct (MS1 q Hq) as (t & Ht & Et). exists t.
    split; [exact Ht|]. rewrite Et. apply Dk. exact Ht. }
  assert (E2 : forall i, ((φ i) < (φ L))%Z -> exists q, ((φ q) < (φ L))%Z /\
            src_of K.[q] = (source_at xe (i)) /\ idx_of K.[q] = i).
  { intros i Hi. destruct (MS2 i Hi) as (q & Hq & Eq). exists q.
    split; [exact Hq|]. rewrite <- Eq. apply Dk. exact Hi. }
  assert (E3 : forall q1 q2, ((φ q1) <= (φ q2) < (φ L))%Z ->
            ((φ (src_of K.[q1])) <= (φ (src_of K.[q2])))%Z).
  { intros q1 q2 Hq. unfold src_of. rewrite !lsr_spec. apply Z.div_le_mono; [lia|].
    apply MS. exact Hq. }
  assert (SrcB : forall q, ((φ q) < (φ L))%Z -> (1 <= (φ (src_of K.[q])) <= (φ xn))%Z).
  { intros q Hq. destruct (E1 q Hq) as (i & Hi & Ei & _). rewrite Ei.
    destruct (CA i Hi) as (C1 & _). exact C1. }
  (* the first positions *)
  assert (MkN : (φ (PArray.length (PArray.make (xn + 2) L))) = ((φ xn) + 2)%Z).
  { rewrite alength_make. replace (xn + 2 <=? PArray.max_length) with true; [sia|].
    symmetry. rewrite leb_spec. change (φ PArray.max_length) with 4194303%Z. sia. }
  pose proof (st_loop_spec K L (PArray.make (xn + 2) L)
                ltac:(intros q Hq; rewrite ltb_spec, MkN; specialize (SrcB q Hq); lia)
                _ L (PArray.make (xn + 2) L) (Zwf_well_founded 0 (φ L)) eq_refl
                ltac:(lia) eq_refl ltac:(intros q Hq; lia)) as E4.
  set (st := st_loop K L (PArray.make (xn + 2) L) (Zwf_well_founded 0 (φ L))) in *.
  (* the sorted boundaries *)
  set (m := L + L + 2).
  assert (Em : (φ m) = (2 * (φ L) + 2)%Z) by (unfold m; sia).
  assert (MkM : (φ (PArray.length (PArray.make m 0))) = (φ m)).
  { rewrite alength_make. replace (m <=? PArray.max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec. change (φ PArray.max_length) with 4194303%Z. lia. }
  assert (In0 : (0 <? PArray.length (PArray.make m 0)) = true)
    by (rewrite ltb_spec, MkM; change (φ 0) with 0%Z; lia).
  assert (In1 : (1 <? PArray.length (PArray.make m 0).[0 <- 1]) = true)
    by (rewrite alength_set, ltb_spec, MkM; change (φ 1) with 1%Z; lia).
  destruct (bnd_loop_spec xe L 1 (xb + 1) _ 0 (PArray.make m 0).[0 <- 1].[1 <- xb + 1]
              (Zwf_well_founded 0 (gap L 0)) eq_refl ltac:(lia)
              ltac:(change (φ 0) with 0%Z; lia)
              ltac:(rewrite !alength_set, MkM; exact Em)
              ltac:(rewrite aget_set_other by neq_tac;
                    apply aget_set_same; exact In0)
              ltac:(apply aget_set_same; exact In1)
              ltac:(intros t Ht; change (φ 0) with 0%Z in Ht; pose proof (to_Z_bounded t); lia))
    as (BLn & B0 & B1 & BC).
  set (B := bnd_loop xe L 0 (PArray.make m 0).[0 <- 1].[1 <- xb + 1]
              (Zwf_well_founded 0 (gap L 0))) in *.
  destruct (msort_spec B) as (SL & SS & SS1 & SS2).
  set (S := msort B) in *.
  assert (EBm : (φ (PArray.length B)) = (φ m)) by lia.
  assert (Lm : PArray.length B = m) by (apply to_Z_inj; exact EBm).
  rewrite Lm in SS, SS1, SS2.
  assert (Bv : forall c, ((φ c) < (φ m))%Z -> (1 <= (φ (B.[c])) <= (φ xb) + 1)%Z).
  { intros c Hc.
    destruct (bnd_cells xe B L 1 (xb + 1) ltac:(lia) B0 B1 BC c ltac:(lia))
      as [E | [E | (t & Ht & [E | E])]]; rewrite E.
    - change (φ 1) with 1%Z. lia.
    - sia.
    - destruct (CA t Ht) as (_ & _ & C3 & _). lia.
    - destruct (CA t Ht) as (_ & _ & _ & C4). sia. }
  assert (F2 : forall c, ((φ c) < (φ m))%Z -> (1 <= (φ (S.[c])) <= (φ xb) + 1)%Z).
  { intros c Hc. destruct (SS1 c Hc) as (c' & Hc' & E). rewrite E. apply Bv. exact Hc'. }
  assert (F4x : forall t, ((φ t) < (φ L))%Z -> exists c, ((φ c) < (φ m))%Z /\ S.[c] = (low_at xe (t))).
  { intros t Ht. destruct (BC t Ht) as [C _].
    destruct (SS2 (t + t + 2) ltac:(sia)) as (c & Hc & E). exists c.
    split; [exact Hc|]. rewrite <- E. exact C. }
  assert (F4y : forall t, ((φ t) < (φ L))%Z -> exists c, ((φ c) < (φ m))%Z /\
            (φ (S.[c])) = ((φ ((high_at xe (t)))) + 1)%Z).
  { intros t Ht. destruct (BC t Ht) as [_ C].
    destruct (SS2 (t + t + 3) ltac:(sia)) as (c & Hc & E). exists c.
    split; [exact Hc|]. rewrite <- E, C. destruct (CA t Ht) as (_ & _ & _ & C4). sia. }
  assert (S0 : (φ (S.[0])) = 1%Z).
  { destruct (SS2 0 ltac:(change (φ 0) with 0%Z; lia)) as (c & Hc & E).
    rewrite B0 in E. pose proof (SS 0 c ltac:(change (φ 0) with 0%Z; pose proof (to_Z_bounded c); lia)).
    rewrite <- E in H. change (φ 1) with 1%Z in H.
    pose proof (F2 0 ltac:(change (φ 0) with 0%Z; lia)). lia. }
  assert (Sl : (φ (S.[m - 1])) = ((φ xb) + 1)%Z).
  { destruct (SS2 1 ltac:(change (φ 1) with 1%Z; lia)) as (c & Hc & E).
    rewrite B1 in E. pose proof (SS c (m - 1) ltac:(sia)).
    rewrite <- E in H. pose proof (F2 (m - 1) ltac:(sia)). sia. }
  (* the interval loop *)
  assert (MkN1 : (φ (PArray.length (PArray.make (xn + 1) 0))) = (φ (xn + 1))).
  { rewrite alength_make. replace (xn + 1 <=? PArray.max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec. change (φ PArray.max_length) with 4194303%Z. sia. }
  assert (EN1 : (φ (xn + 1)) = ((φ xn) + 1)%Z) by sia.
  assert (HN1 : ((φ (xn + 1)) <= 4194303)%Z) by (rewrite EN1; lia).
  assert (Hlb : forall i, ((φ i) < (φ L))%Z -> ((φ ((target_at xe (i)))) < (φ (xn + 1)))%Z)
    by (intros i Hi; destruct (CA i Hi) as (_ & C2 & _); lia).
  assert (Hxs : ((φ xs) < (φ (xn + 1)))%Z) by (rewrite EN1; lia).
  assert (HN1p : (0 < (φ (xn + 1)))%Z) by (rewrite EN1; lia).
  assert (Hm1 : (1 <= (φ m) <= 4194303)%Z) by lia.
  destruct (count_spec_aux K st S xe L m (xn + 1) xs xd
              HN1 E1 E2 E3 E4 Hlb Hxs Hm1 SS
              ltac:(intros c Hc; specialize (F2 c Hc); lia) F4x F4y
              _ 1 (PArray.make (xn + 1) 0) (PArray.make (xn + 1) 0) 0
              (Zwf_well_founded 0 (gap m 1)) eq_refl)
    as (ks & Nks & Iks & Aks).
  { split; [change (φ 1) with 1%Z; lia|]. split; [exact MkN1|]. split; [exact MkN1|].
    split; [intros v; rewrite aget_make; change (φ 0) with 0%Z; change (φ 1) with 1%Z; lia|].
    replace (1 - 1) with 0 by reflexivity. rewrite S0.
    split; [change (φ 0) with 0%Z; lia|].
    exists []. split; [constructor|]. split; [|reflexivity].
    intros x. simpl. lia. }
  exists (N.of_nat (List.length ks)). split.
  - unfold repr, repr_uint. rewrite Aks. lia.
  - exists ks. split; [exact Nks|]. split; [|reflexivity].
    intros x. rewrite <- good_fields. fold la lb lx ly. rewrite Iks. unfold column_good, W.
    assert (Es : s = Z.to_N (φ xs)) by lia. assert (Ed : d = Z.to_N (φ xd)) by lia.
    rewrite Es, Ed, (walks_iff la lb lx ly xe HLa Ra Rb Rx Ry).
    + rewrite Sl. fold L.
      split.
      * intros (X1 & X2 & X3). split; [lia | exact X3].
      * intros (X1 & X3). split; [lia|]. split; [lia | exact X3].
    + unfold len. rewrite VLb. reflexivity.
    + unfold len. rewrite VLx. reflexivity.
    + unfold len. rewrite VLy. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The spec's items, at top level                                      *)
(* ------------------------------------------------------------------ *)

Definition securitybadge : uint -> uint -> uint -> uint -> lock_array -> uint := securitybadge_impl.
Elpi complexity securitybadge.
Definition securitybadge_correct := securitybadge_core_correct.

(* ================================================================== *)
(* Cost                                                                *)
(* ================================================================== *)

(* The cost translations are next to the definitions (Elpi complexity:
   sumbool, bdec, andb, negb, fst, snd, merge, mid_of, pass, sort_loop,
   msort, src_of, idx_of, keys_loop, st_loop, bnd_loop, scan, dfs,
   count_loop, securitybadge_core, securitybadge_impl, securitybadge).
   Each loop's cost twin hides its fix under the layers of its arguments;
   [cost_fix_def] names that fix (merge_F, ..., count_loop_F, plain
   definitions, no *_cost) so that cost_simpl unfolds it once with its
   recursive calls folded.  Loop bounds (by induction on a nat bound of
   the measure): merge <= 100 mgap + 30, pass <= 300 (m - lo) + 30,
   sort_loop <= k (300 m + 100) + 30 when m <= 2^k w, msort <=
   (log2 m + 1)(300 m + 100) + 60, keys_loop / st_loop / bnd_loop <=
   100 L + 30, scan from p <= 200 cnt_from + 40 (the keys of room u from
   p on), dfs <= 300 Pot + 30 with the potential Pot = SW + Uv + 2 unm
   (stack weight: 1 + the keys of each stacked room; Uv: the keys whose
   room is unvisited; unm: the unvisited rooms), each push lowering Pot
   by one and each pop paying for its scan; count_loop <= (m - j)
   ((2 L + 2 N1 + 1) 300 + 300) + 30; securitybadge_core <=
   20000 (L + 1)(n + L + log2 L + 1) + 20000. *)

From elpi Require Import elpi.
From Stdlib Require Import Arith.
From KattisLib Require Import Cost.
Open Scope uint63_scope.
Arguments to_Z : simpl never.

Arguments gap : simpl never.
Arguments mgap : simpl never.
Arguments meas : simpl never.

Ltac gen_bound T X L :=
  let Hc := fresh "Hc" in
  pose proof (L : (@cost T X <= _)%nat) as Hc;
  abstract_bound_charge Hc (@cost T X).

Ltac zl := repeat match goal with |- context [@cost ?T ?X] =>
  change (@cost T X) with 0%nat end.

Lemma bdec_time b (w : bool_cost stepsCM b) : (cost (bdec_cost stepsCM b w) <= 2)%nat.
Proof. destruct w; cbv [bdec_cost]; cbn; lia. Qed.
Lemma negb_time b (w : bool_cost stepsCM b) : (cost (negb_cost stepsCM b w) <= 2)%nat.
Proof. destruct w; cbv [negb_cost]; cbn; lia. Qed.
Lemma andb_time b (w : bool_cost stepsCM b) c cC : (cost (extract (andb_cost stepsCM b w) c cC) <= 2)%nat.
Proof. destruct w; cbv [andb_cost]; cbn; lia. Qed.
Lemma src_of_time k kC : (cost (src_of_cost stepsCM k kC) <= 3)%nat.
Proof. cbv [src_of_cost]; cost_simpl. lia. Qed.
Lemma idx_of_time k kC : (cost (idx_of_cost stepsCM k kC) <= 10)%nat.
Proof. cbv [idx_of_cost]; cost_simpl. lia. Qed.
Lemma mid_of_time m mC w wC lo loC : (cost (extract (extract (mid_of_cost stepsCM m mC) w wC) lo loC) <= 10)%nat.
Proof. cbv [mid_of_cost]; cost_simpl. cost_destruct (w <? m - lo); cost_simpl; lia. Qed.

Elpi Command cost_fix_def.
Elpi Accumulate lp:{{
  pred find-fix i:term, o:term.
  find-fix (fix _ _ _ _ as F) F :- !.
  find-fix (fun _ _ B) F :- pi x\ find-fix (B x) F, !.
  find-fix (app L) F :- std.mem L T, find-fix T F, !.
  find-fix (let _ _ V B) F :- (find-fix V F ; pi x\ find-fix (B x) F), !.
  main [str Name, str C] :-
    coq.locate C (const K), coq.env.const K (some (fun _ _ Bo)) _,
    coq.locate "stepsCM" GR, T = Bo (global GR),
    find-fix T F, std.assert-ok! (coq.typecheck F Ty) "ill-typed",
    coq.env.add-const Name F Ty _ _.
}}.
Elpi cost_fix_def "merge_F" "merge_cost".
Elpi cost_fix_def "pass_F" "pass_cost".
Elpi cost_fix_def "sort_loop_F" "sort_loop_cost".
Elpi cost_fix_def "keys_loop_F" "keys_loop_cost".
Elpi cost_fix_def "st_loop_F" "st_loop_cost".
Elpi cost_fix_def "bnd_loop_F" "bnd_loop_cost".
Elpi cost_fix_def "scan_F" "scan_cost".
Elpi cost_fix_def "dfs_F" "dfs_cost".
Elpi cost_fix_def "count_loop_F" "count_loop_cost".

Ltac head_of t := match t with ?f _ => head_of f | _ => t end.

(* the costs of a call of F in the goal, bounded by tac, generalized *)
Ltac gen_call F B tac :=
  match goal with |- context [@cost ?T ?X] =>
    let h := head_of X in constr_eq h F;
    let Hc := fresh "Hc" in
    assert (Hc : (@cost T X <= B)%nat) by tac;
    abstract_bound_charge Hc (@cost T X) end.

Ltac prim_simpl :=
  repeat match goal with |- context [@cost ?T ?X] =>
    lazymatch X with
    | set_cost _ _ _ => change (@cost T X) with 0%nat
    | extract (set_cost _ _ _) _ _ => change (@cost T X) with 0%nat
    | extract (extract (set_cost _ _ _) _ _) _ _ => change (@cost T X) with 0%nat
    | extract (extract (extract (set_cost _ _ _) _ _) _ _) _ _ => change (@cost T X) with 1%nat
    | make_cost _ _ _ => change (@cost T X) with 0%nat
    | extract (make_cost _ _ _) _ _ => change (@cost T X) with 0%nat
    | extract (extract (make_cost _ _ _) ?len _) _ _ =>
        let H := fresh "Hmake" in
        cost_bound X using cost_array_make_saturated_le as H;
        match type of H with (?charge <= _)%nat =>
          change (charge <= 1 + Z.to_nat (φ len))%nat in H end
    end end.

Ltac gen_small :=
  repeat match goal with |- context [@cost ?T ?X] =>
    lazymatch X with
    | bdec_cost stepsCM ?b ?w => gen_bound T X (bdec_time b w)
    | negb_cost stepsCM ?b ?w => gen_bound T X (negb_time b w)
    | andb_cost stepsCM ?b ?w => change (@cost T X) with 0%nat
    | extract (andb_cost stepsCM ?b ?w) ?c ?cC => gen_bound T X (andb_time b w c cC)
    | src_of_cost stepsCM ?k ?kC => gen_bound T X (src_of_time k kC)
    | idx_of_cost stepsCM ?k ?kC => gen_bound T X (idx_of_time k kC)
    | mid_of_cost stepsCM ?m ?mC => change (@cost T X) with 0%nat
    | extract (mid_of_cost stepsCM ?m ?mC) ?w ?wC => change (@cost T X) with 0%nat
    | extract (extract (mid_of_cost stepsCM ?m ?mC) ?w ?wC) ?l ?lC => gen_bound T X (mid_of_time m mC w wC l lC)
    end end.

Ltac bdestruct b :=
  let HB := fresh "HB" in
  pose proof (bdec_time b (bool_w b)) as HB;
  unfold bool_w in HB;
  let e := fresh "e" in let ew := fresh "ew" in
  cost_destruct_witness (bdec b) as [e ew | e ew]; cost_peel.

Lemma mgap_nonneg mid hi i j : (0 <= mgap mid hi i j)%Z.
Proof. unfold mgap. lia. Qed.
Lemma mgap_i mid hi i j : (i <? mid) = true -> (Z.to_nat (mgap mid hi (i + 1) j) < Z.to_nat (mgap mid hi i j))%nat.
Proof. intros H. pose proof (mdec_i mid hi i j H) as X. unfold Zwf in X. pose proof (mgap_nonneg mid hi (i + 1) j). pose proof (mgap_nonneg mid hi i (j + 1)). lia. Qed.
Lemma mgap_j mid hi i j : (j <? hi) = true -> (Z.to_nat (mgap mid hi i (j + 1)) < Z.to_nat (mgap mid hi i j))%nat.
Proof. intros H. pose proof (mdec_j mid hi i j H) as X. unfold Zwf in X. pose proof (mgap_nonneg mid hi (i + 1) j). pose proof (mgap_nonneg mid hi i (j + 1)). lia. Qed.

Lemma merge_F_time : forall n src srcC mid midC hi hiC i iC j jC k kC dst dstC H HC,
  (Z.to_nat (mgap mid hi i j) <= n)%nat ->
  (cost (merge_F src srcC mid midC hi hiC i iC j jC k kC dst dstC H HC) <= n * 100 + 30)%nat.
Proof.
  induction n as [|n IH]; intros src srcC mid midC hi hiC i iC j jC k kC dst dstC [g] HC Hn.
  all: cost_simpl.
  all: bdestruct (i <? mid).
  all: bdestruct (j <? hi).
  all: try (pose proof (mgap_i mid hi i j e); lia).
  all: try (pose proof (mgap_j mid hi i j e); lia).
  all: try (pose proof (mgap_j mid hi i j e0); lia).
  all: try (cost_destruct (src.[i] <=? src.[j]); cost_simpl).
  all: prim_simpl; gen_small.
  all: try (gen_call merge_F (n * 100 + 30)%nat ltac:(apply IH;
     first [pose proof (mgap_i mid hi i j e); lia | pose proof (mgap_j mid hi i j e0); lia | pose proof (mgap_j mid hi i j e); lia])).
  all: lia.
Qed.

Lemma merge_time src srcC mid midC hi hiC i iC j jC k kC dst dstC H HC :
  (cost (extract (extract (extract (extract (extract (extract (extract (merge_cost stepsCM src srcC) mid midC) hi hiC) i iC) j jC) k kC) dst dstC) H HC) <= Z.to_nat (mgap mid hi i j) * 100 + 30)%nat.
Proof. exact (merge_F_time _ src srcC mid midC hi hiC i iC j jC k kC dst dstC H HC (le_n _)). Qed.

Ltac gen_merge := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with extract (extract (extract (extract (extract (extract (extract (merge_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC) ?f ?fC) ?g ?gC) ?h ?hC =>
    gen_bound T X (merge_time a aC b bC c cC d dC e eC f fC g gC h hC) end end.

Lemma gap_nonneg_to m lo : (φ lo <= φ m)%Z -> Z.to_nat (gap m lo) = Z.to_nat (φ m - φ lo).
Proof. intros. unfold gap. reflexivity. Qed.

Lemma gap_pos m lo : (lo <? m) = true -> (0 < Z.to_nat (gap m lo))%nat.
Proof. intros H. rewrite ltb_spec in H. unfold gap. lia. Qed.

Lemma gap_wf_le a b n : Zwf 0 a b -> (Z.to_nat b <= S n)%nat -> (Z.to_nat a <= n)%nat.
Proof. unfold Zwf. lia. Qed.

Lemma pass_arith m w lo : (lo <? m) = true -> (0 <? w) = true ->
  (Z.to_nat (mgap (mid_of m w lo) (mid_of m w (mid_of m w lo)) lo (mid_of m w lo))
   + Z.to_nat (gap m (mid_of m w (mid_of m w lo))) = Z.to_nat (gap m lo))%nat /\
  (1 <= Z.to_nat (mgap (mid_of m w lo) (mid_of m w (mid_of m w lo)) lo (mid_of m w lo)))%nat.
Proof.
  intros H1 H2. rewrite ltb_spec in H1, H2. change (φ 0) with 0%Z in H2.
  pose proof (mid_of_val m w lo ltac:(lia)) as E1.
  pose proof (mid_of_val m w (mid_of m w lo) ltac:(lia)) as E2.
  unfold mgap, gap. rewrite E2, E1. rewrite E1 in E2. clear E1 E2.
  pose proof (to_Z_bounded lo). pose proof (to_Z_bounded w). pose proof (to_Z_bounded m). lia.
Qed.

Lemma pass_F_time : forall n src srcC m mC w wC lo loC dst dstC Hw HwC H HC,
  (Z.to_nat (gap m lo) <= n)%nat ->
  (cost (pass_F src srcC m mC w wC lo loC dst dstC Hw HwC H HC) <= Z.to_nat (gap m lo) * 300 + 30)%nat.
Proof.
  induction n as [|n IH]; intros src srcC m mC w wC lo loC dst dstC Hw HwC [g] HC Hn.
  all: cost_simpl.
  all: bdestruct (lo <? m).
  all: try (exfalso; pose proof (gap_pos m lo e); lia).
  all: try lia.
  all: zl; gen_small; gen_merge.
  all: match goal with |- context [@cost ?T (pass_F _ _ _ _ _ _ ?hi _ _ _ _ _ _ _)] =>
    gen_call pass_F (Z.to_nat (gap m hi) * 300 + 30)%nat
      ltac:(apply IH; exact (gap_wf_le _ _ _ (pdec m w lo Hw e) Hn)) end.
  all: destruct (pass_arith m w lo e Hw). 
  all: lia.
Qed.

Definition zn (x : int) : nat := Z.to_nat (φ x).
Arguments zn : simpl never.

Ltac gen_pass := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with extract (extract (extract (extract (extract (extract (pass_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC) ?f ?fC) ?g ?gC =>
    gen_bound T X (pass_F_time _ a aC b bC c cC d dC e eC f fC g gC (le_n _)) end end.

Lemma gap0 m : Z.to_nat (gap m 0) = zn m.
Proof. unfold gap, zn. change (φ 0) with 0%Z. rewrite Z.sub_0_r. reflexivity. Qed.

Lemma sort_arith m w k : (m <=? PArray.max_length) = true -> (w <? m) = true ->
  (zn m <= 2 ^ S k * zn w)%nat -> (zn m <= 2 ^ k * zn (w + w))%nat.
Proof.
  intros Hm Hw H. unfold zn in *. rewrite leb_spec in Hm. rewrite ltb_spec in Hw.
  change (φ PArray.max_length) with 4194303%Z in Hm.
  assert (E : φ (w + w) = (2 * φ w)%Z).
  { rewrite add_spec. rewrite Z.mod_small; [lia|]. pose proof (to_Z_bounded w). lia. }
  rewrite E. rewrite Nat.pow_succ_r' in H. pose proof (to_Z_bounded w).
  replace (Z.to_nat (2 * φ w)) with (2 * Z.to_nat (φ w))%nat by lia. lia.
Qed.

Lemma sort_contra m w : (w <? m) = true -> (zn m <= 2 ^ 0 * zn w)%nat -> False.
Proof. intros H1 H2. unfold zn in *. rewrite ltb_spec in H1. simpl in H2. lia. Qed.

Lemma sort_loop_F_time : forall k m mC w wC src srcC dst dstC Hm HmC Hw HwC H HC,
  (zn m <= 2 ^ k * zn w)%nat ->
  (cost (sort_loop_F m mC w wC src srcC dst dstC Hm HmC Hw HwC H HC) <= k * (zn m * 300 + 100) + 30)%nat.
Proof.
  induction k as [|k IH]; intros m mC w wC src srcC dst dstC Hm HmC Hw HwC [g] HC Hk.
  all: cost_simpl.
  all: bdestruct (w <? m).
  all: try (exfalso; exact (sort_contra m w e Hk)).
  all: try lia.
  all: zl; gen_small; gen_pass.
  all: rewrite ?gap0 in *.
  all: gen_call sort_loop_F (k * (zn m * 300 + 100) + 30)%nat
      ltac:(apply IH; exact (sort_arith m w k Hm e Hk)).
  all: lia.
Qed.

Lemma log2_cover m : (m <= 2 ^ (Nat.log2 m + 1) * 1)%nat.
Proof.
  rewrite Nat.mul_1_r. destruct m as [|m]; [simpl; lia|].
  pose proof (Nat.log2_spec (S m) ltac:(lia)) as [_ H]. rewrite Nat.add_1_r. lia.
Qed.

Lemma msort_time a aC :
  (cost (msort_cost stepsCM a aC) <= (Nat.log2 (zn (PArray.length a)) + 1) * (zn (PArray.length a) * 300 + 100) + zn (PArray.length a) + 60)%nat.
Proof.
  unfold msort_cost. cost_simpl.
  zl. prim_simpl.
  match goal with |- context [@cost ?T ?X] =>
  lazymatch X with extract (extract (extract (extract (extract (extract (sort_loop_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC) ?f ?fC) ?g ?gC =>
    gen_bound T X (sort_loop_F_time (Nat.log2 (zn a) + 1) a aC b bC c cC d dC e eC f fC g gC (log2_cover (zn a))) end end.
  unfold zn in *. lia.
Qed.

Fixpoint fsum (f : Z -> Z) (a : Z) (c : nat) : Z :=
  match c with
  | O => 0%Z
  | S c' => (f a + fsum f (a + 1) c')%Z
  end.

Lemma fsum_nonneg f a c : (forall x, 0 <= f x)%Z -> (0 <= fsum f a c)%Z.
Proof. intros Hf. revert a. induction c as [|c IH]; intros a; simpl; [lia|]. specialize (Hf a). specialize (IH (a + 1)%Z). lia. Qed.

Lemma fsum_le1 f a c : (forall x, f x <= 1)%Z -> (fsum f a c <= Z.of_nat c)%Z.
Proof. intros Hf. revert a. induction c as [|c IH]; intros a; simpl; [lia|]. specialize (Hf a). specialize (IH (a + 1)%Z). lia. Qed.

Lemma fsum_ext f g a c : (forall x, (a <= x < a + Z.of_nat c)%Z -> f x = g x) -> fsum f a c = fsum g a c.
Proof.
  revert a. induction c as [|c IH]; intros a E; simpl; [reflexivity|].
  rewrite (E a) by lia. rewrite (IH (a + 1)%Z) by (intros x Hx; apply E; lia). reflexivity.
Qed.

Lemma fsum_sub f g h a c : (forall x, f x = g x - h x)%Z -> fsum f a c = (fsum g a c - fsum h a c)%Z.
Proof. intros E. revert a. induction c as [|c IH]; intros a; simpl; [reflexivity|]. rewrite E, IH. lia. Qed.

Lemma fsum_last f a c : fsum f a (S c) = (fsum f a c + f (a + Z.of_nat c))%Z.
Proof.
  revert a. induction c as [|c IH]; intros a.
  - simpl. rewrite !Z.add_0_r. lia.
  - remember (S c) as c'. simpl. subst c'. rewrite IH.
    replace (a + Z.of_nat (S c))%Z with (a + 1 + Z.of_nat c)%Z by lia. simpl. lia.
Qed.

Lemma fsum_app f a c1 c2 : fsum f a (c1 + c2) = (fsum f a c1 + fsum f (a + Z.of_nat c1) c2)%Z.
Proof.
  revert a. induction c1 as [|c1 IH]; intros a; simpl.
  - rewrite Z.add_0_r. reflexivity.
  - rewrite IH. replace (a + 1 + Z.of_nat c1)%Z with (a + Z.pos (Pos.of_succ_nat c1))%Z by lia. lia.
Qed.

Definition cnt_from (K : array int) (L u p : int) : Z :=
  fsum (fun q => if src_of K.[of_Z q] =? u then 1%Z else 0%Z) (φ p) (Z.to_nat (φ L - φ p)).
Definition cnt (K : array int) (L u : int) : Z := cnt_from K L u 0.
Definition Uv (K : array int) (L stamp : int) (vis : array int) : Z :=
  fsum (fun q => if vis.[src_of K.[of_Z q]] =? stamp then 0%Z else 1%Z) 0 (Z.to_nat (φ L)).
Definition SW (K : array int) (L : int) (stk : array int) (sp : int) : Z :=
  fsum (fun i => 1 + cnt K L stk.[of_Z i])%Z 0 (Z.to_nat (φ sp)).
Definition Pot (K : array int) (L stamp : int) (vis stk : array int) (sp : int) : Z :=
  (SW K L stk sp + Uv K L stamp vis + 2 * unm stamp vis)%Z.

Lemma cnt_from_nonneg K L u p : (0 <= cnt_from K L u p)%Z.
Proof. apply fsum_nonneg. intros x. destruct (_ =? _); lia. Qed.

Lemma cnt_nonneg K L u : (0 <= cnt K L u)%Z.
Proof. apply cnt_from_nonneg. Qed.

Lemma cnt_le K L u : (cnt K L u <= φ L)%Z.
Proof.
  unfold cnt, cnt_from. change (φ 0) with 0%Z. rewrite Z.sub_0_r.
  eapply Z.le_trans; [apply fsum_le1; intros x; destruct (_ =? _); lia|].
  pose proof (to_Z_bounded L). lia.
Qed.

Lemma cnt_from_le K L u p : (cnt_from K L u p <= cnt K L u)%Z.
Proof.
  unfold cnt, cnt_from. change (φ 0) with 0%Z. rewrite Z.sub_0_r.
  pose proof (to_Z_bounded L). pose proof (to_Z_bounded p).
  destruct (Z_le_gt_dec (φ p) (φ L)) as [Hle | Hgt].
  - replace (Z.to_nat (φ L)) with (Z.to_nat (φ p) + Z.to_nat (φ L - φ p))%nat by lia.
    rewrite fsum_app. rewrite Z2Nat.id by lia. rewrite ?Z.add_0_l.
    match goal with |- (_ <= ?A + _)%Z => assert (0 <= A)%Z by (apply fsum_nonneg; intros x; destruct (_ =? _); lia) end.
    lia.
  - replace (Z.to_nat (φ L - φ p)) with O by lia. simpl.
    apply fsum_nonneg; intros x; destruct (_ =? _); lia.
Qed.

Lemma succ_val (p L : int) : (φ p < φ L)%Z -> φ (p + 1) = (φ p + 1)%Z.
Proof.
  intros H. rewrite add_spec. change (φ 1) with 1%Z. rewrite Z.mod_small; [lia|].
  pose proof (to_Z_bounded L). pose proof (to_Z_bounded p). lia.
Qed.

Lemma cnt_from_step K L u p : (φ p < φ L)%Z ->
  cnt_from K L u p = ((if (src_of K.[p] =? u)%uint63 then 1 else 0) + cnt_from K L u (p + 1))%Z.
Proof.
  intros H. unfold cnt_from. rewrite (succ_val p L H).
  replace (Z.to_nat (φ L - φ p)) with (S (Z.to_nat (φ L - (φ p + 1)))) by lia.
  simpl. rewrite of_to_Z. reflexivity.
Qed.

Lemma Uv_nonneg K L stamp vis : (0 <= Uv K L stamp vis)%Z.
Proof. apply fsum_nonneg. intros x. destruct (_ =? _); lia. Qed.

Lemma Uv_le K L stamp vis : (Uv K L stamp vis <= φ L)%Z.
Proof.
  unfold Uv. eapply Z.le_trans; [apply fsum_le1; intros x; destruct (_ =? _); lia|].
  pose proof (to_Z_bounded L). lia.
Qed.

Lemma Uv_set K L stamp (vis : array int) v :
  (v <? PArray.length vis) = true -> (vis.[v] =? stamp) = false ->
  Uv K L stamp vis.[v <- stamp] = (Uv K L stamp vis - cnt K L v)%Z.
Proof.
  intros Hv Hs. unfold Uv, cnt, cnt_from. change (φ 0) with 0%Z. rewrite Z.sub_0_r.
  apply fsum_sub. intros x. destruct (int_cases (src_of K.[of_Z x]) v) as [E | E].
  - rewrite E, aget_set_same by exact Hv. rewrite eqb_refl, Hs, eqb_refl. lia.
  - rewrite aget_set_other by (intro F; apply E; rewrite F; reflexivity).
    replace (src_of K.[of_Z x] =? v) with false.
    + lia.
    + symmetry. rewrite <- Bool.not_true_iff_false, eqb_spec. intro F. apply E. rewrite F. reflexivity.
Qed.

Lemma SW_nonneg K L stk sp : (0 <= SW K L stk sp)%Z.
Proof. apply fsum_nonneg. intros x. pose proof (cnt_nonneg K L stk.[of_Z x]). lia. Qed.

Lemma SW_push K L (stk : array int) sp v :
  (sp <? PArray.length stk) = true ->
  SW K L stk.[sp <- v] (sp + 1) = (SW K L stk sp + 1 + cnt K L v)%Z.
Proof.
  intros Hsp. pose proof Hsp as Hsp'. rewrite ltb_spec in Hsp'. unfold SW.
  rewrite (succ_val sp (PArray.length stk) Hsp').
  pose proof (to_Z_bounded sp).
  replace (Z.to_nat (φ sp + 1)) with (S (Z.to_nat (φ sp))) by lia.
  rewrite fsum_last. rewrite Z2Nat.id by lia. rewrite ?Z.add_0_l.
  rewrite of_to_Z, aget_set_same by exact Hsp.
  rewrite (fsum_ext _ (fun i => 1 + cnt K L stk.[of_Z i])%Z); [lia|].
  intros x Hx. rewrite aget_set_other; [reflexivity|].
  intros F. rewrite F in Hx. rewrite of_Z_spec in Hx. rewrite Z.mod_small in Hx; lia.
Qed.

Lemma SW_pop K L (stk : array int) sp :
  (0 <? sp) = true ->
  SW K L stk sp = (SW K L stk (sp - 1) + 1 + cnt K L stk.[sp - 1])%Z.
Proof.
  intros H. rewrite ltb_spec in H. change (φ 0) with 0%Z in H. unfold SW.
  assert (E : φ (sp - 1) = (φ sp - 1)%Z).
  { rewrite sub_spec. change (φ 1) with 1%Z. rewrite Z.mod_small; [lia|]. pose proof (to_Z_bounded sp). lia. }
  rewrite E. replace (Z.to_nat (φ sp)) with (S (Z.to_nat (φ sp - 1))) by lia.
  rewrite fsum_last. rewrite Z2Nat.id by lia. rewrite ?Z.add_0_l.
  replace (of_Z (φ sp - 1)) with (sp - 1); [lia|].
  rewrite <- E. rewrite of_to_Z. reflexivity.
Qed.

Lemma csum_le1 f c : (forall t, f t <= 1)%Z -> (csum f c <= Z.of_nat c)%Z.
Proof. intros H. induction c as [|c IH]; cbn [csum]; [simpl; lia|rewrite Nat2Z.inj_succ]. specialize (H c). lia. Qed.

Lemma csum_le_minus f c v : (v < c)%nat -> f v = 0%Z -> (forall t, f t <= 1)%Z -> (csum f c <= Z.of_nat c - 1)%Z.
Proof.
  intros Hv Hf H1. induction c as [|c IH]; [lia|]. cbn [csum]. rewrite Nat2Z.inj_succ.
  destruct (Nat.eq_dec c v) as [-> | Ne].
  - rewrite Hf. pose proof (csum_le1 f v H1). lia.
  - pose proof (H1 c). specialize (IH ltac:(lia)). lia.
Qed.

Lemma unm_le stamp vis : (unm stamp vis <= φ (PArray.length vis))%Z.
Proof.
  unfold unm. eapply Z.le_trans; [apply csum_le1; intros t; destruct (_ =? _); lia|].
  pose proof (to_Z_bounded (PArray.length vis)). lia.
Qed.

Lemma unm_set_le stamp (vis : array int) v : (v <? PArray.length vis) = true ->
  (unm stamp vis.[v <- stamp] <= φ (PArray.length vis) - 1)%Z.
Proof.
  intros Hv. unfold unm. rewrite alength_set.
  pose proof Hv as Hv'. rewrite ltb_spec in Hv'. pose proof (to_Z_bounded v).
  eapply Z.le_trans; [apply (csum_le_minus _ _ (Z.to_nat (φ v)))|].
  - lia.
  - cbv beta. rewrite of_Z_nat_to, aget_set_same, eqb_refl by exact Hv. reflexivity.
  - intros t. destruct (_ =? _); lia.
  - pose proof (to_Z_bounded (PArray.length vis)). lia.
Qed.

Lemma scan_pot_aux : forall K xe L u k stamp z p vis stk sp H,
  gap L p = z ->
  (φ sp + unm stamp vis <= φ (PArray.length stk))%Z ->
  let r := scan K xe L u k stamp p vis stk sp H in
  (φ (snd r) + unm stamp (fst (fst r)) <= φ (PArray.length (snd (fst r))))%Z /\
  PArray.length (snd (fst r)) = PArray.length stk /\
  PArray.length (fst (fst r)) = PArray.length vis /\
  (Pot K L stamp (fst (fst r)) (snd (fst r)) (snd r) <= Pot K L stamp vis stk sp)%Z.
Proof.
  intros K xe L u k stamp z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros p vis stk sp H Hz Hinv. cbv zeta.
  rewrite scan_eq. destruct (bdec (p <? L)) as [Hp | Hp]; [ | simpl; lia].
  cbv zeta. destruct (src_of K.[p] =? u); [ | simpl; lia].
  destruct (((low_at xe (idx_of K.[p])) <=? k) && (k <=? (high_at xe (idx_of K.[p])))
            && negb (vis.[(target_at xe (idx_of K.[p]))] =? stamp)
            && ((target_at xe (idx_of K.[p])) <? PArray.length vis)) eqn:E.
  - rewrite !Bool.andb_true_iff, Bool.negb_true_iff in E.
    destruct E as [[[_ _] E1] E2].
    set (v := (target_at xe (idx_of K.[p]))) in *.
    pose proof (unm_pos stamp vis v E2 E1) as Up.
    pose proof (unm_set stamp vis v E2 E1) as Us.
    pose proof (to_Z_bounded sp).
    assert (Insp : (sp <? PArray.length stk) = true) by (rewrite ltb_spec; lia).
    pose proof Insp as Insp'. rewrite ltb_spec in Insp'.
    pose proof (succ_val sp (PArray.length stk) Insp') as Esp.
    assert (Hinv' : (φ (sp + 1) + unm stamp vis.[v <- stamp] <= φ (PArray.length stk.[sp <- v]))%Z).
    { rewrite alength_set, Esp, Us. lia. }
    pose proof (IH (gap L (p + 1)) ltac:(rewrite <- Hz; apply (dec_step L p Hp)) (p + 1)
      vis.[v <- stamp] stk.[sp <- v] (sp + 1) (Acc_inv H (dec_step L p Hp)) eq_refl Hinv')
      as (I1 & I2 & I3 & I4).
    rewrite alength_set in I2, I3.
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|].
    eapply Z.le_trans; [exact I4|].
    unfold Pot. rewrite SW_push by exact Insp. rewrite Uv_set by assumption. rewrite Us. lia.
  - exact (IH (gap L (p + 1)) ltac:(rewrite <- Hz; apply (dec_step L p Hp)) (p + 1)
      vis stk sp (Acc_inv H (dec_step L p Hp)) eq_refl Hinv).
Qed.

Lemma scan_pot : forall K xe L u k stamp p vis stk sp H,
  (φ sp + unm stamp vis <= φ (PArray.length stk))%Z ->
  let r := scan K xe L u k stamp p vis stk sp H in
  (φ (snd r) + unm stamp (fst (fst r)) <= φ (PArray.length (snd (fst r))))%Z /\
  PArray.length (snd (fst r)) = PArray.length stk /\
  PArray.length (fst (fst r)) = PArray.length vis /\
  (Pot K L stamp (fst (fst r)) (snd (fst r)) (snd r) <= Pot K L stamp vis stk sp)%Z.
Proof. intros. eapply scan_pot_aux; [reflexivity | assumption]. Qed.

Lemma scan_len_aux : forall K xe L u k stamp z p vis stk sp H,
  gap L p = z ->
  let r := scan K xe L u k stamp p vis stk sp H in
  PArray.length (snd (fst r)) = PArray.length stk /\
  PArray.length (fst (fst r)) = PArray.length vis.
Proof.
  intros K xe L u k stamp z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros p vis stk sp H Hz. cbv zeta.
  rewrite scan_eq. destruct (bdec (p <? L)) as [Hp | Hp]; [ | simpl; auto].
  cbv zeta. destruct (src_of K.[p] =? u); [ | simpl; auto].
  destruct (_ && _).
  - pose proof (IH (gap L (p + 1)) ltac:(rewrite <- Hz; apply (dec_step L p Hp)) (p + 1)
      vis.[(target_at xe (idx_of K.[p])) <- stamp] stk.[sp <- (target_at xe (idx_of K.[p]))] (sp + 1) (Acc_inv H (dec_step L p Hp)) eq_refl)
      as (I1 & I2).
    rewrite alength_set in I1, I2. auto.
  - exact (IH (gap L (p + 1)) ltac:(rewrite <- Hz; apply (dec_step L p Hp)) (p + 1)
      vis stk sp (Acc_inv H (dec_step L p Hp)) eq_refl).
Qed.

Lemma dfs_len_aux : forall K st xe L k stamp z vis stk sp H,
  meas stamp vis sp = z ->
  let r := dfs K st xe L k stamp vis stk sp H in
  PArray.length (fst r) = PArray.length vis /\ PArray.length (snd r) = PArray.length stk.
Proof.
  intros K st xe L k stamp z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros vis stk sp H Hz. cbv zeta. rewrite dfs_eq.
  destruct (bdec (0 <? sp)) as [Hs | Hs]; [ | simpl; auto].
  cbv zeta.
  edestruct (scan_len_aux K xe L stk.[sp - 1] k stamp _ st.[stk.[sp - 1]] vis stk (sp - 1)
     (Zwf_well_founded 0 (gap L st.[stk.[sp - 1]])) eq_refl) as [S1 S2].
  pose proof (IH _ ltac:(rewrite <- Hz; apply (ddec K st xe L k stamp vis stk sp Hs))
    _ (snd (fst (scan K xe L stk.[sp - 1] k stamp st.[stk.[sp - 1]] vis stk (sp - 1)
     (Zwf_well_founded 0 (gap L st.[stk.[sp - 1]]))))) _ (Acc_inv H (ddec K st xe L k stamp vis stk sp Hs)) eq_refl) as [D1 D2].
  rewrite D1, D2, S1, S2. auto.
Qed.

Lemma dfs_len : forall K st xe L k stamp vis stk sp H,
  let r := dfs K st xe L k stamp vis stk sp H in
  PArray.length (fst r) = PArray.length vis /\ PArray.length (snd r) = PArray.length stk.
Proof. intros. eapply dfs_len_aux. reflexivity. Qed.

Lemma gap_succ_eq L i : (i <? L) = true -> (Z.to_nat (gap L (i + 1)) + 1 = Z.to_nat (gap L i))%nat.
Proof.
  intros H. rewrite ltb_spec in H. unfold gap.
  assert (E : φ (i + 1) = (φ i + 1)%Z).
  { rewrite add_spec. change (φ 1) with 1%Z. rewrite Z.mod_small; [lia|].
    pose proof (to_Z_bounded L). pose proof (to_Z_bounded i). lia. }
  rewrite E. lia.
Qed.

Ltac abstract_lock xe xeC i :=
  let w := fresh "lockC" in let row := fresh "lock" in
  set (w := array_element xeC i) in *; clearbody w;
  set (row := @PArray.get (lock_record uint) xe i) in *;
  change (lock_record_cost stepsCM uint (int_cost stepsCM) row) in w;
  clearbody row;
  destruct w;
  cbn [lock_source_cost lock_target_cost lowest_badge_cost highest_badge_cost
    extract projT1 projT2 cost] in *.

Lemma source_at_time xe xeC i iC :
  (cost (extract (source_at_cost stepsCM xe xeC) i iC) <= 20)%nat.
Proof. unfold source_at_cost; cost_simpl; abstract_lock xe xeC i; lia. Qed.
Lemma target_at_time xe xeC i iC :
  (cost (extract (target_at_cost stepsCM xe xeC) i iC) <= 20)%nat.
Proof. unfold target_at_cost; cost_simpl; abstract_lock xe xeC i; lia. Qed.
Lemma low_at_time xe xeC i iC :
  (cost (extract (low_at_cost stepsCM xe xeC) i iC) <= 20)%nat.
Proof. unfold low_at_cost; cost_simpl; abstract_lock xe xeC i; lia. Qed.
Lemma high_at_time xe xeC i iC :
  (cost (extract (high_at_cost stepsCM xe xeC) i iC) <= 20)%nat.
Proof. unfold high_at_cost; cost_simpl; abstract_lock xe xeC i; lia. Qed.

Ltac gen_lock := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with
  | extract (source_at_cost stepsCM ?a ?aC) ?i ?iC => gen_bound T X (source_at_time a aC i iC)
  | extract (target_at_cost stepsCM ?a ?aC) ?i ?iC => gen_bound T X (target_at_time a aC i iC)
  | extract (low_at_cost stepsCM ?a ?aC) ?i ?iC => gen_bound T X (low_at_time a aC i iC)
  | extract (high_at_cost stepsCM ?a ?aC) ?i ?iC => gen_bound T X (high_at_time a aC i iC)
  end end.

Lemma keys_loop_F_time : forall n xe xeC L LC i iC K KC H HC,
  (Z.to_nat (gap L i) <= n)%nat ->
  (cost (keys_loop_F xe xeC L LC i iC K KC H HC) <= Z.to_nat (gap L i) * 100 + 30)%nat.
Proof.
  induction n as [|n IH]; intros xe xeC L LC i iC K KC [g] HC Hn.
  all: cost_simpl.
  all: bdestruct (i <? L).
  all: try (exfalso; pose proof (gap_pos L i e); lia).
  all: try lia.
  all: gen_lock.
  all: zl; prim_simpl; gen_small.
  all: gen_call keys_loop_F (Z.to_nat (gap L (i + 1)) * 100 + 30)%nat
      ltac:(apply IH; exact (gap_wf_le _ _ _ (dec_step L i e) Hn)).
  all: pose proof (gap_succ_eq L i e).
  all: lia.
Qed.

Lemma zn_pred p : (0 <? p) = true -> (zn (p - 1) + 1 = zn p)%nat.
Proof.
  intros H. rewrite ltb_spec in H. change (φ 0) with 0%Z in H. unfold zn.
  rewrite sub_spec. change (φ 1) with 1%Z. rewrite Z.mod_small; [lia|].
  pose proof (to_Z_bounded p). lia.
Qed.

Lemma st_loop_F_time : forall n K KC p pC st stC H HC,
  (zn p <= n)%nat ->
  (cost (st_loop_F K KC p pC st stC H HC) <= zn p * 100 + 30)%nat.
Proof.
  induction n as [|n IH]; intros K KC p pC st stC [g] HC Hn.
  all: cost_simpl.
  all: bdestruct (0 <? p).
  all: try (exfalso; pose proof (zn_pred p e); lia).
  all: try lia.
  all: zl; prim_simpl; gen_small.
  all: gen_call st_loop_F (zn (p - 1) * 100 + 30)%nat
      ltac:(apply IH; pose proof (zn_pred p e); lia).
  all: pose proof (zn_pred p e).
  all: lia.
Qed.

Lemma bnd_loop_F_time : forall n xe xeC L LC i iC B BC H HC,
  (Z.to_nat (gap L i) <= n)%nat ->
  (cost (bnd_loop_F xe xeC L LC i iC B BC H HC) <= Z.to_nat (gap L i) * 100 + 30)%nat.
Proof.
  induction n as [|n IH]; intros xe xeC L LC i iC B BC [g] HC Hn.
  all: cost_simpl.
  all: bdestruct (i <? L).
  all: try (exfalso; pose proof (gap_pos L i e); lia).
  all: try lia.
  all: gen_lock.
  all: zl; prim_simpl; gen_small.
  all: gen_call bnd_loop_F (Z.to_nat (gap L (i + 1)) * 100 + 30)%nat
      ltac:(apply IH; exact (gap_wf_le _ _ _ (dec_step L i e) Hn)).
  all: pose proof (gap_succ_eq L i e).
  all: lia.
Qed.

Arguments cnt_from : simpl never.
Arguments cnt : simpl never.
Arguments Uv : simpl never.
Arguments SW : simpl never.
Arguments Pot : simpl never.
Arguments unm : simpl never.
Arguments src_of : simpl never.
Arguments idx_of : simpl never.

Lemma scan_F_time : forall n K KC xe xeC L LC u uC k kC stamp stampC p pC vis visC stk stkC sp spC H HC,
  (Z.to_nat (gap L p) <= n)%nat ->
  (cost (scan_F K KC xe xeC L LC u uC k kC stamp stampC p pC vis visC stk stkC sp spC H HC)
    <= Z.to_nat (cnt_from K L u p) * 200 + 40)%nat.
Proof.
  induction n as [|n IH]; intros K KC xe xeC L LC u uC k kC stamp stampC p pC vis visC stk stkC sp spC [g] HC Hn.
  all: cost_simpl.
  all: bdestruct (p <? L).
  all: try (exfalso; pose proof (gap_pos L p e); lia).
  all: try lia.
  all: zl; prim_simpl; gen_small.
  all: cost_destruct_eqn (src_of K.[p] =? u) Esrc; cost_simpl.
  all: zl; prim_simpl; gen_small.
  all: try (rewrite ltb_spec in e; pose proof (cnt_from_nonneg K L u p); lia).
  all: try (abstract_lock xe xeC (idx_of K.[p]); cost_simpl).
  all: try match goal with
    |- context [if (?lo <=? ?badge) && (?badge <=? ?hi) && negb (?seen.[?v] =? ?tag)
                    && (?v <? PArray.length ?seen) then _ else _] =>
      cost_destruct_eqn ((lo <=? badge) && (badge <=? hi) && negb (seen.[v] =? tag)
                           && (v <? PArray.length seen)) Econd; cost_simpl
  end.
  all: zl; prim_simpl; gen_small.
  all: try (gen_call scan_F (Z.to_nat (cnt_from K L u (p + 1)) * 200 + 40)%nat
      ltac:(apply IH; exact (gap_wf_le _ _ _ (dec_step L p e) Hn))).
  all: pose proof (cnt_from_nonneg K L u p).
  all: try lia.
  all: pose proof e as e'; rewrite ltb_spec in e'; rewrite (cnt_from_step K L u p e'), Esrc in *.
  all: pose proof (cnt_from_nonneg K L u (p + 1)).
  all: lia.
Qed.

Arguments fst_cost : simpl never.
Arguments snd_cost : simpl never.

Lemma fst_time A AC B BC p pC : (cost (extract (extract (fst_cost stepsCM A AC) B BC) p pC) <= 2)%nat.
Proof. destruct pC. cbv. lia. Qed.
Lemma snd_time A AC B BC p pC : (cost (extract (extract (snd_cost stepsCM A AC) B BC) p pC) <= 2)%nat.
Proof. destruct pC. cbv. lia. Qed.

Ltac gen_proj := repeat match goal with |- context [@cost ?T ?X] =>
    lazymatch X with
    | fst_cost _ _ _ => change (@cost T X) with 0%nat
    | extract (fst_cost _ _ _) _ _ => change (@cost T X) with 0%nat
    | extract (extract (fst_cost stepsCM ?A ?AC) ?B ?BC) ?p ?pC => gen_bound T X (fst_time A AC B BC p pC)
    | snd_cost _ _ _ => change (@cost T X) with 0%nat
    | extract (snd_cost _ _ _) _ _ => change (@cost T X) with 0%nat
    | extract (extract (snd_cost stepsCM ?A ?AC) ?B ?BC) ?p ?pC => gen_bound T X (snd_time A AC B BC p pC)
    end end.

Ltac gen_scan := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with extract (extract (extract (extract (extract (extract (extract (extract (extract (extract (scan_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC) ?f ?fC) ?g ?gC) ?h ?hC) ?i ?iC) ?j ?jC) ?k ?kC =>
    gen_bound T X (scan_F_time _ a aC b bC c cC d dC e eC f fC g gC h hC i iC j jC k kC (le_n _)) end end.

Lemma meas_pos stamp vis sp : (0 <? sp) = true -> (0 < Z.to_nat (meas stamp vis sp))%nat.
Proof.
  intros H. rewrite ltb_spec in H. change (φ 0) with 0%Z in H. unfold meas.
  pose proof (unm_nonneg stamp vis). lia.
Qed.

Lemma Pot_nonneg K L stamp vis stk sp : (0 <= Pot K L stamp vis stk sp)%Z.
Proof.
  unfold Pot. pose proof (SW_nonneg K L stk sp). pose proof (Uv_nonneg K L stamp vis).
  pose proof (unm_nonneg stamp vis). lia.
Qed.

Lemma Pot_pop K L stamp vis (stk : array int) sp : (0 <? sp) = true ->
  Pot K L stamp vis stk sp = (Pot K L stamp vis stk (sp - 1) + 1 + cnt K L stk.[sp - 1])%Z.
Proof. intros H. unfold Pot. rewrite (SW_pop K L stk sp H). lia. Qed.

Lemma sp_pred_inv stamp vis (stk : array int) sp : (0 <? sp) = true ->
  (φ sp + unm stamp vis <= φ (PArray.length stk))%Z ->
  (φ (sp - 1) + unm stamp vis <= φ (PArray.length stk))%Z.
Proof.
  intros H1 H2. rewrite ltb_spec in H1. change (φ 0) with 0%Z in H1.
  rewrite sub_spec. change (φ 1) with 1%Z. rewrite Z.mod_small; [lia|]. pose proof (to_Z_bounded sp). lia.
Qed.

Lemma dfs_F_time : forall n K KC st stC xe xeC L LC k kC stamp stampC vis visC stk stkC sp spC H HC,
  (Z.to_nat (meas stamp vis sp) <= n)%nat ->
  (φ sp + unm stamp vis <= φ (PArray.length stk))%Z ->
  (cost (dfs_F K KC st stC xe xeC L LC k kC stamp stampC vis visC stk stkC sp spC H HC)
    <= Z.to_nat (Pot K L stamp vis stk sp) * 300 + 30)%nat.
Proof.
  induction n as [|n IH]; intros K KC st stC xe xeC L LC k kC stamp stampC vis visC stk stkC sp spC [g] HC Hn Hinv.
  all: cost_simpl.
  all: bdestruct (0 <? sp).
  all: try (exfalso; pose proof (meas_pos stamp vis sp e); lia).
  all: try lia.
  all: zl; prim_simpl; gen_small; gen_scan; gen_proj.
  all: pose proof (sp_pred_inv stamp vis stk sp e Hinv) as Hinv'.
  all: destruct (scan_pot K xe L stk.[sp - 1] k stamp st.[stk.[sp - 1]] vis stk (sp - 1)
     (Zwf_well_founded 0 (gap L st.[stk.[sp - 1]])) Hinv') as (P1 & _ & _ & P4).
  all: gen_call dfs_F (Z.to_nat (Pot K L stamp
       (fst (fst (scan K xe L stk.[sp - 1] k stamp st.[stk.[sp - 1]] vis stk (sp - 1) (Zwf_well_founded 0 (gap L st.[stk.[sp - 1]])))))
       (snd (fst (scan K xe L stk.[sp - 1] k stamp st.[stk.[sp - 1]] vis stk (sp - 1) (Zwf_well_founded 0 (gap L st.[stk.[sp - 1]])))))
       (snd (scan K xe L stk.[sp - 1] k stamp st.[stk.[sp - 1]] vis stk (sp - 1) (Zwf_well_founded 0 (gap L st.[stk.[sp - 1]]))))) * 300 + 30)%nat
     ltac:(apply IH; [exact (gap_wf_le _ _ _ (ddec K st xe L k stamp vis stk sp e) Hn) | exact P1]).
  all: set (r := scan K xe L stk.[sp - 1] k stamp st.[stk.[sp - 1]] vis stk (sp - 1) (Zwf_well_founded 0 (gap L st.[stk.[sp - 1]]))) in *.
  all: rewrite (Pot_pop K L stamp vis stk sp e) in *.
  all: pose proof (cnt_from_le K L stk.[sp - 1] st.[stk.[sp - 1]]).
  all: pose proof (cnt_from_nonneg K L stk.[sp - 1] st.[stk.[sp - 1]]).
  all: pose proof (Pot_nonneg K L stamp (fst (fst r)) (snd (fst r)) (snd r)).
  all: lia.
Qed.

Ltac gen_bound_imp T X L :=
  let Hc := fresh "Hc" in
  pose proof (L : _ -> (@cost T X <= _)%nat) as Hc;
  abstract_bound_charge Hc (@cost T X).

Ltac gen_dfs := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with extract (extract (extract (extract (extract (extract (extract (extract (extract (dfs_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC) ?f ?fC) ?g ?gC) ?h ?hC) ?i ?iC) ?j ?jC =>
    gen_bound_imp T X (dfs_F_time _ a aC b bC c cC d dC e eC f fC g gC h hC i iC j jC (le_n _)) end end.

Lemma SW_one K L stk : SW K L stk 1 = (1 + cnt K L stk.[0])%Z.
Proof. unfold SW. change (Z.to_nat (φ 1)) with 1%nat. cbn [fsum]. rewrite Z.add_0_r. reflexivity. Qed.

Lemma Pot_start K L stamp (vis stk : array int) s N1 :
  φ (PArray.length vis) = N1 -> (Pot K L stamp vis.[s <- stamp] stk.[0 <- s] 1 <= 2 * φ L + 1 + 2 * N1)%Z.
Proof.
  intros E. unfold Pot. rewrite SW_one. pose proof (cnt_le K L stk.[0 <- s].[0]).
  pose proof (Uv_le K L stamp vis.[s <- stamp]). pose proof (unm_le stamp vis.[s <- stamp]).
  rewrite alength_set in *. lia.
Qed.

Lemma inv_start stamp (vis stk : array int) s N1 :
  φ (PArray.length vis) = N1 -> φ (PArray.length stk) = N1 -> (φ s < N1)%Z ->
  (φ 1 + unm stamp vis.[s <- stamp] <= φ (PArray.length stk.[0 <- s]))%Z.
Proof.
  intros E1 E2 Hs. rewrite alength_set. change (φ 1) with 1%Z.
  assert (Hv : (s <? PArray.length vis) = true) by (rewrite ltb_spec; lia).
  pose proof (unm_set_le stamp vis s Hv). lia.
Qed.

Lemma Pot_start_nat K L stamp (vis stk : array int) s N1 :
  φ (PArray.length vis) = N1 ->
  (Z.to_nat (Pot K L stamp vis.[s <- stamp] stk.[0 <- s] 1) <= 2 * zn L + 2 * Z.to_nat N1 + 1)%nat.
Proof.
  intros E. pose proof (Pot_start K L stamp vis stk s N1 E). unfold zn.
  pose proof (to_Z_bounded L). pose proof (to_Z_bounded (PArray.length vis)). lia.
Qed.

Definition alen (t : array int) : Z := φ (PArray.length t).

Lemma alen_set (t : array int) i b N1 : alen t = N1 -> alen t.[i <- b] = N1.
Proof. unfold alen. rewrite alength_set. auto. Qed.

Lemma dfs_alen1 K st xe L k stamp (vis stk : array int) sp H N1 :
  alen vis = N1 -> alen (fst (dfs K st xe L k stamp vis stk sp H)) = N1.
Proof. unfold alen. intros E. destruct (dfs_len K st xe L k stamp vis stk sp H) as [D _]. rewrite D. exact E. Qed.

Lemma dfs_alen2 K st xe L k stamp (vis stk : array int) sp H N1 :
  alen stk = N1 -> alen (snd (dfs K st xe L k stamp vis stk sp H)) = N1.
Proof. unfold alen. intros E. destruct (dfs_len K st xe L k stamp vis stk sp H) as [_ D]. rewrite D. exact E. Qed.

Lemma dfs_len1 K st xe L k stamp (vis stk : array int) sp H N1 :
  φ (PArray.length vis) = N1 ->
  φ (PArray.length (fst (dfs K st xe L k stamp vis stk sp H))) = N1.
Proof. intros E. destruct (dfs_len K st xe L k stamp vis stk sp H) as [D _]. rewrite D. exact E. Qed.

Lemma dfs_len2 K st xe L k stamp (vis stk : array int) sp H N1 :
  φ (PArray.length stk) = N1 ->
  φ (PArray.length (snd (dfs K st xe L k stamp vis stk sp H))) = N1.
Proof. intros E. destruct (dfs_len K st xe L k stamp vis stk sp H) as [_ D]. rewrite D. exact E. Qed.

Lemma count_loop_F_time : forall n N1 K KC st stC xe xeC SS SSC L LC m mC s sC d dC j jC (vis : array int) visC (stk : array int) stkC acc accC H HC,
  (Z.to_nat (gap m j) <= n)%nat ->
  alen vis = N1 -> alen stk = N1 -> (φ s < N1)%Z ->
  (cost (count_loop_F K KC st stC xe xeC SS SSC L LC m mC s sC d dC j jC vis visC stk stkC acc accC H HC)
    <= Z.to_nat (gap m j) * ((2 * zn L + 2 * Z.to_nat N1 + 1) * 300 + 300) + 30)%nat.
Proof.
  induction n as [|n IH]; intros N1 K KC st stC xe xeC SS SSC L LC m mC s sC d dC j jC vis visC stk stkC acc accC [g] HC Hn E1 E2 Hs.
  all: cost_simpl.
  all: bdestruct (j <? m).
  all: try (exfalso; pose proof (gap_pos m j e); lia).
  all: try lia.
  all: zl; prim_simpl; gen_small.
  all: (cost_destruct (SS.[j - 1] <? SS.[j]); cost_simpl).
  all: zl; prim_simpl; gen_small; gen_dfs; gen_proj.
  all: try (cost_destruct ((fst (dfs K st xe L SS.[j - 1] j vis.[s <- j] stk.[0 <- s] 1 (Zwf_well_founded 0 (meas j vis.[s <- j] 1)))).[d] =? j); cost_simpl).
  all: zl; prim_simpl; gen_small; gen_proj.
  all: pose proof (gap_succ_eq m j e) as Eg.
  all: try (specialize (Hc (inv_start j vis stk s N1 E1 E2 Hs));
            pose proof (Pot_start_nat K L j vis stk s N1 E1)).
  all: match goal with |- context [@cost ?T ?X] =>
    let h := head_of X in constr_eq h count_loop_F;
    let B := constr:((Z.to_nat (gap m (j + 1)) * ((2 * zn L + 2 * Z.to_nat N1 + 1) * 300 + 300) + 30)%nat) in
    assert (Hc9 : (@cost T X <= B)%nat); [ apply IH | abstract_bound_charge Hc9 (@cost T X) ] end.
  all: try first [ exact (gap_wf_le _ _ _ (dec_step m j e) Hn) | exact Hs | exact E1 | exact E2
             | (apply dfs_alen1; apply alen_set; exact E1)
             | (apply dfs_alen2; apply alen_set; exact E2) ].
  all: nia.
Qed.

Lemma keys_len : forall n xe L i K H, (Z.to_nat (gap L i) <= n)%nat ->
  PArray.length (keys_loop xe L i K H) = PArray.length K.
Proof.
  induction n as [|n IH]; intros xe L i K H Hn; rewrite keys_loop_eq;
    destruct (bdec (i <? L)) as [Hi | Hi]; try reflexivity.
  - exfalso. pose proof (gap_pos L i Hi). lia.
  - rewrite IH; [apply alength_set|]. exact (gap_wf_le _ _ _ (dec_step L i Hi) Hn).
Qed.

Lemma bnd_len : forall n xe L i B H, (Z.to_nat (gap L i) <= n)%nat ->
  PArray.length (bnd_loop xe L i B H) = PArray.length B.
Proof.
  induction n as [|n IH]; intros xe L i B H Hn; rewrite bnd_loop_eq;
    destruct (bdec (i <? L)) as [Hi | Hi]; try reflexivity.
  - exfalso. pose proof (gap_pos L i Hi). lia.
  - rewrite IH; [rewrite !alength_set; reflexivity|]. exact (gap_wf_le _ _ _ (dec_step L i Hi) Hn).
Qed.

Lemma len_make (n b : int) : (φ n <= 4194303)%Z -> φ (PArray.length (PArray.make n b)) = φ n.
Proof.
  intros H. rewrite alength_make. replace (n <=? PArray.max_length) with true; [reflexivity|].
  symmetry. rewrite leb_spec. exact H.
Qed.

Lemma keys_zn xe H :
  zn (PArray.length (keys_loop xe (PArray.length xe) 0 (PArray.make (PArray.length xe) 0) H)) = zn (PArray.length xe).
Proof.
  unfold zn. rewrite (keys_len _ _ _ _ _ _ (le_n _)). rewrite len_make by apply lock_length_bound. reflexivity.
Qed.

Lemma bnd_zn xe L b H : (φ L <= 5000)%Z ->
  zn (PArray.length (bnd_loop xe L 0 (PArray.make (L + L + 2) 0).[0 <- 1].[1 <- b + 1] H)) = (2 * zn L + 2)%nat.
Proof.
  intros HL. unfold zn. rewrite (bnd_len _ _ _ _ _ _ (le_n _)). rewrite !alength_set.
  assert (E : φ (L + L + 2) = (2 * φ L + 2)%Z).
  { sia. }
  rewrite len_make by lia. rewrite E. pose proof (to_Z_bounded L). lia.
Qed.

Lemma gap_m1 L : (φ L <= 5000)%Z -> Z.to_nat (gap (L + L + 2) 1) = (2 * zn L + 1)%nat.
Proof.
  intros HL. unfold gap, zn. change (φ 1) with 1%Z.
  assert (E : φ (L + L + 2) = (2 * φ L + 2)%Z) by sia. rewrite E. pose proof (to_Z_bounded L). lia.
Qed.

Lemma alen_make1 (n : int) : (φ n <= 1000)%Z -> alen (PArray.make (n + 1) 0) = (φ n + 1)%Z.
Proof.
  intros H. unfold alen. pose proof (to_Z_bounded n).
  assert (E : φ (n + 1) = (φ n + 1)%Z) by sia.
  rewrite len_make by lia. exact E.
Qed.

Lemma log2_double L : (Nat.log2 (2 * L + 2) <= Nat.log2 L + 2)%nat.
Proof.
  replace (2 * L + 2)%nat with (2 * (L + 1))%nat by lia.
  destruct L as [|L]; [cbv; lia|].
  rewrite Nat.log2_double by lia.
  pose proof (Nat.log2_succ_le (S L)). rewrite Nat.add_1_r. lia.
Qed.

Ltac gen_loops := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with
  | extract (extract (extract (extract (keys_loop_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC =>
      gen_bound T X (keys_loop_F_time _ a aC b bC c cC d dC e eC (le_n _))
  | extract (extract (extract (st_loop_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC =>
      gen_bound T X (st_loop_F_time _ a aC b bC c cC d dC (le_n _))
  | extract (extract (extract (extract (bnd_loop_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC =>
      gen_bound T X (bnd_loop_F_time _ a aC b bC c cC d dC e eC (le_n _))
  | msort_cost stepsCM ?a ?aC => gen_bound T X (msort_time a aC)
  end end.

Ltac gen_count N1 := match goal with |- context [@cost ?T ?X] =>
  lazymatch X with extract (extract (extract (extract (extract (extract (extract (extract (extract (extract (extract (extract (count_loop_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC) ?f ?fC) ?g ?gC) ?h ?hC) ?i ?iC) ?j ?jC) ?k ?kC) ?l ?lC) ?m ?mC =>
    let Hc := fresh "Hcount" in
    pose proof (count_loop_F_time _ N1 a aC b bC c cC d dC e eC f fC g gC h hC i iC j jC k kC l lC m mC (le_n _)
      : _ -> _ -> _ -> (@cost T X <= _)%nat) as Hc;
    abstract_bound_charge Hc (@cost T X) end end.

Lemma core_time n nC b bC s sC d dC xe xeC :
  (φ n <= 1000)%Z -> (φ (PArray.length xe) <= 5000)%Z -> (φ s <= φ n)%Z ->
  (cost (extract (extract (extract (extract (securitybadge_core_cost stepsCM n nC) b bC) s sC) d dC) xe xeC)
   <= ((zn (PArray.length xe) + 1) * (zn n + zn (PArray.length xe) + Nat.log2 (zn (PArray.length xe)) + 1)) * 20000 + 20000)%nat.
Proof.
  intros Hn HL Hs.
  unfold securitybadge_core_cost. cost_simpl.
  zl; prim_simpl.
  gen_loops. gen_count (φ n + 1)%Z.
  specialize (Hcount (alen_make1 n Hn) (alen_make1 n Hn) ltac:(lia)).
  rewrite gap_m1 in Hcount by exact HL.
  rewrite gap0 in *.
  rewrite keys_zn in *.
  rewrite bnd_zn in * by exact HL.
  assert (EN : Z.to_nat (φ n + 1) = (zn n + 1)%nat) by (unfold zn; pose proof (to_Z_bounded n); lia).
  rewrite EN in Hcount.
  pose proof (log2_double (zn (PArray.length xe))) as Hlg.
  assert (En2 : φ (n + 2) = (φ n + 2)%Z) by sia.
  assert (En1 : φ (n + 1) = (φ n + 1)%Z) by sia.
  assert (EL2 : φ (PArray.length xe + PArray.length xe + 2) =
    (2 * φ (PArray.length xe) + 2)%Z) by sia.
  change (charge <= 1 + zn (PArray.length xe))%nat in Hmake.
  change (charge0 <= 1 + Z.to_nat (φ (n + 2)))%nat in Hmake0.
  change (charge1 <= 1 + Z.to_nat (φ (PArray.length xe + PArray.length xe + 2)))%nat in Hmake1.
  change (charge2 <= 1 + Z.to_nat (φ (n + 1)))%nat in Hmake2.
  rewrite En2 in Hmake0. rewrite EL2 in Hmake1. rewrite En1 in Hmake2.
  assert (Ha0 : (charge0 <= zn n + 3)%nat).
  { clear -Hmake0. unfold zn. pose proof (to_Z_bounded n). lia. }
  assert (Ha1 : (charge1 <= 2 * zn (PArray.length xe) + 3)%nat).
  { clear -Hmake1. unfold zn. pose proof (to_Z_bounded (PArray.length xe)). lia. }
  assert (Ha2 : (charge2 <= zn n + 2)%nat).
  { clear -Hmake2. unfold zn. pose proof (to_Z_bounded n). lia. }
  clear Hmake0 Hmake1 Hmake2 En2 En1 EL2.
  set (Lz := zn (PArray.length xe)) in *. set (Nz := zn n) in *. set (lg := Nat.log2 Lz) in *.
  set (lg2 := Nat.log2 (2 * Lz + 2)) in *.
  assert (Hc3' : (Ccall3 <= (lg + 3) * ((2 * Lz + 2) * 300 + 100) + (2 * Lz + 2) + 60)%nat).
  { eapply Nat.le_trans; [exact Hc3|]. nia. }
  clear Hc3 EN Hn HL Hs. clearbody Lz Nz lg lg2.
  clear -Hc Hc0 Hc1 Hc2 Hc3' Hcount Hmake Ha0 Ha1 Ha2.
  eapply Nat.le_trans with (m :=
    (3 * (Lz * 100 + 30) +
     (lg + 1) * (Lz * 300 + 100) + Lz + 60 +
     (lg + 3) * ((2 * Lz + 2) * 300 + 100) + (2 * Lz + 2) + 60 +
     (2 * Lz + 1) * ((2 * Lz + 2 * (Nz + 1) + 1) * 300 + 300) + 30 +
     (Lz + 1) + (Nz + 3) + (2 * Lz + 3) + 2 * (Nz + 2) + 100)%nat).
  - lia.
  - clear. nia.
Qed.

Theorem securitybadge_time : exists c1 c2 : nat,
  forall (n b s d : N) (locks : list (lock_record N))
         (xn xb xs xd : uint) (xe : lock_array),
  valid_input n b s d locks -> repr xn n -> repr xb b -> repr xs s -> repr xd d ->
  repr xe locks ->
  securitybadge_time_spec c1 c2 (size xe) (size xn) (cost5 securitybadge_cost xn xb xs xd xe).
Proof.
  exists 20000%nat, 20100%nat.
  intros n b s d locks xn xb xs xd xe VI Rn Rb Rs Rd Re.
  unfold securitybadge_time_spec.
  destruct VI as [Vn Vl _ Vs _ _ _ _].
  pose proof (repr_N _ _ Rn) as En. pose proof (repr_N _ _ Rs) as Es.
  pose proof (repr_len xe locks Re) as EL. unfold len in Vl.
  assert (H1 : (φ xn <= 1000)%Z) by lia.
  assert (H2 : (φ (PArray.length xe) <= 5000)%Z) by lia.
  assert (H3 : (φ xs <= φ xn)%Z) by lia.
  clear -H1 H2 H3.
  match goal with |- (_ <= ?R)%nat => remember R as RHS eqn:ER end.
  unfold cost5, securitybadge_cost, securitybadge_impl_cost. cost_simpl.
  zl.
  match goal with |- context [@cost ?T ?X] =>
  lazymatch X with extract (extract (extract (extract (securitybadge_core_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC =>
    gen_bound T X (core_time a aC b bC c cC d dC e eC H1 H2 H3) end end.
  assert (Ez : size xe = zn (PArray.length xe)) by reflexivity.
  assert (En : size xn = zn xn) by reflexivity.
  subst RHS. rewrite Ez, En.
  match type of Hc with (_ <= ?P * _ + _)%nat =>
    match goal with |- (_ <= _ * ?Q + _)%nat => replace Q with P by reflexivity end end.
  set (c := 20000%nat) in *. set (c' := 20100%nat) in *.
  assert (Hcc : (c + 8 <= c')%nat) by (unfold c, c'; apply Nat.leb_le; vm_compute; reflexivity).
  clearbody c c'. nia.
Qed.
