From Knigsoftheforest.spec Require Import Prelude.
From StdGalilei Require Import repr.
From Stdlib Require Import ZArith NArith List Uint63 PArray ZifyUint63 Lia Zwf.
From Stdlib Require Import FinFun.
From Stdlib Require Import Permutation.
From KattisLib Require Import Cost.

Local Definition entry (column : list N) (moose : N) : N :=
  nth (N.to_nat moose) column 0%N.
Import ListNotations.

Open Scope uint63_scope.
Open Scope array_scope.

Unset Lia Cache.

Ltac sia := zify; Z.to_euclidean_division_equations; lia.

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

Definition gap (m j : int) : Z := ((φ m) - (φ j))%Z.
Arguments gap : simpl never.

Lemma dec_step : forall m i : int,
  (i <? m) = true -> Zwf 0 (gap m (i + 1)) (gap m i).
Proof.
  intros m i H. rewrite ltb_spec in H.
  assert (H1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
  unfold Zwf, gap. lia.
Qed.

Lemma dec_up : forall i : int,
  (0 <? i) = true -> Zwf 0 (φ ((i - 1) / 2)) (φ i).
Proof.
  intros i H. rewrite ltb_spec in H. change (φ 0) with 0%Z in H.
  unfold Zwf. sia.
Qed.

(* The larger child of the node whose left child is l, in a heap of size s. *)
Definition pick (h : array int) (s l : int) : int :=
  if l + 1 <? s then (if h.[l] <? h.[l + 1] then l + 1 else l) else l.
Elpi complexity pick.
Arguments pick_cost : simpl never.

Lemma dec_down : forall (h : array int) (s i : int),
  (i <? s / 2) = true -> Zwf 0 ((φ s) - (φ (pick h s (2 * i + 1))))%Z ((φ s) - (φ i))%Z.
Proof.
  intros h s i H. rewrite ltb_spec in H.
  pose proof (to_Z_bounded s). pose proof (to_Z_bounded i).
  assert (Hs2 : (φ (s / 2)) = ((φ s) / 2)%Z) by sia.
  assert (Hl : (φ (2 * i + 1)) = (2 * (φ i) + 1)%Z) by sia.
  unfold pick, Zwf.
  destruct (2 * i + 1 + 1 <? s) eqn:E1; [destruct (h.[2 * i + 1] <? h.[2 * i + 1 + 1])|];
    rewrite ?ltb_spec in E1; sia.
Qed.

(* ------------------------------------------------------------------ *)
(* The program                                                         *)
(* ------------------------------------------------------------------ *)

(* CLRS max-heap on the first s cells of h, keyed on the values. *)
Fixpoint sift_up (h : array int) (i : int) (H : Acc (Zwf 0) (φ i)) {struct H}
    : array int :=
  match bdec (0 <? i) with
  | left Hi =>
      let q := (i - 1) / 2 in
      let vi := h.[i] in
      let vq := h.[q] in
      match bdec (vq <? vi) with
      | left _ => sift_up h.[i <- vq].[q <- vi] q (Acc_inv H (dec_up i Hi))
      | right _ => h
      end
  | right _ => h
  end.
Elpi complexity sift_up.
Arguments sift_up_cost : simpl never.

Fixpoint sift_down (h : array int) (s i : int) (H : Acc (Zwf 0) ((φ s) - (φ i))%Z)
    {struct H} : array int :=
  match bdec (i <? s / 2) with
  | left Hi =>
      let c := pick h s (2 * i + 1) in
      let vi := h.[i] in
      let vc := h.[c] in
      match bdec (vi <? vc) with
      | left _ => sift_down h.[i <- vc].[c <- vi] s c (Acc_inv H (dec_down h s i Hi))
      | right _ => h
      end
  | right _ => h
  end.
Elpi complexity sift_down.
Arguments sift_down_cost : simpl never.

(* Insert v into the heap of size s (the new size is s + 1). *)
Definition insert (h : array int) (s v : int) : array int :=
  sift_up h.[s <- v] s (Zwf_well_founded 0 (φ s)).
Elpi complexity insert.
Arguments insert_cost : simpl never.

(* Remove the maximum h.[0] of the heap of size s >= 1 (new size s - 1). *)
Definition extract (h : array int) (s : int) : array int :=
  let s1 := s - 1 in
  sift_down h.[0 <- h.[s1]] s1 0 (Zwf_well_founded 0 ((φ s1) - (φ 0))%Z).
Elpi complexity extract.
Arguments extract_cost : simpl never.

(* One moose: in the pool of 2011 (the heap), or the newcomer of its year
   (the table, indexed by year - 2011). *)
Definition step (st : array int * int * array int) (yr sv : int)
    : array int * int * array int :=
  let '(h, s, t) := st in
  if yr =? 2011 then (insert h s sv, s + 1, t)
  else (h, s, t.[yr - 2011 <- sv]).
Elpi complexity step.
Arguments step_cost : simpl never.

Definition moose_array := array (uint * uint).
Elpi complexity moose_array.
Elpi complexity fst.
Elpi complexity snd.

Fixpoint fill (ys : moose_array) (m i : int) (st : array int * int * array int)
    (H : Acc (Zwf 0) (gap m i)) {struct H} : array int * int * array int :=
  match bdec (i <? m) with
  | left Hi => fill ys m (i + 1) ((let row := ys.[i] in step st (fst row) (snd row))) (Acc_inv H (dec_step m i Hi))
  | right _ => st
  end.
Elpi complexity fill.
Arguments fill_cost : simpl never.

(* Year 2011 + d: the strongest moose of the pool wins. *)
Fixpoint sim (t h : array int) (n p s d : int) (H : Acc (Zwf 0) (gap n d)) {struct H}
    : option int :=
  match bdec (d <? n) with
  | left Hd =>
      if s =? 0 then None else
      let top := h.[0] in
      if top =? p then Some (2011 + d)
      else if d + 1 <? n then
        sim t (insert (extract h s) (s - 1) t.[d + 1]) n p s (d + 1)
          (Acc_inv H (dec_step n d Hd))
      else None
  | right _ => None
  end.
Elpi complexity sim.
Arguments sim_cost : simpl never.

Definition knigs_impl (k n y p : uint) (ys : moose_array) : option uint :=
  let m := PArray.length ys in
  let st0 := step (PArray.make (m + 1) 0, 0, PArray.make n 0) y p in
  let '(h, s, t) := fill ys m 0 st0 (Zwf_well_founded 0 (gap m 0)) in
  sim t h n p s 0 (Zwf_well_founded 0 (gap n 0)).
Elpi complexity knigs_impl.
Arguments knigs_impl_cost : simpl never.

Lemma sift_up_eq : forall h i H,
  sift_up h i H =
  match bdec (0 <? i) with
  | left Hi =>
      let q := (i - 1) / 2 in
      let vi := h.[i] in
      let vq := h.[q] in
      match bdec (vq <? vi) with
      | left _ => sift_up h.[i <- vq].[q <- vi] q (Acc_inv H (dec_up i Hi))
      | right _ => h
      end
  | right _ => h
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma sift_down_eq : forall h s i H,
  sift_down h s i H =
  match bdec (i <? s / 2) with
  | left Hi =>
      let c := pick h s (2 * i + 1) in
      let vi := h.[i] in
      let vc := h.[c] in
      match bdec (vi <? vc) with
      | left _ => sift_down h.[i <- vc].[c <- vi] s c (Acc_inv H (dec_down h s i Hi))
      | right _ => h
      end
  | right _ => h
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma fill_eq : forall ys m i st H,
  fill ys m i st H =
  match bdec (i <? m) with
  | left Hi => fill ys m (i + 1) ((let row := ys.[i] in step st (fst row) (snd row))) (Acc_inv H (dec_step m i Hi))
  | right _ => st
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma sim_eq : forall t h n p s d H,
  sim t h n p s d H =
  match bdec (d <? n) with
  | left Hd =>
      if s =? 0 then None else
      let top := h.[0] in
      if top =? p then Some (2011 + d)
      else if d + 1 <? n then
        sim t (insert (extract h s) (s - 1) t.[d + 1]) n p s (d + 1)
          (Acc_inv H (dec_step n d Hd))
      else None
  | right _ => None
  end.
Proof. intros. destruct H. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Uint63 / PArray plumbing                                            *)
(* ------------------------------------------------------------------ *)

Lemma wB_val : wB = 9223372036854775808%Z.
Proof. reflexivity. Qed.

Lemma max_length_val : (φ PArray.max_length) = 4194303%Z.
Proof. reflexivity. Qed.

Lemma alength_set : forall (t : array int) (i : int) (b : int),
  PArray.length t.[i <- b] = PArray.length t.
Proof. intros t i b. exact (length_set int t i b). Qed.

Lemma aget_set_same : forall (t : array int) (i : int) (b : int),
  (i <? PArray.length t) = true -> t.[i <- b].[i] = b.
Proof. intros t i b H. exact (get_set_same int t i b H). Qed.

Lemma aget_set_other : forall (t : array int) (i j : int) (b : int),
  i <> j -> t.[i <- b].[j] = t.[j].
Proof. intros t i j b H. exact (get_set_other int t i j b H). Qed.

Lemma alength_make : forall (n : int) (b : int),
  PArray.length (PArray.make n b)
  = if n <=? PArray.max_length then n else PArray.max_length.
Proof. intros n b. exact (length_make int n b). Qed.

Lemma alength_bound : forall (t : array int), ((φ (PArray.length t)) <= 4194303)%Z.
Proof.
  intros t. pose proof (leb_length int t) as H.
  rewrite leb_spec, max_length_val in H. exact H.
Qed.

(* ------------------------------------------------------------------ *)
(* Heaps as functions on Z                                             *)
(* ------------------------------------------------------------------ *)

Local Open Scope Z_scope.

Ltac zdiv := Z.to_euclidean_division_equations; lia.

Definition par (j : Z) : Z := (j - 1) / 2.

Lemma par_lt : forall j, 0 < j -> 0 <= par j < j.
Proof. intros j H. unfold par. zdiv. Qed.

Definition hp (f : Z -> Z) (s : Z) : Prop :=
  forall j, 0 < j < s -> f j <= f (par j).

Definition inv_up (f : Z -> Z) (s i : Z) : Prop :=
  (forall j, 0 < j < s -> j <> i -> f j <= f (par j)) /\
  (0 < i -> forall c, 0 < c < s -> par c = i -> f c <= f (par i)).

Definition inv_dn (f : Z -> Z) (s i : Z) : Prop :=
  (forall j, 0 < j < s -> par j <> i -> f j <= f (par j)) /\
  (0 < i -> forall c, 0 < c < s -> par c = i -> f c <= f (par i)).

Definition upd (f : Z -> Z) (a v : Z) : Z -> Z :=
  fun j => if Z.eqb j a then v else f j.

Definition swapf (f : Z -> Z) (a b : Z) : Z -> Z := upd (upd f a (f b)) b (f a).

Definition cnt (f : Z -> Z) (s : Z) : list Z :=
  map (fun t => f (Z.of_nat t)) (seq 0 (Z.to_nat s)).

Definition eqon (s : Z) (f g : Z -> Z) : Prop := forall j, 0 <= j < s -> f j = g j.

Lemma hp_eqon : forall s f g, eqon s f g -> hp f s -> hp g s.
Proof.
  intros s f g E H j Hj. pose proof (par_lt j (proj1 Hj)).
  rewrite <- (E j), <- (E (par j)) by lia. apply H; lia.
Qed.

Lemma inv_up_eqon : forall s i f g, eqon s f g -> inv_up f s i -> inv_up g s i.
Proof.
  intros s i f g E [Ha Hb]. split.
  - intros j Hj Hji. pose proof (par_lt j (proj1 Hj)).
    rewrite <- (E j), <- (E (par j)) by lia. apply Ha; lia.
  - intros Hi c Hc Hpc. pose proof (par_lt c (proj1 Hc)). pose proof (par_lt i Hi).
    rewrite <- (E c), <- (E (par i)) by lia. apply Hb; lia.
Qed.

Lemma inv_dn_eqon : forall s i f g, eqon s f g -> inv_dn f s i -> inv_dn g s i.
Proof.
  intros s i f g E [Ha Hb]. split.
  - intros j Hj Hji. pose proof (par_lt j (proj1 Hj)).
    rewrite <- (E j), <- (E (par j)) by lia. apply Ha; lia.
  - intros Hi c Hc Hpc. pose proof (par_lt c (proj1 Hc)). pose proof (par_lt i Hi).
    rewrite <- (E c), <- (E (par i)) by lia. apply Hb; lia.
Qed.

Lemma cnt_eqon : forall s f g, eqon s f g -> cnt f s = cnt g s.
Proof.
  intros s f g E. unfold cnt. apply map_ext_in. intros t Ht.
  rewrite in_seq in Ht. apply E. lia.
Qed.

Lemma cnt_length : forall f s, 0 <= s -> Z.of_nat (List.length (cnt f s)) = s.
Proof. intros f s H. unfold cnt. rewrite length_map, length_seq. lia. Qed.

Lemma in_cnt : forall f s v, In v (cnt f s) <-> exists j, 0 <= j < s /\ f j = v.
Proof.
  intros f s v. unfold cnt. rewrite in_map_iff. split.
  - intros [t [Ht Hin]]. rewrite in_seq in Hin. exists (Z.of_nat t). split; [lia | exact Ht].
  - intros [j [Hj Hv]]. exists (Z.to_nat j). rewrite in_seq. split; [|lia].
    rewrite Z2Nat.id by lia. exact Hv.
Qed.

Lemma cnt_swap : forall f s a b, 0 <= a < s -> 0 <= b < s ->
  Permutation (cnt (swapf f a b) s) (cnt f s).
Proof.
  intros f s a b Ha Hb.
  set (na := Z.to_nat a). set (nb := Z.to_nat b).
  set (tau := fun t : nat => if Nat.eqb t nb then na else if Nat.eqb t na then nb else t).
  assert (E : cnt (swapf f a b) s
              = map (fun t => f (Z.of_nat t)) (map tau (seq 0 (Z.to_nat s)))).
  { unfold cnt. rewrite map_map. apply map_ext. intro t.
    unfold swapf, upd, tau.
    destruct (Nat.eqb_spec t nb); destruct (Z.eqb_spec (Z.of_nat t) b); try lia;
      [f_equal; lia|].
    destruct (Nat.eqb_spec t na); destruct (Z.eqb_spec (Z.of_nat t) a); try lia;
      f_equal; lia. }
  rewrite E. unfold cnt. apply Permutation_map.
  apply NoDup_Permutation.
  - apply Injective_map_NoDup; [|apply seq_NoDup].
    intros x y. unfold tau.
    destruct (Nat.eqb_spec x nb), (Nat.eqb_spec x na), (Nat.eqb_spec y nb),
      (Nat.eqb_spec y na); lia.
  - apply seq_NoDup.
  - intro x. rewrite in_map_iff. split.
    + intros [y [Hy Hin]]. rewrite in_seq in *. subst x. unfold tau.
      destruct (Nat.eqb_spec y nb), (Nat.eqb_spec y na); lia.
    + intros Hin. exists (tau x). rewrite in_seq in *. unfold tau.
      repeat match goal with |- context [Nat.eqb ?u ?v] => destruct (Nat.eqb_spec u v) end;
        lia.
Qed.

Lemma cnt_upd_end : forall f s v, 0 <= s ->
  Permutation (cnt (upd f s v) (s + 1)) (v :: cnt f s).
Proof.
  intros f s v Hs. unfold cnt.
  replace (Z.to_nat (s + 1)) with (S (Z.to_nat s)) by lia.
  rewrite seq_S, map_app. simpl.
  replace (map (fun t => upd f s v (Z.of_nat t)) (seq 0 (Z.to_nat s)))
    with (map (fun t => f (Z.of_nat t)) (seq 0 (Z.to_nat s))).
  - unfold upd at 1. rewrite Z2Nat.id, Z.eqb_refl by lia.
    apply Permutation_sym, Permutation_cons_append.
  - apply map_ext_in. intros t Ht. rewrite in_seq in Ht. unfold upd.
    destruct (Z.eqb_spec (Z.of_nat t) s); [lia | reflexivity].
Qed.

Lemma cnt_extract : forall f s, 1 <= s ->
  Permutation (cnt f s) (f 0 :: cnt (upd f 0 (f (s - 1))) (s - 1)).
Proof.
  intros f s Hs. unfold cnt.
  replace (Z.to_nat s) with (S (Z.to_nat (s - 1))) by lia.
  rewrite seq_S, map_app.
  destruct (Z.to_nat (s - 1)) as [|n] eqn:En.
  - simpl. replace (s - 1) with 0 by lia. reflexivity.
  - assert (Hm : map (fun t => upd f 0 (f (s - 1)) (Z.of_nat t)) (seq 1 n)
                 = map (fun t => f (Z.of_nat t)) (seq 1 n)).
    { apply map_ext_in. intros t Ht. rewrite in_seq in Ht. unfold upd.
      destruct (Z.eqb_spec (Z.of_nat t) 0); [lia | reflexivity]. }
    assert (Hu : upd f 0 (f (s - 1)) (Z.of_nat 0) = f (s - 1)) by reflexivity.
    change (seq 0 (S n)) with (0%nat :: seq 1 n). cbn [map app].
    rewrite Hm, Hu. replace (Z.of_nat (0 + S n)) with (s - 1) by lia.
    apply perm_skip. apply Permutation_sym, Permutation_cons_append.
Qed.

Lemma hp_max : forall f s, hp f s -> forall j, 0 <= j < s -> f j <= f 0.
Proof.
  intros f s H.
  assert (A : forall n j, (Z.to_nat j <= n)%nat -> 0 <= j < s -> f j <= f 0).
  { induction n as [|n IH]; intros j Hn Hj.
    - replace j with 0 by lia. lia.
    - destruct (Z.eq_dec j 0) as [->|Hj0]; [lia|].
      pose proof (par_lt j ltac:(lia)).
      pose proof (H j ltac:(lia)). pose proof (IH (par j) ltac:(lia) ltac:(lia)). lia. }
  intros j Hj. exact (A _ j (le_n _) Hj).
Qed.

Lemma up_step : forall f s i, inv_up f s i -> 0 < i < s -> f (par i) < f i ->
  inv_up (swapf f i (par i)) s (par i).
Proof.
  intros f s i [Ha Hb] Hi Hlt. pose proof (par_lt i (proj1 Hi)) as Pi.
  unfold swapf, upd. split.
  - intros j Hj Hjq. pose proof (par_lt j (proj1 Hj)) as Pj.
    destruct (Z.eqb_spec j (par i)); [lia|].
    destruct (Z.eqb_spec j i) as [->|Hji].
    + rewrite Z.eqb_refl. lia.
    + assert (A1 : f j <= f (par j)) by (apply Ha; lia).
      destruct (Z.eqb_spec (par j) (par i)) as [E|E].
      * rewrite E in A1. lia.
      * destruct (Z.eqb_spec (par j) i) as [E2|E2].
        -- apply Hb; lia.
        -- exact A1.
  - intros Hq c Hc Hpc. pose proof (par_lt c (proj1 Hc)) as Pc.
    pose proof (par_lt (par i) Hq) as Pq.
    destruct (Z.eqb_spec (par (par i)) (par i)); [lia|].
    destruct (Z.eqb_spec (par (par i)) i); [lia|].
    assert (A1 : f (par i) <= f (par (par i))) by (apply Ha; lia).
    destruct (Z.eqb_spec c (par i)); [lia|].
    destruct (Z.eqb_spec c i) as [->|Hci]; [exact A1|].
    assert (A2 : f c <= f (par c)) by (apply Ha; lia).
    rewrite Hpc in A2. lia.
Qed.

Lemma up_done : forall f s i, inv_up f s i -> 0 <= i ->
  (i = 0 \/ f i <= f (par i)) -> hp f s.
Proof.
  intros f s i [Ha Hb] Hi H j Hj.
  destruct (Z.eq_dec j i) as [->|Hji]; [|apply Ha; lia].
  destruct H as [H|H]; [lia | exact H].
Qed.

Lemma up_init : forall f s v, hp f s -> 0 <= s -> inv_up (upd f s v) (s + 1) s.
Proof.
  intros f s v H Hs. unfold upd. split.
  - intros j Hj Hjs. pose proof (par_lt j (proj1 Hj)).
    destruct (Z.eqb_spec j s); [lia|]. destruct (Z.eqb_spec (par j) s); [lia|].
    apply H; lia.
  - intros Hs0 c Hc Hpc. unfold par in Hpc. zdiv.
Qed.

Lemma dn_step : forall f s i c, inv_dn f s i -> 0 <= i -> 0 < c < s -> par c = i ->
  (forall j, 0 < j < s -> par j = i -> f j <= f c) -> f i < f c ->
  inv_dn (swapf f i c) s c.
Proof.
  intros f s i c [Ha Hb] Hi Hc Hpc Hmax Hlt.
  pose proof (par_lt c (proj1 Hc)) as Pc.
  unfold swapf, upd. split.
  - intros j Hj Hjc. pose proof (par_lt j (proj1 Hj)) as Pj.
    destruct (Z.eqb_spec j c) as [->|Hjc'].
    + rewrite Hpc. destruct (Z.eqb_spec i c); [lia|]. rewrite Z.eqb_refl. lia.
    + destruct (Z.eqb_spec j i) as [->|Hji].
      * destruct (Z.eqb_spec (par i) c); [lia|].
        destruct (Z.eqb_spec (par i) i); [lia|]. apply Hb; lia.
      * destruct (Z.eqb_spec (par j) c); [lia|].
        destruct (Z.eqb_spec (par j) i) as [E|E].
        -- apply Hmax; lia.
        -- apply Ha; lia.
  - intros Hc0 d Hd Hpd. pose proof (par_lt d (proj1 Hd)) as Pd.
    rewrite Hpc. rewrite Z.eqb_refl.
    destruct (Z.eqb_spec i c); [lia|].
    destruct (Z.eqb_spec d c); [lia|]. destruct (Z.eqb_spec d i); [lia|].
    assert (A : f d <= f (par d)) by (apply Ha; lia). rewrite Hpd in A. exact A.
Qed.

Lemma dn_done : forall f s i, inv_dn f s i ->
  (forall j, 0 < j < s -> par j = i -> f j <= f i) -> hp f s.
Proof.
  intros f s i [Ha Hb] H j Hj.
  destruct (Z.eq_dec (par j) i) as [E|E]; [rewrite E; apply H; auto | apply Ha; auto].
Qed.

Lemma dn_init : forall f s, hp f s -> 1 <= s -> inv_dn (upd f 0 (f (s - 1))) (s - 1) 0.
Proof.
  intros f s H Hs. unfold upd. split.
  - intros j Hj Hj0. pose proof (par_lt j (proj1 Hj)).
    destruct (Z.eqb_spec j 0); [lia|]. destruct (Z.eqb_spec (par j) 0); [lia|].
    apply H; lia.
  - intros Hi. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The machine heap                                                    *)
(* ------------------------------------------------------------------ *)

Definition rd (h : array int) (j : Z) : Z := (φ (h.[of_Z j])).

Lemma rd_int : forall h (a : int), rd h (φ a) = (φ (h.[a])).
Proof. intros h a. unfold rd. rewrite of_to_Z. reflexivity. Qed.

Lemma of_Z_small : forall j, 0 <= j < wB -> (φ (of_Z j)) = j.
Proof. intros j Hj. rewrite of_Z_spec. apply Z.mod_small. exact Hj. Qed.

Lemma rd_set : forall (h : array int) (a v : int) j,
  (φ a) < (φ (PArray.length h)) -> 0 <= j < wB ->
  rd (h.[a <- v]) j = upd (rd h) (φ a) (φ v) j.
Proof.
  intros h a v j Ha Hj. unfold rd, upd.
  destruct (Z.eqb_spec j (φ a)) as [->|Hne].
  - rewrite of_to_Z, aget_set_same; [reflexivity|]. rewrite ltb_spec. exact Ha.
  - rewrite aget_set_other; [reflexivity|]. intro E. apply Hne.
    rewrite E, of_Z_small by exact Hj. reflexivity.
Qed.

Lemma eqon_set : forall (h : array int) (a v : int) s,
  (φ a) < (φ (PArray.length h)) -> s <= (φ (PArray.length h)) ->
  eqon s (rd (h.[a <- v])) (upd (rd h) (φ a) (φ v)).
Proof.
  intros h a v s Ha Hs j Hj. pose proof (alength_bound h). apply rd_set; [exact Ha|].
  rewrite wB_val. lia.
Qed.

Lemma eqon_swap : forall (h : array int) (a b : int) s,
  (φ a) < (φ (PArray.length h)) -> (φ b) < (φ (PArray.length h)) -> s <= (φ (PArray.length h)) ->
  eqon s (rd (h.[a <- h.[b]].[b <- h.[a]])) (swapf (rd h) (φ a) (φ b)).
Proof.
  intros h a b s Ha Hb Hs j Hj. pose proof (alength_bound h).
  unfold swapf. rewrite rd_set by (rewrite ?alength_set; first [exact Hb | rewrite wB_val; lia]).
  unfold upd. destruct (Z.eqb_spec j (φ b)); [rewrite rd_int; reflexivity|].
  rewrite rd_set by (first [exact Ha | rewrite wB_val; lia]).
  unfold upd. rewrite !rd_int. reflexivity.
Qed.

Lemma sift_up_spec : forall s z (i : int) (h : array int) (H : Acc (Zwf 0) (φ i)),
  (φ i) = z -> s <= (φ (PArray.length h)) -> 0 <= (φ i) < s -> inv_up (rd h) s (φ i) ->
  PArray.length (sift_up h i H) = PArray.length h /\ hp (rd (sift_up h i H)) s /\
  Permutation (cnt (rd (sift_up h i H)) s) (cnt (rd h) s).
Proof.
  intros s z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i h H Hz Hs Hi Hinv. rewrite sift_up_eq.
  destruct (bdec (0 <? i)%uint63) as [Hi0|Hi0]; cbv zeta.
  - pose proof Hi0 as Hi0'. rewrite ltb_spec in Hi0'. change (φ 0) with 0 in Hi0'.
    assert (Hq : (φ ((i - 1) / 2)) = par (φ i)) by (unfold par; sia).
    pose proof (par_lt (φ i) Hi0') as Pi.
    destruct (bdec (h.[(i - 1) / 2] <? h.[i])%uint63) as [Hlt|Hge].
    + rewrite ltb_spec, <- !rd_int, Hq in Hlt.
      assert (E := eqon_swap h i ((i - 1) / 2) s ltac:(lia) ltac:(lia) Hs).
      rewrite Hq in E.
      destruct (IH ((φ ((i - 1) / 2))%uint63) ltac:(rewrite <- Hz; apply dec_up; exact Hi0)
                ((i - 1) / 2)%uint63 (h.[i <- h.[(i - 1) / 2]].[(i - 1) / 2 <- h.[i]])
                (Acc_inv H (dec_up i Hi0)) eq_refl)
        as (L & P & Q).
      * rewrite !alength_set. exact Hs.
      * lia.
      * rewrite Hq. apply (inv_up_eqon s _ (swapf (rd h) (φ i) (par (φ i)))).
        -- intros j Hj. symmetry. apply E. exact Hj.
        -- apply up_step; [exact Hinv | lia | exact Hlt].
      * split; [etransitivity; [exact L|]; rewrite !alength_set; reflexivity|].
        split; [exact P|].
        eapply perm_trans; [exact Q|].
        rewrite (cnt_eqon s _ _ E). apply cnt_swap; lia.
    + rewrite <- Bool.not_true_iff_false, ltb_spec, <- !rd_int, Hq in Hge.
      split; [reflexivity|]. split; [|apply Permutation_refl].
      apply (up_done _ _ (φ i) Hinv); lia.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hi0. change (φ 0) with 0 in Hi0.
    split; [reflexivity|]. split; [|apply Permutation_refl].
    apply (up_done _ _ (φ i) Hinv); lia.
Qed.

Lemma children : forall i j, 0 <= i -> 0 < j -> par j = i -> j = 2 * i + 1 \/ j = 2 * i + 2.
Proof. intros i j Hi Hj H. unfold par in H. zdiv. Qed.

Lemma pick_spec : forall (h : array int) (s i : int), (i <? s / 2)%uint63 = true ->
  par (φ (pick h s (2 * i + 1))) = (φ i) /\ 0 < (φ (pick h s (2 * i + 1))) < (φ s) /\
  forall j, 0 < j < (φ s) -> par j = (φ i) -> rd h j <= rd h (φ (pick h s (2 * i + 1))).
Proof.
  intros h s i H. rewrite ltb_spec in H.
  pose proof (to_Z_bounded s). pose proof (to_Z_bounded i).
  assert (Hs2 : (φ (s / 2)) = (φ s) / 2) by sia.
  assert (Hl : (φ (2 * i + 1)) = 2 * (φ i) + 1) by sia.
  assert (Hl1 : (φ (2 * i + 1 + 1)) = 2 * (φ i) + 2) by sia.
  assert (Pl : par (2 * (φ i) + 1) = (φ i)) by (unfold par; zdiv).
  assert (Pl1 : par (2 * (φ i) + 2) = (φ i)) by (unfold par; zdiv).
  unfold pick.
  destruct (2 * i + 1 + 1 <? s)%uint63 eqn:E1.
  - rewrite ltb_spec in E1.
    destruct (h.[2 * i + 1] <? h.[2 * i + 1 + 1])%uint63 eqn:E2.
    + rewrite ltb_spec in E2. rewrite Hl1. split; [exact Pl1|]. split; [lia|].
      intros j Hj Hpj. destruct (children (φ i) j ltac:(lia) ltac:(lia) Hpj) as [->| ->].
      * rewrite <- Hl, <- Hl1, !rd_int. lia.
      * lia.
    + rewrite <- Bool.not_true_iff_false, ltb_spec in E2.
      rewrite Hl. split; [exact Pl|]. split; [lia|].
      intros j Hj Hpj. destruct (children (φ i) j ltac:(lia) ltac:(lia) Hpj) as [->| ->].
      * lia.
      * rewrite <- Hl, <- Hl1, !rd_int. lia.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in E1.
    rewrite Hl. split; [exact Pl|]. split; [lia|].
    intros j Hj Hpj. destruct (children (φ i) j ltac:(lia) ltac:(lia) Hpj) as [->| ->];
      lia.
Qed.

Lemma sift_down_spec : forall z (s i : int) (h : array int) (H : Acc (Zwf 0) ((φ s) - (φ i))),
  (φ s) - (φ i) = z -> (φ s) <= (φ (PArray.length h)) -> inv_dn (rd h) (φ s) (φ i) ->
  PArray.length (sift_down h s i H) = PArray.length h /\ hp (rd (sift_down h s i H)) (φ s) /\
  Permutation (cnt (rd (sift_down h s i H)) (φ s)) (cnt (rd h) (φ s)).
Proof.
  intros z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros s i h H Hz Hs Hinv. rewrite sift_down_eq.
  pose proof (to_Z_bounded i) as Bi.
  destruct (bdec (i <? s / 2)%uint63) as [Hi|Hi]; cbv zeta.
  - destruct (pick_spec h s i Hi) as (Pc & Bc & Mc).
    set (c := pick h s (2 * i + 1)) in *.
    destruct (bdec (h.[i] <? h.[c])%uint63) as [Hlt|Hge].
    + rewrite ltb_spec, <- !rd_int in Hlt.
      pose proof Hi as Hi'. rewrite ltb_spec in Hi'.
      assert (Hs2 : (φ (s / 2)) = (φ s) / 2) by sia.
      assert (E := eqon_swap h i c (φ s) ltac:(lia) ltac:(lia) Hs).
      destruct (IH ((φ s) - (φ c)) ltac:(rewrite <- Hz; apply dec_down; exact Hi)
                s c (h.[i <- h.[c]].[c <- h.[i]])
                (Acc_inv H (dec_down h s i Hi)) eq_refl)
        as (L & P & Q).
      * rewrite !alength_set. exact Hs.
      * apply (inv_dn_eqon _ _ (swapf (rd h) (φ i) (φ c))).
        -- intros j Hj. symmetry. apply E. exact Hj.
        -- apply dn_step; auto. lia.
      * split; [etransitivity; [exact L|]; rewrite !alength_set; reflexivity|].
        split; [exact P|].
        eapply perm_trans; [exact Q|].
        rewrite (cnt_eqon _ _ _ E). apply cnt_swap; lia.
    + rewrite <- Bool.not_true_iff_false, ltb_spec, <- !rd_int in Hge.
      split; [reflexivity|]. split; [|apply Permutation_refl].
      apply (dn_done _ _ (φ i) Hinv). intros j Hj Hpj.
      pose proof (Mc j Hj Hpj). lia.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hi.
    assert (Hs2 : (φ (s / 2)) = (φ s) / 2) by sia.
    split; [reflexivity|]. split; [|apply Permutation_refl].
    apply (dn_done _ _ (φ i) Hinv). intros j Hj Hpj.
    destruct (children (φ i) j ltac:(lia) ltac:(lia) Hpj); zdiv.
Qed.

Lemma insert_spec : forall (h : array int) (s v : int),
  (φ s) < (φ (PArray.length h)) -> hp (rd h) (φ s) ->
  PArray.length (insert h s v) = PArray.length h /\ hp (rd (insert h s v)) ((φ s) + 1) /\
  Permutation (cnt (rd (insert h s v)) ((φ s) + 1)) ((φ v) :: cnt (rd h) (φ s)).
Proof.
  intros h s v Hs Hh. unfold insert.
  pose proof (to_Z_bounded s) as Bs.
  assert (E := eqon_set h s v ((φ s) + 1) Hs ltac:(lia)).
  destruct (sift_up_spec ((φ s) + 1) (φ s) s h.[s <- v] (Zwf_well_founded 0 (φ s)) eq_refl)
    as (L & P & Q).
  - rewrite alength_set. lia.
  - lia.
  - apply (inv_up_eqon _ _ (upd (rd h) (φ s) (φ v))).
    + intros j Hj. symmetry. apply E. exact Hj.
    + apply up_init; [exact Hh | lia].
  - split; [rewrite L, alength_set; reflexivity|]. split; [exact P|].
    eapply perm_trans; [exact Q|]. rewrite (cnt_eqon _ _ _ E). apply cnt_upd_end. lia.
Qed.

Lemma extract_spec : forall (h : array int) (s : int),
  1 <= (φ s) <= (φ (PArray.length h)) -> hp (rd h) (φ s) ->
  PArray.length (extract h s) = PArray.length h /\ hp (rd (extract h s)) ((φ s) - 1) /\
  Permutation (cnt (rd h) (φ s)) ((φ (h.[0])) :: cnt (rd (extract h s)) ((φ s) - 1)).
Proof.
  intros h s Hs Hh. unfold extract.
  assert (Hs1 : (φ (s - 1)) = (φ s) - 1) by sia.
  assert (E := eqon_set h 0 h.[s - 1] ((φ s) - 1) ltac:(change (φ 0) with 0; lia) ltac:(lia)).
  change (φ 0) with 0 in E.
  destruct (sift_down_spec ((φ (s - 1)) - (φ 0)) (s - 1) 0 h.[0 <- h.[s - 1]]
              (Zwf_well_founded 0 ((φ (s - 1)) - (φ 0))) eq_refl) as (L & P & Q).
  - rewrite alength_set. lia.
  - change (φ 0) with 0. rewrite Hs1.
    apply (inv_dn_eqon _ _ (upd (rd h) 0 (rd h ((φ s) - 1)))).
    + intros j Hj. symmetry. rewrite E by exact Hj. rewrite <- Hs1, rd_int. reflexivity.
    + apply dn_init; [exact Hh | lia].
  - split; [etransitivity; [exact L|]; rewrite alength_set; reflexivity|].
    rewrite <- Hs1 in E. split; [rewrite <- Hs1; exact P|].
    eapply perm_trans; [apply cnt_extract; lia|].
    rewrite <- Hs1.
    change (rd h 0) with (rd h (φ 0)). rewrite rd_int. apply perm_skip.
    eapply perm_trans; [|apply Permutation_sym; exact Q].
    rewrite (cnt_eqon _ _ _ E). rewrite rd_int. apply Permutation_refl.
Qed.

(* ------------------------------------------------------------------ *)
(* Generic list facts                                                  *)
(* ------------------------------------------------------------------ *)

Lemma nodup_filter_nth : forall (f : N -> bool) (l : list N) i j,
  NoDup (filter f l) -> (i < List.length l)%nat -> (j < List.length l)%nat ->
  nth i l 0%N = nth j l 0%N -> f (nth i l 0%N) = true -> i = j.
Proof.
  intros f l. induction l as [|a l IH]; intros i j ND Hi Hj E F; simpl in *; [lia|].
  destruct i as [|i], j as [|j]; auto.
  - exfalso. rewrite F in ND. inversion ND as [|? ? Hn _]; subst. apply Hn.
    apply filter_In. split; [first [rewrite E | idtac]; apply nth_In; lia | exact F].
  - exfalso. rewrite <- E in ND. rewrite F in ND.
    inversion ND as [|? ? Hn _]; subst. apply Hn.
    apply filter_In. split; [apply nth_In; lia | exact F].
  - f_equal. apply IH; auto; try lia.
    destruct (f a); [inversion ND; auto | exact ND].
Qed.

Lemma in_entry : forall (l : list N) x, In x l -> exists c, (c < len l)%N /\ entry l c = x.
Proof.
  intros l x H. destruct (In_nth l x 0%N H) as [i [Hi Ei]].
  exists (N.of_nat i). unfold len, entry. rewrite Nat2N.id. split; [lia | exact Ei].
Qed.

Lemma filter_len_split : forall (f : N -> bool) (l : list N),
  (List.length (filter f l) + List.length (filter (fun x => negb (f x)) l))%nat
  = List.length l.
Proof.
  intros f l. induction l as [|a l IH]; simpl; [reflexivity|].
  destruct (f a); simpl; lia.
Qed.

Lemma max_exists : forall (f : N -> N) (l : list N), l <> [] ->
  exists x, In x l /\ forall z, In z l -> (f z <= f x)%N.
Proof.
  intros f l. induction l as [|a l IH]; intros Hne; [congruence|].
  destruct l as [|b l'].
  - exists a. split; [left; reflexivity|]. intros z [<-|[]]. lia.
  - destruct (IH ltac:(discriminate)) as [x [Hx Hm]].
    destruct (N.le_ge_cases (f a) (f x)).
    + exists x. split; [right; exact Hx|]. intros z [<-|Hz]; [lia | apply Hm; exact Hz].
    + exists a. split; [left; reflexivity|].
      intros z [<-|Hz]; [lia | pose proof (Hm z Hz); lia].
Qed.

Definition yrsl (d : nat) : list N := map (fun j => (2011 + N.of_nat j)%N) (seq 0 d).

Lemma in_yrsl : forall d Y, In Y (yrsl d) <-> (2011 <= Y < 2011 + N.of_nat d)%N.
Proof.
  intros d Y. unfold yrsl. rewrite in_map_iff. split.
  - intros [j [<- Hj]]. rewrite in_seq in Hj. lia.
  - intros HY. exists (N.to_nat (Y - 2011)). rewrite in_seq. lia.
Qed.

Lemma nodup_yrsl : forall d, NoDup (yrsl d).
Proof.
  intros d. apply Injective_map_NoDup; [|apply seq_NoDup].
  intros a b E. lia.
Qed.

Lemma len_yrsl : forall d, List.length (yrsl d) = d.
Proof. intros d. unfold yrsl. rewrite length_map, length_seq. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* The math side: the column_schedule exists and is unique                   *)
(* ------------------------------------------------------------------ *)

Local Open Scope N_scope.

(** [moose] has entered by [year] and has not won in any earlier year, according to
    [winner]. *)
Definition column_contender (all_years : list N)
  (winner : N -> N) (year moose : N)
    : Prop :=
  moose < len all_years /\ entry all_years moose <= year /\
  forall year', 2011 <= year' < year ->
    winner year' <> moose.

(** [winner] selects, for each year covered by the data, a competing moose at least
    as strong as every other column_contender. *)
Definition column_schedule (year_count : N)
  (all_years all_strengths : list N)
    (winner : N -> N) : Prop :=
  forall year, data_year year_count year ->
    column_contender all_years winner year (winner year) /\
    forall moose, column_contender all_years winner year moose ->
      entry all_strengths moose <= entry all_strengths
        (winner year).

(** ** Correctness *)

Definition knigs_columns_spec
    (pool_size year_count karl_year karl_strength : N)
    (other_years other_strengths : list N) (output : option
      N) : Prop :=
  (exists winner, column_schedule year_count (karl_year ::
    other_years)
            (karl_strength :: other_strengths)
            winner) /\
  forall winner, column_schedule year_count (karl_year ::
    other_years)
                   (karl_strength :: other_strengths) winner
            ->
    forall year, output = Some year <->
      data_year year_count year /\ winner year = 0.

Local Close Scope N_scope.

Local Open Scope N_scope.
Lemma pool_fields (test : N -> bool) herd :
  map fst (filter (fun m : moose => test (fst m)) herd) = filter test (map fst herd).
Proof. induction herd as [|m ms IH]; simpl; [reflexivity|]. destruct (test (fst m)); simpl; now rewrite IH. Qed.

Lemma initial_pool_size k n y p rows : valid_input k n y p rows ->
  len (filter (N.eqb 2011) (y :: map fst rows)) = k.
Proof.
  intros [_ _ _ _ _ _ Pool _ _].
  unfold len in *. rewrite <- (length_map fst) in Pool.
    rewrite (pool_fields (fun year => (year =? 2011)%N)) in Pool. simpl map in Pool.
    rewrite <- Pool. f_equal. f_equal. apply filter_ext. intro year. apply N.eqb_sym.
Qed.
Local Close Scope N_scope.

Section Problem.

Variables (k n y p : N) (others : list moose).
Hypothesis Hv : valid_input k n y p others.
Local Notation ys := (map fst others).
Local Notation ps := (map snd others).

Local Open Scope N_scope.
Lemma other_year_count : len ys = n + k - 2.
Proof. unfold len. rewrite length_map. exact (vi_count _ _ _ _ _ Hv). Qed.
Lemma other_year_bounds : Forall (data_year n) ys.
Proof. rewrite Forall_map. eapply Forall_impl; [|exact (vi_moose _ _ _ _ _ Hv)]. intros [a b] H. exact (proj1 H). Qed.
Lemma other_strength_bounds : Forall (fun strength => strength <= 2 ^ 31 - 1) ps.
Proof. rewrite Forall_map. eapply Forall_impl; [|exact (vi_moose _ _ _ _ _ Hv)]. intros [a b] H. exact (proj2 H). Qed.
Lemma newcomer_years : NoDup (filter (fun year => negb (year =? 2011)) (y :: ys)).
Proof.
  pose proof (vi_newcomers _ _ _ _ _ Hv) as H.
  rewrite (pool_fields (fun year => negb (year =? 2011))) in H. exact H.
Qed.
Local Close Scope N_scope.

Local Notation yrs := (y :: ys).
Local Notation strs := (p :: ps).
Local Notation M := (len (y :: ys)).

Lemma len_ys_ps : List.length ps = List.length ys.
Proof. now rewrite !length_map. Qed.

Lemma M_val : M = (n + k - 1)%N.
Proof.
  pose proof (other_year_count). pose proof (vi_n _ _ _ _ _ Hv).
  pose proof (vi_k _ _ _ _ _ Hv). unfold len in *. simpl List.length. lia.
Qed.

Lemma yr_range : forall c, (c < M)%N -> (2011 <= entry yrs c <= 2011 + n - 1)%N.
Proof.
  intros c Hc.
  assert (F : Forall (fun z => (2011 <= z <= 2011 + n - 1)%N) yrs)
    by (constructor; [exact (vi_y _ _ _ _ _ Hv) | exact (other_year_bounds)]).
  rewrite Forall_nth in F. unfold entry. apply F. unfold len in Hc. lia.
Qed.

Lemma str_range : forall c, (c < M)%N -> (entry strs c <= 2 ^ 31 - 1)%N.
Proof.
  intros c Hc.
  assert (F : Forall (fun z => (z <= 2 ^ 31 - 1)%N) strs)
    by (constructor; [exact (vi_p _ _ _ _ _ Hv) | exact (other_strength_bounds)]).
  rewrite Forall_nth in F. unfold entry. apply F. pose proof len_ys_ps.
  unfold len in Hc. simpl List.length in *. lia.
Qed.

Lemma str_inj : forall c1 c2, (c1 < M)%N -> (c2 < M)%N ->
  entry strs c1 = entry strs c2 -> c1 = c2.
Proof.
  intros c1 c2 H1 H2 E. pose proof (vi_strengths _ _ _ _ _ Hv) as ND.
  change (NoDup strs) in ND.
  rewrite (NoDup_nth _ 0%N) in ND. unfold entry in E. pose proof len_ys_ps.
  unfold len in H1, H2. simpl List.length in *.
  assert (N.to_nat c1 = N.to_nat c2) by (apply ND; simpl List.length; lia).
  lia.
Qed.

Lemma nc_uniq : forall c1 c2, (c1 < M)%N -> (c2 < M)%N ->
  entry yrs c1 = entry yrs c2 -> entry yrs c1 <> 2011%N -> c1 = c2.
Proof.
  intros c1 c2 H1 H2 E Hne. pose proof (newcomer_years) as ND.
  unfold entry in E, Hne. unfold len in H1, H2.
  assert (N.to_nat c1 = N.to_nat c2); [|lia].
  eapply nodup_filter_nth; [exact ND | lia | lia | exact E |].
  rewrite Bool.negb_true_iff, N.eqb_neq. exact Hne.
Qed.

Lemma year_ex : forall Z, (2011 <= Z <= 2010 + n)%N ->
  exists c, (c < M)%N /\ entry yrs c = Z.
Proof.
  intros Z HZ. destruct (N.eq_dec Z 2011) as [->|HZ2].
  - pose proof (initial_pool_size k n y p others Hv) as Hp. pose proof (vi_k _ _ _ _ _ Hv).
    destruct (filter (N.eqb 2011) yrs) as [|x l] eqn:Ef; [unfold len in Hp; simpl in Hp; lia|].
    assert (Hx : In x (filter (N.eqb 2011) yrs)) by (rewrite Ef; left; reflexivity).
    rewrite filter_In, N.eqb_eq in Hx. destruct Hx as [Hx <-].
    exact (in_entry _ _ Hx).
  - set (Lf := filter (fun z => negb (z =? 2011)%N) yrs).
    assert (HLf : List.length Lf = (N.to_nat n - 1)%nat).
    { pose proof (filter_len_split (N.eqb 2011) yrs) as Hs.
      replace (filter (fun x => negb (N.eqb 2011 x)) yrs) with Lf in Hs
        by (apply filter_ext; intro a; rewrite N.eqb_sym; reflexivity).
      pose proof (initial_pool_size k n y p others Hv) as Hp. pose proof M_val as HM.
      pose proof (vi_n _ _ _ _ _ Hv). pose proof (vi_k _ _ _ _ _ Hv).
      unfold len in Hp, HM. lia. }
    set (R := map (fun j => (2012 + N.of_nat j)%N) (seq 0 (N.to_nat n - 1))).
    assert (HR : List.length R = (N.to_nat n - 1)%nat)
      by (unfold R; rewrite length_map, length_seq; reflexivity).
    assert (Inc : incl Lf R).
    { intros x Hx. unfold Lf in Hx. rewrite filter_In, Bool.negb_true_iff, N.eqb_neq in Hx.
      destruct Hx as [Hx Hx2]. destruct (in_entry _ _ Hx) as [c [Hc Ec]].
      pose proof (yr_range c Hc). unfold R. rewrite in_map_iff.
      exists (N.to_nat (x - 2012)). rewrite in_seq. lia. }
    pose proof (@NoDup_length_incl _ Lf R (newcomer_years) ltac:(lia) Inc)
      as Inc2.
    assert (HZR : In Z R) by (unfold R; rewrite in_map_iff;
      exists (N.to_nat (Z - 2012)); rewrite in_seq; lia).
    specialize (Inc2 Z HZR). unfold Lf in Inc2. rewrite filter_In in Inc2.
    exact (in_entry _ _ (proj1 Inc2)).
Qed.

Definition ms : list N := map N.of_nat (seq 0 (N.to_nat M)).

Lemma in_ms : forall c, In c ms <-> (c < M)%N.
Proof.
  intros c. unfold ms. rewrite in_map_iff. split.
  - intros [j [<- Hj]]. rewrite in_seq in Hj. lia.
  - intros Hc. exists (N.to_nat c). rewrite in_seq. lia.
Qed.

Lemma nodup_ms : NoDup ms.
Proof.
  unfold ms. apply Injective_map_NoDup; [|apply seq_NoDup].
  intros a b E. lia.
Qed.

Lemma contender_W : forall w d c,
  column_contender yrs w (2011 + N.of_nat d) c <->
  (c < M)%N /\ (entry yrs c <= 2011 + N.of_nat d)%N /\ ~ In c (map w (yrsl d)).
Proof.
  intros w d c. unfold column_contender. split.
  - intros [H1 [H2 H3]]. split; [exact H1|]. split; [exact H2|].
    intros Hin. rewrite in_map_iff in Hin. destruct Hin as [Y' [E HY']].
    rewrite in_yrsl in HY'. exact (H3 Y' HY' E).
  - intros [H1 [H2 H3]]. split; [exact H1|]. split; [exact H2|].
    intros Y' HY' E. apply H3. rewrite in_map_iff. exists Y'. split; [exact E|].
    rewrite in_yrsl. exact HY'.
Qed.

Lemma some_contender : forall w d, (2011 + N.of_nat d <= 2010 + n)%N ->
  exists c, column_contender yrs w (2011 + N.of_nat d) c.
Proof.
  intros w d Hd.
  set (Y := (2011 + N.of_nat d)%N).
  set (L := filter (fun c => entry yrs c <=? Y)%N ms).
  assert (Hlen : (S d <= List.length L)%nat).
  { rewrite <- (len_yrsl (S d)), <- (length_map (entry yrs) L).
    apply NoDup_incl_length; [apply nodup_yrsl|].
    intros x Hx. rewrite in_yrsl in Hx.
    destruct (year_ex x ltac:(unfold Y in *; lia)) as [c [Hc Ec]].
    apply in_map_iff. exists c. split; [exact Ec|].
    apply filter_In. split; [apply in_ms; exact Hc | apply N.leb_le; unfold Y; lia]. }
  set (W := map w (yrsl d)).
  destruct (existsb (fun c => negb (existsb (N.eqb c) W)) L) eqn:Eb.
  - rewrite existsb_exists in Eb. destruct Eb as [c [Hc Hn]].
    exists c. apply contender_W. unfold L in Hc. rewrite filter_In, in_ms, N.leb_le in Hc.
    split; [tauto|]. split; [tauto|].
    intros Hin. assert (existsb (N.eqb c) W = true)
      by (apply existsb_exists; exists c; split; [exact Hin | apply N.eqb_refl]).
    rewrite H in Hn. discriminate.
  - exfalso.
    assert (Inc : incl L W).
    { intros c Hc. destruct (existsb (N.eqb c) W) eqn:E2.
      - rewrite existsb_exists in E2. destruct E2 as [x [Hx Ex]].
        rewrite N.eqb_eq in Ex. subst x. exact Hx.
      - assert (existsb (fun c => negb (existsb (N.eqb c) W)) L = true)
          by (apply existsb_exists; exists c; split; [exact Hc | rewrite E2; reflexivity]).
        congruence. }
    pose proof (@NoDup_incl_length _ _ _ (NoDup_filter _ nodup_ms) Inc) as Hl.
    unfold W in Hl. rewrite length_map, len_yrsl in Hl. fold L in Hl. lia.
Qed.

Lemma max_contender : forall w d, (2011 + N.of_nat d <= 2010 + n)%N ->
  exists x, column_contender yrs w (2011 + N.of_nat d) x /\
    forall c, column_contender yrs w (2011 + N.of_nat d) c -> (entry strs c <= entry strs x)%N.
Proof.
  intros w d Hd.
  set (W := map w (yrsl d)).
  set (C := filter (fun c => andb (entry yrs c <=? 2011 + N.of_nat d)%N
                             (negb (existsb (N.eqb c) W))) ms).
  assert (Cin : forall c, In c C <-> column_contender yrs w (2011 + N.of_nat d) c).
  { intros c. unfold C. rewrite filter_In, contender_W, in_ms, Bool.andb_true_iff,
      N.leb_le, Bool.negb_true_iff.
    assert (existsb (N.eqb c) W = false <-> ~ In c W).
    { split.
      - intros E Hin. assert (existsb (N.eqb c) W = true)
          by (apply existsb_exists; exists c; split; [exact Hin | apply N.eqb_refl]).
        congruence.
      - intros Hn. destruct (existsb (N.eqb c) W) eqn:E; [|reflexivity].
        exfalso. rewrite existsb_exists in E. destruct E as [x [Hx Ex]].
        rewrite N.eqb_eq in Ex. subst x. exact (Hn Hx). }
    fold W. tauto. }
  destruct (some_contender w d Hd) as [c0 Hc0].
  destruct (max_exists (entry strs) C) as [x [Hx Hm]].
  - intros E. apply Cin in Hc0. rewrite E in Hc0. destruct Hc0.
  - exists x. split; [apply Cin; exact Hx|]. intros c Hc. apply Hm. apply Cin. exact Hc.
Qed.

Lemma contender_ext : forall w w' Y c,
  (forall Y', (2011 <= Y' < Y)%N -> w Y' = w' Y') ->
  column_contender yrs w Y c <-> column_contender yrs w' Y c.
Proof.
  intros w w' Y c E. unfold column_contender. split; intros [A [B C]]; (split; [exact A|]);
    (split; [exact B|]); intros Y' HY'; [rewrite <- E | rewrite E]; auto.
Qed.

Definition sched_at (w : N -> N) (Y : N) : Prop :=
  column_contender yrs w Y (w Y) /\
  forall c, column_contender yrs w Y c -> (entry strs c <= entry strs (w Y))%N.

Lemma sched_upto : forall d, (N.of_nat d <= n)%N ->
  exists w, forall Y, (2011 <= Y < 2011 + N.of_nat d)%N -> sched_at w Y.
Proof.
  induction d as [|d IH]; intros Hd.
  - exists (fun _ => 0%N). intros Y HY. lia.
  - destruct (IH ltac:(lia)) as [w Hw].
    destruct (max_contender w d ltac:(lia)) as [x [Hx Hm]].
    set (w' := fun Z => if (Z =? 2011 + N.of_nat d)%N then x else w Z).
    assert (Eo : forall Z, Z <> (2011 + N.of_nat d)%N -> w' Z = w Z)
      by (intros Z HZ; unfold w'; rewrite (proj2 (N.eqb_neq _ _) HZ); reflexivity).
    assert (Ex : w' (2011 + N.of_nat d)%N = x) by (unfold w'; rewrite N.eqb_refl; reflexivity).
    exists w'. intros Y HY.
    assert (Ext : forall Y', (2011 <= Y' < Y)%N -> (Y < 2011 + N.of_nat (S d))%N ->
              w Y' = w' Y' /\ (Y' < 2011 + N.of_nat d)%N).
    { intros Y' HY' HY2. destruct (N.eq_dec Y' (2011 + N.of_nat d)).
      - lia.
      - rewrite Eo by assumption. split; [reflexivity | lia]. }
    unfold sched_at.
    destruct (N.eq_dec Y (2011 + N.of_nat d)) as [->|HY'].
    + rewrite Ex.
      assert (CE : forall c, column_contender yrs w (2011 + N.of_nat d) c <->
                             column_contender yrs w' (2011 + N.of_nat d) c)
        by (intros c; apply contender_ext; intros Y' HY'; apply (Ext Y' HY'); lia).
      split; [apply CE; exact Hx|]. intros c Hc. apply Hm. apply CE. exact Hc.
    + rewrite Eo by exact HY'.
      destruct (Hw Y ltac:(lia)) as [C1 M1].
      assert (CE : forall c, column_contender yrs w Y c <-> column_contender yrs w' Y c)
        by (intros c; apply contender_ext; intros Y' HY2; apply (Ext Y' HY2); lia).
      split; [apply CE; exact C1|]. intros c Hc. apply M1. apply CE. exact Hc.
Qed.

Lemma sched_exists : exists w, column_schedule n yrs strs w.
Proof.
  destruct (sched_upto (N.to_nat n) ltac:(lia)) as [w Hw].
  exists w. intros Y HY. unfold data_year in HY. apply Hw. lia.
Qed.

Lemma sched_uniq : forall w w', column_schedule n yrs strs w -> column_schedule n yrs strs w' ->
  forall Y, data_year n Y -> w Y = w' Y.
Proof.
  intros w w' Hw Hw'.
  assert (A : forall d Y, (2011 <= Y < 2011 + N.of_nat d)%N -> data_year n Y -> w Y = w' Y).
  { induction d as [|d IH]; intros Y HY HdY; [lia|].
    destruct (N.lt_ge_cases Y (2011 + N.of_nat d)); [apply IH; auto; lia|].
    assert (Ext : forall Y', (2011 <= Y' < Y)%N -> w Y' = w' Y').
    { intros Y' HY'. apply IH; [lia|]. unfold data_year in *. lia. }
    destruct (Hw Y HdY) as [C1 M1]. destruct (Hw' Y HdY) as [C2 M2].
    pose proof (M1 (w' Y) (proj2 (contender_ext w w' Y _ Ext) C2)).
    pose proof (M2 (w Y) (proj1 (contender_ext w w' Y _ Ext) C1)).
    apply str_inj; [exact (proj1 C1) | exact (proj1 C2) | lia]. }
  intros Y HY. apply (A (N.to_nat Y)); [unfold data_year in HY; lia | exact HY].
Qed.

(* ------------------------------------------------------------------ *)
(* The machine side                                                    *)
(* ------------------------------------------------------------------ *)

Lemma uint_val : forall (x : uint) (v : N), repr x v -> (φ x) = Z.of_N v.
Proof.
  intros x v H. cbv [repr repr_uint] in H. rewrite <- H.
  pose proof (to_Z_bounded x). rewrite Z2N.id by lia. reflexivity.
Qed.

Lemma moose_field (xt : moose_array) (rows : list (N * N))
    (f : uint * uint -> uint) (g : N * N -> N) :
  repr xt rows -> (forall x r, repr x r -> repr (f x) (g r)) ->
  forall k : int, (φ k < Z.of_nat (List.length (map g rows)))%Z ->
  φ (f xt.[k]) = Z.of_N (nth (Z.to_nat (φ k)) (map g rows) 0%N).
Proof.
  intros [_ H] F i K. rewrite length_map in K.
  pose proof (to_Z_bounded i) as B.
  assert (I : (Z.to_nat (φ i) < List.length rows)%nat)
    by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by exact (proj1 B); exact K).
  destruct (H _ I) as (r & E & R).
  rewrite Z2Nat.id, of_to_Z in R by exact (proj1 B).
  pose proof (eq_trans (nth_error_map g _ rows) (f_equal (option_map g) E)) as G.
  rewrite (nth_error_nth _ _ 0%N G).
  pose proof (F _ _ R) as V. unfold repr, repr_uint in V.
  transitivity (Z.of_N (Z.to_N (φ (f xt.[i])))).
  - symmetry. apply Z2N.id, to_Z_bounded.
  - exact (f_equal Z.of_N V).
Qed.

Lemma entry_succ : forall (a : N) (l : list N) (z : Z), 0 <= z ->
  entry (a :: l) (Z.to_N z + 1) = nth (Z.to_nat z) l 0%N.
Proof.
  intros a l z Hz. unfold entry.
  replace (N.to_nat (Z.to_N z + 1)) with (S (Z.to_nat z)) by lia. reflexivity.
Qed.

Variables (nx yx px : uint) (ysx : moose_array).
Hypotheses (Rn : repr nx n) (Ry : repr yx y) (Rp : repr px p)
  (Ly : φ (PArray.length ysx) = Z.of_nat (List.length ys))
  (Rys : forall i : int, (φ i < Z.of_nat (List.length ys))%Z -> φ (fst ysx.[i]) = Z.of_N (nth (Z.to_nat (φ i)) ys 0%N))
  (Rps : forall i : int, (φ i < Z.of_nat (List.length ps))%Z -> φ (snd ysx.[i]) = Z.of_N (nth (Z.to_nat (φ i)) ps 0%N)).

Local Notation Sz c := (Z.of_N (entry (p :: ps) c)).
Local Notation Ez c := (Z.of_N (entry (y :: ys) c)).

Lemma bounds : (1 <= n <= 100000)%N /\ (1 <= k <= 100000)%N /\
  M = (n + k - 1)%N /\ Z.of_nat (List.length ys) = Z.of_N (n + k - 2).
Proof.
  pose proof (vi_n _ _ _ _ _ Hv). pose proof (vi_k _ _ _ _ _ Hv).
  pose proof (other_year_count). pose proof M_val. unfold len in *.
  split; [lia|]. split; [lia|]. split; [lia|]. lia.
Qed.

Lemma M_len : Z.of_N M = Z.of_nat (List.length ys) + 1.
Proof. unfold len. simpl List.length. lia. Qed.

Definition FillInv (c : N) (st : array int * int * array int) : Prop :=
  let '(h, s, t) := st in
  (φ (PArray.length h)) = Z.of_N M /\ (φ (PArray.length t)) = Z.of_N n /\
  hp (rd h) (φ s) /\ (φ s) <= Z.of_N c /\ NoDup (cnt (rd h) (φ s)) /\
  (forall v, In v (cnt (rd h) (φ s)) <->
     exists c', (c' < c)%N /\ entry yrs c' = 2011%N /\ Sz c' = v) /\
  (forall c', (c' < c)%N -> entry yrs c' <> 2011%N -> rd t (Ez c' - 2011) = Sz c').

Lemma step_inv : forall c st (yr sv : int), FillInv c st -> (c < M)%N ->
  (φ yr) = Ez c -> (φ sv) = Sz c -> FillInv (c + 1) (step st yr sv).
Proof.
  intros c [[h s] t] yr sv Hi Hc Hyr Hsv.
  destruct Hi as (Lh & Lt & Hh & Hs & ND & Mem & Tb).
  pose proof (yr_range c Hc) as Rc. pose proof (str_range c Hc) as Sc.
  destruct bounds as (Bn & Bk & BM & Bys).
  pose proof (to_Z_bounded s) as Bs.
  unfold step.
  destruct (yr =? 2011)%uint63 eqn:Ey.
  - rewrite eqb_spec in Ey. subst yr. change (φ 2011) with 2011 in Hyr.
    assert (Ec : entry yrs c = 2011%N) by lia.
    destruct (insert_spec h s sv ltac:(lia) Hh) as (L & P & Q).
    assert (Hs1 : (φ (s + 1)) = (φ s) + 1) by sia.
    cbv beta iota zeta delta [FillInv]. rewrite Hs1.
    split; [rewrite L; exact Lh|]. split; [exact Lt|]. split; [exact P|].
    split; [lia|]. split.
    + apply (Permutation_NoDup (Permutation_sym Q)). constructor; [|exact ND].
      intros Hin. apply Mem in Hin. destruct Hin as (c' & Hc' & Ec' & Sc').
      assert (c' = c) by (apply str_inj; lia). lia.
    + split.
      * intros v. split.
        -- intros Hin. apply (Permutation_in _ Q) in Hin. destruct Hin as [<-|Hin].
           ++ exists c. split; [lia|]. split; [exact Ec | lia].
           ++ apply Mem in Hin. destruct Hin as (c' & Hc' & Ec' & Sc').
              exists c'. split; [lia|]. split; assumption.
        -- intros (c' & Hc' & Ec' & Sc'). apply (Permutation_in _ (Permutation_sym Q)).
           destruct (N.eq_dec c' c) as [->|Hne]; [left; lia|].
           right. apply Mem. exists c'. split; [lia|]. split; assumption.
      * intros c' Hc' Ec'. apply Tb; [|exact Ec'].
        destruct (N.eq_dec c' c) as [->|Hne]; [contradiction | lia].
  - rewrite eqb_false_spec in Ey.
    assert (Ec : entry yrs c <> 2011%N).
    { intros E. apply Ey. apply to_Z_inj. rewrite Hyr. change (φ 2011) with 2011. lia. }
    assert (Hix : (φ (yr - 2011)) = Ez c - 2011) by (change (φ 2011) with 2011 in *; sia).
    cbv beta iota zeta delta [FillInv].
    split; [exact Lh|]. split; [rewrite alength_set; exact Lt|]. split; [exact Hh|].
    split; [lia|]. split; [exact ND|]. split.
    + intros v. rewrite Mem. split; intros (c' & Hc' & Ec' & Sc'); exists c';
        (split; [|split; assumption]); [lia|].
      destruct (N.eq_dec c' c) as [->|Hne]; [contradiction | lia].
    + intros c' Hc' Ec'.
      assert (Hc'M : (c' < M)%N) by lia. pose proof (yr_range c' Hc'M).
      rewrite rd_set; [| rewrite Hix, Lt; lia | rewrite wB_val; lia].
      unfold upd. destruct (Z.eqb_spec (Ez c' - 2011) (φ (yr - 2011))) as [E|E].
      * assert (c' = c) by (apply nc_uniq; [exact Hc'M | exact Hc | lia | exact Ec']).
        subst c'. lia.
      * apply Tb; [|exact Ec']. destruct (N.eq_dec c' c) as [->|Hne]; [lia | lia].
Qed.

Lemma fill_inv : forall z (i : int) st (H : Acc (Zwf 0) (gap (PArray.length ysx) i)),
  gap (PArray.length ysx) i = z -> (φ i) <= (φ (PArray.length ysx)) ->
  FillInv (Z.to_N (φ i) + 1) st ->
  FillInv M (fill ysx (PArray.length ysx) i st H).
Proof.
  intros z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i st H Hz Hi Hinv. rewrite fill_eq.

  pose proof len_ys_ps as Lyp.
  destruct bounds as (Bn & Bk & BM & Bys).
  pose proof (to_Z_bounded i) as Bi.
  destruct (bdec (i <? PArray.length ysx)%uint63) as [Hlt|Hge].
  - pose proof Hlt as Hlt'. rewrite ltb_spec in Hlt'.
    assert (Hi1 : (φ (i + 1)) = (φ i) + 1) by sia.
    eapply IH; [rewrite <- Hz; apply dec_step; exact Hlt | reflexivity | lia |].
    replace (Z.to_N (φ (i + 1)) + 1)%N with ((Z.to_N (φ i) + 1) + 1)%N by lia.
    pose proof M_len as HML.
    apply step_inv; [exact Hinv | lia | |].
    + rewrite entry_succ by lia. apply Rys; lia.
    + rewrite entry_succ by lia. apply Rps; lia.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hge.
    pose proof M_len as HML.
    replace M with (Z.to_N (φ i) + 1)%N; [exact Hinv|]. lia.
Qed.

Definition SimInv (w : N -> N) (d : int) (h : array int) (s : int) (t : array int) : Prop :=
  (φ (PArray.length h)) = Z.of_N M /\ (φ (PArray.length t)) = Z.of_N n /\
  hp (rd h) (φ s) /\ (φ s) <= Z.of_N M /\ NoDup (cnt (rd h) (φ s)) /\
  (forall v, In v (cnt (rd h) (φ s)) <->
     exists c, column_contender yrs w (2011 + Z.to_N (φ d)) c /\ Sz c = v) /\
  (forall Y', (2011 <= Y' < 2011 + Z.to_N (φ d))%N -> w Y' <> 0%N) /\
  (forall c, (c < M)%N -> entry yrs c <> 2011%N -> rd t (Ez c - 2011) = Sz c).

Lemma sim_inv : forall w, column_schedule n yrs strs w ->
  forall z (d : int) h s t (H : Acc (Zwf 0) (gap nx d)),
  gap nx d = z -> (φ d) < (φ nx) -> SimInv w d h s t ->
  exists o, repr (sim t h nx px s d H : option uint) o /\
    (forall Y', o = Some Y' <-> data_year n Y' /\ w Y' = 0%N).
Proof.
  intros w Hw z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros d h s t H Hz Hd Hi.
  destruct Hi as (Lh & Lt & Hh & Hs & ND & Mem & Kn & Tb).
  pose proof (uint_val _ _ Rn) as En. pose proof (uint_val _ _ Rp) as Ep.
  destruct bounds as (Bn & Bk & BM & Bys).
  pose proof (to_Z_bounded d) as Bd. pose proof (to_Z_bounded s) as Bs.
  set (Y := (2011 + Z.to_N (φ d))%N) in *.
  assert (HdY : data_year n Y) by (unfold data_year, Y; lia).
  destruct (Hw Y HdY) as [Cw Mw].
  assert (Hin : In (Sz (w Y)) (cnt (rd h) (φ s)))
    by (apply Mem; exists (w Y); split; [exact Cw | reflexivity]).
  assert (Hs0 : 0 < (φ s))
    by (apply in_cnt in Hin; destruct Hin as [j [Hj _]]; lia).
  assert (Htop : (φ (h.[0])) = Sz (w Y)).
  { assert (I0 : In (rd h 0) (cnt (rd h) (φ s)))
      by (apply in_cnt; exists 0; split; [lia | reflexivity]).
    apply Mem in I0. destruct I0 as [c0 [C0 S0]].
    pose proof (Mw c0 C0) as M0.
    destruct (proj1 (in_cnt _ _ _) Hin) as [j [Hj Ej]].
    pose proof (hp_max _ _ Hh j Hj) as Mx.
    assert (c0 = w Y) by (apply str_inj; [exact (proj1 C0) | exact (proj1 Cw) | lia]).
    subst c0. change (φ (h.[0])) with (rd h 0). lia. }
  rewrite sim_eq.
  destruct (bdec (d <? nx)%uint63) as [Hd'|Hd'].
  2:{ exfalso. rewrite <- Bool.not_true_iff_false, ltb_spec in Hd'. lia. }
  assert (Es : (s =? 0)%uint63 = false)
    by (rewrite eqb_false_spec; intro E; rewrite E in Hs0; change (φ 0) with 0 in Hs0; lia).
  rewrite Es. cbv zeta.
  assert (Hd2 : (φ (2011 + d)) = 2011 + (φ d)) by (change (φ 2011) with 2011; sia).
  assert (Ep0 : (φ px) = Sz 0%N) by exact Ep.
  destruct (h.[0] =? px)%uint63 eqn:Et.
  - rewrite eqb_spec in Et.
    assert (HwY : w Y = 0%N).
    { apply str_inj; [exact (proj1 Cw) | unfold len; simpl List.length; lia |].
      rewrite Et in Htop. lia. }
    exists (Some Y). split.
    + cbv [repr repr_option repr_uint]. rewrite Hd2. unfold Y. lia.
    + intros Y'. split.
      * intros E. injection E as <-. split; [exact HdY | exact HwY].
      * intros [HdY' Hw0]. f_equal.
        destruct (N.lt_total Y' Y) as [Hlt|[Heq|Hgt]].
        -- exfalso. apply (Kn Y'); [unfold data_year, Y in *; lia | exact Hw0].
        -- symmetry. exact Heq.
        -- exfalso. destruct (Hw Y' HdY') as [[_ [_ C3]] _].
           apply (C3 Y); [unfold Y in *; lia | rewrite Hw0, HwY; reflexivity].
  - rewrite eqb_false_spec in Et.
    assert (HwY : w Y <> 0%N).
    { intros E. apply Et. apply to_Z_inj. rewrite Htop, Ep0, E. reflexivity. }
    destruct (d + 1 <? nx)%uint63 eqn:Ed.
    + rewrite ltb_spec in Ed.
      assert (Hd1 : (φ (d + 1)) = (φ d) + 1) by sia.
      destruct (extract_spec h s ltac:(lia) Hh) as (L1 & P1 & Q1).
      set (h1 := extract h s) in *.
      destruct (year_ex (Y + 1) ltac:(unfold Y; lia)) as [cn [Hcn Ecn]].
      assert (Ecn2 : entry yrs cn <> 2011%N) by (unfold Y in Ecn; lia).
      assert (Htn : (φ (t.[d + 1])) = Sz cn).
      { rewrite <- rd_int. rewrite <- (Tb cn Hcn Ecn2). f_equal.
        rewrite Ecn, Hd1. unfold Y. lia. }
      assert (Hs1 : (φ (s - 1)) = (φ s) - 1) by sia.
      destruct (insert_spec h1 (s - 1) t.[d + 1] ltac:(rewrite L1; lia)
                  ltac:(rewrite Hs1; exact P1)) as (L2 & P2 & Q2).
      rewrite Hs1 in P2, Q2. replace ((φ s) - 1 + 1) with (φ s) in P2, Q2 by lia.
      pose proof (Permutation_NoDup Q1 ND) as ND'.
      apply NoDup_cons_iff in ND'. destruct ND' as [Hn1 ND1].
      assert (Mem1 : forall v, In v (cnt (rd h1) ((φ s) - 1)) <->
                               In v (cnt (rd h) (φ s)) /\ v <> (φ (h.[0]))).
      { intros v. split.
        - intros Hq. split.
          + apply (Permutation_in _ (Permutation_sym Q1)). right. exact Hq.
          + intros ->. contradiction.
        - intros [Hq Hne]. apply (Permutation_in _ Q1) in Hq.
          destruct Hq as [E|Hq]; [congruence | exact Hq]. }
      eapply IH; [rewrite <- Hz; apply dec_step; exact Hd' | reflexivity | lia |].
      assert (EY1 : (2011 + Z.to_N (φ (d + 1)))%N = (Y + 1)%N)
        by (rewrite Hd1; unfold Y; lia).
      unfold SimInv. rewrite EY1.
      split; [rewrite L2, L1; exact Lh|]. split; [exact Lt|]. split; [exact P2|].
      split; [exact Hs|]. split.
      * apply (Permutation_NoDup (Permutation_sym Q2)). constructor; [|exact ND1].
        rewrite Htn. intros Hq. apply Mem1 in Hq. destruct Hq as [Hq _].
        apply Mem in Hq. destruct Hq as [c [Cc Sc]].
        assert (c = cn) by (apply str_inj; [exact (proj1 Cc) | exact Hcn | lia]).
        subst c. destruct Cc as [_ [Ec _]]. rewrite Ecn in Ec. lia.
      * split; [|split].
        -- intros v. split.
           ++ intros Hq. apply (Permutation_in _ Q2) in Hq. destruct Hq as [<-|Hq].
              ** exists cn. split; [|lia]. split; [exact Hcn|]. split; [lia|].
                 intros Y'' HY'' E.
                 assert (HdY'' : data_year n Y'') by (unfold data_year, Y in *; lia).
                 destruct (Hw Y'' HdY'') as [[_ [Ew _]] _]. rewrite E, Ecn in Ew. lia.
              ** apply Mem1 in Hq. destruct Hq as [Hq Hne]. apply Mem in Hq.
                 destruct Hq as [c [Cc Sc]]. exists c. split; [|exact Sc].
                 destruct Cc as [A [B C]]. split; [exact A|]. split; [lia|].
                 intros Y'' HY'' E. destruct (N.eq_dec Y'' Y) as [->|HY2].
                 --- apply Hne. rewrite <- Sc, Htop, E. reflexivity.
                 --- apply (C Y''); [lia | exact E].
           ++ intros [c [Cc Sc]]. apply (Permutation_in _ (Permutation_sym Q2)).
              destruct Cc as [A [B C]].
              destruct (N.eq_dec (entry yrs c) (Y + 1)) as [Ec|Ec].
              ** left. assert (c = cn)
                   by (apply nc_uniq; [exact A | exact Hcn | congruence | unfold Y in *; lia]).
                 subst c. lia.
              ** right. apply Mem1. split.
                 --- apply Mem. exists c. split; [|exact Sc]. split; [exact A|].
                     split; [lia|]. intros Y'' HY'' E. apply (C Y''); [lia | exact E].
                 --- intros E. assert (c = w Y)
                       by (apply str_inj; [exact A | exact (proj1 Cw) | lia]).
                     apply (C Y); [unfold Y; lia | symmetry; assumption].
        -- intros Y' HY'. destruct (N.eq_dec Y' Y) as [->|HY2];
             [exact HwY | apply Kn; unfold Y in *; lia].
        -- exact Tb.
    + rewrite <- Bool.not_true_iff_false, ltb_spec in Ed.
      assert (Hd1 : (φ (d + 1)) = (φ d) + 1) by sia.
      exists None. split; [exact I|]. intros Y'. split; [discriminate|].
      intros [HdY' Hw0]. unfold data_year in HdY'. exfalso.
      destruct (N.eq_dec Y' Y) as [->|HY2]; [exact (HwY Hw0)|].
      apply (Kn Y'); [unfold Y in *; lia | exact Hw0].
Qed.

Lemma impl_correct : forall kx : uint,
  exists o, repr (knigs_impl kx nx yx px ysx) o /\ knigs_columns_spec k n y p ys ps o.
Proof.
  intros kx.
  destruct sched_exists as [w Hw].
  destruct bounds as (Bn & Bk & BM & Bys).
   pose proof (uint_val _ _ Rn) as En.
  pose proof (uint_val _ _ Ry) as Ey. pose proof (uint_val _ _ Rp) as Ep.
  unfold knigs_impl. cbv zeta.
  set (m := PArray.length ysx) in *.
  assert (Hm1 : (φ (m + 1)) = Z.of_N M) by (unfold len in *; simpl List.length in *; sia).
  assert (F0 : FillInv 0 (PArray.make (m + 1) 0%uint63, 0%uint63, PArray.make nx 0%uint63)).
  { cbv beta iota zeta delta [FillInv]. change (φ 0) with 0.
    split.
    { rewrite alength_make. replace (m + 1 <=? PArray.max_length)%uint63 with true;
        [exact Hm1|]. symmetry. rewrite leb_spec, max_length_val. lia. }
    split.
    { rewrite alength_make. replace (nx <=? PArray.max_length)%uint63 with true;
        [exact En|]. symmetry. rewrite leb_spec, max_length_val. lia. }
    split; [intros j Hj; lia|]. split; [lia|]. split; [constructor|].
    split; [|intros c' Hc'; lia].
    intros v. split; [intros []| intros (c' & Hc' & _); lia]. }
  assert (F1 := step_inv 0 _ yx px F0 ltac:(unfold len; simpl List.length; lia) Ey Ep).
  assert (F2 := fill_inv _ 0 _ (Zwf_well_founded 0 (gap m 0)) eq_refl
                  ltac:(change (φ 0) with 0; pose proof (to_Z_bounded m); lia) F1).
  fold m in F2. revert F2.
  destruct (fill ysx m 0 (step (PArray.make (m + 1) 0%uint63, 0%uint63, PArray.make nx 0%uint63) yx px)
              (Zwf_well_founded 0 (gap m 0))) as [[h s] t].
  intros F2. cbv beta iota zeta delta [FillInv] in F2. destruct F2 as (Lh & Lt & Hh & Hs & ND & Mem & Tb).
  assert (SI : SimInv w 0 h s t).
  { unfold SimInv. change (φ 0) with 0. change (Z.to_N 0) with 0%N.
    rewrite N.add_0_r.
    split; [exact Lh|]. split; [exact Lt|]. split; [exact Hh|]. split; [exact Hs|].
    split; [exact ND|]. split; [|split; [intros Y' HY'; lia | exact Tb]].
    intros v. rewrite Mem. split.
    - intros (c & Hc & Ec & Sc). exists c. split; [|exact Sc].
      split; [exact Hc|]. split; [lia|]. intros Y' HY'. lia.
    - intros (c & [A [B _]] & Sc). exists c. split; [exact A|]. split; [|exact Sc].
      pose proof (yr_range c A). lia. }
  destruct (sim_inv w Hw _ 0 h s t (Zwf_well_founded 0 (gap nx 0)) eq_refl
              ltac:(change (φ 0) with 0; lia) SI) as [o [Ro Io]].
  exists o. split; [exact Ro|]. split; [exists w; exact Hw|].
  intros w' Hw' Y. rewrite Io. pose proof (sched_uniq w w' Hw Hw') as U.
  split; intros [D E]; split; auto; [rewrite <- (U Y D) | rewrite (U Y D)]; exact E.
Qed.

End Problem.

(* ------------------------------------------------------------------ *)
(* The spec's items, at top level                                      *)
(* ------------------------------------------------------------------ *)

Definition knigsoftheforest :
  uint -> uint -> uint -> uint -> moose_array -> option uint := knigs_impl.
Elpi complexity knigsoftheforest.

Lemma schedule_fields n herd w : schedule n herd w <-> column_schedule n (map fst herd) (map snd herd) w.
Proof.
  unfold schedule, column_schedule, contender, column_contender, entry, len. cbv zeta.
  setoid_rewrite length_map.
  assert (F : forall i, nth i (map fst herd) 0%N = fst (nth i herd (0,0)%N)).
  { intro i. exact (map_nth fst herd (0,0)%N i). }
  assert (S : forall i, nth i (map snd herd) 0%N = snd (nth i herd (0,0)%N)).
  { intro i. exact (map_nth snd herd (0,0)%N i). }
  setoid_rewrite F. setoid_rewrite S.
  reflexivity.
Qed.

Lemma knigsoftheforest_correct :
  forall (k n y p : N) (rows : list (N * N)) (kx nx yx px : uint) (ysx : array (uint * uint)),
  valid_input k n y p rows ->
  repr kx k -> repr nx n -> repr yx y -> repr px p -> repr ysx rows ->
  exists o : option N, repr (knigsoftheforest kx nx yx px ysx) o /\ knigsoftheforest_spec k n y p rows o.
Proof.
  intros k n y p rows kx nx yx px ysx Hv _ Rn Ry Rp Hr.
  unfold knigsoftheforest_spec.
  setoid_rewrite schedule_fields.
  set (ys := map fst rows) in *. set (ps := map snd rows) in *.
  assert (Ly : φ (PArray.length ysx) = Z.of_nat (List.length ys))
    by (unfold ys; rewrite length_map; symmetry; exact (proj1 Hr)).
  pose proof (moose_field ysx rows fst fst Hr (fun _ _ R => proj1 R)) as Rys.
  pose proof (moose_field ysx rows snd snd Hr (fun _ _ R => proj2 R)) as Rps.
  fold ys in Rys. fold ps in Rps.
  exact (impl_correct k n y p rows Hv nx yx px ysx Rn Ry Rp Ly Rys Rps kx).
Qed.

(* ------------------------------------------------------------------ *)
(* Cost                                                                *)
(* ------------------------------------------------------------------ *)

(* The cost translation (above, callee first): sumbool, bdec, pick,
   sift_up, sift_down, insert, extract, step, fill, sim, knigs_impl and
   knigsoftheforest.  Bounds (steps of the cost model):
   - pick: 40; sift_up from i: 100 log2 (i + 1) + 20 (i halves);
     sift_down at i in a heap of size s: 200 (log2 s - log2 (i + 1)) + 20
     (the child index c has c + 1 >= 2 (i + 1));
   - insert at size s: 100 log2 (s + 1) + 40; extract at size s:
     200 log2 (s - 1) + 40; step: 100 log2 (s + 1) + 80;
   - fill from i: (m - i) (100 log2 K + 300) + 20, under the invariant
     s + (moose of year 2011 among ys.[i..m-1]) <= K ([pool_left]), which
     also gives s <= K at the end ([fill_s]); K = k by [column_vi_pool];
   - sim from d with heap size 1 <= s <= K (s does not change):
     (n - d) (300 log2 K + 300) + 20;
   - knigsoftheforest_time: c1 = 1000, c2 = 1000. *)

From Stdlib Require Import ssreflect.
Open Scope uint63_scope.
Local Arguments Uint63Axioms.to_Z : simpl never.
Local Notation ext := CostMonad.extract.

Ltac z0 f := repeat match goal with |- context [cost (f ?a ?b ?c)] => change (cost (f a b c)) with 0%nat end.
Ltac z1 f := repeat match goal with |- context [cost (ext (f ?a ?b ?c) ?d ?e)] =>
  change (cost (ext (f a b c) d e)) with 0%nat end.
Ltac z2 f := repeat match goal with |- context [cost (ext (ext (f ?a ?b ?c) ?d ?e) ?d1 ?e1)] =>
  change (cost (ext (ext (f a b c) d e) d1 e1)) with 0%nat end.
Ltac z3 f := repeat match goal with |- context [cost (ext (ext (ext (f ?a ?b ?c) ?d ?e) ?d1 ?e1) ?d2 ?e2)] =>
  change (cost (ext (ext (ext (f a b c) d e) d1 e1) d2 e2)) with 0%nat end.
Ltac z4 f := repeat match goal with |- context [cost (ext (ext (ext (ext (f ?a ?b ?c) ?d ?e) ?d1 ?e1) ?d2 ?e2) ?d3 ?e3)] =>
  change (cost (ext (ext (ext (ext (f a b c) d e) d1 e1) d2 e2) d3 e3)) with 0%nat end.

Lemma bdec_time b (w : bool_cost stepsCM b) : (cost (bdec_cost stepsCM b w) <= 2)%nat.
Proof. destruct w; cbn; lia. Qed.

Lemma pick_time h hC s sC l lC :
  (cost (ext (ext (pick_cost stepsCM h hC) s sC) l lC) <= 40)%nat.
Proof.
  unfold pick_cost. cost_simpl.
  cost_destruct (l + 1 <? s); cost_simpl; try lia.
  all: try (cost_destruct (h.[l] <? h.[l+1]); cost_simpl; lia).
Qed.

Lemma up_dec (i : int) : (0 <? i) = true ->
  (S (Z.to_nat (Z.log2 (φ ((i - 1) / 2) + 1))) <= Z.to_nat (Z.log2 (φ i + 1)))%nat.
Proof.
  intros H. rewrite ltb_spec in H. change (φ 0) with 0%Z in H.
  assert (E : φ ((i - 1) / 2) = ((φ i - 1) / 2)%Z) by sia.
  rewrite E.
  assert (E2 : ((φ i - 1) / 2 + 1 = (φ i + 1) / 2)%Z) by zdiv.
  rewrite E2.
  assert (E3 : ((φ i + 1) / 2 = Z.shiftr (φ i + 1) 1)%Z) by (symmetry; exact (Z.shiftr_div_pow2 _ 1 ltac:(lia))).
  rewrite E3 Z.log2_shiftr; [lia|].
  assert (L2 : (Z.log2 2 <= Z.log2 (φ i + 1))%Z) by (apply Z.log2_le_mono; lia).
  change (Z.log2 2) with 1%Z in L2. lia.
Qed.

Lemma sift_up_time h hC i iC H HC :
  (cost (ext (ext (sift_up_cost stepsCM h hC) i iC) H HC)
     <= Z.to_nat (Z.log2 (φ i + 1)) * 100 + 20)%nat.
Proof.
  unfold sift_up_cost. cbn.
  match goal with |- context [@cost ?T (?G h hC i iC H HC)] =>
    assert (HG : forall k h hC i iC H HC, (Z.to_nat (Z.log2 (φ i + 1)) <= k)%nat ->
       (cost (G h hC i iC H HC) <= k * 100 + 20)%nat) end.
  { induction k as [|k IH]; intros h' hC' i' iC' [g] HC' Hk;
      cost_simpl;
      pose proof (bdec_time (0 <? i') (bool_w (0 <? i'))) as HB;
      unfold bool_w in HB;
      cost_destruct_witness (bdec (0 <? i')) as [e ew | e ew]; cost_peel.
    - exfalso. pose proof (up_dec i' e). lia.
    - lia.
    - pose proof (up_dec i' e) as Hs.
      assert (Hk' : (Z.to_nat (Z.log2 (φ ((i' - 1) / 2) + 1)) <= k)%nat) by lia.
      pose proof (bdec_time (h'.[(i' - 1) / 2] <? h'.[i']) (bool_w (h'.[(i' - 1) / 2] <? h'.[i']))) as HB2.
      unfold bool_w in HB2.
      cost_destruct_witness (bdec (h'.[(i' - 1) / 2] <? h'.[i'])) as [e0 ew0 | e0 ew0]; cost_peel.
      + simplify_array_set_costs.
        match goal with |- context [@cost ?T (?G' ?a ?aC ((i' - 1) / 2)%uint63 ?w ?b ?bC)] =>
          have HI := (IH a aC ((i' - 1) / 2)%uint63 w b bC Hk' : (@cost T (G' a aC ((i' - 1) / 2)%uint63 w b bC) <= _)%nat);
          cost_align HI;
          let C := fresh "Crec" in
          set (C := @cost T (G' a aC ((i' - 1) / 2)%uint63 w b bC)) in *; clearbody C end.
        lia.
      + lia.
    - lia. }
  match goal with |- context [@cost ?T (?G h hC i iC H HC)] =>
    exact (HG _ h hC i iC H HC (le_n _) : (@cost T (G h hC i iC H HC) <= _)%nat) end.
Qed.

Lemma pick_ge (h : array int) (s l : int) : (φ l < φ s)%Z -> (φ l <= φ (pick h s l))%Z.
Proof.
  intros Hl. pose proof (to_Z_bounded s). unfold pick. destruct (l + 1 <? s) eqn:E; [|lia].
  destruct (h.[l] <? h.[l + 1]); [|lia].
  rewrite ltb_spec in E. sia.
Qed.

Lemma down_dec (h : array int) (s i : int) : (i <? s / 2) = true ->
  (S (Z.to_nat (Z.log2 (φ s) - Z.log2 (φ (pick h s (2 * i + 1)) + 1)))
     <= Z.to_nat (Z.log2 (φ s) - Z.log2 (φ i + 1)))%nat.
Proof.
  intros H. rewrite ltb_spec in H.
  pose proof (to_Z_bounded s). pose proof (to_Z_bounded i).
  assert (Hs2 : φ (s / 2) = (φ s / 2)%Z) by sia.
  assert (Hl : φ (2 * i + 1) = (2 * φ i + 1)%Z) by sia.
  pose proof (pick_ge h s (2 * i + 1) ltac:(lia)) as P. rewrite Hl in P.
  assert (D : (Z.log2 (2 * (φ i + 1)) = Z.log2 (φ i + 1) + 1)%Z).
  { rewrite Z.log2_double; lia. }
  assert (A : (Z.log2 (2 * (φ i + 1)) <= Z.log2 (φ (pick h s (2 * i + 1)) + 1))%Z).
  { apply Z.log2_le_mono. lia. }
  assert (B : (Z.log2 (2 * (φ i + 1)) <= Z.log2 (φ s))%Z).
  { apply Z.log2_le_mono. zdiv. }
  lia.
Qed.

Ltac gen_pick := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with ext (ext (pick_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC =>
    let Hc := fresh "Hpick" in
    have Hc := (pick_time a aC b bC c cC : (@cost T X <= _)%nat);
    abstract_bound_charge Hc (@cost T X) end end.

Lemma sift_down_time h hC s sC i iC H HC :
  (cost (ext (ext (ext (sift_down_cost stepsCM h hC) s sC) i iC) H HC)
     <= Z.to_nat (Z.log2 (φ s) - Z.log2 (φ i + 1)) * 200 + 20)%nat.
Proof.
  unfold sift_down_cost. cbn.
  match goal with |- context [@cost ?T (?G h hC s sC i iC H HC)] =>
    assert (HG : forall k h hC i iC H HC, (Z.to_nat (Z.log2 (φ s) - Z.log2 (φ i + 1)) <= k)%nat ->
       (cost (G h hC s sC i iC H HC) <= k * 200 + 20)%nat) end.
  { induction k as [|k IH]; intros h' hC' i' iC' [g] HC' Hk;
      cost_simpl;
      pose proof (bdec_time (i' <? s / 2) (bool_w (i' <? s / 2))) as HB;
      unfold bool_w in HB;
      cost_destruct_witness (bdec (i' <? s / 2)) as [e ew | e ew]; cost_peel.
    - exfalso. pose proof (down_dec h' s i' e). lia.
    - lia.
    - pose proof (down_dec h' s i' e) as Hs.
      assert (Hk' : (Z.to_nat (Z.log2 (φ s) - Z.log2 (φ (pick h' s (2 * i' + 1)) + 1)) <= k)%nat) by lia.
      gen_pick. z0 pick_cost. z1 pick_cost.
      pose proof (bdec_time (h'.[i'] <? h'.[pick h' s (2 * i' + 1)]) (bool_w (h'.[i'] <? h'.[pick h' s (2 * i' + 1)]))) as HB2.
      unfold bool_w in HB2.
      cost_destruct_witness (bdec (h'.[i'] <? h'.[pick h' s (2 * i' + 1)])) as [e0 ew0 | e0 ew0]; cost_peel.
      + simplify_array_set_costs.
        match goal with |- context [@cost ?T (?G' ?a ?aC s sC (pick h' s (2 * i' + 1)) ?w ?b ?bC)] =>
          have HI := (IH a aC (pick h' s (2 * i' + 1)) w b bC Hk' : (@cost T (G' a aC s sC (pick h' s (2 * i' + 1)) w b bC) <= _)%nat);
          cost_align HI;
          let C := fresh "Crec" in
          set (C := @cost T (G' a aC s sC (pick h' s (2 * i' + 1)) w b bC)) in *; clearbody C end.
        lia.
      + lia.
    - lia. }
  match goal with |- context [@cost ?T (?G h hC s sC i iC H HC)] =>
    exact (HG _ h hC i iC H HC (le_n _) : (@cost T (G h hC s sC i iC H HC) <= _)%nat) end.
Qed.

Ltac gen_up := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with ext (ext (sift_up_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC =>
    let Hc := fresh "Hup" in
    have Hc := (sift_up_time a aC b bC c cC : (@cost T X <= _)%nat);
    abstract_bound_charge Hc (@cost T X) end end.
Ltac gen_down := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with ext (ext (ext (sift_down_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC =>
    let Hc := fresh "Hdown" in
    have Hc := (sift_down_time a aC b bC c cC d dC : (@cost T X <= _)%nat);
    abstract_bound_charge Hc (@cost T X) end end.

Lemma insert_time h hC s sC v vC :
  (cost (ext (ext (insert_cost stepsCM h hC) s sC) v vC)
     <= Z.to_nat (Z.log2 (φ s + 1)) * 100 + 40)%nat.
Proof.
  unfold insert_cost. cost_simpl.
  z0 sift_up_cost. z1 sift_up_cost. gen_up. simplify_array_set_costs.

  lia.
Qed.

Lemma extract_time h hC s sC :
  (cost (ext (extract_cost stepsCM h hC) s sC)
     <= Z.to_nat (Z.log2 (φ (s - 1))) * 200 + 40)%nat.
Proof.
  unfold extract_cost. cost_simpl.
  z0 sift_down_cost. z1 sift_down_cost. z2 sift_down_cost. gen_down. simplify_array_set_costs.

  change (φ 0) with 0%Z in *. rewrite Z.add_0_l Z.log2_1 Z.sub_0_r in Hdown.
  lia.
Qed.

Ltac gen_ins := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with ext (ext (insert_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC =>
    let Hc := fresh "Hins" in
    have Hc := (insert_time a aC b bC c cC : (@cost T X <= _)%nat);
    abstract_bound_charge Hc (@cost T X) end end.
Ltac gen_ext := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with ext (extract_cost stepsCM ?a ?aC) ?b ?bC =>
    let Hc := fresh "Hext" in
    have Hc := (extract_time a aC b bC : (@cost T X <= _)%nat);
    abstract_bound_charge Hc (@cost T X) end end.

Lemma step_time st stC yr yrC sv svC :
  (cost (ext (ext (step_cost stepsCM st stC) yr yrC) sv svC)
     <= Z.to_nat (Z.log2 (φ (snd (fst st)) + 1)) * 100 + 80)%nat.
Proof.
  revert stC. destruct st as [[h s] t]. intros stC. cbn [fst snd].
  destruct (pair_witness_components stC) as [hsC [tC Est]].
  destruct (pair_witness_components hsC) as [hC [sC Ehs]].
  rewrite Est Ehs.
  unfold step_cost. cost_simpl.
  unfold fst_cost, snd_cost. cbn [extract pure step bind m_case]. cost_simpl.
  cost_destruct (yr =? 2011); cost_simpl.
  - z0 insert_cost. z1 insert_cost. gen_ins. simplify_array_set_costs. lia.
  - simplify_array_set_costs. lia.
Qed.

(* The number of moose of year 2011 among ys.[i], ..., ys.[i + c - 1]. *)
Fixpoint pool_left (ys : moose_array) (i : int) (c : nat) : nat :=
  match c with
  | O => O
  | S c' => ((if (fst ys.[i] =? 2011)%uint63 then 1 else 0) + pool_left ys (i + 1) c')%nat
  end.

Lemma step_s (st : array int * int * array int) (yr sv : int) :
  (φ (snd (fst st)) < 4194303)%Z ->
  φ (snd (fst (step st yr sv))) = (φ (snd (fst st)) + if (yr =? 2011)%uint63 then 1 else 0)%Z.
Proof.
  destruct st as [[h s] t]. cbn [fst snd]. intros Hs. unfold step.
  destruct (yr =? 2011); cbn [fst snd]; [sia | lia].
Qed.

Lemma gap_step m j : (j <? m) = true -> S (Z.to_nat (gap m (j + 1))) = Z.to_nat (gap m j).
Proof.
  intros H. rewrite ltb_spec in H.
  assert (H1 : φ (j + 1) = (φ j + 1)%Z) by (pose proof (to_Z_bounded m); sia).
  unfold gap. rewrite H1. lia.
Qed.

Lemma log_s (s K : Z) : (0 <= s <= K)%Z -> (1 <= K)%Z ->
  (Z.to_nat (Z.log2 (s + 1)) <= Z.to_nat (Z.log2 K) + 1)%nat.
Proof.
  intros H1 H2.
  assert (Z.log2 (s + 1) <= Z.log2 (2 * K))%Z by (apply Z.log2_le_mono; lia).
  rewrite Z.log2_double in H; [|lia]. pose proof (Z.log2_nonneg K). lia.
Qed.

Ltac gen_step := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with ext (ext (step_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC =>
    let Hc := fresh "Hstep" in
    have Hc := (step_time a aC b bC c cC : (@cost T X <= _)%nat);
    abstract_bound_charge Hc (@cost T X) end end.

Lemma fill_time ys yC m mC i iC st stC H HC (K : Z) :
  (1 <= K <= 4194302)%Z ->
  (φ (snd (fst st)) + Z.of_nat (pool_left ys i (Z.to_nat (gap m i))) <= K)%Z ->
  (cost (ext (ext (ext (ext (fill_cost stepsCM ys yC) m mC) i iC) st stC) H HC)
     <= Z.to_nat (gap m i) * (Z.to_nat (Z.log2 K) * 100 + 300) + 20)%nat.
Proof.
  intros HK. remember (Z.to_nat (Z.log2 K)) as LK eqn:ELK.
  unfold fill_cost. cbn.
  match goal with |- context [@cost ?T (?G ys yC m mC i iC st stC H HC)] =>
    assert (HG : forall k i iC st stC H HC, (Z.to_nat (gap m i) <= k)%nat ->
       (φ (snd (fst st)) + Z.of_nat (pool_left ys i (Z.to_nat (gap m i))) <= K)%Z ->
       (cost (G ys yC m mC i iC st stC H HC) <= k * (LK * 100 + 300) + 20)%nat) end.
  { induction k as [|k IH]; intros i' iC' st' stC' [g] HC' Hk Hinv;
      cost_simpl;
      pose proof (bdec_time (i' <? m) (bool_w (i' <? m))) as HB;
      unfold bool_w in HB;
      cost_destruct_witness (bdec (i' <? m)) as [e ew | e ew]; cost_peel.
    - exfalso. pose proof (gap_step m i' e). lia.
    - lia.
    - pose proof (gap_step m i' e) as Hs.
      assert (Hk' : (Z.to_nat (gap m (i' + 1)) <= k)%nat) by lia.
      rewrite <- Hs in Hinv. cbn [pool_left] in Hinv.
      pose proof (to_Z_bounded (snd (fst st'))) as Bs.
      pose proof (log_s (φ (snd (fst st'))) K ltac:(lia) ltac:(lia)) as HL.
      assert (Hinv' : (φ (snd (fst (step st' (fst ys.[i']) (snd ys.[i'])))) +
          Z.of_nat (pool_left ys (i' + 1) (Z.to_nat (gap m (i' + 1)))) <= K)%Z).
      { rewrite step_s; [lia|]. destruct (fst ys.[i'] =? 2011); lia. }
      z0 step_cost. z1 step_cost. gen_step.
      match goal with |- context [@cost ?T (?G' ys yC m mC (i' + 1)%uint63 ?w ?st2 ?stC2 ?b ?bC)] =>
        have HI := (IH (i' + 1)%uint63 w st2 stC2 b bC Hk' Hinv' : (@cost T (G' ys yC m mC (i' + 1)%uint63 w st2 stC2 b bC) <= _)%nat);
        abstract_bound_charge HI (@cost T (G' ys yC m mC (i' + 1)%uint63 w st2 stC2 b bC)) end.
      rewrite <- ELK in HL. clear -HB Hstep HL HI.
      set (rowC := array_element yC i') in *. clearbody rowC.
      set (row := @PArray.get (uint * uint) ys i') in *.
      change (prod_cost stepsCM uint (int_cost stepsCM) uint (int_cost stepsCM) row) in rowC.
      clearbody row. destruct rowC.
      unfold fst_cost, snd_cost.
      cbn [extract pure step bind m_case projT1 projT2 fst snd cost].
      cost_simpl.
      nia.
    - lia. }
  match goal with |- context [@cost ?T (?G ys yC m mC i iC st stC H HC)] =>
    exact (HG _ i iC st stC H HC (le_n _) : _ -> (@cost T (G ys yC m mC i iC st stC H HC) <= _)%nat) end.
Qed.

Lemma fill_s ys m (K : Z) : (K <= 4194302)%Z ->
  forall k i st H, (Z.to_nat (gap m i) <= k)%nat ->
  (φ (snd (fst st)) + Z.of_nat (pool_left ys i (Z.to_nat (gap m i))) <= K)%Z ->
  (φ (snd (fst (fill ys m i st H))) <= K)%Z.
Proof.
  intros HK k. induction k as [|k IH]; intros i st H Hk Hinv; rewrite fill_eq;
    destruct (bdec (i <? m)) as [Hi|Hi].
  - exfalso. pose proof (gap_step m i Hi). lia.
  - lia.
  - pose proof (gap_step m i Hi) as Hs. apply IH; [lia|].
    rewrite <- Hs in Hinv. cbn [pool_left] in Hinv.
    pose proof (to_Z_bounded (snd (fst st))) as Bs.
    rewrite step_s; [lia|]. destruct (fst ys.[i] =? 2011); lia.
  - lia.
Qed.

Lemma sim_time t tC h hC n nC p pC s sC d dC H HC (K : Z) :
  (1 <= K <= 4194302)%Z -> (φ s <= K)%Z ->
  (cost (ext (ext (ext (ext (ext (ext (sim_cost stepsCM t tC) h hC) n nC) p pC) s sC) d dC) H HC)
     <= Z.to_nat (gap n d) * (Z.to_nat (Z.log2 K) * 300 + 300) + 20)%nat.
Proof.
  intros HK Hs. remember (Z.to_nat (Z.log2 K)) as LK eqn:ELK.
  unfold sim_cost. cbn.
  match goal with |- context [@cost ?T (?G t tC h hC n nC p pC s sC d dC H HC)] =>
    assert (HG : forall k h hC d dC H HC, (Z.to_nat (gap n d) <= k)%nat ->
       (cost (G t tC h hC n nC p pC s sC d dC H HC) <= k * (LK * 300 + 300) + 20)%nat) end.
  { induction k as [|k IH]; intros h' hC' d' dC' [g] HC' Hk;
      cost_simpl;
      pose proof (bdec_time (d' <? n) (bool_w (d' <? n))) as HB;
      unfold bool_w in HB;
      cost_destruct_witness (bdec (d' <? n)) as [e ew | e ew]; cost_peel.
    - exfalso. pose proof (gap_step n d' e). lia.
    - lia.
    - pose proof (gap_step n d' e) as Hst.
      assert (Hk' : (Z.to_nat (gap n (d' + 1)) <= k)%nat) by lia.
      cost_destruct_eqn (s =? 0) Es; cost_simpl; [lia|].
      cost_destruct (h'.[0] =? p); cost_simpl; [lia|].
      cost_destruct (d' + 1 <? n); cost_simpl; [|lia].
      z0 insert_cost. z1 insert_cost. gen_ins. z0 extract_cost. gen_ext.
      match goal with |- context [@cost ?T (?G' t tC ?a ?aC n nC p pC s sC (d' + 1)%uint63 ?w ?b ?bC)] =>
        have HI := (IH a aC (d' + 1)%uint63 w b bC Hk' : (@cost T (G' t tC a aC n nC p pC s sC (d' + 1)%uint63 w b bC) <= _)%nat);
        abstract_bound_charge HI (@cost T (G' t tC a aC n nC p pC s sC (d' + 1)%uint63 w b bC)) end.
      assert (Hs0 : (φ s <> 0)%Z) by (intros E; rewrite <- Bool.not_true_iff_false, eqb_spec in Es; apply Es, to_Z_inj; exact E).
      assert (Hs1 : φ (s - 1) = (φ s - 1)%Z) by (pose proof (to_Z_bounded s); sia).
      rewrite Hs1 in Hins Hext.
      assert (L1 : (Z.to_nat (Z.log2 (φ s - 1)) <= LK)%nat).
      { rewrite ELK. pose proof (to_Z_bounded s). apply Z2Nat.inj_le; [apply Z.log2_nonneg|apply Z.log2_nonneg|]. apply Z.log2_le_mono. lia. }
      assert (L2 : (Z.to_nat (Z.log2 (φ s - 1 + 1)) <= LK)%nat).
      { rewrite ELK. pose proof (to_Z_bounded s). apply Z2Nat.inj_le; [apply Z.log2_nonneg|apply Z.log2_nonneg|]. apply Z.log2_le_mono. lia. }

      clear -HB Hins Hext L1 L2 HI. nia.
    - lia. }
  match goal with |- context [@cost ?T (?G t tC h hC n nC p pC s sC d dC H HC)] =>
    exact (HG _ h hC d dC H HC (le_n _) : (@cost T (G t tC h hC n nC p pC s sC d dC H HC) <= _)%nat) end.
Qed.

Lemma zlog_nat N : Z.log2 (Z.of_nat N) = Z.of_nat (Nat.log2 N).
Proof.
  destruct N as [|N]; [reflexivity|].
  pose proof (Nat.log2_spec (S N) ltac:(lia)) as [A B].
  set (L := Nat.log2 (S N)) in *.
  assert (E1 : Z.of_nat (2 ^ L) = (2 ^ Z.of_nat L)%Z) by (rewrite Nat2Z.inj_pow; f_equal).
  assert (E2 : Z.of_nat (2 ^ S L) = (2 ^ Z.succ (Z.of_nat L))%Z)
    by (rewrite Nat2Z.inj_pow; f_equal; lia).
  apply Z.log2_unique; [lia|]. split.
  - rewrite <- E1. lia.
  - rewrite <- E2. lia.
Qed.

Lemma skipn_cons_nth (l : list N) (c : nat) : (c < List.length l)%nat ->
  skipn c l = nth c l 0%N :: skipn (S c) l.
Proof.
  revert c; induction l as [|a l IH]; intros [|c] H; cbn in *; try lia; [reflexivity|].
  apply IH. lia.
Qed.

Lemma pool_left_list (x : moose_array) (l : list N) :
  φ (PArray.length x) = Z.of_nat (List.length l) ->
  (forall i : int, (φ i < Z.of_nat (List.length l))%Z ->
    φ (fst x.[i]) = Z.of_N (nth (Z.to_nat (φ i)) l 0%N)) ->
  forall c i, (φ i + Z.of_nat c <= Z.of_nat (List.length l))%Z ->
  pool_left x i c = List.length (filter (N.eqb 2011) (firstn c (skipn (Z.to_nat (φ i)) l))).
Proof.
  intros L R c. induction c as [|c IH]; intros i Hi; [reflexivity|].
  cbn [pool_left]. pose proof (to_Z_bounded i) as Bi.
  rewrite (skipn_cons_nth l (Z.to_nat (φ i))); [lia|].
  cbn [firstn filter].
  assert (Hg := R i ltac:(lia)).
  assert (Hi1 : φ (i + 1) = (φ i + 1)%Z) by (pose proof (to_Z_bounded (PArray.length x)); sia).
  rewrite IH; [lia|]. rewrite Hi1.
  replace (Z.to_nat (φ i + 1)) with (S (Z.to_nat (φ i))) by lia.
  assert (Eb : (fst x.[i] =? 2011)%uint63 = N.eqb 2011 (nth (Z.to_nat (φ i)) l 0%N)).
  { destruct (fst x.[i] =? 2011)%uint63 eqn:E1; symmetry.
    - rewrite eqb_spec in E1. apply N.eqb_eq. 
      assert (φ (fst x.[i]) = 2011)%Z by (rewrite E1; reflexivity). lia.
    - apply N.eqb_neq. intros E2. rewrite <- Bool.not_true_iff_false, eqb_spec in E1. apply E1.
      apply to_Z_inj. change (φ 2011) with 2011%Z. lia. }
  rewrite Eb. destruct (N.eqb 2011 _); cbn [List.length]; lia.
Qed.

Ltac z5 f := repeat match goal with |- context [cost (ext (ext (ext (ext (ext (f ?a ?b ?c) ?d ?e) ?d1 ?e1) ?d2 ?e2) ?d3 ?e3) ?d4 ?e4)] =>
  change (cost (ext (ext (ext (ext (ext (f a b c) d e) d1 e1) d2 e2) d3 e3) d4 e4)) with 0%nat end.

Ltac gen_sim K HK Hs := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with ext (ext (ext (ext (ext (ext (sim_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC) ?f ?fC) ?g ?gC =>
    let Hc := fresh "Hsim" in
    have Hc := (sim_time a aC b bC c cC d dC e eC f fC g gC K HK Hs : (@cost T X <= _)%nat);
    abstract_bound_charge Hc (@cost T X) end end.

Ltac make_simpl :=
  repeat match goal with
  | |- context [cost (ext (ext (make_cost ?a ?b ?c) ?d ?e) ?f ?g)] =>
      change (cost (ext (ext (make_cost a b c) d e) f g)) with 1%nat
  | |- context [cost (ext (make_cost ?a ?b ?c) ?d ?e)] =>
      change (cost (ext (make_cost a b c) d e)) with 0%nat
  | |- context [cost (make_cost ?a ?b ?c)] =>
      change (cost (make_cost a b c)) with 0%nat
  end.

Ltac gen_fill K HK HI := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with ext (ext (ext (ext (fill_cost stepsCM ?a ?aC) ?c ?cC) ?d ?dC) ?e ?eC) ?f ?fC =>
    let Hc := fresh "Hfill" in
    have Hc := (fill_time a aC c cC d dC e eC f fC K HK HI : (@cost T X <= _)%nat);
    abstract_bound_charge Hc (@cost T X) end end.

Theorem knigsoftheforest_time : exists c1 c2 : nat,
  forall (k n y p : N) (rows : list (N * N)) (kx nx yx px : uint) (ysx : array (uint * uint)),
  valid_input k n y p rows ->
  repr kx k -> repr nx n -> repr yx y -> repr px p -> repr ysx rows ->
  knigsoftheforest_time_spec c1 c2 (size ysx) (size kx) (size nx)
    (cost5 knigsoftheforest_cost kx nx yx px ysx).
Proof.
  exists 1000%nat, 1000%nat.
  intros k n y p rows kx nx yx px ysx Hv Rk Rn Ry Rp Hr.
  unfold knigsoftheforest_time_spec.
  set (ys := map fst rows) in *. set (ps := map snd rows) in *.
  assert (Ly : φ (PArray.length ysx) = Z.of_nat (List.length ys))
    by (unfold ys; rewrite length_map; symmetry; exact (proj1 Hr)).
  pose proof (moose_field ysx rows fst fst Hr (fun _ _ R => proj1 R)) as Rys.
  pose proof (moose_field ysx rows snd snd Hr (fun _ _ R => proj2 R)) as Rps.
  fold ys in Rys. fold ps in Rps.
  pose proof (uint_val _ _ Rk) as Ek. pose proof (uint_val _ _ Rn) as En.
  pose proof (uint_val _ _ Ry) as Ey.
  pose proof (vi_k _ _ _ _ _ Hv) as Bk. pose proof (vi_n _ _ _ _ _ Hv) as Bn.
  pose proof (initial_pool_size k n y p rows Hv) as Pool.
  fold ys in Pool.
  assert (Hpool : ((if (yx =? 2011)%uint63 then 1 else 0) +
     Z.of_nat (pool_left ysx 0 (Z.to_nat (gap (PArray.length ysx) 0))) = φ kx)%Z).
  { rewrite (pool_left_list ysx ys Ly Rys); [unfold gap; change (φ 0) with 0%Z; lia|].
    unfold gap. change (φ 0) with 0%Z. rewrite Z.sub_0_r Ly Nat2Z.id. cbn [Z.to_nat skipn].
    rewrite firstn_all. unfold len in Pool. cbn [filter List.length] in Pool.
    assert (Eb : (yx =? 2011)%uint63 = N.eqb 2011 y).
    { destruct (yx =? 2011)%uint63 eqn:E1; symmetry.
      - rewrite eqb_spec in E1. apply N.eqb_eq.
        assert (φ yx = 2011)%Z by (rewrite E1; reflexivity). lia.
      - apply N.eqb_neq. intros E2. rewrite <- Bool.not_true_iff_false, eqb_spec in E1. apply E1.
        apply to_Z_inj. change (φ 2011) with 2011%Z. lia. }
    rewrite Eb. destruct (N.eqb 2011 y); cbn [List.length] in Pool; lia. }
  assert (HK : (1 <= φ kx <= 4194302)%Z) by lia.
  match goal with |- (_ <= ?R)%nat => remember R as RHS eqn:ER end.
  unfold cost5, knigsoftheforest_cost, knigs_impl_cost. cost_simpl.
  repeat match goal with |- context [@cost ?T ?X] =>
    lazymatch X with ext (ext (make_cost _ _ _) _ _) _ _ =>
      let H := fresh "Hmake" in
      cost_bound X using cost_array_make_saturated_le as H
    end
  end.
  make_simpl. z0 step_cost. z1 step_cost. gen_step.
  z0 fill_cost. z1 fill_cost. z2 fill_cost. z3 fill_cost.
  cbn [fst snd] in Hstep. change (φ 0) with 0%Z in Hstep.
  match goal with |- context [ext (ext (ext (ext (fill_cost stepsCM _ _) _ _) _ _) ?st _) _ _] =>
    assert (HI : (φ (snd (fst st)) + Z.of_nat (pool_left ysx 0 (Z.to_nat (gap (PArray.length ysx) 0))) <= φ kx)%Z)
      by (destruct (yx =? 2011)%uint63; cbn [fst snd]; change (φ 0) with 0%Z in *; change (φ 1) with 1%Z; lia) end.
  gen_fill (φ kx) HK HI.
  match goal with |- context [fill ?a ?c ?d ?e ?f] =>
    pose proof (fill_s a c (φ kx) ltac:(lia) _ d e f (le_n _) HI) as Hs;
    revert Hs; cost_destruct_witness (fill a c d e f) as [pr prC t tC] eqn:EF end.
  destruct prC as [h hC s sC]. intros Hs. cbn [fst snd] in Hs.
  cost_simpl.
  z0 sim_cost. z1 sim_cost. z2 sim_cost. z3 sim_cost. z4 sim_cost. z5 sim_cost.
  gen_sim (φ kx) HK Hs.
  change (Z.log2 (0 + 1)) with 0%Z in Hstep.
  match type of Hfill with context [Z.to_nat (gap ?L 0)] =>
    assert (G1 : Z.to_nat (gap L 0) = size ysx)
      by (unfold gap; change (φ 0) with 0%Z; rewrite Z.sub_0_r; reflexivity);
    rewrite G1 in Hfill end.
  assert (G2 : Z.to_nat (gap nx 0) = size nx)
    by (unfold gap; change (φ 0) with 0%Z; rewrite Z.sub_0_r; reflexivity).
  rewrite G2 in Hsim.
  assert (G3 : Z.to_nat (Z.log2 (φ kx)) = Nat.log2 (size kx)).
  { change (size kx) with (Z.to_nat (φ kx)).
    pose proof (to_Z_bounded kx).
    rewrite <- (Z2Nat.id (φ kx)) at 1; [|lia]. rewrite zlog_nat. apply Nat2Z.id. }
  rewrite G3 in Hfill Hsim.
  assert (Hsucc : (Z.to_nat (φ (length ysx + 1)) <= size ysx + 1)%nat).
  { change (size ysx) with (Z.to_nat (φ (length ysx))).
    rewrite Uint63.add_spec. change (φ 1) with 1%Z.
    pose proof (to_Z_bounded (length ysx)).
    pose proof (Z.mod_le (φ (length ysx) + 1) wB ltac:(lia)
      ltac:(rewrite wB_val; lia)) as E.
    pose proof (Z.mod_pos_bound (φ (length ysx) + 1) wB
      ltac:(rewrite wB_val; lia)).
    lia. }
  change (Z.to_nat (φ nx)) with (size nx) in Hmake0.
  cbv delta [sint uint] in Hmake, Hsucc.
  assert (Halloc : (charge <= size ysx + 2)%nat).
  { eapply Nat.le_trans; [exact Hmake|].
    replace (size ysx + 2)%nat with (1 + (size ysx + 1))%nat by lia.
    apply (proj1 (Nat.add_le_mono_l _ _ 1)). exact Hsucc. }
  subst RHS.
  set (SY := size ysx) in *. set (SK := size kx) in *. set (SN := size nx) in *.
  set (L := Nat.log2 SK) in *.
  clearbody SY SK SN L.
  clear - Hstep Hfill Hsim Halloc Hmake0.
  nia.
Qed.

Print Assumptions knigsoftheforest_time.
