(* Implementation of closestpair2 (closestpair2.spec): the divide and
   conquer closest pair (CLRS 33.4) on exact integer hundredths.

   Code.  [msort] sorts the indices 0 .. n-1 by x (top-down merge sort,
   two ping-pong arrays).  [solve lo hi tgt oth] returns the closest pair
   of the points P[lo, hi) and leaves them sorted by y in tgt[lo, hi): it
   solves both halves into oth, merges them by y into tgt, keeps the
   better half result as best, filters the points within best of the
   dividing line (squared x gap) into oth[lo, hi) in y order, and scans
   each strip point against its successors while their squared y gap is
   below the current best.  A leaf is one point, with the sentinel INF.
   All arithmetic is exact on 63-bit ints: coordinates are at most 10^7
   hundredths, so every squared distance is below 2^50.

   Termination: erased [Acc (Zwf 0)] on a Z gap, as in polymul1.

   Proof: see README.md, "Implementation". *)

From Closestpair2.spec Require Import Prelude.
From StdGalilei Require Import repr.
From Stdlib Require Import ZArith NArith QArith Qabs List Uint63 PArray ZifyUint63 Lia Zwf.
From Stdlib Require Import Permutation Arith.
From Stdlib Require Sint63.
From KattisLib Require Import Cost.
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
Arguments bdec_cost : simpl never.

Definition gap (m j : int) : Z := ((φ m) - (φ j))%Z.

Lemma dec_step : forall m i : int,
  (i <? m) = true -> Zwf 0 (gap m (i + 1)) (gap m i).
Proof.
  intros m i H. rewrite ltb_spec in H.
  assert (H1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
  unfold Zwf, gap. lia.
Qed.

(* the split test and the middle of [lo, hi) *)
Definition splits (lo hi : int) : bool := (lo <? hi) && (1 <? hi - lo).
Elpi complexity andb.
Arguments andb_cost : simpl never.
Elpi complexity splits.
Arguments splits_cost : simpl never.
Definition midp (lo hi : int) : int := lo + (hi - lo) / 2.
Elpi complexity midp.
Arguments midp_cost : simpl never.

Lemma splits_spec : forall lo hi, splits lo hi = true ->
  ((φ lo) < (φ hi) /\ 2 <= (φ hi) - (φ lo)
   /\ (φ (midp lo hi)) = (φ lo) + ((φ hi) - (φ lo)) / 2)%Z.
Proof.
  intros lo hi H. unfold splits in H. apply andb_prop in H as [H1 H2].
  rewrite ltb_spec in H1, H2. unfold midp.
  assert (E : (φ (hi - lo)) = ((φ hi) - (φ lo))%Z) by sia.
  rewrite E in H2. split; [lia|]. split; [change (φ 1) with 1%Z in H2; lia|].
  pose proof (to_Z_bounded hi).
  rewrite add_spec, div_spec, E. change (φ 2) with 2%Z.
  apply Z.mod_small. split; [pose proof (to_Z_bounded lo); apply Z.add_nonneg_nonneg; [lia| apply Z.div_pos; lia]|].
  pose proof (Z.div_le_upper_bound ((φ hi) - (φ lo)) 2 ((φ hi) - (φ lo)) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma dec_left : forall lo hi, splits lo hi = true ->
  Zwf 0 (gap (midp lo hi) lo) (gap hi lo).
Proof.
  intros lo hi H. destruct (splits_spec lo hi H) as (A & B & C).
  unfold Zwf, gap. rewrite C.
  pose proof (Z.div_pos ((φ hi) - (φ lo)) 2 ltac:(lia) ltac:(lia)).
  pose proof (Z.div_lt ((φ hi) - (φ lo)) 2 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma dec_right : forall lo hi, splits lo hi = true ->
  Zwf 0 (gap hi (midp lo hi)) (gap hi lo).
Proof.
  intros lo hi H. destruct (splits_spec lo hi H) as (A & B & C).
  unfold Zwf, gap. rewrite C.
  pose proof (Z.div_le_lower_bound ((φ hi) - (φ lo)) 2 1 ltac:(lia) ltac:(lia)).
  pose proof (Z.div_lt ((φ hi) - (φ lo)) 2 ltac:(lia) ltac:(lia)). lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The program                                                         *)
(* ------------------------------------------------------------------ *)

Elpi complexity fst.
Elpi complexity snd.

Definition axis_key := (array (sint * sint) * bool)%type.
Elpi complexity axis_key.
Definition key_at (key : axis_key) (i : int) : sint :=
  let p := (fst key).[i] in if snd key then snd p else fst p.
Elpi complexity key_at.
Arguments key_at_cost : simpl never.

(* Merge of src[lo, mid) and src[mid, hi), both sorted by key, into
   dst[lo, hi); i, j, k are the read and write positions. *)
Fixpoint merge_loop (key : axis_key) (src : array int) (mid hi i j k : int)
    (dst : array int) (H : Acc (Zwf 0) (gap hi k)) {struct H} : array int :=
  match bdec (k <? hi) with
  | left Hk =>
      if i <? mid then
        if hi <=? j then
          merge_loop key src mid hi (i + 1) j (k + 1) dst.[k <- src.[i]]
            (Acc_inv H (dec_step hi k Hk))
        else if Sint63.leb (key_at key src.[i]) (key_at key src.[j]) then
          merge_loop key src mid hi (i + 1) j (k + 1) dst.[k <- src.[i]]
            (Acc_inv H (dec_step hi k Hk))
        else
          merge_loop key src mid hi i (j + 1) (k + 1) dst.[k <- src.[j]]
            (Acc_inv H (dec_step hi k Hk))
      else
        merge_loop key src mid hi i (j + 1) (k + 1) dst.[k <- src.[j]]
          (Acc_inv H (dec_step hi k Hk))
  | right _ => dst
  end.
Elpi complexity merge_loop.
Arguments merge_loop_cost : simpl never.

Definition merge (key : axis_key) (src : array int) (lo mid hi : int)
    (dst : array int) : array int :=
  merge_loop key src mid hi lo mid lo dst (Zwf_well_founded 0 (gap hi lo)).
Elpi complexity merge.
Arguments merge_cost : simpl never.

(* Merge sort of the indices lo .. hi-1 by xs into tgt[lo, hi), with oth
   as the ping-pong buffer: the halves are sorted into oth, then merged
   into tgt.  Returns (tgt, oth). *)
Fixpoint msort (xs : array (sint * sint)) (lo hi : int) (tgt oth : array int)
    (H : Acc (Zwf 0) (gap hi lo)) {struct H} : array int * array int :=
  match bdec (splits lo hi) with
  | left Hs =>
      let mid := midp lo hi in
      let '(o1, t1) := msort xs lo mid oth tgt (Acc_inv H (dec_left lo hi Hs)) in
      let '(o2, t2) := msort xs mid hi o1 t1 (Acc_inv H (dec_right lo hi Hs)) in
      (merge (xs, false) o2 lo mid hi t2, o2)
  | right _ => (tgt.[lo <- lo], oth)
  end.
Elpi complexity msort.
Arguments msort_cost : simpl never.

(* A result: two point indices and their squared distance. *)
Definition res : Type := (int * int) * int.
Elpi complexity res.
Definition bd (r : res) : int := snd r.
Elpi complexity bd.
Arguments bd_cost : simpl never.

(* no squared distance reaches it *)
Definition INF : int := 4611686018427387904.
Elpi complexity INF.
Arguments INF_cost : simpl never.

(* the squared distance of points a and b, in hundredths squared *)
Definition d2 (xs : array (sint * sint)) (a b : int) : int :=
  let dx := (fst xs.[a]) - (fst xs.[b]) in
  let dy := (snd xs.[a]) - (snd xs.[b]) in
  dx * dx + dy * dy.
Elpi complexity d2.
Arguments d2_cost : simpl never.

(* the strip test: point v is within the best distance of the line *)
Definition near (xs : array (sint * sint)) (xm b v : int) : bool :=
  let dx := (fst xs.[v]) - xm in dx * dx <? b.
Elpi complexity near.
Arguments near_cost : simpl never.

(* Copy the points of t[k, hi) that pass [near] to o[c, ...), in order. *)
Fixpoint strip_loop (xs : array (sint * sint)) (xm b : int) (t : array int) (hi k c : int)
    (o : array int) (H : Acc (Zwf 0) (gap hi k)) {struct H} : array int * int :=
  match bdec (k <? hi) with
  | left Hk =>
      let v := t.[k] in
      if near xs xm b v then
        strip_loop xs xm b t hi (k + 1) (c + 1) o.[c <- v] (Acc_inv H (dec_step hi k Hk))
      else
        strip_loop xs xm b t hi (k + 1) c o (Acc_inv H (dec_step hi k Hk))
  | right _ => (o, c)
  end.
Elpi complexity strip_loop.
Arguments strip_loop_cost : simpl never.

(* Compare strip point s with its successors t, s < t < e, while their
   y gap is below the best distance. *)
Fixpoint inner_loop (xs : array (sint * sint)) (T : array int) (e s t : int) (r : res)
    (H : Acc (Zwf 0) (gap e t)) {struct H} : res :=
  match bdec (t <? e) with
  | left Ht =>
      let a := T.[s] in
      let b := T.[t] in
      let dy := (snd xs.[b]) - (snd xs.[a]) in
      if dy * dy <? bd r then
        let d := d2 xs a b in
        inner_loop xs T e s (t + 1) (if d <? bd r then ((a, b), d) else r)
          (Acc_inv H (dec_step e t Ht))
      else r
  | right _ => r
  end.
Elpi complexity inner_loop.
Arguments inner_loop_cost : simpl never.

Fixpoint outer_loop (xs : array (sint * sint)) (T : array int) (e s : int) (r : res)
    (H : Acc (Zwf 0) (gap e s)) {struct H} : res :=
  match bdec (s <? e) with
  | left Hs =>
      outer_loop xs T e (s + 1)
        (inner_loop xs T e s (s + 1) r (Zwf_well_founded 0 (gap e (s + 1))))
        (Acc_inv H (dec_step e s Hs))
  | right _ => r
  end.
Elpi complexity outer_loop.
Arguments outer_loop_cost : simpl never.

(* The closest pair among the points P[lo, hi) (P sorted by x), which
   also leaves them sorted by y in tgt[lo, hi); oth is the ping-pong
   buffer, and its segment [lo, hi) holds the strip after the merge.
   Returns ((tgt, oth), best). *)
Fixpoint solve (xs : array (sint * sint)) (P : array int) (lo hi : int)
    (tgt oth : array int) (H : Acc (Zwf 0) (gap hi lo)) {struct H}
    : (array int * array int) * res :=
  match bdec (splits lo hi) with
  | left Hs =>
      let mid := midp lo hi in
      let '((o1, t1), r1) := solve xs P lo mid oth tgt (Acc_inv H (dec_left lo hi Hs)) in
      let '((o2, t2), r2) := solve xs P mid hi o1 t1 (Acc_inv H (dec_right lo hi Hs)) in
      let t3 := merge (xs, true) o2 lo mid hi t2 in
      let r0 := if bd r2 <? bd r1 then r2 else r1 in
      let '(o3, e) := strip_loop xs (fst xs.[P.[mid]]) (bd r0) t3 hi lo lo o2
                        (Zwf_well_founded 0 (gap hi lo)) in
      ((t3, o3), outer_loop xs o3 e lo r0 (Zwf_well_founded 0 (gap e lo)))
  | right _ => ((tgt.[lo <- P.[lo]], oth), ((0, 0), INF))
  end.
Elpi complexity solve.
Arguments solve_cost : simpl never.

Definition closestpair_impl (xs : array (sint * sint)) : uint * uint :=
  let n := PArray.length xs in
  let '(P, A) := msort xs 0 n (PArray.make n 0) (PArray.make n 0)
                   (Zwf_well_founded 0 (gap n 0)) in
  let '(_, r) := solve xs P 0 n A (PArray.make n 0)
                   (Zwf_well_founded 0 (gap n 0)) in
  fst r.
Elpi complexity closestpair_impl.
Arguments closestpair_impl_cost : simpl never.

(* ================================================================== *)
(* Prop side                                                           *)
(* ================================================================== *)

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

Lemma array_length_bound {A : Type} : forall (t : array A), ((φ (PArray.length t)) <= 4194303)%Z.
Proof.
  intros t. pose proof (leb_length A t) as H.
  rewrite leb_spec, max_length_val in H. exact H.
Qed.

Lemma alength_bound : forall (t : array int), ((φ (PArray.length t)) <= 4194303)%Z.
Proof. exact array_length_bound. Qed.

Lemma of_Z_to_Z : forall k : Z, (0 <= k < wB)%Z -> (φ (of_Z k)) = k.
Proof. intros k Hk. rewrite of_Z_spec. apply Z.mod_small. exact Hk. Qed.

Lemma succ_to_Z : forall i m : int, ((φ i) < (φ m))%Z -> (φ (i + 1)) = ((φ i) + 1)%Z.
Proof. intros i m H. pose proof (to_Z_bounded m). sia. Qed.

(* ------------------------------------------------------------------ *)
(* Segments of an array (or of any function on positions) as lists     *)
(* ------------------------------------------------------------------ *)

Fixpoint seg (f : int -> int) (lo : Z) (n : nat) : list int :=
  match n with
  | O => []
  | S n' => f (of_Z lo) :: seg f (lo + 1) n'
  end.

Definition segZ (f : int -> int) (lo hi : Z) : list int := seg f lo (Z.to_nat (hi - lo)).

Lemma seg_length : forall f n lo, List.length (seg f lo n) = n.
Proof. intros f n. induction n as [|n IH]; intros lo; simpl; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma seg_app : forall f n m lo,
  seg f lo (n + m) = seg f lo n ++ seg f (lo + Z.of_nat n) m.
Proof.
  intros f n. induction n as [|n IH]; intros m lo; simpl.
  - rewrite Z.add_0_r. reflexivity.
  - rewrite IH. do 2 f_equal. f_equal. rewrite Zpos_P_of_succ_nat. lia.
Qed.

Lemma segZ_app : forall f lo mid hi, (lo <= mid <= hi)%Z ->
  segZ f lo hi = segZ f lo mid ++ segZ f mid hi.
Proof.
  intros f lo mid hi H. unfold segZ.
  replace (Z.to_nat (hi - lo)) with (Z.to_nat (mid - lo) + Z.to_nat (hi - mid))%nat by lia.
  rewrite seg_app. do 2 f_equal. lia.
Qed.

Lemma segZ_nil : forall f lo hi, (hi <= lo)%Z -> segZ f lo hi = [].
Proof. intros f lo hi H. unfold segZ. replace (Z.to_nat (hi - lo)) with O by lia. reflexivity. Qed.

Lemma segZ_snoc : forall f lo hi, (lo <= hi)%Z ->
  segZ f lo (hi + 1) = segZ f lo hi ++ [f (of_Z hi)].
Proof.
  intros f lo hi H. rewrite (segZ_app f lo hi (hi + 1)) by lia. f_equal.
  unfold segZ. replace (Z.to_nat (hi + 1 - hi)) with 1%nat by lia. reflexivity.
Qed.

Lemma seg_ext : forall f g n lo,
  (forall k, (lo <= k < lo + Z.of_nat n)%Z -> f (of_Z k) = g (of_Z k)) ->
  seg f lo n = seg g lo n.
Proof.
  intros f g n. induction n as [|n IH]; intros lo H; simpl; [reflexivity|].
  rewrite H by lia. f_equal. apply IH. intros k Hk. apply H. lia.
Qed.

Lemma segZ_ext : forall f g lo hi,
  (forall k, (lo <= k < hi)%Z -> f (of_Z k) = g (of_Z k)) ->
  segZ f lo hi = segZ g lo hi.
Proof. intros f g lo hi H. unfold segZ. apply seg_ext. intros k Hk. apply H. lia. Qed.

Lemma seg_In : forall f n lo v,
  In v (seg f lo n) <-> exists k, (lo <= k < lo + Z.of_nat n)%Z /\ f (of_Z k) = v.
Proof.
  intros f n. induction n as [|n IH]; intros lo v; simpl.
  - split; [intros []| intros (k & Hk & _); lia].
  - rewrite IH. split.
    + intros [E | (k & Hk & E)]; [exists lo; split; [lia|exact E]|].
      exists k. split; [lia|exact E].
    + intros (k & Hk & E). destruct (Z.eq_dec k lo) as [->|D]; [left; exact E|].
      right. exists k. split; [lia|exact E].
Qed.

Lemma segZ_In : forall f lo hi v,
  In v (segZ f lo hi) <-> exists k, (lo <= k < hi)%Z /\ f (of_Z k) = v.
Proof.
  intros f lo hi v. unfold segZ. rewrite seg_In. split; intros (k & Hk & E); exists k;
    (split; [lia|exact E]).
Qed.

Lemma seg_nth : forall f n lo c, (c < n)%nat ->
  nth_error (seg f lo n) c = Some (f (of_Z (lo + Z.of_nat c))).
Proof.
  intros f n. induction n as [|n IH]; intros lo c Hc; [lia|].
  destruct c as [|c]; simpl.
  - rewrite Z.add_0_r. reflexivity.
  - rewrite IH by lia. do 3 f_equal. lia.
Qed.

(* distinct positions of a duplicate-free segment hold distinct values *)
Lemma segZ_NoDup_inj : forall f lo hi, NoDup (segZ f lo hi) ->
  forall k1 k2, (lo <= k1 < hi)%Z -> (lo <= k2 < hi)%Z ->
  f (of_Z k1) = f (of_Z k2) -> k1 = k2.
Proof.
  intros f lo hi H k1 k2 H1 H2 E. unfold segZ in H.
  rewrite NoDup_nth_error in H. rewrite seg_length in H.
  assert (A : Z.to_nat (k1 - lo) = Z.to_nat (k2 - lo)).
  { apply H; [lia|]. rewrite !seg_nth by lia.
    replace (lo + Z.of_nat (Z.to_nat (k1 - lo)))%Z with k1 by lia.
    replace (lo + Z.of_nat (Z.to_nat (k2 - lo)))%Z with k2 by lia.
    rewrite E. reflexivity. }
  lia.
Qed.

(* the segment of positions [lo, hi) of an array; positions are below wB *)
Lemma get_of_Z : forall (a : array int) (p : int), PArray.get a (of_Z (φ p)) = a.[p].
Proof. intros a p. rewrite of_to_Z. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Sortedness of a segment of indices by a coordinate array            *)
(* ------------------------------------------------------------------ *)

Definition KZ (key : axis_key) (v : int) : Z := Sint63.to_Z (key_at key v).

Definition sorted_seg (key : axis_key) (a : array int) (lo hi : Z) : Prop :=
  forall p q : int, (lo <= (φ p))%Z -> ((φ p) <= (φ q))%Z -> ((φ q) < hi)%Z ->
  (KZ key a.[p] <= KZ key a.[q])%Z.

Definition below (key : axis_key) (a : array int) (lo hi : Z) (v : Z) : Prop :=
  forall p : int, (lo <= (φ p) < hi)%Z -> (KZ key a.[p] <= v)%Z.

Lemma set_other_Z : forall (a : array int) (k x p : int),
  (φ p) <> (φ k) -> a.[k <- x].[p] = a.[p].
Proof. intros a k x p H. apply aget_set_other. intro E. apply H. rewrite E. reflexivity. Qed.

Lemma set_same_Z : forall (a : array int) (k x p : int),
  (φ p) = (φ k) -> ((φ k) < (φ (PArray.length a)))%Z -> a.[k <- x].[p] = x.
Proof.
  intros a k x p H L. replace p with k by (apply to_Z_inj; lia).
  apply aget_set_same. rewrite ltb_spec. exact L.
Qed.

Lemma snoc_set : forall (a : array int) (k x : int) (lo : Z),
  (0 <= lo <= (φ k))%Z -> ((φ k) < (φ (PArray.length a)))%Z ->
  segZ (PArray.get a.[k <- x]) lo ((φ k) + 1) = segZ (PArray.get a) lo (φ k) ++ [x].
Proof.
  intros a k x lo H L. rewrite segZ_snoc by lia. f_equal.
  - apply segZ_ext. intros j Hj. apply set_other_Z.
    rewrite of_Z_to_Z by (pose proof (to_Z_bounded k); lia). lia.
  - rewrite of_to_Z. f_equal. apply aget_set_same. rewrite ltb_spec. exact L.
Qed.

Lemma sorted_snoc : forall key (a : array int) (k x : int) (lo : Z),
  ((φ k) < (φ (PArray.length a)))%Z ->
  sorted_seg key a lo (φ k) -> below key a lo (φ k) (KZ key x) ->
  sorted_seg key a.[k <- x] lo ((φ k) + 1).
Proof.
  intros key a k x lo L S B p q H1 H2 H3.
  destruct (Z.eq_dec (φ q) (φ k)) as [Eq | Nq].
  - rewrite (set_same_Z a k x q Eq L).
    destruct (Z.eq_dec (φ p) (φ k)) as [Ep | Np].
    + rewrite (set_same_Z a k x p Ep L). lia.
    + rewrite set_other_Z by exact Np. apply B. lia.
  - rewrite (set_other_Z a k x q Nq), (set_other_Z a k x p) by lia. apply S; lia.
Qed.

Lemma below_snoc : forall key (a : array int) (k x : int) (lo v : Z),
  ((φ k) < (φ (PArray.length a)))%Z ->
  below key a lo (φ k) v -> (KZ key x <= v)%Z ->
  below key a.[k <- x] lo ((φ k) + 1) v.
Proof.
  intros key a k x lo v L B Hx p Hp.
  destruct (Z.eq_dec (φ p) (φ k)) as [Ep | Np].
  - rewrite (set_same_Z a k x p Ep L). exact Hx.
  - rewrite set_other_Z by exact Np. apply B. lia.
Qed.

Lemma below_mono : forall key a lo hi v w, below key a lo hi v -> (v <= w)%Z -> below key a lo hi w.
Proof. intros key a lo hi v w B H p Hp. specialize (B p Hp). lia. Qed.

(* ------------------------------------------------------------------ *)
(* Merge                                                               *)
(* ------------------------------------------------------------------ *)

Lemma merge_loop_eq : forall key src mid hi i j k dst H,
  merge_loop key src mid hi i j k dst H =
  match bdec (k <? hi) with
  | left Hk =>
      if i <? mid then
        if hi <=? j then
          merge_loop key src mid hi (i + 1) j (k + 1) dst.[k <- src.[i]]
            (Acc_inv H (dec_step hi k Hk))
        else if Sint63.leb (key_at key src.[i]) (key_at key src.[j]) then
          merge_loop key src mid hi (i + 1) j (k + 1) dst.[k <- src.[i]]
            (Acc_inv H (dec_step hi k Hk))
        else
          merge_loop key src mid hi i (j + 1) (k + 1) dst.[k <- src.[j]]
            (Acc_inv H (dec_step hi k Hk))
      else
        merge_loop key src mid hi i (j + 1) (k + 1) dst.[k <- src.[j]]
          (Acc_inv H (dec_step hi k Hk))
  | right _ => dst
  end.
Proof. intros. destruct H. reflexivity. Qed.

Definition merge_post (key : axis_key) (src : array int) (lo : Z) (mid hi : int)
    (k : Z) (dst d' : array int) : Prop :=
  PArray.length d' = PArray.length dst /\
  (forall p : int, ((φ p) < k \/ (φ hi) <= (φ p))%Z -> d'.[p] = dst.[p]) /\
  Permutation (segZ (PArray.get d') lo (φ hi))
    (segZ (PArray.get src) lo (φ mid) ++ segZ (PArray.get src) (φ mid) (φ hi)) /\
  sorted_seg key d' lo (φ hi).

Lemma merge_loop_spec : forall key (src : array int) (mid hi : int) (lo : Z),
  (0 <= lo)%Z ->
  sorted_seg key src lo (φ mid) -> sorted_seg key src (φ mid) (φ hi) ->
  forall z i j k dst H, gap hi k = z ->
  (lo <= (φ i) <= (φ mid))%Z -> ((φ mid) <= (φ j) <= (φ hi))%Z ->
  ((φ k) - lo = ((φ i) - lo) + ((φ j) - (φ mid)))%Z ->
  ((φ hi) <= (φ (PArray.length dst)))%Z ->
  Permutation (segZ (PArray.get dst) lo (φ k))
    (segZ (PArray.get src) lo (φ i) ++ segZ (PArray.get src) (φ mid) (φ j)) ->
  sorted_seg key dst lo (φ k) ->
  (((φ i) < (φ mid))%Z -> below key dst lo (φ k) (KZ key src.[i])) ->
  (((φ j) < (φ hi))%Z -> below key dst lo (φ k) (KZ key src.[j])) ->
  merge_post key src lo mid hi (φ k) dst (merge_loop key src mid hi i j k dst H).
Proof.
  intros key src mid hi lo Hlo SL SR z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i j k dst H Hz Hi Hj Hk Hlen Hp Hs Hbi Hbj.
  rewrite merge_loop_eq.
  destruct (bdec (k <? hi)) as [Hkh | Hkh].
  - pose proof Hkh as Hkh'. rewrite ltb_spec in Hkh'.
    assert (K1 : (φ (k + 1)) = ((φ k) + 1)%Z) by (apply (succ_to_Z k hi); lia).
    assert (Lk : ((φ k) < (φ (PArray.length dst)))%Z) by lia.
    (* taking src[i] *)
    assert (Ti : ((φ i) < (φ mid))%Z ->
                 (((φ j) < (φ hi))%Z -> (KZ key src.[i] <= KZ key src.[j])%Z) ->
                 forall H',
                 merge_post key src lo mid hi (φ k) dst
                   (merge_loop key src mid hi (i + 1) j (k + 1) dst.[k <- src.[i]] H')).
    { intros Him Hij H'.
      assert (I1 : (φ (i + 1)) = ((φ i) + 1)%Z) by (apply (succ_to_Z i mid); lia).
      edestruct (IH (gap hi (k + 1))) with (i := i + 1) (j := j) (k := k + 1)
        (dst := dst.[k <- src.[i]]) (H := H') as (L & F & Pm & S);
        [ rewrite <- Hz; apply dec_step; exact Hkh | reflexivity | lia | lia | lia
        | rewrite alength_set; lia | | | | | ].
      - rewrite K1, snoc_set by lia. rewrite I1, segZ_snoc by lia. rewrite of_to_Z.
        rewrite <- app_assoc.
        apply Permutation_trans with
          ((segZ (PArray.get src) lo (φ i) ++ segZ (PArray.get src) (φ mid) (φ j)) ++ [src.[i]]);
          [apply Permutation_app_tail; exact Hp|].
        rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_comm.
      - rewrite K1. apply sorted_snoc; [exact Lk | exact Hs | apply Hbi; exact Him].
      - intros Hi1. rewrite K1, I1 in *.
        assert (Ord : (KZ key src.[i] <= KZ key src.[i + 1])%Z) by (apply SL; lia).
        apply below_snoc; [exact Lk | | exact Ord].
        apply below_mono with (KZ key src.[i]); [apply Hbi; exact Him | exact Ord].
      - intros Hj1. rewrite K1. apply below_snoc; [exact Lk | apply Hbj; exact Hj1 | apply Hij; exact Hj1].
      - split; [rewrite L; apply alength_set|]. split; [|split; assumption].
        intros p Hpp. rewrite F by lia. apply set_other_Z. lia. }
    (* taking src[j] *)
    assert (Tj : ((φ j) < (φ hi))%Z ->
                 (((φ i) < (φ mid))%Z -> (KZ key src.[j] <= KZ key src.[i])%Z) ->
                 forall H',
                 merge_post key src lo mid hi (φ k) dst
                   (merge_loop key src mid hi i (j + 1) (k + 1) dst.[k <- src.[j]] H')).
    { intros Hjh Hji H'.
      assert (J1 : (φ (j + 1)) = ((φ j) + 1)%Z) by (apply (succ_to_Z j hi); lia).
      edestruct (IH (gap hi (k + 1))) with (i := i) (j := j + 1) (k := k + 1)
        (dst := dst.[k <- src.[j]]) (H := H') as (L & F & Pm & S);
        [ rewrite <- Hz; apply dec_step; exact Hkh | reflexivity | lia | lia | lia
        | rewrite alength_set; lia | | | | | ].
      - rewrite K1, snoc_set by lia. rewrite J1, segZ_snoc by lia. rewrite of_to_Z.
        rewrite app_assoc. apply Permutation_app_tail. exact Hp.
      - rewrite K1. apply sorted_snoc; [exact Lk | exact Hs | apply Hbj; exact Hjh].
      - intros Hi1. rewrite K1. apply below_snoc; [exact Lk | apply Hbi; exact Hi1 | apply Hji; exact Hi1].
      - intros Hj1. rewrite K1, J1 in *.
        assert (Ord : (KZ key src.[j] <= KZ key src.[j + 1])%Z) by (apply SR; lia).
        apply below_snoc; [exact Lk | | exact Ord].
        apply below_mono with (KZ key src.[j]); [apply Hbj; exact Hjh | exact Ord].
      - split; [rewrite L; apply alength_set|]. split; [|split; assumption].
        intros p Hpp. rewrite F by lia. apply set_other_Z. lia. }
    destruct (i <? mid) eqn:Eim.
    + rewrite ltb_spec in Eim.
      destruct (hi <=? j) eqn:Ehj.
      * rewrite leb_spec in Ehj. apply Ti; [exact Eim | intro; lia].
      * rewrite <- Bool.not_true_iff_false, leb_spec in Ehj.
        destruct (Sint63.leb (key_at key src.[i]) (key_at key src.[j])) eqn:El.
        -- apply Ti; [exact Eim|]. intros _. unfold KZ.
           destruct (Sint63.lebP (key_at key src.[i]) (key_at key src.[j])); [assumption | discriminate].
        -- apply Tj; [lia|]. intros _. unfold KZ.
           destruct (Sint63.lebP (key_at key src.[i]) (key_at key src.[j])); [discriminate | lia].
    + rewrite <- Bool.not_true_iff_false, ltb_spec in Eim.
      apply Tj; [lia | intro; lia].
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hkh.
    assert (Ei : (φ i) = (φ mid)) by lia. assert (Ej : (φ j) = (φ hi)) by lia.
    assert (Ek : (φ k) = (φ hi)) by lia.
    split; [reflexivity|]. split; [reflexivity|].
    rewrite Ek, Ei, Ej in Hp. rewrite Ek in Hs. split; assumption.
Qed.

Lemma merge_spec : forall key (src : array int) (lo mid hi : int) (dst : array int),
  ((φ lo) <= (φ mid) <= (φ hi))%Z -> ((φ hi) <= (φ (PArray.length dst)))%Z ->
  sorted_seg key src (φ lo) (φ mid) -> sorted_seg key src (φ mid) (φ hi) ->
  merge_post key src (φ lo) mid hi (φ lo) dst (merge key src lo mid hi dst).
Proof.
  intros key src lo mid hi dst H L SL SR. unfold merge.
  pose proof (to_Z_bounded lo).
  apply merge_loop_spec with (z := gap hi lo); try assumption; try lia; try reflexivity.
  - rewrite !segZ_nil by lia. constructor.
  - intros p q; lia.
  - intros _ p; lia.
  - intros _ p; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Frames                                                              *)
(* ------------------------------------------------------------------ *)

Lemma segZ_frame : forall (a b : array int) (lo hi : Z),
  (0 <= lo)%Z -> (hi <= 4194303)%Z ->
  (forall p : int, (lo <= (φ p) < hi)%Z -> a.[p] = b.[p]) ->
  segZ (PArray.get a) lo hi = segZ (PArray.get b) lo hi.
Proof.
  intros a b lo hi H1 H2 H. apply segZ_ext. intros k Hk. apply H.
  rewrite of_Z_to_Z by (rewrite wB_val; lia). exact Hk.
Qed.

Lemma sorted_frame : forall key (a b : array int) (lo hi : Z),
  (forall p : int, (lo <= (φ p) < hi)%Z -> a.[p] = b.[p]) ->
  sorted_seg key a lo hi -> sorted_seg key b lo hi.
Proof.
  intros key a b lo hi F S p q H1 H2 H3. rewrite <- !F by lia. apply S; lia.
Qed.

Lemma splits_false : forall lo hi, ((φ lo) < (φ hi))%Z -> splits lo hi = false ->
  (φ hi) = ((φ lo) + 1)%Z.
Proof.
  intros lo hi H E. unfold splits in E.
  replace (lo <? hi) with true in E by (symmetry; rewrite ltb_spec; exact H).
  simpl in E. rewrite <- Bool.not_true_iff_false, ltb_spec in E.
  assert ((φ (hi - lo)) = ((φ hi) - (φ lo))%Z) by sia. change (φ 1) with 1%Z in E. lia.
Qed.

Lemma single_sorted : forall key (a : array int) (lo : Z), sorted_seg key a lo (lo + 1).
Proof.
  intros key a lo p q H1 H2 H3. replace q with p by (apply to_Z_inj; lia). lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The merge sort by x                                                 *)
(* ------------------------------------------------------------------ *)

Lemma msort_eq : forall xs lo hi tgt oth H,
  msort xs lo hi tgt oth H =
  match bdec (splits lo hi) with
  | left Hs =>
      let mid := midp lo hi in
      let '(o1, t1) := msort xs lo mid oth tgt (Acc_inv H (dec_left lo hi Hs)) in
      let '(o2, t2) := msort xs mid hi o1 t1 (Acc_inv H (dec_right lo hi Hs)) in
      (merge (xs, false) o2 lo mid hi t2, o2)
  | right _ => (tgt.[lo <- lo], oth)
  end.
Proof. intros. destruct H. reflexivity. Qed.

Definition frame2 (lo hi : int) (t o t' o' : array int) : Prop :=
  PArray.length t' = PArray.length t /\ PArray.length o' = PArray.length o /\
  (forall p : int, ((φ p) < (φ lo) \/ (φ hi) <= (φ p))%Z -> t'.[p] = t.[p] /\ o'.[p] = o.[p]).

Definition msort_post (xs : array (sint * sint)) (lo hi : int) (tgt oth : array int)
    (r : array int * array int) : Prop :=
  frame2 lo hi tgt oth (fst r) (snd r) /\
  Permutation (segZ (PArray.get (fst r)) (φ lo) (φ hi)) (segZ (fun v => v) (φ lo) (φ hi)) /\
  sorted_seg (xs, false) (fst r) (φ lo) (φ hi).

Lemma msort_spec : forall xs z lo hi tgt oth H, gap hi lo = z ->
  ((φ lo) < (φ hi))%Z -> ((φ hi) <= (φ (PArray.length tgt)))%Z -> ((φ hi) <= (φ (PArray.length oth)))%Z ->
  msort_post xs lo hi tgt oth (msort xs lo hi tgt oth H).
Proof.
  intros xs z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros lo hi tgt oth H Hz Hlh Lt Lo.
  pose proof (alength_bound tgt) as Bt. pose proof (to_Z_bounded lo) as Blo.
  rewrite msort_eq. destruct (bdec (splits lo hi)) as [Hs | Hs].
  - destruct (splits_spec lo hi Hs) as (_ & H2 & Hm).
    cbv beta zeta.
    assert (Bm : ((φ lo) < (φ (midp lo hi)) < (φ hi))%Z).
    { rewrite Hm. pose proof (Z.div_le_lower_bound ((φ hi) - (φ lo)) 2 1 ltac:(lia) ltac:(lia)).
      pose proof (Z.div_lt ((φ hi) - (φ lo)) 2 ltac:(lia) ltac:(lia)). lia. }
    pose proof (IH (gap (midp lo hi) lo) ltac:(rewrite <- Hz; apply dec_left; exact Hs)
                  lo (midp lo hi) oth tgt (Acc_inv H (dec_left lo hi Hs)) eq_refl
                  ltac:(lia) ltac:(lia) ltac:(lia)) as R1.
    destruct (msort xs lo (midp lo hi) oth tgt (Acc_inv H (dec_left lo hi Hs))) as [o1 t1].
    destruct R1 as ((L1o & L1t & F1) & P1 & S1). cbn [fst snd] in L1o, L1t, F1, P1, S1.
    pose proof (IH (gap hi (midp lo hi)) ltac:(rewrite <- Hz; apply dec_right; exact Hs)
                  (midp lo hi) hi o1 t1 (Acc_inv H (dec_right lo hi Hs)) eq_refl
                  ltac:(lia) ltac:(rewrite L1o; lia) ltac:(rewrite L1t; lia)) as R2.
    destruct (msort xs (midp lo hi) hi o1 t1 (Acc_inv H (dec_right lo hi Hs))) as [o2 t2].
    set (mid := midp lo hi) in *.
    destruct R2 as ((L2o & L2t & F2) & P2 & S2). cbn [fst snd] in L2o, L2t, F2, P2, S2.
    assert (E21 : forall p : int, ((φ lo) <= (φ p) < (φ mid))%Z -> o2.[p] = o1.[p])
      by (intros p Hp; apply (F2 p); lia).
    destruct (merge_spec (xs, false) o2 lo mid hi t2 ltac:(lia) ltac:(rewrite L2t, L1t; lia)
                (sorted_frame (xs, false) o1 o2 _ _ (fun p Hp => eq_sym (E21 p Hp)) S1) S2)
      as (L3 & F3 & P3 & S3).
    split; [|split]; cbn [fst snd].
    + split; [|split].
      * rewrite L3, L2t, L1t. reflexivity.
      * rewrite L2o, L1o. reflexivity.
      * intros p Hp. split.
        -- rewrite F3 by lia. rewrite (proj2 (F2 p ltac:(lia))). apply (F1 p). lia.
        -- rewrite (proj1 (F2 p ltac:(lia))). apply (F1 p). lia.
    + eapply Permutation_trans; [exact P3|].
      rewrite (segZ_app (fun v => v) (φ lo) (φ mid) (φ hi)) by lia.
      apply Permutation_app; [|exact P2].
      rewrite (segZ_frame o2 o1) by (try lia; exact E21). exact P1.
    + exact S3.
  - pose proof (splits_false lo hi Hlh Hs) as E.
    assert (Llo : ((φ lo) < (φ (PArray.length tgt)))%Z) by lia.
    split; [|split]; cbn [fst snd].
    + split; [apply alength_set|]. split; [reflexivity|].
      intros p Hp. split; [|reflexivity]. apply set_other_Z. lia.
    + rewrite E, snoc_set by lia. rewrite segZ_nil by lia.
      rewrite segZ_snoc, segZ_nil by lia. rewrite of_to_Z. apply Permutation_refl.
    + rewrite E. apply single_sorted.
Qed.

(* ------------------------------------------------------------------ *)
(* Exact arithmetic on the hundredths                                  *)
(* ------------------------------------------------------------------ *)

Lemma sint_mod : forall v : int, (Sint63.to_Z v mod wB)%Z = (φ v).
Proof. intros v. apply Sint63.to_Z_mod_Uint63to_Z. Qed.

Lemma sq_bound : forall u M : Z, (Z.abs u <= M)%Z -> (0 <= u * u <= M * M)%Z.
Proof.
  intros u M H. rewrite <- Z.abs_square. split; [apply Z.square_nonneg|].
  apply Z.mul_le_mono_nonneg; lia.
Qed.

(* the square of a difference of two coordinates, both at most 10^7 in
   absolute value, is computed exactly *)
Lemma sq_diff : forall a b : int,
  (Z.abs (Sint63.to_Z a) <= 10000000)%Z -> (Z.abs (Sint63.to_Z b) <= 10000000)%Z ->
  (φ ((a - b) * (a - b))) =
  ((Sint63.to_Z a - Sint63.to_Z b) * (Sint63.to_Z a - Sint63.to_Z b))%Z.
Proof.
  intros a b Ha Hb. rewrite mul_spec, sub_spec, <- (sint_mod a), <- (sint_mod b).
  rewrite <- Zminus_mod, <- Zmult_mod. apply Z.mod_small. rewrite wB_val.
  pose proof (sq_bound (Sint63.to_Z a - Sint63.to_Z b) 20000000 ltac:(lia)). lia.
Qed.

Section Geometry.

Variable xs : array (sint * sint).

Definition X (v : int) : Z := Sint63.to_Z (fst xs.[v]).
Definition Y (v : int) : Z := Sint63.to_Z (snd xs.[v]).

(* the squared distance of points a and b, exactly, in hundredths squared *)
Definition Dz (a b : int) : Z :=
  ((X a - X b) * (X a - X b) + (Y a - Y b) * (Y a - Y b))%Z.

Lemma Dz_sym : forall a b, Dz a b = Dz b a.
Proof. intros a b. unfold Dz. ring. Qed.

(* the coordinates of a point are at most 10^7 in absolute value *)
Definition bnd (v : int) : Prop :=
  (Z.abs (X v) <= 10000000)%Z /\ (Z.abs (Y v) <= 10000000)%Z.

Definition INFZ : Z := 4611686018427387904%Z.

Lemma INF_val : (φ INF) = INFZ.
Proof. reflexivity. Qed.

Lemma Dz_bound : forall a b, bnd a -> bnd b -> (0 <= Dz a b < INFZ)%Z.
Proof.
  intros a b [Ha Ha'] [Hb Hb']. unfold Dz, INFZ.
  pose proof (sq_bound (X a - X b) 20000000 ltac:(lia)).
  pose proof (sq_bound (Y a - Y b) 20000000 ltac:(lia)). lia.
Qed.

Lemma d2_spec : forall a b, bnd a -> bnd b -> (φ (d2 xs a b)) = Dz a b.
Proof.
  intros a b [Ha Ha'] [Hb Hb']. unfold d2, Dz, X, Y in *.
  rewrite add_spec, !sq_diff by assumption. apply Z.mod_small. rewrite wB_val.
  pose proof (sq_bound (Sint63.to_Z (fst xs.[a]) - Sint63.to_Z (fst xs.[b])) 20000000 ltac:(lia)).
  pose proof (sq_bound (Sint63.to_Z (snd xs.[a]) - Sint63.to_Z (snd xs.[b])) 20000000 ltac:(lia)). lia.
Qed.

Lemma near_spec : forall xm b v, bnd v -> (Z.abs (Sint63.to_Z xm) <= 10000000)%Z ->
  near xs xm b v = true <-> ((X v - Sint63.to_Z xm) * (X v - Sint63.to_Z xm) < (φ b))%Z.
Proof.
  intros xm b v [Hv _] Hm. unfold near, X in *. rewrite ltb_spec, sq_diff by assumption.
  reflexivity.
Qed.

Lemma dy_spec : forall a b, bnd a -> bnd b ->
  (φ (((snd xs.[b]) - (snd xs.[a])) * ((snd xs.[b]) - (snd xs.[a])))) = ((Y b - Y a) * (Y b - Y a))%Z.
Proof. intros a b [_ Ha] [_ Hb]. unfold Y in *. rewrite sq_diff by assumption. reflexivity. Qed.

(* a result is INF, or the distance of two distinct points of L *)
Definition Valid (L : list int) (r : res) : Prop :=
  ((φ (bd r)) <= INFZ)%Z /\
  (((φ (bd r)) < INFZ)%Z ->
   In (fst (fst r)) L /\ In (snd (fst r)) L /\ fst (fst r) <> snd (fst r) /\
   (φ (bd r)) = Dz (fst (fst r)) (snd (fst r))).

(* ------------------------------------------------------------------ *)
(* The strip scan                                                      *)
(* ------------------------------------------------------------------ *)

Section Scan.

Variable L : list int.
Variable T : array int.
Variable lo : Z.
Variable e : int.
Hypothesis HT : forall p : int, (lo <= (φ p) < (φ e))%Z -> In T.[p] L /\ bnd T.[p].
Hypothesis Hinj : forall p q : int, (lo <= (φ p) < (φ e))%Z -> (lo <= (φ q) < (φ e))%Z ->
  T.[p] = T.[q] -> (φ p) = (φ q).
Hypothesis Hsort : sorted_seg (xs, true) T lo (φ e).

Lemma inner_loop_eq : forall s t r H,
  inner_loop xs T e s t r H =
  match bdec (t <? e) with
  | left Ht =>
      let a := T.[s] in
      let b := T.[t] in
      let dy := (snd xs.[b]) - (snd xs.[a]) in
      if dy * dy <? bd r then
        let d := d2 xs a b in
        inner_loop xs T e s (t + 1) (if d <? bd r then ((a, b), d) else r)
          (Acc_inv H (dec_step e t Ht))
      else r
  | right _ => r
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma inner_loop_spec : forall s z t r H, gap e t = z ->
  (lo <= (φ s))%Z -> ((φ s) < (φ t) <= (φ e))%Z ->
  Valid L r ->
  (forall q : int, ((φ s) < (φ q) < (φ t))%Z -> ((φ (bd r)) <= Dz T.[s] T.[q])%Z) ->
  let r' := inner_loop xs T e s t r H in
  Valid L r' /\ ((φ (bd r')) <= (φ (bd r)))%Z /\
  (forall q : int, ((φ s) < (φ q) < (φ e))%Z -> ((φ (bd r')) <= Dz T.[s] T.[q])%Z).
Proof.
  intros s z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros t r H Hz Hs Ht Hv Hinv. rewrite inner_loop_eq.
  destruct (bdec (t <? e)) as [Hte | Hte].
  - pose proof Hte as Hte'. rewrite ltb_spec in Hte'.
    destruct (HT s ltac:(lia)) as [Ls Bs]. destruct (HT t ltac:(lia)) as [Lt Bt].
    cbv zeta.
    destruct (((snd xs.[T.[t]]) - (snd xs.[T.[s]])) * ((snd xs.[T.[t]]) - (snd xs.[T.[s]])) <? bd r) eqn:Edy.
    + rewrite ltb_spec, (dy_spec _ _ Bs Bt) in Edy.
      assert (T1 : (φ (t + 1)) = ((φ t) + 1)%Z) by (apply (succ_to_Z t e); lia).
      set (r1 := if d2 xs T.[s] T.[t] <? bd r then ((T.[s], T.[t]), d2 xs T.[s] T.[t]) else r).
      assert (V1 : Valid L r1 /\ ((φ (bd r1)) <= (φ (bd r)))%Z /\
                   ((φ (bd r1)) <= Dz T.[s] T.[t])%Z).
      { unfold r1. destruct (d2 xs T.[s] T.[t] <? bd r) eqn:Ed.
        - apply ltb_spec in Ed. rewrite (d2_spec _ _ Bs Bt) in Ed.
          destruct Hv as [Hv1 _].
          unfold Valid, bd; cbn [fst snd]. rewrite (d2_spec _ _ Bs Bt).
          unfold bd in Ed, Hv1.
          split; [split; [lia|]|lia].
          intros _. split; [exact Ls|]. split; [exact Lt|]. split; [|reflexivity].
          intro E. apply Hinj in E; lia.
        - rewrite <- Bool.not_true_iff_false in Ed. rewrite ltb_spec in Ed.
          rewrite (d2_spec _ _ Bs Bt) in Ed.
          split; [exact Hv|]. lia. }
      destruct V1 as (V1 & M1 & D1).
      destruct (IH (gap e (t + 1)) ltac:(rewrite <- Hz; apply dec_step; exact Hte)
                  (t + 1) r1 (Acc_inv H (dec_step e t Hte)) eq_refl Hs ltac:(lia) V1)
        as (V2 & M2 & D2).
      { intros q Hq. destruct (Z.eq_dec (φ q) (φ t)) as [Eq | Nq].
        - replace q with t by (apply to_Z_inj; lia). exact D1.
        - specialize (Hinv q ltac:(lia)). lia. }
      split; [exact V2|]. split; [exact (Z.le_trans _ _ _ M2 M1) | exact D2].
    + rewrite <- Bool.not_true_iff_false, ltb_spec, (dy_spec _ _ Bs Bt) in Edy.
      split; [exact Hv|]. split; [lia|].
      intros q Hq. destruct (Z_lt_le_dec (φ q) (φ t)) as [Lq | Gq]; [apply Hinv; lia|].
      destruct (HT q ltac:(lia)) as [_ Bq].
      assert (O1 : (Y T.[s] <= Y T.[t])%Z) by (apply Hsort; lia).
      assert (O2 : (Y T.[t] <= Y T.[q])%Z) by (apply Hsort; lia).
      assert (Q1 : ((Y T.[t] - Y T.[s]) * (Y T.[t] - Y T.[s])
                    <= (Y T.[q] - Y T.[s]) * (Y T.[q] - Y T.[s]))%Z)
        by (apply Z.mul_le_mono_nonneg; lia).
      assert (Q2 : (0 <= (X T.[s] - X T.[q]) * (X T.[s] - X T.[q]))%Z)
        by apply Z.square_nonneg.
      assert (Q3 : ((Y T.[s] - Y T.[q]) * (Y T.[s] - Y T.[q])
                    = (Y T.[q] - Y T.[s]) * (Y T.[q] - Y T.[s]))%Z) by ring.
      unfold Dz. lia.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hte.
    split; [exact Hv|]. split; [lia|]. intros q Hq. apply Hinv. lia.
Qed.

Lemma outer_loop_eq : forall s r H,
  outer_loop xs T e s r H =
  match bdec (s <? e) with
  | left Hs =>
      outer_loop xs T e (s + 1)
        (inner_loop xs T e s (s + 1) r (Zwf_well_founded 0 (gap e (s + 1))))
        (Acc_inv H (dec_step e s Hs))
  | right _ => r
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma outer_loop_spec : forall z s r H, gap e s = z ->
  (lo <= (φ s) <= (φ e))%Z ->
  Valid L r ->
  (forall p q : int, (lo <= (φ p) < (φ s))%Z -> ((φ p) < (φ q) < (φ e))%Z ->
     ((φ (bd r)) <= Dz T.[p] T.[q])%Z) ->
  let r' := outer_loop xs T e s r H in
  Valid L r' /\ ((φ (bd r')) <= (φ (bd r)))%Z /\
  (forall p q : int, (lo <= (φ p))%Z -> ((φ p) < (φ q) < (φ e))%Z ->
     ((φ (bd r')) <= Dz T.[p] T.[q])%Z).
Proof.
  intros z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros s r H Hz Hs Hv Hinv. rewrite outer_loop_eq.
  destruct (bdec (s <? e)) as [Hse | Hse].
  - pose proof Hse as Hse'. rewrite ltb_spec in Hse'.
    assert (S1 : (φ (s + 1)) = ((φ s) + 1)%Z) by (apply (succ_to_Z s e); lia).
    destruct (inner_loop_spec s (gap e (s + 1)) (s + 1) r
                (Zwf_well_founded 0 (gap e (s + 1))) eq_refl ltac:(lia) ltac:(lia) Hv)
      as (V1 & M1 & D1).
    { intros q Hq. lia. }
    destruct (IH (gap e (s + 1)) ltac:(rewrite <- Hz; apply dec_step; exact Hse)
                (s + 1) _ (Acc_inv H (dec_step e s Hse)) eq_refl ltac:(lia) V1)
      as (V2 & M2 & D2).
    { intros p q Hp Hq. destruct (Z.eq_dec (φ p) (φ s)) as [Ep | Np].
      - replace p with s by (apply to_Z_inj; lia). apply D1. lia.
      - specialize (Hinv p q ltac:(lia) Hq). lia. }
    split; [exact V2|]. split; [lia | exact D2].
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hse.
    split; [exact Hv|]. split; [lia|]. intros p q Hp Hq. apply Hinv; lia.
Qed.

End Scan.

End Geometry.

(* ------------------------------------------------------------------ *)
(* The strip                                                           *)
(* ------------------------------------------------------------------ *)

Lemma strip_loop_eq : forall xs xm b t hi k c o H,
  strip_loop xs xm b t hi k c o H =
  match bdec (k <? hi) with
  | left Hk =>
      let v := t.[k] in
      if near xs xm b v then
        strip_loop xs xm b t hi (k + 1) (c + 1) o.[c <- v] (Acc_inv H (dec_step hi k Hk))
      else
        strip_loop xs xm b t hi (k + 1) c o (Acc_inv H (dec_step hi k Hk))
  | right _ => (o, c)
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma sorted_sub : forall key a lo hi lo' hi', sorted_seg key a lo hi ->
  (lo <= lo')%Z -> (hi' <= hi)%Z -> sorted_seg key a lo' hi'.
Proof. intros key a lo hi lo' hi' S H1 H2 p q A B C. apply S; lia. Qed.

Lemma strip_loop_spec : forall (xs : array (sint * sint)) (xm b : int) (t : array int) (hi : int) (lo : Z),
  (0 <= lo)%Z -> sorted_seg (xs, true) t lo (φ hi) -> ((φ hi) <= 4194303)%Z ->
  forall z k c o H, gap hi k = z ->
  (lo <= (φ c) <= (φ k))%Z -> ((φ k) <= (φ hi))%Z -> ((φ hi) <= (φ (PArray.length o)))%Z ->
  segZ (PArray.get o) lo (φ c) = filter (near xs xm b) (segZ (PArray.get t) lo (φ k)) ->
  sorted_seg (xs, true) o lo (φ c) ->
  (forall q : int, ((φ k) <= (φ q) < (φ hi))%Z -> below (xs, true) o lo (φ c) (KZ (xs, true) t.[q])) ->
  let R := strip_loop xs xm b t hi k c o H in
  PArray.length (fst R) = PArray.length o /\
  (forall p : int, ((φ p) < (φ c) \/ (φ hi) <= (φ p))%Z -> (fst R).[p] = o.[p]) /\
  ((φ c) <= (φ (snd R)) <= (φ hi))%Z /\
  segZ (PArray.get (fst R)) lo (φ (snd R)) = filter (near xs xm b) (segZ (PArray.get t) lo (φ hi)) /\
  sorted_seg (xs, true) (fst R) lo (φ (snd R)).
Proof.
  intros xs xm b t hi lo Hlo St Hh z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros k c o H Hz Hc Hk Ho Hf Hs Hb. rewrite strip_loop_eq.
  destruct (bdec (k <? hi)) as [Hkh | Hkh].
  - pose proof Hkh as Hkh'. rewrite ltb_spec in Hkh'.
    assert (K1 : (φ (k + 1)) = ((φ k) + 1)%Z) by (apply (succ_to_Z k hi); lia).
    assert (Ft : filter (near xs xm b) (segZ (PArray.get t) lo (φ (k + 1)))
                 = filter (near xs xm b) (segZ (PArray.get t) lo (φ k)) ++
                   (if near xs xm b t.[k] then [t.[k]] else [])).
    { rewrite K1, segZ_snoc by lia. rewrite filter_app, of_to_Z. reflexivity. }
    cbv zeta. destruct (near xs xm b t.[k]) eqn:En.
    + assert (C1 : (φ (c + 1)) = ((φ c) + 1)%Z) by (apply (succ_to_Z c hi); lia).
      assert (Lc : ((φ c) < (φ (PArray.length o)))%Z) by lia.
      destruct (IH (gap hi (k + 1)) ltac:(rewrite <- Hz; apply dec_step; exact Hkh)
                 (k + 1) (c + 1) o.[c <- t.[k]] (Acc_inv H (dec_step hi k Hkh)) eq_refl
                 ltac:(lia) ltac:(lia) ltac:(rewrite alength_set; lia))
        as (L & F & B & E & S).
      * rewrite Ft, C1, snoc_set by lia. rewrite Hf. reflexivity.
      * rewrite C1. apply sorted_snoc; [exact Lc | exact Hs | apply Hb; lia].
      * intros q Hq. rewrite C1. apply below_snoc; [exact Lc | apply Hb; lia |].
        apply St; lia.
      * split; [rewrite L; apply alength_set|]. split; [|split; [lia | split; assumption]].
        intros p Hp. rewrite F by lia. apply set_other_Z. lia.
    + destruct (IH (gap hi (k + 1)) ltac:(rewrite <- Hz; apply dec_step; exact Hkh)
                 (k + 1) c o (Acc_inv H (dec_step hi k Hkh)) eq_refl
                 ltac:(lia) ltac:(lia) Ho)
        as (L & F & B & E & S).
      * rewrite Ft, app_nil_r. exact Hf.
      * exact Hs.
      * intros q Hq. apply Hb. lia.
      * split; [exact L|]. split; [|split; [lia | split; assumption]].
        intros p Hp. apply F. lia.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hkh.
    cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|].
    split; [lia|]. replace (φ hi) with (φ k) by lia. split; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* The divide and conquer                                              *)
(* ------------------------------------------------------------------ *)

Lemma solve_eq : forall xs P lo hi tgt oth H,
  solve xs P lo hi tgt oth H =
  match bdec (splits lo hi) with
  | left Hs =>
      let mid := midp lo hi in
      let '((o1, t1), r1) := solve xs P lo mid oth tgt (Acc_inv H (dec_left lo hi Hs)) in
      let '((o2, t2), r2) := solve xs P mid hi o1 t1 (Acc_inv H (dec_right lo hi Hs)) in
      let t3 := merge (xs, true) o2 lo mid hi t2 in
      let r0 := if bd r2 <? bd r1 then r2 else r1 in
      let '(o3, e) := strip_loop xs (fst xs.[P.[mid]]) (bd r0) t3 hi lo lo o2
                        (Zwf_well_founded 0 (gap hi lo)) in
      ((t3, o3), outer_loop xs o3 e lo r0 (Zwf_well_founded 0 (gap e lo)))
  | right _ => ((tgt.[lo <- P.[lo]], oth), ((0, 0), INF))
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma Valid_incl : forall xs L1 L2 r, incl L1 L2 -> Valid xs L1 r -> Valid xs L2 r.
Proof.
  intros xs L1 L2 r I [V1 V2]. split; [exact V1|]. intros Hl.
  destruct (V2 Hl) as (A & B & C & D). split; [apply I; exact A|]. split; [apply I; exact B|].
  split; assumption.
Qed.

Definition solve_post (xs : array (sint * sint)) (P : array int) (lo hi : int) (tgt oth : array int)
    (R : (array int * array int) * res) : Prop :=
  let S := segZ (PArray.get P) (φ lo) (φ hi) in
  frame2 lo hi tgt oth (fst (fst R)) (snd (fst R)) /\
  Permutation (segZ (PArray.get (fst (fst R))) (φ lo) (φ hi)) S /\
  sorted_seg (xs, true) (fst (fst R)) (φ lo) (φ hi) /\
  Valid xs S (snd R) /\
  (forall p q, In p S -> In q S -> p <> q -> ((φ (bd (snd R))) <= Dz xs p q)%Z).

Lemma solve_spec : forall xs P z lo hi tgt oth H, gap hi lo = z ->
  ((φ lo) < (φ hi))%Z -> ((φ hi) <= (φ (PArray.length tgt)))%Z ->
  ((φ hi) <= (φ (PArray.length oth)))%Z -> ((φ hi) <= (φ (PArray.length P)))%Z ->
  NoDup (segZ (PArray.get P) (φ lo) (φ hi)) ->
  (forall v, In v (segZ (PArray.get P) (φ lo) (φ hi)) -> bnd xs v) ->
  sorted_seg (xs, false) P (φ lo) (φ hi) ->
  solve_post xs P lo hi tgt oth (solve xs P lo hi tgt oth H).
Proof.
  intros xs P z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros lo hi tgt oth H Hz Hlh Lt Lo LP ND Bd SP.
  pose proof (alength_bound tgt) as Bt. pose proof (to_Z_bounded lo) as Blo.
  rewrite solve_eq. destruct (bdec (splits lo hi)) as [Hs | Hs].
  - destruct (splits_spec lo hi Hs) as (_ & H2 & Hm).
    cbv beta zeta.
    assert (Bm : ((φ lo) < (φ (midp lo hi)) < (φ hi))%Z).
    { rewrite Hm. pose proof (Z.div_le_lower_bound ((φ hi) - (φ lo)) 2 1 ltac:(lia) ltac:(lia)).
      pose proof (Z.div_lt ((φ hi) - (φ lo)) 2 ltac:(lia) ltac:(lia)). lia. }
    assert (ES : segZ (PArray.get P) (φ lo) (φ hi) =
                 segZ (PArray.get P) (φ lo) (φ (midp lo hi)) ++
                 segZ (PArray.get P) (φ (midp lo hi)) (φ hi)) by (apply segZ_app; lia).
    rewrite ES in ND.
    pose proof (IH (gap (midp lo hi) lo) ltac:(rewrite <- Hz; apply dec_left; exact Hs)
                  lo (midp lo hi) oth tgt (Acc_inv H (dec_left lo hi Hs)) eq_refl
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  (NoDup_app_remove_r _ _ ND)
                  ltac:(intros v Hv; apply Bd; rewrite ES; apply in_or_app; left; exact Hv)
                  ltac:(apply (sorted_sub _ _ _ _ _ _ SP); lia)) as R1.
    destruct (solve xs P lo (midp lo hi) oth tgt (Acc_inv H (dec_left lo hi Hs)))
      as [[o1 t1] r1].
    destruct R1 as ((L1o & L1t & F1) & P1 & S1 & V1 & M1).
    cbn [fst snd] in L1o, L1t, F1, P1, S1, V1, M1.
    pose proof (IH (gap hi (midp lo hi)) ltac:(rewrite <- Hz; apply dec_right; exact Hs)
                  (midp lo hi) hi o1 t1 (Acc_inv H (dec_right lo hi Hs)) eq_refl
                  ltac:(lia) ltac:(rewrite L1o; lia) ltac:(rewrite L1t; lia) ltac:(lia)
                  (NoDup_app_remove_l _ _ ND)
                  ltac:(intros v Hv; apply Bd; rewrite ES; apply in_or_app; right; exact Hv)
                  ltac:(apply (sorted_sub _ _ _ _ _ _ SP); lia)) as R2.
    destruct (solve xs P (midp lo hi) hi o1 t1 (Acc_inv H (dec_right lo hi Hs)))
      as [[o2 t2] r2].
    destruct R2 as ((L2o & L2t & F2) & P2 & S2 & V2 & M2).
    cbn [fst snd] in L2o, L2t, F2, P2, S2, V2, M2.
    set (mid := midp lo hi) in *.
    set (S := segZ (PArray.get P) (φ lo) (φ hi)) in *.
    set (SL := segZ (PArray.get P) (φ lo) (φ mid)) in *.
    set (SR := segZ (PArray.get P) (φ mid) (φ hi)) in *.
    assert (InL : forall v, In v SL -> In v S) by (intros v Hv; rewrite ES; apply in_or_app; left; exact Hv).
    assert (InR : forall v, In v SR -> In v S) by (intros v Hv; rewrite ES; apply in_or_app; right; exact Hv).
    assert (NDS : NoDup S) by (rewrite ES; exact ND).
    (* the merge *)
    assert (E21 : forall p : int, ((φ lo) <= (φ p) < (φ mid))%Z -> o2.[p] = o1.[p])
      by (intros p Hp; apply (F2 p); lia).
    destruct (merge_spec (xs, true) o2 lo mid hi t2 ltac:(lia) ltac:(rewrite L2t, L1t; lia)
                (sorted_frame (xs, true) o1 o2 _ _ (fun p Hp => eq_sym (E21 p Hp)) S1) S2)
      as (L3 & F3 & P3 & S3).
    set (t3 := merge (xs, true) o2 lo mid hi t2) in *.
    assert (Perm3 : Permutation (segZ (PArray.get t3) (φ lo) (φ hi)) S).
    { eapply Permutation_trans; [exact P3|]. rewrite ES.
      apply Permutation_app; [|exact P2].
      rewrite (segZ_frame o2 o1) by (try lia; exact E21). exact P1. }
    (* the best of the halves *)
    assert (R0 : Valid xs S (if (bd r2 <? bd r1)%uint63 then r2 else r1) /\
                 ((φ (bd (if (bd r2 <? bd r1)%uint63 then r2 else r1))) <= (φ (bd r1)))%Z /\
                 ((φ (bd (if (bd r2 <? bd r1)%uint63 then r2 else r1))) <= (φ (bd r2)))%Z).
    { destruct (bd r2 <? bd r1) eqn:E.
      - rewrite ltb_spec in E. split; [|lia]. apply (Valid_incl _ SR _); [exact InR | exact V2].
      - rewrite <- Bool.not_true_iff_false, ltb_spec in E. split; [|lia].
        apply (Valid_incl _ SL _); [exact InL | exact V1]. }
    set (r0 := if (bd r2 <? bd r1)%uint63 then r2 else r1) in *.
    destruct R0 as (V0 & M01 & M02).
    (* the dividing line *)
    assert (BPm : bnd xs P.[mid]).
    { apply Bd. apply segZ_In. exists (φ mid). split; [lia|]. apply get_of_Z. }
    (* the strip *)
    pose proof (strip_loop_spec xs (fst xs.[P.[mid]]) (bd r0) t3 hi (φ lo) ltac:(lia) S3
                  ltac:(lia) (gap hi lo) lo lo o2 (Zwf_well_founded 0 (gap hi lo)) eq_refl
                  ltac:(lia) ltac:(lia) ltac:(rewrite L2o, L1o; lia)
                  ltac:(rewrite !segZ_nil by lia; reflexivity)
                  ltac:(intros p q; lia) ltac:(intros q _ p; lia)) as R4.
    destruct (strip_loop xs (fst xs.[P.[mid]]) (bd r0) t3 hi lo lo o2 (Zwf_well_founded 0 (gap hi lo)))
      as [o3 e].
    destruct R4 as (L4 & F4 & Be & Fe & S4). cbn [fst snd] in L4, F4, Be, Fe, S4.
    assert (NDT : NoDup (segZ (PArray.get o3) (φ lo) (φ e))).
    { rewrite Fe. apply NoDup_filter. apply (Permutation_NoDup (Permutation_sym Perm3)). exact NDS. }
    assert (InT : forall v, In v (segZ (PArray.get o3) (φ lo) (φ e)) -> In v S).
    { intros v Hv. rewrite Fe, filter_In in Hv. apply (Permutation_in _ Perm3). apply Hv. }
    assert (HT : forall p : int, ((φ lo) <= (φ p) < (φ e))%Z -> In o3.[p] S /\ bnd xs o3.[p]).
    { intros p Hp. assert (I : In o3.[p] S).
      { apply InT. apply segZ_In. exists (φ p). split; [lia|]. apply get_of_Z. }
      split; [exact I | apply Bd; exact I]. }
    assert (Hinj : forall p q : int, ((φ lo) <= (φ p) < (φ e))%Z -> ((φ lo) <= (φ q) < (φ e))%Z ->
                     o3.[p] = o3.[q] -> (φ p) = (φ q)).
    { intros p q Hp Hq E. apply (segZ_NoDup_inj _ _ _ NDT); [lia | lia |].
      rewrite !get_of_Z. exact E. }
    destruct (outer_loop_spec xs S o3 (φ lo) e HT Hinj S4
                (gap e lo) lo r0 (Zwf_well_founded 0 (gap e lo)) eq_refl ltac:(lia) V0
                ltac:(intros p q Hp Hq; lia))
      as (V5 & M5 & D5).
    set (r := outer_loop xs o3 e lo r0 (Zwf_well_founded 0 (gap e lo))) in *.
    (* a pair across the dividing line *)
    assert (Cross : forall p q, In p SL -> In q SR -> p <> q ->
                      ((φ (bd r)) <= Dz xs p q)%Z).
    { intros p q Hp Hq Hpq.
      destruct (Z_le_gt_dec (φ (bd r0)) (Dz xs p q)) as [Le | Gt]; [lia|].
      pose proof Hp as Hp'. pose proof Hq as Hq'.
      apply segZ_In in Hp' as (a & Ha & Ea). apply segZ_In in Hq' as (b & Hb & Eb).
      assert (Xp : (X xs p <= X xs P.[mid])%Z).
      { rewrite <- Ea. apply (SP (of_Z a) mid); rewrite ?of_Z_to_Z by (rewrite wB_val; lia); lia. }
      assert (Xq : (X xs P.[mid] <= X xs q)%Z).
      { rewrite <- Eb. apply (SP mid (of_Z b)); rewrite ?of_Z_to_Z by (rewrite wB_val; lia); lia. }
      assert (Bp : bnd xs p) by (apply Bd; apply InL; exact Hp).
      assert (Bq : bnd xs q) by (apply Bd; apply InR; exact Hq).
      assert (Dq : ((X xs q - X xs p) * (X xs q - X xs p) <= Dz xs p q)%Z).
      { unfold Dz. pose proof (Z.square_nonneg (Y xs p - Y xs q)).
        replace ((X xs p - X xs q) * (X xs p - X xs q))%Z
          with ((X xs q - X xs p) * (X xs q - X xs p))%Z by ring. lia. }
      assert (Np : near xs (fst xs.[P.[mid]]) (bd r0) p = true).
      { apply (proj2 (near_spec xs (fst xs.[P.[mid]]) (bd r0) p Bp (proj1 BPm))).
        change (Sint63.to_Z (fst xs.[P.[mid]])) with (X xs P.[mid]).
        assert (((X xs p - X xs P.[mid]) * (X xs p - X xs P.[mid])
                 <= (X xs q - X xs p) * (X xs q - X xs p))%Z).
        { replace ((X xs p - X xs P.[mid]) * (X xs p - X xs P.[mid]))%Z
            with ((X xs P.[mid] - X xs p) * (X xs P.[mid] - X xs p))%Z by ring.
          apply Z.mul_le_mono_nonneg; lia. }
        lia. }
      assert (Nq : near xs (fst xs.[P.[mid]]) (bd r0) q = true).
      { apply (proj2 (near_spec xs (fst xs.[P.[mid]]) (bd r0) q Bq (proj1 BPm))).
        change (Sint63.to_Z (fst xs.[P.[mid]])) with (X xs P.[mid]).
        assert (((X xs q - X xs P.[mid]) * (X xs q - X xs P.[mid])
                 <= (X xs q - X xs p) * (X xs q - X xs p))%Z)
          by (apply Z.mul_le_mono_nonneg; lia).
        lia. }
      assert (Tp : In p (segZ (PArray.get o3) (φ lo) (φ e))).
      { rewrite Fe, filter_In. split; [|exact Np].
        apply (Permutation_in _ (Permutation_sym Perm3)). apply InL. exact Hp. }
      assert (Tq : In q (segZ (PArray.get o3) (φ lo) (φ e))).
      { rewrite Fe, filter_In. split; [|exact Nq].
        apply (Permutation_in _ (Permutation_sym Perm3)). apply InR. exact Hq. }
      apply segZ_In in Tp as (k1 & Hk1 & E1). apply segZ_In in Tq as (k2 & Hk2 & E2).
      assert (B1 : (φ (of_Z k1)) = k1) by (apply of_Z_to_Z; rewrite wB_val; lia).
      assert (B2 : (φ (of_Z k2)) = k2) by (apply of_Z_to_Z; rewrite wB_val; lia).
      destruct (Z.lt_trichotomy k1 k2) as [Lt12 | [Eq12 | Gt12]].
      - rewrite <- E1, <- E2. apply D5; lia.
      - exfalso. apply Hpq. rewrite <- E1, <- E2, Eq12. reflexivity.
      - rewrite Dz_sym, <- E1, <- E2. apply D5; lia. }
    split; [|split; [exact Perm3 | split; [exact S3 | split; [exact V5 |]]]]; cbn [fst snd].
    + split; [|split].
      * rewrite L3, L2t, L1t. reflexivity.
      * rewrite L4, L2o, L1o. reflexivity.
      * intros p Hp. split.
        -- rewrite F3 by lia. rewrite (proj2 (F2 p ltac:(lia))). apply (F1 p). lia.
        -- rewrite F4 by lia. rewrite (proj1 (F2 p ltac:(lia))). apply (F1 p). lia.
    + intros p q Hp Hq Hpq. change (In p S) in Hp. change (In q S) in Hq.
      rewrite ES in Hp, Hq. apply in_app_or in Hp, Hq.
      destruct Hp as [Hp | Hp], Hq as [Hq | Hq].
      * specialize (M1 p q Hp Hq Hpq). lia.
      * apply Cross; assumption.
      * rewrite Dz_sym. apply Cross; [assumption | assumption | intro E; apply Hpq; symmetry; exact E].
      * specialize (M2 p q Hp Hq Hpq). lia.
  - pose proof (splits_false lo hi Hlh Hs) as E.
    assert (Llo : ((φ lo) < (φ (PArray.length tgt)))%Z) by lia.
    assert (ES : segZ (PArray.get P) (φ lo) (φ hi) = [P.[lo]]).
    { rewrite E, segZ_snoc, segZ_nil by lia. rewrite of_to_Z. reflexivity. }
    unfold solve_post. rewrite ES. cbn [fst snd].
    split; [|split; [|split; [|split]]].
    + split; [apply alength_set|]. split; [reflexivity|].
      intros p Hp. split; [|reflexivity]. apply set_other_Z. lia.
    + rewrite E, snoc_set by lia. rewrite segZ_nil by lia. apply Permutation_refl.
    + rewrite E. apply single_sorted.
    + unfold Valid, bd. cbn [snd]. rewrite INF_val. split; [lia | intro; lia].
    + intros p q [<- | []] [<- | []] Hpq. exfalso. apply Hpq. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The identity segment                                                *)
(* ------------------------------------------------------------------ *)

Lemma segZ_id_In : forall (m : Z) (v : int), (0 <= m <= 4194303)%Z ->
  In v (segZ (fun v => v) 0 m) <-> ((φ v) < m)%Z.
Proof.
  intros m v Hm. rewrite segZ_In. split.
  - intros (k & Hk & E). rewrite <- E, of_Z_to_Z by (rewrite wB_val; lia). lia.
  - intros H. exists (φ v). pose proof (to_Z_bounded v). split; [lia|]. apply of_to_Z.
Qed.

Lemma seg_id_NoDup : forall n lo, (0 <= lo)%Z -> (lo + Z.of_nat n <= 4194303)%Z ->
  NoDup (seg (fun v => v) lo n).
Proof.
  intros n. induction n as [|n IH]; intros lo H1 H2; simpl; [constructor|].
  constructor; [|apply IH; lia].
  rewrite seg_In. intros (k & Hk & E).
  assert ((φ (of_Z k)) = (φ (of_Z lo))) by (rewrite E; reflexivity).
  rewrite !of_Z_to_Z in H by (rewrite wB_val; lia). lia.
Qed.

(* ------------------------------------------------------------------ *)
(* From the machine to the math side                                   *)
(* ------------------------------------------------------------------ *)

Lemma repr_cell : forall (x : array (sint * sint)) (points : list (Q * Q)), repr x points ->
  forall k : nat, (k < List.length points)%nat ->
  (nth k (map fst points) 0 == (Sint63.to_Z (fst x.[of_Z (Z.of_nat k)]) # 100))%Q /\
  (nth k (map snd points) 0 == (Sint63.to_Z (snd x.[of_Z (Z.of_nat k)]) # 100))%Q.
Proof.
  intros x points [_ Hc] k Hk. destruct (Hc k Hk) as (p & E & R).
  pose proof (nth_error_map fst k points) as F.
  pose proof (nth_error_map snd k points) as G.
  rewrite E in F, G. rewrite (nth_error_nth _ _ _ F), (nth_error_nth _ _ _ G).
  exact R.
Qed.

Lemma repr_len : forall (x : array (sint * sint)) (points : list (Q * Q)), repr x points ->
  (φ (PArray.length x)) = Z.of_nat (List.length points).
Proof. intros x points [Hl _]. symmetry. exact Hl. Qed.

Lemma coord_bound : forall (c : Q) (z : Z), (c == z # 100)%Q -> (Qabs c <= 100000)%Q ->
  (Z.abs z <= 10000000)%Z.
Proof.
  intros c z E H. rewrite (Qabs_wd _ _ E) in H. simpl in H.
  unfold Qle in H. simpl in H. lia.
Qed.

Lemma Q_d2 : forall a b c d : Z,
  (((a # 100) - (b # 100)) * ((a # 100) - (b # 100)) +
   ((c # 100) - (d # 100)) * ((c # 100) - (d # 100))
   == ((a - b) * (a - b) + (c - d) * (c - d))%Z # 10000)%Q.
Proof. intros a b c d. unfold Qeq, Qplus, Qminus, Qmult, Qopp. simpl. ring. Qed.

Lemma Qle_hund : forall a b : Z, (a <= b)%Z -> (a # 10000 <= b # 10000)%Q.
Proof. intros a b H. unfold Qle. simpl. lia. Qed.

Lemma dist2_eq : forall (x : array (sint * sint)) (points : list (Q * Q)),
  repr x points ->
  forall i j : N, (i < len points)%N -> (j < len points)%N ->
  (dist2 points i j == Dz x (of_Z (Z.of_N i)) (of_Z (Z.of_N j)) # 10000)%Q.
Proof.
  intros x points Hx i j Hi Hj. unfold len in Hi, Hj.
  unfold dist2. cbv zeta.
  rewrite <- !(map_nth fst points (0,0)%Q), <- !(map_nth snd points (0,0)%Q).
  destruct (repr_cell x points Hx (N.to_nat i) ltac:(lia)) as [Xi Yi].
  destruct (repr_cell x points Hx (N.to_nat j) ltac:(lia)) as [Xj Yj].
  rewrite Xi, Xj, Yi, Yj, !N_nat_Z. unfold Dz, X, Y. apply Q_d2.
Qed.

Lemma make_length : forall n : int, ((φ n) <= 4194303)%Z ->
  PArray.length (PArray.make n (0 : int)) = n.
Proof.
  intros n H. rewrite alength_make.
  replace (n <=? PArray.max_length) with true; [reflexivity|].
  symmetry. rewrite leb_spec, max_length_val. exact H.
Qed.

Lemma point_bounds points : valid_input points ->
  Forall (fun c => (Qabs c <= 100000)%Q) (map fst points) /\
  Forall (fun c => (Qabs c <= 100000)%Q) (map snd points).
Proof.
  intros [_ H]. split; rewrite Forall_map;
    eapply Forall_impl; [|exact H| |exact H]; intros [u v]; cbn; tauto.
Qed.

Lemma closestpair_impl_correct : forall (points : list (Q * Q)) (x : array (sint * sint)),
  valid_input points -> repr x points ->
  exists r : N * N, repr (closestpair_impl x) r /\ closestpair_spec points r.
Proof.
  intros points x Hv Hx.
  destruct (point_bounds points Hv) as [Hxb Hyb].
  destruct Hv as [Hn Hpoints]. unfold len in Hn.
  pose proof (repr_len x points Hx) as Lx.
  assert (Bnd : forall v : int, ((φ v) < Z.of_nat (List.length points))%Z -> bnd x v).
  { intros v Hv. pose proof (to_Z_bounded v) as Bv.
    assert (Ev : of_Z (Z.of_nat (Z.to_nat (φ v))) = v)
      by (rewrite Z2Nat.id by lia; apply of_to_Z).
    destruct (repr_cell x points Hx (Z.to_nat (φ v)) ltac:(lia)) as [CX CY].
    rewrite Ev in CX, CY. split; unfold X, Y.
    - apply (coord_bound _ _ CX). apply (proj1 (Forall_nth _ _) Hxb). rewrite length_map. lia.
    - apply (coord_bound _ _ CY). apply (proj1 (Forall_nth _ _) Hyb). rewrite length_map. lia. }
  unfold closestpair_impl. cbv zeta.
  set (n := PArray.length x) in *.
  assert (Ln : PArray.length (PArray.make n (0 : int)) = n) by (apply make_length; lia).
  pose proof (msort_spec x (gap n 0) 0 n (PArray.make n 0) (PArray.make n 0)
                (Zwf_well_founded 0 (gap n 0)) eq_refl
                ltac:(change (φ 0) with 0%Z; lia) ltac:(rewrite Ln; lia) ltac:(rewrite Ln; lia))
    as M.
  destruct (msort x 0 n (PArray.make n 0) (PArray.make n 0) (Zwf_well_founded 0 (gap n 0)))
    as [P A].
  destruct M as ((LP & LA & _) & PP & SPs). cbn [fst snd] in LP, LA, PP, SPs.
  change (φ 0) with 0%Z in PP, SPs.
  set (S := segZ (PArray.get P) 0 (φ n)) in *.
  assert (InS : forall v, In v S <-> ((φ v) < Z.of_nat (List.length points))%Z).
  { intros v. rewrite <- Lx, <- (segZ_id_In (φ n) v) by lia. split; intros I.
    - apply (Permutation_in _ PP). exact I.
    - apply (Permutation_in _ (Permutation_sym PP)). exact I. }
  assert (NDS : NoDup S).
  { apply (Permutation_NoDup (Permutation_sym PP)). unfold segZ.
    apply seg_id_NoDup; lia. }
  pose proof (solve_spec x P (gap n 0) 0 n A (PArray.make n 0)
                (Zwf_well_founded 0 (gap n 0)) eq_refl
                ltac:(change (φ 0) with 0%Z; lia) ltac:(rewrite LA, Ln; lia)
                ltac:(rewrite Ln; lia) ltac:(rewrite LP, Ln; lia)
                NDS ltac:(intros v Iv; apply Bnd; apply InS; exact Iv) SPs) as R.
  destruct (solve x P 0 n A (PArray.make n 0) (Zwf_well_founded 0 (gap n 0)))
    as [[t o] r].
  destruct R as (_ & _ & _ & V & Mn). cbn [fst snd] in V, Mn.
  change (segZ (PArray.get P) (φ 0) (φ n)) with S in V, Mn.
  (* points 0 and 1 exist, so the result is a true pair *)
  assert (B01 : ((φ (bd r)) < INFZ)%Z).
  { assert (E0 : (φ (of_Z 0)) = 0%Z) by reflexivity.
    assert (E1 : (φ (of_Z 1)) = 1%Z) by reflexivity.
    pose proof (Mn (of_Z 0) (of_Z 1) ltac:(apply InS; lia) ltac:(apply InS; lia)
                  ltac:(intro E; rewrite E in E0; lia)).
    pose proof (Dz_bound x (of_Z 0) (of_Z 1) ltac:(apply Bnd; lia) ltac:(apply Bnd; lia)).
    lia. }
  destruct V as [_ V]. destruct (V B01) as (Ii & Ij & Nij & Ed).
  destruct r as [[bi bj] d]. cbn [fst snd] in *. unfold bd in Ed, Mn. cbn [snd] in Ed, Mn.
  apply InS in Ii. apply InS in Ij.
  pose proof (to_Z_bounded bi) as Bi. pose proof (to_Z_bounded bj) as Bj.
  exists (Z.to_N (φ bi), Z.to_N (φ bj)). split.
  - split; reflexivity.
  - unfold closestpair_spec. cbn [fst snd].
    assert (Ri : of_Z (Z.of_N (Z.to_N (φ bi))) = bi) by (rewrite Z2N.id by lia; apply of_to_Z).
    assert (Rj : of_Z (Z.of_N (Z.to_N (φ bj))) = bj) by (rewrite Z2N.id by lia; apply of_to_Z).
    split.
    + unfold point_pair, len. cbn [fst snd]. split; [split; lia|].
      intro E. apply Nij. apply to_Z_inj. lia.
    + intros p q ([Hp Hq] & Hpq). unfold len in Hp, Hq. cbn [fst snd].
      rewrite !(dist2_eq x points Hx) by (unfold len; lia).
      rewrite Ri, Rj. apply Qle_hund. rewrite <- Ed.
      assert (Ep : (φ (of_Z (Z.of_N p))) = Z.of_N p) by (apply of_Z_to_Z; rewrite wB_val; lia).
      assert (Eq : (φ (of_Z (Z.of_N q))) = Z.of_N q) by (apply of_Z_to_Z; rewrite wB_val; lia).
      apply Mn; [apply InS; lia | apply InS; lia |].
      intro E. apply Hpq. assert ((φ (of_Z (Z.of_N p))) = (φ (of_Z (Z.of_N q)))) by (rewrite E; reflexivity).
      lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The spec's items, at top level                                      *)
(* ------------------------------------------------------------------ *)

Definition closestpair : array (sint * sint) -> uint * uint := closestpair_impl.
Elpi complexity closestpair.

Definition closestpair_correct : forall (points : list (Q * Q)) (x : array (sint * sint)),
  valid_input points -> repr x points ->
  exists r : N * N, repr (closestpair x) r /\ closestpair_spec points r
  := closestpair_impl_correct.

(* ================================================================== *)
(* Cost                                                                *)
(* ================================================================== *)

(* See implementation_README.md, "Complexity".  The twins g_cost are the
   translations above.  Each loop is bounded on [g_fix], the fix of its
   twin taken out as a constant (Eval cbv of the twin applied to all its
   arguments), so that cost_unfold_fix unfolds one iteration and keeps
   the recursive calls folded, cbn running with the constant opaque
   (csimpl); the bridge g_time states the bound on the twin itself. *)

Arguments gap : simpl never.

(* ---- the packing lemma: at most 8 points in a strip window ---- *)

Lemma cls_1d (D a b : Z) : (0 <= a)%Z -> (0 <= b)%Z -> (a * a < D)%Z -> (b * b < D)%Z ->
  Z.ltb (4 * (a * a)) D = Z.ltb (4 * (b * b)) D -> (4 * ((a - b) * (a - b)) < D)%Z.
Proof.
  intros Ha Hb HA HB E.
  assert (Gen : forall a b, (0 <= b <= a)%Z -> (a * a < D)%Z -> (b * b < D)%Z ->
     Z.ltb (4 * (a * a)) D = Z.ltb (4 * (b * b)) D -> (4 * ((a - b) * (a - b)) < D)%Z).
  { clear. intros a b [Hb Hba] HA HB E.
    destruct (Z.ltb (4 * (a * a)) D) eqn:E1; destruct (Z.ltb (4 * (b * b)) D) eqn:E2; try discriminate;
      [apply Z.ltb_lt in E1 | clear E; apply Z.ltb_ge in E1; apply Z.ltb_ge in E2; rename E2 into E].
    - assert ((a - b) * (a - b) <= a * a)%Z by (apply Z.mul_le_mono_nonneg; lia). lia.
    - 
      destruct (Z_lt_le_dec (4 * ((a - b) * (a - b))) D) as [L|L]; [exact L|exfalso].
      set (p := (2 * (a - b))%Z) in *. set (q := (2 * b)%Z) in *.
      assert (Hp : (D <= p * p)%Z) by (unfold p; lia).
      assert (Hq : (D <= q * q)%Z) by (unfold q; lia).
      assert (Hp0 : (0 <= p)%Z) by (unfold p; lia).
      assert (Hq0 : (0 <= q)%Z) by (unfold q; lia).
      assert (Hpq : (D <= p * q)%Z).
      { destruct (Z_lt_le_dec (p * q) D) as [L2|L2]; [|exact L2]. exfalso.
        assert (0 <= p * q)%Z by lia.
        assert ((p * q) * (p * q) < D * D)%Z by (apply Z.mul_lt_mono_nonneg; lia).
        assert (D * D <= (p * p) * (q * q))%Z by (apply Z.mul_le_mono_nonneg; lia).
        assert ((p * q) * (p * q) = (p * p) * (q * q))%Z by ring. lia. }
      assert (E2 : (4 * (a * a) = p * p + 2 * (p * q) + q * q)%Z) by (unfold p, q; ring).
      lia. }
  destruct (Z_le_gt_dec b a) as [L|L].
  - apply Gen; auto.
  - replace ((a - b) * (a - b))%Z with ((b - a) * (b - a))%Z by ring. apply Gen; auto; lia.
Qed.

Definition cls (D : Z) (s : bool) (u v : Z) : nat :=
  ((if s then 4 else 0) + (if Z.ltb (4 * (u * u)) D then 2 else 0) + (if Z.ltb (4 * (v * v)) D then 1 else 0))%nat.

Lemma cls_lt D s u v : (cls D s u v < 8)%nat.
Proof. unfold cls. destruct s, (Z.ltb _ D), (Z.ltb _ D); cbn; lia. Qed.

Lemma cls_inj D s1 u1 v1 s2 u2 v2 : cls D s1 u1 v1 = cls D s2 u2 v2 ->
  s1 = s2 /\ Z.ltb (4 * (u1 * u1)) D = Z.ltb (4 * (u2 * u2)) D /\ Z.ltb (4 * (v1 * v1)) D = Z.ltb (4 * (v2 * v2)) D.
Proof.
  unfold cls. destruct s1, s2, (Z.ltb (4 * (u1 * u1)) D), (Z.ltb (4 * (u2 * u2)) D), (Z.ltb (4 * (v1 * v1)) D), (Z.ltb (4 * (v2 * v2)) D);
    cbn; intros H; try discriminate; auto.
Qed.

Lemma pack (D : Z) (u v : nat -> Z) (side : nat -> bool) (k : nat) :
  (forall i, (i < k)%nat -> (0 <= u i)%Z /\ (u i * u i < D)%Z /\ (0 <= v i)%Z /\ (v i * v i < D)%Z) ->
  (forall i j, (i < k)%nat -> (j < k)%nat -> i <> j -> side i = side j ->
     (D <= (u i - u j) * (u i - u j) + (v i - v j) * (v i - v j))%Z) ->
  (k <= 8)%nat.
Proof.
  intros Hb Hd.
  set (f := fun i => cls D (side i) (u i) (v i)).
  assert (ND : NoDup (map f (seq 0 k))).
  { apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup].
    intros i j Hi Hj E. apply in_seq in Hi, Hj.
    destruct (Nat.eq_dec i j) as [Eq|Ne]; [exact Eq|exfalso].
    unfold f in E. apply cls_inj in E as (Es & Eu & Ev).
    destruct (Hb i ltac:(lia)) as (U1 & U1' & V1 & V1').
    destruct (Hb j ltac:(lia)) as (U2 & U2' & V2 & V2').
    pose proof (cls_1d D _ _ U1 U2 U1' U2' Eu) as A.
    pose proof (cls_1d D _ _ V1 V2 V1' V2' Ev) as B.
    pose proof (Hd i j ltac:(lia) ltac:(lia) Ne Es) as C.
    assert (0 <= u i * u i)%Z by nia. lia. }
  assert (I : incl (map f (seq 0 k)) (seq 0 8)).
  { intros x Hx. apply in_map_iff in Hx as (i & <- & _). apply in_seq. pose proof (cls_lt D (side i) (u i) (v i)). unfold f. lia. }
  pose proof (NoDup_incl_length ND I) as L. rewrite length_map, !length_seq in L. exact L.
Qed.

(* ---- the callees and the loops ---- *)

Ltac clear_nonnat := repeat match goal with H : ?P |- _ => lazymatch P with (_ <= _)%nat => fail | _ => clear H end end.

Ltac zero_layers := repeat match goal with |- context [@cost ?T ?X] => change (@cost T X) with 0%nat end.

Lemma bdec_time b (w : bool_cost stepsCM b) : (cost (bdec_cost stepsCM b w) <= 2)%nat.
Proof. unfold bdec_cost; destruct w; cbn; lia. Qed.

Lemma andb_time a aC b bC : (cost (extract (andb_cost stepsCM a aC) b bC) <= 2)%nat.
Proof. unfold andb_cost; destruct aC; cbn; lia. Qed.


Ltac abstract_bound_charge H charge :=
  cost_align H;
  let C := fresh "Ccall" in set (C := charge) in *; clearbody C.

Ltac gen_bound lem := repeat match goal with |- context [@cost ?T ?X] =>
  let Hc := fresh "Hc" in
  eassert (Hc : (@cost T X <= _)%nat) by (apply lem);
  abstract_bound_charge Hc (@cost T X) end.

Lemma splits_time lo loC hi hiC : (cost (extract (splits_cost stepsCM lo loC) hi hiC) <= 20)%nat.
Proof. unfold splits_cost. cost_simpl. zero_layers. gen_bound andb_time. lia. Qed.

Lemma midp_time lo loC hi hiC : (cost (extract (midp_cost stepsCM lo loC) hi hiC) <= 20)%nat.
Proof. unfold midp_cost. cost_simpl. lia. Qed.

Lemma bd_time r rC : (cost (bd_cost stepsCM r rC) <= 5)%nat.
Proof.
  unfold bd_cost. destruct r as [[a b] d].
  destruct (pair_witness_components rC) as [abC [dC E]].
  rewrite E. unfold snd_cost.
  cbn [extract pure step bind m_case]. cost_simpl; lia.
Qed.

Lemma d2_time xs xsC a aC b bC : (cost (extract (extract (d2_cost stepsCM xs xsC) a aC) b bC) <= 47)%nat.
Proof.
  unfold d2_cost, fst_cost, snd_cost. cost_simpl.
  set (wa := array_element xsC a) in *; set (wb := array_element xsC b) in *.
  set (pa := xs.[a]) in *; set (pb := xs.[b]) in *.
  clearbody wa wb pa pb.
  destruct wa, wb. cost_simpl; lia.
Qed.

Lemma near_time xs xsC xm xmC b bC v vC : (cost (extract (extract (extract (near_cost stepsCM xs xsC) xm xmC) b bC) v vC) <= 40)%nat.
Proof.
  unfold near_cost, fst_cost. cost_simpl.
  generalize (array_element xsC v). generalize xs.[v].
  intros p w. destruct w. cost_simpl; lia.
Qed.

Lemma snd_point_time (p : sint * sint)
  (w : prod_cost stepsCM sint (int_cost stepsCM) sint (int_cost stepsCM) p) :
  (cost (extract (extract (snd_cost stepsCM sint (int_cost stepsCM)) sint (int_cost stepsCM)) p w) <= 1)%nat.
Proof. unfold snd_cost; destruct w; cost_simpl; lia. Qed.

Arguments snd_cost : simpl never.

Lemma fst_point_time (p : sint * sint)
  (w : prod_cost stepsCM sint (int_cost stepsCM) sint (int_cost stepsCM) p) :
  (cost (extract (extract (fst_cost stepsCM sint (int_cost stepsCM)) sint (int_cost stepsCM)) p w) <= 1)%nat.
Proof. unfold fst_cost; destruct w; cost_simpl; lia. Qed.

Arguments fst_cost : simpl never.

Lemma set_time t tC i iC v vC : (cost (extract (extract (extract (set_cost stepsCM int (int_cost stepsCM)) t tC) i iC) v vC) <= 1)%nat.
Proof. apply Nat.leb_le; reflexivity. Qed.

Definition inwin (xs : array (sint * sint)) (T : array int) (e s : int) (D : Z) (q : int) : Prop :=
  (φ q < φ e)%Z /\ (φ (((snd xs.[T.[q]]) - (snd xs.[T.[s]])) * ((snd xs.[T.[q]]) - (snd xs.[T.[s]]))) < D)%Z.

Lemma inwin_here (xs : array (sint * sint)) (T : array int) e s D t r : (t <? e) = true ->
  (((snd xs.[T.[t]]) - (snd xs.[T.[s]])) * ((snd xs.[T.[t]]) - (snd xs.[T.[s]])) <? bd r) = true ->
  (φ (bd r) <= D)%Z -> inwin xs T e s D t.
Proof. intros H1 H2 H3. unfold inwin. rewrite ltb_spec in H1, H2. split; lia. Qed.

Lemma win_shift (xs : array (sint * sint)) (T : array int) e s D t m : (t <? e) = true -> inwin xs T e s D t ->
  ~ (forall q : int, (φ t <= φ q <= φ t + Z.of_nat (S m))%Z -> inwin xs T e s D q) ->
  ~ (forall q : int, (φ (t + 1) <= φ q <= φ (t + 1) + Z.of_nat m)%Z -> inwin xs T e s D q).
Proof.
  intros H1 H2 H3 H4. apply H3. intros q Hq. rewrite ltb_spec in H1.
  assert (E : φ (t + 1) = (φ t + 1)%Z) by (pose proof (to_Z_bounded e); zify; Z.to_euclidean_division_equations; lia).
  destruct (Z.eq_dec (φ q) (φ t)) as [Eq|Nq].
  - replace q with t by (apply to_Z_inj; lia). exact H2.
  - apply H4. lia.
Qed.

Lemma win_zero (xs : array (sint * sint)) (T : array int) e s D t : inwin xs T e s D t ->
  ~ (forall q : int, (φ t <= φ q <= φ t + Z.of_nat 0)%Z -> inwin xs T e s D q) -> False.
Proof.
  intros H1 H2. apply H2. intros q Hq. replace q with t by (apply to_Z_inj; lia). exact H1.
Qed.
Ltac csimpl c :=
  let budget := fresh "budget" in
  let Ebudget := fresh "Ebudget" in
  match goal with |- (?lhs <= ?rhs)%nat =>
    pose (budget := rhs);
    assert (Ebudget : budget = rhs) by reflexivity;
    change (lhs <= budget)%nat;
    clearbody budget
  end;
  try (match goal with |- (@cost _ ?X <= _)%nat =>
    let rec head t := lazymatch t with ?f ?a => head f | _ => t end in
    let h := head X in constr_eq h c; unfold c at 1 end);
  PhasedNormalization.unfold_fix;
  with_strategy opaque [c inner_loop_cost outer_loop_cost strip_loop_cost
    merge_loop_cost merge_cost msort_cost solve_cost bd_cost d2_cost
    key_at_cost near_cost] (cbn; cost_bookkeeping);
  try fold c;
  rewrite Ebudget;
  clear Ebudget budget.

Definition inner_fix := Eval cbv beta iota delta [inner_loop_cost pure extract] in
  fun xs xsC T TC e eC s sC t tC (r : res) rC H HC =>
  extract (extract (extract (extract (extract (extract (inner_loop_cost stepsCM xs xsC) T TC) e eC) s sC) t tC) r rC) H HC.


Lemma inner_time_fix xs xsC T TC e eC s sC (D : Z) (m : nat) : forall t tC r rC H HC,
  (φ (bd r) <= D)%Z ->
  ~ (forall q : int, (φ t <= φ q <= φ t + Z.of_nat m)%Z -> inwin xs T e s D q) ->
  (cost (inner_fix xs xsC T TC e eC s sC t tC r rC H HC) <= m * 200 + 200)%nat.
Proof.
  induction m as [|m IH]; intros t' tC' r' rC' [g] HC' Hb Hw.
  all: csimpl inner_fix.
  all: pose proof (bdec_time (t' <? e) (bool_w (t' <? e))) as HB.
  all: unfold bool_w in HB.
  all: match type of HB with (?charge <= _)%nat =>
    abstract_bound_charge HB charge end.
  all: cost_destruct_witness (bdec (t' <? e)) as [e0 ew | e0 ew].
  all: csimpl inner_fix.
  all: with_strategy opaque [inner_fix] (zero_layers).
  all: with_strategy opaque [inner_fix] (gen_bound bd_time; gen_bound d2_time; gen_bound snd_point_time).
  all: try lia.
  all: cost_destruct_eqn (((snd xs.[T.[t']]) - (snd xs.[T.[s]])) * ((snd xs.[T.[t']]) - (snd xs.[T.[s]])) <? bd r') Edy.
  all: csimpl inner_fix.
  all: with_strategy opaque [inner_fix] (zero_layers).
  all: with_strategy opaque [inner_fix] (gen_bound bd_time; gen_bound d2_time; gen_bound snd_point_time).
  all: try lia.
  all: cost_destruct_eqn (((fst xs.[T.[s]]) - (fst xs.[T.[t']])) * ((fst xs.[T.[s]]) - (fst xs.[T.[t']])) + ((snd xs.[T.[s]]) - (snd xs.[T.[t']])) * ((snd xs.[T.[s]]) - (snd xs.[T.[t']])) <? bd r') Ed; cbn [cost].
  1,2: exfalso; exact (win_zero _ _ _ _ _ _ (inwin_here _ _ _ _ _ _ _ e0 Edy Hb) Hw).
  all: pose proof (win_shift _ _ _ _ _ _ m e0 (inwin_here _ _ _ _ _ _ _ e0 Edy Hb) Hw) as Hw'.
  all: multimatch goal with |- context [@cost ?TT ?X] =>
        let HI := fresh "HI" in
        assert (HI : (@cost TT X <= m * 200 + 200)%nat)
          by (with_strategy opaque [inner_fix] (apply IH); [| exact Hw'];
              first [exact Hb | cbn [bd snd]; apply Z.lt_le_incl; eapply Z.lt_le_trans; [apply ltb_spec; exact Ed | exact Hb]]);
        abstract_bound_charge HI (@cost TT X) end.
  all: clear_nonnat; lia.
Qed.



Lemma inner_time xs xsC T TC e eC s sC t tC r rC H HC (D : Z) (m : nat) :
  (φ (bd r) <= D)%Z ->
  ~ (forall q : int, (φ t <= φ q <= φ t + Z.of_nat m)%Z -> inwin xs T e s D q) ->
  (cost (extract (extract (extract (extract (extract (extract (inner_loop_cost stepsCM xs xsC) T TC) e eC) s sC) t tC) r rC) H HC) <= m * 200 + 200)%nat.
Proof. intros Hb Hw. exact (inner_time_fix xs xsC T TC e eC s sC D m t tC r rC H HC Hb Hw). Qed.

Lemma succ_lt (i m : int) : (i <? m) = true -> φ (i + 1) = (φ i + 1)%Z.
Proof. intros H. rewrite ltb_spec in H. pose proof (to_Z_bounded m). rewrite add_spec. change (φ 1) with 1%Z. apply Z.mod_small. pose proof (to_Z_bounded i). lia. Qed.

Lemma inner_mono xs T e s : forall z t r H, gap e t = z ->
  (φ (bd (inner_loop xs T e s t r H)) <= φ (bd r))%Z.
Proof.
  intros z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros t r H Hz. rewrite inner_loop_eq. destruct (bdec (t <? e)) as [Ht|Ht]; [|lia].
  cbv zeta. destruct (_ <? bd r); [|lia].
  eapply Z.le_trans; [apply (IH (gap e (t + 1))); [rewrite <- Hz; apply dec_step; exact Ht | reflexivity]|].
  destruct (d2 xs T.[s] T.[t] <? bd r) eqn:E; [|lia].
  apply Z.lt_le_incl. apply ltb_spec. exact E.
Qed.

Definition outer_fix := Eval cbv beta iota delta [outer_loop_cost pure extract] in
  fun xs xsC T TC e eC s sC (r : res) rC H HC =>
  extract (extract (extract (extract (extract (outer_loop_cost stepsCM xs xsC) T TC) e eC) s sC) r rC) H HC.

Definition nowin (xs : array (sint * sint)) (T : array int) (e : int) (D : Z) (lo : int) : Prop :=
  forall s', (φ lo <= φ s' < φ e)%Z ->
  ~ (forall q : int, (φ (s' + 1) <= φ q <= φ (s' + 1) + Z.of_nat 8)%Z -> inwin xs T e s' D q).

Lemma outer_time_fix xs xsC T TC e eC (D : Z) (n : nat) : forall s sC r rC H HC,
  (Z.to_nat (gap e s) <= n)%nat ->
  (φ (bd r) <= D)%Z -> nowin xs T e D s ->
  (cost (outer_fix xs xsC T TC e eC s sC r rC H HC) <= n * 2000 + 50)%nat.
Proof.
  induction n as [|n IH]; intros s' sC' r' rC' [g] HC' Hn Hb Hw.
  all: csimpl outer_fix.
  all: pose proof (bdec_time (s' <? e) (bool_w (s' <? e))) as HB.
  all: unfold bool_w in HB.
  all: match type of HB with (?charge <= _)%nat => abstract_bound_charge HB charge end.
  all: cost_destruct_witness (bdec (s' <? e)) as [e0 ew | e0 ew].
  all: csimpl outer_fix.
  all: with_strategy opaque [outer_fix] zero_layers.
  1: exfalso; pose proof (proj1 (ltb_spec _ _) e0); unfold gap in Hn; lia.
  all: try (clear_nonnat; lia).
  all: pose proof (succ_lt _ _ e0) as Es.
  all: match goal with |- context [@cost ?TT (extract (extract (extract (extract (extract (extract (inner_loop_cost stepsCM ?a1 ?a2) ?a5 ?a6) ?a7 ?a8) ?a9 ?a10) ?tt ?tc) ?r2 ?rc2) ?h ?hc)] =>
        let HI := fresh "HI" in
        assert (HI : (@cost TT (extract (extract (extract (extract (extract (extract (inner_loop_cost stepsCM a1 a2) a5 a6) a7 a8) a9 a10) tt tc) r2 rc2) h hc) <= 8 * 200 + 200)%nat)
          by (apply (inner_time _ _ _ _ _ _ _ _ _ _ _ _ _ _ D 8); [exact Hb | apply (Hw s'); split; [apply Z.le_refl | apply ltb_spec; exact e0]]);
        abstract_bound_charge HI (@cost TT (extract (extract (extract (extract (extract (extract (inner_loop_cost stepsCM a1 a2) a5 a6) a7 a8) a9 a10) tt tc) r2 rc2) h hc)) end.
  all: multimatch goal with |- context [@cost ?TT ?X] =>
        let HI := fresh "HI" in
        assert (HI : (@cost TT X <= n * 2000 + 50)%nat)
          by (with_strategy opaque [outer_fix] (apply IH);
              [ unfold gap in *; rewrite Es; lia
              | eapply Z.le_trans; [apply (inner_mono _ _ _ _ _ _ _ _ eq_refl) | exact Hb]
              | intros s2 Hs2; apply Hw; rewrite Es in Hs2; lia ]);
        abstract_bound_charge HI (@cost TT X) end.
  all: clear_nonnat; lia.
Qed.

Lemma outer_time xs xsC T TC e eC s sC r rC H HC (D : Z) :
  (φ (bd r) <= D)%Z -> nowin xs T e D s ->
  (cost (extract (extract (extract (extract (extract (outer_loop_cost stepsCM xs xsC) T TC) e eC) s sC) r rC) H HC) <= Z.to_nat (gap e s) * 2000 + 50)%nat.
Proof. intros Hb Hw. exact (outer_time_fix xs xsC T TC e eC D _ s sC r rC H HC (le_n _) Hb Hw). Qed.

Definition strip_fix := Eval cbv beta iota delta [strip_loop_cost pure extract] in
  fun xs xsC xm xmC b bC t tC hi hiC k kC c cC o oC H HC =>
  extract (extract (extract (extract (extract (extract (extract (extract (strip_loop_cost stepsCM xs xsC) xm xmC) b bC) t tC) hi hiC) k kC) c cC) o oC) H HC.

Lemma strip_time_fix xs xsC xm xmC b bC t tC hi hiC (n : nat) : forall k kC c cC o oC H HC,
  (Z.to_nat (gap hi k) <= n)%nat ->
  (cost (strip_fix xs xsC xm xmC b bC t tC hi hiC k kC c cC o oC H HC) <= n * 200 + 50)%nat.
Proof.
  induction n as [|n IH]; intros k' kC' c' cC' o' oC' [g] HC' Hn;
    csimpl strip_fix;
    pose proof (bdec_time (k' <? hi) (bool_w (k' <? hi))) as HB;
    unfold bool_w in HB;
    match type of HB with (?charge <= _)%nat => abstract_bound_charge HB charge end;
    cost_destruct_witness (bdec (k' <? hi)) as [e ew | e ew]; csimpl strip_fix.
  all: with_strategy opaque [strip_fix] (zero_layers; gen_bound near_time).
  1: exfalso; pose proof (proj1 (ltb_spec _ _) e); unfold gap in Hn; lia.
  all: try (clear_nonnat; lia).
  all: pose proof (succ_lt _ _ e) as Es.
  all: cost_destruct_eqn (((fst xs.[t.[k']]) - xm) * ((fst xs.[t.[k']]) - xm) <? b) En; csimpl strip_fix.
  all: with_strategy opaque [strip_fix] zero_layers.
  all: multimatch goal with |- context [@cost ?TT ?X] =>
        let HI := fresh "HI" in
        assert (HI : (@cost TT X <= n * 200 + 50)%nat)
          by (with_strategy opaque [strip_fix] (apply IH); unfold gap in *; rewrite Es; lia);
        abstract_bound_charge HI (@cost TT X) end.
  all: with_strategy opaque [strip_fix] (gen_bound set_time).
  all: clear_nonnat; lia.
Qed.

Lemma strip_time xs xsC xm xmC b bC t tC hi hiC k kC c cC o oC H HC :
  (cost (extract (extract (extract (extract (extract (extract (extract (extract (strip_loop_cost stepsCM xs xsC) xm xmC) b bC) t tC) hi hiC) k kC) c cC) o oC) H HC) <= Z.to_nat (gap hi k) * 200 + 50)%nat.
Proof. exact (strip_time_fix xs xsC xm xmC b bC t tC hi hiC _ k kC c cC o oC H HC (le_n _)). Qed.

Definition merge_fix := Eval cbv beta iota delta [merge_loop_cost pure extract] in
  fun key keyC src srcC mid midC hi hiC i iC j jC k kC dst dstC H HC =>
  extract (extract (extract (extract (extract (extract (extract (extract (merge_loop_cost stepsCM key keyC) src srcC) mid midC) hi hiC) i iC) j jC) k kC) dst dstC) H HC.

Lemma key_at_time key keyC i iC :
  (cost (extract (key_at_cost stepsCM key keyC) i iC) <= 20)%nat.
Proof.
  unfold key_at_cost, fst_cost, snd_cost. destruct keyC.
  match goal with w : bool_cost _ _ |- _ => destruct w end;
    cost_simpl;
    match goal with |- context [array_element ?aC i] =>
      let w := fresh in set (w := array_element aC i) in *;
      match type of w with prod_cost _ _ _ _ _ ?p =>
        let q := fresh in set (q := p) in *; clearbody w q; destruct w
      end
    end; cost_simpl; lia.
Qed.

Lemma merge_time_fix key keyC src srcC mid midC hi hiC (n : nat) : forall i iC j jC k kC dst dstC H HC,
  (Z.to_nat (gap hi k) <= n)%nat ->
  (cost (merge_fix key keyC src srcC mid midC hi hiC i iC j jC k kC dst dstC H HC) <= n * 200 + 50)%nat.
Proof.
  induction n as [|n IH]; intros i' iC' j' jC' k' kC' dst' dstC' [g] HC' Hn;
    csimpl merge_fix;
    pose proof (bdec_time (k' <? hi) (bool_w (k' <? hi))) as HB;
    unfold bool_w in HB;
    match type of HB with (?charge <= _)%nat => abstract_bound_charge HB charge end;
    cost_destruct_witness (bdec (k' <? hi)) as [e ew | e ew]; csimpl merge_fix.
  all: with_strategy opaque [merge_fix] zero_layers.
  1: exfalso; pose proof (proj1 (ltb_spec _ _) e); unfold gap in Hn; lia.
  all: try (clear_nonnat; lia).
  all: pose proof (succ_lt _ _ e) as Es.
  all: cost_destruct (i' <? mid); csimpl merge_fix.
  all: try (cost_destruct (hi <=? j'); csimpl merge_fix).
  all: try (cost_destruct (Sint63.leb (key_at key src.[i']) (key_at key src.[j'])); csimpl merge_fix).
  all: with_strategy opaque [merge_fix] (zero_layers; gen_bound set_time; gen_bound key_at_time).
  all: multimatch goal with |- context [@cost ?TT ?X] =>
        let HI := fresh "HI" in
        assert (HI : (@cost TT X <= n * 200 + 50)%nat)
          by (with_strategy opaque [merge_fix] (apply IH); unfold gap in *; rewrite Es; lia);
        abstract_bound_charge HI (@cost TT X) end.
  all: clear_nonnat; lia.
Qed.

Lemma merge_loop_time key keyC src srcC mid midC hi hiC i iC j jC k kC dst dstC H HC :
  (cost (extract (extract (extract (extract (extract (extract (extract (extract (merge_loop_cost stepsCM key keyC) src srcC) mid midC) hi hiC) i iC) j jC) k kC) dst dstC) H HC) <= Z.to_nat (gap hi k) * 200 + 50)%nat.
Proof. exact (merge_time_fix key keyC src srcC mid midC hi hiC _ i iC j jC k kC dst dstC H HC (le_n _)). Qed.

Lemma merge_time key keyC src srcC lo loC mid midC hi hiC dst dstC :
  (cost (extract (extract (extract (extract (extract (merge_cost stepsCM key keyC) src srcC) lo loC) mid midC) hi hiC) dst dstC) <= Z.to_nat (gap hi lo) * 200 + 100)%nat.
Proof. unfold merge_cost. cost_simpl. zero_layers. gen_bound merge_loop_time. clear_nonnat. lia. Qed.



Lemma dist3 (a b k c : nat) : ((a + b) * S k * c = a * k * c + b * k * c + (a + b) * c)%nat.
Proof. ring. Qed.

Ltac base_of X := lazymatch X with
  | @extract _ _ ?Y _ _ => base_of Y
  | ?f stepsCM _ _ => f
  end.

Ltac genb f lem := repeat match goal with |- context [@cost ?T ?X] =>
  let b := base_of X in constr_eq b f;
  let Hc := fresh "Hc" in
  eassert (Hc : (@cost T X <= _)%nat) by (apply lem);
  abstract_bound_charge Hc (@cost T X) end.

Definition msort_fix := Eval cbv beta iota delta [msort_cost pure extract] in
  fun xs xsC lo loC hi hiC tgt tgtC oth othC H HC =>
  extract (extract (extract (extract (extract (msort_cost stepsCM xs xsC) lo loC) hi hiC) tgt tgtC) oth othC) H HC.

Lemma split_facts lo hi : splits lo hi = true ->
  (φ lo < φ hi /\ 2 <= φ hi - φ lo /\ φ (lo + (hi - lo) / 2) = φ lo + (φ hi - φ lo) / 2)%Z.
Proof. intros H. exact (splits_spec lo hi H). Qed.

Lemma half_bounds (L H : Z) (k : nat) : (2 <= H - L)%Z ->
  (Z.to_nat (H - L) <= 2 ^ S k)%nat ->
  (Z.to_nat ((L + (H - L) / 2) - L) <= 2 ^ k)%nat /\ (Z.to_nat (H - (L + (H - L) / 2)) <= 2 ^ k)%nat /\
  (L < L + (H - L) / 2 < H)%Z /\
  Z.to_nat (H - L) = (Z.to_nat ((L + (H - L) / 2) - L) + Z.to_nat (H - (L + (H - L) / 2)))%nat.
Proof.
  intros H2 Hk. rewrite Nat.pow_succ_r' in Hk.
  remember (2 ^ k)%nat as P. split; [|split; [|split]]; try lia.
  all: Z.to_euclidean_division_equations; lia.
Qed.

(* Generalize a decision only inside its continuation. Its producer may
   itself return evidence indexed by that same decision. *)
Ltac known_pair_continuation bound H a aC b bC E :=
  match goal with |- context [@cost ?T (?f ?w)] =>
    let charge := constr:(@cost T (f w)) in
    cost_pair_continuation charge bound bound as H with (a aC b bC) eqn:E;
    [ | let C := fresh "Ccontinuation" in cost_name charge in H as C ]
  end.

Ltac bound_decision_continuation bound H :=
  match goal with |- context [@cost ?T (?f ?w)] =>
    lazymatch f with
    | match ?d with left _ => _ | right _ => _ end =>
      let charge := constr:(@cost T (f w)) in
      cost_continuation_eq charge d w bound H;
      [ let d' := fresh "decision" in let w' := fresh "decisionC" in
        intros d' w' _; destruct w' as [e ew | e ew]
      | let C := fresh "Ccontinuation" in cost_name charge in H as C ]
    end
  end.

Lemma msort_time_fix xs xsC (k : nat) : forall lo loC hi hiC tgt tgtC oth othC H HC,
  (φ lo < φ hi)%Z -> (Z.to_nat (gap hi lo) <= 2 ^ k)%nat ->
  (cost (msort_fix xs xsC lo loC hi hiC tgt tgtC oth othC H HC) + 250 <= Z.to_nat (gap hi lo) * k * 400 + Z.to_nat (gap hi lo) * 400)%nat.
Proof.
  induction k as [|k IH]; intros lo loC hi hiC tgt tgtC oth othC [g] HC Hlh Hk;
    remember (Z.to_nat (gap hi lo)) as N eqn:EN.
  (* [csimpl] recognizes a direct cost inequality; here the extra 250
     hides that head. Expose this initial call explicitly, not its children. *)
  all: unfold msort_fix at 1.
  all: csimpl msort_fix.
  all: cost_bound bdec_cost using bdec_time as HB.
  all: genb splits_cost splits_time.
  all: match goal with |- (_ <= ?rhs)%nat =>
    pose (K := (rhs - 280)%nat) end.
  all: bound_decision_continuation K Hcontinuation.
  all: csimpl msort_fix.
  all: with_strategy opaque [msort_fix]
    (zero_layers; genb splits_cost splits_time;
     genb set_cost set_time; genb midp_cost midp_time).
  1: exfalso; destruct (split_facts lo hi e) as (_ & A & _); unfold gap in EN; change (2 ^ 0)%nat with 1%nat in Hk; lia.
  all: try (assert (1 <= N)%nat by (unfold gap in EN; lia);
    unfold K in *; clear_nonnat; nia).
  destruct (split_facts lo hi e) as (A1 & A2 & A3).
  unfold gap in EN. destruct (half_bounds (φ lo) (φ hi) k A2 ltac:(lia)) as (B1 & B2 & B3 & B4).
  rewrite <- A3 in B1, B2, B3, B4.
  Ltac use_ih IH k B1 B2 B3 HI := multimatch goal with |- context [@cost ?TT ?call] =>
    eassert (HI : (@cost TT call + 250 <= _)%nat)
      by (with_strategy opaque [msort_fix] (apply IH); first [exact (proj1 B3) | exact (proj2 B3) | (unfold gap; first [exact B1 | exact B2])]);
    let C := fresh "Crecursive" in
    set (C := @cost TT call) in *; clearbody C end.
  use_ih IH k B1 B2 B3 Hleft.
  set (N1 := Z.to_nat (φ (lo + (hi - lo) / 2) - φ lo)) in *.
  set (N2 := Z.to_nat (φ hi - φ (lo + (hi - lo) / 2))) in *.
  assert (Hsum : N = (N1 + N2)%nat) by (rewrite EN; exact B4).
  assert (HN : (2 <= N)%nat) by (rewrite EN; lia).
  match goal with |- context [@cost ?T (?f ?w)] =>
    lazymatch f with
    | match ?p as _ return _ with (_,_) => _ end =>
      cost_pair_continuation (@cost T (f w))
        bound (N2 * k * 400 + N2 * 400 + N * 200 + 150)%nat
        as Hfirst with (o1 o1C t1 t1C)
    end
  end.
  {
    csimpl msort_fix.
    with_strategy opaque [msort_fix] zero_layers.
    use_ih IH k B1 B2 B3 Hright.
    match goal with |- context [@cost ?T (?f ?w)] =>
      lazymatch f with
      | match ?p as _ return _ with (_,_) => _ end =>
        cost_pair_continuation (@cost T (f w))
          bound (N * 200 + 120)%nat
          as Hsecond with (o2 o2C t2 t2C)
      end
    end.
    {
      csimpl msort_fix.
      with_strategy opaque [msort_fix] (zero_layers; genb merge_cost merge_time).
      unfold gap in *.
      subst N.
      clear_nonnat; lia.
    }
    {
      match type of Hsecond with (?charge <= _)%nat =>
        let C := fresh "Csecond" in
        set (C := charge) in *; clearbody C end.
      csimpl msort_fix.
      with_strategy opaque [msort_fix] zero_layers.
      unfold gap in Hright.
      fold N2 in Hright.
      clear_nonnat; lia.
    }
  }
  {
    match type of Hfirst with (?charge <= _)%nat =>
      let C := fresh "Cfirst" in
      set (C := charge) in *; clearbody C end.
    csimpl msort_fix.
    with_strategy opaque [msort_fix] zero_layers.
    unfold K.
    unfold gap in Hleft.
    fold N1 in Hleft.
    rewrite Hsum in *.
    rewrite (dist3 N1 N2 k 400).
    clear_nonnat; lia.
  }
Qed.

(* ---- the strip window, from the correctness facts ---- *)

Lemma strip_pack (xs : array (sint * sint)) (T : array int) (lo e : int) (xm b : int) (SL SR : list int) :
  (φ e <= 4194303)%Z ->
  (forall p : int, (φ lo <= φ p < φ e)%Z ->
     (In T.[p] SL \/ In T.[p] SR) /\ bnd xs T.[p] /\ near xs xm b T.[p] = true) ->
  (forall p q : int, (φ lo <= φ p < φ e)%Z -> (φ lo <= φ q < φ e)%Z -> T.[p] = T.[q] -> φ p = φ q) ->
  sorted_seg (xs, true) T (φ lo) (φ e) ->
  (Z.abs (Sint63.to_Z xm) <= 10000000)%Z ->
  (forall v, In v SL -> (X xs v <= Sint63.to_Z xm)%Z) ->
  (forall v, In v SR -> (Sint63.to_Z xm <= X xs v)%Z) ->
  (forall p q, In p SL -> In q SL -> p <> q -> (φ b <= Dz xs p q)%Z) ->
  (forall p q, In p SR -> In q SR -> p <> q -> (φ b <= Dz xs p q)%Z) ->
  nowin xs T e (φ b) lo.
Proof.
  intros He HT Hinj Hsort Hxm HxL HxR HL HR s Hs Hall.
  pose proof (to_Z_bounded s) as Bs.
  assert (Es : φ (s + 1) = (φ s + 1)%Z).
  { rewrite add_spec. change (φ 1) with 1%Z. apply Z.mod_small. rewrite wB_val. lia. }
  set (q := fun i : nat => of_Z (φ s + 1 + Z.of_nat i)).
  assert (Eq : forall i, (i < 9)%nat -> φ (q i) = (φ s + 1 + Z.of_nat i)%Z).
  { intros i Hi. unfold q. apply of_Z_to_Z. rewrite wB_val. lia. }
  assert (Win : forall i, (i < 9)%nat -> inwin xs T e s (φ b) (q i)).
  { intros i Hi. apply Hall. rewrite Eq by exact Hi. rewrite Es. lia. }
  set (P := fun i => T.[q i]).
  set (Xm := Sint63.to_Z xm).
  set (side := fun i => if in_dec eqs (P i) SL then true else false).
  set (u := fun i => if side i then (Xm - X xs (P i))%Z else (X xs (P i) - Xm)%Z).
  set (v := fun i => (Y xs (P i) - Y xs T.[s])%Z).
  assert (Rng : forall i, (i < 9)%nat -> (φ lo <= φ (q i) < φ e)%Z).
  { intros i Hi. destruct (Win i Hi) as [W _]. rewrite Eq in * by exact Hi. lia. }
  assert (Bs' : bnd xs T.[s]) by (destruct (HT s ltac:(lia)) as (_ & B0 & _); exact B0).
  enough (H9 : (9 <= 8)%nat) by lia.
  apply (pack (φ b) u v side 9).
  - intros i Hi. destruct (HT (q i) (Rng i Hi)) as (Hin & Bq & Nq).
    destruct (Win i Hi) as [_ Wd].
    rewrite (dy_spec xs _ _ Bs' Bq) in Wd.
    apply (near_spec xs xm b _ Bq Hxm) in Nq.
    assert (Ys : (Y xs T.[s] <= Y xs T.[q i])%Z).
    { pose proof (Rng i Hi) as Ri. pose proof (Eq i Hi) as Ei. apply Hsort; lia. }
    assert (Eu : (u i * u i = (X xs (P i) - Xm) * (X xs (P i) - Xm))%Z)
      by (unfold u; destruct (side i); ring).
    unfold side in u. unfold u, v, P. fold Xm in Nq.
    destruct (in_dec eqs T.[q i] SL) as [IL|NL].
    + pose proof (HxL _ IL). split; [lia|]. split; [unfold P in Eu; unfold u, side, P in Eu; destruct (in_dec eqs T.[q i] SL); [|contradiction]; nia|].
      split; lia.
    + assert (IR : In T.[q i] SR) by (destruct Hin; [contradiction|assumption]).
      pose proof (HxR _ IR). split; [lia|]. split; [nia|]. split; lia.
  - intros i j Hi Hj Hij Hsd.
    assert (Pij : P i <> P j).
    { intros E. apply Hij. pose proof (Hinj _ _ (Rng i Hi) (Rng j Hj) E) as F.
      rewrite !Eq in F by assumption. lia. }
    assert (D : (φ b <= Dz xs (P i) (P j))%Z).
    { unfold side in Hsd.
      destruct (in_dec eqs (P i) SL) as [Ii|Ni], (in_dec eqs (P j) SL) as [Ij|Nj]; try discriminate.
      - apply HL; assumption.
      - destruct (proj1 (HT _ (Rng i Hi))) as [A|A]; [contradiction|].
        destruct (proj1 (HT _ (Rng j Hj))) as [B|B]; [contradiction|].
        apply HR; assumption. }
    unfold Dz in D.
    assert (Eu : ((u i - u j) * (u i - u j) = (X xs (P i) - X xs (P j)) * (X xs (P i) - X xs (P j)))%Z)
      by (unfold u; rewrite Hsd; destruct (side j); ring).
    assert (Ev : ((v i - v j) * (v i - v j) = (Y xs (P i) - Y xs (P j)) * (Y xs (P i) - Y xs (P j)))%Z)
      by (unfold v; ring).
    rewrite Eu, Ev. exact D.
Qed.

Definition solve_pre (xs : array (sint * sint)) (P : array int) (lo hi : int) (tgt oth : array int) : Prop :=
  ((φ lo) < (φ hi))%Z /\ ((φ hi) <= (φ (PArray.length tgt)))%Z /\
  ((φ hi) <= (φ (PArray.length oth)))%Z /\ ((φ hi) <= (φ (PArray.length P)))%Z /\
  NoDup (segZ (PArray.get P) (φ lo) (φ hi)) /\
  (forall v, In v (segZ (PArray.get P) (φ lo) (φ hi)) -> bnd xs v) /\
  sorted_seg (xs, false) P (φ lo) (φ hi).

Lemma pre_left xs P lo hi tgt oth : splits lo hi = true -> solve_pre xs P lo hi tgt oth ->
  solve_pre xs P lo (midp lo hi) oth tgt.
Proof.
  intros Hs (Hlh & Lt & Lo & LP & ND & Bd & SP).
  destruct (splits_spec lo hi Hs) as (_ & H2 & Hm).
  assert (Bm : ((φ lo) < (φ (midp lo hi)) < (φ hi))%Z).
  { rewrite Hm. pose proof (Z.div_le_lower_bound ((φ hi) - (φ lo)) 2 1 ltac:(lia) ltac:(lia)).
    pose proof (Z.div_lt ((φ hi) - (φ lo)) 2 ltac:(lia) ltac:(lia)). lia. }
  assert (ES : segZ (PArray.get P) (φ lo) (φ hi) =
               segZ (PArray.get P) (φ lo) (φ (midp lo hi)) ++
               segZ (PArray.get P) (φ (midp lo hi)) (φ hi)) by (apply segZ_app; lia).
  rewrite ES in ND.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact (NoDup_app_remove_r _ _ ND)|].
  split; [intros v Hv; apply Bd; rewrite ES; apply in_or_app; left; exact Hv|].
  apply (sorted_sub _ _ _ _ _ _ SP); lia.
Qed.

Lemma pre_right xs P lo hi tgt oth H1 o1 t1 r1 : splits lo hi = true -> solve_pre xs P lo hi tgt oth ->
  solve xs P lo (midp lo hi) oth tgt H1 = ((o1, t1), r1) ->
  solve_pre xs P (midp lo hi) hi o1 t1.
Proof.
  intros Hs Hpre E1. pose proof (pre_left xs P lo hi tgt oth Hs Hpre) as HL.
  destruct Hpre as (Hlh & Lt & Lo & LP & ND & Bd & SP).
  destruct HL as (Hlm & Lt1 & Lo1 & LP1 & ND1 & Bd1 & SP1).
  pose proof (solve_spec xs P _ lo (midp lo hi) oth tgt H1 eq_refl Hlm Lt1 Lo1 LP1 ND1 Bd1 SP1) as R1.
  rewrite E1 in R1. destruct R1 as ((L1o & L1t & _) & _). cbn [fst snd] in L1o, L1t.
  destruct (splits_spec lo hi Hs) as (_ & H2 & Hm).
  assert (Bm : ((φ lo) < (φ (midp lo hi)) < (φ hi))%Z).
  { rewrite Hm. pose proof (Z.div_le_lower_bound ((φ hi) - (φ lo)) 2 1 ltac:(lia) ltac:(lia)).
    pose proof (Z.div_lt ((φ hi) - (φ lo)) 2 ltac:(lia) ltac:(lia)). lia. }
  assert (ES : segZ (PArray.get P) (φ lo) (φ hi) =
               segZ (PArray.get P) (φ lo) (φ (midp lo hi)) ++
               segZ (PArray.get P) (φ (midp lo hi)) (φ hi)) by (apply segZ_app; lia).
  rewrite ES in ND.
  split; [lia|]. split; [rewrite L1o; lia|]. split; [rewrite L1t; lia|]. split; [lia|].
  split; [exact (NoDup_app_remove_l _ _ ND)|].
  split; [intros v Hv; apply Bd; rewrite ES; apply in_or_app; right; exact Hv|].
  apply (sorted_sub _ _ _ _ _ _ SP); lia.
Qed.

Lemma node_facts xs P lo hi tgt oth H1 o1 t1 r1 H2 o2 t2 r2 (b : int) H3 o3 e :
  splits lo hi = true -> solve_pre xs P lo hi tgt oth ->
  solve xs P lo (midp lo hi) oth tgt H1 = ((o1, t1), r1) ->
  solve xs P (midp lo hi) hi o1 t1 H2 = ((o2, t2), r2) ->
  (φ b <= φ (bd r1))%Z -> (φ b <= φ (bd r2))%Z ->
  strip_loop xs (fst xs.[P.[midp lo hi]]) b (merge (xs, true) o2 lo (midp lo hi) hi t2) hi lo lo o2 H3 = (o3, e) ->
  (φ lo <= φ e <= φ hi)%Z /\ nowin xs o3 e (φ b) lo.
Proof.
  intros Hs Hpre E1 E2 M01 M02 E3.
  pose proof (pre_left xs P lo hi tgt oth Hs Hpre) as HL.
  pose proof (pre_right xs P lo hi tgt oth H1 o1 t1 r1 Hs Hpre E1) as HR.
  destruct HL as (Hlm & Lt1 & Lo1 & LP1 & ND1 & Bd1 & SP1).
  destruct HR as (Hmh & Lt2 & Lo2 & LP2 & ND2 & Bd2 & SP2).
  pose proof (solve_spec xs P _ lo (midp lo hi) oth tgt H1 eq_refl Hlm Lt1 Lo1 LP1 ND1 Bd1 SP1) as R1.
  pose proof (solve_spec xs P _ (midp lo hi) hi o1 t1 H2 eq_refl Hmh Lt2 Lo2 LP2 ND2 Bd2 SP2) as R2.
  rewrite E1 in R1. rewrite E2 in R2.
  destruct Hpre as (Hlh & Lt & Lo & LP & ND & Bd & SP).
  pose proof (alength_bound tgt) as Bt. pose proof (to_Z_bounded lo) as Blo.
  destruct (splits_spec lo hi Hs) as (_ & H2' & Hm).
  assert (Bm : ((φ lo) < (φ (midp lo hi)) < (φ hi))%Z) by lia.
  assert (ES : segZ (PArray.get P) (φ lo) (φ hi) =
               segZ (PArray.get P) (φ lo) (φ (midp lo hi)) ++
               segZ (PArray.get P) (φ (midp lo hi)) (φ hi)) by (apply segZ_app; lia).
  destruct R1 as ((L1o & L1t & F1) & P1 & S1 & V1 & M1).
  cbn [fst snd] in L1o, L1t, F1, P1, S1, V1, M1.
  destruct R2 as ((L2o & L2t & F2) & P2 & S2 & V2 & M2).
  cbn [fst snd] in L2o, L2t, F2, P2, S2, V2, M2.
  set (mid := midp lo hi) in *.
  set (S := segZ (PArray.get P) (φ lo) (φ hi)) in *.
  set (SL := segZ (PArray.get P) (φ lo) (φ mid)) in *.
  set (SR := segZ (PArray.get P) (φ mid) (φ hi)) in *.
  assert (NDS : NoDup S) by exact ND.
  assert (E21 : forall p : int, ((φ lo) <= (φ p) < (φ mid))%Z -> o2.[p] = o1.[p])
    by (intros p Hp; apply (F2 p); lia).
  destruct (merge_spec (xs, true) o2 lo mid hi t2 ltac:(lia) ltac:(rewrite L2t, L1t; lia)
              (sorted_frame (xs, true) o1 o2 _ _ (fun p Hp => eq_sym (E21 p Hp)) S1) S2)
    as (L3 & F3 & P3 & S3).
  set (t3 := merge (xs, true) o2 lo mid hi t2) in *.
  assert (Perm3 : Permutation.Permutation (segZ (PArray.get t3) (φ lo) (φ hi)) S).
  { eapply Permutation.Permutation_trans; [exact P3|]. rewrite ES.
    apply Permutation.Permutation_app; [|exact P2].
    rewrite (segZ_frame o2 o1) by (try lia; exact E21). exact P1. }
  assert (BPm : bnd xs P.[mid]).
  { apply Bd. apply segZ_In. exists (φ mid). split; [lia|]. apply get_of_Z. }
  pose proof (strip_loop_spec xs (fst xs.[P.[mid]]) b t3 hi (φ lo) ltac:(lia) S3
                ltac:(lia) (gap hi lo) lo lo o2 H3 eq_refl
                ltac:(lia) ltac:(lia) ltac:(rewrite L2o, L1o; lia)
                ltac:(rewrite !segZ_nil by lia; reflexivity)
                ltac:(intros p q; lia) ltac:(intros q _ p; lia)) as R4.
  rewrite E3 in R4.
  destruct R4 as (L4 & F4 & Be & Fe & S4). cbn [fst snd] in L4, F4, Be, Fe, S4.
  assert (NDT : NoDup (segZ (PArray.get o3) (φ lo) (φ e))).
  { rewrite Fe. apply NoDup_filter. apply (Permutation.Permutation_NoDup (Permutation.Permutation_sym Perm3)). exact NDS. }
  split; [lia|].
  apply (strip_pack xs o3 lo e (fst xs.[P.[mid]]) b SL SR).
  - lia.
  - intros p Hp.
    assert (Ip : In o3.[p] (segZ (PArray.get o3) (φ lo) (φ e))).
    { apply segZ_In. exists (φ p). split; [lia|]. apply get_of_Z. }
    pose proof Ip as Ip'. rewrite Fe, filter_In in Ip'. destruct Ip' as [Ip1 Ip2].
    apply (Permutation.Permutation_in _ Perm3) in Ip1.
    split; [|split; [apply Bd; exact Ip1 | exact Ip2]].
    rewrite ES in Ip1. apply in_app_or in Ip1. exact Ip1.
  - intros p q Hp Hq E. apply (segZ_NoDup_inj _ _ _ NDT); [lia | lia |].
    rewrite !get_of_Z. exact E.
  - exact S4.
  - exact (proj1 BPm).
  - intros v Hv. apply segZ_In in Hv as (a & Ha & Ea). rewrite <- Ea.
    apply (SP (of_Z a) mid); rewrite ?of_Z_to_Z by (rewrite wB_val; lia); lia.
  - intros v Hv. apply segZ_In in Hv as (a & Ha & Ea). rewrite <- Ea.
    apply (SP mid (of_Z a)); rewrite ?of_Z_to_Z by (rewrite wB_val; lia); lia.
  - intros p q Hp Hq Hpq. specialize (M1 p q Hp Hq Hpq). lia.
  - intros p q Hp Hq Hpq. specialize (M2 p q Hp Hq Hpq). lia.
Qed.

(* ---- the divide and conquer ---- *)

Definition solve_fix := Eval cbv beta iota delta [solve_cost pure extract] in
  fun xs xsC P PC lo loC hi hiC tgt tgtC oth othC H HC =>
  extract (extract (extract (extract (extract (extract (solve_cost stepsCM xs xsC) P PC) lo loC) hi hiC) tgt tgtC) oth othC) H HC.

Ltac use_sih IH k B1 B2 := multimatch goal with |- context [@cost ?TT ?call] =>
    let HI := fresh "HI" in
    eassert (HI : (@cost TT call + 500 <= _)%nat)
      by (with_strategy opaque [solve_fix] (apply IH); [ assumption | unfold gap; first [exact B1 | exact B2]]);
    let C := fresh "Csolve" in
    set (C := @cost TT call) in *; clearbody C end.

Ltac outer_bound NF := match goal with |- context [@cost ?TT (extract (extract (extract (extract (extract (outer_loop_cost stepsCM ?a1 ?a2) ?a5 ?a6) ?a7 ?a8) ?a9 ?a10) ?r ?rc) ?h ?hc)] =>
    let HO := fresh "HO" in
    assert (HO : (@cost TT (extract (extract (extract (extract (extract (outer_loop_cost stepsCM a1 a2) a5 a6) a7 a8) a9 a10) r rc) h hc) <= Z.to_nat (gap a7 a9) * 2000 + 50)%nat)
      by (apply (outer_time _ _ _ _ _ _ _ _ _ _ _ _ (φ (bd r))); [apply Z.le_refl | exact (proj2 NF)]);
    abstract_bound_charge HO (@cost TT (extract (extract (extract (extract (extract (outer_loop_cost stepsCM a1 a2) a5 a6) a7 a8) a9 a10) r rc) h hc)) end.

Ltac close_solve NF EN B4 k :=
      unfold gap in *;
      let Hee := fresh "Hee" in
      match type of NF with (φ ?lo <= φ ?ee <= φ ?hi)%Z /\ _ =>
        assert (Hee : (Z.to_nat (φ ee - φ lo) <= Z.to_nat (φ hi - φ lo))%nat)
          by (destruct NF as [[NF1 NF2] _]; clear - NF1 NF2; lia);
        rewrite B4 in *;
        let N1 := fresh "N1" in let N2 := fresh "N2" in
        set (N1 := Z.to_nat (φ (lo + (hi - lo) / 2) - φ lo)) in *;
        set (N2 := Z.to_nat (φ hi - φ (lo + (hi - lo) / 2))) in *;
        subst; 
        rewrite (dist3 N1 N2 k 3000);
        clear_nonnat; lia end.

Lemma solve_time_fix xs xsC P PC (k : nat) : forall lo loC hi hiC tgt tgtC oth othC H HC,
  solve_pre xs P lo hi tgt oth -> (Z.to_nat (gap hi lo) <= 2 ^ k)%nat ->
  (cost (solve_fix xs xsC P PC lo loC hi hiC tgt tgtC oth othC H HC) + 500 <= Z.to_nat (gap hi lo) * k * 3000 + Z.to_nat (gap hi lo) * 1000)%nat.
Proof.
  induction k as [|k IH]; intros lo loC hi hiC tgt tgtC oth othC [g] HC Hpre Hk;
    remember (Z.to_nat (gap hi lo)) as N eqn:EN.
  all: unfold solve_fix at 1.
  all: csimpl solve_fix.
  all: cost_bound bdec_cost using bdec_time as HB.
  all: genb splits_cost splits_time.
  all: match goal with |- (_ <= ?rhs)%nat =>
    pose (Ksolve := (rhs - 530)%nat) end.
  all: bound_decision_continuation Ksolve Hdecision.
  all: csimpl solve_fix.
  all: with_strategy opaque [solve_fix]
    (zero_layers; genb splits_cost splits_time;
     genb set_cost set_time; genb midp_cost midp_time).
  1: exfalso; destruct (split_facts lo hi e) as (_ & A & _); unfold gap in EN; change (2 ^ 0)%nat with 1%nat in Hk; lia.
  all: try (assert (1 <= N)%nat by
    (destruct Hpre as [Hlh _]; unfold gap in EN; lia);
    unfold Ksolve in *; clear_nonnat; nia).
  pose proof Hpre as Hpre0. destruct Hpre0 as (Hlh & _).
  destruct (split_facts lo hi e) as (A1 & A2 & A3).
  unfold gap in EN. destruct (half_bounds (φ lo) (φ hi) k A2 ltac:(lia)) as (B1 & B2 & B3 & B4).
  rewrite <- A3 in B1, B2, B3, B4.
  assert (HN2 : (2 <= Z.to_nat (φ hi - φ lo))%nat) by (clear - A2; lia).
  pose proof (pre_left xs P lo hi tgt oth e Hpre) as Pre1.
  use_sih IH k B1 B2.
  known_pair_continuation
    (Z.to_nat (gap hi (lo + (hi-lo)/2)) * k * 3000 +
     Z.to_nat (gap hi (lo + (hi-lo)/2)) * 1000 + N * 2500 + 500)%nat
    Hfirst p1 p1C r1 r1C E1.
  {
  csimpl solve_fix.
  destruct p1C as [o1 o1C t1 t1C].
  csimpl solve_fix.
  with_strategy opaque [solve_fix] zero_layers.
  pose proof (pre_right xs P lo hi tgt oth _ o1 t1 r1 e Hpre E1) as Pre2.
  use_sih IH k B1 B2.
  known_pair_continuation (N * 2500 + 500)%nat
    Hsecond p2 p2C r2 r2C E2.
  {
  csimpl solve_fix.
  destruct p2C as [o2 o2C t2 t2C].
  csimpl solve_fix.
  with_strategy opaque [solve_fix] (zero_layers; genb merge_cost merge_time; genb bd_cost bd_time).
  destruct (bd r2 <? bd r1) eqn:Er; csimpl solve_fix.
   all: with_strategy opaque [solve_fix] (zero_layers; gen_bound fst_point_time; genb bd_cost bd_time; genb strip_loop_cost strip_time).
   all: (
     known_pair_continuation (N * 2000 + 100)%nat
       Hstrip o3 o3C ee eeC E3;
     [ csimpl solve_fix;
       with_strategy opaque [solve_fix] zero_layers;
       match type of E3 with
       | strip_loop _ _ ?best _ _ _ _ _ _ = _ =>
         assert (NF : (φ lo <= φ ee <= φ hi)%Z /\
           nowin xs o3 ee (φ best) lo) by
           (eapply node_facts;
            [exact e | exact Hpre | exact E1 | exact E2 |
             first [apply Z.le_refl |
               apply Z.lt_le_incl; apply ltb_spec; exact Er |
               rewrite <- Bool.not_true_iff_false, ltb_spec in Er; lia] |
             first [apply Z.le_refl |
               apply Z.lt_le_incl; apply ltb_spec; exact Er |
               rewrite <- Bool.not_true_iff_false, ltb_spec in Er; lia] |
             exact E3])
       end;
       outer_bound NF;
       assert (Hspan : (Z.to_nat (gap ee lo) <= N)%nat) by
         (clear - NF EN; unfold gap in *; rewrite EN;
          destruct NF as [[Ha Hb] _]; lia);
       unfold gap in *; rewrite <- EN in *; clear_nonnat; lia
     | csimpl solve_fix;
       with_strategy opaque [solve_fix] zero_layers;
       unfold gap in *; rewrite <- EN in *; clear_nonnat; lia
     ]).
  }
  {
    csimpl solve_fix.
    with_strategy opaque [solve_fix] zero_layers.
    clear_nonnat; lia.
  }
  }
  {
    csimpl solve_fix.
    with_strategy opaque [solve_fix] zero_layers.
    unfold Ksolve.
    unfold gap in *.
    rewrite B4 in *.
    subst N.
    clear_nonnat; nia.
  }
Qed.

(* ---- the whole program ---- *)

Lemma msort_time xs xsC lo loC hi hiC tgt tgtC oth othC H HC (k : nat) :
  (φ lo < φ hi)%Z -> (Z.to_nat (gap hi lo) <= 2 ^ k)%nat ->
  (cost (extract (extract (extract (extract (extract (msort_cost stepsCM xs xsC) lo loC) hi hiC) tgt tgtC) oth othC) H HC) + 250 <= Z.to_nat (gap hi lo) * k * 400 + Z.to_nat (gap hi lo) * 400)%nat.
Proof. intros A B. exact (msort_time_fix xs xsC k lo loC hi hiC tgt tgtC oth othC H HC A B). Qed.

Lemma solve_time xs xsC P PC lo loC hi hiC tgt tgtC oth othC H HC (k : nat) :
  solve_pre xs P lo hi tgt oth -> (Z.to_nat (gap hi lo) <= 2 ^ k)%nat ->
  (cost (extract (extract (extract (extract (extract (extract (solve_cost stepsCM xs xsC) P PC) lo loC) hi hiC) tgt tgtC) oth othC) H HC) + 500 <= Z.to_nat (gap hi lo) * k * 3000 + Z.to_nat (gap hi lo) * 1000)%nat.
Proof. intros A B. exact (solve_time_fix xs xsC P PC k lo loC hi hiC tgt tgtC oth othC H HC A B). Qed.

Lemma make_time n nC v vC :
  (cost (extract (extract (make_cost stepsCM int (int_cost stepsCM)) n nC) v vC)
    <= 1 + Z.to_nat (φ n))%nat.
Proof. apply cost_array_make_saturated_le. Qed.

Lemma top_pre (x : array (sint * sint)) P A :
  (2 <= φ (PArray.length x))%Z ->
  (forall v : int, (φ v < φ (PArray.length x))%Z -> bnd x v) ->
  msort x 0 (PArray.length x) (PArray.make (PArray.length x) 0) (PArray.make (PArray.length x) 0)
    (Zwf_well_founded 0 (gap (PArray.length x) 0)) = (P, A) ->
  solve_pre x P 0 (PArray.length x) A (PArray.make (PArray.length x) 0).
Proof.
  intros Hn Bnd EM.
  set (n := PArray.length x) in *.
  assert (Bx : (φ n <= 4194303)%Z) by exact (array_length_bound x).

  assert (Ln : PArray.length (PArray.make n (0 : int)) = n) by (apply make_length; unfold n; lia).
  pose proof (msort_spec x (gap n 0) 0 n (PArray.make n 0) (PArray.make n 0)
                (Zwf_well_founded 0 (gap n 0)) eq_refl
                ltac:(change (φ 0) with 0%Z; lia) ltac:(rewrite Ln; lia) ltac:(rewrite Ln; lia))
    as M.
  rewrite EM in M.
  destruct M as ((LP & LA & _) & PP & SPs). cbn [fst snd] in LP, LA, PP, SPs.
  change (φ 0) with 0%Z in PP, SPs.
  set (S := segZ (PArray.get P) 0 (φ n)) in *.
  assert (InS : forall v, In v S <-> ((φ v) < φ n)%Z).
  { intros v. rewrite <- (segZ_id_In (φ n) v) by lia. split; intros I.
    - apply (Permutation.Permutation_in _ PP). exact I.
    - apply (Permutation.Permutation_in _ (Permutation.Permutation_sym PP)). exact I. }
  assert (NDS : NoDup S).
  { apply (Permutation.Permutation_NoDup (Permutation.Permutation_sym PP)). unfold segZ.
    apply seg_id_NoDup; lia. }
  split; [change (φ 0) with 0%Z; lia|].
  split; [rewrite LA, Ln; lia|]. split; [rewrite Ln; lia|]. split; [rewrite LP, Ln; lia|].
  change (φ 0) with 0%Z. split; [exact NDS|]. split; [|exact SPs].
  intros v Iv. apply Bnd. apply InS. exact Iv.
Qed.

Local Opaque msort solve msort_cost solve_cost.

Lemma impl_time x xC (k : nat) : (2 <= φ (PArray.length x))%Z ->
  (forall v : int, (φ v < φ (PArray.length x))%Z -> bnd x v) ->
  (Z.to_nat (φ (PArray.length x)) <= 2 ^ k)%nat ->
  (cost (closestpair_impl_cost stepsCM x xC) <= Z.to_nat (φ (PArray.length x)) * k * 3400 + Z.to_nat (φ (PArray.length x)) * 1403 + 100)%nat.
Proof.
  intros Hn Bnd Hk. remember (Z.to_nat (φ (PArray.length x))) as M eqn:EM0.
  unfold closestpair_impl_cost. cost_simpl.
  zero_layers. genb make_cost make_time.
  match goal with |- context [@cost ?TT (extract (extract (extract (extract (extract (msort_cost stepsCM ?a1 ?a2) ?l ?lc) ?h ?hc) ?t ?tc) ?o ?oc) ?H ?HC)] =>
    let HI := fresh "HI" in
    assert (HI : (@cost TT (extract (extract (extract (extract (extract (msort_cost stepsCM a1 a2) l lc) h hc) t tc) o oc) H HC) + 250 <= Z.to_nat (gap h l) * k * 400 + Z.to_nat (gap h l) * 400)%nat)
      by (apply msort_time; [eapply Z.lt_le_trans; [|exact Hn]; reflexivity | unfold gap; change (φ 0) with 0%Z; rewrite Z.sub_0_r; rewrite EM0 in Hk; exact Hk]);
    let C := fresh "Csort" in
    set (C := @cost TT (extract (extract (extract (extract (extract (msort_cost stepsCM a1 a2) l lc) h hc) t tc) o oc) H HC)) in *;
    clearbody C end.
  known_pair_continuation (M * k * 3000 + M * 1000 + M + 100)%nat
    Hpostsort P PC A AC EM.
  {
  cost_simpl. zero_layers.
  genb make_cost make_time.
  pose proof (top_pre x P A Hn Bnd EM) as Pre.
  match goal with |- context [@cost ?TT (extract (extract (extract (extract (extract (extract (solve_cost stepsCM ?a1 ?a2) ?a5 ?a6) ?l ?lc) ?h ?hc) ?t ?tc) ?o ?oc) ?H ?HC)] =>
    let HI := fresh "HI" in
    assert (HI : (@cost TT (extract (extract (extract (extract (extract (extract (solve_cost stepsCM a1 a2) a5 a6) l lc) h hc) t tc) o oc) H HC) + 500 <= Z.to_nat (gap h l) * k * 3000 + Z.to_nat (gap h l) * 1000)%nat)
      by (apply solve_time; [exact Pre | unfold gap; change (φ 0) with 0%Z; rewrite Z.sub_0_r; rewrite EM0 in Hk; exact Hk]);
    let C := fresh "Csolve" in
    set (C := @cost TT (extract (extract (extract (extract (extract (extract (solve_cost stepsCM a1 a2) a5 a6) l lc) h hc) t tc) o oc) H HC)) in *;
    clearbody C end.
  known_pair_continuation 10%nat Hpostsolve p pC r rC ES.
  {
  cost_simpl. zero_layers.
  destruct rC. unfold fst_cost. cost_simpl. lia.
  }
  {
    cost_simpl. zero_layers. genb make_cost make_time.
    unfold gap in *; change (φ 0) with 0%Z in *.
    rewrite ?Z.sub_0_r in *.
    unfold Uint63.to_nat in *.
    cbv delta [sint uint] in *.
    try rewrite <- EM0 in *.
    assert (Halloc : (Ccall <= 1 + M)%nat).
    { rewrite EM0; exact Hc. }
    assert (Hsolve : (Csolve + 500 <= M * k * 3000 + M * 1000)%nat).
    { rewrite EM0; exact HI0. }
    clear -Halloc Hsolve Hpostsolve; lia.
  }
  }
  {
    cost_simpl. zero_layers. genb make_cost make_time.
    unfold gap in *; change (φ 0) with 0%Z in *.
    rewrite ?Z.sub_0_r in *.
    unfold Uint63.to_nat in *.
    cbv delta [sint uint] in *.
    try rewrite <- EM0 in *.
    assert (Halloc : (Ccall <= 1 + M)%nat).
    { rewrite EM0; exact Hc. }
    assert (Hsort : (Csort + 250 <= M * k * 400 + M * 400)%nat).
    { rewrite EM0; exact HI. }
    clear -Halloc Hsort Hpostsort; lia.
  }
Qed.

Theorem closestpair_time : exists c1 c2 : nat,
  forall (points : list (Q * Q)) (x : array (sint * sint)),
    valid_input points -> repr x points ->
    closestpair_time_spec c1 c2 (size x) (cost1 closestpair_cost x).
Proof.
  exists 5000%nat, 1000%nat. intros points x Hv Hx.
  unfold closestpair_time_spec.
  remember (5000 * ((size x + 1) * (Nat.log2 (size x) + 1)) + 1000)%nat as RHS eqn:ER.

  destruct (point_bounds points Hv) as [Hxb Hyb].
  destruct Hv as [Hn Hpoints]. unfold len in Hn.
  pose proof (repr_len x points Hx) as Lx.
  assert (Bnd : forall v : int, ((φ v) < φ (PArray.length x))%Z -> bnd x v).
  { intros v Hv'. pose proof (to_Z_bounded v) as Bv.
    assert (Ev : of_Z (Z.of_nat (Z.to_nat (φ v))) = v)
      by (rewrite Z2Nat.id by lia; apply of_to_Z).
    destruct (repr_cell x points Hx (Z.to_nat (φ v)) ltac:(lia)) as [CX CY].
    rewrite Ev in CX, CY. split; unfold X, Y.
    - apply (coord_bound _ _ CX). apply (proj1 (Forall_nth _ _) Hxb). rewrite length_map. lia.
    - apply (coord_bound _ _ CY). apply (proj1 (Forall_nth _ _) Hyb). rewrite length_map. lia. }
  assert (Hn' : (2 <= φ (PArray.length x))%Z) by lia.
  remember (Z.to_nat (φ (PArray.length x))) as M eqn:EM.
  assert (Hs : size x = M) by (rewrite EM; reflexivity).
  rewrite Hs in ER.
  set (k := (Nat.log2 M + 1)%nat).
  assert (Hk : (M <= 2 ^ k)%nat).
  { unfold k. rewrite Nat.add_1_r. assert (0 < M)%nat by lia.
    pose proof (Nat.log2_spec M H) as [_ L]. lia. }
  unfold cost1, closestpair_cost. cost_simpl.
  zero_layers.
  pose proof (impl_time x (witness x) k Hn' Bnd ltac:(rewrite <- EM; exact Hk)) as HT.
  rewrite <- EM in HT.
  match goal with |- (?a <= _)%nat => assert (E : a = cost (closestpair_impl_cost stepsCM x (witness x))) by reflexivity end.
  rewrite E. eapply Nat.le_trans; [exact HT|].
  subst RHS. fold k.
  assert (1 <= k)%nat by (unfold k; lia).
  assert (M <= M * k)%nat by nia.
  replace ((M + 1) * k)%nat with (M * k + k)%nat by ring.
  clear_nonnat. lia.
Qed.
