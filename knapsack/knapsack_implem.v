(* Implementation of knapsack (knapsack.spec): the textbook 0/1 knapsack
   dynamic program with a rolling value row and one flat decision table.

   Code.  [knapsack C values weights] (n items, C1 = C + 1):
   - [row] : array int of C1 cells, initially 0 ; [dec] : array bool of
     n * C1 cells, initially false ;
   - for i = 0 .. n-1 ([items_loop]), for c = C down to w_i ([item_loop],
     driven by k = c + 1 while w_i < k): if row[c - w_i] + v_i > row[c]
     then row[c] := row[c - w_i] + v_i and dec[i * C1 + c] := true.  The
     descending scan keeps row[c - w_i] at its value for the first i items;
   - the answer value is row[C] ;
   - [walk] goes back from (i, c) = (n, C): for i = n-1 down to 0, when
     dec[i * C1 + c] holds, i is written at the next free cell of an
     [array int] of n cells and c -= w_i ; the k cells written are then
     copied into an array of exactly k cells ([copy_loop]).
   All arrays are threaded linearly; everything is Uint63 [int].

   Termination: every loop recurses structurally on an erased
   [Acc (Zwf 0) measure] proof (the shape of template/polymul1).

   Proof.  The math side ([Math] section) defines the DP [best i c] (best
   value with the first i items and capacity c), the decision [take i c]
   and the reconstruction [recon i c]; [recon] is a selection that fits,
   its value is [best], and [best] is optimal ([best_opt], by removing the
   last item from any selection).  The machine side ([Proofs] section)
   proves one invariant lemma per loop. *)

From Knapsack.spec Require Import Prelude.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
From Stdlib Require Import ZArith NArith List Uint63 PArray ZifyUint63 Lia Zwf Bool.
Import ListNotations.

Open Scope uint63_scope.
Open Scope array_scope.

Unset Lia Cache.

Ltac sia := zify; Z.to_euclidean_division_equations; lia.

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

Lemma aget_make : forall (n i : int) (b : int), (PArray.make n b).[i] = b.
Proof. intros n i b. exact (get_make int b n i). Qed.

Lemma blength_set : forall (t : array bool) (i : int) (b : bool),
  PArray.length t.[i <- b] = PArray.length t.
Proof. intros t i b. exact (length_set bool t i b). Qed.

Lemma bget_set_same : forall (t : array bool) (i : int) (b : bool),
  (i <? PArray.length t) = true -> t.[i <- b].[i] = b.
Proof. intros t i b H. exact (get_set_same bool t i b H). Qed.

Lemma bget_set_other : forall (t : array bool) (i j : int) (b : bool),
  i <> j -> t.[i <- b].[j] = t.[j].
Proof. intros t i j b H. exact (get_set_other bool t i j b H). Qed.

Lemma blength_make : forall (n : int) (b : bool),
  PArray.length (PArray.make n b)
  = if n <=? PArray.max_length then n else PArray.max_length.
Proof. intros n b. exact (length_make bool n b). Qed.

Lemma bget_make : forall (n i : int) (b : bool), (PArray.make n b).[i] = b.
Proof. intros n i b. exact (get_make bool b n i). Qed.

(* ------------------------------------------------------------------ *)
(* The termination device                                              *)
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

Lemma down_step : forall w k : int,
  (w <? k) = true -> Zwf 0 (φ (k - 1)) (φ k).
Proof.
  intros w k H. rewrite ltb_spec in H.
  pose proof (to_Z_bounded w).
  assert (H1 : (φ (k - 1)) = ((φ k) - 1)%Z) by sia.
  unfold Zwf. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The program                                                         *)
(* ------------------------------------------------------------------ *)

(* Item (v, w), row base [base] of the decision table: capacities
   c = k-1, k-2, ..., w (descending). *)
Fixpoint item_loop (v w base k : int) (row : array int) (dec : array bool)
    (H : Acc (Zwf 0) (φ k)) {struct H} : array int * array bool :=
  match bdec (w <? k) with
  | left Hk =>
      let c := k - 1 in
      let cand := row.[c - w] + v in
      if row.[c] <? cand
      then item_loop v w base c row.[c <- cand] dec.[base + c <- true]
             (Acc_inv H (down_step w k Hk))
      else item_loop v w base c row dec (Acc_inv H (down_step w k Hk))
  | right _ => (row, dec)
  end.

Lemma item_loop_eq : forall v w base k row dec H,
  item_loop v w base k row dec H =
  match bdec (w <? k) with
  | left Hk =>
      let c := k - 1 in
      let cand := row.[c - w] + v in
      if row.[c] <? cand
      then item_loop v w base c row.[c <- cand] dec.[base + c <- true]
             (Acc_inv H (down_step w k Hk))
      else item_loop v w base c row dec (Acc_inv H (down_step w k Hk))
  | right _ => (row, dec)
  end.
Proof. intros. destruct H. reflexivity. Qed.

(* Items i, i+1, ..., n-1. *)
Fixpoint items_loop (xv : array (uint * uint)) (n C1 i : int) (row : array int)
    (dec : array bool) (H : Acc (Zwf 0) (gap n i)) {struct H}
    : array int * array bool :=
  match bdec (i <? n) with
  | left Hi =>
      let item := xv.[i] in
      let rd := item_loop (fst item) (snd item) (i * C1) C1 row dec
                  (Zwf_well_founded 0 (φ C1)) in
      items_loop xv n C1 (i + 1) (fst rd) (snd rd)
        (Acc_inv H (dec_step n i Hi))
  | right _ => (row, dec)
  end.

Lemma items_loop_eq : forall xv n C1 i row dec H,
  items_loop xv n C1 i row dec H =
  match bdec (i <? n) with
  | left Hi =>
      let item := xv.[i] in
      let rd := item_loop (fst item) (snd item) (i * C1) C1 row dec
                  (Zwf_well_founded 0 (φ C1)) in
      items_loop xv n C1 (i + 1) (fst rd) (snd rd)
        (Acc_inv H (dec_step n i Hi))
  | right _ => (row, dec)
  end.
Proof. intros. destruct H. reflexivity. Qed.

(* The walk back: items i-1, ..., 0 at remaining capacity c; k cells of
   out are written. *)
Fixpoint walk (xv : array (uint * uint)) (dec : array bool) (C1 i c k : int)
    (out : array int) (H : Acc (Zwf 0) (φ i)) {struct H} : int * array int :=
  match bdec (0 <? i) with
  | left Hi =>
      let j := i - 1 in
      if dec.[j * C1 + c]
      then walk xv dec C1 j (c - (snd xv.[j])) (k + 1) out.[k <- j]
             (Acc_inv H (down_step 0 i Hi))
      else walk xv dec C1 j c k out (Acc_inv H (down_step 0 i Hi))
  | right _ => (k, out)
  end.

Lemma walk_eq : forall xv dec C1 i c k out H,
  walk xv dec C1 i c k out H =
  match bdec (0 <? i) with
  | left Hi =>
      let j := i - 1 in
      if dec.[j * C1 + c]
      then walk xv dec C1 j (c - (snd xv.[j])) (k + 1) out.[k <- j]
             (Acc_inv H (down_step 0 i Hi))
      else walk xv dec C1 j c k out (Acc_inv H (down_step 0 i Hi))
  | right _ => (k, out)
  end.
Proof. intros. destruct H. reflexivity. Qed.

(* dst[j .. m-1] := src[j .. m-1]. *)
Fixpoint copy_loop (src dst : array int) (m j : int)
    (H : Acc (Zwf 0) (gap m j)) {struct H} : array int :=
  match bdec (j <? m) with
  | left Hj => copy_loop src dst.[j <- src.[j]] m (j + 1)
                 (Acc_inv H (dec_step m j Hj))
  | right _ => dst
  end.

Lemma copy_loop_eq : forall src dst m j H,
  copy_loop src dst m j H =
  match bdec (j <? m) with
  | left Hj => copy_loop src dst.[j <- src.[j]] m (j + 1)
                 (Acc_inv H (dec_step m j Hj))
  | right _ => dst
  end.
Proof. intros. destruct H. reflexivity. Qed.

Definition knapsack_impl (Cw : int) (xv : array (uint * uint)) : int * array int :=
  let n := PArray.length xv in
  let C1 := Cw + 1 in
  let rd := items_loop xv n C1 0 (PArray.make C1 0)
              (PArray.make (n * C1) false) (Zwf_well_founded 0 (gap n 0)) in
  let bestv := (fst rd).[Cw] in
  let ko := walk xv (snd rd) C1 n Cw 0 (PArray.make n 0)
              (Zwf_well_founded 0 (φ n)) in
  let k := fst ko in
  (bestv, copy_loop (snd ko) (PArray.make k 0) k 0
            (Zwf_well_founded 0 (gap k 0))).

(* ------------------------------------------------------------------ *)
(* Math side: the dynamic program on lists                             *)
(* ------------------------------------------------------------------ *)

(** The entry at zero-based index [k] in [l], or zero beyond the end. *)
Local Definition get_list_N (l : list N) (k : N) : N :=
  nth (N.to_nat k) l 0%N.

(** The sum of the entries of [amounts] selected by the indices in [items]. *)
Local Fixpoint total (amounts : list N) (items : list N) : N :=
  match items with
  | [] => 0%N
  | item :: rest => (get_list_N amounts item + total amounts rest)%N
  end.

Lemma selected_total_map field items chosen :
  field (0%N, 0%N) = 0%N -> selected_total field items chosen = total (map field items) chosen.
Proof.
  intro H. induction chosen as [|j rest IH]; [reflexivity|].
  cbn [selected_total total]. rewrite <- IH. unfold get_list_N.
  replace (nth (N.to_nat j) (map field items) 0%N) with
    (field (nth (N.to_nat j) items (0%N, 0%N))).
  - reflexivity.
  - pose proof (map_nth field items (0%N, 0%N) (N.to_nat j)) as E.
    rewrite H in E. symmetry. exact E.
Qed.

Section Math.
Open Scope N_scope.
Variables (vs ws : list N).

Definition V (j : nat) : N := get_list_N vs (N.of_nat j).
Definition W (j : nat) : N := get_list_N ws (N.of_nat j).

(* best value with items 0 .. i-1 and capacity c *)
Fixpoint best (i : nat) (c : N) : N :=
  match i with
  | O => 0
  | S j => if (W j <=? c) && (best j c <? best j (c - W j) + V j)
           then best j (c - W j) + V j else best j c
  end.

(* item j is taken at capacity c *)
Definition take (j : nat) (c : N) : bool :=
  (W j <=? c) && (best j c <? best j (c - W j) + V j).

Lemma best_S : forall j c,
  best (S j) c = if take j c then best j (c - W j) + V j else best j c.
Proof. reflexivity. Qed.

Fixpoint recon (i : nat) (c : N) : list N :=
  match i with
  | O => []
  | S j => if take j c then N.of_nat j :: recon j (c - W j) else recon j c
  end.

Lemma recon_S : forall j c,
  recon (S j) c = if take j c then N.of_nat j :: recon j (c - W j) else recon j c.
Proof. reflexivity. Qed.

Lemma take_true : forall j c, take j c = true ->
  W j <= c /\ best j c < best j (c - W j) + V j.
Proof.
  intros j c H. unfold take in H. rewrite andb_true_iff, N.leb_le, N.ltb_lt in H.
  exact H.
Qed.

Lemma take_false : forall j c, take j c = false -> W j <= c ->
  best j (c - W j) + V j <= best j c.
Proof.
  intros j c H Hw. unfold take in H. apply N.leb_le in Hw. rewrite Hw in H.
  simpl in H. apply N.ltb_ge in H. exact H.
Qed.

Lemma take_small : forall j c, c < W j -> take j c = false.
Proof.
  intros j c H. unfold take.
  replace (W j <=? c) with false by (symmetry; apply N.leb_gt; exact H).
  reflexivity.
Qed.

Lemma best_mono : forall j c, best j c <= best (S j) c.
Proof.
  intros j c. rewrite best_S. destruct (take j c) eqn:E; [|lia].
  apply take_true in E. lia.
Qed.

Lemma best_bound : (forall j, V j <= 10000) ->
  forall i c, best i c <= 10000 * N.of_nat i.
Proof.
  intros HV. induction i as [|j IH]; intros c; [simpl; lia|].
  rewrite best_S. destruct (take j c).
  - pose proof (IH (c - W j)). pose proof (HV j). lia.
  - pose proof (IH c). lia.
Qed.

Lemma recon_bound : forall i c, Forall (fun x => x < N.of_nat i) (recon i c).
Proof.
  induction i as [|j IH]; intros c; [constructor|]. rewrite recon_S.
  destruct (take j c).
  - constructor; [lia|]. eapply Forall_impl; [|apply IH]. intros x Hx; cbv beta in *; lia.
  - eapply Forall_impl; [|apply IH]. intros x Hx; cbv beta in *; lia.
Qed.

Lemma recon_nodup : forall i c, NoDup (recon i c).
Proof.
  induction i as [|j IH]; intros c; [constructor|]. rewrite recon_S.
  destruct (take j c); [|apply IH].
  constructor; [|apply IH]. intro Hin.
  pose proof (recon_bound j (c - W j)) as Hb. rewrite Forall_forall in Hb.
  apply Hb in Hin. lia.
Qed.

Lemma recon_weight : forall i c, total ws (recon i c) <= c.
Proof.
  induction i as [|j IH]; intros c; [simpl; lia|]. rewrite recon_S.
  destruct (take j c) eqn:E; [|apply IH].
  apply take_true in E. cbn [total]. fold (W j).
  pose proof (IH (c - W j)). lia.
Qed.

Lemma recon_value : forall i c, total vs (recon i c) = best i c.
Proof.
  induction i as [|j IH]; intros c; [reflexivity|]. rewrite recon_S, best_S.
  destruct (take j c); [|apply IH].
  cbn [total]. fold (V j). rewrite IH. lia.
Qed.

Lemma recon_length : forall i c, (List.length (recon i c) <= i)%nat.
Proof.
  induction i as [|j IH]; intros c; [simpl; lia|]. rewrite recon_S.
  destruct (take j c); simpl; [specialize (IH (c - W j)) | specialize (IH c)]; lia.
Qed.

Lemma total_remove : forall a l x, NoDup l -> In x l ->
  total a l = get_list_N a x + total a (remove N.eq_dec x l).
Proof.
  intros a l. induction l as [|y l IH]; intros x Hnd Hin; [destruct Hin|].
  inversion Hnd as [|? ? Hy Hl]; subst. cbn [remove].
  destruct (N.eq_dec x y) as [E|E].
  - subst. rewrite notin_remove by exact Hy. reflexivity.
  - destruct Hin as [Hin|Hin]; [congruence|]. cbn [total].
    rewrite (IH x Hl Hin). lia.
Qed.

Lemma nodup_remove : forall x l, NoDup l -> NoDup (remove N.eq_dec x l).
Proof.
  intros x l. induction l as [|y l IH]; intros Hnd; [constructor|].
  inversion Hnd as [|? ? Hy Hl]; subst. cbn [remove].
  destruct (N.eq_dec x y); [auto|].
  constructor; [|auto]. intro Hin. apply in_remove in Hin. tauto.
Qed.

Lemma best_opt : forall i l c, NoDup l -> Forall (fun x => x < N.of_nat i) l ->
  total ws l <= c -> total vs l <= best i c.
Proof.
  induction i as [|j IH]; intros l c Hnd Hb Hw.
  - destruct l as [|x l]; [simpl; lia|]. inversion Hb; subst. lia.
  - destruct (in_dec N.eq_dec (N.of_nat j) l) as [Hin|Hnin].
    + pose proof (total_remove ws l _ Hnd Hin) as Ew.
      pose proof (total_remove vs l _ Hnd Hin) as Ev.
      fold (W j) in Ew. fold (V j) in Ev.
      assert (Hl' : Forall (fun x => x < N.of_nat j) (remove N.eq_dec (N.of_nat j) l)).
      { rewrite Forall_forall in *. intros x Hx. apply in_remove in Hx.
        destruct Hx as [Hx Hne]. apply Hb in Hx. lia. }
      pose proof (IH _ (c - W j) (nodup_remove _ _ Hnd) Hl' ltac:(lia)) as H1.
      rewrite best_S. destruct (take j c) eqn:E; [lia|].
      pose proof (take_false j c E ltac:(lia)). lia.
    + assert (Hl : Forall (fun x => x < N.of_nat j) l).
      { rewrite Forall_forall in *. intros x Hx.
        assert (x <> N.of_nat j) by (intro; subst; tauto). apply Hb in Hx. lia. }
      pose proof (IH l c Hnd Hl Hw). pose proof (best_mono j c). lia.
Qed.

(* The expected decision table while item ni is processed down to
   capacity kz: rows < ni done, row ni done on capacities >= kz. *)
Definition dexp (ni : nat) (kz : N) (i' : nat) (c : N) : bool :=
  if (i' <? ni)%nat then take i' c
  else if (i' =? ni)%nat && (kz <=? c) then take ni c else false.

Lemma dexp_init : forall kz i' c, c < kz -> dexp 0 kz i' c = false.
Proof.
  intros kz i' c H. unfold dexp. destruct (Nat.ltb_spec i' 0); [lia|].
  replace (kz <=? c) with false by (symmetry; apply N.leb_gt; exact H).
  rewrite andb_false_r. reflexivity.
Qed.

Lemma dexp_other : forall ni kz i' c, 0 < kz ->
  ~ (i' = ni /\ c = kz - 1) -> dexp ni (kz - 1) i' c = dexp ni kz i' c.
Proof.
  intros ni kz i' c Hk Hn. unfold dexp.
  destruct (Nat.ltb_spec i' ni); [reflexivity|].
  destruct (Nat.eqb_spec i' ni); simpl; [|reflexivity].
  destruct (N.leb_spec (kz - 1) c), (N.leb_spec kz c); try reflexivity; lia.
Qed.

Lemma dexp_here : forall ni kz, dexp ni kz ni kz = take ni kz.
Proof.
  intros ni kz. unfold dexp. rewrite Nat.ltb_irrefl, Nat.eqb_refl, N.leb_refl.
  reflexivity.
Qed.

Lemma dexp_here_old : forall ni kz, 0 < kz -> dexp ni kz ni (kz - 1) = false.
Proof.
  intros ni kz H. unfold dexp. rewrite Nat.ltb_irrefl, Nat.eqb_refl.
  replace (kz <=? kz - 1) with false by (symmetry; apply N.leb_gt; lia).
  reflexivity.
Qed.

Lemma dexp_end : forall ni kz C1 i' c, c < C1 ->
  (c < kz -> take ni c = false) -> dexp ni kz i' c = dexp (S ni) C1 i' c.
Proof.
  intros ni kz C1 i' c HC Ht. unfold dexp.
  destruct (Nat.ltb_spec i' ni), (Nat.ltb_spec i' (S ni)); try reflexivity; try lia.
  - assert (i' = ni) by lia. subst. rewrite Nat.eqb_refl. simpl.
    destruct (N.leb_spec kz c); [reflexivity|]. symmetry. apply Ht. lia.
  - destruct (Nat.eqb_spec i' ni); [lia|].
    replace (C1 <=? c) with false by (symmetry; apply N.leb_gt; lia).
    rewrite andb_false_r. reflexivity.
Qed.

End Math.

(* ------------------------------------------------------------------ *)
(* Index arithmetic of the flat table                                  *)
(* ------------------------------------------------------------------ *)

Lemma idx_spec : forall iw c C1 : int,
  ((φ iw) * (φ C1) + (φ c) < wB)%Z -> (φ (iw * C1 + c)) = ((φ iw) * (φ C1) + (φ c))%Z.
Proof.
  intros iw c C1 H.
  pose proof (to_Z_bounded iw). pose proof (to_Z_bounded C1). pose proof (to_Z_bounded c).
  rewrite add_spec, mul_spec.
  rewrite (Z.mod_small ((φ iw) * (φ C1))) by nia.
  apply Z.mod_small. lia.
Qed.

Lemma idx_inj : forall a a' c c' m : Z,
  (0 <= c < m -> 0 <= c' < m -> 0 <= a -> 0 <= a' ->
   a * m + c = a' * m + c' -> a = a' /\ c = c')%Z.
Proof.
  intros a a' c c' m Hc Hc' Ha Ha' E.
  assert (a = a').
  { destruct (Z.lt_trichotomy a a') as [H|[H|H]]; [exfalso; nia | exact H | exfalso; nia]. }
  subst. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Machine side                                                        *)
(* ------------------------------------------------------------------ *)

Section Proofs.
Variables (C : N) (items : list (N * N)) (Cw : int) (xv : array (uint * uint)).
Let values := map fst items.
Let weights := map snd items.
Hypothesis Hvi : valid_input C items.
Hypothesis HC : @repr uint N _ Cw C.
Hypothesis Hitems : repr xv items.

Local Notation nN := (List.length values).
Local Notation LEN := (PArray.length xv).
Local Notation C1 := (Cw + 1)%uint63.
Local Notation B := (best values weights).

Lemma Cz_val : (φ Cw) = Z.of_N C.
Proof. unfold repr, repr_uint in HC. pose proof (to_Z_bounded Cw). lia. Qed.

Lemma C_bounds : (1 <= Z.of_N C <= 2000)%Z.
Proof. destruct Hvi as [H _ _]. lia. Qed.

Lemma nN_bounds : (1 <= Z.of_nat nN <= 2000)%Z.
Proof. destruct Hvi as [_ H _]. unfold len in H. unfold values. rewrite length_map. lia. Qed.

Lemma nW : List.length weights = nN.
Proof. unfold values, weights. now rewrite !length_map. Qed.

Lemma LEN_val : (φ LEN) = Z.of_nat nN.
Proof. unfold values; rewrite length_map; symmetry; exact (proj1 Hitems). Qed.

Lemma C1_val : (φ C1) = ((φ Cw) + 1)%Z.
Proof. pose proof Cz_val. pose proof C_bounds. sia. Qed.

Lemma LC_val : (φ (LEN * C1)) = (Z.of_nat nN * ((φ Cw) + 1))%Z.
Proof.
  pose proof Cz_val. pose proof C_bounds. pose proof nN_bounds.
  pose proof LEN_val. pose proof C1_val.
  rewrite mul_spec. rewrite H2, H3. apply Z.mod_small. rewrite wB_val. nia.
Qed.

Lemma V_le : forall j, (V values j <= 10000)%N.
Proof.
  intros j. destruct Hvi as [_ _ HV]. unfold V, get_list_N, values.
  rewrite (map_nth fst items (0%N, 0%N)).
  destruct (nth_in_or_default (N.to_nat (N.of_nat j)) items (0%N, 0%N)) as [Hin|E].
  - rewrite Forall_forall in HV. specialize (HV _ Hin).
    destruct (nth (N.to_nat (N.of_nat j)) items (0%N, 0%N)). cbn in *. lia.
  - rewrite E. cbn. lia.
Qed.

Lemma best_le : forall i c, (i <= nN)%nat -> (Z.of_N (B i c) <= 20000000)%Z.
Proof.
  intros i c Hi. pose proof (best_bound values weights V_le i c). pose proof nN_bounds. lia.
Qed.

Lemma item_field (xa : array (uint * uint)) (ops : list (N * N))
    (p : uint * uint -> uint) (f : N * N -> N) :
  repr xa ops -> (forall c r, repr c r -> repr (p c) (f r)) ->
  forall k : int, (φ k < Z.of_nat (List.length ops))%Z ->
  φ (p xa.[k]) = Z.of_N (nth (Z.to_nat (φ k)) (map f ops) 0%N).
Proof.
  intros [_ H] F k K.
  pose proof (to_Z_bounded k) as B.
  assert (K' : (Z.to_nat (φ k) < List.length ops)%nat) by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; exact K).
  destruct (H _ K') as (r & E & R).
  rewrite Z2Nat.id, of_to_Z in R by lia.
  pose proof (eq_trans (nth_error_map f _ ops) (f_equal (option_map f) E)) as G.
  pose proof (F _ _ R) as V. unfold repr, repr_uint in V.
  rewrite (nth_error_nth _ _ 0%N G), <- V, Z2N.id by apply to_Z_bounded.
  reflexivity.
Qed.

Lemma get_v : forall iw : int, ((φ iw) < Z.of_nat nN)%Z ->
  φ (fst xv.[iw]) = Z.of_N (V values (Z.to_nat (φ iw))).
Proof.
  intros iw Hi. unfold V, get_list_N, values. rewrite Nat2N.id.
  unfold values in Hi. rewrite length_map in Hi.
  exact (item_field xv items fst fst Hitems (fun _ _ H => proj1 H) iw Hi).
Qed.

Lemma get_w : forall iw : int, ((φ iw) < Z.of_nat nN)%Z ->
  φ (snd xv.[iw]) = Z.of_N (W weights (Z.to_nat (φ iw))).
Proof.
  intros iw Hi. unfold W, get_list_N, weights. rewrite Nat2N.id.
  unfold values in Hi. rewrite length_map in Hi.
  exact (item_field xv items snd snd Hitems (fun _ _ H => proj2 H) iw Hi).
Qed.

Lemma idx_val : forall iw c : int, ((φ iw) < Z.of_nat nN)%Z -> ((φ c) <= (φ Cw))%Z ->
  (φ (iw * C1 + c)) = ((φ iw) * ((φ Cw) + 1) + (φ c))%Z /\
  ((φ iw) * ((φ Cw) + 1) + (φ c) < Z.of_nat nN * ((φ Cw) + 1))%Z.
Proof.
  intros iw c Hi Hc. pose proof Cz_val. pose proof C_bounds. pose proof nN_bounds.
  pose proof (to_Z_bounded iw). pose proof (to_Z_bounded c). pose proof C1_val.
  split; [|nia].
  rewrite idx_spec; rewrite H4; [reflexivity|]. rewrite wB_val. nia.
Qed.

Lemma idx_neq : forall iw c iw' c' : int,
  ((φ iw) < Z.of_nat nN)%Z -> ((φ c) <= (φ Cw))%Z ->
  ((φ iw') < Z.of_nat nN)%Z -> ((φ c') <= (φ Cw))%Z ->
  ~ ((φ iw) = (φ iw') /\ (φ c) = (φ c'))%Z -> iw * C1 + c <> iw' * C1 + c'.
Proof.
  intros iw c iw' c' H1 H2 H3 H4 Hn E. apply Hn.
  apply (f_equal to_Z) in E.
  destruct (idx_val iw c H1 H2) as [E1 _]. destruct (idx_val iw' c' H3 H4) as [E2 _].
  rewrite E1, E2 in E.
  pose proof (to_Z_bounded iw). pose proof (to_Z_bounded c).
  pose proof (to_Z_bounded iw'). pose proof (to_Z_bounded c').
  apply (idx_inj _ _ _ _ ((φ Cw) + 1)); lia.
Qed.

Lemma idx_in : forall iw c : int, ((φ iw) < Z.of_nat nN)%Z -> ((φ c) <= (φ Cw))%Z ->
  (iw * C1 + c <? LEN * C1) = true.
Proof.
  intros iw c H1 H2. rewrite ltb_spec, LC_val.
  destruct (idx_val iw c H1 H2) as [E1 E2]. lia.
Qed.

Definition row_inv (row : array int) (ni : nat) : Prop :=
  forall c : int, ((φ c) <= (φ Cw))%Z -> (φ (row.[c])) = Z.of_N (B ni (Z.to_N (φ c))).

Definition dec_inv (dec : array bool) (ni : nat) (kz : N) : Prop :=
  forall iw c : int, ((φ iw) < Z.of_nat nN)%Z -> ((φ c) <= (φ Cw))%Z ->
  dec.[iw * C1 + c] = dexp values weights ni kz (Z.to_nat (φ iw)) (Z.to_N (φ c)).

(* The inner loop: item iw, capacities k-1 down to w. *)
Lemma item_loop_spec : forall iw : int, ((φ iw) < Z.of_nat nN)%Z ->
  forall (row' : array int) (dec' : array bool) z (k : int) (row : array int)
         (dec : array bool) (H : Acc (Zwf 0) (φ k)),
  item_loop (fst xv.[iw]) (snd xv.[iw]) (iw * C1) k row dec H = (row', dec') ->
  (φ k) = z -> ((φ k) <= (φ Cw) + 1)%Z ->
  PArray.length row = C1 -> PArray.length dec = LEN * C1 ->
  (forall c : int, ((φ c) < (φ k))%Z ->
     (φ (row.[c])) = Z.of_N (B (Z.to_nat (φ iw)) (Z.to_N (φ c)))) ->
  (forall c : int, ((φ k) <= (φ c) <= (φ Cw))%Z ->
     (φ (row.[c])) = Z.of_N (B (S (Z.to_nat (φ iw))) (Z.to_N (φ c)))) ->
  dec_inv dec (Z.to_nat (φ iw)) (Z.to_N (φ k)) ->
  PArray.length row' = C1 /\ PArray.length dec' = LEN * C1 /\
  row_inv row' (S (Z.to_nat (φ iw))) /\
  dec_inv dec' (S (Z.to_nat (φ iw))) (Z.to_N ((φ Cw) + 1)).
Proof.
  intros iw Hiw row' dec' z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros k row dec H Heq Hz Hk Hrl Hdl Hlo Hhi Hdec. subst z.
  pose proof Cz_val as HCz. pose proof C_bounds as HCb. pose proof nN_bounds as Hnb.
  pose proof C1_val as HC1.
  pose proof (get_v iw Hiw) as Hv. pose proof (get_w iw Hiw) as Hw.
  pose proof (V_le (Z.to_nat (φ iw))) as HVle.
  pose proof (to_Z_bounded k) as Bk. pose proof (to_Z_bounded iw) as Biw.
  rewrite item_loop_eq in Heq.
  destruct (bdec ((snd xv.[iw]) <? k)) as [Hk'|Hk'].
  - cbv beta iota zeta in Heq.
    pose proof Hk' as Hlt. rewrite ltb_spec in Hlt.
    pose proof (to_Z_bounded ((snd xv.[iw]))) as Bw.
    assert (Ec : (φ (k - 1)) = ((φ k) - 1)%Z) by sia.
    assert (Ecw : (φ (k - 1 - (snd xv.[iw]))) = ((φ k) - 1 - (φ ((snd xv.[iw]))))%Z) by sia.
    assert (EkN : Z.to_N (φ (k - 1)) = (Z.to_N (φ k) - 1)%N) by lia.
    pose proof (Hlo (k - 1 - (snd xv.[iw])) ltac:(lia)) as Hr1.
    pose proof (Hlo (k - 1) ltac:(lia)) as Hr2.
    assert (EN : Z.to_N (φ (k - 1 - (snd xv.[iw])))
                 = (Z.to_N (φ (k - 1)) - W weights (Z.to_nat (φ iw)))%N) by lia.
    rewrite EN in Hr1.
    pose proof (best_le (Z.to_nat (φ iw))
                  (Z.to_N (φ (k - 1)) - W weights (Z.to_nat (φ iw))) ltac:(lia)) as Hb1.
    assert (Hcand : (φ (row.[k - 1 - (snd xv.[iw])] + (fst xv.[iw])))
                    = ((φ (row.[k - 1 - (snd xv.[iw])])) + (φ ((fst xv.[iw]))))%Z).
    { rewrite add_spec. apply Z.mod_small. rewrite wB_val.
      pose proof (to_Z_bounded (row.[k - 1 - (snd xv.[iw])])). lia. }
    assert (Etake : take values weights (Z.to_nat (φ iw)) (Z.to_N (φ (k - 1)))
                    = (row.[k - 1] <? row.[k - 1 - (snd xv.[iw])] + (fst xv.[iw]))).
    { unfold take.
      replace (W weights (Z.to_nat (φ iw)) <=? Z.to_N (φ (k - 1)))%N with true
        by (symmetry; apply N.leb_le; lia).
      simpl. apply eq_true_iff_eq. rewrite N.ltb_lt, ltb_spec, Hcand, Hr1, Hr2, Hv.
      lia. }
    assert (Hset : (k - 1 <? PArray.length row) = true)
      by (rewrite ltb_spec, Hrl, HC1; lia).
    destruct (row.[k - 1] <? row.[k - 1 - (snd xv.[iw])] + (fst xv.[iw])) eqn:Ecmp.
    + refine (IH (φ (k - 1)) _ _ _ _ _ Heq eq_refl _ _ _ _ _ _).
      * unfold Zwf. lia.
      * lia.
      * rewrite alength_set. exact Hrl.
      * rewrite blength_set. exact Hdl.
      * intros c Hc. rewrite aget_set_other by (intro E; subst c; lia).
        apply Hlo. lia.
      * intros c Hc. destruct (Z.eq_dec (φ c) ((φ k) - 1)) as [E|E].
        -- assert (c = k - 1) by (apply to_Z_inj; lia). subst c.
           rewrite aget_set_same by exact Hset.
           rewrite Hcand, Hr1, Hv, best_S, Etake. lia.
        -- rewrite aget_set_other by (intro E'; subst c; lia). apply Hhi. lia.
      * intros iw' c Hiw' Hc.
        destruct (Z.eq_dec (φ iw') (φ iw)) as [E1|E1];
          [destruct (Z.eq_dec (φ c) ((φ k) - 1)) as [E2|E2]|].
        -- assert (iw' = iw) by (apply to_Z_inj; exact E1).
           assert (c = k - 1) by (apply to_Z_inj; lia). subst iw' c.
           rewrite bget_set_same by (rewrite Hdl; apply idx_in; lia).
           rewrite dexp_here, Etake. reflexivity.
        -- rewrite bget_set_other by (apply idx_neq; lia).
           rewrite Hdec by lia. rewrite EkN.
           rewrite dexp_other; [reflexivity | lia | lia].
        -- rewrite bget_set_other by (apply idx_neq; lia).
           rewrite Hdec by lia. rewrite EkN.
           rewrite dexp_other; [reflexivity | lia | lia].
    + refine (IH (φ (k - 1)) _ _ _ _ _ Heq eq_refl _ _ _ _ _ _).
      * unfold Zwf. lia.
      * lia.
      * exact Hrl.
      * exact Hdl.
      * intros c Hc. apply Hlo. lia.
      * intros c Hc. destruct (Z.eq_dec (φ c) ((φ k) - 1)) as [E|E].
        -- assert (c = k - 1) by (apply to_Z_inj; lia). subst c.
           rewrite best_S, Etake. exact Hr2.
        -- apply Hhi. lia.
      * intros iw' c Hiw' Hc. rewrite (Hdec iw' c Hiw' Hc).
        destruct (Z.eq_dec (φ iw') (φ iw)) as [E1|E1];
          [destruct (Z.eq_dec (φ c) ((φ k) - 1)) as [E2|E2]|].
        -- assert (iw' = iw) by (apply to_Z_inj; exact E1).
           assert (c = k - 1) by (apply to_Z_inj; lia). subst iw' c.
           rewrite dexp_here, Etake. rewrite EkN.
           apply dexp_here_old. lia.
        -- rewrite EkN. rewrite dexp_other; [reflexivity | lia | lia].
        -- rewrite EkN. rewrite dexp_other; [reflexivity | lia | lia].
  - cbv beta iota zeta in Heq. injection Heq as <- <-.
    rewrite <- not_true_iff_false, ltb_spec in Hk'.
    split; [exact Hrl|]. split; [exact Hdl|]. split.
    + intros c Hc. destruct (Z_lt_le_dec (φ c) (φ k)).
      * rewrite Hlo by lia. rewrite best_S, take_small by lia. reflexivity.
      * apply Hhi. lia.
    + intros iw' c Hiw' Hc. rewrite Hdec by lia.
      apply dexp_end; [lia|]. intro Hck. apply take_small. lia.
Qed.

(* The outer loop: items iw .. n-1. *)
Lemma items_loop_spec : forall z (iw : int) (row : array int) (dec : array bool)
    (H : Acc (Zwf 0) (gap LEN iw)),
  gap LEN iw = z -> ((φ iw) <= Z.of_nat nN)%Z ->
  PArray.length row = C1 -> PArray.length dec = LEN * C1 ->
  row_inv row (Z.to_nat (φ iw)) -> dec_inv dec (Z.to_nat (φ iw)) (Z.to_N ((φ Cw) + 1)) ->
  row_inv (fst (items_loop xv LEN C1 iw row dec H)) nN /\
  dec_inv (snd (items_loop xv LEN C1 iw row dec H)) nN (Z.to_N ((φ Cw) + 1)).
Proof.
  intros z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros iw row dec H Hz Hi Hrl Hdl Hrow Hdec.
  pose proof LEN_val as HL. pose proof C1_val as HC1. pose proof nN_bounds.
  pose proof (to_Z_bounded iw) as Biw.
  rewrite items_loop_eq. destruct (bdec (iw <? LEN)) as [Hi'|Hi'].
  - cbv beta iota zeta. pose proof Hi' as Hlt. rewrite ltb_spec, HL in Hlt.
    assert (Hi1 : (φ (iw + 1)) = ((φ iw) + 1)%Z) by sia.
    pose proof (item_loop_spec iw Hlt _ _ _ C1 row dec (Zwf_well_founded 0 (φ C1))
                  (surjective_pairing _) eq_refl
                  ltac:(lia) Hrl Hdl
                  ltac:(intros c Hc; apply Hrow; lia)
                  ltac:(intros c Hc; lia)
                  ltac:(rewrite HC1; exact Hdec)) as (Hrl1 & Hdl1 & Hrow1 & Hdec1).
    assert (En : Z.to_nat (φ (iw + 1)) = S (Z.to_nat (φ iw))) by lia.
    apply (IH (gap LEN (iw + 1)));
      [ rewrite <- Hz; apply dec_step; exact Hi' | reflexivity | lia
      | exact Hrl1 | exact Hdl1 | rewrite En; exact Hrow1 | rewrite En; exact Hdec1 ].
  - rewrite <- not_true_iff_false, ltb_spec, HL in Hi'. cbn [fst snd].
    replace (Z.to_nat (φ iw)) with nN in * by lia. split; assumption.
Qed.

(* The walk back. *)
Lemma walk_spec : forall dec : array bool, dec_inv dec nN (Z.to_N ((φ Cw) + 1)) ->
  forall (k' : int) (out' : array int) z (i c k : int) (out : array int)
         (H : Acc (Zwf 0) (φ i)),
  walk xv dec C1 i c k out H = (k', out') ->
  (φ i) = z -> ((φ i) <= Z.of_nat nN)%Z -> ((φ c) <= (φ Cw))%Z ->
  ((φ k) + (φ i) <= Z.of_nat nN)%Z ->
  PArray.length out = LEN ->
  (φ k') = ((φ k) + Z.of_nat (List.length (recon values weights (Z.to_nat (φ i)) (Z.to_N (φ c)))))%Z /\
  PArray.length out' = LEN /\
  (forall j : int, ((φ j) < (φ k))%Z -> out'.[j] = out.[j]) /\
  (forall j : int, ((φ k) <= (φ j) < (φ k'))%Z ->
     Z.to_N (φ (out'.[j]))
     = nth (Z.to_nat ((φ j) - (φ k))) (recon values weights (Z.to_nat (φ i)) (Z.to_N (φ c))) 0%N).
Proof.
  intros dec Hdec k' out' z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i c k out H Heq Hz Hi Hc Hk Hol. subst z.
  pose proof LEN_val as HL. pose proof nN_bounds. pose proof Cz_val. pose proof C_bounds.
  pose proof (to_Z_bounded i) as Bi. pose proof (to_Z_bounded k) as Bk.
  pose proof (to_Z_bounded c) as Bc.
  rewrite walk_eq in Heq. destruct (bdec (0 <? i)) as [Hi'|Hi'].
  - cbv beta iota zeta in Heq. pose proof Hi' as Hlt. rewrite ltb_spec in Hlt.
    change (φ 0) with 0%Z in Hlt.
    assert (Ei : (φ (i - 1)) = ((φ i) - 1)%Z) by sia.
    assert (En : Z.to_nat (φ i) = S (Z.to_nat (φ (i - 1)))) by lia.
    rewrite En, recon_S.
    rewrite (Hdec (i - 1) c ltac:(lia) Hc) in Heq.
    unfold dexp in Heq. rewrite (proj2 (Nat.ltb_lt (Z.to_nat (φ (i - 1))) nN) ltac:(lia)) in Heq.
    cbv beta iota in Heq.
    pose proof (get_w (i - 1) ltac:(lia)) as Hw.
    destruct (take values weights (Z.to_nat (φ (i - 1))) (Z.to_N (φ c))) eqn:Et.
    + apply take_true in Et. destruct Et as [Etw _].
      pose proof (to_Z_bounded ((snd xv.[i - 1]))) as Bw.
      assert (Ecw : (φ (c - (snd xv.[i - 1]))) = ((φ c) - (φ ((snd xv.[i - 1]))))%Z) by sia.
      assert (EcN : Z.to_N (φ (c - (snd xv.[i - 1])))
                    = (Z.to_N (φ c) - W weights (Z.to_nat (φ (i - 1))))%N) by lia.
      assert (Ek1 : (φ (k + 1)) = ((φ k) + 1)%Z) by sia.
      destruct (IH (φ (i - 1)) ltac:(unfold Zwf; lia) _ _ _ _ _ Heq eq_refl
                  ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(rewrite alength_set; exact Hol)) as (Hk' & Hl' & Hpre & Hpost).
      rewrite EcN in Hk', Hpost.
      split; [rewrite Hk', Ek1; cbn [List.length]; lia|].
      split; [exact Hl'|].
      split.
      * intros j Hj. rewrite Hpre by lia. apply aget_set_other. intro E; subst j; lia.
      * intros j Hj. destruct (Z.eq_dec (φ j) (φ k)) as [E|E].
        -- assert (j = k) by (apply to_Z_inj; exact E). subst j.
           rewrite Hpre by lia. rewrite aget_set_same by (rewrite ltb_spec, Hol, HL; lia).
           replace ((φ k) - (φ k))%Z with 0%Z by lia. simpl. lia.
        -- rewrite Hpost by lia.
           replace (Z.to_nat ((φ j) - (φ k))) with (S (Z.to_nat ((φ j) - (φ (k + 1))))) by lia.
           reflexivity.
    + destruct (IH (φ (i - 1)) ltac:(unfold Zwf; lia) _ _ _ _ _ Heq eq_refl
                  ltac:(lia) ltac:(lia) ltac:(lia) Hol) as (Hk' & Hl' & Hpre & Hpost).
      split; [exact Hk'|]. split; [exact Hl'|]. split; [exact Hpre | exact Hpost].
  - cbv beta iota zeta in Heq. injection Heq as <- <-.
    rewrite <- not_true_iff_false, ltb_spec in Hi'. change (φ 0) with 0%Z in Hi'.
    replace (Z.to_nat (φ i)) with 0%nat by lia. cbn [recon List.length].
    split; [lia|]. split; [exact Hol|]. split; [reflexivity|]. intros j Hj; lia.
Qed.

(* The final copy. *)
Lemma copy_loop_spec : forall (src : array int) (m : int) z (j : int)
    (dst : array int) (H : Acc (Zwf 0) (gap m j)),
  gap m j = z -> ((φ j) <= (φ m))%Z -> PArray.length dst = m ->
  (forall j' : int, ((φ j') < (φ j))%Z -> dst.[j'] = src.[j']) ->
  PArray.length (copy_loop src dst m j H) = m /\
  forall j' : int, ((φ j') < (φ m))%Z -> (copy_loop src dst m j H).[j'] = src.[j'].
Proof.
  intros src m z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros j dst H Hz Hjm Hl Hinv.
  rewrite copy_loop_eq. destruct (bdec (j <? m)) as [Hj|Hj].
  - pose proof Hj as Hj'. rewrite ltb_spec in Hj'.
    assert (Hj1 : (φ (j + 1)) = ((φ j) + 1)%Z) by sia.
    eapply IH; [ | reflexivity | | | ].
    + rewrite <- Hz. apply dec_step. exact Hj.
    + lia.
    + rewrite alength_set. exact Hl.
    + intros j' Hj''. destruct (Z.eq_dec (φ j') (φ j)) as [E|E].
      * assert (j' = j) by (apply to_Z_inj; exact E). subst j'.
        apply aget_set_same. rewrite Hl. exact Hj.
      * rewrite aget_set_other by (intro F; apply E; rewrite F; reflexivity).
        apply Hinv. lia.
  - rewrite <- not_true_iff_false, ltb_spec in Hj.
    split; [exact Hl|]. intros j' Hj'. apply Hinv. lia.
Qed.

Lemma knapsack_impl_correct_sec : exists r : N * list N,
  @repr (uint * array uint) (N * list N) _ (knapsack_impl Cw xv) r /\
  knapsack_spec C items r.
Proof.
  pose proof Cz_val as HCz. pose proof C_bounds as HCb. pose proof nN_bounds as Hnb.
  pose proof LEN_val as HL. pose proof C1_val as HC1. pose proof LC_val as HLC.
  assert (HmR : PArray.length (PArray.make C1 0) = C1).
  { rewrite alength_make. replace (C1 <=? max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec, max_length_val. lia. }
  assert (HmD : PArray.length (PArray.make (LEN * C1) false) = LEN * C1).
  { rewrite blength_make. replace (LEN * C1 <=? max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec, max_length_val, HLC. nia. }
  assert (Hrow0 : row_inv (PArray.make C1 0) (Z.to_nat (φ 0))).
  { intros c Hc. rewrite aget_make. reflexivity. }
  assert (Hdec0 : dec_inv (PArray.make (LEN * C1) false) (Z.to_nat (φ 0)) (Z.to_N ((φ Cw) + 1))).
  { intros iw c Hiw Hc. rewrite bget_make. symmetry.
    change (Z.to_nat (φ 0)) with O. apply dexp_init. lia. }
  pose proof (items_loop_spec _ 0 (PArray.make C1 0) (PArray.make (LEN * C1) false)
                (Zwf_well_founded 0 (gap LEN 0)) eq_refl
                ltac:(change (φ 0) with 0%Z; lia) HmR HmD Hrow0 Hdec0) as [Hrow Hdec].
  unfold knapsack_impl. cbv zeta.
  revert Hrow Hdec.
  destruct (items_loop xv LEN C1 0 (PArray.make C1 0) (PArray.make (LEN * C1) false)
              (Zwf_well_founded 0 (gap LEN 0))) as [row dec].
  cbn [fst snd]. intros Hrow Hdec.
  assert (HmO : PArray.length (PArray.make LEN 0) = LEN).
  { rewrite alength_make. replace (LEN <=? max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec, max_length_val. lia. }
  destruct (walk xv dec C1 LEN Cw 0 (PArray.make LEN 0) (Zwf_well_founded 0 (φ LEN)))
    as [k' out'] eqn:Ew.
  destruct (walk_spec dec Hdec k' out' _ LEN Cw 0 (PArray.make LEN 0) _ Ew eq_refl
              ltac:(lia) ltac:(lia) ltac:(change (φ 0) with 0%Z; lia) HmO)
    as (Hk' & _ & _ & Hpost).
  change (φ 0) with 0%Z in Hk', Hpost.
  replace (Z.to_nat (φ LEN)) with nN in Hk', Hpost by lia.
  replace (Z.to_N (φ Cw)) with C in Hk', Hpost by lia.
  cbn [fst snd].
  pose proof (recon_length values weights nN C) as Hrlen.
  assert (HmK : PArray.length (PArray.make k' 0) = k').
  { rewrite alength_make. replace (k' <=? max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec, max_length_val. lia. }
  destruct (copy_loop_spec out' k' _ 0 (PArray.make k' 0) (Zwf_well_founded 0 (gap k' 0))
              eq_refl ltac:(change (φ 0) with 0%Z; pose proof (to_Z_bounded k'); lia) HmK
              ltac:(intros j' Hj'; change (φ 0) with 0%Z in Hj';
                    pose proof (to_Z_bounded j'); lia)) as [Hrl Hrc].
  set (res := copy_loop out' (PArray.make k' 0) k' 0 (Zwf_well_founded 0 (gap k' 0))) in *.
  exists (B nN C, recon values weights nN C).
  split.
  - split.
    + cbn [fst]. unfold repr, repr_uint.
      rewrite (Hrow Cw ltac:(lia)). replace (Z.to_N (φ Cw)) with C by lia. lia.
    + cbn [snd]. split.
      * transitivity (φ k'); [lia|]. f_equal. symmetry. exact Hrl.
      * intros m Hm. exists (nth m (recon values weights nN C) 0%N).
        split; [apply nth_error_nth'; exact Hm|].
        assert (Hm' : (φ (of_Z (Z.of_nat m))) = Z.of_nat m).
        { rewrite of_Z_spec. apply Z.mod_small. rewrite wB_val. lia. }
        assert (G : Z.to_N (φ (res.[of_Z (Z.of_nat m)])) = nth m (recon values weights nN C) 0%N).
        { rewrite Hrc by lia. rewrite Hpost by lia. rewrite Hm'. f_equal. lia. }
        exact G.
  - unfold knapsack_spec. cbn [fst snd].
    repeat rewrite selected_total_map by reflexivity.
    unfold selection. split; [|split; [|split]].
    + split; [apply recon_nodup|].
      eapply Forall_impl; [|apply recon_bound]. unfold len. unfold values. rewrite length_map. intros x Hx; cbv beta in *; lia.
    + apply recon_weight.
    + symmetry. apply recon_value.
    + intros l [Hnd Hb] Hw.
      rewrite selected_total_map in Hw |- * by reflexivity.
      apply best_opt; [exact Hnd | | exact Hw].
      unfold values. rewrite length_map. exact Hb.
Qed.

End Proofs.

(* ------------------------------------------------------------------ *)
(* The spec's items, at top level                                      *)
(* ------------------------------------------------------------------ *)

Definition knapsack : uint -> array (uint * uint) -> uint * array uint := knapsack_impl.

Definition knapsack_correct :
  forall (C : N) (items : list (N * N)) (xC : uint) (xv : array (uint * uint)),
  valid_input C items -> repr xC C -> repr xv items ->
  exists r : N * list N, repr (knapsack xC xv) r /\ knapsack_spec C items r
  := knapsack_impl_correct_sec.

(* Main's executable definitions are unchanged. Cost translations and bounds
   below are proof-only additions; the specification is unconditional. *)
Elpi complexity sumbool.


Elpi complexity bdec.
Elpi complexity fst.
Elpi complexity snd.
Elpi complexity item_loop.
Elpi complexity items_loop.
Elpi complexity walk.
Elpi complexity copy_loop.
Elpi complexity knapsack_impl.
Elpi complexity knapsack.

From Stdlib Require Import ssreflect.
Arguments Uint63.to_Z : simpl never.
Arguments item_loop : simpl never.
Arguments items_loop : simpl never.
Arguments walk : simpl never.
Arguments copy_loop : simpl never.
Arguments Zwf_well_founded : simpl never.

Local Arguments bdec_cost : simpl never.
Lemma bdec_time b (w : bool_cost stepsCM b) : (cost (bdec_cost stepsCM b w) <= 2)%nat.
Proof. destruct w; unfold bdec_cost; cost_simpl; lia. Qed.

Ltac bound_bdec :=
  repeat match goal with |- context [@cost ?T (bdec_cost stepsCM ?b ?w)] =>
    let H := fresh "Hbdec" in
    have H := (bdec_time b w : (@cost T (bdec_cost stepsCM b w) <= _)%nat);
    let C := fresh "branch_cost" in
    set (C := @cost T (bdec_cost stepsCM b w)) in *; clearbody C end.

Lemma item_loop_time v vC w wC base baseC k kC row rowC dec decC H HC :
  (cost (extract (extract (extract (extract (extract (extract
    (item_loop_cost stepsCM v vC) w wC) base baseC) k kC) row rowC) dec decC) H HC)
   <= 100 * Z.to_nat (φ k) + 100)%nat.
Proof.
  unfold item_loop_cost. cbn.
  match goal with |- context [@cost ?T (?G v vC w wC base baseC k kC row rowC dec decC H HC)] =>
    assert (HG : forall n k kC row rowC dec decC H HC, (Z.to_nat (φ k) <= n)%nat ->
      (cost (G v vC w wC base baseC k kC row rowC dec decC H HC) <= 100 * n + 100)%nat) end.
  { induction n as [|n IH]; intros k' kC' row' rowC' dec' decC' [g] HC' Hn;
      cost_simpl; bound_bdec;
      cost_destruct_witness (bdec (w <? k')) as [e ew | e ew] eqn: Edec; cost_simpl.
    - exfalso. pose proof (down_step w k' e) as [_ E]. lia.
    - lia.
    - pose proof (down_step w k' e) as [_ E].
      assert (Hn' : (Z.to_nat (φ (k' - 1)) <= n)%nat) by lia.
      cost_destruct (row'.[k' - 1] <? row'.[k' - 1 - w] + v); cost_simpl; simplify_array_set_costs;
      match goal with |- context [@cost ?T (?G' v vC w wC base baseC (k' - 1)%uint63 ?kc ?r ?rc ?d ?dc ?h ?hc)] =>
        have HI := (IH (k' - 1)%uint63 kc r rc d dc h hc Hn'
          : (@cost T (G' v vC w wC base baseC (k' - 1)%uint63 kc r rc d dc h hc) <= _)%nat) end;
      lia.
    - lia. }
  match goal with |- context [@cost ?T (?G v vC w wC base baseC k kC row rowC dec decC H HC)] =>
    exact (HG _ k kC row rowC dec decC H HC (le_n _)
      : (@cost T (G v vC w wC base baseC k kC row rowC dec decC H HC) <= _)%nat) end.
Qed.

Ltac unpack_item xs xsC i :=
  let w := fresh "itemC" in let p := fresh "item" in
  set (w := array_element xsC i) in *; clearbody w;
  set (p := @PArray.get (uint * uint) xs i) in *;
  change (prod_cost stepsCM uint (int_cost stepsCM) uint (int_cost stepsCM) p) in w;
  clearbody p; destruct w;
  cbn [fst snd] in *;
  unfold fst_cost, snd_cost; cost_simpl.

Lemma walk_time xw xwC dec decC C1 C1C i iC c cC k kC out outC H HC :
  (cost (extract (extract (extract (extract (extract (extract (extract
    (walk_cost stepsCM xw xwC) dec decC) C1 C1C) i iC) c cC) k kC) out outC) H HC)
   <= 100 * Z.to_nat (φ i) + 100)%nat.
Proof.
  unfold walk_cost. cbn.
  match goal with |- context [@cost ?T (?G xw xwC dec decC C1 C1C i iC c cC k kC out outC H HC)] =>
    assert (HG : forall n i iC c cC k kC out outC H HC, (Z.to_nat (φ i) <= n)%nat ->
      (cost (G xw xwC dec decC C1 C1C i iC c cC k kC out outC H HC) <= 100 * n + 100)%nat) end.
  { induction n as [|n IH]; intros i' iC' c' cC' k' kC' out' outC' [g] HC' Hn;
      cost_simpl; bound_bdec;
      cost_destruct_witness (bdec (0 <? i')) as [e ew | e ew] eqn: Edec; cost_simpl.
    - exfalso. pose proof (down_step 0 i' e) as [_ E]. lia.
    - lia.
    - pose proof (down_step 0 i' e) as [_ E].
      assert (Hn' : (Z.to_nat (φ (i' - 1)) <= n)%nat) by lia.
      let idx := constr:(((i' - 1) * C1 + c')%uint63) in
      set (choiceC := array_element decC idx) in *; clearbody choiceC;
      set (choice := @PArray.get bool dec idx) in *;
      change (bool_cost stepsCM choice) in choiceC;
      clearbody choice; destruct choiceC; cost_simpl; simplify_array_set_costs;
      try (unpack_item xw xwC (i' - 1)%uint63; cost_simpl);
      match goal with |- context [@cost ?T (?G' xw xwC dec decC C1 C1C (i' - 1)%uint63 ?ic ?c ?cc ?k ?kc ?o ?oc ?h ?hc)] =>
        have HI := (IH (i' - 1)%uint63 ic c cc k kc o oc h hc Hn'
          : (@cost T (G' xw xwC dec decC C1 C1C (i' - 1)%uint63 ic c cc k kc o oc h hc) <= _)%nat) end;
      lia.
    - lia. }
  match goal with |- context [@cost ?T (?G xw xwC dec decC C1 C1C i iC c cC k kC out outC H HC)] =>
    exact (HG _ i iC c cC k kC out outC H HC (le_n _)
      : (@cost T (G xw xwC dec decC C1 C1C i iC c cC k kC out outC H HC) <= _)%nat) end.
Qed.

Lemma copy_loop_time src srcC dst dstC m mC j jC H HC :
  (cost (extract (extract (extract (extract (copy_loop_cost stepsCM src srcC) dst dstC) m mC) j jC) H HC)
   <= 50 * Z.to_nat (gap m j) + 100)%nat.
Proof.
  unfold copy_loop_cost. cbn.
  match goal with |- context [@cost ?T (?G src srcC dst dstC m mC j jC H HC)] =>
    assert (HG : forall n dst dstC j jC H HC, (Z.to_nat (gap m j) <= n)%nat ->
      (cost (G src srcC dst dstC m mC j jC H HC) <= 50 * n + 100)%nat) end.
  { induction n as [|n IH]; intros dst' dstC' j' jC' [g] HC' Hn;
      cost_simpl; bound_bdec;
      cost_destruct_witness (bdec (j' <? m)) as [e ew | e ew] eqn: Edec; cost_simpl.
    - exfalso. pose proof (proj1 (Uint63.ltb_spec _ _) e). unfold gap in Hn. lia.
    - lia.
    - pose proof (dec_step m j' e) as [D E].
      assert (Hn' : (Z.to_nat (gap m (j' + 1)) <= n)%nat).
      { pose proof (proj1 (Uint63.ltb_spec _ _) e).
        unfold gap in *.
        assert (φ (j' + 1) = (φ j' + 1)%Z) by (zify; Z.to_euclidean_division_equations; lia).
        lia. }
      simplify_array_set_costs.
      match goal with |- context [@cost ?T (?G' src srcC ?d ?dc m mC (j' + 1)%uint63 ?jc ?h ?hc)] =>
        have HI := (IH d dc (j' + 1)%uint63 jc h hc Hn'
          : (@cost T (G' src srcC d dc m mC (j' + 1)%uint63 jc h hc) <= _)%nat) end.
      lia.
    - lia. }
  match goal with |- context [@cost ?T (?G src srcC dst dstC m mC j jC H HC)] =>
    exact (HG _ dst dstC j jC H HC (le_n _)
      : (@cost T (G src srcC dst dstC m mC j jC H HC) <= _)%nat) end.
Qed.

Ltac cost_head f c :=
  lazymatch c with
  | f stepsCM _ _ => idtac
  | extract ?d _ _ => cost_head f d
  end.

Ltac zero_partial f :=
  repeat match goal with |- context [@cost ?T ?c] =>
    cost_head f c; change (@cost T c) with 0%nat end.

Arguments item_loop_cost : simpl never.

Ltac gen_item :=
  repeat match goal with |- context [@cost ?T (?G ?v ?vc ?w ?wc ?b ?bc ?k ?kc ?r ?rc ?d ?dc ?h ?hc)] =>
    change (@cost T (G v vc w wc b bc k kc r rc d dc h hc)) with
      (cost (extract (extract (extract (extract (extract (extract
        (item_loop_cost stepsCM v vc) w wc) b bc) k kc) r rc) d dc) h hc)) end;
  zero_partial item_loop_cost;
  repeat match goal with |- context [@cost ?T ?X] =>
    lazymatch X with extract (extract (extract (extract (extract (extract
      (item_loop_cost stepsCM ?v ?vc) ?w ?wc) ?b ?bc) ?k ?kc) ?r ?rc) ?d ?dc) ?h ?hc =>
      let HI := fresh "Hitem" in
      have HI := (item_loop_time v vc w wc b bc k kc r rc d dc h hc : (@cost T X <= _)%nat);
      let C := fresh "item_cost" in set (C := @cost T X) in *; clearbody C end end.

Lemma items_loop_time xv xvC n nC C1 C1C i iC row rowC dec decC H HC :
  (cost (extract (extract (extract (extract (extract (extract
    (items_loop_cost stepsCM xv xvC) n nC) C1 C1C) i iC) row rowC) dec decC) H HC)
   <= 200 * (Z.to_nat (φ C1) + 1) * Z.to_nat (gap n i) + 100)%nat.
Proof.
  unfold items_loop_cost. cbn -[item_loop_cost].
  match goal with |- context [@cost ?T (?G xv xvC n nC C1 C1C i iC row rowC dec decC H HC)] =>
    assert (HG : forall m i iC row rowC dec decC H HC, (Z.to_nat (gap n i) <= m)%nat ->
      (cost (G xv xvC n nC C1 C1C i iC row rowC dec decC H HC)
        <= 200 * (Z.to_nat (φ C1) + 1) * m + 100)%nat) end.
  { induction m as [|m IH]; intros i' iC' row' rowC' dec' decC' [g] HC' Hm;
      cost_simpl; bound_bdec;
      cost_destruct_witness (bdec (i' <? n)) as [e ew | e ew] eqn: Edec; cost_simpl.
    - exfalso. pose proof (proj1 (Uint63.ltb_spec _ _) e). unfold gap in Hm. lia.
    - lia.
    - assert (Hm' : (Z.to_nat (gap n (i' + 1)) <= m)%nat).
      { pose proof (proj1 (Uint63.ltb_spec _ _) e).
        unfold gap in *.
        assert (φ (i' + 1) = (φ i' + 1)%Z) by (zify; Z.to_euclidean_division_equations; lia).
        lia. }
      gen_item.
      cost_destruct_prep (item_loop (fst xv.[i']) (snd xv.[i']) (i' * C1) C1 row' dec'
        (Zwf_well_founded 0 (φ C1))).
      remember (item_loop (fst xv.[i']) (snd xv.[i']) (i' * C1) C1 row' dec'
        (Zwf_well_founded 0 (φ C1))) as p eqn:E.
      match goal with w : prod_cost _ _ _ _ _ p |- _ => destruct w as [r rc d dc] end.
      cbn [fst snd] in *. cost_simpl.
      match goal with |- context [@cost ?T (?G' xv xvC n nC C1 C1C (i' + 1)%uint63 ?ic ?r ?rc ?d ?dc ?h ?hc)] =>
        have HI := (IH (i' + 1)%uint63 ic r rc d dc h hc Hm'
          : (@cost T (G' xv xvC n nC C1 C1C (i' + 1)%uint63 ic r rc d dc h hc) <= _)%nat);
        set (tail_cost := @cost T (G' xv xvC n nC C1 C1C (i' + 1)%uint63 ic r rc d dc h hc)) in *;
        clearbody tail_cost end.
      unpack_item xv xvC i'.
      nia.
    - lia. }
  match goal with |- context [@cost ?T (?G xv xvC n nC C1 C1C i iC row rowC dec decC H HC)] =>
    exact (HG _ i iC row rowC dec decC H HC (le_n _)
      : (@cost T (G xv xvC n nC C1 C1C i iC row rowC dec decC H HC) <= _)%nat) end.
Qed.

Lemma walk_k xv dec C1 : forall K i c k out H, (Z.to_nat (φ i) <= K)%nat ->
  (φ k + φ i < wB)%Z -> (φ (fst (walk xv dec C1 i c k out H)) <= φ k + φ i)%Z.
Proof.
  induction K as [|K IH]; intros i c k out H HK Hb; rewrite walk_eq;
    destruct (bdec (0 <? i)) as [Hi|Hi].
  - exfalso. pose proof (proj1 (Uint63.ltb_spec _ _) Hi). change (φ 0) with 0%Z in *. lia.
  - cbn [fst]. pose proof (to_Z_bounded i). lia.
  - pose proof (proj1 (Uint63.ltb_spec _ _) Hi) as Hi'. change (φ 0) with 0%Z in Hi'.
    assert (E1 : φ (i - 1) = (φ i - 1)%Z) by (zify; Z.to_euclidean_division_equations; lia).
    pose proof (to_Z_bounded k).
    cbv zeta.
    lazymatch goal with |- context [if ?b then _ else _] => destruct b end.
    + assert (E2 : φ (k + 1) = (φ k + 1)%Z) by (zify; Z.to_euclidean_division_equations; lia).
      eapply Z.le_trans; [apply IH; lia|]. lia.
    + eapply Z.le_trans; [apply IH; lia|]. lia.
  - cbn [fst]. pose proof (to_Z_bounded i). lia.
Qed.

Lemma gap0 x : Z.to_nat (gap x 0) = Z.to_nat (φ x).
Proof. unfold gap. change (φ 0) with 0%Z. rewrite Z.sub_0_r. reflexivity. Qed.

Arguments items_loop_cost : simpl never.
Arguments walk_cost : simpl never.
Arguments copy_loop_cost : simpl never.

Ltac hide_bound H T X :=
  let C := fresh "loop_cost" in set (C := @cost T X) in *; clearbody C.

Ltac gen_items :=
  try match goal with |- context [@cost ?T (?G ?a ?ac ?b ?bc ?c ?cc ?d ?dc ?e ?ec ?f ?fc ?h ?hc)] =>
    change (@cost T (G a ac b bc c cc d dc e ec f fc h hc)) with
      (cost (extract (extract (extract (extract (extract (extract
        (items_loop_cost stepsCM a ac) b bc) c cc) d dc) e ec) f fc) h hc)) end;
  zero_partial items_loop_cost;
  repeat match goal with |- context [@cost ?T ?X] =>
    lazymatch X with extract (extract (extract (extract (extract (extract
      (items_loop_cost stepsCM ?a ?ac) ?b ?bc) ?c ?cc) ?d ?dc) ?e ?ec) ?f ?fc) ?h ?hc =>
      let HI := fresh "Hitems" in
      have HI := (items_loop_time a ac b bc c cc d dc e ec f fc h hc : (@cost T X <= _)%nat);
      hide_bound HI T X end end.

Ltac gen_walk :=
  try match goal with |- context [@cost ?T (?G ?a ?ac ?b ?bc ?c ?cc ?d ?dc ?e ?ec ?f ?fc ?g ?gc ?h ?hc)] =>
    change (@cost T (G a ac b bc c cc d dc e ec f fc g gc h hc)) with
      (cost (extract (extract (extract (extract (extract (extract (extract
        (walk_cost stepsCM a ac) b bc) c cc) d dc) e ec) f fc) g gc) h hc)) end;
  zero_partial walk_cost;
  repeat match goal with |- context [@cost ?T ?X] =>
    lazymatch X with extract (extract (extract (extract (extract (extract (extract
      (walk_cost stepsCM ?a ?ac) ?b ?bc) ?c ?cc) ?d ?dc) ?e ?ec) ?f ?fc) ?g ?gc) ?h ?hc =>
      let HI := fresh "Hwalk" in
      have HI := (walk_time a ac b bc c cc d dc e ec f fc g gc h hc : (@cost T X <= _)%nat);
      hide_bound HI T X end end.

Ltac gen_copy :=
  try match goal with |- context [@cost ?T (?G ?a ?ac ?b ?bc ?c ?cc ?d ?dc ?h ?hc)] =>
    change (@cost T (G a ac b bc c cc d dc h hc)) with
      (cost (extract (extract (extract (extract
        (copy_loop_cost stepsCM a ac) b bc) c cc) d dc) h hc)) end;
  zero_partial copy_loop_cost;
  repeat match goal with |- context [@cost ?T ?X] =>
    lazymatch X with extract (extract (extract (extract
      (copy_loop_cost stepsCM ?a ?ac) ?b ?bc) ?c ?cc) ?d ?dc) ?h ?hc =>
      let HI := fresh "Hcopy" in
      have HI := (copy_loop_time a ac b bc c cc d dc h hc : (@cost T X <= _)%nat);
      hide_bound HI T X end end.

From Stdlib Require Import ArithRing.

Lemma knapsack_time : exists c1 c2, forall (capacity_int : uint) (values_arr : array (uint * uint)),
  (cost2 knapsack_cost capacity_int values_arr <=
    c1 * ((Cost.size values_arr + 1) * (Cost.size capacity_int + 1)) + c2)%nat.
Proof.
  exists 1000%nat, 1000%nat. intros Cw xv.
  assert (Hcap : (Z.to_nat (φ (Cw + 1)) <= Z.to_nat (φ Cw) + 1)%nat).
  { pose proof (to_Z_bounded Cw) as Hb. rewrite add_spec.
    change (φ 1) with 1%Z. pose proof (Z.mod_le (φ Cw + 1) wB) as Hmod.
    rewrite wB_val in Hmod. lia. }
  assert (Hlen : (φ (PArray.length xv) < wB)%Z) by apply (proj2 (to_Z_bounded _)).
  unfold cost2, knapsack_cost, knapsack_impl_cost. cost_simpl.
  gen_items. gen_walk. gen_copy.
  zero_partial array_make_witness.
  repeat match goal with H : context [Z.to_nat (gap ?x 0)] |- _ => rewrite (gap0 x) in H end.
  repeat rewrite gap0.
  match goal with |- _ =>
    match goal with H : context [fst (walk ?a ?b ?c ?i ?d 0 ?out ?h)] |- _ =>
      have HK := walk_k a b c _ i d 0 out h (le_n _) end end.
  specialize (HK ltac:(change (φ 0) with 0%Z; lia)).
  unfold fst_cost, snd_cost. cost_simpl.
  match goal with |- context [items_loop ?aa ?bb ?cc ?ii ?rr ?dd ?hh] =>
    cost_destruct_witness (items_loop aa bb cc ii rr dd hh) as [r rc d dc] eqn: E
  end.
  cbn [fst snd] in *. cost_simpl.
  match goal with |- context [walk ?a ?b ?c ?i ?j ?l ?o ?h] =>
    cost_destruct_witness (walk a b c i j l o h) as [k kc out oc] eqn: E'
  end.
  cbn [fst snd] in *. cost_simpl.
  pose proof (uint_mul_size_le (PArray.length xv) (Cw + 1)) as Halloc_size.
  repeat match goal with |- context [@cost ?T (extract (extract (array_make_witness stepsCM ?A ?W) ?n ?nw) ?v ?vw)] =>
    let X := constr:(@cost T (extract (extract (array_make_witness stepsCM A W) n nw) v vw)) in
    let C := fresh "allocation" in
    let H := fresh "Halloc" in
    set (C := X);
    assert (H : (C <= 1 + Z.to_nat (φ n))%nat)
      by (unfold C; apply cost_array_make_saturated_le);
    clearbody C
  end.
  change (Cost.size xv) with (Z.to_nat (φ (PArray.length xv))).
  change (Cost.size Cw) with (Z.to_nat (φ Cw)).
  change (φ 0) with 0%Z in HK.
  pose proof (to_Z_bounded k).
  match goal with |- (?lhs <= _)%nat =>
    change (lhs <= 1000 * ((Z.to_nat (φ (PArray.length xv)) + 1) * (Z.to_nat (φ Cw) + 1)) + 1000)%nat end.
  cbv delta [uint] in *.
  assert (HKnat : (Z.to_nat (φ k) <= Z.to_nat (φ (PArray.length xv)))%nat).
  { apply Z2Nat.inj_le; lia. }
  set (N := Z.to_nat (φ (PArray.length xv))) in *; clearbody N.
  set (C := Z.to_nat (φ Cw)) in *; clearbody C.
  set (D := Z.to_nat (φ (Cw + 1))) in *; clearbody D.
  set (K := Z.to_nat (φ k)) in *; clearbody K.
  clear - Hcap Hwalk Hcopy Hitems HKnat Halloc_size Halloc Halloc0 Halloc1 Halloc2.
  assert (Hprod : (N * D <= N * (C + 1))%nat) by (apply Nat.mul_le_mono_l; exact Hcap).
  ring_simplify in Hprod.
  ring_simplify in Hitems.
  rewrite !Nat.mul_add_distr_l !Nat.mul_add_distr_r !Nat.mul_1_r.
  lia.
Qed.

Print Assumptions knapsack_correct.
Print Assumptions knapsack_time.
