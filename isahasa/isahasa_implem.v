(* Implementation of isahasa (isahasa.spec): a chained hash table on the
   class names, then one Floyd-Warshall transitive closure on bit-packed
   rows of a layered graph.

   Code.
   - Names.  Every name of the n column_given lines goes through [intern]: a hash
     table with chaining, in flat arrays.  [hkeys.[i]] is the name of id i,
     [hnxt.[i]] the next id of its chain (encoded i+1, 0 = end of chain),
     [hhead.[b]] the first id of bucket b (encoded).  A new name gets the
     next id and is pushed at the front of its bucket.  The chains point to
     strictly smaller encoded ids, which is the termination measure of the
     chain walk (checked dynamically, [q <? p]).  The ids of the two names of
     line l are stored in [ia.[l]], [ib.[l]].
   - Closure.  k distinct names give a layered graph on N = 2k vertices:
     vertex a (a < k) is "name a, no has-a step yet", vertex a+k is "name
     a, a has-a step used".  A column_given line "a is-a b" gives the edges
     a -> b and a+k -> b+k, a line "a has-a b" the edges a -> b+k and
     a+k -> b+k.  One flat table of N rows of W = ceil(N/63) Uint63 words
     each, 63 bits per word, bit v of row u at word u*W + v/63, bit v mod 63.
     TRANSITIVE-CLOSURE (Floyd-Warshall, the intermediate vertex w
     outermost): for every row u whose bit w is set, row u |= row w, a
     whole-word [lor] per word.
   - Queries.  Two hash lookups; "x is-a y" is x = y or bit (x, y), "x
     has-a y" is bit (x, y+k).

   Termination: every loop recurses structurally on an erased
   [Acc (Zwf 0) _] proof (the template's device); no nat, no fuel.  Every
   array is threaded linearly. *)

From Isahasa.spec Require Import Prelude.
From StdGalilei Require Import repr.
From Stdlib Require Import ZArith NArith List Uint63 PArray ZifyUint63 Lia Zwf Bool.
From Stdlib Require Import Relations String Ascii.
From Stdlib Require PrimString PrimStringAxioms PString.
From KattisLib Require Import Cost.
Import PrimString.PStringNotations.
Import ListNotations.

Open Scope uint63_scope.
Open Scope array_scope.

Unset Lia Cache.

Ltac sia := zify; Z.to_euclidean_division_equations; lia.

Lemma add_small : forall a b : int, ((φ a) + (φ b) < 9223372036854775808)%Z ->
  (φ (a + b)) = ((φ a) + (φ b))%Z.
Proof.
  intros a b H. pose proof (to_Z_bounded a). pose proof (to_Z_bounded b).
  rewrite add_spec. apply Z.mod_small. lia.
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

Definition gap (m j : int) : Z := ((φ m) - (φ j))%Z.

Lemma dec_step : forall m i : int,
  (i <? m) = true -> Zwf 0 (gap m (i + 1)) (gap m i).
Proof.
  intros m i H. rewrite ltb_spec in H.
  assert (H1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
  unfold Zwf, gap. lia.
Qed.

Lemma dec_lt : forall q p : int, (q <? p) = true -> Zwf 0 (φ q) (φ p).
Proof.
  intros q p H. rewrite ltb_spec in H. pose proof (to_Z_bounded q).
  unfold Zwf. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The program: the hash table                                         *)
(* ------------------------------------------------------------------ *)

Definition pstr := PrimString.string.

Fixpoint hloop (s : pstr) (len i h : int) (H : Acc (Zwf 0) (gap len i))
    {struct H} : int :=
  match bdec (i <? len) with
  | left Hi =>
      hloop s len (i + 1) (h * 31 + PrimString.get s i)
        (Acc_inv H (dec_step len i Hi))
  | right _ => h
  end.
Elpi complexity hloop.

(* the bucket of s, among 1024 *)
Definition hash (s : pstr) : int :=
  let len := PrimString.length s in
  (hloop s len 0 0 (Zwf_well_founded 0 (gap len 0))) land 1023.
Elpi complexity hash.

(* Walk a chain from encoded id p: the encoded id of s, or 0. *)
Fixpoint walk (s : pstr) (keys : array pstr) (nxt : array int) (p : int)
    (H : Acc (Zwf 0) (φ p)) {struct H} : int :=
  match bdec (p =? 0) with
  | left _ => 0
  | right _ =>
      match PrimString.compare keys.[p - 1] s with
      | Eq => p
      | _ =>
          let q := nxt.[p - 1] in
          match bdec (q <? p) with
          | left Hq => walk s keys nxt q (Acc_inv H (dec_lt q p Hq))
          | right _ => 0
          end
      end
  end.
Elpi complexity walk.

Record ht := mkht {
  hkeys : array pstr;
  hnxt : array int;
  hhead : array int;
  hcnt : int }.
Elpi complexity ht.
Elpi complexity hkeys.
Elpi complexity hnxt.
Elpi complexity hhead.
Elpi complexity hcnt.

(* the encoded id of s (id + 1), or 0 when s is not in the table *)
Definition lookup (st : ht) (s : pstr) : int :=
  let p := (hhead st).[hash s] in
  walk s (hkeys st) (hnxt st) p (Zwf_well_founded 0 (φ p)).
Elpi complexity lookup.

(* the table with s in it, and the id of s *)
Definition intern (st : ht) (s : pstr) : ht * int :=
  let b := hash s in
  let hb := (hhead st).[b] in
  let p := walk s (hkeys st) (hnxt st) hb (Zwf_well_founded 0 (φ hb)) in
  if p =? 0 then
    let c := hcnt st in
    (mkht (hkeys st).[c <- s] (hnxt st).[c <- hb] (hhead st).[b <- c + 1] (c + 1), c)
  else (st, p - 1).
Elpi complexity intern.

Definition src_at (xf : relation_array) i := subject xf.[i].
Definition kind_at (xf : relation_array) i := relationship_kind xf.[i].
Definition dst_at (xf : relation_array) i := object xf.[i].
Elpi complexity fst.
Elpi complexity snd.
Elpi complexity src_at.
Elpi complexity kind_at.
Elpi complexity dst_at.
Arguments src_at_cost : simpl never.
Arguments dst_at_cost : simpl never.
Arguments kind_at_cost : simpl never.

(* lines i .. n-1: intern both names, record their ids *)
Fixpoint iloop (xf : relation_array) (n i : int) (st : ht) (ia ib : array int)
    (H : Acc (Zwf 0) (gap n i)) {struct H} : ht * array int * array int :=
  match bdec (i <? n) with
  | left Hi =>
      let (st1, a) := intern st (src_at xf i) in
      let (st2, b) := intern st1 (dst_at xf i) in
      iloop xf n (i + 1) st2 ia.[i <- a] ib.[i <- b]
        (Acc_inv H (dec_step n i Hi))
  | right _ => (st, ia, ib)
  end.
Elpi complexity iloop.

(* ------------------------------------------------------------------ *)
(* The program: the packed table and the closure                       *)
(* ------------------------------------------------------------------ *)

(* bit v of row u *)
Definition getbit (T : array int) (W u v : int) : bool :=
  ((T.[u * W + v / 63] >> (v mod 63)) land 1) =? 1.
Elpi complexity getbit.

(* set bit v of row u *)
Definition setbit (T : array int) (W u v : int) : array int :=
  let i := u * W + v / 63 in
  T.[i <- T.[i] lor (1 << (v mod 63))].
Elpi complexity setbit.

(* the edges of lines l .. n-1 *)
Fixpoint eloop (xf : relation_array) (ia ib : array int) (k W n l : int)
    (T : array int) (H : Acc (Zwf 0) (gap n l)) {struct H} : array int :=
  match bdec (l <? n) with
  | left Hl =>
      let a := ia.[l] in
      let b := ib.[l] in
      let T' := match (kind_at xf l) with
                | IsA => setbit (setbit T W a b) W (a + k) (b + k)
                | HasA => setbit (setbit T W a (b + k)) W (a + k) (b + k)
                end in
      eloop xf ia ib k W n (l + 1) T' (Acc_inv H (dec_step n l Hl))
  | right _ => T
  end.
Elpi complexity eloop.

(* words j .. W-1 of row u |= those of row w *)
Fixpoint rowor (T : array int) (W u w j : int) (H : Acc (Zwf 0) (gap W j))
    {struct H} : array int :=
  match bdec (j <? W) with
  | left Hj =>
      rowor T.[u * W + j <- T.[u * W + j] lor T.[w * W + j]] W u w (j + 1)
        (Acc_inv H (dec_step W j Hj))
  | right _ => T
  end.
Elpi complexity rowor.

(* intermediate vertex w, rows u .. N-1 *)
Fixpoint fw_inner (T : array int) (N W w u : int) (H : Acc (Zwf 0) (gap N u))
    {struct H} : array int :=
  match bdec (u <? N) with
  | left Hu =>
      fw_inner (if getbit T W u w
                then rowor T W u w 0 (Zwf_well_founded 0 (gap W 0)) else T)
        N W w (u + 1) (Acc_inv H (dec_step N u Hu))
  | right _ => T
  end.
Elpi complexity fw_inner.

(* intermediate vertices w .. N-1 *)
Fixpoint fw_outer (T : array int) (N W w : int) (H : Acc (Zwf 0) (gap N w))
    {struct H} : array int :=
  match bdec (w <? N) with
  | left Hw =>
      fw_outer (fw_inner T N W w 0 (Zwf_well_founded 0 (gap N 0))) N W (w + 1)
        (Acc_inv H (dec_step N w Hw))
  | right _ => T
  end.
Elpi complexity fw_outer.

(* ------------------------------------------------------------------ *)
(* The program: the queries                                            *)
(* ------------------------------------------------------------------ *)

Fixpoint fill (f : int -> bool) (m j : int) (out : array bool)
    (H : Acc (Zwf 0) (gap m j)) {struct H} : array bool :=
  match bdec (j <? m) with
  | left Hj => fill f m (j + 1) out.[j <- f j] (Acc_inv H (dec_step m j Hj))
  | right _ => out
  end.
Elpi complexity fill.

Definition answer (st : ht) (T : array int) (W k : int) (s1 s2 : pstr)
    (r : relkind) : bool :=
  let a := lookup st s1 in
  let b := lookup st s2 in
  if a =? 0 then false
  else if b =? 0 then false
  else match r with
       | IsA => if a =? b then true else getbit T W (a - 1) (b - 1)
       | HasA => getbit T W (a - 1) (b - 1 + k)
       end.
Elpi complexity answer.

Definition isahasa_impl (xf xq : relation_array) : array bool :=
  let n := PArray.length xf in
  let cap := n + n in
  let st0 := mkht (PArray.make@{Set} cap ""%pstring) (PArray.make@{Set} cap 0)
                  (PArray.make@{Set} 1024 0) 0 in
  let '(st, ia, ib) := iloop xf n 0 st0 (PArray.make@{Set} n 0) (PArray.make@{Set} n 0)
                         (Zwf_well_founded 0 (gap n 0)) in
  let k := hcnt st in
  let N := k + k in
  let W := (N + 62) / 63 in
  let T0 := eloop xf ia ib k W n 0 (PArray.make@{Set} (N * W) 0)
              (Zwf_well_founded 0 (gap n 0)) in
  let T := fw_outer T0 N W 0 (Zwf_well_founded 0 (gap N 0)) in
  let m := PArray.length xq in
  fill (fun j => answer st T W k (src_at xq j) (dst_at xq j) (kind_at xq j)) m 0
    (PArray.make@{Set} m false) (Zwf_well_founded 0 (gap m 0)).
Elpi complexity isahasa_impl.

(* PROOFS *)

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

Lemma alength_bound : forall (t : array int), ((φ (PArray.length t)) <= 4194303)%Z.
Proof.
  intros t. pose proof (leb_length int t) as H.
  rewrite leb_spec, max_length_val in H. exact H.
Qed.

Lemma to_Z_neq : forall x y : int, (φ x) <> (φ y) -> x <> y.
Proof. intros x y H E. apply H. rewrite E. reflexivity. Qed.

Lemma eqb_Z : forall x y : int, (x =? y) = ((φ x) =? (φ y))%Z.
Proof.
  intros x y. destruct (x =? y) eqn:E.
  - apply Uint63.eqb_spec in E. subst. symmetry. apply Z.eqb_refl.
  - symmetry. apply Z.eqb_neq. intro F. apply to_Z_inj in F.
    subst. rewrite Uint63.eqb_refl in E. discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* Bits                                                                *)
(* ------------------------------------------------------------------ *)

Lemma getbit_spec : forall T W u v,
  getbit T W u v = Z.testbit (φ (T.[u * W + v / 63])) ((φ v) mod 63).
Proof.
  intros T W u v. unfold getbit.
  set (x := T.[u * W + v / 63]).
  assert (Hs : (φ (v mod 63)) = ((φ v) mod 63)%Z) by (rewrite mod_spec; reflexivity).
  assert (Hs0 : (0 <= (φ v) mod 63)%Z) by (apply Z.mod_pos_bound; lia).
  pose proof (Z.testbit_spec' (φ x) ((φ v) mod 63) Hs0) as Hb.
  assert (Hy : (φ ((x >> (v mod 63)) land 1)) = (((φ x) / 2 ^ ((φ v) mod 63)) mod 2)%Z).
  { rewrite land_spec', lsr_spec, Hs. change (φ 1) with (Z.ones 1).
    rewrite Z.land_ones by lia. reflexivity. }
  rewrite eqb_Z, Hy, <- Hb. destruct (Z.testbit _ _); reflexivity.
Qed.

Lemma testbit_lor : forall (x y : int) i,
  Z.testbit (φ (x lor y)) i = (Z.testbit (φ x) i || Z.testbit (φ y) i)%bool.
Proof. intros x y i. rewrite lor_spec'. apply Z.lor_spec. Qed.

Lemma testbit_pow : forall (s : int) i, ((φ s) < 63)%Z -> (0 <= i)%Z ->
  Z.testbit (φ (1 << s)) i = ((φ s) =? i)%Z.
Proof.
  intros s i Hs Hi. rewrite lsl_spec. change (φ 1) with 1%Z. rewrite Z.mul_1_l.
  pose proof (to_Z_bounded s) as Bs.
  assert (H2 : (2 ^ (φ s) < 2 ^ 63)%Z) by (apply Z.pow_lt_mono_r; lia).
  rewrite Z.mod_small.
  - apply Z.pow2_bits_eqb. lia.
  - split; [apply Z.pow_nonneg; lia|]. rewrite wB_val.
    change (2 ^ 63)%Z with 9223372036854775808%Z in H2. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Geometry of the packed table                                        *)
(* ------------------------------------------------------------------ *)

(* N rows of W words, W = ceil(N / 63), N*W cells *)
Definition geom (N W : int) : Prop :=
  (φ W) = (((φ N) + 62) / 63)%Z /\ ((φ N) * (φ W) <= 4194303)%Z.

Lemma word_lt : forall N W v, geom N W -> ((φ v) < (φ N))%Z -> ((φ v) / 63 < (φ W))%Z.
Proof. intros N W v [HW _] Hv. rewrite HW. pose proof (to_Z_bounded v). lia. Qed.

Lemma cell_lt : forall N W u j, geom N W -> ((φ u) < (φ N))%Z -> (0 <= j < (φ W))%Z ->
  (0 <= (φ u) * (φ W) + j < (φ N) * (φ W))%Z.
Proof.
  intros N W u j [_ HB] Hu Hj. pose proof (to_Z_bounded u). nia.
Qed.

Lemma cell_spec : forall N W u j, geom N W -> ((φ u) < (φ N))%Z -> ((φ j) < (φ W))%Z ->
  (φ (u * W + j)) = ((φ u) * (φ W) + (φ j))%Z.
Proof.
  intros N W u j G Hu Hj. pose proof (to_Z_bounded j).
  pose proof (cell_lt N W u (φ j) G Hu ltac:(lia)) as Hc.
  destruct G as [_ HB].
  pose proof (to_Z_bounded u). pose proof (to_Z_bounded W).
  rewrite add_spec, mul_spec.
  rewrite (Z.mod_small ((φ u) * (φ W))) by (rewrite wB_val; nia).
  apply Z.mod_small. rewrite wB_val. lia.
Qed.

Lemma div63_spec : forall v : int, (φ (v / 63)) = ((φ v) / 63)%Z.
Proof. intros v. rewrite div_spec. reflexivity. Qed.

Lemma row_unique : forall (W u w j j' : Z), (0 < W)%Z -> (0 <= j < W)%Z -> (0 <= j' < W)%Z ->
  (u * W + j = w * W + j')%Z -> u = w /\ j = j'.
Proof.
  intros W u w j j' HW Hj Hj' E.
  assert (Hu : ((u * W + j) / W)%Z = u).
  { rewrite Z.div_add_l by lia. rewrite Z.div_small by lia. lia. }
  assert (Hw : ((w * W + j') / W)%Z = w).
  { rewrite Z.div_add_l by lia. rewrite Z.div_small by lia. lia. }
  rewrite E in Hu. split; [lia|]. subst. lia.
Qed.

(* reading bit v of row u: the cell and the bit position *)
Lemma getbit_cell : forall N W u v, geom N W -> ((φ u) < (φ N))%Z -> ((φ v) < (φ N))%Z ->
  (φ (u * W + v / 63)) = ((φ u) * (φ W) + (φ v) / 63)%Z.
Proof.
  intros N W u v G Hu Hv. rewrite (cell_spec N W) by (auto; rewrite div63_spec; eapply word_lt; eauto).
  rewrite div63_spec. reflexivity.
Qed.

(* setting a bit *)
Lemma getbit_setbit : forall N W T a b u v, geom N W ->
  (φ (PArray.length T)) = ((φ N) * (φ W))%Z ->
  ((φ a) < (φ N))%Z -> ((φ b) < (φ N))%Z -> ((φ u) < (φ N))%Z -> ((φ v) < (φ N))%Z ->
  (getbit (setbit T W a b) W u v = true <->
   getbit T W u v = true \/ ((φ u) = (φ a) /\ (φ v) = (φ b))).
Proof.
  intros N W T a b u v G HL Ha Hb Hu Hv.
  unfold setbit. rewrite !getbit_spec.
  pose proof (getbit_cell N W u v G Hu Hv) as Cuv.
  pose proof (getbit_cell N W a b G Ha Hb) as Cab.
  pose proof (word_lt N W v G Hv). pose proof (word_lt N W b G Hb).
  pose proof (to_Z_bounded v). pose proof (to_Z_bounded b).
  pose proof (to_Z_bounded u). pose proof (to_Z_bounded a).
  assert (HW : (0 < (φ W))%Z) by lia.
  destruct (Z.eq_dec ((φ u) * (φ W) + (φ v) / 63) ((φ a) * (φ W) + (φ b) / 63)) as [E | E].
  - assert (Ei : u * W + v / 63 = a * W + b / 63) by (apply to_Z_inj; lia).
    rewrite Ei. rewrite aget_set_same.
    2:{ rewrite ltb_spec, HL, Cab. pose proof (cell_lt N W a ((φ b) / 63) G Ha ltac:(lia)). lia. }
    rewrite testbit_lor.
    assert (Hm : (φ (b mod 63)) = ((φ b) mod 63)%Z) by (rewrite mod_spec; reflexivity).
    pose proof (Z.mod_pos_bound (φ v) 63 ltac:(lia)).
    pose proof (Z.mod_pos_bound (φ b) 63 ltac:(lia)).
    rewrite testbit_pow by (rewrite ?Hm; lia).
    rewrite Hm.
    destruct (row_unique (φ W) (φ u) (φ a) ((φ v) / 63) ((φ b) / 63) HW ltac:(lia) ltac:(lia) E)
      as [Eu Ej].
    rewrite <- Ei.
    rewrite orb_true_iff, Z.eqb_eq.
    split; intros [K | K]; auto.
    + right. split; [lia|].
      rewrite (Z.div_mod (φ v) 63), (Z.div_mod (φ b) 63) by lia. lia.
    + right. destruct K as [_ K]. rewrite K. reflexivity.
  - rewrite aget_set_other by (apply to_Z_neq; lia).
    split; [intros K; left; exact K | intros [K | K]; auto].
    destruct K as [K1 K2]. exfalso. apply E. rewrite K1, K2. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Unfolding equations of the loops                                    *)
(* ------------------------------------------------------------------ *)

Lemma rowor_eq : forall T W u w j H,
  rowor T W u w j H =
  match bdec (j <? W) with
  | left Hj =>
      rowor T.[u * W + j <- T.[u * W + j] lor T.[w * W + j]] W u w (j + 1)
        (Acc_inv H (dec_step W j Hj))
  | right _ => T
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma fw_inner_eq : forall T N W w u H,
  fw_inner T N W w u H =
  match bdec (u <? N) with
  | left Hu =>
      fw_inner (if getbit T W u w
                then rowor T W u w 0 (Zwf_well_founded 0 (gap W 0)) else T)
        N W w (u + 1) (Acc_inv H (dec_step N u Hu))
  | right _ => T
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma fw_outer_eq : forall T N W w H,
  fw_outer T N W w H =
  match bdec (w <? N) with
  | left Hw =>
      fw_outer (fw_inner T N W w 0 (Zwf_well_founded 0 (gap N 0))) N W (w + 1)
        (Acc_inv H (dec_step N w Hw))
  | right _ => T
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma eloop_eq : forall xf ia ib k W n l T H,
  eloop xf ia ib k W n l T H =
  match bdec (l <? n) with
  | left Hl =>
      let a := ia.[l] in
      let b := ib.[l] in
      let T' := match (kind_at xf l) with
                | IsA => setbit (setbit T W a b) W (a + k) (b + k)
                | HasA => setbit (setbit T W a (b + k)) W (a + k) (b + k)
                end in
      eloop xf ia ib k W n (l + 1) T' (Acc_inv H (dec_step n l Hl))
  | right _ => T
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma fill_eq : forall f m j out H,
  fill f m j out H =
  match bdec (j <? m) with
  | left Hj => fill f m (j + 1) out.[j <- f j] (Acc_inv H (dec_step m j Hj))
  | right _ => out
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma walk_eq : forall s keys nxt p H,
  walk s keys nxt p H =
  match bdec (p =? 0) with
  | left _ => 0
  | right _ =>
      match PrimString.compare keys.[p - 1] s with
      | Eq => p
      | _ =>
          let q := nxt.[p - 1] in
          match bdec (q <? p) with
          | left Hq => walk s keys nxt q (Acc_inv H (dec_lt q p Hq))
          | right _ => 0
          end
      end
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma iloop_eq : forall xf n i st ia ib H,
  iloop xf n i st ia ib H =
  match bdec (i <? n) with
  | left Hi =>
      let (st1, a) := intern st (src_at xf i) in
      let (st2, b) := intern st1 (dst_at xf i) in
      iloop xf n (i + 1) st2 ia.[i <- a] ib.[i <- b]
        (Acc_inv H (dec_step n i Hi))
  | right _ => (st, ia, ib)
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma ltb_false : forall x y : int, (x <? y) = false -> ((φ y) <= (φ x))%Z.
Proof. intros x y H. rewrite <- Bool.not_true_iff_false, ltb_spec in H. lia. Qed.

(* ------------------------------------------------------------------ *)
(* One row |= another                                                  *)
(* ------------------------------------------------------------------ *)

Lemma rowor_spec : forall N W u w (T0 : array int), geom N W ->
  ((φ u) < (φ N))%Z -> ((φ w) < (φ N))%Z ->
  forall z j T H, gap W j = z -> ((φ j) <= (φ W))%Z ->
  (φ (PArray.length T)) = ((φ N) * (φ W))%Z ->
  (forall j', ((φ j') < (φ j))%Z -> T.[u * W + j'] = T0.[u * W + j'] lor T0.[w * W + j']) ->
  (forall c, (forall j', ((φ j') < (φ j))%Z -> c <> u * W + j') -> T.[c] = T0.[c]) ->
  (φ (PArray.length (rowor T W u w j H))) = ((φ N) * (φ W))%Z /\
  (forall j', ((φ j') < (φ W))%Z ->
     (rowor T W u w j H).[u * W + j'] = T0.[u * W + j'] lor T0.[w * W + j']) /\
  (forall c, (forall j', ((φ j') < (φ W))%Z -> c <> u * W + j') ->
     (rowor T W u w j H).[c] = T0.[c]).
Proof.
  intros N W u w T0 G Hu Hw z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros j T H Hz Hj HL R1 R2.
  rewrite rowor_eq.
  destruct (bdec (j <? W)) as [Hjw | Hjw].
  - pose proof Hjw as Hjw'. rewrite ltb_spec in Hjw'.
    assert (Hj1 : (φ (j + 1)) = ((φ j) + 1)%Z) by sia.
    pose proof (to_Z_bounded j) as Bj. pose proof (to_Z_bounded u). pose proof (to_Z_bounded w).
    assert (HW : (0 < (φ W))%Z) by lia.
    assert (C0 : (φ (u * W + j)) = ((φ u) * (φ W) + (φ j))%Z) by (apply (cell_spec N); auto).
    assert (Cw : (φ (w * W + j)) = ((φ w) * (φ W) + (φ j))%Z) by (apply (cell_spec N); auto).
    assert (Cj : forall j', ((φ j') < (φ W))%Z -> (φ (u * W + j')) = ((φ u) * (φ W) + (φ j'))%Z)
      by (intros; apply (cell_spec N); auto).
    assert (E1 : T.[u * W + j] = T0.[u * W + j]).
    { apply R2. intros j' Hj'. apply to_Z_neq. rewrite C0, Cj by lia. lia. }
    assert (E2 : T.[w * W + j] = T0.[w * W + j]).
    { apply R2. intros j' Hj'. apply to_Z_neq. rewrite Cw, Cj by lia. intro E.
      pose proof (to_Z_bounded j').
      destruct (row_unique (φ W) (φ w) (φ u) (φ j) (φ j') HW ltac:(lia) ltac:(lia) E). lia. }
    assert (Hin : (u * W + j <? PArray.length T) = true).
    { rewrite ltb_spec, HL, C0. pose proof (cell_lt N W u (φ j) G Hu ltac:(lia)). lia. }
    eapply IH; [ | reflexivity | lia | | | ].
    + rewrite <- Hz. apply dec_step. exact Hjw.
    + rewrite alength_set. exact HL.
    + intros j' Hj'. rewrite Hj1 in Hj'.
      destruct (Z.eq_dec (φ j') (φ j)) as [E | E].
      * assert (j' = j) by (apply to_Z_inj; exact E). subst j'.
        rewrite aget_set_same by exact Hin. rewrite E1, E2. reflexivity.
      * rewrite aget_set_other.
        -- apply R1. lia.
        -- apply to_Z_neq. rewrite C0, Cj by lia. lia.
    + intros c Hc. rewrite aget_set_other.
      * apply R2. intros j' Hj'. apply Hc. rewrite Hj1. lia.
      * intro E. apply (Hc j). rewrite Hj1. lia. symmetry. exact E.
  - apply ltb_false in Hjw.
    split; [exact HL|]. split.
    + intros j' Hj'. apply R1. lia.
    + intros c Hc. apply R2. intros j' Hj'. apply Hc. lia.
Qed.

Lemma rowor_bits : forall N W u w (T0 : array int), geom N W ->
  ((φ u) < (φ N))%Z -> ((φ w) < (φ N))%Z ->
  (φ (PArray.length T0)) = ((φ N) * (φ W))%Z ->
  let R := rowor T0 W u w 0 (Zwf_well_founded 0 (gap W 0)) in
  (φ (PArray.length R)) = ((φ N) * (φ W))%Z /\
  forall u' v, ((φ u') < (φ N))%Z -> ((φ v) < (φ N))%Z ->
    getbit R W u' v =
    if ((φ u') =? (φ u))%Z then (getbit T0 W u v || getbit T0 W w v)%bool
    else getbit T0 W u' v.
Proof.
  intros N W u w T0 G Hu Hw HL R.
  destruct (rowor_spec N W u w T0 G Hu Hw _ 0 T0 (Zwf_well_founded 0 (gap W 0))
              eq_refl ltac:(pose proof (to_Z_bounded W); change (φ 0) with 0%Z; lia) HL
              ltac:(intros j' Hj'; change (φ 0) with 0%Z in Hj'; pose proof (to_Z_bounded j'); lia)
              ltac:(intros; reflexivity)) as [RL [R1 R2]].
  fold R in RL, R1, R2.
  split; [exact RL|].
  intros u' v Hu' Hv.
  pose proof (word_lt N W v G Hv) as Hwv.
  rewrite !getbit_spec.
  destruct (Z.eqb_spec (φ u') (φ u)) as [E | E].
  - assert (u' = u) by (apply to_Z_inj; exact E). subst u'.
    rewrite R1 by (rewrite div63_spec; exact Hwv).
    apply testbit_lor.
  - rewrite R2; [reflexivity|].
    intros j' Hj'. apply to_Z_neq.
    rewrite (getbit_cell N W u' v G Hu' Hv), (cell_spec N W u j' G Hu Hj').
    intro F. pose proof (to_Z_bounded j'). pose proof (to_Z_bounded v).
    destruct (row_unique (φ W) (φ u') (φ u) ((φ v) / 63) (φ j')
                ltac:(lia) ltac:(split; [apply Z.div_pos; lia | lia]) ltac:(lia) F).
    lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Floyd-Warshall on relations: paths whose intermediates are below t  *)
(* ------------------------------------------------------------------ *)

Inductive Q (E : Z -> Z -> Prop) (t : Z) : Z -> Z -> Prop :=
| Qe : forall u v, E u v -> Q E t u v
| Qc : forall u w v, (0 <= w < t)%Z -> Q E t u w -> Q E t w v -> Q E t u v.

Lemma Q_mono : forall E t t' u v, (t <= t')%Z -> Q E t u v -> Q E t' u v.
Proof.
  intros E t t' u v Ht HQ. induction HQ.
  - apply Qe. assumption.
  - eapply Qc; eauto. lia.
Qed.

Lemma Q_split : forall E t u v, (0 <= t)%Z -> Q E (t + 1) u v ->
  Q E t u v \/ (Q E t u t /\ Q E t t v).
Proof.
  intros E t u v Ht HQ. induction HQ as [u v He | u w v Hw H1 IH1 H2 IH2].
  - left. apply Qe. exact He.
  - destruct (Z.eq_dec w t) as [-> | Hne].
    + right. split.
      * destruct IH1 as [A | [A _]]; exact A.
      * destruct IH2 as [A | [_ A]]; exact A.
    + assert (Hw' : (0 <= w < t)%Z) by lia.
      destruct IH1 as [A | [A B]], IH2 as [C | [C D]].
      * left. eapply Qc; eauto.
      * right. split; [eapply Qc; eauto | exact D].
      * right. split; [exact A | eapply Qc; eauto].
      * right. split; [exact A | exact D].
Qed.

Lemma Q_step : forall E t u v, (0 <= t)%Z ->
  (Q E (t + 1) u v <-> Q E t u v \/ (Q E t u t /\ Q E t t v)).
Proof.
  intros E t u v Ht. split.
  - apply Q_split. exact Ht.
  - intros [A | [A B]].
    + eapply Q_mono; [ | exact A]. lia.
    + apply Qc with t; [lia | |]; (eapply Q_mono; [ | eassumption]); lia.
Qed.

Lemma Q_zero : forall E u v, Q E 0 u v <-> E u v.
Proof.
  intros E u v. split.
  - intros HQ. induction HQ; [assumption | lia].
  - apply Qe.
Qed.

Lemma Q_tc : forall E t u v, Q E t u v -> clos_trans Z E u v.
Proof.
  intros E t u v HQ. induction HQ.
  - apply t_step. assumption.
  - eapply t_trans; eauto.
Qed.

Lemma tc_bound : forall (E : Z -> Z -> Prop) N,
  (forall u v, E u v -> (0 <= v < N)%Z) ->
  forall u v, clos_trans Z E u v -> (0 <= v < N)%Z.
Proof. intros E N HE u v H. induction H; eauto. Qed.

Lemma tc_Q : forall (E : Z -> Z -> Prop) N,
  (forall u v, E u v -> (0 <= v < N)%Z) ->
  forall u v, clos_trans Z E u v -> Q E N u v.
Proof.
  intros E N HE u v H. induction H as [x y Hxy | x y z H1 IH1 H2 IH2].
  - apply Qe. exact Hxy.
  - apply Qc with y; auto. exact (tc_bound E N HE x y H1).
Qed.

(* ------------------------------------------------------------------ *)
(* The closure loops on the packed table                               *)
(* ------------------------------------------------------------------ *)

Lemma fw_inner_spec : forall N W w (T0 : array int), geom N W -> ((φ w) < (φ N))%Z ->
  (φ (PArray.length T0)) = ((φ N) * (φ W))%Z ->
  forall z u T H, gap N u = z -> ((φ u) <= (φ N))%Z ->
  (φ (PArray.length T)) = ((φ N) * (φ W))%Z ->
  (forall u' v, ((φ u') < (φ N))%Z -> ((φ v) < (φ N))%Z ->
     getbit T W u' v =
     if ((φ u') <? (φ u))%Z
     then (getbit T0 W u' v || (getbit T0 W u' w && getbit T0 W w v))%bool
     else getbit T0 W u' v) ->
  (φ (PArray.length (fw_inner T N W w u H))) = ((φ N) * (φ W))%Z /\
  (forall u' v, ((φ u') < (φ N))%Z -> ((φ v) < (φ N))%Z ->
     getbit (fw_inner T N W w u H) W u' v =
     (getbit T0 W u' v || (getbit T0 W u' w && getbit T0 W w v))%bool).
Proof.
  intros N W w T0 G Hw HL0 z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros u T H Hz Hu HL Inv.
  rewrite fw_inner_eq.
  destruct (bdec (u <? N)) as [Hun | Hun].
  - pose proof Hun as Hun'. rewrite ltb_spec in Hun'.
    assert (Hu1 : (φ (u + 1)) = ((φ u) + 1)%Z) by sia.
    assert (Huw : getbit T W u w = getbit T0 W u w).
    { rewrite Inv by lia. rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity. }
    eapply IH; [ | reflexivity | lia | | ].
    + rewrite <- Hz. apply dec_step. exact Hun.
    + destruct (getbit T W u w); [ | exact HL].
      exact (proj1 (rowor_bits N W u w T G Hun' Hw HL)).
    + intros u' v Hu' Hv. rewrite Hu1.
      destruct (getbit T W u w) eqn:Eb.
      * rewrite (proj2 (rowor_bits N W u w T G Hun' Hw HL)) by assumption.
        destruct (Z.eqb_spec (φ u') (φ u)) as [E | E].
        -- assert (u' = u) by (apply to_Z_inj; exact E). subst u'.
           rewrite (proj2 (Z.ltb_lt _ _)) by lia.
           rewrite Inv by lia. rewrite (proj2 (Z.ltb_ge (φ u) (φ u))) by lia.
           rewrite Inv by lia. rewrite <- Huw.
           destruct ((φ w) <? (φ u))%Z;
             destruct (getbit T0 W u v), (getbit T0 W w v), (getbit T0 W w w); reflexivity.
        -- rewrite Inv by lia.
           destruct (Z.ltb_spec (φ u') (φ u)), (Z.ltb_spec (φ u') ((φ u) + 1)); try lia;
             reflexivity.
      * rewrite Inv by lia.
        destruct (Z.eqb_spec (φ u') (φ u)) as [E | E].
        -- assert (u' = u) by (apply to_Z_inj; exact E). subst u'.
           rewrite (proj2 (Z.ltb_ge (φ u) (φ u))) by lia.
           rewrite (proj2 (Z.ltb_lt (φ u) ((φ u) + 1))) by lia.
           rewrite <- Huw. destruct (getbit T0 W u v); reflexivity.
        -- destruct (Z.ltb_spec (φ u') (φ u)), (Z.ltb_spec (φ u') ((φ u) + 1)); try lia;
             reflexivity.
  - apply ltb_false in Hun.
    split; [exact HL|].
    intros u' v Hu' Hv. rewrite Inv by assumption.
    rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
Qed.

Lemma fw_outer_spec : forall (E : Z -> Z -> Prop) N W, geom N W ->
  forall z w T H, gap N w = z -> ((φ w) <= (φ N))%Z ->
  (φ (PArray.length T)) = ((φ N) * (φ W))%Z ->
  (forall u v, ((φ u) < (φ N))%Z -> ((φ v) < (φ N))%Z ->
     (getbit T W u v = true <-> Q E (φ w) (φ u) (φ v))) ->
  (φ (PArray.length (fw_outer T N W w H))) = ((φ N) * (φ W))%Z /\
  (forall u v, ((φ u) < (φ N))%Z -> ((φ v) < (φ N))%Z ->
     (getbit (fw_outer T N W w H) W u v = true <-> Q E (φ N) (φ u) (φ v))).
Proof.
  intros E N W G z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros w T H Hz Hw HL Inv.
  rewrite fw_outer_eq.
  destruct (bdec (w <? N)) as [Hwn | Hwn].
  - pose proof Hwn as Hwn'. rewrite ltb_spec in Hwn'.
    assert (Hw1 : (φ (w + 1)) = ((φ w) + 1)%Z) by sia.
    destruct (fw_inner_spec N W w T G Hwn' HL _ 0 T (Zwf_well_founded 0 (gap N 0))
                eq_refl ltac:(pose proof (to_Z_bounded N); change (φ 0) with 0%Z; lia) HL
                ltac:(intros u' v _ _; change (φ 0) with 0%Z;
                      rewrite (proj2 (Z.ltb_ge _ _)) by (pose proof (to_Z_bounded u'); lia);
                      reflexivity))
      as [L1 B1].
    eapply IH; [ | reflexivity | lia | exact L1 | ].
    + rewrite <- Hz. apply dec_step. exact Hwn.
    + intros u v Hu Hv. rewrite B1 by assumption. rewrite Hw1.
      rewrite Q_step by (pose proof (to_Z_bounded w); lia).
      rewrite orb_true_iff, andb_true_iff, !Inv by assumption. tauto.
  - apply ltb_false in Hwn.
    assert (Ew : (φ N) = (φ w)) by lia.
    split; [exact HL|]. intros u v Hu Hv. rewrite Ew. apply Inv; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* The layered graph: is-a / has-a as reachability                     *)
(* ------------------------------------------------------------------ *)

Section Layered.
  Local Open Scope Z_scope.

  (* k ids; ei a b / eh a b: a column_given is-a / has-a line from id a to id b *)
  Variable k : Z.
  Variables ei eh : Z -> Z -> Prop.
  Hypothesis Hei : forall a b, ei a b -> (0 <= a < k /\ 0 <= b < k)%Z.
  Hypothesis Heh : forall a b, eh a b -> (0 <= a < k /\ 0 <= b < k)%Z.

  Definition ea (a b : Z) : Prop := ei a b \/ eh a b.

  (* vertex a: no has-a step yet; vertex a + k: a has-a step used *)
  Definition Elay (u v : Z) : Prop :=
    ei u v \/ eh u (v - k) \/ ea (u - k) (v - k).

  Definition Hrel (x z : Z) : Prop :=
    exists y y', clos_refl_trans Z ei x y /\ eh y y' /\ clos_refl_trans Z ea y' z.

  Definition Mlay (u v : Z) : Prop :=
    (0 <= u < k /\ 0 <= v < k /\ clos_refl_trans Z ei u v)%Z \/
    (0 <= u < k /\ k <= v < k + k /\ Hrel u (v - k))%Z \/
    (k <= u < k + k /\ k <= v < k + k /\ clos_refl_trans Z ea (u - k) (v - k))%Z.

  Lemma Hea : forall a b, ea a b -> (0 <= a < k /\ 0 <= b < k)%Z.
  Proof. intros a b [H | H]; auto. Qed.

  Lemma Elay_bound : forall u v, Elay u v -> (0 <= v < k + k)%Z.
  Proof.
    intros u v [H | [H | H]].
    - apply Hei in H. lia.
    - apply Heh in H. lia.
    - apply Hea in H. lia.
  Qed.

  Lemma Elay_M : forall u v, Elay u v -> Mlay u v.
  Proof.
    intros u v [H | [H | H]].
    - left. pose proof (Hei _ _ H). repeat split; try lia. apply rt_step. exact H.
    - right; left. pose proof (Heh _ _ H). repeat split; try lia.
      exists u, (v - k)%Z. split; [apply rt_refl|]. split; [exact H | apply rt_refl].
    - right; right. pose proof (Hea _ _ H). repeat split; try lia. apply rt_step. exact H.
  Qed.

  Lemma ei_ea : forall x y, clos_refl_trans Z ei x y -> clos_refl_trans Z ea x y.
  Proof.
    intros x y H. induction H.
    - apply rt_step. left. assumption.
    - apply rt_refl.
    - eapply rt_trans; eauto.
  Qed.

  Lemma Mlay_trans : forall u w v, Mlay u w -> Mlay w v -> Mlay u v.
  Proof.
    intros u w v [A | [A | A]] [B | [B | B]];
      destruct A as (A1 & A2 & A), B as (B1 & B2 & B); try lia.
    - left. repeat split; try lia. eapply rt_trans; eauto.
    - right; left. repeat split; try lia.
      destruct B as (y & y' & C1 & C2 & C3). exists y, y'.
      split; [eapply rt_trans; eauto | split; assumption].
    - right; left. repeat split; try lia.
      destruct A as (y & y' & C1 & C2 & C3). exists y, y'.
      split; [assumption | split; [assumption | eapply rt_trans; eauto]].
    - right; right. repeat split; try lia. eapply rt_trans; eauto.
  Qed.

  Lemma tc_M : forall u v, clos_trans Z Elay u v -> Mlay u v.
  Proof.
    intros u v H. induction H.
    - apply Elay_M. assumption.
    - eapply Mlay_trans; eauto.
  Qed.

  Lemma isa_tc : forall x y, clos_refl_trans Z ei x y -> x = y \/ clos_trans Z Elay x y.
  Proof.
    intros x y H. induction H as [x y H | x | x y z H1 IH1 H2 IH2].
    - right. apply t_step. left. exact H.
    - left. reflexivity.
    - destruct IH1 as [-> | A], IH2 as [-> | B]; auto.
      right. eapply t_trans; eauto.
  Qed.

  Lemma any_tc : forall x y, clos_refl_trans Z ea x y ->
    x = y \/ clos_trans Z Elay (x + k) (y + k).
  Proof.
    intros x y H. induction H as [x y H | x | x y z H1 IH1 H2 IH2].
    - right. apply t_step. right; right.
      replace (x + k - k)%Z with x by lia. replace (y + k - k)%Z with y by lia. exact H.
    - left. reflexivity.
    - destruct IH1 as [-> | A], IH2 as [-> | B]; auto.
      right. eapply t_trans; eauto.
  Qed.

  Lemma H_tc : forall x z, Hrel x z -> clos_trans Z Elay x (z + k).
  Proof.
    intros x z (y & y' & A & B & C).
    assert (Ey : clos_trans Z Elay y (y' + k)).
    { apply t_step. right; left. replace (y' + k - k)%Z with y' by lia. exact B. }
    destruct (isa_tc x y A) as [-> | A'], (any_tc y' z C) as [-> | C'].
    - exact Ey.
    - eapply t_trans; eauto.
    - eapply t_trans; eauto.
    - eapply t_trans; [exact A' | eapply t_trans; eauto].
  Qed.

  Lemma first_has : forall x y, clos_refl_trans Z ea x y ->
    clos_refl_trans Z ei x y \/
    exists a a', clos_refl_trans Z ei x a /\ eh a a' /\ clos_refl_trans Z ea a' y.
  Proof.
    intros x y H. apply clos_rt_rt1n_iff in H.
    induction H as [x | x w y H1 H2 IH].
    - left. apply rt_refl.
    - destruct H1 as [H1 | H1].
      + destruct IH as [A | (a & a' & A & B & C)].
        * left. eapply rt_trans; [apply rt_step; exact H1 | exact A].
        * right. exists a, a'. split; [eapply rt_trans; [apply rt_step; exact H1 | exact A] |].
          split; assumption.
      + right. exists x, w. split; [apply rt_refl|]. split; [exact H1|].
        apply clos_rt_rt1n_iff. exact H2.
  Qed.

  Lemma Hrel_iff : forall x z, Hrel x z <->
    exists y y', clos_refl_trans Z ea x y /\ eh y y' /\ clos_refl_trans Z ea y' z.
  Proof.
    intros x z. split.
    - intros (y & y' & A & B & C). exists y, y'. split; [apply ei_ea; exact A|]. auto.
    - intros (y & y' & A & B & C).
      destruct (first_has x y A) as [A' | (a & a' & A1 & A2 & A3)].
      + exists y, y'. auto.
      + exists a, a'. split; [exact A1|]. split; [exact A2|].
        eapply rt_trans; [exact A3|]. eapply rt_trans; [apply rt_step; right; exact B | exact C].
  Qed.

  Lemma isa_iff : forall x y, (0 <= x < k)%Z -> (0 <= y < k)%Z ->
    (x = y \/ clos_trans Z Elay x y <-> clos_refl_trans Z ei x y).
  Proof.
    intros x y Hx Hy. split.
    - intros [-> | H]; [apply rt_refl|].
      destruct (tc_M x y H) as [(_ & _ & A) | [(_ & A & _) | (A & _ & _)]]; auto; lia.
    - apply isa_tc.
  Qed.

  Lemma has_iff : forall x z, (0 <= x < k)%Z -> (0 <= z < k)%Z ->
    (clos_trans Z Elay x (z + k) <-> Hrel x z).
  Proof.
    intros x z Hx Hz. split.
    - intros H.
      destruct (tc_M x (z + k) H) as [(_ & A & _) | [(_ & _ & A) | (A & _ & _)]];
        try lia.
      replace (z + k - k)%Z with z in A by lia. exact A.
    - apply H_tc.
  Qed.

End Layered.

(* ------------------------------------------------------------------ *)
(* Primitive strings and the math strings they represent               *)
(* ------------------------------------------------------------------ *)

Fixpoint smk (l : list int) : String.string :=
  match l with
  | nil => EmptyString
  | c :: r => String.String (ascii_of_N (Z.to_N (φ c))) (smk r)
  end.

(* the math string a primitive string represents *)
Definition to_math (x : pstr) : String.string := smk (PrimStringAxioms.to_list x).

Lemma smk_get : forall l k,
  String.get k (smk l) = option_map (fun c => ascii_of_N (Z.to_N (φ c))) (nth_error l k).
Proof. induction l as [| c l IH]; intros [| k]; simpl; auto. Qed.

Lemma str_get_none : forall s k, (String.length s <= k)%nat -> String.get k s = None.
Proof.
  induction s as [| c s IH]; intros [| k] Hk; simpl in *; auto; try lia.
  apply IH. lia.
Qed.

Lemma str_ext : forall s1 s2 : String.string,
  (forall k, String.get k s1 = String.get k s2) -> s1 = s2.
Proof.
  induction s1 as [| c1 s1 IH]; intros [| c2 s2] H.
  - reflexivity.
  - specialize (H 0%nat). discriminate.
  - specialize (H 0%nat). discriminate.
  - pose proof (H 0%nat) as H0. simpl in H0. injection H0 as ->.
    f_equal. apply IH. intros k. exact (H (S k)).
Qed.

Lemma repr_to_math : forall (x : pstr) (X : String.string), repr x X -> X = to_math x.
Proof.
  intros x X [Hl Hc]. apply str_ext. intros k. unfold to_math. rewrite smk_get.
  pose proof (PrimStringAxioms.length_spec x) as Hls.
  pose proof (to_Z_bounded (PrimString.length x)) as Bl.
  destruct (Nat.lt_ge_cases k (String.length X)) as [Hk | Hk].
  - destruct (Hc k Hk) as (c & Hg & Hr). rewrite Hg.
    assert (Hk' : (φ (of_Z (Z.of_nat k))) = Z.of_nat k).
    { rewrite of_Z_spec. apply Z.mod_small. lia. }
    destruct (PString.get_spec_in_bounds x (of_Z (Z.of_nat k)) ltac:(lia)) as [_ Hn].
    rewrite Hk', Nat2Z.id in Hn.
    assert (Hn' : @nth_error int (PrimStringAxioms.to_list x) k
                  = Some (PrimString.get x (of_Z (Z.of_nat k)))) by exact Hn.
    rewrite Hn'. simpl. f_equal.
    unfold repr, repr_uint in Hr. rewrite Hr. symmetry. apply ascii_N_embedding.
  - rewrite str_get_none by exact Hk.
    assert (Hn : @nth_error int (PrimStringAxioms.to_list x) k = None)
      by (apply nth_error_None;
          change (@List.length PrimString.char63 (PrimStringAxioms.to_list x) <= k)%nat; lia).
    rewrite Hn. reflexivity.
Qed.

Lemma char_valid_bound : forall c : int, PrimStringAxioms.char63_valid c -> ((φ c) < 256)%Z.
Proof.
  intros c H. unfold PrimStringAxioms.char63_valid in H.
  assert (E : (φ (PrimInt63.land c 255)) = (φ c)) by (rewrite H; reflexivity).
  change (PrimInt63.land c 255) with (c land 255) in E.
  rewrite land_spec' in E. change (φ 255) with (Z.ones 8) in E.
  rewrite Z.land_ones in E by lia.
  pose proof (Z.mod_pos_bound (φ c) (2 ^ 8) ltac:(lia)). rewrite E in *. lia.
Qed.

Lemma smk_inj : forall l1 l2,
  Forall PrimStringAxioms.char63_valid l1 -> Forall PrimStringAxioms.char63_valid l2 ->
  smk l1 = smk l2 -> l1 = l2.
Proof.
  induction l1 as [| c1 l1 IH]; intros [| c2 l2] V1 V2 H; simpl in H; try discriminate.
  - reflexivity.
  - inversion V1 as [| ? ? V1c V1r]; subst. inversion V2 as [| ? ? V2c V2r]; subst.
    injection H as Hc Hr.
    apply char_valid_bound in V1c. apply char_valid_bound in V2c.
    pose proof (to_Z_bounded c1). pose proof (to_Z_bounded c2).
    assert (E : Z.to_N (φ c1) = Z.to_N (φ c2)).
    { rewrite <- (N_ascii_embedding (Z.to_N (φ c1))) by lia.
      rewrite <- (N_ascii_embedding (Z.to_N (φ c2))) by lia.
      rewrite Hc. reflexivity. }
    f_equal.
    + apply to_Z_inj. lia.
    + apply IH; assumption.
Qed.

Lemma to_math_inj : forall x y : pstr, to_math x = to_math y -> x = y.
Proof.
  intros x y H. apply PString.to_list_inj. apply smk_inj; try apply PrimStringAxioms.to_list_char63_valid.
  exact H.
Qed.

(* reading the input arrays *)
Lemma repr_arr_str : forall (xa : array pstr) (la : list String.string), repr xa la ->
  (φ (PArray.length xa)) = Z.of_nat (List.length la) /\
  forall l : nat, (l < List.length la)%nat ->
    nth_error la l = Some (to_math xa.[of_Z (Z.of_nat l)]).
Proof.
  intros xa la [Hl Hc]. split; [symmetry; exact Hl|].
  intros l Hlt. destruct (Hc l Hlt) as (m & Hm & Hr).
  rewrite Hm. f_equal. apply repr_to_math. exact Hr.
Qed.

Lemma repr_arr_rel : forall (xa : array relkind) (la : list relkind), repr xa la ->
  (φ (PArray.length xa)) = Z.of_nat (List.length la) /\
  forall l : nat, (l < List.length la)%nat ->
    nth_error la l = Some xa.[of_Z (Z.of_nat l)].
Proof.
  intros xa la [Hl Hc]. split; [symmetry; exact Hl|].
  intros l Hlt. destruct (Hc l Hlt) as (m & Hm & Hr).
  rewrite Hm. f_equal. symmetry. exact Hr.
Qed.

(* ------------------------------------------------------------------ *)
(* The hash table                                                      *)
(* ------------------------------------------------------------------ *)

Lemma plength_set : forall (t : array pstr) (i : int) (b : pstr),
  PArray.length t.[i <- b] = PArray.length t.
Proof. intros t i b. exact (length_set pstr t i b). Qed.

Lemma pget_set_same : forall (t : array pstr) (i : int) (b : pstr),
  (i <? PArray.length t) = true -> t.[i <- b].[i] = b.
Proof. intros t i b H. exact (get_set_same pstr t i b H). Qed.

Lemma pget_set_other : forall (t : array pstr) (i j : int) (b : pstr),
  i <> j -> t.[i <- b].[j] = t.[j].
Proof. intros t i j b H. exact (get_set_other pstr t i j b H). Qed.

Lemma pred_spec : forall p : int, p <> 0 -> (φ (p - 1)) = ((φ p) - 1)%Z.
Proof.
  intros p Hp. assert ((φ p) <> 0%Z) by (intro E; apply Hp; apply to_Z_inj; exact E).
  pose proof (to_Z_bounded p). rewrite sub_spec. change (φ 1) with 1%Z.
  apply Z.mod_small. lia.
Qed.

Lemma succ_spec : forall c : int, ((φ c) < 4194303)%Z -> (φ (c + 1)) = ((φ c) + 1)%Z.
Proof.
  intros c Hc. pose proof (to_Z_bounded c). rewrite add_spec. change (φ 1) with 1%Z.
  apply Z.mod_small. rewrite wB_val. lia.
Qed.

Lemma hash_bound : forall s, ((φ (hash s)) < 1024)%Z.
Proof.
  intros s. unfold hash. rewrite land_spec'. change (φ 1023) with (Z.ones 10).
  rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

(* id j is on the chain starting at encoded id p *)
Inductive inS (nxt : array int) : int -> int -> Prop :=
| inS_here : forall p, p <> 0 -> inS nxt p (p - 1)
| inS_next : forall p j, p <> 0 -> inS nxt (nxt.[p - 1]) j -> inS nxt p j.

Lemma inS_lt : forall nxt c p j, inS nxt p j ->
  (forall j', ((φ j') < c)%Z -> ((φ (nxt.[j'])) <= (φ j'))%Z) ->
  ((φ p) <= c)%Z -> ((φ j) < (φ p))%Z.
Proof.
  intros nxt c p j H Hn. induction H as [p Hp | p j Hp H IH]; intros Hpc.
  - rewrite pred_spec by exact Hp. lia.
  - pose proof (pred_spec p Hp) as E.
    assert ((φ p) <> 0%Z) by (intro F; apply Hp; apply to_Z_inj; exact F).
    pose proof (to_Z_bounded p).
    pose proof (Hn (p - 1) ltac:(lia)) as Hle.
    pose proof (IH ltac:(lia)). lia.
Qed.

Lemma inS_lift : forall nxt nxt' c p j, inS nxt p j ->
  (forall j', ((φ j') < c)%Z -> ((φ (nxt.[j'])) <= (φ j'))%Z) ->
  (forall j', ((φ j') < c)%Z -> nxt'.[j'] = nxt.[j']) ->
  ((φ p) <= c)%Z -> inS nxt' p j.
Proof.
  intros nxt nxt' c p j H Hn Heq. induction H as [p Hp | p j Hp H IH]; intros Hpc.
  - apply inS_here. exact Hp.
  - pose proof (pred_spec p Hp) as E.
    assert ((φ p) <> 0%Z) by (intro F; apply Hp; apply to_Z_inj; exact F).
    pose proof (to_Z_bounded p).
    apply inS_next; [exact Hp|].
    rewrite Heq by lia. apply IH.
    pose proof (Hn (p - 1) ltac:(lia)). lia.
Qed.

Lemma walk_spec : forall s keys nxt c,
  (forall j', ((φ j') < c)%Z -> ((φ (nxt.[j'])) <= (φ j'))%Z) ->
  forall z p H, (φ p) = z -> ((φ p) <= c)%Z ->
  (walk s keys nxt p H = 0 /\ forall j, inS nxt p j -> keys.[j] <> s) \/
  (walk s keys nxt p H <> 0 /\ inS nxt p (walk s keys nxt p H - 1) /\
   keys.[walk s keys nxt p H - 1] = s).
Proof.
  intros s keys nxt c Hn z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros p H Hz Hpc. rewrite walk_eq.
  destruct (bdec (p =? 0)) as [Hp | Hp].
  - apply Uint63.eqb_spec in Hp. subst p. left. split; [reflexivity|].
    intros j Hj. inversion Hj; contradiction.
  - assert (Hp' : p <> 0) by (intro E; subst; rewrite Uint63.eqb_refl in Hp; discriminate).
    pose proof (pred_spec p Hp') as E.
    assert ((φ p) <> 0%Z) by (intro F; apply Hp'; apply to_Z_inj; exact F).
    pose proof (to_Z_bounded p).
    destruct (PrimString.compare keys.[p - 1] s) eqn:C; cbv zeta.
    + right. split; [exact Hp'|]. split.
      * apply inS_here. exact Hp'.
      * apply PString.compare_eq. exact C.
    + assert (Hne : keys.[p - 1] <> s)
        by (intro F; rewrite F, PString.compare_refl in C; discriminate).
      pose proof (Hn (p - 1) ltac:(lia)) as Hq.
      destruct (bdec (nxt.[p - 1] <? p)) as [Hlt | Hlt].
      * destruct (IH (φ (nxt.[p - 1])) ltac:(rewrite <- Hz; apply dec_lt; exact Hlt)
                    (nxt.[p - 1]) (Acc_inv H (dec_lt (nxt.[p - 1]) p Hlt)) eq_refl
                    ltac:(lia)) as [[A B] | [A [B D]]].
        -- left. split; [exact A|]. intros j Hj. inversion Hj; subst.
           ++ exact Hne.
           ++ apply B. assumption.
        -- right. split; [exact A|]. split; [apply inS_next; assumption | exact D].
      * apply ltb_false in Hlt. lia.
    + assert (Hne : keys.[p - 1] <> s)
        by (intro F; rewrite F, PString.compare_refl in C; discriminate).
      pose proof (Hn (p - 1) ltac:(lia)) as Hq.
      destruct (bdec (nxt.[p - 1] <? p)) as [Hlt | Hlt].
      * destruct (IH (φ (nxt.[p - 1])) ltac:(rewrite <- Hz; apply dec_lt; exact Hlt)
                    (nxt.[p - 1]) (Acc_inv H (dec_lt (nxt.[p - 1]) p Hlt)) eq_refl
                    ltac:(lia)) as [[A B] | [A [B D]]].
        -- left. split; [exact A|]. intros j Hj. inversion Hj; subst.
           ++ exact Hne.
           ++ apply B. assumption.
        -- right. split; [exact A|]. split; [apply inS_next; assumption | exact D].
      * apply ltb_false in Hlt. lia.
Qed.

Record HTinv (st : ht) (cap : int) : Prop := {
  hi_cap : ((φ cap) <= 4194303)%Z;
  hi_lk : (φ (PArray.length (hkeys st))) = (φ cap);
  hi_ln : (φ (PArray.length (hnxt st))) = (φ cap);
  hi_lh : (φ (PArray.length (hhead st))) = 1024%Z;
  hi_cnt : ((φ (hcnt st)) <= (φ cap))%Z;
  hi_nxt : forall j, ((φ j) < (φ (hcnt st)))%Z -> ((φ ((hnxt st).[j])) <= (φ j))%Z;
  hi_head : forall b, ((φ b) < 1024)%Z -> ((φ ((hhead st).[b])) <= (φ (hcnt st)))%Z;
  hi_chain : forall j, ((φ j) < (φ (hcnt st)))%Z ->
               inS (hnxt st) ((hhead st).[hash ((hkeys st).[j])]) j;
  hi_inj : forall j1 j2, ((φ j1) < (φ (hcnt st)))%Z -> ((φ j2) < (φ (hcnt st)))%Z ->
             (hkeys st).[j1] = (hkeys st).[j2] -> j1 = j2 }.

Lemma lookup_spec : forall st cap s, HTinv st cap ->
  (lookup st s <> 0 -> ((φ (lookup st s - 1)) < (φ (hcnt st)))%Z /\
                       (hkeys st).[lookup st s - 1] = s) /\
  ((exists j, ((φ j) < (φ (hcnt st)))%Z /\ (hkeys st).[j] = s) -> lookup st s <> 0).
Proof.
  intros st cap s I. unfold lookup.
  set (p := (hhead st).[hash s]).
  assert (Hp : ((φ p) <= (φ (hcnt st)))%Z) by (apply (hi_head _ _ I); apply hash_bound).
  destruct (walk_spec s (hkeys st) (hnxt st) (φ (hcnt st)) (hi_nxt _ _ I) _ p
              (Zwf_well_founded 0 (φ p)) eq_refl Hp) as [[A B] | [A [B D]]].
  - split; [intro F; contradiction|].
    intros (j & Hj & Hk). exfalso.
    pose proof (hi_chain _ _ I j Hj) as Hc. rewrite Hk in Hc. fold p in Hc.
    exact (B j Hc Hk).
  - split; [|intros _; exact A].
    intros _. split; [|exact D].
    pose proof (inS_lt _ _ _ _ B (hi_nxt _ _ I) Hp). lia.
Qed.

Lemma intern_spec : forall st cap s st' id, HTinv st cap ->
  ((φ (hcnt st)) < (φ cap))%Z -> intern st s = (st', id) ->
  HTinv st' cap /\ ((φ id) < (φ (hcnt st')))%Z /\ (hkeys st').[id] = s /\
  ((φ (hcnt st)) <= (φ (hcnt st')) <= (φ (hcnt st)) + 1)%Z /\
  (forall j, ((φ j) < (φ (hcnt st)))%Z -> (hkeys st').[j] = (hkeys st).[j]) /\
  (forall j, ((φ j) < (φ (hcnt st')))%Z -> ((φ j) < (φ (hcnt st)))%Z \/ (hkeys st').[j] = s).
Proof.
  intros st cap s st' id I Hroom Hint.
  pose proof I as I'.
  destruct I' as [Icap Ilk Iln Ilh Icnt Inxt Ihead Ichain Iinj].
  destruct st as [keys nxt head c]. simpl in *.
  unfold intern in Hint. simpl in Hint.
  set (b := hash s) in *. set (hb := head.[b]) in *.
  assert (Hb : ((φ b) < 1024)%Z) by apply hash_bound.
  assert (Hhb : ((φ hb) <= (φ c))%Z) by (apply Ihead; exact Hb).
  destruct (walk_spec s keys nxt (φ c) Inxt _ hb (Zwf_well_founded 0 (φ hb)) eq_refl Hhb)
    as [[A B] | [A [B D]]].
  - rewrite A in Hint. simpl in Hint. injection Hint as <- <-.
    pose proof (to_Z_bounded c) as Bc.
    assert (Hc1 : (φ (c + 1)) = ((φ c) + 1)%Z) by (apply succ_spec; lia).
    assert (Hck : (c <? PArray.length keys) = true) by (rewrite ltb_spec; lia).
    assert (Hcn : (c <? PArray.length nxt) = true) by (rewrite ltb_spec; lia).
    assert (Hbh : (b <? PArray.length head) = true) by (rewrite ltb_spec; lia).
    (* the old ids keep their key and their next pointer *)
    assert (Kold : forall j, ((φ j) < (φ c))%Z -> keys.[c <- s].[j] = keys.[j])
      by (intros j Hj; apply pget_set_other; apply to_Z_neq; lia).
    assert (Nold : forall j, ((φ j) < (φ c))%Z -> nxt.[c <- hb].[j] = nxt.[j])
      by (intros j Hj; apply aget_set_other; apply to_Z_neq; lia).
    (* s is new *)
    assert (Snew : forall j, ((φ j) < (φ c))%Z -> keys.[j] <> s).
    { intros j Hj Hk. apply (B j); [|exact Hk].
      pose proof (Ichain j Hj) as Hc. rewrite Hk in Hc. exact Hc. }
    assert (Hsplit : forall j, ((φ j) < (φ (c + 1)))%Z -> ((φ j) < (φ c))%Z \/ j = c).
    { intros j Hj. rewrite Hc1 in Hj. destruct (Z.eq_dec (φ j) (φ c)) as [E | E].
      - right. apply to_Z_inj. exact E.
      - left. lia. }
    split; [ | split; [ | split; [ | split; [ | split]]]]; simpl.
    + constructor; simpl.
      * exact Icap.
      * rewrite plength_set. exact Ilk.
      * rewrite alength_set. exact Iln.
      * rewrite alength_set. exact Ilh.
      * lia.
      * intros j Hj. destruct (Hsplit j Hj) as [Hj' | ->].
        -- rewrite Nold by exact Hj'. pose proof (Inxt j Hj'). lia.
        -- rewrite aget_set_same by exact Hcn. lia.
      * intros b' Hb'. destruct (Z.eq_dec (φ b') (φ b)) as [E | E].
        -- assert (b' = b) by (apply to_Z_inj; exact E). subst b'.
           rewrite aget_set_same by exact Hbh. lia.
        -- rewrite aget_set_other by (apply to_Z_neq; lia). pose proof (Ihead b' Hb'). lia.
      * intros j Hj. destruct (Hsplit j Hj) as [Hj' | ->].
        -- rewrite Kold by exact Hj'.
           assert (Lift : forall p, ((φ p) <= (φ c))%Z -> inS nxt p j -> inS nxt.[c <- hb] p j)
             by (intros p Hp HS; apply (inS_lift nxt _ (φ c) p j HS Inxt Nold Hp)).
           destruct (Z.eq_dec (φ (hash keys.[j])) (φ b)) as [E | E].
           ++ assert (Eh : hash keys.[j] = b) by (apply to_Z_inj; exact E).
              rewrite Eh, aget_set_same by exact Hbh.
              apply inS_next; [apply to_Z_neq; lia|].
              replace (c + 1 - 1) with c by (apply to_Z_inj; rewrite pred_spec by (apply to_Z_neq; lia); lia).
              rewrite aget_set_same by exact Hcn.
              apply Lift; [exact Hhb|]. pose proof (Ichain j Hj') as Hc. rewrite Eh in Hc. exact Hc.
           ++ rewrite aget_set_other by (apply to_Z_neq; lia).
              apply Lift; [apply Ihead; apply hash_bound | apply Ichain; exact Hj'].
        -- rewrite pget_set_same by exact Hck. fold b. rewrite aget_set_same by exact Hbh.
           assert (Ec : c + 1 - 1 = c)
             by (apply to_Z_inj; rewrite pred_spec by (apply to_Z_neq; lia); lia).
           pose proof (inS_here nxt.[c <- hb] (c + 1) ltac:(apply to_Z_neq; lia)) as Hh.
           rewrite Ec in Hh. exact Hh.
      * intros j1 j2 Hj1 Hj2 Hk.
        destruct (Hsplit j1 Hj1) as [H1 | ->], (Hsplit j2 Hj2) as [H2 | ->].
        -- rewrite !Kold in Hk by assumption. apply Iinj; assumption.
        -- rewrite (Kold j1 H1) in Hk. rewrite pget_set_same in Hk by exact Hck.
           exfalso. exact (Snew j1 H1 Hk).
        -- rewrite (Kold j2 H2) in Hk. rewrite pget_set_same in Hk by exact Hck.
           exfalso. exact (Snew j2 H2 (eq_sym Hk)).
        -- reflexivity.
    + lia.
    + apply pget_set_same. exact Hck.
    + lia.
    + exact Kold.
    + intros j Hj. destruct (Hsplit j Hj) as [Hj' | ->]; [left; exact Hj'|].
      right. apply pget_set_same. exact Hck.
  - assert (Hw : (walk s keys nxt hb (Zwf_well_founded 0 (φ hb)) =? 0) = false).
    { destruct (walk s keys nxt hb (Zwf_well_founded 0 (φ hb)) =? 0) eqn:E; [|reflexivity].
      apply Uint63.eqb_spec in E. contradiction. }
    rewrite Hw in Hint. injection Hint as <- <-. simpl.
    pose proof (inS_lt _ _ _ _ B Inxt Hhb).
    split; [exact I|]. split; [lia|]. split; [exact D|]. split; [lia|].
    split; [reflexivity|]. intros j Hj. left. exact Hj.
Qed.

(* ------------------------------------------------------------------ *)
(* Interning every name                                                *)
(* ------------------------------------------------------------------ *)

Definition LineInv (xf : relation_array) (i : int) (st : ht) (ia ib : array int) : Prop :=
  forall l, ((φ l) < (φ i))%Z ->
    ((φ (ia.[l])) < (φ (hcnt st)))%Z /\ (hkeys st).[ia.[l]] = (src_at xf l) /\
    ((φ (ib.[l])) < (φ (hcnt st)))%Z /\ (hkeys st).[ib.[l]] = (dst_at xf l).

Definition NameInv (xf : relation_array) (i : int) (st : ht) : Prop :=
  forall j, ((φ j) < (φ (hcnt st)))%Z ->
    exists l, ((φ l) < (φ i))%Z /\ ((hkeys st).[j] = (src_at xf l) \/ (hkeys st).[j] = (dst_at xf l)).

Lemma iloop_spec : forall xf n cap,
  ((φ n) <= 10000)%Z -> (φ cap) = ((φ n) + (φ n))%Z ->
  forall z i st ia ib H, gap n i = z -> ((φ i) <= (φ n))%Z ->
  (φ (PArray.length ia)) = (φ n) -> (φ (PArray.length ib)) = (φ n) ->
  HTinv st cap -> ((φ (hcnt st)) <= (φ i) + (φ i))%Z ->
  LineInv xf i st ia ib -> NameInv xf i st ->
  forall st' ia' ib', iloop xf n i st ia ib H = (st', ia', ib') ->
  HTinv st' cap /\ ((φ (hcnt st')) <= (φ n) + (φ n))%Z /\
  LineInv xf n st' ia' ib' /\ NameInv xf n st'.
Proof.
  intros xf n cap Hn Hcap z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i st ia ib H Hz Hi Hla Hlb I Hc LI NI st' ia' ib' Hres.
  rewrite iloop_eq in Hres.
  destruct (bdec (i <? n)) as [Hin | Hin].
  - pose proof Hin as Hin'. rewrite ltb_spec in Hin'.
    pose proof (to_Z_bounded i) as Bi.
    assert (Hi1 : (φ (i + 1)) = ((φ i) + 1)%Z) by (apply succ_spec; lia).
    destruct (intern st (src_at xf i)) as [st1 a] eqn:E1.
    destruct (intern st1 (dst_at xf i)) as [st2 b] eqn:E2.
    cbv beta iota in Hres.
    destruct (intern_spec st cap _ st1 a I ltac:(lia) E1)
      as (I1 & Ha & Ka & Hc1 & Old1 & New1).
    destruct (intern_spec st1 cap _ st2 b I1 ltac:(lia) E2)
      as (I2 & Hb & Kb & Hc2 & Old2 & New2).
    assert (Hia : (i <? PArray.length ia) = true) by (rewrite ltb_spec; lia).
    assert (Hib : (i <? PArray.length ib) = true) by (rewrite ltb_spec; lia).
    refine (IH (gap n (i + 1)) _ (i + 1) st2 ia.[i <- a] ib.[i <- b]
              (Acc_inv H (dec_step n i Hin)) eq_refl _ _ _ I2 _ _ _ st' ia' ib' Hres);
      [ | lia | | | lia | | ].
    + rewrite <- Hz. apply dec_step. exact Hin.
    + rewrite alength_set. exact Hla.
    + rewrite alength_set. exact Hlb.
    + intros l Hl. rewrite Hi1 in Hl.
      destruct (Z.eq_dec (φ l) (φ i)) as [E | E].
      * assert (l = i) by (apply to_Z_inj; exact E). subst l.
        rewrite !aget_set_same by assumption.
        split; [lia|]. split; [rewrite Old2 by lia; exact Ka|].
        split; [lia | exact Kb].
      * rewrite !aget_set_other by (apply to_Z_neq; lia).
        destruct (LI l ltac:(lia)) as (A1 & A2 & A3 & A4).
        split; [lia|]. split; [rewrite Old2, Old1 by lia; exact A2|].
        split; [lia | rewrite Old2, Old1 by lia; exact A4].
    + intros j Hj. rewrite Hi1.
      destruct (New2 j Hj) as [Hj1 | Kj].
      * destruct (New1 j Hj1) as [Hj0 | Kj].
        -- destruct (NI j Hj0) as (l & Hl & Kl).
           exists l. split; [lia|]. rewrite Old2, Old1 by lia. exact Kl.
        -- exists i. split; [lia|]. left. rewrite Old2 by lia. exact Kj.
      * exists i. split; [lia|]. right. exact Kj.
  - apply ltb_false in Hin. injection Hres as <- <- <-.
    assert (Ei : (φ i) = (φ n)) by lia.
    split; [exact I|]. split; [lia|]. split.
    + intros l Hl. apply LI. lia.
    + intros j Hj. destruct (NI j Hj) as (l & Hl & Kl). exists l. split; [lia | exact Kl].
Qed.

(* ------------------------------------------------------------------ *)
(* The edges                                                           *)
(* ------------------------------------------------------------------ *)

Definition edge_of (xf : relation_array) (ia ib : array int) (k : Z) (l : int) (u v : Z) : Prop :=
  match (kind_at xf l) with
  | IsA => (u = (φ (ia.[l])) /\ v = (φ (ib.[l]))) \/ (u = (φ (ia.[l])) + k /\ v = (φ (ib.[l])) + k)
  | HasA => (u = (φ (ia.[l])) /\ v = (φ (ib.[l])) + k) \/ (u = (φ (ia.[l])) + k /\ v = (φ (ib.[l])) + k)
  end%Z.

Lemma eloop_spec : forall xf ia ib k W n N, geom N W ->
  (φ N) = ((φ k) + (φ k))%Z -> ((φ k) <= 500)%Z ->
  (forall l, ((φ l) < (φ n))%Z -> ((φ (ia.[l])) < (φ k) /\ (φ (ib.[l])) < (φ k))%Z) ->
  forall z l T H, gap n l = z -> ((φ l) <= (φ n))%Z ->
  (φ (PArray.length T)) = ((φ N) * (φ W))%Z ->
  (forall u v, ((φ u) < (φ N))%Z -> ((φ v) < (φ N))%Z ->
     (getbit T W u v = true <->
      exists l', ((φ l') < (φ l))%Z /\ edge_of xf ia ib (φ k) l' (φ u) (φ v))) ->
  (φ (PArray.length (eloop xf ia ib k W n l T H))) = ((φ N) * (φ W))%Z /\
  (forall u v, ((φ u) < (φ N))%Z -> ((φ v) < (φ N))%Z ->
     (getbit (eloop xf ia ib k W n l T H) W u v = true <->
      exists l', ((φ l') < (φ n))%Z /\ edge_of xf ia ib (φ k) l' (φ u) (φ v))).
Proof.
  intros xf ia ib k W n N G HN Hk Hid z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros l T H Hz Hl HL Inv.
  rewrite eloop_eq.
  destruct (bdec (l <? n)) as [Hln | Hln].
  - pose proof Hln as Hln'. rewrite ltb_spec in Hln'.
    assert (Hl1 : (φ (l + 1)) = ((φ l) + 1)%Z) by sia.
    cbv zeta.
    destruct (Hid l Hln') as [Ha Hb].
    set (a := ia.[l]) in *. set (b := ib.[l]) in *.
    pose proof (to_Z_bounded a). pose proof (to_Z_bounded b). pose proof (to_Z_bounded k).
    assert (Hak : (φ (a + k)) = ((φ a) + (φ k))%Z) by (apply add_small; lia).
    assert (Hbk : (φ (b + k)) = ((φ b) + (φ k))%Z) by (apply add_small; lia).
    assert (SL : forall T' x y, PArray.length (setbit T' W x y) = PArray.length T')
      by (intros; unfold setbit; apply alength_set).
    assert (Step : forall T1, (φ (PArray.length T1)) = ((φ N) * (φ W))%Z ->
      (forall u v, ((φ u) < (φ N))%Z -> ((φ v) < (φ N))%Z ->
        (getbit T1 W u v = true <->
         (exists l', ((φ l') < (φ l))%Z /\ edge_of xf ia ib (φ k) l' (φ u) (φ v)) \/
         edge_of xf ia ib (φ k) l (φ u) (φ v))) ->
      (φ (PArray.length (eloop xf ia ib k W n (l + 1) T1 (Acc_inv H (dec_step n l Hln)))))
        = ((φ N) * (φ W))%Z /\
      (forall u v, ((φ u) < (φ N))%Z -> ((φ v) < (φ N))%Z ->
        (getbit (eloop xf ia ib k W n (l + 1) T1 (Acc_inv H (dec_step n l Hln))) W u v = true <->
         exists l', ((φ l') < (φ n))%Z /\ edge_of xf ia ib (φ k) l' (φ u) (φ v)))).
    { intros T1 HL1 Inv1.
      eapply IH; [ | reflexivity | lia | exact HL1 | ].
      - rewrite <- Hz. apply dec_step. exact Hln.
      - intros u v Hu Hv. rewrite Inv1 by assumption. rewrite Hl1. split.
        + intros [(l' & Hl' & Ed) | Ed].
          * exists l'. split; [lia | exact Ed].
          * exists l. split; [lia | exact Ed].
        + intros (l' & Hl' & Ed). destruct (Z.eq_dec (φ l') (φ l)) as [E | E].
          * right. assert (l' = l) by (apply to_Z_inj; exact E). subst l'. exact Ed.
          * left. exists l'. split; [lia | exact Ed]. }
    unfold edge_of in Step at 2. fold a b in Step.
    destruct ((kind_at xf l)) eqn:Er; apply Step.
    + rewrite !SL. exact HL.
    + intros u v Hu Hv.
      rewrite (getbit_setbit N W) by (try rewrite SL; first [exact G | exact HL | lia]).
      rewrite (getbit_setbit N W) by (first [exact G | exact HL | lia]).
      rewrite Inv by assumption. rewrite Hak, Hbk. tauto.
    + rewrite !SL. exact HL.
    + intros u v Hu Hv.
      rewrite (getbit_setbit N W) by (try rewrite SL; first [exact G | exact HL | lia]).
      rewrite (getbit_setbit N W) by (first [exact G | exact HL | lia]).
      rewrite Inv by assumption. rewrite Hak, Hbk. tauto.
  - apply ltb_false in Hln.
    split; [exact HL|]. intros u v Hu Hv. rewrite Inv by assumption.
    split; intros (l' & Hl' & Ed); exists l'; split; auto; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The answers                                                         *)
(* ------------------------------------------------------------------ *)

Lemma blength_set : forall (t : array bool) (i : int) (b : bool),
  PArray.length t.[i <- b] = PArray.length t.
Proof. intros t i b. exact (length_set bool t i b). Qed.

Lemma bget_set_same : forall (t : array bool) (i : int) (b : bool),
  (i <? PArray.length t) = true -> t.[i <- b].[i] = b.
Proof. intros t i b H. exact (get_set_same bool t i b H). Qed.

Lemma bget_set_other : forall (t : array bool) (i j : int) (b : bool),
  i <> j -> t.[i <- b].[j] = t.[j].
Proof. intros t i j b H. exact (get_set_other bool t i j b H). Qed.

Lemma fill_spec : forall f m z j out H, gap m j = z -> ((φ j) <= (φ m))%Z ->
  (φ (PArray.length out)) = (φ m) ->
  (forall j', ((φ j') < (φ j))%Z -> out.[j'] = f j') ->
  (φ (PArray.length (fill f m j out H))) = (φ m) /\
  (forall j', ((φ j') < (φ m))%Z -> (fill f m j out H).[j'] = f j').
Proof.
  intros f m z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros j out H Hz Hj HL Inv.
  rewrite fill_eq.
  destruct (bdec (j <? m)) as [Hjm | Hjm].
  - pose proof Hjm as Hjm'. rewrite ltb_spec in Hjm'.
    assert (Hj1 : (φ (j + 1)) = ((φ j) + 1)%Z) by sia.
    eapply IH; [ | reflexivity | lia | | ].
    + rewrite <- Hz. apply dec_step. exact Hjm.
    + rewrite blength_set. exact HL.
    + intros j' Hj'. rewrite Hj1 in Hj'.
      destruct (Z.eq_dec (φ j') (φ j)) as [E | E].
      * assert (j' = j) by (apply to_Z_inj; exact E). subst j'.
        apply bget_set_same. rewrite ltb_spec. lia.
      * rewrite bget_set_other by (apply to_Z_neq; lia). apply Inv. lia.
  - apply ltb_false in Hjm. split; [exact HL|]. intros j' Hj'. apply Inv. lia.
Qed.

(* moving a reflexive-transitive closure along an injective naming *)
Section Transfer.
  Local Open Scope Z_scope.
  Variables (k : Z) (key : Z -> String.string).
  Variables (R : String.string -> String.string -> Prop) (r : Z -> Z -> Prop).
  Hypothesis Hinj : forall a b, 0 <= a < k -> 0 <= b < k -> key a = key b -> a = b.
  Hypothesis Hr : forall a b, r a b -> 0 <= a < k /\ 0 <= b < k.
  Hypothesis HR : forall x y, R x y <-> exists a b, r a b /\ key a = x /\ key b = y.

  Lemma crt_key_r : forall X Y, clos_refl_trans String.string R X Y ->
    forall a, 0 <= a < k -> key a = X ->
    exists b, 0 <= b < k /\ key b = Y /\ clos_refl_trans Z r a b.
  Proof.
    intros X Y H. induction H as [X Y H | X | X Y Z' H1 IH1 H2 IH2]; intros a Ha Ka.
    - apply HR in H. destruct H as (a' & b' & Hab & Ka' & Kb').
      destruct (Hr a' b' Hab) as [Ba Bb].
      assert (a' = a) by (apply Hinj; auto; congruence). subst a'.
      exists b'. split; [exact Bb|]. split; [exact Kb'|]. apply rt_step. exact Hab.
    - exists a. split; [exact Ha|]. split; [exact Ka | apply rt_refl].
    - destruct (IH1 a Ha Ka) as (b1 & Hb1 & Kb1 & C1).
      destruct (IH2 b1 Hb1 Kb1) as (b2 & Hb2 & Kb2 & C2).
      exists b2. split; [exact Hb2|]. split; [exact Kb2|]. eapply rt_trans; eauto.
  Qed.

  Lemma crt_key : forall a b, 0 <= a < k -> 0 <= b < k ->
    (clos_refl_trans String.string R (key a) (key b) <-> clos_refl_trans Z r a b).
  Proof.
    intros a b Ha Hb. split.
    - intros H. destruct (crt_key_r _ _ H a Ha eq_refl) as (b' & Hb' & Kb' & C).
      assert (b' = b) by (apply Hinj; auto). subst b'. exact C.
    - intros H.
      assert (G : forall a b, clos_refl_trans Z r a b -> 0 <= a < k ->
                  0 <= b < k /\ clos_refl_trans String.string R (key a) (key b)).
      { clear a b Ha Hb H. intros a b H.
        induction H as [a b H | a | a b c H1 IH1 H2 IH2]; intros Ha0.
        - split; [exact (proj2 (Hr a b H))|].
          apply rt_step. apply HR. exists a, b. auto.
        - split; [exact Ha0 | apply rt_refl].
        - destruct (IH1 Ha0) as [Hb1 C1]. destruct (IH2 Hb1) as [Hc1 C2].
          split; [exact Hc1 | eapply rt_trans; eauto]. }
      exact (proj2 (G a b H Ha)).
  Qed.
End Transfer.

Lemma of_to_nat : forall l : int, of_Z (Z.of_nat (Z.to_nat (φ l))) = l.
Proof.
  intros l. pose proof (to_Z_bounded l). rewrite Z2Nat.id by lia. apply of_to_Z.
Qed.

Lemma to_of_small : forall z : Z, (0 <= z < 9223372036854775808)%Z -> (φ (of_Z z)) = z.
Proof. intros z Hz. rewrite of_Z_spec. apply Z.mod_small. rewrite wB_val. exact Hz. Qed.

Lemma field_cell {A B : Type} (xf : relation_array) (rows : list relation_record)
    (f : relation_cell -> A) (g : relation_record -> B) (decode : A -> B) :
  repr xf rows -> (forall x y, repr x y -> decode (f x) = g y) ->
  (φ (PArray.length xf) = Z.of_nat (List.length (map g rows)))%Z /\
  forall j, (j < List.length (map g rows))%nat ->
    nth_error (map g rows) j = Some (decode (f xf.[of_Z (Z.of_nat j)])).
Proof.
  intros [L H] F. rewrite length_map. split; [symmetry; exact L|].
  intros j Hj. destruct (H j Hj) as (m & E & R).
  rewrite nth_error_map, E. cbn. apply f_equal. symmetry. exact (F _ _ R).
Qed.

Lemma field_int {B : Type} (rows : list B) (f : int -> B) :
  (forall j, (j < List.length rows)%nat -> nth_error rows j = Some (f (of_Z (Z.of_nat j)))) ->
  forall l, (φ l < Z.of_nat (List.length rows))%Z -> nth_error rows (Z.to_nat (φ l)) = Some (f l).
Proof.
  intros H l Hl. pose proof (to_Z_bounded l). rewrite H by lia.
  rewrite of_to_nat. reflexivity.
Qed.

Lemma count_bound : forall (keys : array pstr) (c : int) (names : list String.string),
  (forall j1 j2, ((φ j1) < (φ c))%Z -> ((φ j2) < (φ c))%Z -> keys.[j1] = keys.[j2] -> j1 = j2) ->
  (forall j, ((φ j) < (φ c))%Z -> In (to_math keys.[j]) names) ->
  ((φ c) <= Z.of_nat (List.length names))%Z.
Proof.
  intros keys c names Hinj Hin.
  pose proof (to_Z_bounded c) as Bc.
  set (L := map (fun x : nat => to_math keys.[of_Z (Z.of_nat x)]) (seq 0 (Z.to_nat (φ c)))).
  assert (Hlen : List.length L = Z.to_nat (φ c)) by (unfold L; rewrite length_map, length_seq; reflexivity).
  assert (Hnd : NoDup L).
  { apply NoDup_map_NoDup_ForallPairs; [| apply seq_NoDup].
    intros x y Hx Hy E. apply in_seq in Hx, Hy.
    apply to_math_inj in E. apply Hinj in E;
      [| rewrite to_of_small by lia; lia | rewrite to_of_small by lia; lia].
    apply (f_equal to_Z) in E. rewrite !to_of_small in E by lia. lia. }
  assert (Hincl : incl L names).
  { intros s Hs. unfold L in Hs. apply in_map_iff in Hs. destruct Hs as (x & <- & Hx).
    apply in_seq in Hx. apply Hin. rewrite to_of_small by lia. lia. }
  pose proof (NoDup_incl_length Hnd Hincl). lia.
Qed.

Lemma glength_make : forall (A : Set) (n : int) (d : A), ((φ n) <= 4194303)%Z ->
  (φ (PArray.length@{Set} (PArray.make@{Set} n d))) = (φ n).
Proof.
  intros A n d Hn.
  assert (E0 : PArray.length@{Set} (PArray.make@{Set} n d)
               = if n <=? PArray.max_length then n else PArray.max_length)
    by exact (length_make A n d).
  rewrite E0.
  destruct (n <=? PArray.max_length) eqn:E; [reflexivity|].
  exfalso. rewrite <- Bool.not_true_iff_false, leb_spec, max_length_val in E. lia.
Qed.

Lemma getbit_make : forall n W u v, getbit (PArray.make n 0) W u v = false.
Proof.
  intros n W u v. rewrite getbit_spec, aget_make. change (φ 0) with 0%Z.
  apply Z.testbit_0_l.
Qed.

(* ------------------------------------------------------------------ *)
(* Correctness                                                         *)
(* ------------------------------------------------------------------ *)

Local Notation string := String.string.
Local Notation EmptyString := String.EmptyString.
Definition sources (xs : list relation_record) := map subject xs.
Definition kinds (xs : list relation_record) := map relationship_kind xs.
Definition targets (xs : list relation_record) := map object xs.
(** An input line states the relationship of kind [kind] from [from_class] to
    [to_class]. *)
Definition column_given (given_sources : list string)
  (given_kinds : list relkind)
    (given_targets : list string) (kind : relkind)
    (from_class to_class : string) : Prop :=
  exists i, nth_error given_sources i = Some from_class /\
            nth_error given_kinds i = Some kind /\
            nth_error given_targets i = Some to_class.

(** An input relationship of either kind goes from [from_class] to [to_class]. *)
Definition column_any_given given_sources given_kinds given_targets
    (from_class to_class : string) : Prop :=
  column_given given_sources given_kinds given_targets IsA
    from_class to_class \/
  column_given given_sources given_kinds given_targets HasA
    from_class to_class.

(** A chain of zero or more column_given is-a relationships leads from [from_class] to
    [to_class]. *)
Definition column_is_a given_sources given_kinds given_targets :
  relation string :=
  clos_refl_trans string (column_given given_sources given_kinds
    given_targets IsA).

(** A chain of column_given relationships leads from [from_class] to [to_class] and
    contains at least one has-a step. *)
Definition column_has_a given_sources given_kinds given_targets
    (from_class to_class : string) : Prop :=
  exists has_owner has_part,
    clos_refl_trans string
      (column_any_given given_sources given_kinds given_targets)
      from_class has_owner /\
    column_given given_sources given_kinds given_targets HasA
      has_owner has_part /\
    clos_refl_trans string
      (column_any_given given_sources given_kinds given_targets)
      has_part to_class.

(** The relationship of kind [kind] from [from_class] to [to_class] column_follows from the
    column_given relationships. *)
Definition column_follows given_sources given_kinds given_targets
  (kind : relkind)
    (from_class to_class : string) : Prop :=
  match kind with
  | IsA => column_is_a given_sources given_kinds given_targets
    from_class to_class
  | HasA => column_has_a given_sources given_kinds given_targets
    from_class to_class
  end.

Definition isahasa_columns_spec (given_sources : list string)
    (given_kinds : list relkind) (given_targets : list
      string)
    (query_sources : list string) (query_kinds : list
      relkind)
    (query_targets : list string) (output : list bool) :
      Prop :=
  len output = len query_sources /\
  forall j : nat, (j < List.length query_sources)%nat ->
    (nth j output false = true <->
     column_follows given_sources given_kinds given_targets (nth j
       query_kinds IsA)
             (nth j query_sources EmptyString)
             (nth j query_targets EmptyString)).

Lemma name_fields rows name : In name (class_names rows) <-> In name (sources rows ++ targets rows).
Proof.
  unfold class_names, sources, targets. rewrite in_flat_map, in_app_iff, !in_map_iff.
  split.
  - intros ([a r b] & I & [E | [E | []]]); [left|right]; exists (Relationship a r b); split; [exact E|exact I|exact E|exact I].
  - intros [([a r b] & E & I) | ([a r b] & E & I)]; exists (Relationship a r b); split; [exact I|left; exact E|exact I|right; left; exact E].
Qed.

Lemma given_fields facts kind a b : column_given (sources facts) (kinds facts) (targets facts) kind a b <-> given facts kind a b.
Proof.
  unfold column_given, given, sources, kinds, targets. split.
  - intros (j & A & K & B). rewrite nth_error_map in A, K, B.
    destruct (nth_error facts j) as [[x r y]|] eqn:E;
      try setoid_rewrite E in A; try setoid_rewrite E in K; try setoid_rewrite E in B;
      cbn in A,K,B; [|discriminate A].
    injection A as <-. injection K as <-. injection B as <-. exact (nth_error_In _ _ E).
  - intro H. apply In_nth_error in H as (j & E). exists j.
    rewrite !nth_error_map. setoid_rewrite E. repeat split.
Qed.

Lemma follows_fields facts kind a b : column_follows (sources facts) (kinds facts) (targets facts) kind a b <-> follows facts kind a b.
Proof.
  assert (C : forall u v, clos_refl_trans string (column_given (sources facts) (kinds facts) (targets facts) IsA) u v <->
    clos_refl_trans string (given facts IsA) u v).
  { intros u v. split; intro H; induction H;
     try (apply rt_step; now apply given_fields); try apply rt_refl; eapply rt_trans; eassumption. }
  assert (A : forall u v, column_any_given (sources facts) (kinds facts) (targets facts) u v <-> any_given facts u v).
  { intros. unfold column_any_given, any_given. now rewrite !given_fields. }
  assert (B : forall u v, clos_refl_trans string (column_any_given (sources facts) (kinds facts) (targets facts)) u v <->
    clos_refl_trans string (any_given facts) u v).
  { intros u v. split; intro H; induction H;
     try (apply rt_step; now apply A); try apply rt_refl; eapply rt_trans; eassumption. }
  destruct kind; cbn [column_follows follows]; [exact (C a b)|].
  unfold column_has_a, has_a. setoid_rewrite B. setoid_rewrite given_fields. reflexivity.
Qed.

Lemma output_fields facts queries out : isahasa_columns_spec (sources facts) (kinds facts) (targets facts) (sources queries) (kinds queries) (targets queries) out -> isahasa_spec facts queries out.
Proof.
  intros [L H]. unfold isahasa_spec. split.
  - unfold len, sources in L. now rewrite length_map in L.
  - intros j [a r b] E.
    assert (J : (j < List.length queries)%nat).
    { apply nth_error_Some. intro O. discriminate (eq_trans (eq_sym E) O). }
    specialize (H j ltac:(unfold sources; now rewrite length_map)).
    assert (A : nth_error (sources queries) j = Some a) by (unfold sources; rewrite nth_error_map; setoid_rewrite E; reflexivity).
    assert (B : nth_error (targets queries) j = Some b) by (unfold targets; rewrite nth_error_map; setoid_rewrite E; reflexivity).
    assert (K : nth_error (kinds queries) j = Some r) by (unfold kinds; rewrite nth_error_map; setoid_rewrite E; reflexivity).
    rewrite (nth_error_nth _ _ _ A), (nth_error_nth _ _ _ B), (nth_error_nth _ _ _ K) in H.
    rewrite follows_fields in H. exact H.
Qed.

Section Correct.

  Variables (facts queries : list relation_record) (xf xq : relation_array).
  Let src := sources facts. Let rs := kinds facts. Let dst := targets facts.
  Let qsrc := sources queries. Let qrs := kinds queries. Let qdst := targets queries.
  Hypothesis Hv : valid_input facts queries.
  Hypothesis Rf : repr xf facts.
  Hypothesis Rq : repr xq queries.

  Let S := field_cell xf facts subject subject to_math Rf
    (fun x y R => eq_sym (repr_to_math _ _ (proj1 R))).
  Let DstCell := field_cell xf facts object object to_math Rf
    (fun x y R => eq_sym (repr_to_math _ _ (proj2 (proj2 R)))).
  Let K := field_cell xf facts relationship_kind relationship_kind (fun r => r) Rf
    (fun x y R => proj1 (proj2 R)).

  Definition nn : int := PArray.length xf.

  (* a column_given line of kind r from id a to id b *)
  Definition eir (ia ib : array int) (r : relkind) (a b : Z) : Prop :=
    exists l, ((φ l) < (φ nn))%Z /\ (kind_at xf l) = r /\ (φ (ia.[l])) = a /\ (φ (ib.[l])) = b.

  (* the name of id a *)
  Definition keyz (st : ht) (a : Z) : string := to_math (hkeys st).[of_Z a].

  Lemma Ln : (φ nn) = Z.of_nat (List.length src).
  Proof. exact (proj1 S). Qed.

  Lemma Lrs : (φ nn) = Z.of_nat (List.length rs).
  Proof.
    exact (proj1 K).
  Qed.

  Lemma Ldst : (φ nn) = Z.of_nat (List.length dst).
  Proof.
    exact (proj1 DstCell).
  Qed.

  Lemma given_iff : forall st ia ib, LineInv xf nn st ia ib ->
    forall r X Y, column_given src rs dst r X Y <->
      exists a b, eir ia ib r a b /\ keyz st a = X /\ keyz st b = Y.
  Proof.
    intros st ia ib LI r X Y. pose proof Ln as L1. pose proof Lrs as L2. pose proof Ldst as L3.
    split.
    - intros (i & H1 & H2 & H3).
      assert (Hi : (i < List.length src)%nat)
        by (apply nth_error_Some; rewrite H1; discriminate).
      set (l := of_Z (Z.of_nat i)).
      assert (El : (φ l) = Z.of_nat i) by (apply to_of_small; lia).
      assert (Ei : Z.to_nat (φ l) = i) by lia.
      rewrite <- Ei, (field_int src (fun i => to_math (src_at xf i)) (proj2 S) l ltac:(lia)) in H1.
      rewrite <- Ei, (field_int rs (kind_at xf) (proj2 K) l ltac:(lia)) in H2.
      rewrite <- Ei, (field_int dst (fun i => to_math (dst_at xf i)) (proj2 DstCell) l ltac:(lia)) in H3.
      injection H1 as <-. injection H2 as <-. injection H3 as <-.
      destruct (LI l ltac:(lia)) as (A1 & A2 & A3 & A4).
      exists (φ (ia.[l])), (φ (ib.[l])). split; [exists l; repeat split; lia|].
      unfold keyz. rewrite !of_to_Z, A2, A4. split; reflexivity.
    - intros (a & b & (l & Hl & Hr & Ha & Hb) & Ka & Kb).
      destruct (LI l Hl) as (A1 & A2 & A3 & A4).
      exists (Z.to_nat (φ l)).
      rewrite (field_int src (fun i => to_math (src_at xf i)) (proj2 S) l ltac:(lia)), (field_int rs (kind_at xf) (proj2 K) l ltac:(lia)),
              (field_int dst (fun i => to_math (dst_at xf i)) (proj2 DstCell) l ltac:(lia)).
      unfold keyz in Ka, Kb. rewrite <- Ha, of_to_Z, A2 in Ka. rewrite <- Hb, of_to_Z, A4 in Kb.
      refine (conj (f_equal Some Ka) (conj (f_equal Some Hr) (f_equal Some Kb))).
  Qed.

  Lemma eir_bound : forall st ia ib, LineInv xf nn st ia ib ->
    forall r a b, eir ia ib r a b ->
      (0 <= a < (φ (hcnt st)) /\ 0 <= b < (φ (hcnt st)))%Z.
  Proof.
    intros st ia ib LI r a b (l & Hl & _ & <- & <-).
    destruct (LI l Hl) as (A1 & _ & A3 & _).
    pose proof (to_Z_bounded (ia.[l])). pose proof (to_Z_bounded (ib.[l])). lia.
  Qed.

  Lemma keyz_inj : forall st cap, HTinv st cap ->
    forall a b, (0 <= a < (φ (hcnt st)))%Z -> (0 <= b < (φ (hcnt st)))%Z ->
    keyz st a = keyz st b -> a = b.
  Proof.
    intros st cap I a b Ha Hb E. unfold keyz in E. apply to_math_inj in E.
    pose proof (to_Z_bounded (hcnt st)).
    apply (hi_inj _ _ I) in E; [| rewrite to_of_small; lia | rewrite to_of_small; lia].
    apply (f_equal to_Z) in E. rewrite !to_of_small in E by lia. exact E.
  Qed.

  Lemma any_iff : forall st ia ib, LineInv xf nn st ia ib ->
    forall X Y, column_any_given src rs dst X Y <->
      exists a b, ea (eir ia ib IsA) (eir ia ib HasA) a b /\ keyz st a = X /\ keyz st b = Y.
  Proof.
    intros st ia ib LI X Y. unfold column_any_given, ea.
    rewrite !(given_iff st ia ib LI). split.
    - intros [(a & b & A & B & C) | (a & b & A & B & C)]; exists a, b; auto.
    - intros (a & b & [A | A] & B & C); [left | right]; exists a, b; auto.
  Qed.

  Lemma name_found : forall st ia ib, LineInv xf nn st ia ib ->
    forall s, In (to_math s) (src ++ dst) ->
    exists j, ((φ j) < (φ (hcnt st)))%Z /\ (hkeys st).[j] = s.
  Proof.
    intros st ia ib LI s Hin. pose proof Ln as L1. pose proof Ldst as L3.
    apply in_app_or in Hin. destruct Hin as [Hin | Hin];
      apply In_nth_error in Hin; destruct Hin as (i & Hi).
    - assert (Hil : (i < List.length src)%nat)
        by (apply nth_error_Some; rewrite Hi; discriminate).
      set (l := of_Z (Z.of_nat i)).
      assert (El : (φ l) = Z.of_nat i) by (apply to_of_small; lia).
      replace i with (Z.to_nat (φ l)) in Hi by lia.
      rewrite (field_int src (fun i => to_math (src_at xf i)) (proj2 S) l ltac:(lia)) in Hi. injection Hi as Hi.
      apply to_math_inj in Hi.
      destruct (LI l ltac:(lia)) as (A1 & A2 & _ & _).
      exists (ia.[l]). split; [exact A1 | rewrite A2; exact Hi].
    - assert (Hil : (i < List.length dst)%nat)
        by (apply nth_error_Some; rewrite Hi; discriminate).
      set (l := of_Z (Z.of_nat i)).
      assert (El : (φ l) = Z.of_nat i) by (apply to_of_small; lia).
      replace i with (Z.to_nat (φ l)) in Hi by lia.
      rewrite (field_int dst (fun i => to_math (dst_at xf i)) (proj2 DstCell) l ltac:(lia)) in Hi. injection Hi as Hi.
      apply to_math_inj in Hi.
      destruct (LI l ltac:(lia)) as (_ & _ & A3 & A4).
      exists (ib.[l]). split; [exact A3 | rewrite A4; exact Hi].
  Qed.

  Lemma lookup_key : forall st cap ia ib, HTinv st cap -> LineInv xf nn st ia ib ->
    forall s, In (to_math s) (src ++ dst) ->
    lookup st s <> 0 /\ (0 <= (φ (lookup st s - 1)) < (φ (hcnt st)))%Z /\
    keyz st (φ (lookup st s - 1)) = to_math s.
  Proof.
    intros st cap ia ib I LI s Hin.
    destruct (lookup_spec st cap s I) as [A B].
    pose proof (B (name_found st ia ib LI s Hin)) as Hne.
    destruct (A Hne) as [C D].
    split; [exact Hne|]. split; [pose proof (to_Z_bounded (lookup st s - 1)); lia|].
    unfold keyz. rewrite of_to_Z, D. reflexivity.
  Qed.

  Lemma edge_Elay : forall (ia ib : array int) (c : Z),
    (forall l, ((φ l) < (φ nn))%Z -> ((φ (ia.[l])) < c /\ (φ (ib.[l])) < c)%Z) ->
    forall u v, (exists l, ((φ l) < (φ nn))%Z /\ edge_of xf ia ib c l u v) <->
      Elay c (eir ia ib IsA) (eir ia ib HasA) u v.
  Proof.
    intros ia ib c Hid u v. unfold Elay, ea. split.
    - intros (l & Hl & Ed). unfold edge_of in Ed.
      destruct ((kind_at xf l)) eqn:Er; destruct Ed as [[-> ->] | [-> ->]].
      + left. exists l. auto.
      + right; right; left. exists l. repeat split; auto; lia.
      + right; left. exists l. repeat split; auto; lia.
      + right; right; right. exists l. repeat split; auto; lia.
    - intros [(l & Hl & Er & Ha & Hb) | [(l & Hl & Er & Ha & Hb) |
              [(l & Hl & Er & Ha & Hb) | (l & Hl & Er & Ha & Hb)]]];
        exists l; split; auto; unfold edge_of; rewrite Er; lia.
  Qed.

  Lemma answer_ok : forall st cap ia ib T W N,
    HTinv st cap -> LineInv xf nn st ia ib -> geom N W ->
    (φ N) = ((φ (hcnt st)) + (φ (hcnt st)))%Z ->
    (forall u v, ((φ u) < (φ N))%Z -> ((φ v) < (φ N))%Z ->
       (getbit T W u v = true <->
        clos_trans Z (Elay (φ (hcnt st)) (eir ia ib IsA) (eir ia ib HasA)) (φ u) (φ v))) ->
    forall s1 s2 r, In (to_math s1) (src ++ dst) -> In (to_math s2) (src ++ dst) ->
    (answer st T W (hcnt st) s1 s2 r = true <-> column_follows src rs dst r (to_math s1) (to_math s2)).
  Proof.
    intros st cap ia ib T W N I LI G HN HT s1 s2 r In1 In2.
    destruct (lookup_key st cap ia ib I LI s1 In1) as (A1 & B1 & K1).
    destruct (lookup_key st cap ia ib I LI s2 In2) as (A2 & B2 & K2).
    set (c := (φ (hcnt st))) in *.
    pose proof (eir_bound st ia ib LI IsA) as BI.
    pose proof (eir_bound st ia ib LI HasA) as BH.
    unfold answer. cbv zeta.
    set (a := lookup st s1) in *. set (b := lookup st s2) in *.
    rewrite (proj2 (Uint63.eqb_false_spec a 0) A1), (proj2 (Uint63.eqb_false_spec b 0) A2).
    rewrite <- K1, <- K2.
    set (x := (φ (a - 1))) in *. set (y := (φ (b - 1))) in *.
    assert (Hx : x = (φ (a - 1))) by reflexivity. assert (Hy : y = (φ (b - 1))) by reflexivity.
    clearbody x y a b.
    destruct r; simpl.
    - unfold column_is_a.
      rewrite (crt_key c (keyz st) (column_given src rs dst IsA) (eir ia ib IsA)
                 (keyz_inj st cap I) (BI) (given_iff st ia ib LI IsA) x y B1 B2).
      rewrite <- (isa_iff c (eir ia ib IsA) (eir ia ib HasA) BI BH x y B1 B2).
      pose proof (HT (a - 1) (b - 1) ltac:(lia) ltac:(lia)) as HTab. rewrite <- Hx, <- Hy in HTab.
      rewrite <- HTab.
      assert (Eab : (a =? b) = (x =? y)%Z).
      { assert (Ha' : (φ a) = (x + 1)%Z) by (rewrite Hx, pred_spec by assumption; lia).
        assert (Hb' : (φ b) = (y + 1)%Z) by (rewrite Hy, pred_spec by assumption; lia).
        rewrite eqb_Z, Ha', Hb'.
        destruct (Z.eqb_spec (x + 1) (y + 1)), (Z.eqb_spec x y); try reflexivity; lia. }
      rewrite Eab. destruct (Z.eqb_spec x y) as [E | E].
      + split; [intros _; left; exact E | intros _; reflexivity].
      + split; [intros H; right; exact H | intros [H | H]; [contradiction | exact H]].
    - unfold column_has_a.
      assert (Ebk : (φ (b - 1 + hcnt st)) = (y + c)%Z)
        by (rewrite Hy; unfold c; apply add_small; pose proof (to_Z_bounded (hcnt st)); lia).
      rewrite (HT (a - 1) (b - 1 + hcnt st)) by lia. rewrite Ebk, <- Hx.
      rewrite (has_iff c (eir ia ib IsA) (eir ia ib HasA) BI BH x y B1 B2), Hrel_iff.
      assert (BA : forall p q, ea (eir ia ib IsA) (eir ia ib HasA) p q ->
                     (0 <= p < c /\ 0 <= q < c)%Z)
        by (intros p q [E | E]; [apply (BI p q E) | apply (BH p q E)]).
      pose proof (crt_key c (keyz st) (column_any_given src rs dst)
                    (ea (eir ia ib IsA) (eir ia ib HasA))
                    (keyz_inj st cap I) BA (any_iff st ia ib LI)) as CK.
      split.
      + intros (y1 & y1' & C1 & C2 & C3).
        destruct (BH y1 y1' C2) as [By1 By1'].
        exists (keyz st y1), (keyz st y1').
        rewrite CK by assumption. split; [exact C1|].
        split; [apply (given_iff st ia ib LI); exists y1, y1'; auto|].
        rewrite CK by assumption. exact C3.
      + intros (Y1 & Y1' & C1 & C2 & C3).
        apply (given_iff st ia ib LI) in C2. destruct C2 as (y1 & y1' & C2 & <- & <-).
        destruct (BH y1 y1' C2) as [By1 By1'].
        exists y1, y1'. rewrite CK in C1, C3 by assumption. auto.
  Qed.

  Theorem impl_correct : exists o : list bool,
    repr (isahasa_impl xf xq) o /\
    isahasa_spec facts queries o.
  Proof.
    pose proof Hv as [Vn Vm _ D Q _].
    assert (Vdist : exists names : list string, (len names <= 500)%N /\
      forall name, In name (src ++ dst ++ qsrc ++ qdst) -> In name names).
    { destruct D as (names & L & H). exists names. split; [exact L|].
      intros name I. apply H. rewrite in_app_iff, !name_fields.
      change (In name (src ++ dst) \/ In name (qsrc ++ qdst)).
      apply in_app_iff in I as [A|I]; [left; apply in_or_app; now left|].
      apply in_app_iff in I as [A|A]; [left; apply in_or_app; now right|now right]. }
    assert (Vq : forall name, In name (qsrc ++ qdst) -> In name (src ++ dst)).
    { intros name I. apply name_fields, Q, name_fields, I. }
    assert (Vrs : len rs = len src) by (unfold len, rs, src, kinds, sources; now rewrite !length_map).
    assert (Vdst : len dst = len src) by (unfold len, dst, src, targets, sources; now rewrite !length_map).
    assert (Vqrs : len qrs = len qsrc) by (unfold len, qrs, qsrc, kinds, sources; now rewrite !length_map).
    assert (Vqdst : len qdst = len qsrc) by (unfold len, qdst, qsrc, targets, sources; now rewrite !length_map).
    unfold len in Vn, Vm. rewrite <- (length_map (@subject String.string)) in Vn, Vm.
    change (1 <= N.of_nat (List.length src) <= 10000)%N in Vn.
    change (1 <= N.of_nat (List.length qsrc) <= 10000)%N in Vm.
    unfold len in Vn, Vrs, Vdst, Vm, Vqrs, Vqdst.
    pose proof Ln as L1.
    unfold isahasa_impl. cbv zeta.
    set (n := PArray.length xf).
    assert (Hn : (φ n) = Z.of_nat (List.length src)) by exact L1.
    assert (Hn2 : (φ (n + n)) = ((φ n) + (φ n))%Z) by (apply add_small; lia).
    destruct (iloop xf n 0 _ _ _ _) as [[st ia] ib] eqn:Eil.
    cbv beta iota.
    (* the empty table *)
    assert (I0 : HTinv (mkht (PArray.make@{Set} (n + n) ""%pstring) (PArray.make@{Set} (n + n) 0)
                             (PArray.make@{Set} 1024 0) 0) (n + n)).
    { constructor; cbn [hkeys hnxt hhead hcnt].
      - lia.
      - apply glength_make. lia.
      - apply glength_make. lia.
      - reflexivity.
      - change (φ 0) with 0%Z. lia.
      - intros j Hj. change (φ 0) with 0%Z in Hj. pose proof (to_Z_bounded j). lia.
      - intros b _.
        replace ((PArray.make@{Set} 1024 0).[b]) with 0 by (symmetry; exact (get_make int 0 1024 b)).
        change (φ 0) with 0%Z. lia.
      - intros j Hj. change (φ 0) with 0%Z in Hj. pose proof (to_Z_bounded j). lia.
      - intros j1 j2 Hj. change (φ 0) with 0%Z in Hj. pose proof (to_Z_bounded j1). lia. }
    destruct (iloop_spec xf n (n + n) ltac:(lia) Hn2 _ 0 _
                (PArray.make@{Set} n 0) (PArray.make@{Set} n 0) (Zwf_well_founded 0 (gap n 0)) eq_refl
                ltac:(change (φ 0) with 0%Z; lia)
                ltac:(apply glength_make; lia) ltac:(apply glength_make; lia) I0
                ltac:(simpl; change (φ 0) with 0%Z; lia)
                ltac:(intros l Hl; change (φ 0) with 0%Z in Hl; pose proof (to_Z_bounded l); lia)
                ltac:(intros j Hj; simpl in Hj; change (φ 0) with 0%Z in Hj;
                      pose proof (to_Z_bounded j); lia)
                st ia ib Eil) as (I & Hcnt & LI & NI).
    assert (LI' : LineInv xf nn st ia ib) by exact LI.
    set (k := hcnt st) in *.
    pose proof (to_Z_bounded k) as Bk.
    (* at most 500 names *)
    assert (Hk : ((φ k) <= 500)%Z).
    { destruct Vdist as (names & Hlen & Hnames). unfold len in Hlen.
      enough ((φ k) <= Z.of_nat (List.length names))%Z by lia.
      apply (count_bound (hkeys st)); [exact (hi_inj _ _ I)|].
      intros j Hj. apply Hnames. destruct (NI j Hj) as (l & Hl & [E | E]); rewrite E.
      - apply in_or_app. left. apply (nth_error_In _ (Z.to_nat (φ l))).
        exact (field_int src (fun i => to_math (src_at xf i)) (proj2 S) l ltac:(lia)).
      - apply in_or_app. right. apply in_or_app. left.
        apply (nth_error_In _ (Z.to_nat (φ l))).
        pose proof Ldst as L3. exact (field_int dst (fun i => to_math (dst_at xf i)) (proj2 DstCell) l ltac:(unfold nn in *; lia)). }
    (* the table geometry *)
    assert (HN : (φ (k + k)) = ((φ k) + (φ k))%Z) by (apply add_small; lia).
    set (N := k + k) in *.
    assert (HW : (φ ((N + 62) / 63)) = (((φ N) + 62) / 63)%Z)
      by (rewrite div_spec, add_small; [reflexivity | change (φ 62) with 62%Z; lia]).
    set (W := (N + 62) / 63) in *.
    assert (HW16 : ((φ W) < 17)%Z) by (rewrite HW; apply Z.div_lt_upper_bound; lia).
    pose proof (to_Z_bounded W) as BW.
    assert (HNW : ((φ N) * (φ W) <= 1000 * 16)%Z) by (apply Z.mul_le_mono_nonneg; lia).
    assert (G : geom N W) by (split; [exact HW | lia]).
    assert (HNW' : (φ (N * W)) = ((φ N) * (φ W))%Z).
    { rewrite mul_spec. apply Z.mod_small. pose proof (to_Z_bounded N). rewrite wB_val. nia. }
    (* the edges *)
    assert (Hid : forall l, ((φ l) < (φ n))%Z -> ((φ (ia.[l])) < (φ k) /\ (φ (ib.[l])) < (φ k))%Z)
      by (intros l Hl; destruct (LI l Hl) as (A1 & _ & A3 & _); split; assumption).
    destruct (eloop_spec xf ia ib k W n N G HN Hk Hid _ 0 (PArray.make@{Set} (N * W) 0)
                (Zwf_well_founded 0 (gap n 0)) eq_refl
                ltac:(change (φ 0) with 0%Z; lia)
                ltac:(rewrite glength_make; lia)
                ltac:(intros u v _ _; rewrite getbit_make; split; [discriminate|];
                      intros (l' & Hl' & _); change (φ 0) with 0%Z in Hl';
                      pose proof (to_Z_bounded l'); lia))
      as [HL1 HB1].
    set (T1 := eloop xf ia ib k W n 0 _ _) in *.
    set (E := Elay (φ k) (eir ia ib IsA) (eir ia ib HasA)).
    assert (HidZ : forall l, ((φ l) < (φ nn))%Z -> ((φ (ia.[l])) < (φ k) /\ (φ (ib.[l])) < (φ k))%Z)
      by exact Hid.
    (* the closure *)
    destruct (fw_outer_spec E N W G _ 0 T1 (Zwf_well_founded 0 (gap N 0)) eq_refl
                ltac:(change (φ 0) with 0%Z; pose proof (to_Z_bounded N); lia) HL1
                ltac:(intros u v Hu Hv'; change (φ 0) with 0%Z; rewrite Q_zero, HB1 by assumption;
                      exact (edge_Elay ia ib (φ k) HidZ (φ u) (φ v))))
      as [HL2 HB2].
    set (T := fw_outer T1 N W 0 _) in *.
    assert (HT : forall u v, ((φ u) < (φ N))%Z -> ((φ v) < (φ N))%Z ->
              (getbit T W u v = true <-> clos_trans Z E (φ u) (φ v))).
    { intros u v Hu Hv'. rewrite HB2 by assumption. split.
      - apply Q_tc.
      - apply tc_Q. intros p q Hpq.
        pose proof (Elay_bound (φ k) (eir ia ib IsA) (eir ia ib HasA)
                      (eir_bound st ia ib LI' IsA) (eir_bound st ia ib LI' HasA) p q Hpq).
        lia. }
    (* the queries *)
    destruct (field_cell xq queries subject subject to_math Rq (fun x y R => eq_sym (repr_to_math _ _ (proj1 R)))) as [Lq Cq].
    destruct (field_cell xq queries object object to_math Rq (fun x y R => eq_sym (repr_to_math _ _ (proj2 (proj2 R))))) as [_ Cqd].
    destruct (field_cell xq queries relationship_kind relationship_kind (fun r => r) Rq (fun x y R => proj1 (proj2 R))) as [_ Cqr].
    set (m := PArray.length xq).
    assert (Hm : (φ m) = Z.of_nat (List.length qsrc)) by exact Lq.
    set (f := fun j => answer st T W k (src_at xq j) (dst_at xq j) (kind_at xq j)).
    destruct (fill_spec f m _ 0 (PArray.make@{Set} m false) (Zwf_well_founded 0 (gap m 0)) eq_refl
                ltac:(change (φ 0) with 0%Z; lia)
                ltac:(apply glength_make; lia)
                ltac:(intros j' Hj'; change (φ 0) with 0%Z in Hj'; pose proof (to_Z_bounded j'); lia))
      as [HLo Ho].
    set (out := fill f m 0 (PArray.make@{Set} m false) _).
    exists (map (fun j : nat => out.[of_Z (Z.of_nat j)]) (seq 0 (List.length qsrc))).
    assert (Hlen : List.length (map (fun j : nat => out.[of_Z (Z.of_nat j)])
                                    (seq 0 (List.length qsrc))) = List.length qsrc)
      by (rewrite length_map, length_seq; reflexivity).
    assert (Hnth : forall j, (j < List.length qsrc)%nat ->
              nth j (map (fun j : nat => out.[of_Z (Z.of_nat j)]) (seq 0 (List.length qsrc))) false
              = f (of_Z (Z.of_nat j))).
    { intros j Hj.
      rewrite (nth_indep _ false (out.[of_Z (Z.of_nat 0)])) by (rewrite Hlen; exact Hj).
      rewrite (map_nth (fun j : nat => out.[of_Z (Z.of_nat j)])).
      rewrite seq_nth by exact Hj. simpl.
      apply Ho. rewrite to_of_small by lia. lia. }
    split.
    - split.
      + rewrite Hlen. refine (eq_trans _ (eq_sym HLo)). exact (eq_sym Hm).
      + intros j Hj. rewrite Hlen in Hj.
        exists (out.[of_Z (Z.of_nat j)]). split.
        * rewrite nth_error_map, nth_error_seq.
          destruct (Nat.ltb_spec j (List.length qsrc)); [reflexivity | lia].
        * reflexivity.
    - apply output_fields. unfold isahasa_columns_spec. fold src rs dst qsrc qrs qdst. split.
      + unfold len. rewrite Hlen. reflexivity.
      + intros j Hj. rewrite Hnth by exact Hj.
        assert (J : (j < List.length queries)%nat) by
          (unfold qsrc, sources in Hj; rewrite length_map in Hj; exact Hj).
        rewrite (nth_error_nth qsrc j EmptyString (Cq j Hj)).
        rewrite (nth_error_nth qdst j EmptyString (Cqd j ltac:(rewrite length_map; exact J))).
        rewrite (nth_error_nth qrs j IsA (Cqr j ltac:(rewrite length_map; exact J))).
        unfold f.
        apply (answer_ok st (n + n) ia ib T W N I LI' G HN HT).
        * apply Vq. apply in_or_app. left. rewrite <- (nth_error_nth qsrc j EmptyString (Cq j Hj)).
          apply nth_In. exact Hj.
        * apply Vq. apply in_or_app. right.
           rewrite <- (nth_error_nth qdst j EmptyString (Cqd j ltac:(rewrite length_map; exact J))).
           apply nth_In. unfold qdst, targets. now rewrite length_map.
  Qed.

End Correct.

(* ------------------------------------------------------------------ *)
(* The spec's items, at top level                                      *)
(* ------------------------------------------------------------------ *)

Definition isahasa : relation_array -> relation_array -> array bool := isahasa_impl.
Elpi complexity isahasa.
Definition isahasa_correct := impl_correct.

(* ------------------------------------------------------------------ *)
(* Cost                                                                *)
(* ------------------------------------------------------------------ *)

#[local] Arguments Uint63.to_Z : simpl never.
#[local] Arguments gap : simpl never.
#[local] Arguments Zwf_well_founded : simpl never.

Ltac gen_bound T X L :=
  let Hc := fresh "Hc" in
  pose proof (L : (@cost T X <= _)%nat) as Hc;
  revert Hc; generalize (@cost T X); intros ? Hc.

Ltac zero_costs F := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with context [F] => change (@cost T X) with 0%nat end end.

Lemma bdec_time b (w : bool_cost stepsCM b) : (cost (bdec_cost stepsCM b w) <= 2)%nat.
Proof. destruct w; cbn; lia. Qed.
Arguments bdec_cost : simpl never.

Lemma gap_step n i : (i <? n) = true -> forall m, (Z.to_nat (gap n i) <= S m)%nat ->
  (Z.to_nat (gap n (i + 1)) <= m)%nat.
Proof.
  intros Hi m Hm. pose proof (proj1 (Uint63.ltb_spec _ _) Hi).
  assert (φ (i + 1) = φ i + 1)%Z by (zify; Z.to_euclidean_division_equations; lia).
  unfold gap in *. lia.
Qed.

Lemma gap_end n i m : (i <? n) = true -> (Z.to_nat (gap n i) <= m)%nat -> (0 < m)%nat.
Proof. intros Hi Hm. pose proof (proj1 (Uint63.ltb_spec _ _) Hi). unfold gap in Hm. lia. Qed.

Lemma hloop_time s sC len lenC i iC h hC H HC :
  (cost (extract (extract (extract (extract (hloop_cost stepsCM s sC) len lenC) i iC) h hC) H HC)
     <= Z.to_nat (gap len i) * 30 + 10)%nat.
Proof.
  unfold hloop_cost. cbn.
  match goal with |- context [@cost ?Ty (?G s sC len lenC i iC h hC H HC)] =>
    assert (HG : forall m i iC h hC H HC, (Z.to_nat (gap len i) <= m)%nat ->
       (cost (G s sC len lenC i iC h hC H HC) <= m * 30 + 10)%nat) end.
  { induction m as [|m IH]; intros i' iC' h' hC' [g] HC' Hm.
    { cost_simpl.
      pose proof (bdec_time (i' <? len) (bool_w (i' <? len))) as HB.
      cost_destruct (bdec (i' <? len)).
      - exfalso. pose proof (gap_end _ _ _ e Hm). lia.
      - cost_simpl. lia. }
    cost_simpl.
    pose proof (bdec_time (i' <? len) (bool_w (i' <? len))) as HB.
    cost_destruct (bdec (i' <? len)).
    - cost_simpl.
      pose proof (gap_step len i' e m Hm) as Hm'.
      match goal with |- context [@cost ?Ty (?F s sC len lenC ?a1 ?a2 ?a3 ?a4 ?h ?e)] =>
        gen_bound Ty (F s sC len lenC a1 a2 a3 a4 h e) (IH a1 a2 a3 a4 h e Hm') end.
      lia.
    - cost_simpl. lia. }
  match goal with |- context [@cost ?Ty (?G s sC len lenC i iC h hC H HC)] =>
    exact (HG _ i iC h hC H HC (le_n _) : (@cost Ty (G s sC len lenC i iC h hC H HC) <= _)%nat) end.
Qed.
Arguments hloop_cost : simpl never.

Lemma gap0 x : Z.to_nat (gap x 0) = Z.to_nat (φ x).
Proof. unfold gap. change (φ 0) with 0%Z. f_equal. lia. Qed.

Lemma hash_time s sC : (cost (hash_cost stepsCM s sC) <= Cost.size s * 30 + 20)%nat.
Proof.
  unfold hash_cost. cost_simpl.
  match goal with |- context [@cost ?Ty (extract (extract (extract (extract (hloop_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?h ?hc)] =>
    gen_bound Ty (extract (extract (extract (extract (hloop_cost stepsCM a aC) b bC) c cC) d dC) h hc)
      (hloop_time a aC b bC c cC d dC h hc) end.
  zero_costs hloop_cost.
  rewrite gap0 in Hc. change (Cost.size s) with (Z.to_nat (φ (PrimString.length s))). lia.
Qed.
Arguments hash_cost : simpl never.

Lemma walk_time s sC keys keysC nxt nxtC p pC H HC :
  (cost (extract (extract (extract (extract (walk_cost stepsCM s sC) keys keysC) nxt nxtC) p pC) H HC)
     <= Z.to_nat (φ p) * 40 + 20)%nat.
Proof.
  unfold walk_cost. cbn.
  match goal with |- context [@cost ?Ty (?G s sC keys keysC nxt nxtC p pC H HC)] =>
    assert (HG : forall m p pC H HC, (Z.to_nat (φ p) <= m)%nat ->
       (cost (G s sC keys keysC nxt nxtC p pC H HC) <= m * 40 + 20)%nat) end.
  { induction m as [|m IH]; intros p' pC' [g] HC' Hm.
    { cost_simpl.
      pose proof (bdec_time (p' =? 0) (bool_w (p' =? 0))) as HB.
      cost_destruct (bdec (p' =? 0)).
      - cost_simpl. lia.
      - exfalso. assert (φ p' = 0)%Z by (pose proof (to_Z_bounded p'); lia).
        assert (p' = 0) by (apply to_Z_inj; exact H0). subst p'. discriminate. }
    cost_simpl.
    pose proof (bdec_time (p' =? 0) (bool_w (p' =? 0))) as HB.
    cost_destruct (bdec (p' =? 0)).
    - cost_simpl. lia.
    - cost_simpl.
      cost_destruct (PrimString.compare keys.[p' - 1] s); cost_simpl.
      + lia.
      + pose proof (bdec_time (nxt.[p' - 1] <? p') (bool_w (nxt.[p' - 1] <? p'))) as HB2.
        cost_destruct (bdec (nxt.[p' - 1] <? p')); cost_simpl.
        * pose proof (proj1 (Uint63.ltb_spec _ _) e0) as Hq.
          assert (Hm' : (Z.to_nat (φ nxt.[p' - 1]) <= m)%nat) by (pose proof (to_Z_bounded nxt.[p' - 1]); lia).
          match goal with |- context [@cost ?Ty (?F s sC keys keysC nxt nxtC ?a1 ?a2 ?h ?e)] =>
            gen_bound Ty (F s sC keys keysC nxt nxtC a1 a2 h e) (IH a1 a2 h e Hm') end.
          lia.
        * lia.
      + pose proof (bdec_time (nxt.[p' - 1] <? p') (bool_w (nxt.[p' - 1] <? p'))) as HB2.
        cost_destruct (bdec (nxt.[p' - 1] <? p')); cost_simpl.
        * pose proof (proj1 (Uint63.ltb_spec _ _) e0) as Hq.
          assert (Hm' : (Z.to_nat (φ nxt.[p' - 1]) <= m)%nat) by (pose proof (to_Z_bounded nxt.[p' - 1]); lia).
          match goal with |- context [@cost ?Ty (?F s sC keys keysC nxt nxtC ?a1 ?a2 ?h ?e)] =>
            gen_bound Ty (F s sC keys keysC nxt nxtC a1 a2 h e) (IH a1 a2 h e Hm') end.
          lia.
        * lia. }
  match goal with |- context [@cost ?Ty (?G s sC keys keysC nxt nxtC p pC H HC)] =>
    exact (HG _ p pC H HC (le_n _) : (@cost Ty (G s sC keys keysC nxt nxtC p pC H HC) <= _)%nat) end.
Qed.
Arguments walk_cost : simpl never.

Lemma hkeys_time r rC : (cost (hkeys_cost stepsCM r rC) <= 2)%nat.
Proof. destruct rC. unfold hkeys_cost. cbn. lia. Qed.
Lemma hnxt_time r rC : (cost (hnxt_cost stepsCM r rC) <= 2)%nat.
Proof. destruct rC. unfold hnxt_cost. cbn. lia. Qed.
Lemma hhead_time r rC : (cost (hhead_cost stepsCM r rC) <= 2)%nat.
Proof. destruct rC. unfold hhead_cost. cbn. lia. Qed.
Lemma hcnt_time r rC : (cost (hcnt_cost stepsCM r rC) <= 2)%nat.
Proof. destruct rC. unfold hcnt_cost. cbn. lia. Qed.
Arguments hkeys_cost : simpl never.
Arguments hnxt_cost : simpl never.
Arguments hhead_cost : simpl never.
Arguments hcnt_cost : simpl never.

Ltac gen_small := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with
  | hkeys_cost stepsCM ?r ?rC => gen_bound T X (hkeys_time r rC)
  | hnxt_cost stepsCM ?r ?rC => gen_bound T X (hnxt_time r rC)
  | hhead_cost stepsCM ?r ?rC => gen_bound T X (hhead_time r rC)
  | hcnt_cost stepsCM ?r ?rC => gen_bound T X (hcnt_time r rC)
  | hash_cost stepsCM ?s ?sC => gen_bound T X (hash_time s sC)
  | bdec_cost stepsCM ?b ?w => gen_bound T X (bdec_time b w)
  | extract (extract (extract (extract (walk_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?h ?hc =>
      gen_bound T X (walk_time a aC b bC c cC d dC h hc)
  | context [walk_cost] => change (@cost T X) with 0%nat
  | set_cost _ _ _ => change (@cost T X) with 0%nat
  | extract (set_cost _ _ _) _ _ => change (@cost T X) with 0%nat
  | extract (extract (set_cost _ _ _) _ _) _ _ => change (@cost T X) with 0%nat
  | extract (extract (extract (set_cost _ _ _) _ _) _ _) _ _ => change (@cost T X) with 1%nat
  | make_cost _ _ _ => change (@cost T X) with 0%nat
  | extract (make_cost _ _ _) _ _ => change (@cost T X) with 0%nat
  | extract (extract (make_cost _ _ _) _ _) _ _ => change (@cost T X) with 1%nat
  end end.

Lemma lookup_time st stC s sC :
  (cost (extract (lookup_cost stepsCM st stC) s sC)
     <= Cost.size s * 30 + Z.to_nat (φ ((hhead st).[hash s])) * 40 + 60)%nat.
Proof.
  unfold lookup_cost. cost_simpl. gen_small. lia.
Qed.
Arguments lookup_cost : simpl never.

Lemma intern_time st stC s sC :
  (cost (extract (intern_cost stepsCM st stC) s sC)
     <= Cost.size s * 30 + Z.to_nat (φ ((hhead st).[hash s])) * 40 + 100)%nat.
Proof.
  unfold intern_cost. cost_simpl. gen_small.
  match goal with |- context [walk ?a ?b ?c ?d ?e =? 0] => cost_destruct (walk a b c d e =? 0) end;
  cost_simpl; gen_small; lia.
Qed.
Arguments intern_cost : simpl never.

(* lookup and intern are bounded: the walk lemmas join the tactic *)
Ltac gen_small ::= repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with
  | hkeys_cost stepsCM ?r ?rC => gen_bound T X (hkeys_time r rC)
  | hnxt_cost stepsCM ?r ?rC => gen_bound T X (hnxt_time r rC)
  | hhead_cost stepsCM ?r ?rC => gen_bound T X (hhead_time r rC)
  | hcnt_cost stepsCM ?r ?rC => gen_bound T X (hcnt_time r rC)
  | hash_cost stepsCM ?s ?sC => gen_bound T X (hash_time s sC)
  | bdec_cost stepsCM ?b ?w => gen_bound T X (bdec_time b w)
  | extract (extract (extract (extract (walk_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?h ?hc =>
      gen_bound T X (walk_time a aC b bC c cC d dC h hc)
  | context [walk_cost] => change (@cost T X) with 0%nat
  | extract (intern_cost stepsCM ?a ?aC) ?b ?bC => gen_bound T X (intern_time a aC b bC)
  | intern_cost stepsCM ?a ?aC => change (@cost T X) with 0%nat
  | extract (lookup_cost stepsCM ?a ?aC) ?b ?bC => gen_bound T X (lookup_time a aC b bC)
  | lookup_cost stepsCM ?a ?aC => change (@cost T X) with 0%nat
  | set_cost _ _ _ => change (@cost T X) with 0%nat
  | extract (set_cost _ _ _) _ _ => change (@cost T X) with 0%nat
  | extract (extract (set_cost _ _ _) _ _) _ _ => change (@cost T X) with 0%nat
  | extract (extract (extract (set_cost _ _ _) _ _) _ _) _ _ => change (@cost T X) with 1%nat
  | make_cost _ _ _ => change (@cost T X) with 0%nat
  | extract (make_cost _ _ _) _ _ => change (@cost T X) with 0%nat
  | extract (extract (make_cost _ _ _) _ _) _ _ => change (@cost T X) with 1%nat
  end end.

Fixpoint ssum (f : nat -> nat) (s k : nat) : nat :=
  match k with O => O | S k' => (f s + ssum f (S s) k')%nat end.

Definition wl (source : bool) (t : relation_array) (j : nat) : nat :=
  Cost.size ((if source then src_at else dst_at) t (Uint63.of_Z (Z.of_nat j))).

Lemma wl_at source t k : wl source t (Z.to_nat (φ k)) = Cost.size ((if source then src_at else dst_at) t k).
Proof.
  unfold wl. rewrite Z2Nat.id by (pose proof (to_Z_bounded k); lia). rewrite of_to_Z. reflexivity.
Qed.

Lemma ssum_step f Q k m : (k <? Q) = true ->
  ssum f (Z.to_nat (φ k)) (S m) = (f (Z.to_nat (φ k)) + ssum f (Z.to_nat (φ (k + 1))) m)%nat.
Proof.
  intros Hk. pose proof (proj1 (Uint63.ltb_spec _ _) Hk).
  assert (E : φ (k + 1) = (φ k + 1)%Z) by (zify; Z.to_euclidean_division_equations; lia).
  assert (E2 : Z.to_nat (φ (k + 1)) = S (Z.to_nat (φ k))) by (rewrite E; pose proof (to_Z_bounded k); lia).
  rewrite E2. reflexivity.
Qed.

Lemma gap_step_eq n i m : (i <? n) = true -> Z.to_nat (gap n i) = S m ->
  Z.to_nat (gap n (i + 1)) = m.
Proof.
  intros Hi Hm. pose proof (proj1 (Uint63.ltb_spec _ _) Hi).
  assert (φ (i + 1) = φ i + 1)%Z by (zify; Z.to_euclidean_division_equations; lia).
  unfold gap in *. lia.
Qed.

Arguments ssum : simpl never.
Arguments wl : simpl never.

Lemma head_le st cap s : HTinv st cap ->
  (Z.to_nat (φ ((hhead st).[hash s])) <= Z.to_nat (φ cap))%nat.
Proof.
  intros I. pose proof (hi_head _ _ I (hash s) (hash_bound s)). pose proof (hi_cnt _ _ I). lia.
Qed.

Ltac unpack_relation xf xfC i :=
  let w := fresh "rowC" in let row := fresh "row" in
  set (w := array_elems xfC i) in *; clearbody w;
  set (row := @PArray.get relation_cell xf i) in *;
  change (relationship_cost stepsCM pstr (string_cost stepsCM) row) in w;
  clearbody row; destruct w;
  cbn [subject_cost relationship_kind_cost object_cost extract projT1 projT2 cost] in *.

Lemma src_at_time xf xfC i iC :
  (cost (extract (src_at_cost stepsCM xf xfC) i iC) <= 12)%nat.
Proof. unfold src_at_cost. cost_simpl. unpack_relation xf xfC i. lia. Qed.

Lemma dst_at_time xf xfC i iC :
  (cost (extract (dst_at_cost stepsCM xf xfC) i iC) <= 12)%nat.
Proof. unfold dst_at_cost. cost_simpl. unpack_relation xf xfC i. lia. Qed.

Lemma kind_at_time xf xfC i iC :
  (cost (extract (kind_at_cost stepsCM xf xfC) i iC) <= 12)%nat.
Proof. unfold kind_at_cost. cost_simpl. unpack_relation xf xfC i. lia. Qed.

Ltac gen_fields := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with
  | extract (src_at_cost stepsCM ?a ?aC) ?i ?iC => gen_bound T X (src_at_time a aC i iC)
  | extract (dst_at_cost stepsCM ?a ?aC) ?i ?iC => gen_bound T X (dst_at_time a aC i iC)
  | extract (kind_at_cost stepsCM ?a ?aC) ?i ?iC => gen_bound T X (kind_at_time a aC i iC)
  | src_at_cost _ _ _ => change (@cost T X) with 0%nat
  | dst_at_cost _ _ _ => change (@cost T X) with 0%nat
  | kind_at_cost _ _ _ => change (@cost T X) with 0%nat
  end end.

Lemma iloop_time xf xfC n nC i iC st stC ia iaC ib ibC H HC cap :
  (φ n <= 10000)%Z -> φ cap = (φ n + φ n)%Z -> (φ i <= φ n)%Z ->
  HTinv st cap -> (φ (hcnt st) <= φ i + φ i)%Z ->
  (cost (extract (extract (extract (extract (extract (extract (iloop_cost stepsCM xf xfC) n nC) i iC) st stC) ia iaC) ib ibC) H HC)
     <= ssum (wl true xf) (Z.to_nat (φ i)) (Z.to_nat (gap n i)) * 30
      + ssum (wl false xf) (Z.to_nat (φ i)) (Z.to_nat (gap n i)) * 30
      + Z.to_nat (gap n i) * (Z.to_nat (φ cap) * 80 + 360) + 20)%nat.
Proof.
  intros Hn Hcap.
  unfold iloop_cost. cbn.
  match goal with |- context [@cost ?Ty (?G xf xfC n nC i iC st stC ia iaC ib ibC H HC)] =>
    assert (HG : forall m i iC st stC ia iaC ib ibC H HC, Z.to_nat (gap n i) = m ->
       (φ i <= φ n)%Z -> HTinv st cap -> (φ (hcnt st) <= φ i + φ i)%Z ->
       (cost (G xf xfC n nC i iC st stC ia iaC ib ibC H HC)
         <= ssum (wl true xf) (Z.to_nat (φ i)) m * 30 + ssum (wl false xf) (Z.to_nat (φ i)) m * 30
            + m * (Z.to_nat (φ cap) * 80 + 360) + 20)%nat) end.
  { induction m as [|m IH]; intros i' iC' st' stC' ia' iaC' ib' ibC' [g] HC' Hm Hi I Hc.
    { remember (ssum (wl true xf) (Z.to_nat (φ i')) 0 * 30 + ssum (wl false xf) (Z.to_nat (φ i')) 0 * 30
            + 0 * (Z.to_nat (φ cap) * 80 + 360) + 20)%nat as R eqn:HR.
      cost_simpl.
      pose proof (bdec_time (i' <? n) (bool_w (i' <? n))) as HB.
      cost_destruct (bdec (i' <? n)).
      - exfalso. pose proof (proj1 (Uint63.ltb_spec _ _) e). unfold gap in Hm. lia.
      - cost_simpl. subst R. lia. }
    remember (ssum (wl true xf) (Z.to_nat (φ i')) (S m) * 30 + ssum (wl false xf) (Z.to_nat (φ i')) (S m) * 30
            + S m * (Z.to_nat (φ cap) * 80 + 360) + 20)%nat as R eqn:HR.
    cost_simpl.
    pose proof (bdec_time (i' <? n) (bool_w (i' <? n))) as HB.
    cost_destruct (bdec (i' <? n)).
    - cost_simpl.
      pose proof (gap_step_eq n i' m e Hm) as Hm'.
      pose proof (proj1 (Uint63.ltb_spec _ _) e) as Hin.
      gen_small.
      pose proof (head_le st' cap (src_at xf i') I) as Hh1.
      cost_destruct_witness (intern st' (src_at xf i')) as [st1 st1C a aC] eqn:E1.
      cost_simpl. gen_small.
      destruct (intern_spec st' cap _ st1 a I ltac:(lia) E1) as (I1 & _ & _ & Ic1 & _ & _).
      pose proof (head_le st1 cap (dst_at xf i') I1) as Hh2.
      cost_destruct_witness (intern st1 (dst_at xf i')) as [st2 st2C b bC] eqn:E2.
      cost_simpl. gen_small.
      destruct (intern_spec st1 cap _ st2 b I1 ltac:(lia) E2) as (I2 & _ & _ & Ic2 & _ & _).
      assert (Hi1 : φ (i' + 1) = (φ i' + 1)%Z) by (zify; Z.to_euclidean_division_equations; lia).
      match goal with |- context [@cost ?Ty (?F xf xfC n nC ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?h ?e)] =>
        gen_bound Ty (F xf xfC n nC a1 a2 a3 a4 a5 a6 a7 a8 h e)
          (IH a1 a2 a3 a4 a5 a6 a7 a8 h e Hm' ltac:(lia) I2 ltac:(lia)) end.
      subst R. rewrite !(ssum_step _ n i' m e), !wl_at.
      clear Hi1 E1 E2 I I1 I2.
      gen_fields. clear - HB Hc0 Hc1 Hc2 Hc3 Hc4 Hh1 Hh2.
      rewrite (Nat.mul_succ_l m), !Nat.mul_add_distr_r.
      match goal with
      | Hc0 : (_ <= ?a * 30 + _ + _)%nat, Hc1 : (_ <= ?b * 30 + _ + _)%nat
        |- (?l <= _)%nat =>
        change (l <= a * 30 + ssum (wl true xf) (to_nat (i' + 1)) m * 30
                  + (b * 30 + ssum (wl false xf) (to_nat (i' + 1)) m * 30)
                  + (m * (to_nat cap * 80 + 360) + (to_nat cap * 80 + 360)) + 20)%nat
      end. lia.
    - cost_simpl. subst R. lia. }
  intros Hi I Hc.
  match goal with |- context [@cost ?Ty (?G xf xfC n nC i iC st stC ia iaC ib ibC H HC)] =>
    exact (HG _ i iC st stC ia iaC ib ibC H HC eq_refl Hi I Hc : (@cost Ty (G xf xfC n nC i iC st stC ia iaC ib ibC H HC) <= _)%nat) end.
Qed.
Arguments iloop_cost : simpl never.


Lemma getbit_time T TC W WC u uC v vC :
  (cost (extract (extract (extract (getbit_cost stepsCM T TC) W WC) u uC) v vC) <= 30)%nat.
Proof. unfold getbit_cost. cost_simpl. lia. Qed.
Arguments getbit_cost : simpl never.

Lemma setbit_time T TC W WC u uC v vC :
  (cost (extract (extract (extract (setbit_cost stepsCM T TC) W WC) u uC) v vC) <= 40)%nat.
Proof. unfold setbit_cost. cost_simpl. gen_small. lia. Qed.
Arguments setbit_cost : simpl never.

Ltac gen_bits := repeat match goal with |- context [@cost ?T ?X] =>
  lazymatch X with
  | extract (extract (extract (getbit_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC =>
      gen_bound T X (getbit_time a aC b bC c cC d dC)
  | context [getbit_cost] => change (@cost T X) with 0%nat
  | extract (extract (extract (setbit_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC =>
      gen_bound T X (setbit_time a aC b bC c cC d dC)
  | context [setbit_cost] => change (@cost T X) with 0%nat
  end end.


#[local] Arguments setbit : simpl never.
#[local] Arguments getbit : simpl never.
#[local] Arguments eloop : simpl never.

Ltac fix_of f := let b := eval cbv beta delta [f] in (f stepsCM) in
  match b with context [?F] => is_fix F; exact F end.

Lemma bdec_expr_time b (mb : CostM (bool_cost stepsCM b)) :
  (cost (expr_app (pure (bdec_cost stepsCM)) b mb) <= cost mb + 3)%nat.
Proof.
  pose proof (bdec_time b (extract mb)) as Hb. unfold expr_app. cbn. rewrite ?cost_price, ?cost_step. cbn. lia.
Qed.

Ltac hide_bdec := match goal with |- context [@cost ?T (expr_app (pure (bdec_cost stepsCM)) ?b ?mb)] =>
  let Hb := fresh "Hbd" in
  pose proof (bdec_expr_time b mb : (@cost T (expr_app (pure (bdec_cost stepsCM)) b mb) <= _)%nat) as Hb;
  revert Hb; generalize (@cost T (expr_app (pure (bdec_cost stepsCM)) b mb)); intros ? Hb;
  cbn in Hb end.

Ltac loop_head t := cost_unfold_fix; cbn beta iota zeta; rewrite ?cost_cast, ?cost_expr_step, ?cost_expr_seq;
  hide_bdec; cost_destruct t; cbn beta iota zeta delta [Acc_inv].

Definition eloop_fix := ltac:(fix_of eloop_cost).

Lemma eloop_fix_time xf xfC ia iaC ib ibC k kC W WC n nC :
  forall m l lC T TC H HC, (Z.to_nat (gap n l) <= m)%nat ->
  (cost (eloop_fix xf xfC ia iaC ib ibC k kC W WC n nC l lC T TC H HC) <= m * 200 + 20)%nat.
Proof.
  induction m as [|m IH]; intros l' lC' T' TC' [g] HC' Hm.
  { loop_head (bdec (l' <? n)).
    - exfalso. pose proof (gap_end _ _ _ e Hm). lia.
    - cost_simpl. lia. }
  loop_head (bdec (l' <? n)).
  - pose proof (gap_step n l' e m Hm) as Hm'.
    cost_simpl.
    gen_bits.
    match goal with |- context [@cost ?Ty (?F xf xfC ia iaC ib ibC k kC W WC n nC ?a1 ?a2 ?a3 ?a4 ?h ?e)] =>
        gen_bound Ty (F xf xfC ia iaC ib ibC k kC W WC n nC a1 a2 a3 a4 h e) (IH a1 a2 a3 a4 h e Hm') end.
     gen_fields. cost_destruct (kind_at xf l'); cost_simpl; gen_fields; gen_bits; lia.
  - cost_simpl. lia.
Qed.

Lemma eloop_time xf xfC ia iaC ib ibC k kC W WC n nC l lC T TC H HC :
  (cost (extract (extract (extract (extract (extract (extract (extract (extract (eloop_cost stepsCM xf xfC) ia iaC) ib ibC) k kC) W WC) n nC) l lC) T TC) H HC)
     <= Z.to_nat (gap n l) * 200 + 20)%nat.
Proof.
  change (cost (eloop_fix xf xfC ia iaC ib ibC k kC W WC n nC l lC T TC H HC) <= Z.to_nat (gap n l) * 200 + 20)%nat.
  apply eloop_fix_time. lia.
Qed.
Arguments eloop_cost : simpl never.

#[local] Arguments rowor : simpl never.
#[local] Arguments fw_inner : simpl never.
#[local] Arguments fw_outer : simpl never.

Definition rowor_fix := ltac:(fix_of rowor_cost).

Lemma rowor_fix_time W WC u uC w wC :
  forall m T TC j jC H HC, (Z.to_nat (gap W j) <= m)%nat ->
  (cost (rowor_fix T TC W WC u uC w wC j jC H HC) <= m * 80 + 10)%nat.
Proof.
  induction m as [|m IH]; intros T' TC' j' jC' [g] HC' Hm.
  { loop_head (bdec (j' <? W)).
    - exfalso. pose proof (gap_end _ _ _ e Hm). lia.
    - cost_simpl. lia. }
  loop_head (bdec (j' <? W)).
  - pose proof (gap_step W j' e m Hm) as Hm'.
    cost_simpl. gen_small.
    match goal with |- context [@cost ?Ty (?F ?a1 ?a2 W WC u uC w wC ?a3 ?a4 ?h ?e)] =>
      gen_bound Ty (F a1 a2 W WC u uC w wC a3 a4 h e) (IH a1 a2 a3 a4 h e Hm') end.
    lia.
  - cost_simpl. lia.
Qed.

Lemma rowor_time T TC W WC u uC w wC j jC H HC :
  (cost (extract (extract (extract (extract (extract (rowor_cost stepsCM T TC) W WC) u uC) w wC) j jC) H HC)
     <= Z.to_nat (gap W j) * 80 + 10)%nat.
Proof.
  change (cost (rowor_fix T TC W WC u uC w wC j jC H HC) <= Z.to_nat (gap W j) * 80 + 10)%nat.
  apply rowor_fix_time. lia.
Qed.
Arguments rowor_cost : simpl never.

Definition fw_inner_fix := ltac:(fix_of fw_inner_cost).

Lemma fw_inner_fix_time N NC W WC w wC :
  forall m T TC u uC H HC, (Z.to_nat (gap N u) <= m)%nat ->
  (cost (fw_inner_fix T TC N NC W WC w wC u uC H HC) <= m * (Z.to_nat (φ W) * 80 + 100) + 10)%nat.
Proof.
  induction m as [|m IH]; intros T' TC' u' uC' [g] HC' Hm.
  { loop_head (bdec (u' <? N)).
    - exfalso. pose proof (gap_end _ _ _ e Hm). lia.
    - cost_simpl. lia. }
  loop_head (bdec (u' <? N)).
  - pose proof (gap_step N u' e m Hm) as Hm'.
    cost_simpl. gen_small. gen_bits.
    match goal with |- context [@cost ?Ty (extract (extract (extract (extract (extract (rowor_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?f ?fC) ?h ?hc)] =>
      gen_bound Ty (extract (extract (extract (extract (extract (rowor_cost stepsCM a aC) b bC) c cC) d dC) f fC) h hc)
        (rowor_time a aC b bC c cC d dC f fC h hc) end.
    zero_costs rowor_cost.
    match goal with |- context [@cost ?Ty (?F ?a1 ?a2 N NC W WC w wC ?a3 ?a4 ?h ?e)] =>
      gen_bound Ty (F a1 a2 N NC W WC w wC a3 a4 h e) (IH a1 a2 a3 a4 h e Hm') end.
    rewrite gap0 in Hc0.
    generalize (extract (extract (extract (extract (getbit_cost stepsCM T' TC') W WC) u' uC') w wC)).
    destruct (getbit T' W u' w); intros _; cbn [cost]; lia.
  - cost_simpl. lia.
Qed.

Lemma fw_inner_time T TC N NC W WC w wC u uC H HC :
  (cost (extract (extract (extract (extract (extract (fw_inner_cost stepsCM T TC) N NC) W WC) w wC) u uC) H HC)
     <= Z.to_nat (gap N u) * (Z.to_nat (φ W) * 80 + 100) + 10)%nat.
Proof.
  change (cost (fw_inner_fix T TC N NC W WC w wC u uC H HC) <= Z.to_nat (gap N u) * (Z.to_nat (φ W) * 80 + 100) + 10)%nat.
  apply fw_inner_fix_time. lia.
Qed.
Arguments fw_inner_cost : simpl never.

Definition fw_outer_fix := ltac:(fix_of fw_outer_cost).

Lemma fw_outer_fix_time N NC W WC :
  forall m T TC w wC H HC, (Z.to_nat (gap N w) <= m)%nat ->
  (cost (fw_outer_fix T TC N NC W WC w wC H HC)
     <= m * (Z.to_nat (φ N) * (Z.to_nat (φ W) * 80 + 100) + 100) + 10)%nat.
Proof.
  induction m as [|m IH]; intros T' TC' w' wC' [g] HC' Hm.
  { loop_head (bdec (w' <? N)).
    - exfalso. pose proof (gap_end _ _ _ e Hm). lia.
    - cost_simpl. lia. }
  loop_head (bdec (w' <? N)).
  - pose proof (gap_step N w' e m Hm) as Hm'.
    cost_simpl. gen_small.
    match goal with |- context [@cost ?Ty (extract (extract (extract (extract (extract (fw_inner_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?f ?fC) ?h ?hc)] =>
      gen_bound Ty (extract (extract (extract (extract (extract (fw_inner_cost stepsCM a aC) b bC) c cC) d dC) f fC) h hc)
        (fw_inner_time a aC b bC c cC d dC f fC h hc) end.
    zero_costs fw_inner_cost.
    match goal with |- context [@cost ?Ty (?F ?a1 ?a2 N NC W WC ?a3 ?a4 ?h ?e)] =>
      gen_bound Ty (F a1 a2 N NC W WC a3 a4 h e) (IH a1 a2 a3 a4 h e Hm') end.
    rewrite gap0 in Hc.
    lia.
  - cost_simpl. lia.
Qed.

Lemma fw_outer_time T TC N NC W WC w wC H HC :
  (cost (extract (extract (extract (extract (fw_outer_cost stepsCM T TC) N NC) W WC) w wC) H HC)
     <= Z.to_nat (gap N w) * (Z.to_nat (φ N) * (Z.to_nat (φ W) * 80 + 100) + 100) + 10)%nat.
Proof.
  change (cost (fw_outer_fix T TC N NC W WC w wC H HC) <= Z.to_nat (gap N w) * (Z.to_nat (φ N) * (Z.to_nat (φ W) * 80 + 100) + 100) + 10)%nat.
  apply fw_outer_fix_time. lia.
Qed.
Arguments fw_outer_cost : simpl never.

#[local] Arguments lookup : simpl never.
#[local] Arguments intern : simpl never.
#[local] Arguments hash : simpl never.
#[local] Arguments iloop : simpl never.
#[local] Arguments fill : simpl never.
#[local] Arguments answer : simpl never.

Lemma answer_time st stC T TC W WC k kC s1 s1C s2 s2C r rC cap : HTinv st cap ->
  (cost (extract (extract (extract (extract (extract (extract (answer_cost stepsCM st stC) T TC) W WC) k kC) s1 s1C) s2 s2C) r rC)
     <= Cost.size s1 * 30 + Cost.size s2 * 30 + Z.to_nat (φ cap) * 80 + 300)%nat.
Proof.
  intros I. pose proof (head_le st cap s1 I). pose proof (head_le st cap s2 I).
  unfold answer_cost. cost_simpl. gen_small. gen_bits.
  cost_destruct (lookup st s1 =? 0); cost_simpl; [lia|].
  cost_destruct (lookup st s2 =? 0); cost_simpl; [lia|].
  destruct rC; cost_simpl; gen_bits.
  - cost_destruct (lookup st s1 =? lookup st s2); cost_simpl; gen_bits; lia.
  - lia.
Qed.
Arguments answer_cost : simpl never.

Definition fill_fix := ltac:(fix_of fill_cost).

Lemma fill_fix_time f fC m mC (gw : nat -> nat) :
  (forall j jC, (cost (fC j jC) <= gw (Z.to_nat (φ j)))%nat) ->
  forall c j jC out outC H HC, Z.to_nat (gap m j) = c ->
  (cost (fill_fix f fC m mC j jC out outC H HC) <= ssum gw (Z.to_nat (φ j)) c + c * 50 + 10)%nat.
Proof.
  intros Hf.
  induction c as [|c IH]; intros j' jC' out' outC' [g] HC' Hm.
  { loop_head (bdec (j' <? m)).
    - exfalso. pose proof (proj1 (Uint63.ltb_spec _ _) e). unfold gap in Hm. lia.
    - cost_simpl. lia. }
  loop_head (bdec (j' <? m)).
  - pose proof (gap_step_eq m j' c e Hm) as Hm'.
    cost_simpl. gen_small.
    pose proof (Hf j' jC') as Hf1.
    match goal with |- context [@cost ?Ty (fill_fix f fC m mC ?a1 ?a2 ?a3 ?a4 ?h ?e)] =>
      gen_bound Ty (fill_fix f fC m mC a1 a2 a3 a4 h e) (IH a1 a2 a3 a4 h e Hm') end.
    rewrite (ssum_step _ m j' c e).
    lia.
  - cost_simpl. lia.
Qed.

Lemma fill_time f fC m mC j jC out outC H HC (gw : nat -> nat) :
  (forall j jC, (cost (fC j jC) <= gw (Z.to_nat (φ j)))%nat) ->
  (cost (extract (extract (extract (extract (fill_cost stepsCM f fC) m mC) j jC) out outC) H HC)
     <= ssum gw (Z.to_nat (φ j)) (Z.to_nat (gap m j)) + Z.to_nat (gap m j) * 50 + 10)%nat.
Proof.
  intros Hf.
  change (cost (fill_fix f fC m mC j jC out outC H HC) <= ssum gw (Z.to_nat (φ j)) (Z.to_nat (gap m j)) + Z.to_nat (gap m j) * 50 + 10)%nat.
  apply fill_fix_time; [exact Hf | reflexivity].
Qed.
Arguments fill_cost : simpl never.

Lemma HT0 (n : int) : (φ n <= 10000)%Z ->
  HTinv (mkht (PArray.make@{Set} (n + n) ""%pstring) (PArray.make@{Set} (n + n) 0)
              (PArray.make@{Set} 1024 0) 0) (n + n).
Proof.
  intros Hn.
  assert (Hn2 : (φ (n + n)) = ((φ n) + (φ n))%Z) by (apply add_small; lia).
  constructor; cbn [hkeys hnxt hhead hcnt].
  - lia.
  - apply glength_make. lia.
  - apply glength_make. lia.
  - reflexivity.
  - change (φ 0) with 0%Z. lia.
  - intros j Hj. change (φ 0) with 0%Z in Hj. pose proof (to_Z_bounded j). lia.
  - intros b _.
    replace ((PArray.make@{Set} 1024 0).[b]) with 0 by (symmetry; exact (get_make int 0 1024 b)).
    change (φ 0) with 0%Z. lia.
  - intros j Hj. change (φ 0) with 0%Z in Hj. pose proof (to_Z_bounded j). lia.
  - intros j1 j2 Hj. change (φ 0) with 0%Z in Hj. pose proof (to_Z_bounded j1). lia.
Qed.

Lemma iloop_post xf n st ia ib H :
  (φ n <= 10000)%Z ->
  iloop xf n 0 (mkht (PArray.make@{Set} (n + n) ""%pstring) (PArray.make@{Set} (n + n) 0)
              (PArray.make@{Set} 1024 0) 0) (PArray.make@{Set} n 0) (PArray.make@{Set} n 0) H = (st, ia, ib) ->
  HTinv st (n + n) /\ (φ (hcnt st) <= φ n + φ n)%Z.
Proof.
  intros Hn Eil.
  assert (Hn2 : (φ (n + n)) = ((φ n) + (φ n))%Z) by (apply add_small; lia).
  destruct (iloop_spec xf n (n + n) Hn Hn2 _ 0 _
                (PArray.make@{Set} n 0) (PArray.make@{Set} n 0) H eq_refl
                ltac:(change (φ 0) with 0%Z; pose proof (to_Z_bounded n); lia)
                ltac:(apply glength_make; lia) ltac:(apply glength_make; lia) (HT0 n Hn)
                ltac:(simpl; change (φ 0) with 0%Z; lia)
                ltac:(intros l Hl; change (φ 0) with 0%Z in Hl; pose proof (to_Z_bounded l); lia)
                ltac:(intros j Hj; simpl in Hj; change (φ 0) with 0%Z in Hj;
                      pose proof (to_Z_bounded j); lia)
                st ia ib Eil) as (I & Hcnt & _ & _).
  split; [exact I | lia].
Qed.

Lemma ssum_S f s c : ssum f s (S c) = (f s + ssum f (S s) c)%nat.
Proof. reflexivity. Qed.
Lemma ssum_O f s : ssum f s 0 = 0%nat.
Proof. reflexivity. Qed.

Lemma ssum_lin f g K s c :
  ssum (fun j => f j * 30 + g j * 30 + K)%nat s c = (ssum f s c * 30 + ssum g s c * 30 + c * K)%nat.
Proof.
  revert s. induction c as [|c IH]; intros s.
  - rewrite !ssum_O. lia.
  - rewrite !ssum_S, IH. lia.
Qed.

Lemma fw_mono x y X Y : (x <= X)%nat -> (y <= Y)%nat ->
  (x * (x * (y * 80 + 100) + 100) <= X * (X * (Y * 80 + 100) + 100))%nat.
Proof.
  intros Hx Hy.
  apply Nat.mul_le_mono; [exact Hx|].
  apply Nat.add_le_mono_r. apply Nat.mul_le_mono; [exact Hx|].
  apply Nat.add_le_mono_r. apply Nat.mul_le_mono_r. exact Hy.
Qed.

Lemma isahasa_impl_time xf xfC xq xqC :
  (φ (PArray.length xf) <= 10000)%Z ->
  (cost (extract (isahasa_impl_cost stepsCM xf xfC) xq xqC)
   <= ssum (wl true xf) 0 (Cost.size xf) * 30 + ssum (wl false xf) 0 (Cost.size xf) * 30
    + ssum (wl true xq) 0 (Cost.size xq) * 30 + ssum (wl false xq) 0 (Cost.size xq) * 30
    + Cost.size xf * (Cost.size xf * 160 + 660)
    + (Cost.size xf * 4) * ((Cost.size xf * 4) * ((Cost.size xf * 4 + 1) * 80 + 100) + 100)
    + Cost.size xq * (Cost.size xf * 160 + 500) + 1000)%nat.
Proof.
  intros Hn.
  match goal with |- (_ <= ?R)%nat => remember R as RHS eqn:HRHS end.
  unfold isahasa_impl_cost. cbn beta iota zeta delta [extract pure]. rewrite ?cost_expr_seq, ?extract_expr_seq.
  match goal with |- (?A + (?B + (?C + (?D + ?E))) <= _)%nat =>
    assert (HA : (A <= 10)%nat) by (cost_simpl; gen_small; lia);
    assert (HB : (B <= 10)%nat) by (cost_simpl; gen_small; lia);
    assert (HC : (C <= 20)%nat) by (cost_simpl; gen_small; lia);
    revert HA HB HC; generalize A B C; intros a b c HA HB HC end.
  match goal with |- context [@PArray.length ?A xf] => set (n := @PArray.length A xf) in * end.
  assert (Hn2 : φ (n + n) = (φ n + φ n)%Z) by (apply add_small; lia).
  pose proof (HT0 n Hn) as I0.
  match goal with |- (a + (b + (c + (?D + ?E))) <= _)%nat =>
    assert (HD : (D <= ssum (wl true xf) 0 (Z.to_nat (φ n)) * 30 + ssum (wl false xf) 0 (Z.to_nat (φ n)) * 30
                      + Z.to_nat (φ n) * (Z.to_nat (φ n) * 160 + 360) + 100)%nat);
    [ | revert HD; generalize D; intros d HD] end.
  { cost_simpl. gen_small.
    match goal with |- context [@cost ?Ty (extract (extract (extract (extract (extract (extract (iloop_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC) ?f ?fC) ?h ?hc)] =>
      gen_bound Ty (extract (extract (extract (extract (extract (extract (iloop_cost stepsCM a aC) b bC) c cC) d dC) e eC) f fC) h hc)
        (iloop_time a aC b bC c cC d dC e eC f fC h hc (n + n) Hn Hn2 ltac:(change (φ 0) with 0%Z; pose proof (to_Z_bounded n); lia) I0 ltac:(cbn [hcnt]; change (φ 0) with 0%Z; lia)) end.
    zero_costs iloop_cost.
    rewrite gap0 in Hc. change (φ 0) with 0%Z in Hc. change (Z.to_nat 0) with 0%nat in Hc. rewrite Hn2 in Hc.
    unfold n in *. lia. }
  rewrite cost_expr_step.
  match goal with |- context [iloop ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7] =>
    cost_destruct_witness (iloop a1 a2 a3 a4 a5 a6 a7) as [p pC ib ibC] eqn:Eil end.
  destruct pC as [st stC ia iaC].
  destruct (iloop_post _ _ _ _ _ _ Hn Eil) as [I Hk].
  cbn beta iota zeta. rewrite ?cost_expr_seq, ?extract_expr_seq, ?cost_expr_step.
  cbv beta iota zeta delta [projT1].
  repeat (rewrite ?cost_expr_seq, ?extract_expr_seq, ?cost_expr_step; cbv beta iota zeta delta [projT1]).
  match goal with |- context [@PArray.length ?A xq] => set (m := @PArray.length A xq) in * end.
  match goal with |- (a + (b + (c + (d + (1 + (?S1 + (1 + (?S2 + (?S3 + (?S4 + (?S5 + (?S6 + (?S7 + ?S8)))))))))))) <= _)%nat =>
    assert (H1 : (S1 <= 5)%nat) by (cost_simpl; lia);
    assert (H2 : (S2 <= 10)%nat) by (cost_simpl; gen_small; lia);
    assert (H3 : (S3 <= 10)%nat) by (cost_simpl; gen_small; lia);
    assert (H4 : (S4 <= 20)%nat) by (cost_simpl; gen_small; lia);
    assert (H7 : (S7 <= 10)%nat) by (cost_simpl; gen_small; lia);
    assert (H5 : (S5 <= Z.to_nat (φ n) * 200 + 100)%nat);
    [ | assert (H6 : (S6 <= Z.to_nat (φ (hcnt st + hcnt st)) * (Z.to_nat (φ (hcnt st + hcnt st)) * (Z.to_nat (φ ((hcnt st + hcnt st + 62) / 63)) * 80 + 100) + 100) + 100)%nat);
    [ | assert (H8 : (S8 <= ssum (wl true xq) 0 (Z.to_nat (φ m)) * 30 + ssum (wl false xq) 0 (Z.to_nat (φ m)) * 30 + Z.to_nat (φ m) * (Z.to_nat (φ (n + n)) * 80 + 500) + 100)%nat);
    [ | revert H1 H2 H3 H4 H5 H6 H7 H8; generalize S1 S2 S3 S4 S5 S6 S7 S8; intros s1 s2 s3 s4 s5 s6 s7 s8 H1 H2 H3 H4 H5 H6 H7 H8 ] ] ] end.
  { cost_simpl. gen_small.
    match goal with |- context [@cost ?Ty (extract (extract (extract (extract (extract (extract (extract (extract (eloop_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC) ?f ?fC) ?g ?gC) ?i ?iC) ?h ?hc)] =>
      gen_bound Ty (extract (extract (extract (extract (extract (extract (extract (extract (eloop_cost stepsCM a aC) b bC) c cC) d dC) e eC) f fC) g gC) i iC) h hc)
        (eloop_time a aC b bC c cC d dC e eC f fC g gC i iC h hc) end.
    zero_costs eloop_cost.
    rewrite gap0 in Hc. unfold n in *. lia. }
  { cost_simpl. gen_small.
    match goal with |- context [@cost ?Ty (extract (extract (extract (extract (fw_outer_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?h ?hc)] =>
      gen_bound Ty (extract (extract (extract (extract (fw_outer_cost stepsCM a aC) b bC) c cC) d dC) h hc)
        (fw_outer_time a aC b bC c cC d dC h hc) end.
    zero_costs fw_outer_cost.
    rewrite gap0 in Hc. lia. }
  { unfold n, m in *. cost_simpl. gen_small.
    match goal with |- context [@cost ?Ty (extract (extract (extract (extract (fill_cost stepsCM ?f ?fC) ?a ?aC) ?b ?bC) ?c ?cC) ?h ?hc)] =>
      assert (Hf : forall j jC, (cost (fC j jC) <= (fun j => wl true xq j * 30 + wl false xq j * 30 + (Z.to_nat (φ (PArray.length xf + PArray.length xf)) * 80 + 400)) (Z.to_nat (φ j)))%nat) end.
    { intros j jC. cbn beta. cost_simpl. gen_small.
      match goal with |- context [@cost ?Ty (extract (extract (extract (extract (extract (extract (answer_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC) ?f ?fC) ?g ?gC)] =>
        gen_bound Ty (extract (extract (extract (extract (extract (extract (answer_cost stepsCM a aC) b bC) c cC) d dC) e eC) f fC) g gC)
          (answer_time a aC b bC c cC d dC e eC f fC g gC _ I) end.
      zero_costs answer_cost.
       gen_fields. rewrite !wl_at.
       match goal with
       | Hc : (_ <= ?a * 30 + ?b * 30 + ?c * 80 + 300)%nat |- (?l <= _)%nat =>
           change (l <= a * 30 + b * 30 + (c * 80 + 400))%nat
       end. lia. }
    match goal with |- context [@cost ?Ty (extract (extract (extract (extract (fill_cost stepsCM ?f ?fC) ?a ?aC) ?b ?bC) ?c ?cC) ?h ?hc)] =>
      gen_bound Ty (extract (extract (extract (extract (fill_cost stepsCM f fC) a aC) b bC) c cC) h hc)
        (fill_time f fC a aC b bC c cC h hc _ Hf) end.
    zero_costs fill_cost. clear Hf.
    rewrite (ssum_lin (wl true xq) (wl false xq)) in Hc. rewrite gap0 in Hc. change (φ 0) with 0%Z in Hc.
    change (Z.to_nat 0) with 0%nat in Hc. lia. }
  (* the table geometry: k <= 2n names, N = 2k rows, W = ceil(N/63) words *)
  pose proof (to_Z_bounded (hcnt st)) as Bk.
  assert (EN : φ (hcnt st + hcnt st) = (φ (hcnt st) + φ (hcnt st))%Z) by (apply add_small; lia).
  assert (EW : φ ((hcnt st + hcnt st + 62) / 63) = ((φ (hcnt st + hcnt st) + 62) / 63)%Z)
    by (rewrite div_spec, add_small; [reflexivity | change (φ 62) with 62%Z; lia]).
  assert (HNN : (Z.to_nat (φ (hcnt st + hcnt st)) <= Z.to_nat (φ n) * 4)%nat) by lia.
  assert (HWW : (Z.to_nat (φ ((hcnt st + hcnt st + 62) / 63)) <= Z.to_nat (φ n) * 4 + 1)%nat)
    by (rewrite EW; change (φ 63) with 63%Z in *; lia).
  pose proof (fw_mono _ _ _ _ HNN HWW) as HM.
  assert (E2 : Z.to_nat (φ (n + n)) = (Z.to_nat (φ n) * 2)%nat) by (rewrite Hn2; lia).
  rewrite E2 in H8.
  clear -H1 H2 H3 H4 H5 H6 H7 H8 HA HB HC HD HM HRHS.
  subst RHS. change (Cost.size xf) with (Z.to_nat (φ n)). change (Cost.size xq) with (Z.to_nat (φ m)). lia.
Qed.
Arguments isahasa_impl_cost : simpl never.

Lemma name_sizes_sum a source s k :
  name_sizes_from a source s k = ssum (wl source a) s k.
Proof.
  revert s. induction k as [|k IH]; intros s.
  - rewrite ssum_O. reflexivity.
  - cbn [name_sizes_from]. rewrite ssum_S, IH.
    destruct source; reflexivity.
Qed.


Lemma final_arith (n m s : nat) :
  (s * 30 + n * (n * 160 + 660) + (n * 4) * ((n * 4) * ((n * 4 + 1) * 80 + 100) + 100)
   + m * (n * 160 + 500) + 1000
   <= (100 * 100) * ((n + m + 1) * (n + 1) * (n + 1) + s + 1) + 1000)%nat.
Proof. nia. Qed.

Theorem isahasa_time : exists c1 c2 : nat,
  forall (facts queries : list relation_record) (xf xq : relation_array),
  valid_input facts queries -> repr xf facts -> repr xq queries ->
  isahasa_time_spec c1 c2 (size xf) (size xq)
    (name_sizes xf true) (name_sizes xf false) (name_sizes xq true) (name_sizes xq false)
    (cost2 isahasa_cost xf xq).
Proof.
  exists (100 * 100)%nat, 1000%nat.
  intros facts queries xf xq Hv Rf Rq.
  destruct Hv as [Vn _ _ _ _ _].
  unfold len in Vn.
  assert (L : φ (PArray.length xf) = Z.of_nat (List.length facts)) by (symmetry; exact (proj1 Rf)).
  assert (Hn : (φ (PArray.length xf) <= 10000)%Z).
  { pose proof (proj1 (N2Z.inj_le _ _) (proj2 Vn)) as B.
    rewrite nat_N_Z in B.
    exact (eq_ind_r (fun z => (z <= 10000)%Z) B L). }
  unfold isahasa_time_spec, name_sizes.
  repeat rewrite name_sizes_sum.
  match goal with |- (_ <= ?R)%nat => remember R as RHS eqn:HRHS end.
  unfold cost2. rewrite call_cost2_eq. unfold isahasa_cost. cost_simpl.
  pose proof (isahasa_impl_time xf (witness xf) xq (witness xq) Hn) as Hb.
  cost_align Hb.
  revert Hb. match goal with |- (?A <= _)%nat -> _ => generalize A end. intros cb Hb.
  zero_costs isahasa_impl_cost.
  pose proof (final_arith (Cost.size xf) (Cost.size xq)
    (ssum (wl true xf) 0 (Cost.size xf) + ssum (wl false xf) 0 (Cost.size xf) +
     ssum (wl true xq) 0 (Cost.size xq) + ssum (wl false xq) 0 (Cost.size xq))) as FA.
  subst RHS.
  change (0 + cb <= 100 * 100 *
    ((size xf + size xq + 1) * (size xf + 1) * (size xf + 1)
     + ssum (wl true xf) 0 (size xf) + ssum (wl false xf) 0 (size xf)
     + ssum (wl true xq) 0 (size xq) + ssum (wl false xq) 0 (size xq) + 1)
    + 1000)%nat.
  clear -Hb FA. rewrite Nat.add_0_l.
  eapply Nat.le_trans; [exact Hb|].
  match type of FA with
  | (?lhs <= ?rhs)%nat =>
      eapply Nat.le_trans with (m := lhs);
      [ match goal with |- (?actual <= _)%nat =>
          replace lhs with actual by (rewrite !Nat.mul_add_distr_r; reflexivity);
          apply Nat.le_refl
        end
      | match goal with |- (_ <= ?target)%nat =>
          replace target with rhs by (repeat rewrite Nat.add_assoc; reflexivity);
          exact FA
        end ]
  end.
Qed.
