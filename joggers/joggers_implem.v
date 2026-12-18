(* Implementation of joggers (joggers.spec).  See README.md, section
   Implementation, for the algorithm and the structure of the proof. *)

From Joggers.spec Require Import Prelude.
From StdGalilei Require Import repr.
From Stdlib Require Import ZArith NArith List Uint63 PArray ZifyUint63 Lia Zwf.
From Stdlib Require Import Reals Lra Permutation.
From KattisLib Require Import Cost.
Import ListNotations.

Notation getl := Prelude.get.

Open Scope bool_scope.
Open Scope uint63_scope.
Open Scope array_scope.

Local Open Scope N_scope.
Definition trail_start (t : trail_record) := fst (fst t).
Definition trail_end (t : trail_record) := snd (fst t).
Definition trail_length (t : trail_record) := snd t.
Fixpoint column_chain (trail_starts trail_ends : list N)
  (from_node : N)
    (trails : list N) (to_node : N) : Prop :=
  match trails with
  | [] => from_node = to_node
  | j :: trails' => j < len trail_starts /\
      ((Prelude.get trail_starts j = from_node /\
        column_chain trail_starts trail_ends (Prelude.get trail_ends j)
          trails' to_node) \/
       (Prelude.get trail_ends j = from_node /\
        column_chain trail_starts trail_ends (Prelude.get trail_starts j)
          trails' to_node))
  end.

Definition column_route (trail_starts trail_ends : list N)
  (from_node : N)
    (trails : list N) (to_node : N) : Prop :=
  column_chain trail_starts trail_ends from_node trails to_node /\
    NoDup trails.

Definition column_in_woods (trail_lengths : list N)
  (spot : place) : Prop :=
  fst spot < len trail_lengths /\
  (0 <= snd spot <= rN (Prelude.get trail_lengths (fst spot)))%R.

Definition column_at_inter
  (trail_starts trail_ends trail_lengths : list N)
    (spot : place) (intersection : N) : Prop :=
  (snd spot = 0%R /\ Prelude.get trail_starts (fst spot) =
    intersection) \/
  (snd spot = rN (Prelude.get trail_lengths (fst spot)) /\
   Prelude.get trail_ends (fst spot) = intersection).

Definition column_leg_ok
  (trail_starts trail_ends trail_lengths : list N)
    (spot next_spot : place) : Prop :=
  fst spot = fst next_spot \/
  exists intersection,
    column_at_inter trail_starts trail_ends trail_lengths spot
      intersection /\
    column_at_inter trail_starts trail_ends trail_lengths next_spot
      intersection.

Fixpoint column_legs_ok
  (trail_starts trail_ends trail_lengths : list N)
    (spot : place) (turns : list place) : Prop :=
  match turns with
  | [] => True
  | next_spot :: turns' =>
      column_leg_ok trail_starts trail_ends trail_lengths spot
        next_spot /\
      column_legs_ok trail_starts trail_ends trail_lengths
        next_spot turns'
  end.

Definition column_jog
  (trail_starts trail_ends trail_lengths : list N)
    (jog_distance : N) (spot : place) (turns : list place) :
      Prop :=
  Forall (column_in_woods trail_lengths) (spot :: turns) /\
  column_at_inter trail_starts trail_ends trail_lengths spot 1 /\
  column_at_inter trail_starts trail_ends trail_lengths (last turns
    spot) 1 /\
  column_legs_ok trail_starts trail_ends trail_lengths spot turns
    /\
  run_len spot turns = rN jog_distance.

Definition column_used
  (trail_starts trail_ends trail_lengths : list N)
    (jog_distance j : N) : Prop :=
  exists spot turns,
    column_jog trail_starts trail_ends trail_lengths jog_distance
      spot turns /\
    runs_on j spot turns.

Definition column_safe (jog_distance : N)
    (trail_starts trail_ends trail_lengths lamps new_lamps :
      list N)
    : Prop :=
  forall j, j < len trail_starts ->
    column_used trail_starts trail_ends trail_lengths jog_distance
      j ->
    lit lamps new_lamps (Prelude.get trail_starts j) \/
    lit lamps new_lamps (Prelude.get trail_ends j).


Definition joggers_columns_spec
  (intersection_count jog_distance : N)
    (trail_starts trail_ends trail_lengths lamps : list N)
    (output : N) : Prop :=
  (exists new_lamps, placement intersection_count new_lamps
    /\
     column_safe jog_distance trail_starts trail_ends trail_lengths
       lamps
       new_lamps /\
     len new_lamps = output) /\
  (forall new_lamps, placement intersection_count new_lamps
    ->
     column_safe jog_distance trail_starts trail_ends trail_lengths
       lamps
       new_lamps ->
     output <= len new_lamps).

Local Close Scope N_scope.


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

Lemma dec_lt : forall i j : int,
  (i <? j) = true -> Zwf 0 (gap max_int (i + 1)) (gap max_int i).
Proof.
  intros i j H. rewrite ltb_spec in H.
  pose proof (to_Z_bounded j). change (φ max_int) with (wB - 1)%Z.
  assert (H1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
  unfold Zwf, gap. lia.
Qed.

Lemma dec_down : forall i : int, (0 <? i) = true -> Zwf 0 (φ (i - 1)) (φ i).
Proof.
  intros i H. rewrite ltb_spec in H. change (φ 0) with 0%Z in H.
  assert (H1 : (φ (i - 1)) = ((φ i) - 1)%Z) by sia.
  unfold Zwf. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The program                                                         *)
(* ------------------------------------------------------------------ *)

(* Half-edge k (0 <= k < 2m): trail k seen from a_k when k < m, trail
   k - m seen from b_{k-m} otherwise.  [ep] is its tail, [oth] its head,
   [eid] its trail. *)
Definition trail_array := array (uint * uint * uint).
Elpi complexity trail_array.
Definition start_at (xe : trail_array) i : int := fst (fst xe.[i]).
Definition end_at (xe : trail_array) i : int := snd (fst xe.[i]).
Definition length_at (xe : trail_array) i : int := snd xe.[i].
Elpi complexity fst.
Elpi complexity snd.
Elpi complexity start_at.
Elpi complexity end_at.
Elpi complexity length_at.
#[global] Arguments start_at_cost : simpl never.
#[global] Arguments end_at_cost : simpl never.
#[global] Arguments length_at_cost : simpl never.

Definition ep (xe : trail_array) (m k : int) : int :=
  if k <? m then (start_at xe (k)) else (end_at xe (k - m)).
Elpi complexity ep.
#[global] Arguments ep_cost : simpl never.
Definition oth (xe : trail_array) (m k : int) : int :=
  if k <? m then (end_at xe (k)) else (start_at xe (k - m)).
Elpi complexity oth.
#[global] Arguments oth_cost : simpl never.
Definition eid (m k : int) : int := if k <? m then k else k - m.
Elpi complexity eid.
#[global] Arguments eid_cost : simpl never.

(* inl.[x] := true for every lamp x of xl *)
Fixpoint lamp_loop (xl : array int) (L i : int) (inl : array bool)
    (H : Acc (Zwf 0) (gap L i)) {struct H} : array bool :=
  match bdec (i <? L) with
  | left Hi => lamp_loop xl L (i + 1) inl.[xl.[i] <- true]
                 (Acc_inv H (dec_step L i Hi))
  | right _ => inl
  end.
Elpi complexity lamp_loop.
#[global] Arguments lamp_loop_cost : simpl never.

(* degree count: cnt.[w] = number of half-edges with tail w *)
Fixpoint cnt_loop (xe : trail_array) (m K i : int) (cnt : array int)
    (H : Acc (Zwf 0) (gap K i)) {struct H} : array int :=
  match bdec (i <? K) with
  | left Hi =>
      let w := ep xe m i in
      cnt_loop xe m K (i + 1) cnt.[w <- cnt.[w] + 1]
        (Acc_inv H (dec_step K i Hi))
  | right _ => cnt
  end.
Elpi complexity cnt_loop.
#[global] Arguments cnt_loop_cost : simpl never.

(* CSR offsets (prefix sums) and a copy of them as fill cursors *)
Fixpoint off_loop (cnt : array int) (V v : int) (off cur : array int)
    (H : Acc (Zwf 0) (gap V v)) {struct H} : array int * array int :=
  match bdec (v <? V) with
  | left Hv =>
      let o := off.[v] in
      off_loop cnt V (v + 1) off.[v + 1 <- o + cnt.[v]] cur.[v <- o]
        (Acc_inv H (dec_step V v Hv))
  | right _ => (off, cur)
  end.
Elpi complexity off_loop.
#[global] Arguments off_loop_cost : simpl never.

(* CSR targets: the half-edges of w at slots off.[w] .. off.[w+1]-1 *)
Fixpoint fill_loop (xe : trail_array) (m K i : int) (cur adj : array int)
    (H : Acc (Zwf 0) (gap K i)) {struct H} : array int :=
  match bdec (i <? K) with
  | left Hi =>
      let w := ep xe m i in
      let c := cur.[w] in
      fill_loop xe m K (i + 1) cur.[w <- c + 1] adj.[c <- i]
        (Acc_inv H (dec_step K i Hi))
  | right _ => adj
  end.
Elpi complexity fill_loop.
#[global] Arguments fill_loop_cost : simpl never.

(* The state of the traversal from the campus. *)
Record bst : Type := Bst {
  vis : array bool;   (* visited *)
  dst : array int;    (* distance from the campus *)
  par : array int;    (* parent intersection *)
  pe  : array int;    (* trail to the parent *)
  ord : array int;    (* visit order (the queue) *)
  tl  : int           (* queue tail *)
}.
Elpi complexity bst.
Elpi complexity vis.
Elpi complexity dst.
Elpi complexity par.
Elpi complexity pe.
Elpi complexity ord.
Elpi complexity tl.

(* Scan the slots i .. hi-1 of intersection u (at distance du). *)
Fixpoint scan_loop (xe : trail_array) (m : int) (adj : array int)
    (u du hi i : int) (st : bst) (H : Acc (Zwf 0) (gap hi i)) {struct H} : bst :=
  match bdec (i <? hi) with
  | left Hi =>
      let k := adj.[i] in
      let w := oth xe m k in
      let st' :=
        if (vis st).[w] then st
        else
          let e := eid m k in
          Bst ((vis st).[w <- true]) ((dst st).[w <- du + (length_at xe (e))])
              ((par st).[w <- u]) ((pe st).[w <- e])
              ((ord st).[tl st <- w]) (tl st + 1) in
      scan_loop xe m adj u du hi (i + 1) st' (Acc_inv H (dec_step hi i Hi))
  | right _ => st
  end.
Elpi complexity scan_loop.
#[global] Arguments scan_loop_cost : simpl never.

(* Breadth-first traversal: pop the queue at h. *)
Fixpoint bfs_loop (xe : trail_array) (m : int) (adj off : array int)
    (h : int) (st : bst) (H : Acc (Zwf 0) (gap max_int h)) {struct H} : bst :=
  match bdec (h <? tl st) with
  | left Hh =>
      let u := (ord st).[h] in
      let st' := scan_loop xe m adj u ((dst st).[u]) off.[u + 1] off.[u] st
                   (Zwf_well_founded 0 _) in
      bfs_loop xe m adj off (h + 1) st' (Acc_inv H (dec_lt h (tl st) Hh))
  | right _ => st
  end.
Elpi complexity bfs_loop.
#[global] Arguments bfs_loop_cost : simpl never.

Elpi complexity andb.
Elpi complexity orb.
Elpi complexity negb.

(* Bottom-up sweep, in reverse visit order: a column_used trail from v to its
   parent p with neither end lit gets a new lamp at p. *)
Fixpoint sweep_loop (s : int) (inl : array bool) (ord par dst : array int)
    (i : int) (ch : array bool) (c : int) (H : Acc (Zwf 0) (φ i)) {struct H} : int :=
  match bdec (0 <? i) with
  | left Hi =>
      let v := ord.[i] in
      let p := par.[v] in
      let dp := dst.[p] in
      if (dp + dp <? s) && negb (inl.[v] || ch.[v]) && negb (inl.[p] || ch.[p])
      then sweep_loop s inl ord par dst (i - 1) ch.[p <- true] (c + 1)
             (Acc_inv H (dec_down i Hi))
      else sweep_loop s inl ord par dst (i - 1) ch c (Acc_inv H (dec_down i Hi))
  | right _ => c
  end.
Elpi complexity sweep_loop.
#[global] Arguments sweep_loop_cost : simpl never.

Definition joggers_impl (n s : int) (xe : trail_array) (xl : array int) : int :=
  let m := PArray.length xe in
  let K := m + m in
  let V := n + 1 in
  let inl := lamp_loop xl (PArray.length xl) 0 (PArray.make V false)
               (Zwf_well_founded 0 _) in
  let cnt := cnt_loop xe m K 0 (PArray.make V 0) (Zwf_well_founded 0 _) in
  let oc := off_loop cnt V 0 (PArray.make (V + 1) 0) (PArray.make V 0)
              (Zwf_well_founded 0 _) in
  let adj := fill_loop xe m K 0 (snd oc) (PArray.make K 0)
               (Zwf_well_founded 0 _) in
  let st0 := Bst ((PArray.make V false).[1 <- true]) (PArray.make V 0)
                 (PArray.make V 0) (PArray.make V 0)
                 ((PArray.make n 0).[0 <- 1]) 1 in
  let st := bfs_loop xe m adj (fst oc) 0 st0 (Zwf_well_founded 0 _) in
  sweep_loop s inl (ord st) (par st) (dst st) (tl st - 1) (PArray.make V false) 0
    (Zwf_well_founded 0 _).
Elpi complexity joggers_impl.
#[global] Arguments joggers_impl_cost : simpl never.

(* Unfolding equations *)
Lemma lamp_loop_eq : forall xl L i inl H,
  lamp_loop xl L i inl H =
  match bdec (i <? L) with
  | left Hi => lamp_loop xl L (i + 1) inl.[xl.[i] <- true]
                 (Acc_inv H (dec_step L i Hi))
  | right _ => inl
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma cnt_loop_eq : forall xe m K i cnt H,
  cnt_loop xe m K i cnt H =
  match bdec (i <? K) with
  | left Hi =>
      let w := ep xe m i in
      cnt_loop xe m K (i + 1) cnt.[w <- cnt.[w] + 1]
        (Acc_inv H (dec_step K i Hi))
  | right _ => cnt
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma off_loop_eq : forall cnt V v off cur H,
  off_loop cnt V v off cur H =
  match bdec (v <? V) with
  | left Hv =>
      let o := off.[v] in
      off_loop cnt V (v + 1) off.[v + 1 <- o + cnt.[v]] cur.[v <- o]
        (Acc_inv H (dec_step V v Hv))
  | right _ => (off, cur)
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma fill_loop_eq : forall xe m K i cur adj H,
  fill_loop xe m K i cur adj H =
  match bdec (i <? K) with
  | left Hi =>
      let w := ep xe m i in
      let c := cur.[w] in
      fill_loop xe m K (i + 1) cur.[w <- c + 1] adj.[c <- i]
        (Acc_inv H (dec_step K i Hi))
  | right _ => adj
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma scan_loop_eq : forall xe m adj u du hi i st H,
  scan_loop xe m adj u du hi i st H =
  match bdec (i <? hi) with
  | left Hi =>
      let k := adj.[i] in
      let w := oth xe m k in
      let st' :=
        if (vis st).[w] then st
        else
          let e := eid m k in
          Bst ((vis st).[w <- true]) ((dst st).[w <- du + (length_at xe (e))])
              ((par st).[w <- u]) ((pe st).[w <- e])
              ((ord st).[tl st <- w]) (tl st + 1) in
      scan_loop xe m adj u du hi (i + 1) st' (Acc_inv H (dec_step hi i Hi))
  | right _ => st
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma bfs_loop_eq : forall xe m adj off h st H,
  bfs_loop xe m adj off h st H =
  match bdec (h <? tl st) with
  | left Hh =>
      let u := (ord st).[h] in
      let st' := scan_loop xe m adj u ((dst st).[u]) off.[u + 1] off.[u] st
                   (Zwf_well_founded 0 _) in
      bfs_loop xe m adj off (h + 1) st' (Acc_inv H (dec_lt h (tl st) Hh))
  | right _ => st
  end.
Proof. intros. destruct H. reflexivity. Qed.

Lemma sweep_loop_eq : forall s inl ord par dst i ch c H,
  sweep_loop s inl ord par dst i ch c H =
  match bdec (0 <? i) with
  | left Hi =>
      let v := ord.[i] in
      let p := par.[v] in
      let dp := dst.[p] in
      if (dp + dp <? s) && negb (inl.[v] || ch.[v]) && negb (inl.[p] || ch.[p])
      then sweep_loop s inl ord par dst (i - 1) ch.[p <- true] (c + 1)
             (Acc_inv H (dec_down i Hi))
      else sweep_loop s inl ord par dst (i - 1) ch c (Acc_inv H (dec_down i Hi))
  | right _ => c
  end.
Proof. intros. destruct H. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Finite sums                                                         *)
(* ------------------------------------------------------------------ *)

Fixpoint sumN (f : nat -> Z) (k : nat) : Z :=
  match k with O => 0%Z | S k' => (sumN f k' + f k')%Z end.

Lemma sumN_ext : forall f g k, (forall i, (i < k)%nat -> f i = g i) ->
  sumN f k = sumN g k.
Proof.
  intros f g k; induction k as [|k IH]; intros E; simpl; [reflexivity|].
  rewrite IH by (intros; apply E; lia). rewrite E by lia. reflexivity.
Qed.

Lemma sumN_add : forall f g k,
  sumN (fun i => f i + g i)%Z k = (sumN f k + sumN g k)%Z.
Proof. intros f g k; induction k as [|k IH]; simpl; lia. Qed.

Lemma sumN_nonneg : forall f k, (forall i, 0 <= f i)%Z -> (0 <= sumN f k)%Z.
Proof. intros f k Hf; induction k as [|k IH]; simpl; [lia|]. specialize (Hf k); lia. Qed.

Lemma sumN_mono : forall f k1 k2, (forall i, 0 <= f i)%Z -> (k1 <= k2)%nat ->
  (sumN f k1 <= sumN f k2)%Z.
Proof.
  intros f k1 k2 Hf Hk. induction Hk as [|k2 Hk IH]; [lia|]. simpl.
  specialize (Hf k2); lia.
Qed.

Lemma sumN_le : forall f g k, (forall i, (i < k)%nat -> f i <= g i)%Z ->
  (sumN f k <= sumN g k)%Z.
Proof.
  intros f g k; induction k as [|k IH]; intros E; simpl; [lia|].
  specialize (IH ltac:(intros; apply E; lia)). specialize (E k ltac:(lia)). lia.
Qed.

Lemma sumN_indicator : forall (e : Z) k,
  sumN (fun w => if Z.eqb e (Z.of_nat w) then 1 else 0)%Z k
  = (if (0 <=? e)%Z && (e <? Z.of_nat k)%Z then 1 else 0)%Z.
Proof.
  intros e k; induction k as [|k IH]; simpl.
  - destruct (Z.leb_spec 0 e); destruct (Z.ltb_spec e 0); simpl; lia.
  - rewrite IH, Zpos_P_of_succ_nat. destruct (Z.eqb_spec e (Z.of_nat k)) as [E|E];
    destruct (Z.leb_spec 0 e); destruct (Z.ltb_spec e (Z.of_nat k));
    destruct (Z.ltb_spec e (Z.succ (Z.of_nat k))); simpl; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The CSR adjacency                                                   *)
(* ------------------------------------------------------------------ *)

Section CSR.
Variables (xe : trail_array) (m V : int).
Hypothesis Hm : ((φ m) <= 100000)%Z.
Hypothesis HV : (1 <= (φ V) <= 100000)%Z.
Hypothesis Hep : forall k : int, ((φ k) < 2 * (φ m))%Z ->
  (1 <= (φ (ep xe m k)) < (φ V))%Z.

Definition epz (i : nat) : Z := (φ (ep xe m (of_Z (Z.of_nat i)))).
Definition cntN (k : nat) (w : Z) : Z :=
  sumN (fun i => if Z.eqb (epz i) w then 1 else 0)%Z k.
Definition K2 : nat := Z.to_nat (2 * (φ m)).
Definition offZ (w : Z) : Z := sumN (fun v => cntN K2 (Z.of_nat v)) (Z.to_nat w).

Lemma epz_int : forall i : int, epz (Z.to_nat (φ i)) = (φ (ep xe m i)).
Proof.
  intros i. unfold epz. rewrite Z2Nat.id by (pose proof (to_Z_bounded i); lia).
  rewrite of_to_Z. reflexivity.
Qed.

Lemma K_val : (φ (m + m)) = (2 * (φ m))%Z.
Proof. pose proof (to_Z_bounded m). sia. Qed.

Lemma cntN_S : forall k w,
  cntN (S k) w = (cntN k w + if Z.eqb (epz k) w then 1 else 0)%Z.
Proof. reflexivity. Qed.

Lemma cntN_mono : forall k1 k2 w, (k1 <= k2)%nat -> (cntN k1 w <= cntN k2 w)%Z.
Proof.
  intros. unfold cntN. apply sumN_mono; [|lia].
  intros i; destruct (Z.eqb _ _); lia.
Qed.

Lemma cntN_le : forall k w, (0 <= cntN k w <= Z.of_nat k)%Z.
Proof.
  intros k w; induction k as [|k IH]; [change (cntN 0 w) with 0%Z; simpl; lia|].
  rewrite cntN_S. destruct (Z.eqb _ _); lia.
Qed.

Lemma offZ_S : forall w, (0 <= w)%Z -> offZ (w + 1) = (offZ w + cntN K2 w)%Z.
Proof.
  intros w Hw. unfold offZ. rewrite Z2Nat.inj_add by lia.
  rewrite Nat.add_1_r. simpl. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma offZ_mono : forall w1 w2, (w1 <= w2)%Z -> (offZ w1 <= offZ w2)%Z.
Proof.
  intros. unfold offZ. apply sumN_mono; [|lia].
  intros; apply cntN_le.
Qed.

Lemma offZ_nonneg : forall w, (0 <= offZ w)%Z.
Proof. intros. unfold offZ. apply sumN_nonneg. intros; apply cntN_le. Qed.

Lemma offZ_total_gen : forall k v,
  (sumN (fun w => cntN k (Z.of_nat w)) v <= Z.of_nat k)%Z.
Proof.
  intros k v; induction k as [|k IH].
  - simpl. rewrite (sumN_ext _ (fun _ => 0%Z)) by (intros; reflexivity).
    clear. induction v; simpl; lia.
  - rewrite (sumN_ext _ (fun w => cntN k (Z.of_nat w) +
        (if Z.eqb (epz k) (Z.of_nat w) then 1 else 0))%Z)
      by (intros; apply cntN_S).
    rewrite sumN_add, sumN_indicator.
    destruct (_ && _); lia.
Qed.

Lemma offZ_total : forall w, (offZ w <= 2 * (φ m))%Z.
Proof.
  intros w. unfold offZ. eapply Z.le_trans; [apply offZ_total_gen|].
  unfold K2. pose proof (to_Z_bounded m). lia.
Qed.

(* the cells of the slots of distinct intersections are disjoint *)
Lemma slot_disj : forall w1 w2 x y : Z, (0 <= w1)%Z -> (0 <= w2)%Z -> w1 <> w2 ->
  (offZ w1 <= x < offZ (w1 + 1))%Z -> (offZ w2 <= y < offZ (w2 + 1))%Z -> x <> y.
Proof.
  intros w1 w2 x y H1 H2 Hne Hx Hy.
  destruct (Z.lt_total w1 w2) as [L|[L|L]]; [|contradiction|].
  - pose proof (offZ_mono (w1 + 1) w2 ltac:(lia)). lia.
  - pose proof (offZ_mono (w2 + 1) w1 ltac:(lia)). lia.
Qed.

Lemma cnt_loop_spec : forall z (i : int) (cnt : array int) H,
  gap (m + m) i = z ->
  ((φ i) <= (φ (m + m)))%Z ->
  PArray.length cnt = V ->
  (forall w : int, ((φ w) < (φ V))%Z -> (φ (cnt.[w])) = cntN (Z.to_nat (φ i)) (φ w)) ->
  PArray.length (cnt_loop xe m (m + m) i cnt H) = V /\
  forall w : int, ((φ w) < (φ V))%Z ->
    (φ ((cnt_loop xe m (m + m) i cnt H).[w])) = cntN K2 (φ w).
Proof.
  intros z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i cnt H Hz Hi Hl Hc.
  rewrite cnt_loop_eq. destruct (bdec (i <? m + m)) as [Hk|Hk].
  - pose proof Hk as Hk'. rewrite ltb_spec in Hk'.
    assert (Hi1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
    pose proof (to_Z_bounded i) as Bi.
    pose proof (Hep i ltac:(rewrite K_val in Hk'; lia)) as Hw.
    cbv zeta.
    eapply IH; [ | reflexivity | lia | | ].
    + rewrite <- Hz. apply dec_step. exact Hk.
    + rewrite alength_set. exact Hl.
    + intros w Hw'. rewrite Hi1, Z2Nat.inj_add, Nat.add_1_r by lia.
      rewrite cntN_S, epz_int.
      destruct (eqs (ep xe m i) w) as [E|E].
      * subst w. rewrite aget_set_same by (rewrite Hl; rewrite ltb_spec; lia).
        rewrite Z.eqb_refl.
        pose proof (cntN_le (Z.to_nat (φ i)) (φ (ep xe m i))).
        rewrite add_spec, Hc by lia. change (φ 1) with 1%Z.
        rewrite Z.mod_small; [lia|]. rewrite wB_val. lia.
      * rewrite aget_set_other by exact E. rewrite Hc by exact Hw'.
        destruct (Z.eqb_spec (φ (ep xe m i)) (φ w)) as [E'|E'];
          [apply to_Z_inj in E'; contradiction | lia].
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hk.
    split; [exact Hl|]. intros w Hw. rewrite Hc by exact Hw.
    unfold K2. rewrite <- K_val. f_equal. lia.
Qed.

Section Off.
Variable cnt : array int.
Hypothesis Hcl : PArray.length cnt = V.
Hypothesis Hcc : forall w : int, ((φ w) < (φ V))%Z -> (φ (cnt.[w])) = cntN K2 (φ w).

Lemma off_loop_spec : forall z (v : int) (off cur : array int) H,
  gap V v = z ->
  ((φ v) <= (φ V))%Z ->
  PArray.length off = V + 1 -> PArray.length cur = V ->
  (forall w : int, ((φ w) <= (φ v))%Z -> (φ (off.[w])) = offZ (φ w)) ->
  (forall w : int, ((φ w) < (φ v))%Z -> (φ (cur.[w])) = offZ (φ w)) ->
  let r := off_loop cnt V v off cur H in
  PArray.length (fst r) = V + 1 /\ PArray.length (snd r) = V /\
  (forall w : int, ((φ w) <= (φ V))%Z -> (φ ((fst r).[w])) = offZ (φ w)) /\
  (forall w : int, ((φ w) < (φ V))%Z -> (φ ((snd r).[w])) = offZ (φ w)).
Proof.
  intros z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros v off cur H Hz Hv Hlo Hlc Ho Hc.
  rewrite off_loop_eq. destruct (bdec (v <? V)) as [Hk|Hk].
  - pose proof Hk as Hk'. rewrite ltb_spec in Hk'.
    assert (Hv1 : (φ (v + 1)) = ((φ v) + 1)%Z) by sia.
    assert (HV1 : (φ (V + 1)) = ((φ V) + 1)%Z) by sia.
    pose proof (to_Z_bounded v) as Bv.
    cbv zeta.
    eapply IH; [ | reflexivity | lia | | | | ].
    + rewrite <- Hz. apply dec_step. exact Hk.
    + rewrite alength_set. exact Hlo.
    + rewrite alength_set. exact Hlc.
    + intros w Hw. rewrite Hv1 in Hw.
      destruct (eqs (v + 1) w) as [E|E].
      * subst w. rewrite aget_set_same by (rewrite Hlo, ltb_spec; lia).
        rewrite Hv1, offZ_S by lia.
        pose proof (offZ_total (φ v)). pose proof (offZ_nonneg (φ v)).
        pose proof (cntN_le K2 (φ v)).
        rewrite add_spec, Ho, Hcc by lia.
        rewrite Z.mod_small; [lia|]. rewrite wB_val. unfold K2 in *.
        pose proof (to_Z_bounded m). lia.
      * rewrite aget_set_other by exact E. apply Ho.
        assert ((φ w) <> (φ (v + 1))) by (intro F; apply E; apply to_Z_inj; auto).
        lia.
    + intros w Hw. rewrite Hv1 in Hw.
      destruct (eqs v w) as [E|E].
      * subst w. rewrite aget_set_same by (rewrite Hlc, ltb_spec; lia).
        apply Ho. lia.
      * rewrite aget_set_other by exact E. apply Hc.
        assert ((φ w) <> (φ v)) by (intro F; apply E; apply to_Z_inj; auto).
        lia.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hk.
    simpl. split; [exact Hlo|]. split; [exact Hlc|].
    split; intros w Hw; [apply Ho | apply Hc]; lia.
Qed.
End Off.

Section Fill.
Variable off : array int.
Hypothesis Hoff : forall w : int, ((φ w) <= (φ V))%Z -> (φ (off.[w])) = offZ (φ w).

Lemma fill_loop_spec : forall z (i : int) (cur adj : array int) H,
  gap (m + m) i = z ->
  ((φ i) <= (φ (m + m)))%Z ->
  PArray.length cur = V -> PArray.length adj = m + m ->
  (forall w : int, ((φ w) < (φ V))%Z ->
     (φ (cur.[w])) = (offZ (φ w) + cntN (Z.to_nat (φ i)) (φ w))%Z) ->
  (forall (w sl : int), ((φ w) < (φ V))%Z -> (offZ (φ w) <= (φ sl) < (φ (cur.[w])))%Z ->
     ep xe m adj.[sl] = w /\ ((φ (adj.[sl])) < (φ i))%Z) ->
  (forall k : int, ((φ k) < (φ i))%Z -> exists sl : int,
     (offZ (φ (ep xe m k)) <= (φ sl) < (φ (cur.[ep xe m k])))%Z /\ adj.[sl] = k) ->
  let r := fill_loop xe m (m + m) i cur adj H in
  (forall (w sl : int), ((φ w) < (φ V))%Z ->
     ((φ (off.[w])) <= (φ sl) < (φ (off.[w + 1])))%Z ->
     ep xe m r.[sl] = w /\ ((φ (r.[sl])) < 2 * (φ m))%Z) /\
  (forall k : int, ((φ k) < 2 * (φ m))%Z -> exists sl : int,
     ((φ (off.[ep xe m k])) <= (φ sl) < (φ (off.[ep xe m k + 1])))%Z /\ r.[sl] = k).
Proof.
  intros z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i cur adj H Hz Hi Hlc Hla Hcur Hsound Hcomp.
  rewrite fill_loop_eq. destruct (bdec (i <? m + m)) as [Hk|Hk].
  - pose proof Hk as Hk'. rewrite ltb_spec, K_val in Hk'.
    assert (Hi1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
    pose proof (to_Z_bounded i) as Bi.
    set (w := ep xe m i).
    pose proof (Hep i ltac:(lia)) as Hw. fold w in Hw.
    (* the write position *)
    assert (Hc : (φ (cur.[w])) = (offZ (φ w) + cntN (Z.to_nat (φ i)) (φ w))%Z)
      by (apply Hcur; lia).
    assert (HS : cntN (S (Z.to_nat (φ i))) (φ w) = (cntN (Z.to_nat (φ i)) (φ w) + 1)%Z).
    { rewrite cntN_S, epz_int. fold w. rewrite Z.eqb_refl. reflexivity. }
    assert (HSle : (cntN (S (Z.to_nat (φ i))) (φ w) <= cntN K2 (φ w))%Z).
    { apply cntN_mono. unfold K2. lia. }
    assert (Hw1 : offZ ((φ w) + 1) = (offZ (φ w) + cntN K2 (φ w))%Z)
      by (apply offZ_S; lia).
    assert (Hcw : ((φ (cur.[w])) < offZ ((φ w) + 1))%Z) by lia.
    pose proof (offZ_total ((φ w) + 1)).
    pose proof (offZ_nonneg (φ w)).
    pose proof (cntN_le (Z.to_nat (φ i)) (φ w)).
    assert (Hc1 : (φ (cur.[w] + 1)) = ((φ (cur.[w])) + 1)%Z).
    { rewrite add_spec. change (φ 1) with 1%Z. apply Z.mod_small.
      rewrite wB_val. lia. }
    assert (Hcin : (cur.[w] <? PArray.length adj) = true).
    { rewrite Hla, ltb_spec, K_val. lia. }
    (* bound on any cursor *)
    assert (Hcb : forall w' : int, ((φ w') < (φ V))%Z ->
              (offZ (φ w') <= (φ (cur.[w'])) <= offZ ((φ w') + 1))%Z).
    { intros w' Hw'. rewrite Hcur by exact Hw'.
      rewrite offZ_S by (pose proof (to_Z_bounded w'); lia).
      pose proof (cntN_mono (Z.to_nat (φ i)) K2 (φ w') ltac:(unfold K2; lia)).
      pose proof (cntN_le (Z.to_nat (φ i)) (φ w')). lia. }
    cbv zeta. fold w.
    eapply IH; [ | reflexivity | lia | | | | | ].
    + rewrite <- Hz. apply dec_step. exact Hk.
    + rewrite alength_set. exact Hlc.
    + rewrite alength_set. exact Hla.
    + intros w' Hw'. rewrite Hi1, Z2Nat.inj_add, Nat.add_1_r by lia.
      destruct (eqs w w') as [E|E].
      * subst w'. rewrite aget_set_same by (rewrite Hlc, ltb_spec; lia).
        rewrite Hc1, Hc, HS. lia.
      * rewrite aget_set_other by exact E. rewrite Hcur by exact Hw'.
        rewrite cntN_S, epz_int. fold w.
        destruct (Z.eqb_spec (φ w) (φ w')) as [E'|E'];
          [apply to_Z_inj in E'; contradiction | lia].
    + intros w' sl Hw' Hsl.
      destruct (eqs cur.[w] sl) as [Es|Es].
      * subst sl. rewrite aget_set_same by exact Hcin.
        destruct (eqs w w') as [E|E]; [split; [exact E | lia]|].
        exfalso.
        rewrite aget_set_other in Hsl by exact E.
        pose proof (Hcb w' Hw').
        apply (slot_disj (φ w) (φ w') (φ (cur.[w])) (φ (cur.[w])));
          try (pose proof (to_Z_bounded w); pose proof (to_Z_bounded w'); lia).
        all: try (intro F; apply E; apply to_Z_inj; exact F).
      * rewrite aget_set_other by exact Es.
        assert (Hsl' : (offZ (φ w') <= (φ sl) < (φ (cur.[w'])))%Z).
        { destruct (eqs w w') as [E|E].
          - subst w'. rewrite aget_set_same in Hsl by (rewrite Hlc, ltb_spec; lia).
            rewrite Hc1 in Hsl.
            assert ((φ sl) <> (φ (cur.[w]))) by (intro F; apply Es; apply to_Z_inj; auto).
            lia.
          - rewrite aget_set_other in Hsl by exact E. exact Hsl. }
        destruct (Hsound w' sl Hw' Hsl') as [S1 S2]. split; [exact S1 | lia].
    + intros k Hk2. rewrite Hi1 in Hk2.
      destruct (eqs k i) as [Ek|Ek].
      * subst k. fold w. exists (cur.[w]).
        rewrite aget_set_same by (rewrite Hlc, ltb_spec; lia).
        rewrite aget_set_same by exact Hcin. rewrite Hc1. split; [lia | reflexivity].
      * assert (Hk3 : ((φ k) < (φ i))%Z)
          by (assert ((φ k) <> (φ i)) by (intro F; apply Ek; apply to_Z_inj; auto); lia).
        destruct (Hcomp k Hk3) as (sl & Hsl & Ha).
        pose proof (Hep k ltac:(lia)) as Hwk.
        exists sl.
        assert (Es : sl <> cur.[w]).
        { intro F. subst sl.
          destruct (eqs (ep xe m k) w) as [E|E].
          - rewrite E in Hsl. lia.
          - pose proof (Hcb (ep xe m k) ltac:(lia)).
            apply (slot_disj (φ w) (φ (ep xe m k)) (φ (cur.[w])) (φ (cur.[w])));
              try lia.
            all: try (intro F; apply E; apply to_Z_inj; auto). }
        rewrite (aget_set_other adj (cur.[w]) sl i) by (intro F; apply Es; auto).
        split; [|exact Ha].
        destruct (eqs w (ep xe m k)) as [E|E].
        -- rewrite <- E in *. rewrite aget_set_same by (rewrite Hlc, ltb_spec; lia).
           lia.
        -- rewrite aget_set_other by exact E. exact Hsl.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hk.
    assert (Hfin : forall w : int, ((φ w) < (φ V))%Z -> (φ (cur.[w])) = offZ ((φ w) + 1)).
    { intros w Hw. rewrite Hcur by exact Hw.
      rewrite offZ_S by (pose proof (to_Z_bounded w); lia).
      f_equal. f_equal. unfold K2. rewrite <- K_val. lia. }
    assert (Hoff1 : forall w : int, ((φ w) < (φ V))%Z ->
              (φ (off.[w + 1])) = offZ ((φ w) + 1)).
    { intros w Hw. assert ((φ (w + 1)) = ((φ w) + 1)%Z) by sia.
      rewrite Hoff by lia. f_equal. lia. }
    cbv zeta. split.
    + intros w sl Hw Hsl. rewrite Hoff in Hsl by lia. rewrite Hoff1 in Hsl by exact Hw.
      rewrite <- Hfin in Hsl by exact Hw.
      destruct (Hsound w sl Hw Hsl) as [S1 S2]. split; [exact S1|].
      rewrite K_val in Hi. lia.
    + intros k Hk2. rewrite K_val in Hk. destruct (Hcomp k ltac:(lia)) as (sl & Hsl & Ha).
      pose proof (Hep k Hk2) as Hwk.
      exists sl. rewrite Hoff by lia. rewrite Hoff1 by lia.
      rewrite <- Hfin by lia. split; [exact Hsl | exact Ha].
Qed.
End Fill.
End CSR.

(* ------------------------------------------------------------------ *)
(* Pigeonholes                                                         *)
(* ------------------------------------------------------------------ *)

Lemma map_inj_NoDup : forall (g : nat -> Z) T,
  (forall t1 t2, (t1 < T)%nat -> (t2 < T)%nat -> g t1 = g t2 -> t1 = t2) ->
  NoDup (map g (seq 0 T)).
Proof.
  intros g T Hi. apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup].
  intros x y Hx Hy E. apply in_seq in Hx, Hy. apply Hi; lia.
Qed.

Lemma pigeon_le : forall (g : nat -> Z) T (lo hi : Z), (lo <= hi)%Z ->
  (forall t, (t < T)%nat -> (lo <= g t < hi)%Z) ->
  (forall t1 t2, (t1 < T)%nat -> (t2 < T)%nat -> g t1 = g t2 -> t1 = t2) ->
  (Z.of_nat T <= hi - lo)%Z.
Proof.
  intros g T lo hi Hlh Hr Hi.
  assert (Hlen := @NoDup_incl_length _ (map g (seq 0 T))
            (map (fun i => lo + Z.of_nat i)%Z (seq 0 (Z.to_nat (hi - lo))))
            (map_inj_NoDup g T Hi)).
  rewrite !length_map, !length_seq in Hlen.
  destruct T as [|T']; [lia|].
  assert (hi - lo >= 1)%Z by (specialize (Hr 0%nat ltac:(lia)); lia).
  enough (Z.of_nat (S T') <= Z.of_nat (Z.to_nat (hi - lo)))%Z by lia.
  apply Nat2Z.inj_le. apply Hlen.
  intros y Hy. apply in_map_iff in Hy. destruct Hy as (t & <- & Ht).
  apply in_seq in Ht. specialize (Hr t ltac:(lia)).
  apply in_map_iff. exists (Z.to_nat (g t - lo)). split; [lia|].
  apply in_seq. lia.
Qed.

Lemma cover_le : forall (g : nat -> Z) T (lo : Z) M,
  (forall i, (i < M)%nat -> exists t, (t < T)%nat /\ g t = (lo + Z.of_nat i)%Z) ->
  (M <= T)%nat.
Proof.
  intros g T lo M H.
  assert (Hn : NoDup (map (fun i => lo + Z.of_nat i)%Z (seq 0 M))).
  { apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup].
    intros x y _ _ E. lia. }
  pose proof (@NoDup_incl_length _ _ (map g (seq 0 T)) Hn) as L.
  rewrite !length_map, !length_seq in L. apply L.
  intros y Hy. apply in_map_iff in Hy. destruct Hy as (i & <- & Hi).
  apply in_seq in Hi. destruct (H i ltac:(lia)) as (t & Ht & E).
  apply in_map_iff. exists t. split; [exact E|]. apply in_seq. lia.
Qed.

Lemma pigeon_surj : forall (g : nat -> Z) T M,
  (forall t, (t < T)%nat -> (0 <= g t < Z.of_nat M)%Z) ->
  (forall t1 t2, (t1 < T)%nat -> (t2 < T)%nat -> g t1 = g t2 -> t1 = t2) ->
  (M <= T)%nat ->
  forall e, (0 <= e < Z.of_nat M)%Z -> exists t, (t < T)%nat /\ g t = e.
Proof.
  intros g T M Hr Hi HM e He.
  assert (Hincl := @NoDup_length_incl _ (map g (seq 0 T))
            (map Z.of_nat (seq 0 M)) (map_inj_NoDup g T Hi)).
  rewrite !length_map, !length_seq in Hincl.
  assert (Hin : In e (map Z.of_nat (seq 0 M))).
  { apply in_map_iff. exists (Z.to_nat e). split; [lia|]. apply in_seq. lia. }
  apply Hincl in Hin; [| exact HM |].
  - apply in_map_iff in Hin. destruct Hin as (t & E & Ht). apply in_seq in Ht.
    exists t. split; [lia | exact E].
  - intros y Hy. apply in_map_iff in Hy. destruct Hy as (t & <- & Ht).
    apply in_seq in Ht. specialize (Hr t ltac:(lia)).
    apply in_map_iff. exists (Z.to_nat (g t)). split; [lia|]. apply in_seq. lia.
Qed.

Lemma neq_lt : forall x y : int, ((φ x) < (φ y) \/ (φ y) < (φ x))%Z -> x <> y.
Proof. intros x y H E. subst. lia. Qed.

Lemma phi_ofZ : forall z, (0 <= z < wB)%Z -> (φ (of_Z z)) = z.
Proof. intros z Hz. rewrite of_Z_spec. apply Z.mod_small. exact Hz. Qed.

Lemma bset_mono : forall (t : array bool) (w x : int),
  (w <? PArray.length t) = true -> t.[x] = true -> t.[w <- true].[x] = true.
Proof.
  intros t w x Hw Hx. destruct (eqs w x) as [E|E].
  - subst. apply bget_set_same. exact Hw.
  - rewrite bget_set_other by exact E. exact Hx.
Qed.

(* ------------------------------------------------------------------ *)
(* The traversal from the campus                                       *)
(* ------------------------------------------------------------------ *)

Section BFS.
Variables (xe : trail_array) (m n : int) (adj off : array int).
Hypothesis Hn : (2 <= (φ n) <= 50000)%Z.
Hypothesis Hmn : (φ m) = ((φ n) - 1)%Z.
Hypothesis HA : forall k : int, ((φ k) < (φ m))%Z -> (1 <= (φ ((start_at xe (k)))) <= (φ n))%Z.
Hypothesis HB : forall k : int, ((φ k) < (φ m))%Z -> (1 <= (φ ((end_at xe (k)))) <= (φ n))%Z.
Hypothesis HD : forall k : int, ((φ k) < (φ m))%Z -> (1 <= (φ ((length_at xe (k)))) <= 100)%Z.
Hypothesis HC1 : forall u sl : int, (1 <= (φ u) <= (φ n))%Z ->
  ((φ (off.[u])) <= (φ sl) < (φ (off.[u + 1])))%Z ->
  ep xe m (adj.[sl]) = u /\ ((φ (adj.[sl])) < 2 * (φ m))%Z.
Hypothesis HC2 : forall k : int, ((φ k) < 2 * (φ m))%Z -> exists sl : int,
  ((φ (off.[ep xe m k])) <= (φ sl) < (φ (off.[ep xe m k + 1])))%Z /\ adj.[sl] = k.

Definition rel (e p w : int) : Prop :=
  ((start_at xe (e)) = p /\ (end_at xe (e)) = w) \/ ((end_at xe (e)) = p /\ (start_at xe (e)) = w).

Lemma n1_val : (φ (n + 1)) = ((φ n) + 1)%Z.
Proof. sia. Qed.

Lemma he_facts : forall k : int, ((φ k) < 2 * (φ m))%Z ->
  ((φ (eid m k)) < (φ m))%Z /\ rel (eid m k) (ep xe m k) (oth xe m k) /\
  (1 <= (φ (oth xe m k)) <= (φ n))%Z /\ (1 <= (φ (ep xe m k)) <= (φ n))%Z.
Proof.
  intros k Hk. unfold eid, oth, ep, rel.
  destruct (k <? m) eqn:E.
  - rewrite ltb_spec in E. repeat split; auto; try apply HA; try apply HB; auto.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in E.
    assert ((φ (k - m)) = ((φ k) - (φ m))%Z) by sia.
    repeat split; [lia | | apply HA; lia | apply HA; lia | apply HB; lia | apply HB; lia].
    right; split; reflexivity.
Qed.

Record Inv (h : int) (st : bst) : Prop := {
  iv_lv : PArray.length (vis st) = n + 1;
  iv_ld : PArray.length (dst st) = n + 1;
  iv_lp : PArray.length (par st) = n + 1;
  iv_le : PArray.length (pe st) = n + 1;
  iv_lo : PArray.length (ord st) = n;
  iv_tl : (1 <= (φ (tl st)) <= (φ n))%Z;
  iv_h : ((φ h) <= (φ (tl st)))%Z;
  iv_o0 : (ord st).[0] = 1;
  iv_ord : forall t : int, ((φ t) < (φ (tl st)))%Z ->
     (1 <= (φ ((ord st).[t])) <= (φ n))%Z /\ (vis st).[(ord st).[t]] = true;
  iv_vis : forall v : int, (1 <= (φ v) <= (φ n))%Z -> (vis st).[v] = true ->
     exists t : int, ((φ t) < (φ (tl st)))%Z /\ (ord st).[t] = v;
  iv_inj : forall t1 t2 : int, ((φ t1) < (φ (tl st)))%Z -> ((φ t2) < (φ (tl st)))%Z ->
     (ord st).[t1] = (ord st).[t2] -> t1 = t2;
  iv_d1 : (dst st).[1] = 0;
  iv_tree : forall t : int, (0 < (φ t) < (φ (tl st)))%Z ->
     ((φ ((pe st).[(ord st).[t]])) < (φ m))%Z /\
     rel ((pe st).[(ord st).[t]]) ((par st).[(ord st).[t]]) ((ord st).[t]) /\
     (exists t' : int, ((φ t') < (φ t))%Z /\ (ord st).[t'] = (par st).[(ord st).[t]]) /\
     (φ ((dst st).[(ord st).[t]])) =
       ((φ ((dst st).[(par st).[(ord st).[t]]])) + (φ (length_at xe ((pe st).[(ord st).[t]]))))%Z;
  iv_db : forall t : int, ((φ t) < (φ (tl st)))%Z ->
     ((φ ((dst st).[(ord st).[t]])) <= 100 * (φ t))%Z;
  iv_done : forall t : int, ((φ t) < (φ h))%Z -> forall k : int, ((φ k) < 2 * (φ m))%Z ->
     ep xe m k = (ord st).[t] -> (vis st).[oth xe m k] = true
}.

Lemma push_inv : forall h V0 D0 P0 E0 O0 T0 u du w e,
  Inv h (Bst V0 D0 P0 E0 O0 T0) -> ((φ h) < (φ T0))%Z -> O0.[h] = u -> D0.[u] = du ->
  (1 <= (φ w) <= (φ n))%Z -> V0.[w] = false -> ((φ e) < (φ m))%Z -> rel e u w ->
  Inv h (Bst V0.[w <- true] D0.[w <- du + (length_at xe (e))] P0.[w <- u] E0.[w <- e]
             O0.[T0 <- w] (T0 + 1)).
Proof.
  intros h V0 D0 P0 E0 O0 T0 u du w e Hinv Hh Hu Hdu Hw Hvw He Hrel.
  destruct Hinv as [Lv Ld Lp Le Lo Tl Hh' O0eq Ord Vis Inj D1 Tree Db Done].
  cbn [vis dst par pe ord tl] in *.
  pose proof n1_val as N1.
  destruct (Ord h Hh) as [Hu1 Hvu]. rewrite Hu in Hu1, Hvu.
  assert (Hwne : forall t : int, ((φ t) < (φ T0))%Z -> O0.[t] <> w).
  { intros t Ht E. destruct (Ord t Ht) as [_ V1]. rewrite E, Hvw in V1. discriminate. }
  assert (Huw : u <> w) by (rewrite <- Hu; apply Hwne; exact Hh).
  assert (HT : ((φ T0) < (φ n))%Z).
  { pose (g := fun t : nat => if Nat.ltb t (Z.to_nat (φ T0))
                 then (φ (O0.[of_Z (Z.of_nat t)])) else (φ w)).
    assert (Hg : forall t, (t < Z.to_nat (φ T0))%nat ->
               g t = (φ (O0.[of_Z (Z.of_nat t)])) /\ ((φ (of_Z (Z.of_nat t))) = Z.of_nat t)%Z).
    { intros t Ht. unfold g. destruct (Nat.ltb_spec t (Z.to_nat (φ T0))); [|lia].
      split; [reflexivity|]. apply phi_ofZ. rewrite wB_val. lia. }
    assert (Hg' : forall t, (t >= Z.to_nat (φ T0))%nat -> g t = (φ w)).
    { intros t Ht. unfold g. destruct (Nat.ltb_spec t (Z.to_nat (φ T0))); [lia|].
      reflexivity. }
    pose proof (pigeon_le g (S (Z.to_nat (φ T0))) 1 ((φ n) + 1) ltac:(lia)) as P.
    enough (Z.of_nat (S (Z.to_nat (φ T0))) <= (φ n) + 1 - 1)%Z by lia.
    apply P.
    - intros t Ht. destruct (Nat.ltb_spec t (Z.to_nat (φ T0))) as [L|L].
      + destruct (Hg t L) as [-> P2]. destruct (Ord (of_Z (Z.of_nat t)) ltac:(lia)). lia.
      + rewrite Hg' by lia. lia.
    - intros t1 t2 H1 H2 E.
      destruct (Nat.ltb_spec t1 (Z.to_nat (φ T0))) as [L1|L1];
      destruct (Nat.ltb_spec t2 (Z.to_nat (φ T0))) as [L2|L2].
      + destruct (Hg t1 L1) as [G1 P1]. destruct (Hg t2 L2) as [G2 P2].
        rewrite G1, G2 in E. apply to_Z_inj in E.
        apply Inj in E; [|lia|lia]. apply (f_equal to_Z) in E. lia.
      + destruct (Hg t1 L1) as [G1 P1]. rewrite G1, (Hg' t2) in E by lia.
        apply to_Z_inj in E. exfalso. revert E. apply Hwne. lia.
      + destruct (Hg t2 L2) as [G2 P2]. rewrite G2, (Hg' t1) in E by lia.
        apply to_Z_inj in E. exfalso. symmetry in E. revert E. apply Hwne. lia.
      + lia. }
  assert (T1 : (φ (T0 + 1)) = ((φ T0) + 1)%Z) by sia.
  assert (Bw : (w <? n + 1) = true) by (rewrite ltb_spec; lia).
  assert (BT : (T0 <? n) = true) by (rewrite ltb_spec; lia).
  assert (Hdu_b : ((φ du) <= 100 * (φ h))%Z) by (rewrite <- Hdu, <- Hu; apply Db; lia).
  assert (Hde : (φ (du + (length_at xe (e)))) = ((φ du) + (φ ((length_at xe (e)))))%Z).
  { pose proof (HD e He). rewrite add_spec. apply Z.mod_small. rewrite wB_val.
    pose proof (to_Z_bounded du). lia. }
  assert (O0T : forall t : int, ((φ t) < (φ T0))%Z -> O0.[T0 <- w].[t] = O0.[t]).
  { intros t Ht. apply aget_set_other. apply neq_lt. lia. }
  split; cbn [vis dst par pe ord tl].
  - rewrite blength_set; exact Lv.
  - rewrite alength_set; exact Ld.
  - rewrite alength_set; exact Lp.
  - rewrite alength_set; exact Le.
  - rewrite alength_set; exact Lo.
  - lia.
  - lia.
  - rewrite O0T by (change (φ 0) with 0%Z; lia). exact O0eq.
  - intros t Ht. destruct (eqs T0 t) as [E|E].
    + subst t. rewrite aget_set_same by (rewrite Lo; exact BT).
      rewrite bget_set_same by (rewrite Lv; exact Bw). split; [lia | reflexivity].
    + assert (Ht' : ((φ t) < (φ T0))%Z)
        by (assert ((φ T0) <> (φ t)) by (intro F; apply E; apply to_Z_inj; exact F); lia).
      rewrite O0T by exact Ht'. destruct (Ord t Ht') as [O1 O2].
      split; [exact O1|]. apply bset_mono; [rewrite Lv; exact Bw | exact O2].
  - intros v Hv HV. destruct (eqs w v) as [E|E].
    + subst v. exists T0. split; [lia|].
      apply aget_set_same. rewrite Lo; exact BT.
    + rewrite bget_set_other in HV by exact E.
      destruct (Vis v Hv HV) as (t & Ht & Ot). exists t. split; [lia|].
      rewrite O0T by exact Ht. exact Ot.
  - intros t1 t2 H1 H2 E.
    destruct (eqs T0 t1) as [E1|E1]; destruct (eqs T0 t2) as [E2|E2].
    + congruence.
    + subst t1. rewrite aget_set_same in E by (rewrite Lo; exact BT).
      assert (Ht2 : ((φ t2) < (φ T0))%Z)
        by (assert ((φ T0) <> (φ t2)) by (intro F; apply E2; apply to_Z_inj; exact F); lia).
      rewrite O0T in E by exact Ht2. exfalso. symmetry in E. revert E. apply Hwne. exact Ht2.
    + subst t2. rewrite (aget_set_same O0) in E by (rewrite Lo; exact BT).
      assert (Ht1 : ((φ t1) < (φ T0))%Z)
        by (assert ((φ T0) <> (φ t1)) by (intro F; apply E1; apply to_Z_inj; exact F); lia).
      rewrite O0T in E by exact Ht1. exfalso. revert E. apply Hwne. exact Ht1.
    + assert (Ht1 : ((φ t1) < (φ T0))%Z)
        by (assert ((φ T0) <> (φ t1)) by (intro F; apply E1; apply to_Z_inj; exact F); lia).
      assert (Ht2 : ((φ t2) < (φ T0))%Z)
        by (assert ((φ T0) <> (φ t2)) by (intro F; apply E2; apply to_Z_inj; exact F); lia).
      rewrite !O0T in E by assumption. apply Inj; assumption.
  - rewrite aget_set_other; [exact D1|].
    intro F. apply (Hwne 0 ltac:(change (φ 0) with 0%Z; lia)). rewrite O0eq. symmetry; exact F.
  - intros t Ht. destruct (eqs T0 t) as [E|E].
    + subst t. rewrite aget_set_same by (rewrite Lo; exact BT).
      rewrite (aget_set_same E0) by (rewrite Le; exact Bw).
      rewrite (aget_set_same P0) by (rewrite Lp; exact Bw).
      rewrite (aget_set_same D0) by (rewrite Ld; exact Bw).
      rewrite (aget_set_other D0 w u) by (intro F; apply Huw; symmetry; exact F).
      split; [exact He|]. split; [exact Hrel|]. split.
      * exists h. split; [lia|]. rewrite O0T by exact Hh. exact Hu.
      * rewrite Hdu. exact Hde.
    + assert (Ht' : ((φ t) < (φ T0))%Z)
        by (assert ((φ T0) <> (φ t)) by (intro F; apply E; apply to_Z_inj; exact F); lia).
      rewrite O0T by exact Ht'.
      assert (Hx : w <> O0.[t]) by (intro F; symmetry in F; revert F; apply Hwne; exact Ht').
      rewrite (aget_set_other E0 w) by exact Hx.
      rewrite (aget_set_other P0 w) by exact Hx.
      rewrite (aget_set_other D0 w (O0.[t])) by exact Hx.
      destruct (Tree t ltac:(lia)) as (T1' & T2 & (t' & Ht'' & Ot') & T4).
      assert (Hp : w <> P0.[O0.[t]])
        by (rewrite <- Ot'; intro F; symmetry in F; revert F; apply Hwne; lia).
      rewrite (aget_set_other D0 w (P0.[O0.[t]])) by exact Hp.
      split; [exact T1'|]. split; [exact T2|]. split; [|exact T4].
      exists t'. split; [exact Ht''|]. rewrite O0T by lia. exact Ot'.
  - intros t Ht. destruct (eqs T0 t) as [E|E].
    + subst t. rewrite aget_set_same by (rewrite Lo; exact BT).
      rewrite (aget_set_same D0) by (rewrite Ld; exact Bw).
      rewrite Hde. pose proof (HD e He). lia.
    + assert (Ht' : ((φ t) < (φ T0))%Z)
        by (assert ((φ T0) <> (φ t)) by (intro F; apply E; apply to_Z_inj; exact F); lia).
      rewrite O0T by exact Ht'.
      assert (Hx : w <> O0.[t]) by (intro F; symmetry in F; revert F; apply Hwne; exact Ht').
      rewrite (aget_set_other D0 w) by exact Hx. apply Db. exact Ht'.
  - intros t Ht k Hk Ek. rewrite O0T in Ek by lia.
    apply bset_mono; [rewrite Lv; exact Bw|]. exact (Done t Ht k Hk Ek).
Qed.

Lemma scan_spec : forall h u du hi z i st H,
  gap hi i = z -> Inv h st -> ((φ h) < (φ (tl st)))%Z -> (ord st).[h] = u ->
  (dst st).[u] = du -> hi = off.[u + 1] -> ((φ (off.[u])) <= (φ i))%Z ->
  (forall sl : int, ((φ (off.[u])) <= (φ sl) < (φ i))%Z ->
     (vis st).[oth xe m (adj.[sl])] = true) ->
  let r := scan_loop xe m adj u du hi i st H in
  Inv h r /\ ((φ h) < (φ (tl r)))%Z /\ (ord r).[h] = u /\ (dst r).[u] = du /\
  (forall sl : int, ((φ (off.[u])) <= (φ sl) < (φ hi))%Z ->
     (vis r).[oth xe m (adj.[sl])] = true).
Proof.
  intros h u du hi z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i st H Hz Hinv Hh Hu Hdu Hhi Hi Hsl.
  rewrite scan_loop_eq. destruct (bdec (i <? hi)) as [Hk|Hk].
  - pose proof Hk as Hk'. rewrite ltb_spec in Hk'.
    assert (Hi1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
    pose proof (iv_ord h st Hinv h Hh) as [Hu1 Hvu]. rewrite Hu in Hu1, Hvu.
    destruct (HC1 u i Hu1 ltac:(subst hi; lia)) as [Hep Hk2].
    destruct (he_facts (adj.[i]) Hk2) as (He & Hrel & Hw & _).
    rewrite Hep in Hrel.
    cbv zeta.
    destruct st as [V0 D0 P0 E0 O0 T0]. cbn [vis dst par pe ord tl] in *.
    destruct (V0.[oth xe m (adj.[i])]) eqn:Hv.
    + eapply IH; [ | reflexivity | exact Hinv | exact Hh | exact Hu | exact Hdu
                 | exact Hhi | lia | ].
      * rewrite <- Hz. apply dec_step. exact Hk.
      * intros sl Hs. cbn [vis].
        destruct (eqs sl i) as [E|E]; [subst sl; exact Hv|].
        apply Hsl. assert ((φ sl) <> (φ i)) by (intro F; apply E; apply to_Z_inj; exact F).
        lia.
    + set (w := oth xe m (adj.[i])) in *.
      set (e := eid m (adj.[i])) in *.
      pose proof (push_inv h V0 D0 P0 E0 O0 T0 u du w e Hinv Hh Hu Hdu Hw Hv He Hrel)
        as Hinv'.
      pose proof (iv_lv h _ Hinv) as Lv. pose proof (iv_lo h _ Hinv) as Lo.
      pose proof (iv_tl h _ Hinv) as Tl. cbn [vis ord tl] in Lv, Lo, Tl.
      pose proof (iv_tl h _ Hinv') as Tl'. cbn [tl] in Tl'.
      pose proof n1_val as N1.
      assert (Huw : u <> w) by (intro F; rewrite F in Hvu; congruence).
      eapply IH; [ | reflexivity | exact Hinv' | | | | exact Hhi | lia | ];
        cbn [vis dst par pe ord tl].
      * rewrite <- Hz. apply dec_step. exact Hk.
      * assert ((φ (T0 + 1)) = ((φ T0) + 1)%Z) by sia. lia.
      * rewrite aget_set_other by (apply neq_lt; lia). exact Hu.
      * rewrite aget_set_other by (intro F; apply Huw; symmetry; exact F). exact Hdu.
      * intros sl Hs.
        destruct (eqs sl i) as [E|E].
        { subst sl. fold w. apply bget_set_same. rewrite Lv, ltb_spec; lia. }
        apply bset_mono; [rewrite Lv, ltb_spec; lia|].
        apply Hsl. assert ((φ sl) <> (φ i)) by (intro F; apply E; apply to_Z_inj; exact F).
        lia.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hk.
    cbv zeta. split; [exact Hinv|]. split; [exact Hh|]. split; [exact Hu|].
    split; [exact Hdu|].
    intros sl Hs. apply Hsl. lia.
Qed.

Lemma inv_next : forall h st u, Inv h st -> ((φ h) < (φ (tl st)))%Z -> (ord st).[h] = u ->
  (forall sl : int, ((φ (off.[u])) <= (φ sl) < (φ (off.[u + 1])))%Z ->
     (vis st).[oth xe m (adj.[sl])] = true) ->
  Inv (h + 1) st.
Proof.
  intros h st u Hinv Hh Hu Hsl.
  assert (H1 : (φ (h + 1)) = ((φ h) + 1)%Z) by (pose proof (iv_tl h st Hinv); sia).
  destruct Hinv as [Lv Ld Lp Le Lo Tl Hh' O0eq Ord Vis Inj D1 Tree Db Done].
  split; try assumption.
  - lia.
  - intros t Ht k Hk Ek. destruct (eqs t h) as [E|E].
    + subst t. rewrite Hu in Ek. destruct (HC2 k Hk) as (sl & Hs & Ha).
      rewrite <- Ha. apply Hsl. rewrite Ek in Hs. exact Hs.
    + apply (Done t) with (k := k); try assumption.
      assert ((φ t) <> (φ h)) by (intro F; apply E; apply to_Z_inj; exact F). lia.
Qed.

Lemma bfs_spec : forall z h st H, gap max_int h = z -> Inv h st ->
  Inv (tl (bfs_loop xe m adj off h st H)) (bfs_loop xe m adj off h st H).
Proof.
  intros z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros h st H Hz Hinv.
  rewrite bfs_loop_eq. destruct (bdec (h <? tl st)) as [Hk|Hk].
  - pose proof Hk as Hk'. rewrite ltb_spec in Hk'.
    cbv zeta.
    set (u := (ord st).[h]).
    destruct (scan_spec h u ((dst st).[u]) (off.[u + 1]) _ (off.[u]) st
                (Zwf_well_founded 0 (gap (off.[u + 1]) (off.[u])))
                eq_refl Hinv Hk' eq_refl eq_refl eq_refl ltac:(lia)
                ltac:(intros; lia)) as (Hi' & Hh' & Hu' & _ & Hsl).
    eapply IH; [ | reflexivity | ].
    + rewrite <- Hz. eapply dec_lt. exact Hk.
    + eapply inv_next; eassumption.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hk.
    pose proof (iv_h h st Hinv).
    assert (E : h = tl st) by (apply to_Z_inj; lia).
    rewrite <- E. exact Hinv.
Qed.

Lemma init_inv :
  Inv 0 (Bst ((PArray.make (n + 1) false).[1 <- true]) (PArray.make (n + 1) 0)
             (PArray.make (n + 1) 0) (PArray.make (n + 1) 0)
             ((PArray.make n 0).[0 <- 1]) 1).
Proof.
  pose proof n1_val as N1.
  assert (LV : PArray.length (PArray.make (n + 1) 0) = n + 1).
  { rewrite alength_make. replace (n + 1 <=? max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec, max_length_val. lia. }
  assert (LB : PArray.length (PArray.make (n + 1) false) = n + 1).
  { rewrite blength_make. replace (n + 1 <=? max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec, max_length_val. lia. }
  assert (LN : PArray.length (PArray.make n 0) = n).
  { rewrite alength_make. replace (n <=? max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec, max_length_val. lia. }
  assert (O0 : ((PArray.make n 0).[0 <- 1]).[0] = 1).
  { apply aget_set_same. rewrite LN, ltb_spec. change (φ 0) with 0%Z. lia. }
  assert (T0 : forall t : int, ((φ t) < (φ 1))%Z -> t = 0).
  { intros t Ht. change (φ 1) with 1%Z in Ht. pose proof (to_Z_bounded t).
    apply to_Z_inj. change (φ 0) with 0%Z. lia. }
  split; cbn [vis dst par pe ord tl].
  - rewrite blength_set. exact LB.
  - exact LV.
  - exact LV.
  - exact LV.
  - rewrite alength_set. exact LN.
  - change (φ 1) with 1%Z. lia.
  - change (φ 1) with 1%Z. change (φ 0) with 0%Z. lia.
  - exact O0.
  - intros t Ht. rewrite (T0 t Ht), O0. change (φ 1) with 1%Z. split; [lia|].
    apply bget_set_same. rewrite LB, ltb_spec. change (φ 1) with 1%Z. lia.
  - intros v Hv HV. destruct (eqs 1 v) as [E|E].
    + subst v. exists 0. split; [reflexivity | exact O0].
    + rewrite bget_set_other, bget_make in HV by exact E. discriminate.
  - intros t1 t2 H1 H2 _. rewrite (T0 t1 H1), (T0 t2 H2). reflexivity.
  - apply aget_make.
  - intros t Ht. change (φ 1) with 1%Z in Ht. lia.
  - intros t Ht. rewrite (T0 t Ht), aget_make. change (φ 0) with 0%Z. lia.
  - intros t Ht. change (φ 0) with 0%Z in Ht. pose proof (to_Z_bounded t). lia.
Qed.
End BFS.

(* ------------------------------------------------------------------ *)
(* The bottom-up sweep                                                 *)
(* ------------------------------------------------------------------ *)

Lemma NoDup_middle : forall (A : Type) (l l' : list A) (a : A),
  NoDup (a :: l ++ l') -> NoDup (l ++ a :: l').
Proof.
  intros A l l' a H. eapply Permutation_NoDup; [|exact H].
  apply Permutation_middle.
Qed.

Section Sweep.
Variables (s : int) (inl : array bool) (O P D : array int) (T n : int).
Hypothesis Hn : (2 <= (φ n) <= 50000)%Z.
Hypothesis HT : (1 <= (φ T) <= (φ n))%Z.
Hypothesis HO : forall t : int, ((φ t) < (φ T))%Z -> (1 <= (φ (O.[t])) <= (φ n))%Z.
Hypothesis Hinj : forall t1 t2 : int, ((φ t1) < (φ T))%Z -> ((φ t2) < (φ T))%Z ->
  O.[t1] = O.[t2] -> t1 = t2.
Hypothesis HP : forall t : int, (0 < (φ t) < (φ T))%Z ->
  exists t' : int, ((φ t') < (φ t))%Z /\ O.[t'] = P.[O.[t]].
Hypothesis HDb : forall t : int, ((φ t) < (φ T))%Z -> ((φ (D.[O.[t]])) <= 100 * (φ t))%Z.

Definition lit (ch : array bool) (x : int) : bool := inl.[x] || ch.[x].

Definition used_m (x : int) : Prop := ((φ (D.[P.[x]])) + (φ (D.[P.[x]])) < (φ s))%Z.

Record SInv (i : int) (ch : array bool) (c : int) (ms : list int) : Prop := {
  si_len : PArray.length ch = n + 1;
  si_ch : forall x : int, ((φ x) <= (φ n))%Z ->
    (ch.[x] = true <-> In x (map (fun y => P.[y]) ms));
  si_nodup : NoDup (ms ++ map (fun y => P.[y]) ms);
  si_c : (φ c) = Z.of_nat (List.length ms);
  si_ci : ((φ c) + (φ i) < (φ T))%Z;
  si_pos : forall x, In x ms -> exists t : int, ((φ i) < (φ t) < (φ T))%Z /\ O.[t] = x;
  si_ok : forall x, In x ms -> inl.[x] = false /\ inl.[P.[x]] = false /\ used_m x;
  si_cover : forall t : int, ((φ i) < (φ t) < (φ T))%Z -> used_m (O.[t]) ->
    lit ch (O.[t]) = true \/ lit ch (P.[O.[t]]) = true
}.

Lemma sweep_spec : forall z i ch c ms H, (φ i) = z -> SInv i ch c ms ->
  exists chf msf, SInv 0 chf (sweep_loop s inl O P D i ch c H) msf.
Proof.
  intros z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i ch c ms H Hz Hinv.
  rewrite sweep_loop_eq. destruct (bdec (0 <? i)) as [Hk|Hk].
  - pose proof Hk as Hk'. rewrite ltb_spec in Hk'. change (φ 0) with 0%Z in Hk'.
    pose proof (si_ci i ch c ms Hinv) as Hci.
    pose proof (to_Z_bounded c) as Bc.
    assert (Hi1 : (φ (i - 1)) = ((φ i) - 1)%Z) by sia.
    assert (HiT : (0 < (φ i) < (φ T))%Z) by lia.
    assert (N1 : (φ (n + 1)) = ((φ n) + 1)%Z) by sia.
    destruct (HP i HiT) as (t' & Ht' & Ot').
    cbv zeta.
    set (v := O.[i]) in *. set (p := P.[v]) in *.
    pose proof (HO i ltac:(lia)) as Hv. pose proof (HO t' ltac:(lia)) as Hp.
    rewrite Ot' in Hp.
    assert (Hdp : ((φ (D.[p])) <= 100 * (φ t'))%Z) by (rewrite <- Ot'; apply HDb; lia).
    assert (Hdp2 : (φ (D.[p] + D.[p])) = ((φ (D.[p])) + (φ (D.[p])))%Z).
    { pose proof (to_Z_bounded (D.[p])). rewrite add_spec. apply Z.mod_small.
      rewrite wB_val. pose proof (to_Z_bounded t'). lia. }
    assert (Hvp : v <> p).
    { intro F. rewrite <- Ot' in F. apply Hinj in F; [|lia|lia].
      subst. lia. }
    assert (Hvms : ~ In v ms).
    { intro F. destruct (si_pos i ch c ms Hinv v F) as (t & Ht & Ot).
      unfold v in Ot. apply Hinj in Ot; [|lia|lia]. subst. lia. }
    assert (Hpms : ~ In p ms).
    { intro F. destruct (si_pos i ch c ms Hinv p F) as (t & Ht & Ot).
      rewrite <- Ot' in Ot. apply Hinj in Ot; [|lia|lia]. subst. lia. }
    destruct Hinv as [Lc Ch ND Cc Ci Pos Ok Cov].
    destruct ((D.[p] + D.[p] <? s) && negb (inl.[v] || ch.[v])
               && negb (inl.[p] || ch.[p])) eqn:Ec.
    + rewrite !Bool.andb_true_iff, !Bool.negb_true_iff, !Bool.orb_false_iff in Ec.
      destruct Ec as [[Eu [Iv Cv]] [Ip Cp]].
      rewrite ltb_spec, Hdp2 in Eu.
      assert (Bp : (p <? PArray.length ch) = true) by (rewrite Lc, ltb_spec; lia).
      eapply (IH (φ (i - 1)) ltac:(rewrite <- Hz; apply dec_down; exact Hk) (i - 1) _ _ (v :: ms) _ eq_refl).
      * split.
        -- rewrite blength_set. exact Lc.
        -- intros x Hx. cbn [map]. destruct (eqs p x) as [E|E].
           ++ subst x. rewrite bget_set_same by exact Bp. split; [intros _; simpl; left; reflexivity | intros _; reflexivity].
           ++ rewrite bget_set_other by exact E. rewrite Ch by exact Hx.
              split; [intros F; right; exact F|].
              intros [F|F]; [exfalso; apply E; exact F | exact F].
        -- cbn [map app]. apply NoDup_cons.
           ++ intro F. apply in_app_or in F. destruct F as [F|[F|F]].
              ** contradiction.
              ** symmetry in F. contradiction.
              ** apply (Ch v ltac:(lia)) in F. congruence.
           ++ apply NoDup_middle. apply NoDup_cons; [|exact ND].
              intro F. apply in_app_or in F. destruct F as [F|F]; [contradiction|].
              apply (Ch p ltac:(lia)) in F. congruence.
        -- cbn [List.length]. rewrite Nat2Z.inj_succ, <- Cc.
           rewrite add_spec. change (φ 1) with 1%Z. rewrite Z.mod_small; [lia|].
           rewrite wB_val. lia.
        -- assert ((φ (c + 1)) = ((φ c) + 1)%Z) by (rewrite add_spec; change (φ 1) with 1%Z;
             apply Z.mod_small; rewrite wB_val; lia). lia.
        -- intros x [F|F].
           ++ subst x. exists i. split; [lia | reflexivity].
           ++ destruct (Pos x F) as (t & Ht & Ot). exists t. split; [lia | exact Ot].
        -- intros x [F|F].
           ++ subst x. split; [exact Iv|]. split; [exact Ip|]. unfold used_m. fold p. lia.
           ++ apply Ok. exact F.
        -- intros t Ht Hu. unfold lit. destruct (eqs t i) as [E|E].
           ++ subst t. fold v p. right.
              rewrite bget_set_same by exact Bp. apply Bool.orb_true_r.
           ++ assert (Ht2 : ((φ i) < (φ t) < (φ T))%Z)
                by (assert ((φ t) <> (φ i)) by (intro F; apply E; apply to_Z_inj; exact F); lia).
              destruct (Cov t Ht2 Hu) as [L|L]; unfold lit in L;
                apply Bool.orb_true_iff in L; destruct L as [L|L];
                [left | left | right | right]; apply Bool.orb_true_iff;
                [left; exact L | right; apply bset_mono; [exact Bp | exact L]
                | left; exact L | right; apply bset_mono; [exact Bp | exact L]].
    + eapply (IH (φ (i - 1)) ltac:(rewrite <- Hz; apply dec_down; exact Hk) (i - 1) _ _ ms _ eq_refl).
      * split; try assumption.
        -- lia.
        -- intros x F. destruct (Pos x F) as (t & Ht & Ot). exists t. split; [lia | exact Ot].
        -- intros t Ht Hu. destruct (eqs t i) as [E|E].
           ++ subst t. fold v p. fold v p in Hu. unfold used_m in Hu. fold p in Hu.
              unfold lit.
              assert (Eu : (D.[p] + D.[p] <? s) = true) by (rewrite ltb_spec, Hdp2; exact Hu).
              rewrite Eu in Ec. cbn [andb] in Ec.
              destruct (inl.[v] || ch.[v]) eqn:E1; [left; reflexivity|].
              cbn [negb andb] in Ec.
              destruct (inl.[p] || ch.[p]) eqn:E2; [right; reflexivity|].
              discriminate.
           ++ apply Cov; [|exact Hu].
              assert ((φ t) <> (φ i)) by (intro F; apply E; apply to_Z_inj; exact F). lia.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hk. change (φ 0) with 0%Z in Hk.
    pose proof (to_Z_bounded i).
    assert (E : i = 0) by (apply to_Z_inj; change (φ 0) with 0%Z; lia).
    subst i. exists ch, ms. exact Hinv.
Qed.

Lemma sweep_init : forall i : int, (φ i) = ((φ T) - 1)%Z ->
  SInv i (PArray.make (n + 1) false) 0 [].
Proof.
  intros i Hi.
  assert (LB : PArray.length (PArray.make (n + 1) false) = n + 1).
  { rewrite blength_make. replace (n + 1 <=? max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec, max_length_val. sia. }
  split; cbn [map app List.length In].
  - exact LB.
  - intros x _. rewrite bget_make. split; [discriminate | intros []].
  - constructor.
  - reflexivity.
  - change (φ 0) with 0%Z. lia.
  - intros x [].
  - intros x [].
  - intros t Ht. lia.
Qed.
End Sweep.

(* ------------------------------------------------------------------ *)
(* The joggers on the math side: a trail is column_used iff its end nearer    *)
(* to the campus is less than s/2 away                                 *)
(* ------------------------------------------------------------------ *)

Lemma rN_add : forall x y : N, rN (x + y)%N = (rN x + rN y)%R.
Proof. intros. unfold rN. rewrite N2Z.inj_add, plus_IZR. reflexivity. Qed.

Lemma rN_nonneg : forall x : N, (0 <= rN x)%R.
Proof. intros. unfold rN. apply IZR_le. lia. Qed.

Lemma rN_lt : forall x y : N, (rN x < rN y)%R -> (x < y)%N.
Proof. intros x y H. unfold rN in H. apply lt_IZR in H. lia. Qed.

Lemma rN_le1 : forall x : N, (1 <= x)%N -> (1 <= rN x)%R.
Proof. intros x H. unfold rN. apply IZR_le. lia. Qed.

Lemma last_nonempty : forall (A : Type) (l : list A) (x z : A),
  l <> [] -> last l x = last l z.
Proof.
  intros A l. induction l as [|u l IH]; intros x z H; [contradiction|].
  destruct l as [|v l]; [reflexivity|]. simpl. apply IH. discriminate.
Qed.

Lemma last_cons : forall (A : Type) (x : A) (l : list A) (z : A),
  last (x :: l) z = last l x.
Proof.
  intros A x l z. destruct l as [|u l]; [reflexivity|].
  change (last (x :: u :: l) z) with (last (u :: l) z).
  apply last_nonempty. discriminate.
Qed.

Lemma last_In : forall (A : Type) (l : list A) (z : A), l <> [] -> In (last l z) l.
Proof.
  intros A l z. induction l as [|u l IH]; intros H; [contradiction|].
  rewrite last_cons. destruct l as [|v l]; [left; reflexivity|].
  right. rewrite <- (last_nonempty A (v :: l) z u) by discriminate. apply IH. discriminate.
Qed.

Lemma last_app : forall (A : Type) (l1 l2 : list A) (z : A),
  last (l1 ++ l2) z = last l2 (last l1 z).
Proof.
  intros A l1. induction l1 as [|x l1 IH]; intros l2 z; [reflexivity|].
  cbn [app]. rewrite !last_cons. apply IH.
Qed.

Section Jog.
Variables (n s : N) (a b d : list N) (dist : N -> N).
Hypothesis Hlb : len b = len a.
Hypothesis Hld : len d = len a.
Hypothesis Hd : forall j, (j < len a)%N -> (1 <= getl d j)%N.
Hypothesis Hedge : forall j, (j < len a)%N ->
  dist (getl b j) = (dist (getl a j) + getl d j)%N \/
  dist (getl a j) = (dist (getl b j) + getl d j)%N.
Hypothesis Hd1 : dist 1%N = 0%N.
Hypothesis Hup : forall v, inter n v -> v <> 1%N -> exists e p,
  (e < len a)%N /\ inter n p /\
  ((getl a e = p /\ getl b e = v) \/ (getl b e = p /\ getl a e = v)) /\
  dist v = (dist p + getl d e)%N.

Local Open Scope R_scope.

Definition Dp (q : place) : R :=
  if N.eqb (dist (getl b (fst q))) (dist (getl a (fst q)) + getl d (fst q))%N
  then rN (dist (getl a (fst q))) + snd q
  else rN (dist (getl a (fst q))) - snd q.

Lemma Dp_inter : forall q v, column_in_woods d q -> column_at_inter a b d q v -> Dp q = rN (dist v).
Proof.
  intros [j x] v [Hj _] Hat. unfold Dp. cbn [fst snd] in *.
  rewrite Hld in Hj.
  destruct Hat as [[Hx Ha]|[Hx Hb]]; cbn [fst snd] in *; subst.
  - destruct (N.eqb _ _); lra.
  - destruct (N.eqb_spec (dist (getl b j)) (dist (getl a j) + getl d j)%N) as [E|E].
    + rewrite <- rN_add, <- E. reflexivity.
    + destruct (Hedge j Hj) as [E'|E']; [contradiction|].
      rewrite E', rN_add. lra.
Qed.

Lemma leg_len_nonneg : forall p q, 0 <= leg_len p q.
Proof. intros. unfold leg_len. destruct (N.eqb _ _); [apply Rabs_pos | lra]. Qed.

Lemma leg_D : forall p q, column_in_woods d p -> column_in_woods d q -> column_leg_ok a b d p q ->
  Rabs (Dp p - Dp q) <= leg_len p q.
Proof.
  intros p q Hp Hq [E|(v & Hpv & Hqv)].
  - unfold leg_len. rewrite E, N.eqb_refl. unfold Dp. rewrite E.
    destruct (N.eqb _ _).
    + replace (rN (dist (getl a (fst q))) + snd p - (rN (dist (getl a (fst q))) + snd q))
        with (snd p - snd q) by ring. lra.
    + replace (rN (dist (getl a (fst q))) - snd p - (rN (dist (getl a (fst q))) - snd q))
        with (- (snd p - snd q)) by ring. rewrite Rabs_Ropp. lra.
  - rewrite (Dp_inter p v Hp Hpv), (Dp_inter q v Hq Hqv).
    replace (rN (dist v) - rN (dist v)) with 0 by ring. rewrite Rabs_R0.
    apply leg_len_nonneg.
Qed.

Lemma run_D : forall ps p, Forall (column_in_woods d) (p :: ps) -> column_legs_ok a b d p ps ->
  forall q, In q (p :: ps) -> 2 * Dp q - Dp p - Dp (last ps p) <= run_len p ps.
Proof.
  induction ps as [|r ps IH]; intros p Hf Hl q Hq.
  - destruct Hq as [<-|[]]. simpl. lra.
  - rewrite last_cons. cbn [run_len]. cbn [column_legs_ok] in Hl. destruct Hl as [Hpr Hl].
    inversion Hf as [|? ? Hp Hf']. subst.
    inversion Hf' as [|? ? Hr _]. subst.
    pose proof (leg_D p r Hp Hr Hpr) as L.
    pose proof (IH r Hf' Hl r (or_introl eq_refl)) as I1.
    destruct Hq as [<-|Hq].
    + pose proof (Rle_abs (Dp p - Dp r)). lra.
    + pose proof (IH r Hf' Hl q Hq) as I2.
      pose proof (Rle_abs (- (Dp p - Dp r))). rewrite Rabs_Ropp in *. lra.
Qed.

Lemma runs_on_in : forall j ps p, runs_on j p ps -> exists q r,
  In q (p :: ps) /\ In r (p :: ps) /\ fst q = j /\ fst r = j /\ snd q <> snd r.
Proof.
  intros j ps. induction ps as [|r ps IH]; intros p H; [destruct H|].
  destruct H as [(E1 & E2 & E3)|H].
  - exists p, r. repeat split; auto; [left; reflexivity | right; left; reflexivity].
  - destruct (IH r H) as (q1 & q2 & I1 & I2 & F1 & F2 & N12).
    exists q1, q2. repeat split; auto; right; assumption.
Qed.

Lemma used_nec : forall j pp c, (j < len a)%N ->
  ((getl a j = pp /\ getl b j = c) \/ (getl b j = pp /\ getl a j = c)) ->
  dist c = (dist pp + getl d j)%N ->
  column_used a b d s j -> (2 * dist pp < s)%N.
Proof.
  intros j pp c Hj Hor Hc (p0 & ps & (Hf & H0 & Hlast & Hl & Hlen) & Hrun).
  destruct (runs_on_in j ps p0 Hrun) as (q & r & Iq & Ir & Fq & Fr & Nqr).
  assert (Wq : column_in_woods d q) by (rewrite Forall_forall in Hf; apply Hf; exact Iq).
  assert (Wr : column_in_woods d r) by (rewrite Forall_forall in Hf; apply Hf; exact Ir).
  pose proof (run_D ps p0 Hf Hl q Iq) as Rq.
  pose proof (run_D ps p0 Hf Hl r Ir) as Rr.
  assert (W0 : column_in_woods d p0) by (rewrite Forall_forall in Hf; apply Hf; left; reflexivity).
  assert (WL : column_in_woods d (last ps p0)).
  { rewrite Forall_forall in Hf; apply Hf. destruct ps as [|x ps];
      [left; reflexivity | right; apply last_In; discriminate]. }
  assert (Z0 : rN (dist 1%N) = 0) by (rewrite Hd1; unfold rN; change (Z.of_N 0) with 0%Z; reflexivity).
  rewrite (Dp_inter p0 1%N W0 H0), (Dp_inter (last ps p0) 1%N WL Hlast), Z0 in Rq, Rr.
  rewrite Hlen in Rq, Rr.
  assert (Hdj : 1 <= rN (getl d j)) by (apply rN_le1; apply Hd; exact Hj).
  destruct Wq as [_ Wq]. destruct Wr as [_ Wr]. rewrite Fq in Wq. rewrite Fr in Wr.
  assert (Key : rN (dist pp) < Dp q \/ rN (dist pp) < Dp r).
  { unfold Dp. rewrite Fq, Fr.
    destruct Hor as [[Ea Eb]|[Eb Ea]]; rewrite Ea, Eb.
    - rewrite Hc, N.eqb_refl. destruct (Rlt_dec 0 (snd q)); [left; lra|].
      right. assert (snd q = 0) by lra. lra.
    - assert (Ne : (dist pp =? dist c + getl d j)%N = false).
      { apply N.eqb_neq. rewrite Hc. pose proof (Hd j Hj). lia. }
      rewrite Ne, Hc, rN_add.
      destruct (Rlt_dec (snd q) (rN (getl d j))); [left; lra|].
      right. assert (snd q = rN (getl d j)) by lra. lra. }
  apply rN_lt. replace (rN (2 * dist pp)%N) with (2 * rN (dist pp)).
  - destruct Key; lra.
  - replace (2 * dist pp)%N with (dist pp + dist pp)%N by lia. rewrite rN_add. ring.
Qed.

(* ---- sufficiency: an explicit run ---- *)

Lemma legs_ok_app : forall l1 l2 p,
  column_legs_ok a b d p (l1 ++ l2) <-> column_legs_ok a b d p l1 /\ column_legs_ok a b d (last l1 p) l2.
Proof.
  induction l1 as [|x l1 IH]; intros l2 p; cbn [app column_legs_ok].
  - simpl. tauto.
  - rewrite last_cons, IH. tauto.
Qed.

Lemma run_len_app : forall l1 l2 p,
  run_len p (l1 ++ l2) = run_len p l1 + run_len (last l1 p) l2.
Proof.
  induction l1 as [|x l1 IH]; intros l2 p; cbn [app run_len].
  - simpl. ring.
  - rewrite last_cons, IH. ring.
Qed.

Lemma runs_on_app : forall j l1 l2 p, runs_on j p l1 -> runs_on j p (l1 ++ l2).
Proof.
  intros j l1. induction l1 as [|x l1 IH]; intros l2 p H; [destruct H|].
  destruct H as [H|H]; [left; exact H | right; apply IH; exact H].
Qed.

Lemma leg_len_inter0 : forall p q v, column_at_inter a b d p v -> column_at_inter a b d q v ->
  (fst p = fst q -> getl a (fst p) <> getl b (fst p)) -> leg_len p q = 0.
Proof.
  intros p q v Hp Hq Hne. unfold leg_len.
  destruct (N.eqb_spec (fst p) (fst q)) as [E|E]; [|reflexivity].
  specialize (Hne E). unfold column_at_inter in Hp, Hq. rewrite <- E in Hq.
  destruct Hp as [[P1 P2]|[P1 P2]]; destruct Hq as [[Q1 Q2]|[Q1 Q2]];
    try (exfalso; apply Hne; congruence);
    rewrite P1, Q1; replace (_ - _) with 0 by ring; apply Rabs_R0.
Qed.

Lemma ends_of : forall e p v, (e < len a)%N ->
  ((getl a e = p /\ getl b e = v) \/ (getl b e = p /\ getl a e = v)) ->
  exists xp xv, column_at_inter a b d (e, xp) p /\ column_at_inter a b d (e, xv) v /\
    column_in_woods d (e, xp) /\ column_in_woods d (e, xv) /\ Rabs (xp - xv) = rN (getl d e).
Proof.
  intros e p v He Hor.
  assert (W0 : column_in_woods d (e, 0)).
  { split; cbn [fst snd]; [rewrite Hld; exact He|]. pose proof (rN_nonneg (getl d e)); lra. }
  assert (Wd : column_in_woods d (e, rN (getl d e))).
  { split; cbn [fst snd]; [rewrite Hld; exact He|]. pose proof (rN_nonneg (getl d e)); lra. }
  destruct Hor as [[Ea Eb]|[Eb Ea]].
  - exists 0, (rN (getl d e)). split; [left; split; [reflexivity | exact Ea]|].
    split; [right; split; [reflexivity | exact Eb]|]. split; [exact W0|]. split; [exact Wd|].
    replace (0 - rN (getl d e)) with (- rN (getl d e)) by ring. rewrite Rabs_Ropp.
    apply Rabs_right. pose proof (rN_nonneg (getl d e)); lra.
  - exists (rN (getl d e)), 0. split; [right; split; [reflexivity | exact Eb]|].
    split; [left; split; [reflexivity | exact Ea]|]. split; [exact Wd|]. split; [exact W0|].
    replace (rN (getl d e) - 0) with (rN (getl d e)) by ring.
    apply Rabs_right. pose proof (rN_nonneg (getl d e)); lra.
Qed.

Lemma climb : forall (k : nat) v, (N.to_nat (dist v) < k)%nat -> inter n v ->
  forall j z ms, column_in_woods d z -> column_at_inter a b d z v -> Forall (column_in_woods d) ms ->
  column_legs_ok a b d z ms -> column_at_inter a b d (last ms z) v ->
  exists p0 ps, column_at_inter a b d p0 1%N /\ column_at_inter a b d (last ps p0) 1%N /\
    Forall (column_in_woods d) (p0 :: ps) /\ column_legs_ok a b d p0 ps /\
    run_len p0 ps = 2 * rN (dist v) + run_len z ms /\
    (runs_on j z ms -> runs_on j p0 ps).
Proof.
  induction k as [|k IH]; intros v Hk Hv j z ms Wz Az Wms Lms Alast; [lia|].
  destruct (N.eq_dec v 1%N) as [E|E].
  - subst v. exists z, ms. split; [exact Az|]. split; [exact Alast|].
    split; [constructor; assumption|]. split; [exact Lms|].
    split; [rewrite Hd1; unfold rN; simpl; ring | auto].
  - destruct (Hup v Hv E) as (e & p & He & Hp & Hor & Hdv).
    assert (Hde : (1 <= getl d e)%N) by (apply Hd; exact He).
    assert (Hne : getl a e <> getl b e).
    { intro F. destruct Hor as [[A1 B1]|[B1 A1]]; rewrite A1, B1 in F; rewrite F in Hdv; lia. }
    destruct (ends_of e p v He Hor) as (xp & xv & Ap & Av & Wp & Wv & Hx).
    set (zp := (e, xp)) in *. set (zv := (e, xv)) in *.
    assert (L1 : leg_len zp zv = rN (getl d e)).
    { unfold leg_len. cbn [fst snd zp zv]. rewrite N.eqb_refl. exact Hx. }
    assert (L2 : leg_len zv zp = rN (getl d e)).
    { unfold leg_len. cbn [fst snd zp zv]. rewrite N.eqb_refl.
      rewrite Rabs_minus_sym. exact Hx. }
    assert (L3 : leg_len zv z = 0).
    { apply (leg_len_inter0 zv z v Av Az). intros _. exact Hne. }
    assert (L4 : leg_len (last ms z) zv = 0).
    { apply (leg_len_inter0 (last ms z) zv v Alast Av).
      intros F. rewrite F. exact Hne. }
    assert (Hlast_ms : column_in_woods d (last ms z)).
    { destruct ms as [|x ms']; [exact Wz|].
      rewrite Forall_forall in Wms. apply Wms. apply last_In. discriminate. }
    set (ms' := zv :: z :: (ms ++ [zv; zp])).
    assert (Hlt : (N.to_nat (dist p) < k)%nat) by lia.
    destruct (IH p Hlt Hp j zp ms') as (p0 & ps & A0 & Al & W & L & R & Ru).
    + exact Wp.
    + exact Ap.
    + unfold ms'. constructor; [exact Wv|]. constructor; [exact Wz|].
      apply Forall_app. split; [exact Wms|].
      constructor; [exact Wv|]. constructor; [exact Wp | constructor].
    + unfold ms'. cbn [column_legs_ok]. split; [left; reflexivity|].
      split; [right; exists v; split; assumption|].
      apply legs_ok_app. split; [exact Lms|]. cbn [column_legs_ok].
      split; [right; exists v; split; assumption|].
      split; [left; reflexivity | exact I].
    + unfold ms'. rewrite !last_cons, last_app. simpl. exact Ap.
    + exists p0, ps. split; [exact A0|]. split; [exact Al|]. split; [exact W|].
      split; [exact L|]. split.
      * rewrite R. unfold ms'. cbn [run_len]. rewrite run_len_app. cbn [run_len].
        rewrite L1, L2, L3, L4, Hdv, rN_add. ring.
      * intros Hr. apply Ru. unfold ms'. right. right. apply runs_on_app. exact Hr.
Qed.

Fixpoint osc (q r : place) (k : nat) : list place :=
  match k with O => [] | S k' => r :: q :: osc q r k' end.

Lemma osc_props : forall q r k, column_in_woods d q -> column_in_woods d r ->
  column_leg_ok a b d q r -> column_leg_ok a b d r q ->
  Forall (column_in_woods d) (osc q r k) /\ column_legs_ok a b d q (osc q r k) /\
  last (osc q r k) q = q /\
  run_len q (osc q r k) = INR k * (leg_len q r + leg_len r q).
Proof.
  intros q r k Wq Wr Lqr Lrq. induction k as [|k (IH1 & IH2 & IH3 & IH4)].
  - cbn. repeat split; [constructor | ring].
  - cbn [osc]. split; [constructor; [exact Wr|]; constructor; [exact Wq | exact IH1]|].
    split; [cbn [column_legs_ok]; tauto|]. split.
    + rewrite !last_cons. exact IH3.
    + cbn [run_len]. rewrite IH4, S_INR. ring.
Qed.

Lemma used_suf : forall j pp c, (j < len a)%N ->
  ((getl a j = pp /\ getl b j = c) \/ (getl b j = pp /\ getl a j = c)) ->
  inter n pp -> (1 <= s)%N -> (2 * dist pp < s)%N -> column_used a b d s j.
Proof.
  intros j pp c Hj Hor Hpp Hs1 Hs.
  destruct (ends_of j pp c Hj Hor) as (xp & xc & Ap & _ & Wp & _ & _).
  set (t := (rN s - 2 * rN (dist pp)) / (2 * rN s)).
  assert (Hrs : 1 <= rN s) by (apply rN_le1; exact Hs1).
  assert (H2 : 2 * rN (dist pp) < rN s).
  { replace (2 * rN (dist pp)) with (rN (2 * dist pp)%N).
    - unfold rN. apply IZR_lt. lia.
    - replace (2 * dist pp)%N with (dist pp + dist pp)%N by lia. rewrite rN_add. ring. }
  pose proof (rN_nonneg (dist pp)) as Hd0.
  assert (Ht0 : 0 < t) by (unfold t; apply Rdiv_lt_0_compat; lra).
  assert (Ht1 : t <= 1).
  { unfold t. apply Rmult_le_reg_r with (2 * rN s); [lra|].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
  assert (Hdj : 1 <= rN (getl d j)) by (apply rN_le1; apply Hd; exact Hj).
  destruct Wp as [Wj Wx]. cbn [fst snd] in Wj, Wx.
  (* the turning point y, t metres into trail j from the end pp *)
  assert (Hy : exists y, 0 <= y <= rN (getl d j) /\ Rabs (xp - y) = t).
  { destruct Ap as [[X _]|[X _]]; cbn [fst snd] in X; subst xp.
    - exists t. split; [lra|]. replace (0 - t) with (- t) by ring.
      rewrite Rabs_Ropp. apply Rabs_right. lra.
    - exists (rN (getl d j) - t). split; [lra|].
      replace (rN (getl d j) - (rN (getl d j) - t)) with t by ring. apply Rabs_right. lra. }
  destruct Hy as (y & Wy & Hty).
  set (q := (j, xp)). set (r := (j, y)).
  assert (Wq : column_in_woods d q) by (split; assumption).
  assert (Wr : column_in_woods d r) by (split; assumption).
  destruct (osc_props q r (N.to_nat s) Wq Wr (or_introl eq_refl) (or_introl eq_refl))
    as (Wo & Lo & Lao & Ro).
  assert (Llen : leg_len q r = t /\ leg_len r q = t).
  { unfold leg_len. cbn [fst snd q r]. rewrite N.eqb_refl. split; [exact Hty|].
    rewrite Rabs_minus_sym. exact Hty. }
  assert (Hk : INR (N.to_nat s) = rN s).
  { rewrite INR_IZR_INZ. unfold rN. f_equal. lia. }
  assert (Ho : run_len q (osc q r (N.to_nat s)) = rN s - 2 * rN (dist pp)).
  { rewrite Ro, Hk. destruct Llen as [-> ->]. unfold t. field. lra. }
  destruct (climb (S (N.to_nat (dist pp))) pp ltac:(lia) Hpp j q (osc q r (N.to_nat s))
              Wq Ap Wo Lo ltac:(rewrite Lao; exact Ap))
    as (p0 & ps & A0 & Al & W & L & R & Ru).
  exists p0, ps. split.
  - split; [exact W|]. split; [exact A0|]. split; [exact Al|]. split; [exact L|].
    rewrite R, Ho. ring.
  - apply Ru. destruct (N.to_nat s) as [|k] eqn:Ek; [lia|].
    cbn [osc runs_on]. left. cbn [fst snd q r]. split; [reflexivity|]. split; [reflexivity|].
    intro F. rewrite F in Hty. replace (y - y) with 0 in Hty by ring.
    rewrite Rabs_R0 in Hty. lra.
Qed.
End Jog.

(* ------------------------------------------------------------------ *)
(* The lamps                                                           *)
(* ------------------------------------------------------------------ *)

Lemma lamp_loop_spec : forall (xl : array int) (L V : int),
  (forall t : int, ((φ t) < (φ L))%Z -> ((φ (xl.[t])) < (φ V))%Z) ->
  forall z i inl H, gap L i = z -> ((φ i) <= (φ L))%Z -> PArray.length inl = V ->
  (forall x : int, ((φ x) < (φ V))%Z ->
     (inl.[x] = true <-> exists t : int, ((φ t) < (φ i))%Z /\ xl.[t] = x)) ->
  forall x : int, ((φ x) < (φ V))%Z ->
    ((lamp_loop xl L i inl H).[x] = true <->
     exists t : int, ((φ t) < (φ L))%Z /\ xl.[t] = x).
Proof.
  intros xl L V Hxl z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i inl H Hz Hi Hl Hinv.
  rewrite lamp_loop_eq. destruct (bdec (i <? L)) as [Hk|Hk].
  - pose proof Hk as Hk'. rewrite ltb_spec in Hk'.
    assert (Hi1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
    eapply IH; [ | reflexivity | lia | rewrite blength_set; exact Hl | ].
    + rewrite <- Hz. apply dec_step. exact Hk.
    + intros x Hx. rewrite Hi1. destruct (eqs (xl.[i]) x) as [E|E].
      * subst x. rewrite bget_set_same by (rewrite Hl, ltb_spec; apply Hxl; lia).
        split; [intros _; exists i; split; [lia | reflexivity] | intros _; reflexivity].
      * rewrite bget_set_other by exact E. rewrite Hinv by exact Hx.
        split; intros (t & Ht & Et).
        -- exists t. split; [lia | exact Et].
        -- exists t. split; [|exact Et].
           destruct (eqs t i) as [E'|E']; [subst t; contradiction|].
           assert ((φ t) <> (φ i)) by (intro F; apply E'; apply to_Z_inj; exact F). lia.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hk.
    intros x Hx. rewrite Hinv by exact Hx.
    split; intros (t & Ht & Et); exists t; (split; [lia | exact Et]).
Qed.

(* ------------------------------------------------------------------ *)
(* repr bridges                                                        *)
(* ------------------------------------------------------------------ *)

Lemma repr_get_u : forall (x : array uint) (l : list N), repr x l ->
  forall k : int, ((φ k) < Z.of_nat (List.length l))%Z ->
  (φ (x.[k])) = Z.of_N (getl l (Z.to_N (φ k))).
Proof.
  intros x l [Hl Hc] k Hk.
  destruct (Hc (Z.to_nat (φ k)) ltac:(lia)) as (v & Hv & Hr).
  unfold repr, repr_uint in Hr.
  rewrite Z2Nat.id in Hr by (pose proof (to_Z_bounded k); lia).
  rewrite of_to_Z in Hr.
  unfold getl, Prelude.get.
  replace (N.to_nat (Z.to_N (φ k))) with (Z.to_nat (φ k)) by lia.
  rewrite (nth_error_nth l _ 0%N Hv).
  pose proof (to_Z_bounded (x.[k])). lia.
Qed.

Lemma repr_len_u : forall (x : array uint) (l : list N), repr x l ->
  (φ (PArray.length x)) = Z.of_nat (List.length l).
Proof. intros x l [Hl _]. symmetry. exact Hl. Qed.

Lemma Forall_getl : forall (P : N -> Prop) l j, Forall P l -> (j < len l)%N ->
  P (getl l j).
Proof.
  intros P l j H Hj. rewrite Forall_forall in H. apply H.
  unfold getl, Prelude.get. apply nth_In. unfold len in Hj. lia.
Qed.

Definition toN (x : int) : N := Z.to_N (φ x).
Definition ofN (v : N) : int := of_Z (Z.of_N v).

Lemma ofN_toN : forall x : int, ofN (toN x) = x.
Proof.
  intros x. unfold ofN, toN. pose proof (to_Z_bounded x).
  rewrite Z2N.id by lia. apply of_to_Z.
Qed.

Lemma phi_ofN : forall v : N, (Z.of_N v < wB)%Z -> (φ (ofN v)) = Z.of_N v.
Proof. intros v H. unfold ofN. apply phi_ofZ. lia. Qed.

Lemma toN_inj : forall x y : int, toN x = toN y -> x = y.
Proof.
  intros x y H. unfold toN in H. apply to_Z_inj.
  pose proof (to_Z_bounded x). pose proof (to_Z_bounded y). lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The main proof                                                      *)
(* ------------------------------------------------------------------ *)

Definition field_repr (g : trail_array -> int -> int) xe a :=
  forall k, (φ k < Z.of_nat (List.length a))%Z -> φ (g xe k) = Z.of_N (getl a (toN k)).

Lemma trail_field (xe : trail_array) (trails : list trail_record)
    (f : trail_record -> N) (g : trail_array -> int -> int) :
  (forall k r, repr xe.[k] r -> Z.to_N (φ (g xe k)) = f r) ->
  repr xe trails -> field_repr g xe (map f trails).
Proof.
  intros F R k Hk. rewrite length_map in Hk.
  pose proof (to_Z_bounded k) as B.
  assert (Hnat : (Z.to_nat (φ k) < List.length trails)%nat).
  { apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. exact Hk. }
  destruct (proj2 R _ Hnat) as (r & E & Hr).
  rewrite Z2Nat.id in Hr by lia. rewrite of_to_Z in Hr.
  transitivity (Z.of_N (f r)).
  { rewrite <- (F k r Hr). symmetry. apply Z2N.id, to_Z_bounded. }
  unfold getl, Prelude.get, toN. rewrite Z_N_nat.
  pose proof (nth_error_map f (Z.to_nat (φ k)) trails) as M.
  rewrite E in M. simpl in M. f_equal. symmetry. apply nth_error_nth. exact M.
Qed.

Ltac trail_fields xe trails R :=
  pose proof (trail_field xe trails trail_start start_at (fun _ _ H => proj1 (proj1 H)) R) as Ra;
  pose proof (trail_field xe trails trail_end end_at (fun _ _ H => proj2 (proj1 H)) R) as Rb;
  pose proof (trail_field xe trails trail_length length_at (fun _ _ H => proj2 H) R) as Rd;
  assert (La : φ (PArray.length xe) = Z.of_nat (List.length (map trail_start trails)))
    by (rewrite length_map; symmetry; exact (proj1 R)).

Local Open Scope N_scope.
Section TrailFields.
Variable trails : list trail_record.
Local Notation a := (map trail_start trails).
Local Notation b := (map trail_end trails).
Local Notation d := (map trail_length trails).
Lemma trail_cells j : getl a j = fst (fst (trail_at trails j)) /\ getl b j = snd (fst (trail_at trails j)) /\ getl d j = snd (trail_at trails j).
Proof.
  unfold getl, trail_at, trail_start, trail_end, trail_length. generalize (N.to_nat j).
  induction trails as [|[[x y] w] rows IH]; intros [|k]; cbn; try exact (IH k); repeat split.
Qed.
Lemma trail_count : len a = len trails.
Proof. unfold len. now rewrite length_map. Qed.
Lemma chain_fields indices u v : column_chain a b u indices v <-> chain trails u indices v.
Proof.
  revert u. induction indices as [|j rest IH]; intro u; [reflexivity|].
  cbn [column_chain chain]. rewrite trail_count. destruct (trail_cells j) as (-> & -> & _).
  now rewrite !IH.
Qed.
Lemma route_fields u v indices : column_route a b u indices v <-> route trails u indices v.
Proof. unfold column_route, route. now rewrite chain_fields. Qed.
Lemma woods_fields pos : column_in_woods d pos <-> in_woods trails pos.
Proof.
  unfold column_in_woods, in_woods. unfold len. rewrite length_map, (proj2 (proj2 (trail_cells (fst pos)))). reflexivity.
Qed.
Lemma inter_fields pos u : column_at_inter a b d pos u <-> at_inter trails pos u.
Proof. unfold column_at_inter, at_inter. destruct (trail_cells (fst pos)) as (-> & -> & ->). reflexivity. Qed.
Lemma leg_fields pos next : column_leg_ok a b d pos next <-> leg_ok trails pos next.
Proof. unfold column_leg_ok, leg_ok. setoid_rewrite inter_fields. reflexivity. Qed.
Lemma legs_fields turns pos : column_legs_ok a b d pos turns <-> legs_ok trails pos turns.
Proof. revert pos. induction turns; intro pos; cbn; [reflexivity|now rewrite leg_fields, IHturns]. Qed.
Lemma jog_fields s pos turns : column_jog a b d s pos turns <-> jog trails s pos turns.
Proof.
  unfold column_jog, jog. rewrite !inter_fields, legs_fields, !Forall_forall.
  setoid_rewrite woods_fields. reflexivity.
Qed.
Lemma safe_fields s lamps added : column_safe s a b d lamps added <-> safe s trails lamps added.
Proof.
  unfold column_safe, safe, column_used, used. rewrite trail_count.
  setoid_rewrite jog_fields. split; intros H j J U; specialize (H j J U);
    destruct (trail_cells j) as (A & B & _); [now rewrite A, B in H|now rewrite A, B].
Qed.
Lemma start_bounds n s lamps : valid_input n s trails lamps -> Forall (inter n) a.
Proof. intros [_ _ _ E _ _ _ _ _]. rewrite Forall_map. eapply Forall_impl; [|exact E]. intros [[x y] w] H. exact (proj1 H). Qed.
Lemma end_bounds n s lamps : valid_input n s trails lamps -> Forall (inter n) b.
Proof. intros [_ _ _ E _ _ _ _ _]. rewrite Forall_map. eapply Forall_impl; [|exact E]. intros [[x y] w] H. exact (proj1 (proj2 H)). Qed.
Lemma length_bounds n s lamps : valid_input n s trails lamps -> Forall (fun w => 1 <= w <= 100) d.
Proof. intros [_ _ _ E _ _ _ _ _]. rewrite Forall_map. eapply Forall_impl; [|exact E]. intros [[x y] w] H. exact (proj2 (proj2 H)). Qed.
Lemma result_fields n s lamps o : joggers_columns_spec n s a b d lamps o -> joggers_spec n s trails lamps o.
Proof. unfold joggers_columns_spec, joggers_spec. setoid_rewrite safe_fields. exact (fun H => H). Qed.
End TrailFields.
Local Close Scope N_scope.

Section Main.
Variables (n s : N) (trails : list trail_record) (l : list N) (xn xs : int) (xe : trail_array) (xl : array int).
Local Notation a := (map trail_start trails).
Local Notation b := (map trail_end trails).
Local Notation d := (map trail_length trails).
Hypothesis Hv : valid_input n s trails l.
Let TrailCount : len a = (n - 1)%N := eq_trans (trail_count trails) (vi_trails _ _ _ _ Hv).
Let T2 : len b = len a := ltac:(unfold len; now rewrite !length_map).
Let T3 : len d = len a := ltac:(unfold len; now rewrite !length_map).
Let Va := start_bounds trails n s l Hv.
Let Vb := end_bounds trails n s l Hv.
Let Vd := length_bounds trails n s l Hv.
Hypothesis Rn : repr (xn : uint) n.
Hypothesis Rs : repr (xs : uint) s.
Hypothesis La : φ (PArray.length xe) = Z.of_nat (List.length a).
Hypothesis Ra : field_repr start_at xe a.
Hypothesis Rb : field_repr end_at xe b.
Hypothesis Rd : field_repr length_at xe d.
Hypothesis Rl : repr (xl : array uint) l.

Let m := PArray.length xe.
Let V := xn + 1.
Let inl := lamp_loop xl (PArray.length xl) 0 (PArray.make V false) (Zwf_well_founded 0 _).
Let cnt := cnt_loop xe m (m + m) 0 (PArray.make V 0) (Zwf_well_founded 0 _).
Let oc := off_loop cnt V 0 (PArray.make (V + 1) 0) (PArray.make V 0) (Zwf_well_founded 0 _).
Let adj := fill_loop xe m (m + m) 0 (snd oc) (PArray.make (m + m) 0)
             (Zwf_well_founded 0 _).
Let st0 := Bst ((PArray.make V false).[1 <- true]) (PArray.make V 0)
               (PArray.make V 0) (PArray.make V 0)
               ((PArray.make xn 0).[0 <- 1]) 1.
Let st := bfs_loop xe m adj (fst oc) 0 st0 (Zwf_well_founded 0 _).

Lemma M_n : (φ xn) = Z.of_N n.
Proof. unfold repr, repr_uint in Rn. pose proof (to_Z_bounded xn). lia. Qed.

Lemma M_s : (φ xs) = Z.of_N s.
Proof. unfold repr, repr_uint in Rs. pose proof (to_Z_bounded xs). lia. Qed.

Lemma M_nb : (2 <= (φ xn) <= 50000)%Z.
Proof. rewrite M_n. destruct (vi_n _ _ _ _ Hv) as [H1 H2]. lia. Qed.

Lemma M_lens : φ m = (φ xn - 1)%Z /\ Z.of_N (len a) = φ m.
Proof.
  destruct (vi_n _ _ _ _ Hv) as [H1 H2]. pose proof TrailCount as T1'.
  unfold len in *. unfold m. rewrite M_n, nat_N_Z. lia.
Qed.

Lemma GA : forall k : int, (φ k < φ m)%Z -> φ (start_at xe k) = Z.of_N (getl a (toN k)).
Proof. intros k Hk. apply Ra. unfold m in Hk. rewrite <- La. exact Hk. Qed.
Lemma GB : forall k : int, (φ k < φ m)%Z -> φ (end_at xe k) = Z.of_N (getl b (toN k)).
Proof.
  intros k Hk. apply Rb. pose proof T2 as T2'.
  unfold len in T2'. unfold m in Hk. lia.
Qed.
Lemma GD : forall k : int, (φ k < φ m)%Z -> φ (length_at xe k) = Z.of_N (getl d (toN k)).
Proof.
  intros k Hk. apply Rd. pose proof T3 as T3'.
  unfold len in T3'. unfold m in Hk. lia.
Qed.

Lemma toN_lt : forall k : int, ((φ k) < Z.of_N (len a))%Z -> (toN k < len a)%N.
Proof. intros k Hk. unfold toN. lia. Qed.

Lemma HA : forall k : int, ((φ k) < (φ m))%Z -> (1 <= (φ ((start_at xe (k)))) <= (φ xn))%Z.
Proof.
  intros k Hk. rewrite GA by exact Hk. rewrite M_n.
  pose proof M_lens as (_ & L).

  pose proof (Forall_getl _ a (toN k) Va (toN_lt k ltac:(lia))) as [I1 I2]. lia.
Qed.

Lemma HB : forall k : int, ((φ k) < (φ m))%Z -> (1 <= (φ ((end_at xe (k)))) <= (φ xn))%Z.
Proof.
  intros k Hk. rewrite GB by exact Hk. rewrite M_n.
  pose proof M_lens as (_ & L).
  pose proof T2 as T2'.
  pose proof (Forall_getl _ b (toN k) Vb ltac:(rewrite T2; apply toN_lt; lia)) as [I1 I2].
  lia.
Qed.

Lemma HD : forall k : int, ((φ k) < (φ m))%Z -> (1 <= (φ ((length_at xe (k)))) <= 100)%Z.
Proof.
  intros k Hk. rewrite GD by exact Hk.
  pose proof M_lens as (_ & L).
  pose proof T3 as T3'.
  pose proof (Forall_getl _ d (toN k) Vd ltac:(rewrite T3; apply toN_lt; lia)) as [I1 I2].
  lia.
Qed.

Lemma M_L : (φ (PArray.length xl)) = Z.of_nat (List.length l) /\
  (Z.of_nat (List.length l) <= (φ xn))%Z.
Proof.
  pose proof (repr_len_u xl l Rl) as L. split; [exact L|].
  pose proof (vi_L _ _ _ _ Hv) as VL. unfold len in VL. rewrite M_n. lia.
Qed.

Lemma GL : forall t : int, ((φ t) < (φ (PArray.length xl)))%Z ->
  (φ (xl.[t])) = Z.of_N (getl l (toN t)).
Proof.
  intros t Ht. pose proof M_L as [L _].
  exact (repr_get_u xl l Rl t ltac:(lia)).
Qed.

Lemma HL : forall t : int, ((φ t) < (φ (PArray.length xl)))%Z -> (1 <= (φ (xl.[t])) <= (φ xn))%Z.
Proof.
  intros t Ht. rewrite GL by exact Ht. rewrite M_n. pose proof M_L as [L _].
  pose proof (vi_l _ _ _ _ Hv) as VL.
  pose proof (Forall_getl _ l (toN t) VL ltac:(unfold len, toN; lia)) as [I1 I2]. lia.
Qed.

Lemma M_V : (φ V) = ((φ xn) + 1)%Z.
Proof. pose proof M_nb. unfold V. sia. Qed.

Lemma M_inl : forall x : int, ((φ x) < (φ V))%Z ->
  (inl.[x] = true <-> exists t : int, ((φ t) < (φ (PArray.length xl)))%Z /\ xl.[t] = x).
Proof.
  pose proof M_V as MV. pose proof M_nb as MB.
  assert (LB : PArray.length (PArray.make V false) = V).
  { rewrite blength_make. replace (V <=? max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec, max_length_val. lia. }
  assert (Hxl : forall t : int, ((φ t) < (φ (PArray.length xl)))%Z -> ((φ (xl.[t])) < (φ V))%Z)
    by (intros t Ht; pose proof (HL t Ht); lia).
  intros y Hy.
  apply (lamp_loop_spec xl (PArray.length xl) V Hxl _ 0 (PArray.make V false) _ eq_refl);
    [ | | | exact Hy].
  - pose proof (to_Z_bounded (PArray.length xl)). change (φ 0) with 0%Z. lia.
  - exact LB.
  - intros x Hx. rewrite bget_make. split; [discriminate|].
    intros (t & Ht & _). change (φ 0) with 0%Z in Ht. pose proof (to_Z_bounded t). lia.
Qed.

Lemma Hep : forall k : int, ((φ k) < 2 * (φ m))%Z -> (1 <= (φ (ep xe m k)) < (φ V))%Z.
Proof.
  intros k Hk. destruct (he_facts xe m xn HA HB k Hk) as (_ & _ & _ & H).
  rewrite M_V. lia.
Qed.

Lemma Hm : ((φ m) <= 100000)%Z.
Proof. pose proof M_lens as [L _]. pose proof M_nb. lia. Qed.

Lemma HVb : (1 <= (φ V) <= 100000)%Z.
Proof. rewrite M_V. pose proof M_nb. lia. Qed.

Lemma M_cnt : PArray.length cnt = V /\
  forall w : int, ((φ w) < (φ V))%Z -> (φ (cnt.[w])) = cntN xe m (K2 m) (φ w).
Proof.
  pose proof HVb as HV.
  assert (LV : PArray.length (PArray.make V 0) = V).
  { rewrite alength_make. replace (V <=? max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec, max_length_val. lia. }
  apply (cnt_loop_spec xe m V Hm Hep _ 0 (PArray.make V 0) _ eq_refl).
  - change (φ 0) with 0%Z. pose proof (to_Z_bounded (m + m)). lia.
  - exact LV.
  - intros w _. rewrite aget_make. reflexivity.
Qed.

Lemma M_off : PArray.length (fst oc) = V + 1 /\ PArray.length (snd oc) = V /\
  (forall w : int, ((φ w) <= (φ V))%Z -> (φ ((fst oc).[w])) = offZ xe m (φ w)) /\
  (forall w : int, ((φ w) < (φ V))%Z -> (φ ((snd oc).[w])) = offZ xe m (φ w)).
Proof.
  pose proof HVb as HV. destruct M_cnt as [Lc Cc].
  assert (V1 : (φ (V + 1)) = ((φ V) + 1)%Z) by sia.
  assert (LV : PArray.length (PArray.make V 0) = V).
  { rewrite alength_make. replace (V <=? max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec, max_length_val. lia. }
  assert (LV1 : PArray.length (PArray.make (V + 1) 0) = V + 1).
  { rewrite alength_make. replace (V + 1 <=? max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec, max_length_val. lia. }
  apply (off_loop_spec xe m V Hm HV cnt Lc Cc _ 0 _ _ _ eq_refl).
  - change (φ 0) with 0%Z. lia.
  - exact LV1.
  - exact LV.
  - intros w Hw. change (φ 0) with 0%Z in Hw. pose proof (to_Z_bounded w).
    replace (φ w) with 0%Z by lia. rewrite aget_make. reflexivity.
  - intros w Hw. change (φ 0) with 0%Z in Hw. pose proof (to_Z_bounded w). lia.
Qed.

Lemma M_adj :
  (forall (w sl : int), ((φ w) < (φ V))%Z ->
     ((φ ((fst oc).[w])) <= (φ sl) < (φ ((fst oc).[w + 1])))%Z ->
     ep xe m (adj.[sl]) = w /\ ((φ (adj.[sl])) < 2 * (φ m))%Z) /\
  (forall k : int, ((φ k) < 2 * (φ m))%Z -> exists sl : int,
     ((φ ((fst oc).[ep xe m k])) <= (φ sl) < (φ ((fst oc).[ep xe m k + 1])))%Z /\
     adj.[sl] = k).
Proof.
  pose proof HVb as HV. destruct M_off as (L1 & L2 & O1 & O2).
  assert (LK : PArray.length (PArray.make (m + m) 0) = m + m).
  { rewrite alength_make. replace (m + m <=? max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec, max_length_val. pose proof Hm.
    assert ((φ (m + m)) = (2 * (φ m))%Z) by sia. lia. }
  apply (fill_loop_spec xe m V Hm HV Hep (fst oc) O1 _ 0 (snd oc) _ _ eq_refl).
  - change (φ 0) with 0%Z. pose proof (to_Z_bounded (m + m)). lia.
  - exact L2.
  - exact LK.
  - intros w Hw. rewrite O2 by exact Hw. change (cntN xe m (Z.to_nat (φ 0)) (φ w)) with 0%Z.
    lia.
  - intros w sl Hw Hs. rewrite O2 in Hs by exact Hw. lia.
  - intros k Hk. change (φ 0) with 0%Z in Hk. pose proof (to_Z_bounded k). lia.
Qed.

Lemma M_HC1 : forall u sl : int, (1 <= (φ u) <= (φ xn))%Z ->
  ((φ ((fst oc).[u])) <= (φ sl) < (φ ((fst oc).[u + 1])))%Z ->
  ep xe m (adj.[sl]) = u /\ ((φ (adj.[sl])) < 2 * (φ m))%Z.
Proof. intros u sl Hu Hs. apply (proj1 M_adj); [rewrite M_V; lia | exact Hs]. Qed.

Lemma M_bfs : Inv xe m xn (tl st) st.
Proof.
  unfold st. pose proof M_lens as [Lm _].
  apply (bfs_spec xe m xn adj (fst oc) M_nb HA HB HD M_HC1 (proj2 M_adj) _ 0 st0 _ eq_refl).
  apply init_inv. exact M_nb.
Qed.

Lemma M_small : forall v : N, inter n v -> (φ (ofN v)) = Z.of_N v.
Proof.
  intros v [H1 H2]. apply phi_ofN. pose proof M_nb. rewrite M_n in *. rewrite wB_val. lia.
Qed.

Lemma toN_ofN : forall j : N, (Z.of_N j < wB)%Z -> toN (ofN j) = j.
Proof. intros j H. unfold toN. rewrite phi_ofN by exact H. lia. Qed.

Lemma ep_lo : forall j : N, (j < len a)%N ->
  ep xe m (ofN j) = ofN (getl a j) /\ oth xe m (ofN j) = ofN (getl b j).
Proof.
  intros j Hj. pose proof M_lens as (L1 & L4). pose proof M_nb.
  assert (Pj : (φ (ofN j)) = Z.of_N j) by (apply phi_ofN; rewrite wB_val; lia).
  assert (Tj : toN (ofN j) = j) by (apply toN_ofN; rewrite wB_val; lia).
  unfold ep, oth. replace (ofN j <? m) with true by (symmetry; rewrite ltb_spec; lia).
  pose proof T2 as T2'.
  pose proof (Forall_getl _ a j Va Hj) as [A1 A2].
  pose proof (Forall_getl _ b j Vb ltac:(rewrite T2; exact Hj)) as [B1 B2].
  split; apply to_Z_inj; [rewrite GA by lia | rewrite GB by lia]; rewrite Tj;
    symmetry; apply phi_ofN; rewrite wB_val; rewrite M_n in *; lia.
Qed.

Lemma ep_hi : forall j : N, (j < len a)%N ->
  ep xe m (ofN j + m) = ofN (getl b j) /\ oth xe m (ofN j + m) = ofN (getl a j).
Proof.
  intros j Hj. pose proof M_lens as (L1 & L4). pose proof M_nb.
  assert (Pj : (φ (ofN j)) = Z.of_N j) by (apply phi_ofN; rewrite wB_val; lia).
  assert (Tj : toN (ofN j) = j) by (apply toN_ofN; rewrite wB_val; lia).
  assert (Pk : (φ (ofN j + m)) = (Z.of_N j + (φ m))%Z) by (rewrite <- Pj; sia).
  assert (Ek : ofN j + m - m = ofN j).
  { apply to_Z_inj. rewrite sub_spec, Pk, Pj.
    replace (Z.of_N j + (φ m) - (φ m))%Z with (Z.of_N j) by ring.
    apply Z.mod_small. rewrite wB_val. lia. }
  unfold ep, oth. replace (ofN j + m <? m) with false
    by (symmetry; rewrite <- Bool.not_true_iff_false, ltb_spec; lia).
  rewrite Ek.
  pose proof T2 as T2'.
  pose proof (Forall_getl _ a j Va Hj) as [A1 A2].
  pose proof (Forall_getl _ b j Vb ltac:(rewrite T2; exact Hj)) as [B1 B2].
  split; apply to_Z_inj; [rewrite GB by lia | rewrite GA by lia]; rewrite Tj;
    symmetry; apply phi_ofN; rewrite wB_val; rewrite M_n in *; lia.
Qed.

Lemma M_closure : forall u : int, (1 <= (φ u) <= (φ xn))%Z -> (vis st).[u] = true ->
  forall k : int, ((φ k) < 2 * (φ m))%Z -> ep xe m k = u ->
  (vis st).[oth xe m k] = true.
Proof.
  intros u Hu Hvu k Hk Ek. pose proof M_bfs as I.
  destruct (iv_vis _ _ _ _ _ I u Hu Hvu) as (t & Ht & Ot).
  apply (iv_done _ _ _ _ _ I t Ht k Hk). rewrite Ot. exact Ek.
Qed.

Lemma M_chain : forall js u v, inter n u -> (vis st).[ofN u] = true ->
  column_chain a b u js v -> (vis st).[ofN v] = true.
Proof.
  induction js as [|j js IH]; intros u v Hu Hvu Hc.
  - cbn in Hc. subst. exact Hvu.
  - destruct Hc as [Hj [[Ea Hc]|[Eb Hc]]].
    + pose proof T2 as T2'.
      apply (IH (getl b j) v); [| | exact Hc].
      * apply (Forall_getl _ b j Vb). rewrite T2. exact Hj.
      * destruct (ep_lo j Hj) as [E1 E2]. rewrite <- E2.
        apply (M_closure (ofN u)); [rewrite M_small by exact Hu; rewrite M_n; unfold inter in Hu; lia | exact Hvu | | ].
        -- pose proof M_lens as (L1 & L4). pose proof M_nb.
           rewrite phi_ofN by (rewrite wB_val; lia). lia.
        -- rewrite E1, Ea. reflexivity.
    +
      apply (IH (getl a j) v); [| | exact Hc].
      * apply (Forall_getl _ a j Va). exact Hj.
      * destruct (ep_hi j Hj) as [E1 E2]. rewrite <- E2.
        apply (M_closure (ofN u)); [rewrite M_small by exact Hu; rewrite M_n; unfold inter in Hu; lia | exact Hvu | | ].
        -- pose proof M_lens as (L1 & L4). pose proof M_nb.
           assert (Pj : (φ (ofN j)) = Z.of_N j) by (apply phi_ofN; rewrite wB_val; lia).
           assert ((φ (ofN j + m)) = (Z.of_N j + (φ m))%Z) by (rewrite <- Pj; sia). lia.
        -- rewrite E1, Eb. reflexivity.
Qed.

Lemma M_allvis : forall v : N, inter n v -> (vis st).[ofN v] = true.
Proof.
  intros v Hvv.
  assert (H1 : inter n 1%N) by (destruct (vi_n _ _ _ _ Hv) as [H1 H2]; split; lia).
  pose proof (vi_route _ _ _ _ Hv) as Vr.
  destruct (Vr 1%N v H1 Hvv) as (js & Hc & _).
  apply (proj2 (chain_fields trails js 1%N v)) in Hc.
  apply (M_chain js 1%N v H1); [| exact Hc].
  pose proof M_bfs as I. pose proof (iv_ord _ _ _ _ _ I 0 ltac:(pose proof (iv_tl _ _ _ _ _ I); change (φ 0) with 0%Z; lia)) as [_ O1].
  rewrite (iv_o0 _ _ _ _ _ I) in O1. exact O1.
Qed.

Lemma M_tl : (φ (tl st)) = (φ xn).
Proof.
  pose proof M_bfs as I. pose proof (iv_tl _ _ _ _ _ I) as Tl. pose proof M_nb.
  enough (Z.to_nat (φ xn) <= Z.to_nat (φ (tl st)))%nat by lia.
  apply (cover_le (fun t => (φ ((ord st).[of_Z (Z.of_nat t)]))) _ 1%Z).
  intros i Hi.
  set (v := N.of_nat (S i)).
  assert (Hvv : inter n v) by (unfold v, inter; rewrite M_n in *; lia).
  destruct (iv_vis _ _ _ _ _ I (ofN v) ltac:(rewrite M_small by exact Hvv; unfold inter in Hvv; rewrite M_n; lia) (M_allvis v Hvv))
    as (t & Ht & Ot).
  exists (Z.to_nat (φ t)). split; [lia|].
  rewrite Z2Nat.id by (pose proof (to_Z_bounded t); lia). rewrite of_to_Z, Ot.
  rewrite M_small by exact Hvv. unfold v. lia.
Qed.

Lemma M_edges : forall e : int, ((φ e) < (φ m))%Z ->
  exists t : int, (0 < (φ t) < (φ (tl st)))%Z /\ (pe st).[(ord st).[t]] = e.
Proof.
  intros e He. pose proof M_bfs as I. pose proof M_tl as Tl. pose proof M_nb.
  pose proof M_lens as (L1 & _).
  set (g := fun t : nat => (φ ((pe st).[(ord st).[of_Z (Z.of_nat (S t))]]))).
  assert (Hg : forall t, (t < Z.to_nat (φ (tl st)) - 1)%nat ->
             (φ (of_Z (Z.of_nat (S t)))) = Z.of_nat (S t)).
  { intros t Ht. apply phi_ofZ. rewrite wB_val. lia. }
  destruct (pigeon_surj g (Z.to_nat (φ (tl st)) - 1) (Z.to_nat (φ m))) with (e := (φ e))
    as (t & Ht & Gt).
  - intros t Ht. unfold g.
    destruct (iv_tree _ _ _ _ _ I (of_Z (Z.of_nat (S t))) ltac:(rewrite Hg by exact Ht; lia))
      as (T1 & _).
    pose proof (to_Z_bounded ((pe st).[(ord st).[of_Z (Z.of_nat (S t))]])). lia.
  - intros t1 t2 H1 H2 E. unfold g in E. apply to_Z_inj in E.
    set (u1 := of_Z (Z.of_nat (S t1))) in *. set (u2 := of_Z (Z.of_nat (S t2))) in *.
    pose proof (Hg t1 H1) as P1. pose proof (Hg t2 H2) as P2. fold u1 in P1. fold u2 in P2.
    destruct (iv_tree _ _ _ _ _ I u1 ltac:(lia)) as (_ & R1 & (s1 & S1 & O1) & _).
    destruct (iv_tree _ _ _ _ _ I u2 ltac:(lia)) as (_ & R2 & (s2 & S2 & O2) & _).
    rewrite E in R1. unfold rel in R1, R2.
    assert (Inj := iv_inj _ _ _ _ _ I).
    destruct (Nat.eq_dec t1 t2) as [Et|Et]; [exact Et|]. exfalso.
    assert (Nw : (ord st).[u1] <> (ord st).[u2]).
    { intro F. apply Inj in F; [|lia|lia]. apply (f_equal to_Z) in F. lia. }
    destruct R1 as [[A1 B1]|[B1 A1]]; destruct R2 as [[A2 B2]|[B2 A2]].
    + apply Nw. congruence.
    + (* par u1 = u2's vertex, par u2 = u1's vertex *)
      assert (X1 : (ord st).[s1] = (ord st).[u2]) by congruence.
      assert (X2 : (ord st).[s2] = (ord st).[u1]) by congruence.
      apply Inj in X1; [|lia|lia]. apply Inj in X2; [|lia|lia].
      subst. lia.
    + assert (X1 : (ord st).[s1] = (ord st).[u2]) by congruence.
      assert (X2 : (ord st).[s2] = (ord st).[u1]) by congruence.
      apply Inj in X1; [|lia|lia]. apply Inj in X2; [|lia|lia].
      subst. lia.
    + apply Nw. congruence.
  - lia.
  - pose proof (to_Z_bounded e). lia.
  - exists (of_Z (Z.of_nat (S t))). rewrite Hg by exact Ht. split; [lia|].
    apply to_Z_inj. exact Gt.
Qed.

Definition distM (v : N) : N := toN ((dst st).[ofN v]).

Lemma toN_inter : forall x : int, (1 <= (φ x) <= (φ xn))%Z -> inter n (toN x).
Proof. intros x Hx. unfold inter, toN. rewrite M_n in Hx. lia. Qed.

Lemma edge_math : forall t : int, (0 < (φ t) < (φ (tl st)))%Z ->
  (toN ((pe st).[(ord st).[t]]) < len a)%N /\
  ((getl a (toN ((pe st).[(ord st).[t]])) = toN ((par st).[(ord st).[t]]) /\
    getl b (toN ((pe st).[(ord st).[t]])) = toN ((ord st).[t])) \/
   (getl b (toN ((pe st).[(ord st).[t]])) = toN ((par st).[(ord st).[t]]) /\
    getl a (toN ((pe st).[(ord st).[t]])) = toN ((ord st).[t]))) /\
  distM (toN ((ord st).[t])) =
    (distM (toN ((par st).[(ord st).[t]])) + getl d (toN ((pe st).[(ord st).[t]])))%N /\
  inter n (toN ((par st).[(ord st).[t]])) /\ inter n (toN ((ord st).[t])).
Proof.
  intros t Ht. pose proof M_bfs as I.
  destruct (iv_tree _ _ _ _ _ I t Ht) as (Te & R & (t' & Ht' & Ot') & Dst).
  pose proof (iv_ord _ _ _ _ _ I t ltac:(lia)) as [Iw _].
  pose proof (iv_ord _ _ _ _ _ I t' ltac:(lia)) as [Ip _]. rewrite Ot' in Ip.
  set (w := (ord st).[t]) in *. set (e := (pe st).[w]) in *. set (p := (par st).[w]) in *.
  pose proof M_lens as (_ & L4).
  split; [unfold toN; lia|].
  split.
  - unfold rel in R. destruct R as [[A B]|[B A]]; [left | right]; split.
    + apply (f_equal to_Z) in A. rewrite GA in A by exact Te. unfold toN in *. lia.
    + apply (f_equal to_Z) in B. rewrite GB in B by exact Te. unfold toN in *. lia.
    + apply (f_equal to_Z) in B. rewrite GB in B by exact Te. unfold toN in *. lia.
    + apply (f_equal to_Z) in A. rewrite GA in A by exact Te. unfold toN in *. lia.
  - split; [|split; apply toN_inter; assumption].
    unfold distM. rewrite !ofN_toN. rewrite GD in Dst by exact Te.
    pose proof (to_Z_bounded ((dst st).[p])). unfold toN in *. lia.
Qed.

Lemma J_lb : len b = len a.
Proof. pose proof T2 as T2'. exact T2. Qed.

Lemma J_ld : len d = len a.
Proof. pose proof T3 as T3'. exact T3. Qed.

Lemma J_d : forall j, (j < len a)%N -> (1 <= getl d j)%N.
Proof.
  intros j Hj. pose proof T3 as T3'.
  apply (Forall_getl _ d j Vd). rewrite T3. exact Hj.
Qed.

Lemma J_edge : forall j, (j < len a)%N ->
  distM (getl b j) = (distM (getl a j) + getl d j)%N \/
  distM (getl a j) = (distM (getl b j) + getl d j)%N.
Proof.
  intros j Hj. pose proof M_lens as (_ & L4). pose proof M_nb.
  assert (Pj : (φ (ofN j)) = Z.of_N j) by (apply phi_ofN; rewrite wB_val; lia).
  destruct (M_edges (ofN j) ltac:(lia)) as (t & Ht & Et).
  destruct (edge_math t Ht) as (_ & Hor & Hd' & _).
  rewrite Et, toN_ofN in Hor, Hd' by (rewrite wB_val; lia).
  destruct Hor as [[A B]|[B A]]; rewrite A, B; [left | right]; exact Hd'.
Qed.

Lemma J_d1 : distM 1%N = 0%N.
Proof.
  unfold distM. pose proof M_bfs as I. change (ofN 1%N) with 1.
  rewrite (iv_d1 _ _ _ _ _ I). reflexivity.
Qed.

Lemma J_up : forall v, inter n v -> v <> 1%N -> exists e p,
  (e < len a)%N /\ inter n p /\
  ((getl a e = p /\ getl b e = v) \/ (getl b e = p /\ getl a e = v)) /\
  distM v = (distM p + getl d e)%N.
Proof.
  intros v Hvv Hv1. pose proof M_bfs as I.
  destruct (iv_vis _ _ _ _ _ I (ofN v)
              ltac:(rewrite M_small by exact Hvv; unfold inter in Hvv; rewrite M_n; lia)
              (M_allvis v Hvv)) as (t & Ht & Ot).
  assert (Ht0 : (0 < (φ t))%Z).
  { destruct (Z.eq_dec (φ t) 0) as [E|E]; [|pose proof (to_Z_bounded t); lia].
    exfalso. apply Hv1. assert (t = 0) by (apply to_Z_inj; exact E). subst t.
    rewrite (iv_o0 _ _ _ _ _ I) in Ot. apply (f_equal to_Z) in Ot.
    rewrite M_small in Ot by exact Hvv. change (φ 1) with 1%Z in Ot. lia. }
  destruct (edge_math t ltac:(lia)) as (He & Hor & Hd' & Hp & _).
  rewrite Ot in Hor, Hd'. unfold ofN in Hor, Hd' at 1.
  assert (Tv : toN (ofN v) = v) by (apply toN_ofN; pose proof M_nb; rewrite M_n in *;
    unfold inter in Hvv; rewrite wB_val; lia).
  unfold ofN in Tv. rewrite Tv in Hor, Hd'.
  exists (toN ((pe st).[(ord st).[t]])), (toN ((par st).[(ord st).[t]])).
  split; [exact He|]. split; [exact Hp|]. rewrite Ot. split; [exact Hor | exact Hd'].
Qed.

Lemma nodup_choice : forall (A B : Type) (g1 g2 f : A -> B) (ms : list A),
  NoDup (map g1 ms ++ map g2 ms) ->
  (forall x, In x ms -> f x = g1 x \/ f x = g2 x) -> NoDup (map f ms).
Proof.
  intros A B g1 g2 f ms. induction ms as [|x r IH]; intros ND Hf; [constructor|].
  cbn [map app] in ND. apply NoDup_cons_iff in ND. destruct ND as [N1 ND].
  apply NoDup_remove in ND. destruct ND as [ND N2].
  cbn [map]. apply NoDup_cons.
  - intro F. apply in_map_iff in F. destruct F as (y & Ey & Iy).
    assert (Hy : In (f y) (map g1 r ++ map g2 r)).
    { apply in_or_app. destruct (Hf y (or_intror Iy)) as [E|E]; rewrite E;
        [left | right]; apply in_map; exact Iy. }
    rewrite Ey in Hy. destruct (Hf x (or_introl eq_refl)) as [E|E]; rewrite E in Hy.
    + apply N1. apply in_app_or in Hy. apply in_or_app.
      destruct Hy as [Hy|Hy]; [left; exact Hy | right; right; exact Hy].
    + apply N2. exact Hy.
  - apply IH; [exact ND|]. intros y Iy. apply Hf. right. exact Iy.
Qed.

Lemma NoDup_toN : forall l0 : list int, NoDup l0 -> NoDup (map toN l0).
Proof.
  intros l0 H. apply NoDup_map_NoDup_ForallPairs; [|exact H].
  intros x y _ _ E. apply toN_inj. exact E.
Qed.

Lemma impl_eq : joggers_impl xn xs xe xl =
  sweep_loop xs inl (ord st) (par st) (dst st) (tl st - 1) (PArray.make V false) 0
    (Zwf_well_founded 0 _).
Proof. reflexivity. Qed.

Lemma M_sweep : exists chf ms,
  SInv xs inl (ord st) (par st) (dst st) (tl st) xn 0 chf
    (sweep_loop xs inl (ord st) (par st) (dst st) (tl st - 1) (PArray.make V false) 0
       (Zwf_well_founded 0 _)) ms.
Proof.
  pose proof M_bfs as I. pose proof (iv_tl _ _ _ _ _ I) as Tl.
  assert (HO : forall t : int, ((φ t) < (φ (tl st)))%Z -> (1 <= (φ ((ord st).[t])) <= (φ xn))%Z)
    by (intros t Ht; apply (iv_ord _ _ _ _ _ I t Ht)).
  assert (HP : forall t : int, (0 < (φ t) < (φ (tl st)))%Z ->
     exists t' : int, ((φ t') < (φ t))%Z /\ (ord st).[t'] = (par st).[(ord st).[t]])
    by (intros t Ht; apply (iv_tree _ _ _ _ _ I t Ht)).
  apply (sweep_spec xs inl (ord st) (par st) (dst st) (tl st) xn M_nb Tl HO
           (iv_inj _ _ _ _ _ I) HP (iv_db _ _ _ _ _ I) _ (tl st - 1) _ 0 [] _ eq_refl).
  apply sweep_init; [exact M_nb|]. sia.
Qed.

Lemma Linl1 : forall x : int, (1 <= (φ x) <= (φ xn))%Z -> inl.[x] = true -> In (toN x) l.
Proof.
  intros x Hx Hi. apply M_inl in Hi; [|rewrite M_V; lia].
  destruct Hi as (t & Ht & Et). pose proof (GL t Ht) as G. rewrite Et in G.
  assert (E : toN x = getl l (toN t)) by (unfold toN in *; lia).
  rewrite E. unfold getl, Prelude.get. apply nth_In.
  pose proof M_L as [L _]. unfold toN. lia.
Qed.

Lemma Linl2 : forall x : int, (1 <= (φ x) <= (φ xn))%Z -> In (toN x) l -> inl.[x] = true.
Proof.
  intros x Hx Hin. apply In_nth with (d := 0%N) in Hin. destruct Hin as (k & Hk & Ek).
  pose proof M_L as [L1 L2]. pose proof M_nb.
  apply M_inl; [rewrite M_V; lia|].
  exists (of_Z (Z.of_nat k)).
  assert (Pk : (φ (of_Z (Z.of_nat k))) = Z.of_nat k) by (apply phi_ofZ; rewrite wB_val; lia).
  split; [lia|].
  apply to_Z_inj. rewrite GL by lia. unfold getl, Prelude.get.
  replace (N.to_nat (toN (of_Z (Z.of_nat k)))) with k by (unfold toN; lia).
  rewrite Ek. unfold toN. pose proof (to_Z_bounded x). lia.
Qed.

Theorem M_correct : exists o : N,
  repr (joggers_impl xn xs xe xl : uint) o /\ joggers_columns_spec n s a b d l o.
Proof.
  pose proof M_bfs as I. pose proof M_tl as Tl. pose proof M_nb as Nb.
  pose proof M_lens as (Lm & Lmath).
  destruct M_sweep as (chf & ms & SI). rewrite impl_eq.
  set (c := sweep_loop xs inl (ord st) (par st) (dst st) (tl st - 1) (PArray.make V false) 0
              (Zwf_well_founded 0 _)) in *.
  exists (toN c). split; [reflexivity|].
  destruct SI as [Lc Ch ND Cc Ci Pos Ok Cov].
  change (φ 0) with 0%Z in Pos, Cov.
  set (P := par st) in *. set (O := ord st) in *.
  assert (Ord : forall t : int, ((φ t) < (φ (tl st)))%Z -> (1 <= (φ (O.[t])) <= (φ xn))%Z)
    by (intros t Ht; apply (iv_ord _ _ _ _ _ I t Ht)).
  assert (ParR : forall t : int, (0 < (φ t) < (φ (tl st)))%Z -> (1 <= (φ (P.[O.[t]])) <= (φ xn))%Z).
  { intros t Ht. destruct (iv_tree _ _ _ _ _ I t Ht) as (_ & _ & (t' & Ht' & Ot') & _).
    fold O P in Ot'. rewrite <- Ot'. apply Ord. lia. }
  set (xs' := map (fun x => toN (P.[x])) ms).
  assert (Hlit : forall x : int, (1 <= (φ x) <= (φ xn))%Z -> lit inl chf x = true ->
            In (toN x) l \/ In (toN x) xs').
  { intros x Hx Hl. unfold lit in Hl. apply Bool.orb_true_iff in Hl. destruct Hl as [Hl|Hl].
    - left. apply Linl1; assumption.
    - right. apply Ch in Hl; [|lia]. unfold xs'. rewrite <- map_map with (f := fun y => P.[y]).
      apply in_map. exact Hl. }
  assert (Hus : forall x : int, used_m xs P (dst st) x <->
            (2 * distM (toN (P.[x])) < s)%N).
  { intros x. unfold used_m, distM. rewrite ofN_toN. rewrite M_s.
    pose proof (to_Z_bounded ((dst st).[P.[x]])). unfold toN. lia. }
  split.
  - exists xs'. split; [split|split].
    + unfold xs'. rewrite <- map_map with (f := fun y => P.[y]).
      apply NoDup_toN. apply NoDup_app_remove_l in ND. exact ND.
    + unfold xs'. apply Forall_forall. intros v Hin. apply in_map_iff in Hin.
      destruct Hin as (x & <- & Hx). destruct (Pos x Hx) as (t & Ht & <-).
      apply toN_inter. apply ParR. exact Ht.
    + intros j Hj Hu.
      assert (Pj : (φ (ofN j)) = Z.of_N j) by (apply phi_ofN; rewrite wB_val; lia).
      destruct (M_edges (ofN j) ltac:(lia)) as (t & Ht & Et).
      destruct (edge_math t Ht) as (_ & Hor & Hd' & _ & _).
      fold O P in Hor, Hd'. fold O in Et. rewrite Et, toN_ofN in Hor, Hd' by (rewrite wB_val; lia).
      pose proof (used_nec s a b d distM J_lb J_ld J_d J_edge J_d1 j _ _ Hj Hor Hd' Hu) as U.
      apply Hus in U.
      unfold Prelude.lit.
      destruct (Cov t Ht U) as [L|L].
      * apply Hlit in L; [|apply Ord; lia].
        destruct Hor as [[A B]|[B A]]; rewrite A, B; [right | left]; exact L.
      * apply Hlit in L; [|apply ParR; exact Ht].
        destruct Hor as [[A B]|[B A]]; rewrite A, B; [left | right]; exact L.
    + unfold xs', len. rewrite length_map. unfold toN. rewrite Cc. lia.
  - intros ys [NDy Fy] Sy.
    assert (Hcl : forall x, In x ms -> In (toN x) ys \/ In (toN (P.[x])) ys).
    { intros x Hx. destruct (Pos x Hx) as (t & Ht & Ot).
      destruct (edge_math t Ht) as (Hj & Hor & Hd' & Hp & Hc).
      fold O P in Hj, Hor, Hd', Hp, Hc. rewrite Ot in Hj, Hor, Hd', Hp, Hc.
      destruct (Ok x Hx) as (I1 & I2 & U).
      apply Hus in U.
      assert (Hs1 : (1 <= s)%N) by (exact (proj1 (vi_s _ _ _ _ Hv))).
      pose proof (used_suf n s a b d distM J_lb J_ld J_d J_d1 J_up _ _ _ Hj Hor Hp Hs1 U)
        as Hu.
      pose proof (Sy _ Hj Hu) as Hlit2.
      assert (Nx : ~ In (toN x) l).
      { intro F. apply Linl2 in F; [congruence|]. rewrite <- Ot. apply Ord. lia. }
      assert (Np : ~ In (toN (P.[x])) l).
      { intro F. apply Linl2 in F; [congruence|]. rewrite <- Ot. apply ParR. exact Ht. }
      unfold Prelude.lit in Hlit2.
      destruct Hor as [[A B]|[B A]]; rewrite A, B in Hlit2;
        destruct Hlit2 as [[H|H]|[H|H]];
        first [ exfalso; solve [auto] | left; exact H | right; exact H ]. }
    set (f := fun x => if in_dec N.eq_dec (toN x) ys then toN x else toN (P.[x])).
    assert (Hf : NoDup (map f ms)).
    { apply (nodup_choice _ _ toN (fun x => toN (P.[x])) f ms).
      - rewrite <- map_map with (f := fun y => P.[y]). rewrite <- map_app.
        apply NoDup_toN. exact ND.
      - intros x _. unfold f. destruct (in_dec N.eq_dec (toN x) ys); [left | right]; reflexivity. }
    assert (Hi : incl (map f ms) ys).
    { intros v Hin. apply in_map_iff in Hin. destruct Hin as (x & <- & Hx). unfold f.
      destruct (in_dec N.eq_dec (toN x) ys) as [Y|Y]; [exact Y|].
      destruct (Hcl x Hx) as [Z|Z]; [contradiction | exact Z]. }
    pose proof (NoDup_incl_length Hf Hi) as Le. rewrite length_map in Le.
    unfold len. unfold toN. rewrite Cc. lia.
Qed.

End Main.

(* ------------------------------------------------------------------ *)
(* The spec's items, at top level                                      *)
(* ------------------------------------------------------------------ *)

Definition joggers : uint -> uint -> trail_array -> array uint -> uint := joggers_impl.
Elpi complexity joggers.
Definition joggers_correct :
  forall (n s : N) (trails : list trail_record) (lamps : list N)
    (xn xs : uint) (xe : array (uint * uint * uint)) (xl : array uint),
  valid_input n s trails lamps -> repr xn n -> repr xs s -> repr xe trails -> repr xl lamps ->
  exists o : N, repr (joggers xn xs xe xl) o /\ joggers_spec n s trails lamps o.
Proof.
  intros n s trails lamps xn xs xe xl Hv Rn Rs Re Rl.
  unfold joggers.
  enough (exists o, repr (joggers_impl xn xs xe xl) o /\ joggers_columns_spec n s (map trail_start trails) (map trail_end trails) (map trail_length trails) lamps o)
    as (o & R & S) by (exists o; split; [exact R|now apply result_fields]).
  trail_fields xe trails Re. eapply M_correct; eassumption.
Qed.

(* ------------------------------------------------------------------ *)
(* Cost                                                                *)
(* ------------------------------------------------------------------ *)

(* Each loop is bounded on its cost twin by strong induction on a nat
   bound of its measure (the Acc proof destructed so that cost_simpl
   unfolds the fix once, cost_destruct on the tests), the callees' bounds
   generalized in their callers' goals (the twins are kept folded by
   `simpl never`).  cbn must never meet φ of a variable: gap, Phi, zn and
   Uint63.to_Z itself (the Acc index of sweep_loop is φ i) are
   `simpl never` here.

   - lamp/cnt/off/fill loops: linear in their gap (40, 60 per step);
   - scan_loop over the slots i .. hi of one intersection: <= gap * 200 + 20;
   - bfs_loop, amortised with the potential Phi = unv + qs: unv is the sum
     of deg v + 1 over the unvisited intersections v, qs the same sum over
     the queue slots h .. tl - 1 (deg v = off.[v+1] - off.[v]).  A push
     moves the weight of w from unv to qs (Phi unchanged by a scan,
     scan_pot), a pop removes deg u + 1 from qs and pays for the scan of
     u (bfs_step_pot): bfs <= Phi * 300 + 20;
   - initially Phi = sum over v = 0 .. n of (deg v + 1) <= 2 m + n + 1
     (Phi_init: the CSR offsets telescope to at most 2 m);
   - sweep_loop from i: <= φ i * 100 + 20, with i = tl - 1 = n - 1;
   - joggers <= 1000 * (n + m + L + 1): c1 = 1000, c2 = 0. *)

#[local] Arguments gap : simpl never.
#[local] Arguments Uint63.to_Z : simpl never.

(* The potential of the traversal. *)
Definition dg (off : array int) (v : int) : Z := Z.max 0 (φ off.[v + 1] - φ off.[v]).
Definition ofn (k : nat) : int := of_Z (Z.of_nat k).
Definition unv (off : array int) (n : int) (vs : array bool) : Z :=
  sumN (fun k => if vs.[ofn k] then 0 else dg off (ofn k) + 1)%Z (Z.to_nat (φ n) + 1).
Definition qs (off : array int) (h : int) (os : array int) (t : int) : Z :=
  sumN (fun k => if (φ h <=? Z.of_nat k)%Z then dg off os.[ofn k] + 1 else 0)%Z (Z.to_nat (φ t)).
Definition Phi (off : array int) (n h : int) (st : bst) : Z :=
  (unv off n (vis st) + qs off h (ord st) (tl st))%Z.

Lemma sumN_upd : forall f g k k0, (k0 < k)%nat -> (forall i, (i < k)%nat -> i <> k0 -> f i = g i) ->
  sumN g k = (sumN f k - f k0 + g k0)%Z.
Proof.
  intros f g k k0 Hk E. induction k as [|k IH]; [lia|]. simpl.
  destruct (Nat.eq_dec k k0) as [->|Ne].
  - rewrite (sumN_ext g f) by (intros i Hi; symmetry; apply E; lia). lia.
  - rewrite IH by (try lia; intros; apply E; lia). rewrite (E k ltac:(lia) Ne). lia.
Qed.

Lemma dg_nonneg off v : (0 <= dg off v)%Z.
Proof. unfold dg. lia. Qed.

Lemma unv_nonneg off n vs : (0 <= unv off n vs)%Z.
Proof. unfold unv. apply sumN_nonneg. intros i. destruct (vs.[ofn i]); pose proof (dg_nonneg off (ofn i)); lia. Qed.

Lemma qs_nonneg off h os t : (0 <= qs off h os t)%Z.
Proof. unfold qs. apply sumN_nonneg. intros i. destruct (_ <=? _)%Z; pose proof (dg_nonneg off os.[ofn i]); lia. Qed.

Lemma Phi_nonneg off n h st : (0 <= Phi off n h st)%Z.
Proof. unfold Phi. pose proof (unv_nonneg off n (vis st)). pose proof (qs_nonneg off h (ord st) (tl st)). lia. Qed.

Lemma phi_ofn k : (Z.of_nat k < wB)%Z -> φ (ofn k) = Z.of_nat k.
Proof. intros H. unfold ofn. rewrite of_Z_spec. apply Z.mod_small. lia. Qed.

Lemma ofn_phi (w : int) : ofn (Z.to_nat (φ w)) = w.
Proof. unfold ofn. pose proof (to_Z_bounded w). rewrite Z2Nat.id by lia. apply of_to_Z. Qed.

Lemma ofn_neq (w : int) k : (Z.of_nat k < wB)%Z -> k <> Z.to_nat (φ w) -> ofn k <> w.
Proof. intros H Ne E. apply Ne. rewrite <- E. rewrite phi_ofn by exact H. lia. Qed.

(* pushing an unvisited w moves its weight from unv to qs *)
Lemma unv_push off n (vs : array bool) (w : int) :
  (1 <= φ w <= φ n)%Z -> (φ n <= 50000)%Z -> PArray.length vs = n + 1 -> vs.[w] = false ->
  (unv off n vs.[w <- true] = unv off n vs - (dg off w + 1))%Z.
Proof.
  intros Hw Hn Lv Vw. unfold unv.
  pose proof (to_Z_bounded n) as Bn.
  rewrite (sumN_upd (fun k => if vs.[ofn k] then 0 else dg off (ofn k) + 1)%Z _ _ (Z.to_nat (φ w))).
  - rewrite ofn_phi, Vw, bget_set_same; [lia|]. rewrite Lv, ltb_spec. sia.
  - lia.
  - intros i Hi Ne.
    rewrite bget_set_other; [reflexivity|]. intro F. symmetry in F. revert F.
    apply ofn_neq; [rewrite wB_val; lia | exact Ne].
Qed.

Lemma sumN_S f k : sumN f (S k) = (sumN f k + f k)%Z.
Proof. reflexivity. Qed.

Lemma succ_phi (t u : int) : (φ t < φ u)%Z -> φ (t + 1) = (φ t + 1)%Z.
Proof.
  intros H. rewrite add_spec. change (φ 1) with 1%Z. apply Z.mod_small.
  pose proof (to_Z_bounded u). pose proof (to_Z_bounded t). lia.
Qed.

Lemma qs_push off h (os : array int) (t w n : int) :
  (φ h <= φ t)%Z -> PArray.length os = n -> (φ t < φ n)%Z ->
  (qs off h os.[t <- w] (t + 1) = qs off h os t + (dg off w + 1))%Z.
Proof.
  intros Hh Lo Ht. rewrite <- Lo in Ht. unfold qs.
  pose proof (to_Z_bounded (PArray.length os)). pose proof (to_Z_bounded t).
  pose proof (succ_phi t _ Ht) as E1.
  assert (E : Z.to_nat (φ (t + 1)) = S (Z.to_nat (φ t))) by (rewrite E1; clear E1; lia).
  clear E1.
  rewrite E, sumN_S. apply (f_equal2 Z.add).
  - apply sumN_ext. intros i Hi. rewrite aget_set_other; [reflexivity|].
    intro F. symmetry in F. revert F. apply ofn_neq; [clear E; lia | clear E; lia].
  - rewrite ofn_phi. rewrite aget_set_same by (rewrite ltb_spec; clear E; lia).
    replace (φ h <=? Z.of_nat (Z.to_nat (φ t)))%Z with true by (symmetry; apply Z.leb_le; clear E; lia). reflexivity.
Qed.

Lemma qs_pop off h (os : array int) (t : int) :
  (φ h < φ t)%Z ->
  (qs off (h + 1) os t = qs off h os t - (dg off os.[h] + 1))%Z.
Proof.
  intros Hh. unfold qs.
  pose proof (to_Z_bounded t). pose proof (to_Z_bounded h).
  rewrite (succ_phi h t Hh).
  rewrite (sumN_upd (fun k => if (φ h <=? Z.of_nat k)%Z then dg off os.[ofn k] + 1 else 0)%Z _ _ (Z.to_nat (φ h))).
  - rewrite ofn_phi.
    replace (φ h <=? Z.of_nat (Z.to_nat (φ h)))%Z with true by (symmetry; apply Z.leb_le; lia).
    replace (φ h + 1 <=? Z.of_nat (Z.to_nat (φ h)))%Z with false by (symmetry; apply Z.leb_gt; lia).
    lia.
  - lia.
  - intros i Hi Ne.
    destruct (Z.leb_spec (φ h) (Z.of_nat i)); destruct (Z.leb_spec (φ h + 1) (Z.of_nat i)); try reflexivity; lia.
Qed.

Section Pot.
Variables (xe : trail_array) (m n : int) (adj off : array int).
Hypothesis Hn : (2 <= (φ n) <= 50000)%Z.
Hypothesis HA : forall k : int, ((φ k) < (φ m))%Z -> (1 <= (φ ((start_at xe (k)))) <= (φ n))%Z.
Hypothesis HB : forall k : int, ((φ k) < (φ m))%Z -> (1 <= (φ ((end_at xe (k)))) <= (φ n))%Z.
Hypothesis HD : forall k : int, ((φ k) < (φ m))%Z -> (1 <= (φ ((length_at xe (k)))) <= 100)%Z.
Hypothesis HC1 : forall u sl : int, (1 <= (φ u) <= (φ n))%Z ->
  ((φ (off.[u])) <= (φ sl) < (φ (off.[u + 1])))%Z ->
  ep xe m (adj.[sl]) = u /\ ((φ (adj.[sl])) < 2 * (φ m))%Z.

Lemma scan_pot : forall h u du hi z i st H,
  gap hi i = z -> Inv xe m n h st -> ((φ h) < (φ (tl st)))%Z ->
  (ord st).[h] = u ->
  (dst st).[u] = du -> hi = off.[u + 1] -> ((φ (off.[u])) <= (φ i))%Z ->
  Phi off n h (scan_loop xe m adj u du hi i st H) = Phi off n h st.
Proof.
  intros h u du hi z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i st H Hz Hinv Hh Hu Hdu Hhi Hi.
  rewrite scan_loop_eq. destruct (bdec (i <? hi)) as [Hk|Hk]; [|reflexivity].
  pose proof Hk as Hk'. rewrite ltb_spec in Hk'.
  assert (Hi1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
  pose proof (iv_ord _ _ _ h st Hinv h Hh) as [Hu1 Hvu]. rewrite Hu in Hu1, Hvu.
  destruct (HC1 u i Hu1 ltac:(subst hi; lia)) as [Hep Hk2].
  destruct (he_facts xe m n HA HB (adj.[i]) Hk2) as (He & Hrel & Hw & _).
  rewrite Hep in Hrel.
  cbv zeta.
  destruct st as [V0 D0 P0 E0 O0 T0]. cbn [vis dst par pe ord tl] in *.
  destruct (V0.[oth xe m (adj.[i])]) eqn:Hv.
  - eapply IH; [ | reflexivity | exact Hinv | exact Hh | exact Hu | exact Hdu | exact Hhi | lia ].
    rewrite <- Hz. apply dec_step. exact Hk.
  - set (w := oth xe m (adj.[i])) in *.
    set (e := eid m (adj.[i])) in *.
    pose proof (push_inv xe m n Hn HD h V0 D0 P0 E0 O0 T0 u du w e Hinv Hh Hu Hdu Hw Hv He Hrel)
      as Hinv'.
    pose proof (iv_lv _ _ _ h _ Hinv) as Lv. pose proof (iv_lo _ _ _ h _ Hinv) as Lo.
    pose proof (iv_tl _ _ _ h _ Hinv) as Tl.
    pose proof (iv_tl _ _ _ h _ Hinv') as Tl'.
    cbn [vis ord tl] in Lv, Lo, Tl, Tl'.
    assert (Huw : u <> w) by (intro F; rewrite F in Hvu; congruence).
    assert (HT1 : (φ (T0 + 1)) = ((φ T0) + 1)%Z) by sia.
    rewrite (IH (gap hi (i + 1))); [ | | reflexivity | exact Hinv' | | | | exact Hhi | lia ];
      cbn [vis dst par pe ord tl].
    + unfold Phi. cbn [vis ord tl].
      rewrite unv_push by (try exact Hw; try lia; exact Lv).
      rewrite (qs_push _ _ _ _ _ n); [lia | lia | exact Lo | lia].
    + rewrite <- Hz. apply dec_step. exact Hk.
    + lia.
    + rewrite aget_set_other by (apply neq_lt; lia). exact Hu.
    + rewrite aget_set_other by (intro F; apply Huw; symmetry; exact F). exact Hdu.
Qed.
Hypothesis HC2 : forall k : int, ((φ k) < 2 * (φ m))%Z -> exists sl : int,
  ((φ (off.[ep xe m k])) <= (φ sl) < (φ (off.[ep xe m k + 1])))%Z /\ adj.[sl] = k.

Lemma bfs_step_pot : forall h st,
  Inv xe m n h st -> ((φ h) < (φ (tl st)))%Z ->
  let u := (ord st).[h] in
  let r := scan_loop xe m adj u ((dst st).[u]) off.[u + 1] off.[u] st
             (Zwf_well_founded 0 (gap off.[u + 1] off.[u])) in
  Inv xe m n (h + 1) r /\
  (Phi off n (h + 1) r + Z.max 0 (φ off.[u + 1] - φ off.[u]) + 1 = Phi off n h st)%Z.
Proof.
  intros h st Hinv Hh u r.
  destruct (scan_spec xe m n adj off Hn HA HB HD HC1 h u ((dst st).[u]) (off.[u + 1]) _ (off.[u]) st
              (Zwf_well_founded 0 (gap (off.[u + 1]) (off.[u])))
              eq_refl Hinv Hh eq_refl eq_refl eq_refl ltac:(lia)
              ltac:(intros; lia)) as (Hi' & Hh' & Hu' & _ & Hsl).
  fold r in Hi', Hh', Hu', Hsl.
  split.
  - eapply inv_next; eassumption.
  - pose proof (scan_pot h u ((dst st).[u]) (off.[u + 1]) _ (off.[u]) st
              (Zwf_well_founded 0 (gap (off.[u + 1]) (off.[u])))
              eq_refl Hinv Hh eq_refl eq_refl eq_refl ltac:(lia)) as P.
    fold r in P. rewrite <- P. unfold Phi.
    rewrite (qs_pop off h (ord r) (tl r) Hh').
    rewrite Hu'. unfold dg. lia.
Qed.
End Pot.

Lemma sumN_tele (F : Z -> Z) K :
  sumN (fun k => F (Z.of_nat k + 1) - F (Z.of_nat k))%Z K = (F (Z.of_nat K) - F 0)%Z.
Proof.
  induction K as [|K IH]; [cbn; lia|]. rewrite sumN_S, IH. rewrite Nat2Z.inj_succ. unfold Z.succ. lia.
Qed.

Lemma Phi_init (off : array int) (n : int) (F : Z -> Z) (M : Z) :
  (2 <= φ n <= 50000)%Z ->
  (forall w1 w2, (w1 <= w2)%Z -> (F w1 <= F w2)%Z) ->
  (forall w : int, (φ w <= φ n + 1)%Z -> φ off.[w] = F (φ w)) ->
  (0 <= F 0)%Z -> (F (φ n + 1) <= M)%Z ->
  (Phi off n 0%uint63 (Bst ((PArray.make (n + 1)%uint63 false).[1%uint63 <- true]) (PArray.make (n + 1)%uint63 0%uint63)
                 (PArray.make (n + 1)%uint63 0%uint63) (PArray.make (n + 1)%uint63 0%uint63)
                 ((PArray.make n 0%uint63).[0%uint63 <- 1%uint63]) 1%uint63) <= M + φ n + 1)%Z.
Proof.
  intros Hn Fm Ho F0 FM.
  assert (N1 : φ (n + 1) = (φ n + 1)%Z) by (apply (succ_phi n max_int); change (φ max_int) with (wB - 1)%Z; rewrite wB_val; lia).
  assert (LB : PArray.length (PArray.make (n + 1) false) = n + 1).
  { rewrite blength_make. replace (n + 1 <=? max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec, max_length_val. lia. }
  assert (LN : PArray.length (PArray.make n 0) = n).
  { rewrite alength_make. replace (n <=? max_length) with true; [reflexivity|].
    symmetry. rewrite leb_spec, max_length_val. lia. }
  unfold Phi. cbn [vis ord tl].
  rewrite unv_push; [ | change (φ 1) with 1%Z; lia | lia | exact LB | apply bget_make ].
  assert (Q : qs off 0 ((PArray.make n 0).[0 <- 1]) 1 = (dg off 1 + 1)%Z).
  { unfold qs. change (Z.to_nat (φ 1)) with 1%nat. rewrite sumN_S. cbn [sumN].
    change (ofn 0) with 0. rewrite aget_set_same.
    - change (φ 0 <=? Z.of_nat 0)%Z with true. lia.
    - rewrite LN, ltb_spec. change (φ 0) with 0%Z. lia. }
  rewrite Q.
  assert (U : unv off n (PArray.make (n + 1) false) =
     sumN (fun k => F (Z.of_nat k + 1) - F (Z.of_nat k) + 1)%Z (Z.to_nat (φ n) + 1)).
  { unfold unv. apply sumN_ext. intros i Hi. rewrite bget_make.
    unfold dg. 
    assert (Pi : φ (ofn i) = Z.of_nat i) by (apply phi_ofn; rewrite wB_val; lia).
    assert (Pi1 : φ (ofn i + 1) = (Z.of_nat i + 1)%Z).
    { rewrite (succ_phi (ofn i) max_int). - lia. - change (φ max_int) with (wB - 1)%Z. rewrite wB_val. lia. }
    rewrite (Ho (ofn i + 1)) by lia. rewrite (Ho (ofn i)) by lia. rewrite Pi, Pi1.
    pose proof (Fm (Z.of_nat i) (Z.of_nat i + 1)%Z ltac:(lia)). lia. }
  rewrite U, sumN_add, sumN_tele.
  assert (C : sumN (fun _ => 1%Z) (Z.to_nat (φ n) + 1) = Z.of_nat (Z.to_nat (φ n) + 1)).
  { generalize (Z.to_nat (φ n) + 1)%nat. intros K. induction K as [|K IH]; [reflexivity|].
    rewrite sumN_S, IH. lia. }
  rewrite C.
  replace (Z.of_nat (Z.to_nat (φ n) + 1)) with (φ n + 1)%Z by lia.
  pose proof (dg_nonneg off 1). lia.
Qed.

From Stdlib Require Import ssreflect.

Lemma bdec_time b (w : bool_cost stepsCM b) : (cost (bdec_cost stepsCM b w) <= 2)%nat.
Proof. destruct w; cbn; lia. Qed.

Ltac abstract_trail xe xeC i :=
  let w := fresh "trailC" in let row := fresh "trail" in
  set (w := array_element xeC i) in *; clearbody w;
  set (row := @PArray.get (uint * uint * uint) xe i) in *;
  change (prod_cost stepsCM (uint * uint)
    (prod_cost stepsCM uint (int_cost stepsCM) uint (int_cost stepsCM))
    uint (int_cost stepsCM) row) in w;
  clearbody row; destruct w as [ab abC d dC]; destruct abC;
  unfold fst_cost, snd_cost;
  cbn [extract pure step bind m_case projT1 projT2 fst snd cost] in *;
  cost_simpl.

Lemma start_at_time xe xeC i iC : (cost (extract (start_at_cost stepsCM xe xeC) i iC) <= 12)%nat.
Proof. unfold start_at_cost; cost_simpl; abstract_trail xe xeC i; lia. Qed.
Lemma end_at_time xe xeC i iC : (cost (extract (end_at_cost stepsCM xe xeC) i iC) <= 12)%nat.
Proof. unfold end_at_cost; cost_simpl; abstract_trail xe xeC i; lia. Qed.
Lemma length_at_time xe xeC i iC : (cost (extract (length_at_cost stepsCM xe xeC) i iC) <= 12)%nat.
Proof. unfold length_at_cost; cost_simpl; abstract_trail xe xeC i; lia. Qed.

Ltac abstract_bound_charge H charge :=
  cost_align H;
  let C := fresh "n" in set (C := charge) in *; clearbody C.

Ltac gen_trail := repeat match goal with |- context [@cost ?T ?X] =>
  let B := lazymatch X with
  | extract (start_at_cost stepsCM ?a ?aC) ?i ?iC => constr:(start_at_time a aC i iC)
  | extract (end_at_cost stepsCM ?a ?aC) ?i ?iC => constr:(end_at_time a aC i iC)
  | extract (length_at_cost stepsCM ?a ?aC) ?i ?iC => constr:(length_at_time a aC i iC)
  end in
  let H := fresh in pose proof (B : (@cost T X <= 12)%nat) as H;
  abstract_bound_charge H (@cost T X)
  end.

Lemma ep_time xe xeC m mC k kC :
  (cost (extract (extract (ep_cost stepsCM xe xeC) m mC) k kC) <= 25)%nat.
Proof.
  unfold ep_cost. cost_simpl. cost_destruct (k <? m); cost_simpl; gen_trail.
  - change (6 + n <= 25)%nat; lia.
  - change (9 + n <= 25)%nat; lia.
Qed.
Lemma oth_time xe xeC m mC k kC :
  (cost (extract (extract (oth_cost stepsCM xe xeC) m mC) k kC) <= 25)%nat.
Proof.
  unfold oth_cost. cost_simpl. cost_destruct (k <? m); cost_simpl; gen_trail.
  - change (6 + n <= 25)%nat; lia.
  - change (9 + n <= 25)%nat; lia.
Qed.
Lemma eid_time m mC k kC :
  (cost (extract (eid_cost stepsCM m mC) k kC) <= 20)%nat.
Proof. unfold eid_cost. cost_simpl. cost_destruct (k <? m); cost_simpl; lia. Qed.

Lemma andb_time a aC b bC : (cost (extract (andb_cost stepsCM a aC) b bC) <= 2)%nat.
Proof. destruct a; cbn; lia. Qed.
Lemma orb_time a aC b bC : (cost (extract (orb_cost stepsCM a aC) b bC) <= 2)%nat.
Proof. destruct a; cbn; lia. Qed.
Lemma negb_time a aC : (cost (negb_cost stepsCM a aC) <= 2)%nat.
Proof. destruct a; cbn; lia. Qed.
#[local] Arguments andb_cost : simpl never.
#[local] Arguments orb_cost : simpl never.
#[local] Arguments negb_cost : simpl never.

Lemma gap_S (i n : int) : (i <? n) = true -> Z.to_nat (gap n i) = S (Z.to_nat (gap n (i + 1))).
Proof.
  intros Hx. apply ltb_spec in Hx. unfold gap.
  assert (E1 : (φ (i + 1) = φ i + 1)%Z) by sia. rewrite E1. lia.
Qed.

Ltac zero_partials :=
  repeat match goal with |- context [@cost ?T ?X] =>
    lazymatch T with forall _, _ => change (@cost T X) with 0%nat end end.
Ltac zero_pairs := repeat match goal with |- context [@cost ?T (?z, ?x)] => change (@cost T (z, x)) with 0%nat end.

Ltac gen_simple :=
  repeat match goal with |- context [@cost ?T ?X] =>
    lazymatch X with
    | bdec_cost stepsCM ?b ?w =>
        let Hc := fresh "HB" in
        pose proof (bdec_time b w : (@cost T X <= _)%nat) as Hc;
        unfold bool_w in Hc;
        abstract_bound_charge Hc (@cost T X)
    | extract (andb_cost stepsCM ?a ?aC) ?b ?bC =>
        let Hc := fresh "Hand" in
        pose proof (andb_time a aC b bC : (@cost T X <= _)%nat) as Hc;
        abstract_bound_charge Hc (@cost T X)
    | extract (orb_cost stepsCM ?a ?aC) ?b ?bC =>
        let Hc := fresh "Hor" in
        pose proof (orb_time a aC b bC : (@cost T X <= _)%nat) as Hc;
        abstract_bound_charge Hc (@cost T X)
    | negb_cost stepsCM ?a ?aC =>
        let Hc := fresh "Hneg" in
        pose proof (negb_time a aC : (@cost T X <= _)%nat) as Hc;
        abstract_bound_charge Hc (@cost T X)
    | extract (extract (ep_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC =>
        let Hc := fresh "Hep" in
        pose proof (ep_time a aC b bC c cC : (@cost T X <= _)%nat) as Hc;
        abstract_bound_charge Hc (@cost T X)
    | extract (extract (oth_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC =>
        let Hc := fresh "Hoth" in
        pose proof (oth_time a aC b bC c cC : (@cost T X <= _)%nat) as Hc;
        abstract_bound_charge Hc (@cost T X)
    | extract (eid_cost stepsCM ?c ?cC) ?d ?dC =>
        let Hc := fresh "Heid" in
        pose proof (eid_time c cC d dC : (@cost T X <= _)%nat) as Hc;
        abstract_bound_charge Hc (@cost T X)
    end end.

Lemma lamp_loop_time xl xlC L LC i iC inl inlC H HC :
  (cost (extract (extract (extract (extract (lamp_loop_cost stepsCM xl xlC) L LC) i iC) inl inlC) H HC)
    <= Z.to_nat (gap L i) * 40 + 20)%nat.
Proof.
  unfold lamp_loop_cost. cbn.
  match goal with |- context [@cost ?T (?G xl xlC L LC i iC inl inlC H HC)] =>
    assert (HG : forall N i iC inl inlC H HC, (Z.to_nat (gap L i) <= N)%nat ->
       (cost (G xl xlC L LC i iC inl inlC H HC) <= Z.to_nat (gap L i) * 40 + 20)%nat) end.
  { induction N as [N IH] using lt_wf_ind.
    intros i' iC' c' cC' [g] HC' HN.
    cost_simpl. zero_partials. gen_simple.
    cost_destruct_witness (bdec (i' <? L)) as [e ew | e ew]; cost_peel.
    - zero_partials. repeat rewrite cost_array_set_saturated.
      pose proof (gap_S _ _ e) as E.
      assert (HN2 : (Z.to_nat (gap L (i' + 1)) < N)%nat) by lia.
      match goal with |- context [@cost ?T (?G' ?a1 ?a2 ?a3 ?a4 ?i2 ?iC2 ?P2 ?PC2 ?a ?e)] =>
        pose proof (IH _ HN2 i2 iC2 P2 PC2 a e (le_n _)
          : (@cost T (G' a1 a2 a3 a4 i2 iC2 P2 PC2 a e) <= _)%nat) as HI;
        abstract_bound_charge HI (@cost T (G' a1 a2 a3 a4 i2 iC2 P2 PC2 a e))
      end.
      lia.
    - lia. }
  match goal with |- context [@cost ?T (?G xl xlC L LC i iC inl inlC H HC)] =>
    exact (HG _ i iC inl inlC H HC (le_n _) : (@cost T (G xl xlC L LC i iC inl inlC H HC) <= _)%nat) end.
Qed.

Lemma cnt_loop_time xe xeC m mC K KC i iC cnt cntC H HC :
  (cost (extract (extract (extract (extract (extract (cnt_loop_cost stepsCM xe xeC) m mC) K KC) i iC) cnt cntC) H HC)
    <= Z.to_nat (gap K i) * 60 + 20)%nat.
Proof.
  unfold cnt_loop_cost. cbn.
  match goal with |- context [@cost ?T (?G xe xeC m mC K KC i iC cnt cntC H HC)] =>
    assert (HG : forall N i iC cnt cntC H HC, (Z.to_nat (gap K i) <= N)%nat ->
       (cost (G xe xeC m mC K KC i iC cnt cntC H HC) <= Z.to_nat (gap K i) * 60 + 20)%nat) end.
  { induction N as [N IH] using lt_wf_ind.
    intros i' iC' c' cC' [g] HC' HN.
    cost_simpl. zero_partials. gen_simple.
    cost_destruct_witness (bdec (i' <? K)) as [e ew | e ew]; cost_peel.
    - zero_partials. gen_simple. repeat rewrite cost_array_set_saturated.
      pose proof (gap_S _ _ e) as E.
      assert (HN2 : (Z.to_nat (gap K (i' + 1)) < N)%nat) by lia.
      match goal with |- context [@cost ?T (?G' ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?i2 ?iC2 ?P2 ?PC2 ?a ?e)] =>
        pose proof (IH _ HN2 i2 iC2 P2 PC2 a e (le_n _)
          : (@cost T (G' a1 a2 a3 a4 a5 a6 i2 iC2 P2 PC2 a e) <= _)%nat) as HI;
        abstract_bound_charge HI (@cost T (G' a1 a2 a3 a4 a5 a6 i2 iC2 P2 PC2 a e))
      end.
      lia.
    - lia. }
  match goal with |- context [@cost ?T (?G xe xeC m mC K KC i iC cnt cntC H HC)] =>
    exact (HG _ i iC cnt cntC H HC (le_n _) : (@cost T (G xe xeC m mC K KC i iC cnt cntC H HC) <= _)%nat) end.
Qed.

Lemma off_loop_time cnt cntC V VC v vC off offC cur curC H HC :
  (cost (extract (extract (extract (extract (extract (off_loop_cost stepsCM cnt cntC) V VC) v vC) off offC) cur curC) H HC)
    <= Z.to_nat (gap V v) * 60 + 20)%nat.
Proof.
  unfold off_loop_cost. cbn.
  match goal with |- context [@cost ?T (?G cnt cntC V VC v vC off offC cur curC H HC)] =>
    assert (HG : forall N v vC off offC cur curC H HC, (Z.to_nat (gap V v) <= N)%nat ->
       (cost (G cnt cntC V VC v vC off offC cur curC H HC) <= Z.to_nat (gap V v) * 60 + 20)%nat) end.
  { induction N as [N IH] using lt_wf_ind.
    intros i' iC' o' oC' c' cC' [g] HC' HN.
    cost_simpl. zero_partials. gen_simple.
    cost_destruct_witness (bdec (i' <? V)) as [e ew | e ew]; cost_peel.
    - zero_partials. gen_simple. repeat rewrite cost_array_set_saturated.
      pose proof (gap_S _ _ e) as E.
      assert (HN2 : (Z.to_nat (gap V (i' + 1)) < N)%nat) by lia.
      match goal with |- context [@cost ?T (?G' ?a1 ?a2 ?a3 ?a4 ?i2 ?iC2 ?P2 ?PC2 ?Q2 ?QC2 ?a ?e)] =>
        pose proof (IH _ HN2 i2 iC2 P2 PC2 Q2 QC2 a e (le_n _)
          : (@cost T (G' a1 a2 a3 a4 i2 iC2 P2 PC2 Q2 QC2 a e) <= _)%nat) as HI;
        abstract_bound_charge HI (@cost T (G' a1 a2 a3 a4 i2 iC2 P2 PC2 Q2 QC2 a e))
      end.
      lia.
    - zero_pairs. lia. }
  match goal with |- context [@cost ?T (?G cnt cntC V VC v vC off offC cur curC H HC)] =>
    exact (HG _ v vC off offC cur curC H HC (le_n _) : (@cost T (G cnt cntC V VC v vC off offC cur curC H HC) <= _)%nat) end.
Qed.

Lemma fill_loop_time xe xeC m mC K KC i iC cur curC adj adjC H HC :
  (cost (extract (extract (extract (extract (extract (extract (fill_loop_cost stepsCM xe xeC) m mC) K KC) i iC) cur curC) adj adjC) H HC)
    <= Z.to_nat (gap K i) * 80 + 20)%nat.
Proof.
  unfold fill_loop_cost. cbn.
  match goal with |- context [@cost ?T (?G xe xeC m mC K KC i iC cur curC adj adjC H HC)] =>
    assert (HG : forall N i iC cur curC adj adjC H HC, (Z.to_nat (gap K i) <= N)%nat ->
       (cost (G xe xeC m mC K KC i iC cur curC adj adjC H HC) <= Z.to_nat (gap K i) * 80 + 20)%nat) end.
  { induction N as [N IH] using lt_wf_ind.
    intros i' iC' o' oC' c' cC' [g] HC' HN.
    cost_simpl. zero_partials. gen_simple.
    cost_destruct_witness (bdec (i' <? K)) as [e ew | e ew]; cost_peel.
    - zero_partials. gen_simple. repeat rewrite cost_array_set_saturated.
      pose proof (gap_S _ _ e) as E.
      assert (HN2 : (Z.to_nat (gap K (i' + 1)) < N)%nat) by lia.
      match goal with |- context [@cost ?T (?G' ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?i2 ?iC2 ?P2 ?PC2 ?Q2 ?QC2 ?a ?e)] =>
        pose proof (IH _ HN2 i2 iC2 P2 PC2 Q2 QC2 a e (le_n _)
          : (@cost T (G' a1 a2 a3 a4 a5 a6 i2 iC2 P2 PC2 Q2 QC2 a e) <= _)%nat) as HI;
        abstract_bound_charge HI (@cost T (G' a1 a2 a3 a4 a5 a6 i2 iC2 P2 PC2 Q2 QC2 a e))
      end.
      lia.
    - lia. }
  match goal with |- context [@cost ?T (?G xe xeC m mC K KC i iC cur curC adj adjC H HC)] =>
    exact (HG _ i iC cur curC adj adjC H HC (le_n _) : (@cost T (G xe xeC m mC K KC i iC cur curC adj adjC H HC) <= _)%nat) end.
Qed.

Lemma scan_loop_time xe xeC m mC adj adjC u uC du duC hi hiC i iC st stC H HC :
  (cost (extract (extract (extract (extract (extract (extract (extract (extract
     (scan_loop_cost stepsCM xe xeC) m mC) adj adjC) u uC) du duC) hi hiC) i iC) st stC) H HC)
    <= Z.to_nat (gap hi i) * 200 + 20)%nat.
Proof.
  unfold scan_loop_cost. cbn.
  match goal with |- context [@cost ?T (?G xe xeC m mC adj adjC u uC du duC hi hiC i iC st stC H HC)] =>
    assert (HG : forall N i iC st stC H HC, (Z.to_nat (gap hi i) <= N)%nat ->
       (cost (G xe xeC m mC adj adjC u uC du duC hi hiC i iC st stC H HC) <= Z.to_nat (gap hi i) * 200 + 20)%nat) end.
  { induction N as [N IH] using lt_wf_ind.
    intros i' iC' st' stC' [g] HC' HN.
    destruct stC' as [sv svC sd sdC sp spC se seC so soC st0 stC0].
    cost_simpl. zero_partials. gen_simple.
    cost_destruct_witness (bdec (i' <? hi)) as [e ew | e ew]; cost_peel.
    - zero_partials. gen_simple. repeat rewrite cost_array_set_saturated.
      pose proof (gap_S _ _ e) as E.
      assert (HN2 : (Z.to_nat (gap hi (i' + 1)) < N)%nat) by lia.
      generalize (array_element svC (oth xe m adj.[i'])).
      cost_destruct (sv.[oth xe m adj.[i']]); intros wv; cost_simpl.
      + zero_partials.
        match goal with |- context [@cost ?T (?G' ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12 ?i2 ?iC2 ?P2 ?PC2 ?a ?e)] =>
          pose proof (IH _ HN2 i2 iC2 P2 PC2 a e (le_n _)
            : (@cost T (G' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 i2 iC2 P2 PC2 a e) <= _)%nat) as HI;
          abstract_bound_charge HI (@cost T (G' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 i2 iC2 P2 PC2 a e))
        end.
        lia.
      + zero_partials. repeat rewrite cost_array_set_saturated. gen_simple. gen_trail.
        match goal with |- context [@cost ?T (?G' ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12 ?i2 ?iC2 ?P2 ?PC2 ?a ?e)] =>
          pose proof (IH _ HN2 i2 iC2 P2 PC2 a e (le_n _)
            : (@cost T (G' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 i2 iC2 P2 PC2 a e) <= _)%nat) as HI;
          abstract_bound_charge HI (@cost T (G' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 i2 iC2 P2 PC2 a e))
        end.
        lia.
    - zero_pairs. lia. }
  match goal with |- context [@cost ?T (?G xe xeC m mC adj adjC u uC du duC hi hiC i iC st stC H HC)] =>
    exact (HG _ i iC st stC H HC (le_n _) : (@cost T (G xe xeC m mC adj adjC u uC du duC hi hiC i iC st stC H HC) <= _)%nat) end.
Qed.

#[local] Arguments Phi : simpl never.

Lemma bfs_arith (P P' : Z) (hi lo : int) :
  (0 <= P')%Z -> (P' + Z.max 0 (φ hi - φ lo) + 1 = P)%Z ->
  (Z.to_nat P' < Z.to_nat P)%nat /\ (Z.to_nat (gap hi lo) + Z.to_nat P' + 1 <= Z.to_nat P)%nat.
Proof. intros H1 H2. unfold gap. lia. Qed.

Section BfsCost.
Variables (xe : trail_array) (m n : int) (adj off : array int).
Hypothesis Hn : (2 <= (φ n) <= 50000)%Z.
Hypothesis HA : forall k : int, ((φ k) < (φ m))%Z -> (1 <= (φ ((start_at xe (k)))) <= (φ n))%Z.
Hypothesis HB : forall k : int, ((φ k) < (φ m))%Z -> (1 <= (φ ((end_at xe (k)))) <= (φ n))%Z.
Hypothesis HD : forall k : int, ((φ k) < (φ m))%Z -> (1 <= (φ ((length_at xe (k)))) <= 100)%Z.
Hypothesis HC1 : forall u sl : int, (1 <= (φ u) <= (φ n))%Z ->
  ((φ (off.[u])) <= (φ sl) < (φ (off.[u + 1])))%Z ->
  ep xe m (adj.[sl]) = u /\ ((φ (adj.[sl])) < 2 * (φ m))%Z.
Hypothesis HC2 : forall k : int, ((φ k) < 2 * (φ m))%Z -> exists sl : int,
  ((φ (off.[ep xe m k])) <= (φ sl) < (φ (off.[ep xe m k + 1])))%Z /\ adj.[sl] = k.

Lemma bfs_loop_time xeC mC adjC offC h hC st stC H HC :
  Inv xe m n h st ->
  (cost (extract (extract (extract (extract (extract (extract
     (bfs_loop_cost stepsCM xe xeC) m mC) adj adjC) off offC) h hC) st stC) H HC)
    <= Z.to_nat (Phi off n h st) * 300 + 20)%nat.
Proof.
  intros Hinv.
  unfold bfs_loop_cost. cbn.
  match goal with |- context [@cost ?T (?G xe xeC m mC adj adjC off offC h hC st stC H HC)] =>
    assert (HG : forall N h hC st stC H HC, (Z.to_nat (Phi off n h st) <= N)%nat ->
       Inv xe m n h st ->
       (cost (G xe xeC m mC adj adjC off offC h hC st stC H HC) <= Z.to_nat (Phi off n h st) * 300 + 20)%nat) end.
  { induction N as [N IH] using lt_wf_ind.
    intros h' hC' st' stC' [g] HC' HN HI'.
    destruct stC' as [sv svC sd sdC sp spC se seC so soC st0 stC0].
    cost_simpl. zero_partials. gen_simple.
    cost_destruct_witness (bdec (h' <? st0)) as [e ew | e ew]; cost_peel.
    - zero_partials. gen_simple.
      match goal with |- context [@cost ?T ?X] =>
        lazymatch X with
        | extract (extract (extract (extract (extract (extract (extract (extract
            (scan_loop_cost stepsCM ?x1 ?x1C) ?x2 ?x2C) ?x3 ?x3C) ?x4 ?x4C) ?x5 ?x5C) ?x6 ?x6C) ?x7 ?x7C) ?x8 ?x8C) ?x9 ?x9C =>
          pose proof (scan_loop_time x1 x1C x2 x2C x3 x3C x4 x4C x5 x5C x6 x6C x7 x7C x8 x8C x9 x9C
            : (@cost T X <= _)%nat) as Hscan;
          abstract_bound_charge Hscan (@cost T X)
        end end.
      pose proof (bfs_step_pot xe m n adj off Hn HA HB HD HC1 HC2 h' _ HI' (proj1 (ltb_spec h' st0) e)) as [Hinv2 HP].
      cbv zeta in Hinv2, HP. cbn [ord dst tl] in Hinv2, HP.
      match type of HP with (Phi off n (h' + 1) ?r + _ + 1 = _)%Z =>
        pose proof (Phi_nonneg off n (h' + 1) r) as HP0 end.
      destruct (bfs_arith _ _ _ _ HP0 HP) as [A1 A2].
      assert (HN2 : (Z.to_nat (Phi off n (h' + 1) (scan_loop xe m adj so.[h'] sd.[so.[h']] off.[so.[h'] + 1] off.[so.[h']]
             {| vis := sv; dst := sd; par := sp; pe := se; ord := so; tl := st0 |}
             (Zwf_well_founded 0 (gap off.[so.[h'] + 1] off.[so.[h']])))) < N)%nat) by lia.
      match goal with |- context [@cost ?T (?G' ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?h2 ?hC2 ?s2 ?sC2 ?a ?e)] =>
        pose proof (IH _ HN2 h2 hC2 s2 sC2 a e (le_n _) Hinv2
          : (@cost T (G' a1 a2 a3 a4 a5 a6 a7 a8 h2 hC2 s2 sC2 a e) <= _)%nat) as HIc;
        abstract_bound_charge HIc (@cost T (G' a1 a2 a3 a4 a5 a6 a7 a8 h2 hC2 s2 sC2 a e))
      end.
      lia.
    - lia. }
  match goal with |- context [@cost ?T (?G xe xeC m mC adj adjC off offC h hC st stC H HC)] =>
    exact (HG _ h hC st stC H HC (le_n _) Hinv : (@cost T (G xe xeC m mC adj adjC off offC h hC st stC H HC) <= _)%nat) end.
Qed.
End BfsCost.

Lemma down_S (i : int) : (0 <? i) = true -> Z.to_nat (φ i) = S (Z.to_nat (φ (i - 1))).
Proof.
  intros H. apply ltb_spec in H. change (φ 0) with 0%Z in H.
  rewrite sub_spec. change (φ 1) with 1%Z. rewrite Z.mod_small; [pose proof (to_Z_bounded i); lia|].
  pose proof (to_Z_bounded i). lia.
Qed.

Lemma sweep_loop_time s sC inl inlC ord ordC par parC dst dstC i iC ch chC c cC H HC :
  (cost (extract (extract (extract (extract (extract (extract (extract (extract
     (sweep_loop_cost stepsCM s sC) inl inlC) ord ordC) par parC) dst dstC) i iC) ch chC) c cC) H HC)
    <= Z.to_nat (φ i) * 100 + 20)%nat.
Proof.
  unfold sweep_loop_cost. cbn.
  match goal with |- context [@cost ?T (?G s sC inl inlC ord ordC par parC dst dstC i iC ch chC c cC H HC)] =>
    assert (HG : forall N i iC ch chC c cC H HC, (Z.to_nat (φ i) <= N)%nat ->
       (cost (G s sC inl inlC ord ordC par parC dst dstC i iC ch chC c cC H HC) <= Z.to_nat (φ i) * 100 + 20)%nat) end.
  { induction N as [N IH] using lt_wf_ind.
    intros i' iC' ch' chC' c' cC' [g] HC' HN.
    cost_simpl. zero_partials. gen_simple.
    cost_destruct_witness (bdec (0 <? i')) as [e ew | e ew]; cost_peel.
    - zero_partials. gen_simple.
      pose proof (down_S _ e) as E.
      assert (HN2 : (Z.to_nat (φ (i' - 1)) < N)%nat) by lia.
      cost_destruct ((dst.[par.[ord.[i']]] + dst.[par.[ord.[i']]] <? s) && negb (inl.[ord.[i']] || ch'.[ord.[i']]) && negb (inl.[par.[ord.[i']]] || ch'.[par.[ord.[i']]])); cost_simpl;
        zero_partials; repeat rewrite cost_array_set_saturated;
        (match goal with |- context [@cost ?T (?G' ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?i2 ?iC2 ?P2 ?PC2 ?Q2 ?QC2 ?a ?e)] =>
          pose proof (IH _ HN2 i2 iC2 P2 PC2 Q2 QC2 a e (le_n _)
            : (@cost T (G' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 i2 iC2 P2 PC2 Q2 QC2 a e) <= _)%nat) as HI;
          abstract_bound_charge HI (@cost T (G' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 i2 iC2 P2 PC2 Q2 QC2 a e))
        end); lia.
    - lia. }
  match goal with |- context [@cost ?T (?G s sC inl inlC ord ordC par parC dst dstC i iC ch chC c cC H HC)] =>
    exact (HG _ i iC ch chC c cC H HC (le_n _) : (@cost T (G s sC inl inlC ord ordC par parC dst dstC i iC ch chC c cC H HC) <= _)%nat) end.
Qed.

Ltac make_simpl :=
  repeat match goal with
  | |- context [cost (extract (extract (make_cost ?a ?b ?c) ?d ?e) ?f ?g)] =>
      let X := constr:(extract (extract (make_cost a b c) d e) f g) in
      let H := fresh "Hmake" in
      cost_bound X using cost_array_make_saturated_le as H;
      match type of H with (?charge <= _)%nat =>
        change (charge <= 1 + Z.to_nat (φ d))%nat in H
      end
  end.

Lemma ord_time st (w : bst_cost stepsCM st) : (cost (ord_cost stepsCM st w) <= 1)%nat.
Proof. destruct w; cbn; lia. Qed.
Lemma par_time st (w : bst_cost stepsCM st) : (cost (par_cost stepsCM st w) <= 1)%nat.
Proof. destruct w; cbn; lia. Qed.
Lemma dst_time st (w : bst_cost stepsCM st) : (cost (dst_cost stepsCM st w) <= 1)%nat.
Proof. destruct w; cbn; lia. Qed.
Lemma tl_time st (w : bst_cost stepsCM st) : (cost (tl_cost stepsCM st w) <= 1)%nat.
Proof. destruct w; cbn; lia. Qed.

Ltac gen_proj :=
  repeat match goal with |- context [@cost ?T ?X] =>
    lazymatch X with
    | ord_cost stepsCM ?s ?w =>
        let Hc := fresh "Hpr" in pose proof (ord_time s w : (@cost T X <= _)%nat) as Hc;
        abstract_bound_charge Hc (@cost T X)
    | par_cost stepsCM ?s ?w =>
        let Hc := fresh "Hpr" in pose proof (par_time s w : (@cost T X <= _)%nat) as Hc;
        abstract_bound_charge Hc (@cost T X)
    | dst_cost stepsCM ?s ?w =>
        let Hc := fresh "Hpr" in pose proof (dst_time s w : (@cost T X <= _)%nat) as Hc;
        abstract_bound_charge Hc (@cost T X)
    | tl_cost stepsCM ?s ?w =>
        let Hc := fresh "Hpr" in pose proof (tl_time s w : (@cost T X <= _)%nat) as Hc;
        abstract_bound_charge Hc (@cost T X)
    end end.

Ltac gen_loops :=
  repeat match goal with |- context [@cost ?T ?X] =>
    lazymatch X with
    | extract (extract (extract (extract (lamp_loop_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC =>
        let Hc := fresh "Hlamp" in
        pose proof (lamp_loop_time a aC b bC c cC d dC e eC : (@cost T X <= _)%nat) as Hc;
        abstract_bound_charge Hc (@cost T X)
    | extract (extract (extract (extract (extract (cnt_loop_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC) ?f ?fC =>
        let Hc := fresh "Hcnt" in
        pose proof (cnt_loop_time a aC b bC c cC d dC e eC f fC : (@cost T X <= _)%nat) as Hc;
        abstract_bound_charge Hc (@cost T X)
    | extract (extract (extract (extract (extract (off_loop_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC) ?f ?fC =>
        let Hc := fresh "Hoff" in
        pose proof (off_loop_time a aC b bC c cC d dC e eC f fC : (@cost T X <= _)%nat) as Hc;
        abstract_bound_charge Hc (@cost T X)
    | extract (extract (extract (extract (extract (extract (fill_loop_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC) ?f ?fC) ?g ?gC =>
        let Hc := fresh "Hfill" in
        pose proof (fill_loop_time a aC b bC c cC d dC e eC f fC g gC : (@cost T X <= _)%nat) as Hc;
        abstract_bound_charge Hc (@cost T X)
    | extract (extract (extract (extract (extract (extract (extract (extract (sweep_loop_cost stepsCM ?a ?aC) ?b ?bC) ?c ?cC) ?d ?dC) ?e ?eC) ?f ?fC) ?g ?gC) ?h ?hC) ?i ?iC =>
        let Hc := fresh "Hsweep" in
        pose proof (sweep_loop_time a aC b bC c cC d dC e eC f fC g gC h hC i iC : (@cost T X <= _)%nat) as Hc;
        abstract_bound_charge Hc (@cost T X)
    end end.

Definition zn (x : int) : nat := Z.to_nat (φ x).
#[local] Arguments zn : simpl never.

Lemma gaps_val (xl xa xn : int) :
  (2 <= φ xn <= 50000)%Z -> φ xa = (φ xn - 1)%Z ->
  Z.to_nat (gap xl 0) = zn xl /\
  Z.to_nat (gap (xa + xa) 0) = (2 * zn xa)%nat /\
  Z.to_nat (gap (xn + 1) 0) = (zn xn + 1)%nat.
Proof.
  intros H1 H2. unfold gap, zn. change (φ 0) with 0%Z.
  assert (E1 : φ (xa + xa) = (φ xa + φ xa)%Z) by (rewrite add_spec; apply Z.mod_small; rewrite wB_val; lia).
  assert (E2 : φ (xn + 1) = (φ xn + 1)%Z) by (rewrite add_spec; change (φ 1) with 1%Z; apply Z.mod_small; rewrite wB_val; lia).
  rewrite E1 E2. clear E1 E2. lia.
Qed.

Lemma sweep_arith (t xn : int) : φ t = φ xn -> (2 <= φ xn)%Z -> (Z.to_nat (φ (t - 1)) <= zn xn)%nat.
Proof.
  intros H1 H2. unfold zn.
  assert (E : φ (t - 1) = (φ t - 1)%Z) by (rewrite sub_spec; change (φ 1) with 1%Z; apply Z.mod_small; pose proof (to_Z_bounded t); lia).
  rewrite E. clear E. lia.
Qed.

Lemma phi_arith (P : Z) (xa xn : int) :
  (P <= 2 * φ xa + φ xn + 1)%Z -> (Z.to_nat P <= 2 * zn xa + zn xn + 1)%nat.
Proof. intros H. unfold zn. pose proof (to_Z_bounded xa). pose proof (to_Z_bounded xn). lia. Qed.

Local Opaque lamp_loop cnt_loop off_loop fill_loop scan_loop bfs_loop sweep_loop.

(* Bound one translated let-binding before opening its continuation.  Only
   the numeric charge and the result witness are needed by later stages. *)
Local Ltac bound_bind bound :=
  lazymatch goal with |- context [cost (bind ?c _)] =>
    let H := fresh "Hcharge" in assert (H : (cost c <= bound)%nat);
    [ | let w := fresh "producer" in set (w := c) in H |- *; clearbody w;
        destruct w as [? ?]; rewrite cost_bind; cbn [cost extract] in H |- * ]
  end.

Local Ltac charge_arith :=
  repeat match goal with H : (?c <= 1 + Uint63.to_nat ?x)%nat |- _ =>
    change (c <= 1 + Z.to_nat (φ x))%nat in H; revert H end;
  repeat match goal with E : Z.to_nat _ = _ |- _ => rewrite E in *; clear E end;
  lia.

Local Ltac simple_charge :=
  cost_simpl; zero_partials; gen_simple; gen_loops; make_simpl; charge_arith.

Lemma joggers_impl_time_raw (n s : N) (trails : list trail_record) (l : list N) (xn xs : int) (xe : trail_array) (xl : array int) xnC xsC xeC xlC :
  valid_input n s trails l -> repr (xn : uint) n -> repr (xs : uint) s ->
  φ (PArray.length xe) = Z.of_nat (List.length (map trail_start trails)) ->
  field_repr start_at xe (map trail_start trails) -> field_repr end_at xe (map trail_end trails) -> field_repr length_at xe (map trail_length trails) ->
  repr (xl : array uint) l ->
  (cost (extract (extract (extract (joggers_impl_cost stepsCM xn xnC) xs xsC) xe xeC) xl xlC)
     <= (zn xn + zn (PArray.length xe) + zn (PArray.length xl) + 1) * 1000)%nat.
Proof.
  intros Hv Rn Rs La Ra Rb Rd Rl.
  pose proof (M_nb n s trails l xn xe Hv Rn) as Hnb.
  pose proof (HA n s trails l xn xe Hv Rn La Ra) as HA'.
  pose proof (HB n s trails l xn xe Hv Rn La Rb) as HB'.
  pose proof (HD n s trails l xn xe Hv Rn La Rd) as HD'.
  pose proof (M_HC1 n s trails l xn xe Hv Rn La Ra Rb) as HC1'.
  pose proof (proj2 (M_adj n s trails l xn xe Hv Rn La Ra Rb)) as HC2'.
  pose proof (init_inv xe (PArray.length xe) xn Hnb) as Hinv0.
  pose proof (M_lens n s trails l xn xe Hv Rn La) as (Lm & _).
  pose proof (M_V n s trails l xn xe Hv Rn) as MV.
  pose proof (M_off n s trails l xn xe Hv Rn La Ra Rb) as (_ & _ & O1 & _).
  pose proof (M_tl n s trails l xn xe Hv Rn La Ra Rb Rd) as Tl.
  remember ((zn xn + zn (PArray.length xe) + zn (PArray.length xl) + 1) * 1000)%nat as RHS eqn:ER.
  unfold joggers_impl_cost.
  cbn [extract pure expr_app expr_indc step bind m_case].
  destruct (gaps_val (PArray.length xl) (PArray.length xe) xn Hnb Lm) as (A1 & A2 & A3).
  assert (EN2 : (Z.to_nat (φ (xn + 1 + 1)) <= zn xn + 2)%nat).
  { clear -Hnb MV. unfold zn.
    assert (E : (φ (xn + 1 + 1) = φ xn + 2)%Z).
    { rewrite add_spec MV. change (φ 1) with 1%Z.
      replace (φ xn + 2)%Z with (φ xn + 1 + 1)%Z by lia.
      apply Z.mod_small. rewrite wB_val. lia. }
    rewrite E. rewrite Z2Nat.inj_add; lia. }
  pose proof A2 as AK. pose proof A3 as AV. unfold gap in AK, AV.
  change (φ 0) with 0%Z in AK, AV. rewrite Z.sub_0_r in AK. rewrite Z.sub_0_r in AV.
  bound_bind 10%nat.
  { cost_simpl; lia. }
  bound_bind 10%nat.
  { cost_simpl; lia. }
  bound_bind 10%nat.
  { cost_simpl; lia. }
  bound_bind (zn (PArray.length xl) * 40 + zn xn + 50)%nat.
  { simple_charge. }
  bound_bind (zn (PArray.length xe) * 120 + zn xn + 50)%nat.
  { simple_charge. }
  bound_bind (zn xn * 62 + 150)%nat.
  { simple_charge. }
  bound_bind (zn (PArray.length xe) * 162 + 60)%nat.
  { cost_simpl. zero_partials. gen_simple. gen_loops. make_simpl.
    match goal with |- context [off_loop ?a ?b ?c ?d ?e ?f] =>
      cost_destruct_eqn (off_loop a b c d e f) E end.
    match goal with w : prod_cost _ _ _ _ _ _ |- _ => destruct w end.
    unfold snd_cost. cost_simpl. zero_partials. charge_arith. }
  bound_bind (zn xn * 5 + 80)%nat.
  { cost_simpl. repeat rewrite cost_array_set_saturated.
    zero_partials. gen_simple. make_simpl. charge_arith. }
  bound_bind ((2 * zn (PArray.length xe) + zn xn + 1) * 300 + 50)%nat.
  { cost_simpl; zero_partials; gen_simple.
    lazymatch goal with |- context [@cost ?T (extract (extract (extract (extract (extract (extract
        (bfs_loop_cost stepsCM ?x1 ?x1C) ?x2 ?x2C) ?x3 ?x3C) ?x4 ?x4C) ?x5 ?x5C) ?x6 ?x6C) ?x7 ?x7C)] =>
      pose proof (bfs_loop_time x1 x2 xn x3 x4 Hnb HA' HB' HD' HC1' HC2' x1C x2C x3C x4C x5 x5C x6 x6C x7 x7C Hinv0
        : (@cost T (extract (extract (extract (extract (extract (extract
        (bfs_loop_cost stepsCM x1 x1C) x2 x2C) x3 x3C) x4 x4C) x5 x5C) x6 x6C) x7 x7C) <=  _)%nat) as Hbfs;
      abstract_bound_charge Hbfs (@cost T (extract (extract (extract (extract (extract (extract
        (bfs_loop_cost stepsCM x1 x1C) x2 x2C) x3 x3C) x4 x4C) x5 x5C) x6 x6C) x7 x7C))
    end.
    match type of Hbfs with context [Z.to_nat (Phi ?o ?nn ?hh ?st)] =>
      assert (O1' : forall ww : int, (φ ww <= φ xn + 1)%Z -> φ o.[ww] = offZ xe (PArray.length xe) (φ ww))
        by (intros ww Hw; apply O1; rewrite MV; exact Hw);
      pose proof (Phi_init o xn (offZ xe (PArray.length xe)) (2 * φ (PArray.length xe))%Z Hnb
        (offZ_mono xe (PArray.length xe) xn) O1' ltac:(eapply offZ_nonneg; exact xn) ltac:(eapply offZ_total; exact xn)
        : (Phi o nn hh st <= _)%Z) as PB;
      pose proof (phi_arith _ (PArray.length xe) xn PB) as A4;
      revert Hbfs A4; generalize (Z.to_nat (Phi o nn hh st)); intros PP Hbfs A4
    end.
    match goal with |- context [off_loop ?a1 ?a2 ?a3 ?a4 ?a5 ?a6] =>
      cost_destruct_eqn (off_loop a1 a2 a3 a4 a5 a6) EO end.
    match goal with w : prod_cost stepsCM _ _ _ _ _ |- _ => destruct w end.
    unfold fst_cost, snd_cost. cost_simpl. zero_partials; gen_proj; lia. }
  cost_simpl. zero_partials. gen_loops. gen_simple. gen_proj.
  match type of Hsweep with context [Z.to_nat (φ (tl ?B - 1))] =>
    pose proof (sweep_arith (tl B) xn Tl ltac:(lia)) as A5;
    revert Hsweep A5; generalize (Z.to_nat (φ (tl B - 1))); intros TT Hsweep A5
  end.
  subst RHS. make_simpl. rewrite AV in Hmake.
  clear - Hcharge Hcharge0 Hcharge1 Hcharge2 Hcharge3 Hcharge4 Hcharge5 Hcharge6 Hcharge7
    Hpr Hpr0 Hpr1 Hpr2 Hsweep A5 Hmake.
  match type of Hcharge3 with context [zn ?la] =>
    match type of Hcharge2 with context [zn ?ll] =>
      apply (Nat.le_trans _ ((zn xn + zn la + zn ll + 1) * 1000)); [lia | apply le_n]
    end end.
Qed.

(* The wrapper only needs the bound just proved for the implementation. *)
Local Opaque joggers_impl_cost.

Theorem joggers_time : exists c1 c2 : nat,
  forall (n s : N) (trails : list trail_record) (lamps : list N)
    (xn xs : uint) (xe : array (uint * uint * uint)) (xl : array uint),
  valid_input n s trails lamps -> repr xn n -> repr xs s -> repr xe trails -> repr xl lamps ->
  joggers_time_spec c1 c2 (size xn) (size xe) (size xl) (cost4 joggers_cost xn xs xe xl).
Proof.
  exists 1000%nat, 0%nat.
  intros n s trails lamps xn xs xe xl Hv Rn Rs Re Rl.
  unfold joggers_time_spec.
  trail_fields xe trails Re.
  remember (1000 * (size xn + size xe + size xl + 1) + 0)%nat as RHS eqn:ER.
  unfold cost4, joggers_cost. cost_simpl. zero_partials.
  refine (Nat.le_trans _ _ _ (joggers_impl_time_raw n s trails lamps xn xs xe xl _ _ _ _ Hv Rn Rs La Ra Rb Rd Rl) _).
  subst RHS. rewrite Nat.add_0_r. rewrite (Nat.mul_comm 1000). apply le_n.
Qed.
