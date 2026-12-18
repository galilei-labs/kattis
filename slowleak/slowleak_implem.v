(* Implementation of slowleak (slowleak.spec): Floyd-Warshall on the
   column_road graph, then an O(V^2) array Dijkstra on the refill points.

   Code.  One flat n*n [array int] T, cell a*n+b for intersections a+1,
   b+1: INF = 2^61 everywhere, 0 on the diagonal ([diag_loop]), then
   T[u][v] := min(T[u][v], k) in both directions for every column_road
   ([edge_loop]), then Floyd-Warshall in place, pivot k outermost
   ([fw_k] / [fw_i] / [fw_j], T[i][k] read once per row).  Entries never
   exceed INF, so a sum of two entries (< 2^62) never wraps.  Dijkstra
   ([dij_loop]) runs on M = t+2 nodes: node 0 is the school, node a (1 <=
   a <= t) the station xs[a-1], node t+1 home; V (built by [vx_loop]) maps
   a node to its 0-based intersection.  The edge a -> b weighs
   T[V[a]][V[b]] when that is <= d.  Each round selects the unvisited node
   of least finite distance ([sel_loop]); home selected: Some dist; none
   left: None ("stuck"); otherwise it is marked and its edges relaxed
   ([rel_loop]); home is never expanded.  A counter r (M at start) bounds
   the rounds.  No Z, no nat, no list in the code; every array is used
   linearly.

   Termination: every loop recurses on an erased [Acc (Zwf 0) _] proof
   (gap hi i, or phi r for [dij_loop]), as in the template.

   Proof.  [fwinv K T]: entries <= INF, zero diagonal, every entry < INF
   is the length of a column_walk, every column_road bounds its cell, and the triangle
   inequality through every pivot < K.  [stepped] describes the table in
   the middle of a pivot step (cells before the flat position q updated);
   row and column k are unchanged during step k because T[k][k] = 0.  With
   K = n, [fw_lower]: no column_walk is shorter than its cell.  Dijkstra is
   proven on an abstract weight w: [dp a L] (a path from node 0 to a of
   length L, never leaving home), invariant [dji] (sound distances,
   visited distances optimal, relaxed edges), and the cut lemma [cut]:
   every path to an unvisited node passes an unvisited node of distance
   <= its length; [ucnt] counts the unvisited nodes for the r = 0 branch.
   [sound] / [complete] relate dp on the node graph to the spec's [column_trip]
   (through [fw_lower] and the walks of the table).  The None case uses
   the spec's vc_answer: if some column_trip existed, a column_shortest one would
   (double negation, [dn_min]) and be < 2^31 < INF, so Dijkstra would
   have reached home. *)

From Slowleak.spec Require Import Prelude.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
From Stdlib Require Import ZArith NArith List Uint63 PArray ZifyUint63 Lia Zwf.
Import ListNotations.

Open Scope uint63_scope.

Local Open Scope N_scope.
(** Some [column_road] joins start and finish with length
    distance, travelled in either direction. *)
Definition column_road
  (road_starts road_ends road_lengths : list N)
    (start finish distance : N) : Prop :=
  exists e, e < len road_starts /\ Prelude.get road_lengths e =
    distance /\
    ((Prelude.get road_starts e = start /\ Prelude.get road_ends e = finish)
      \/
     (Prelude.get road_starts e = finish /\ Prelude.get road_ends e = start)
       ).

(** [column_walk road_starts road_ends road_lengths start finish distance] means that a
    column_road column_walk from [start] to [finish] has total length [distance], using the
    network given by the parallel column_road lists. *)
Inductive column_walk (road_starts road_ends road_lengths : list N)
    : N -> N -> N -> Prop :=
  | column_walk_nil : forall start,
      column_walk road_starts road_ends road_lengths start start 0
  | column_walk_cons : forall start next finish step_length
    rest_length,
      column_road road_starts road_ends road_lengths start next
        step_length ->
      column_walk road_starts road_ends road_lengths next finish
        rest_length ->
      column_walk road_starts road_ends road_lengths start finish
        (step_length + rest_length).

(** [column_trip start distance]: leaving start with a full
    tire, home ([intersection_count]) is reached after a
    total length distance, each stretch between two
    refills, or from the last [refill] to home, being at
    most [tire_range] (arriving exactly as the tire goes
    flat is fine). *)
Inductive column_trip (intersection_count tire_range : N)
    (stations road_starts road_ends road_lengths : list N)
    : N -> N -> Prop :=
  | column_trip_home : forall start distance,
      column_walk road_starts road_ends road_lengths start
        intersection_count
        distance ->
      distance <= tire_range ->
      column_trip intersection_count tire_range stations
        road_starts road_ends
        road_lengths start distance
  | column_trip_refill : forall start station distance distance',
      column_walk road_starts road_ends road_lengths start station
        distance ->
      distance <= tire_range -> refill stations station ->
      column_trip intersection_count tire_range stations
        road_starts road_ends
        road_lengths station distance' ->
      column_trip intersection_count tire_range stations
        road_starts road_ends
        road_lengths start (distance + distance').

(** [distance] is the minimum length of a feasible column_trip from the school to home. *)
Definition column_shortest (intersection_count tire_range : N)
    (stations road_starts road_ends road_lengths : list N)
      (distance : N)
    : Prop :=
  column_trip intersection_count tire_range stations road_starts
    road_ends
    road_lengths 1 distance /\
  forall distance',
    column_trip intersection_count tire_range stations road_starts
      road_ends
      road_lengths 1 distance' ->
    distance <= distance'.

(** ** Correctness *)

Definition starts (roads : list road_record) := map (fun r => fst (fst r)) roads.
Definition ends (roads : list road_record) := map (fun r => snd (fst r)) roads.
Definition lengths (roads : list road_record) := map snd roads.


Definition column_slowleak_spec
  (intersection_count tire_range : N)
  (stations : list N) (roads : list road_record)
  (output : option N)
  : Prop :=
  let road_starts := starts roads in
  let road_ends := ends roads in
  let road_lengths := lengths roads in
  match output with
  | Some distance =>
      column_shortest intersection_count tire_range stations
        road_starts road_ends
        road_lengths distance
  | None =>
      forall distance,
        ~ column_trip intersection_count tire_range stations
          road_starts road_ends
            road_lengths 1 distance
  end.

Local Close Scope N_scope.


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

Definition gap (m j : int) : Z := ((φ m) - (φ j))%Z.

Lemma dec_step : forall m i : int,
  (i <? m) = true -> Zwf 0 (gap m (i + 1)) (gap m i).
Proof.
  intros m i H. rewrite ltb_spec in H.
  assert (H1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
  unfold Zwf, gap. lia.
Qed.
Lemma dec_down : forall r : int,
  (0 <? r) = true -> Zwf 0 (φ (r - 1)) (φ r).
Proof.
  intros r H. rewrite ltb_spec in H. change (φ 0) with 0%Z in H.
  assert (H1 : (φ (r - 1)) = ((φ r) - 1)%Z) by sia.
  unfold Zwf. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The program                                                         *)
(* ------------------------------------------------------------------ *)

(* "infinity": 2^61, above every distance, and twice it still fits. *)
Definition INF : int := 2305843009213693952.

(* T.[p] := min(T.[p], s) *)
Definition setmin (T : array int) (p s : int) : array int :=
  if s <? T.[p] then T.[p <- s] else T.

(* the diagonal cells i*n+i, i < n, set to 0 *)
Fixpoint diag_loop (n i : int) (T : array int)
    (H : Acc (Zwf 0) (gap n i)) {struct H} : array int :=
  match bdec (i <? n) with
  | left Hi => diag_loop n (i + 1) T.[i * n + i <- 0] (Acc_inv H (dec_step n i Hi))
  | right _ => T
  end.

(* the roads e .. m-1, in both directions *)
Local Notation road_start a i := (fst (fst a.[i])).
Local Notation road_end a i := (snd (fst a.[i])).
Local Notation road_length a i := (snd a.[i]).

Fixpoint edge_loop (n : int) (roads : array (uint * uint * uint)) (m e : int) (T : array int)
    (H : Acc (Zwf 0) (gap m e)) {struct H} : array int :=
  match bdec (e <? m) with
  | left He =>
      let r := roads.[e] in
      let u := fst (fst r) - 1 in
      let v := snd (fst r) - 1 in
      let k := snd r in
      edge_loop n roads m (e + 1) (setmin (setmin T (u * n + v) k) (v * n + u) k)
        (Acc_inv H (dec_step m e He))
  | right _ => T
  end.

(* Floyd-Warshall, pivot k, row i (rowi = i*n), columns j .. n-1;
   aik = T[i][k], rowk = k*n. *)
Fixpoint fw_j (n rowi rowk aik j : int) (T : array int)
    (H : Acc (Zwf 0) (gap n j)) {struct H} : array int :=
  match bdec (j <? n) with
  | left Hj =>
      fw_j n rowi rowk aik (j + 1) (setmin T (rowi + j) (aik + T.[rowk + j]))
        (Acc_inv H (dec_step n j Hj))
  | right _ => T
  end.

Fixpoint fw_i (n k rowk i : int) (T : array int)
    (H : Acc (Zwf 0) (gap n i)) {struct H} : array int :=
  match bdec (i <? n) with
  | left Hi =>
      let rowi := i * n in
      fw_i n k rowk (i + 1)
        (fw_j n rowi rowk T.[rowi + k] 0 T (Zwf_well_founded 0 (gap n 0)))
        (Acc_inv H (dec_step n i Hi))
  | right _ => T
  end.

Fixpoint fw_k (n k : int) (T : array int)
    (H : Acc (Zwf 0) (gap n k)) {struct H} : array int :=
  match bdec (k <? n) with
  | left Hk =>
      fw_k n (k + 1) (fw_i n k (k * n) 0 T (Zwf_well_founded 0 (gap n 0)))
        (Acc_inv H (dec_step n k Hk))
  | right _ => T
  end.

(* V.[i+1] := xs.[i] - 1 for i = i .. t-1: the 0-based intersection of
   every repair station. *)
Fixpoint vx_loop (xs : array int) (t i : int) (V : array int)
    (H : Acc (Zwf 0) (gap t i)) {struct H} : array int :=
  match bdec (i <? t) with
  | left Hi => vx_loop xs t (i + 1) V.[i + 1 <- xs.[i] - 1] (Acc_inv H (dec_step t i Hi))
  | right _ => V
  end.

(* Dijkstra: the unvisited node of least finite distance among i .. M-1,
   b/bv the best so far (b = M: none). *)
Fixpoint sel_loop (M : int) (vis : array bool) (dist : array int) (i b bv : int)
    (H : Acc (Zwf 0) (gap M i)) {struct H} : int :=
  match bdec (i <? M) with
  | left Hi =>
      if vis.[i] then sel_loop M vis dist (i + 1) b bv (Acc_inv H (dec_step M i Hi))
      else
        let di := dist.[i] in
        if di <? bv then sel_loop M vis dist (i + 1) i di (Acc_inv H (dec_step M i Hi))
        else sel_loop M vis dist (i + 1) b bv (Acc_inv H (dec_step M i Hi))
  | right _ => b
  end.

(* Dijkstra: relax the edges u -> b, b = b .. M-1 unvisited, of weight
   T[V[u]][V[b]] <= d; ru = V[u]*n, du = dist[u]. *)
Fixpoint rel_loop (M : int) (V T : array int) (vis : array bool) (d ru du b : int)
    (dist : array int) (H : Acc (Zwf 0) (gap M b)) {struct H} : array int :=
  match bdec (b <? M) with
  | left Hb =>
      let dist' :=
        if vis.[b] then dist
        else
          let w := T.[ru + V.[b]] in
          if w <=? d then setmin dist b (du + w) else dist in
      rel_loop M V T vis d ru du (b + 1) dist' (Acc_inv H (dec_step M b Hb))
  | right _ => dist
  end.

(* Dijkstra: at most r more nodes to visit; tgt is home. *)
Fixpoint dij_loop (n M tgt : int) (V T : array int) (d r : int) (vis : array bool)
    (dist : array int) (H : Acc (Zwf 0) (φ r)) {struct H} : option int :=
  match bdec (0 <? r) with
  | left Hr =>
      let u := sel_loop M vis dist 0 M INF (Zwf_well_founded 0 (gap M 0)) in
      if u =? M then None
      else if u =? tgt then Some dist.[u]
      else
        let vis' := vis.[u <- true] in
        let dist' := rel_loop M V T vis' d (V.[u] * n) dist.[u] 0 dist
                       (Zwf_well_founded 0 (gap M 0)) in
        dij_loop n M tgt V T d (r - 1) vis' dist' (Acc_inv H (dec_down r Hr))
  | right _ => None
  end.

Definition slowleak_impl (x y : uint) (xs : array uint) (roads : array (uint * uint * uint)) : option uint :=
  let n := x in
  let T0 := diag_loop n 0 (PArray.make (n * n) INF) (Zwf_well_founded 0 (gap n 0)) in
  let m := PArray.length roads in
  let T1 := edge_loop n roads m 0 T0 (Zwf_well_founded 0 (gap m 0)) in
  let T := fw_k n 0 T1 (Zwf_well_founded 0 (gap n 0)) in
  let t := PArray.length xs in
  let M := t + 2 in
  let V := vx_loop xs t 0 (PArray.make M 0).[t + 1 <- n - 1]
             (Zwf_well_founded 0 (gap t 0)) in
  dij_loop n M (t + 1) V T y M (PArray.make M false) (PArray.make M INF).[0 <- 0]
    (Zwf_well_founded 0 (φ M)).

(* ------------------------------------------------------------------ *)
(* Uint63 / PArray plumbing                                            *)
(* ------------------------------------------------------------------ *)

Lemma INF_val : (φ INF) = 2305843009213693952%Z.
Proof. reflexivity. Qed.

Lemma eqbP : forall p q : int, Bool.reflect (p = q) (p =? q).
Proof. intros p q. apply Bool.iff_reflect. symmetry. apply eqb_spec. Qed.

Lemma ltbP : forall p q : int, Bool.reflect ((φ p) < (φ q))%Z (p <? q).
Proof. intros p q. apply Bool.iff_reflect. symmetry. apply ltb_spec. Qed.

Lemma lebP : forall p q : int, Bool.reflect ((φ p) <= (φ q))%Z (p <=? q).
Proof. intros p q. apply Bool.iff_reflect. symmetry. apply leb_spec. Qed.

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
Proof. intros. exact (get_make int b n i). Qed.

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

Lemma bget_make : forall (n i : int) (b : bool), (PArray.make n b).[i] = b.
Proof. intros. exact (get_make bool b n i). Qed.

Lemma blength_make : forall (n : int) (b : bool),
  PArray.length (PArray.make n b)
  = if n <=? PArray.max_length then n else PArray.max_length.
Proof. intros n b. exact (length_make bool n b). Qed.

Lemma sub1_val : forall x : int, (1 <= (φ x))%Z -> (φ (x - 1)) = ((φ x) - 1)%Z.
Proof. intros x H. sia. Qed.

Lemma setmin_len : forall T p s, PArray.length (setmin T p s) = PArray.length T.
Proof.
  intros T p s. unfold setmin. destruct (s <? T.[p]); [apply alength_set | reflexivity].
Qed.

Lemma setmin_get : forall T p s q, ((φ p) < (φ (PArray.length T)))%Z ->
  (φ ((setmin T p s).[q])) = if p =? q then Z.min (φ (T.[p])) (φ s) else (φ (T.[q])).
Proof.
  intros T p s q Hp. unfold setmin.
  destruct (eqbP p q) as [E | E].
  - subst q. destruct (ltbP s T.[p]).
    + rewrite aget_set_same by (rewrite ltb_spec; exact Hp). lia.
    + lia.
  - destruct (s <? T.[p]); [rewrite aget_set_other by exact E|]; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Floyd-Warshall                                                      *)
(* ------------------------------------------------------------------ *)

Section FW.

Variable n : int.
Hypothesis Hn : (2 <= (φ n) <= 500)%Z.
Variables ri rj rk : list N.

Definition inr (a : int) : Prop := ((φ a) < (φ n))%Z.
Definition C (T : array int) (a b : int) : Z := (φ (T.[a * n + b])).
Definition vtx (a : int) : N := Z.to_N ((φ a) + 1).

Lemma idx_val : forall a b, inr a -> inr b -> (φ (a * n + b)) = ((φ a) * (φ n) + (φ b))%Z.
Proof.
  unfold inr. intros a b Ha Hb.
  pose proof (to_Z_bounded a). pose proof (to_Z_bounded b).
  assert ((φ a) * (φ n) <= 499 * 500)%Z by nia.
  rewrite add_spec, mul_spec. rewrite (Z.mod_small ((φ a) * (φ n))) by lia.
  apply Z.mod_small. lia.
Qed.

Lemma pos_inj : forall a b c d, inr a -> inr b -> inr c -> inr d ->
  ((φ a) * (φ n) + (φ b) = (φ c) * (φ n) + (φ d))%Z -> a = c /\ b = d.
Proof.
  unfold inr. intros a b c d Ha Hb Hc Hd E.
  pose proof (to_Z_bounded a). pose proof (to_Z_bounded b).
  pose proof (to_Z_bounded c). pose proof (to_Z_bounded d).
  assert ((φ a) = (φ c)).
  { destruct (Z.lt_trichotomy (φ a) (φ c)) as [L | [L | L]]; [| exact L |]; nia. }
  split; apply to_Z_inj; lia.
Qed.

Lemma idx_lt : forall a b, inr a -> inr b -> ((φ (a * n + b)) < (φ n) * (φ n))%Z.
Proof.
  intros a b Ha Hb. rewrite idx_val by assumption. unfold inr in *. nia.
Qed.

Lemma C_setmin : forall T a b c d s,
  (φ (PArray.length T)) = ((φ n) * (φ n))%Z ->
  inr a -> inr b -> inr c -> inr d ->
  C (setmin T (a * n + b) s) c d =
  if ((a =? c) && (b =? d))%bool then Z.min (C T a b) (φ s) else C T c d.
Proof.
  intros T a b c d s HL Ha Hb Hc Hd. unfold C.
  rewrite setmin_get by (rewrite HL; apply idx_lt; assumption).
  destruct (eqbP (a * n + b) (c * n + d)) as [E | E].
  - assert ((φ (a * n + b)) = (φ (c * n + d))) as E' by (rewrite E; reflexivity).
    rewrite !idx_val in E' by assumption.
    destruct (pos_inj a b c d Ha Hb Hc Hd E') as [-> ->].
    rewrite !eqb_refl. reflexivity.
  - destruct (eqbP a c), (eqbP b d); try reflexivity.
    subst. contradiction.
Qed.

Lemma C_setmin_len : forall T p s,
  PArray.length (setmin T p s) = PArray.length T.
Proof. exact setmin_len. Qed.

Record fwinv (K : Z) (T : array int) : Prop := {
  fi_len : (φ (PArray.length T)) = ((φ n) * (φ n))%Z;
  fi_bnd : forall a b, inr a -> inr b -> (C T a b <= (φ INF))%Z;
  fi_diag : forall a, inr a -> C T a a = 0%Z;
  fi_walk : forall a b, inr a -> inr b -> (C T a b < (φ INF))%Z ->
    column_walk ri rj rk (vtx a) (vtx b) (Z.to_N (C T a b));
  fi_road : forall a b k, inr a -> inr b -> column_road ri rj rk (vtx a) (vtx b) k ->
    (C T a b <= Z.of_N k)%Z;
  fi_tri : forall a b c, inr a -> inr b -> inr c -> ((φ c) < K)%Z ->
    (C T a b <= C T a c + C T c b)%Z
}.

Lemma C_nonneg : forall T a b, (0 <= C T a b)%Z.
Proof. intros. unfold C. apply to_Z_bounded. Qed.

Lemma walk_app : forall u v w L1 L2,
  column_walk ri rj rk u v L1 -> column_walk ri rj rk v w L2 -> column_walk ri rj rk u w (L1 + L2).
Proof.
  intros u v w L1 L2 H1. revert L2. induction H1 as [u | u v' w' k L H HW IH];
    intros L2 H2.
  - exact H2.
  - rewrite <- N.add_assoc. econstructor; [exact H | apply IH; exact H2].
Qed.

Definition newc (T0 : array int) (k a b : int) : Z :=
  Z.min (C T0 a b) (C T0 a k + C T0 k b).

Definition stepped (T0 : array int) (k : int) (T : array int) (q : Z) : Prop :=
  (φ (PArray.length T)) = ((φ n) * (φ n))%Z /\
  forall a b, inr a -> inr b ->
    C T a b = if ((φ a) * (φ n) + (φ b) <? q)%Z then newc T0 k a b else C T0 a b.

Lemma newc_k : forall K T0 k a, fwinv K T0 -> inr k -> inr a ->
  newc T0 k k a = C T0 k a /\ newc T0 k a k = C T0 a k.
Proof.
  intros K T0 k a HI Hk Ha. unfold newc.
  rewrite (fi_diag _ _ HI k Hk).
  pose proof (C_nonneg T0 k a). pose proof (C_nonneg T0 a k). lia.
Qed.

Lemma stepped_k : forall K T0 k T q a, fwinv K T0 -> inr k -> inr a ->
  stepped T0 k T q -> C T k a = C T0 k a /\ C T a k = C T0 a k.
Proof.
  intros K T0 k T q a HI Hk Ha [_ HS].
  destruct (newc_k K T0 k a HI Hk Ha) as [E1 E2].
  rewrite (HS k a Hk Ha), (HS a k Ha Hk).
  destruct (_ <? q)%Z, (_ <? q)%Z; lia.
Qed.

Lemma fw_j_spec : forall K T0 k i, fwinv K T0 -> inr k -> inr i ->
  forall aik, (φ aik) = C T0 i k ->
  forall z j T H, gap n j = z -> ((φ j) <= (φ n))%Z ->
  stepped T0 k T ((φ i) * (φ n) + (φ j)) ->
  stepped T0 k (fw_j n (i * n) (k * n) aik j T H) ((φ i) * (φ n) + (φ n)).
Proof.
  intros K T0 k i HI Hk Hi aik Haik z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros j T H Hz Hj HS. destruct H as [HA]. simpl.
  destruct (bdec (j <? n)) as [Hjn | Hjn].
  - pose proof Hjn as Hj'. rewrite ltb_spec in Hj'.
    assert (Hj1 : (φ (j + 1)) = ((φ j) + 1)%Z) by sia.
    assert (Hjr : inr j) by exact Hj'.
    destruct (stepped_k K T0 k T _ j HI Hk Hjr HS) as [Ekj _].
    pose proof (fi_bnd _ _ HI i k Hi Hk). pose proof (fi_bnd _ _ HI k j Hk Hjr).
    pose proof (C_nonneg T0 i k). pose proof (C_nonneg T0 k j).
    assert (Hs : (φ (aik + T.[k * n + j])) = (C T0 i k + C T0 k j)%Z).
    { rewrite add_spec. change (φ (T.[k * n + j])) with (C T k j). rewrite Ekj, Haik. rewrite INF_val in *.
      apply Z.mod_small. lia. }
    destruct HS as [HL HS].
    eapply IH; [ | reflexivity | lia | ].
    + rewrite <- Hz. apply dec_step. exact Hjn.
    + split; [rewrite setmin_len; exact HL|].
      intros a b Ha Hb. rewrite (C_setmin T i j a b _ HL Hi Hjr Ha Hb).
      destruct (eqbP i a) as [<- | Ea]; destruct (eqbP j b) as [<- | Eb];
        simpl.
      * rewrite (HS i j Hi Hjr), Hs, Hj1.
        destruct (Z.ltb_spec ((φ i) * (φ n) + (φ j)) ((φ i) * (φ n) + (φ j))); [lia|].
        destruct (Z.ltb_spec ((φ i) * (φ n) + (φ j)) ((φ i) * (φ n) + ((φ j) + 1))); [|lia].
        reflexivity.
      * rewrite (HS i b Hi Hb). rewrite Hj1.
        destruct (Z.ltb_spec ((φ i) * (φ n) + (φ b)) ((φ i) * (φ n) + (φ j)));
        destruct (Z.ltb_spec ((φ i) * (φ n) + (φ b)) ((φ i) * (φ n) + ((φ j) + 1)));
          try reflexivity; exfalso; apply Eb; apply to_Z_inj; lia.
      * rewrite (HS a j Ha Hjr). rewrite Hj1.
        destruct (Z.ltb_spec ((φ a) * (φ n) + (φ j)) ((φ i) * (φ n) + (φ j)));
        destruct (Z.ltb_spec ((φ a) * (φ n) + (φ j)) ((φ i) * (φ n) + ((φ j) + 1)));
          try reflexivity; exfalso; apply Ea;
          destruct (pos_inj i j a j Hi Hjr Ha Hjr ltac:(lia)); auto.
      * rewrite (HS a b Ha Hb). rewrite Hj1.
        destruct (Z.ltb_spec ((φ a) * (φ n) + (φ b)) ((φ i) * (φ n) + (φ j)));
        destruct (Z.ltb_spec ((φ a) * (φ n) + (φ b)) ((φ i) * (φ n) + ((φ j) + 1)));
          try reflexivity; exfalso; apply Ea;
          destruct (pos_inj i j a b Hi Hjr Ha Hb ltac:(lia)); auto.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hjn.
    replace ((φ i) * (φ n) + (φ n))%Z with ((φ i) * (φ n) + (φ j))%Z by lia. exact HS.
Qed.

Lemma fw_i_spec : forall K T0 k, fwinv K T0 -> inr k ->
  forall z i T H, gap n i = z -> ((φ i) <= (φ n))%Z ->
  stepped T0 k T ((φ i) * (φ n)) ->
  stepped T0 k (fw_i n k (k * n) i T H) ((φ n) * (φ n)).
Proof.
  intros K T0 k HI Hk z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i T H Hz Hi HS. destruct H as [HA]. simpl.
  destruct (bdec (i <? n)) as [Hin | Hin].
  - pose proof Hin as Hi'. rewrite ltb_spec in Hi'.
    assert (Hi1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
    assert (Hir : inr i) by exact Hi'.
    destruct (stepped_k K T0 k T _ i HI Hk Hir HS) as [_ Eik].
    eapply IH; [ | reflexivity | lia | ].
    + rewrite <- Hz. apply dec_step. exact Hin.
    + rewrite Hi1. replace (((φ i) + 1) * (φ n))%Z with ((φ i) * (φ n) + (φ n))%Z by ring.
      eapply fw_j_spec; [exact HI | exact Hk | exact Hir | | reflexivity | | ].
      * exact Eik.
      * change (φ 0) with 0%Z. lia.
      * change (φ 0) with 0%Z. rewrite Z.add_0_r. exact HS.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hin.
    replace ((φ n) * (φ n))%Z with ((φ i) * (φ n))%Z by (f_equal; lia). exact HS.
Qed.

Lemma fw_step_inv : forall T0 k T1, fwinv (φ k) T0 -> inr k ->
  stepped T0 k T1 ((φ n) * (φ n)) -> fwinv ((φ k) + 1) T1.
Proof.
  intros T0 k T1 HI Hk [HL HS].
  assert (E : forall a b, inr a -> inr b -> C T1 a b = newc T0 k a b).
  { intros a b Ha Hb. rewrite (HS a b Ha Hb). unfold inr in *.
    destruct (Z.ltb_spec ((φ a) * (φ n) + (φ b)) ((φ n) * (φ n))); [reflexivity|].
    pose proof (to_Z_bounded a). pose proof (to_Z_bounded b). nia. }
  constructor.
  - exact HL.
  - intros a b Ha Hb. rewrite (E a b Ha Hb). unfold newc.
    pose proof (fi_bnd _ _ HI a b Ha Hb). lia.
  - intros a Ha. rewrite (E a a Ha Ha). unfold newc.
    rewrite (fi_diag _ _ HI a Ha).
    pose proof (C_nonneg T0 a k). pose proof (C_nonneg T0 k a). lia.
  - intros a b Ha Hb Hlt. rewrite (E a b Ha Hb) in *. unfold newc in *.
    pose proof (C_nonneg T0 a k). pose proof (C_nonneg T0 k b).
    destruct (Z.min_spec (C T0 a b) (C T0 a k + C T0 k b)) as [[_ M] | [_ M]];
      rewrite M in *.
    + apply (fi_walk _ _ HI a b Ha Hb Hlt).
    + rewrite Z2N.inj_add by assumption.
      apply walk_app with (vtx k).
      * apply (fi_walk _ _ HI a k Ha Hk). lia.
      * apply (fi_walk _ _ HI k b Hk Hb). lia.
  - intros a b r Ha Hb Hr. rewrite (E a b Ha Hb). unfold newc.
    pose proof (fi_road _ _ HI a b r Ha Hb Hr). lia.
  - intros a b c Ha Hb Hc Hck.
    rewrite (E a b Ha Hb), (E a c Ha Hc), (E c b Hc Hb). unfold newc.
    pose proof (C_nonneg T0 a k). pose proof (C_nonneg T0 k b).
    pose proof (C_nonneg T0 a c). pose proof (C_nonneg T0 c b).
    pose proof (C_nonneg T0 k c). pose proof (C_nonneg T0 c k).
    destruct (Z.eq_dec (φ c) (φ k)) as [Ec | Ec].
    + assert (c = k) by (apply to_Z_inj; exact Ec). subst c.
      rewrite (fi_diag _ _ HI k Hk). lia.
    + pose proof (fi_tri _ _ HI a b c Ha Hb Hc ltac:(lia)).
      pose proof (fi_tri _ _ HI k b c Hk Hb Hc ltac:(lia)).
      pose proof (fi_tri _ _ HI a k c Ha Hk Hc ltac:(lia)).
      lia.
Qed.

Lemma fw_k_spec : forall z k T H, gap n k = z -> ((φ k) <= (φ n))%Z ->
  fwinv (φ k) T -> fwinv (φ n) (fw_k n k T H).
Proof.
  intros z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros k T H Hz Hk HI. destruct H as [HA]. simpl.
  destruct (bdec (k <? n)) as [Hkn | Hkn].
  - pose proof Hkn as Hk'. rewrite ltb_spec in Hk'.
    assert (Hk1 : (φ (k + 1)) = ((φ k) + 1)%Z) by sia.
    assert (Hkr : inr k) by exact Hk'.
    eapply IH; [ | reflexivity | lia | ].
    + rewrite <- Hz. apply dec_step. exact Hkn.
    + rewrite Hk1. apply fw_step_inv with T; [exact HI | exact Hkr|].
      eapply fw_i_spec; [exact HI | exact Hkr | reflexivity | |].
      * change (φ 0) with 0%Z. lia.
      * change (φ 0) with 0%Z. split; [exact (fi_len _ _ HI)|].
        intros a b Ha Hb. pose proof (to_Z_bounded a). pose proof (to_Z_bounded b).
        destruct (Z.ltb_spec ((φ a) * (φ n) + (φ b)) (0 * (φ n))); [nia | reflexivity].
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hkn.
    replace (φ n) with (φ k) by lia. exact HI.
Qed.

Lemma fw_lower : forall T, fwinv (φ n) T ->
  (forall u v k, column_road ri rj rk u v k -> (1 <= Z.of_N v <= (φ n))%Z) ->
  forall u v L, column_walk ri rj rk u v L ->
  forall a, inr a -> u = vtx a ->
  exists b, inr b /\ v = vtx b /\ (C T a b <= Z.of_N L)%Z.
Proof.
  intros T HI Hrange u v L HW.
  induction HW as [u | u v w k L Hr HW IH]; intros a Ha Hu.
  - exists a. split; [exact Ha|]. split; [exact Hu|].
    rewrite (fi_diag _ _ HI a Ha). lia.
  - pose proof (Hrange _ _ _ Hr) as Hv.
    set (c := of_Z (Z.of_N v - 1)).
    assert (Hc : (φ c) = (Z.of_N v - 1)%Z).
    { unfold c. rewrite of_Z_spec. apply Z.mod_small.
      assert (wB = 9223372036854775808%Z) by reflexivity. lia. }
    assert (Hcr : inr c) by (unfold inr; lia).
    assert (Hvc : v = vtx c) by (unfold vtx; rewrite Hc; lia).
    destruct (IH c Hcr Hvc) as (b & Hb & Hwb & Hcb).
    exists b. split; [exact Hb|]. split; [exact Hwb|].
    subst u. rewrite Hvc in Hr.
    pose proof (fi_road _ _ HI a c k Ha Hcr Hr).
    pose proof (fi_tri _ _ HI a b c Ha Hb Hcr Hcr).
    lia.
Qed.

End FW.

Lemma road_sym : forall ri rj rk u v k,
  column_road ri rj rk u v k -> column_road ri rj rk v u k.
Proof.
  intros ri rj rk u v k (e & He & Hk & Huv). exists e. split; [exact He|].
  split; [exact Hk|]. tauto.
Qed.

Lemma walk_one : forall ri rj rk u v k,
  column_road ri rj rk u v k -> column_walk ri rj rk u v k.
Proof.
  intros ri rj rk u v k H. rewrite <- (N.add_0_r k).
  econstructor; [exact H | constructor].
Qed.

Section Init.

Variable n : int.
Hypothesis Hn : (2 <= (φ n) <= 500)%Z.
Variables ri rj rk : list N.

Record base (T : array int) : Prop := {
  ba_len : (φ (PArray.length T)) = ((φ n) * (φ n))%Z;
  ba_bnd : forall a b, inr n a -> inr n b -> (C n T a b <= (φ INF))%Z;
  ba_diag : forall a, inr n a -> C n T a a = 0%Z;
  ba_walk : forall a b, inr n a -> inr n b -> (C n T a b < (φ INF))%Z ->
    column_walk ri rj rk (vtx a) (vtx b) (Z.to_N (C n T a b))
}.

Lemma base_setmin : forall T u v s, base T -> inr n u -> inr n v ->
  column_walk ri rj rk (vtx u) (vtx v) (Z.to_N (φ s)) ->
  base (setmin T (u * n + v) s) /\
  (forall a b, inr n a -> inr n b -> (C n (setmin T (u * n + v) s) a b <= C n T a b)%Z) /\
  (C n (setmin T (u * n + v) s) u v <= (φ s))%Z.
Proof.
  intros T u v s HB Hu Hv HW.
  pose proof (ba_len _ HB) as HL.
  assert (E : forall a b, inr n a -> inr n b ->
    C n (setmin T (u * n + v) s) a b =
    if ((u =? a) && (v =? b))%bool then Z.min (C n T u v) (φ s) else C n T a b)
    by (intros; apply C_setmin; assumption).
  split; [|split].
  - constructor.
    + rewrite setmin_len. exact HL.
    + intros a b Ha Hb. rewrite (E a b Ha Hb).
      destruct (eqbP u a); destruct (eqbP v b); simpl; subst;
        pose proof (ba_bnd _ HB a b Ha Hb); lia.
    + intros a Ha. rewrite (E a a Ha Ha).
      destruct (eqbP u a); destruct (eqbP v a); simpl; subst;
        try apply (ba_diag _ HB); try assumption.
      rewrite (ba_diag _ HB a Ha). pose proof (to_Z_bounded s). lia.
    + intros a b Ha Hb. rewrite (E a b Ha Hb).
      destruct (eqbP u a); destruct (eqbP v b); simpl; subst;
        try apply (ba_walk _ HB); try assumption.
      intros Hlt. destruct (Z.min_spec (C n T a b) (φ s)) as [[_ M] | [_ M]];
        rewrite M in *; [apply (ba_walk _ HB); assumption | exact HW].
  - intros a b Ha Hb. rewrite (E a b Ha Hb).
    destruct (eqbP u a); destruct (eqbP v b); simpl; subst; lia.
  - rewrite (E u v Hu Hv). rewrite !eqb_refl. simpl. lia.
Qed.

Lemma C_set : forall T a b c d s,
  (φ (PArray.length T)) = ((φ n) * (φ n))%Z ->
  inr n a -> inr n b -> inr n c -> inr n d ->
  C n (T.[a * n + b <- s]) c d =
  if ((a =? c) && (b =? d))%bool then (φ s) else C n T c d.
Proof.
  intros T a b c d s HL Ha Hb Hc Hd. unfold C.
  destruct (eqbP (a * n + b) (c * n + d)) as [E | E].
  - rewrite <- E. rewrite aget_set_same
      by (rewrite ltb_spec, HL; apply idx_lt; assumption).
    assert ((φ (a * n + b)) = (φ (c * n + d))) as E' by (rewrite E; reflexivity).
    rewrite !idx_val in E' by assumption.
    destruct (pos_inj n Hn a b c d Ha Hb Hc Hd E') as [-> ->].
    rewrite !eqb_refl. reflexivity.
  - rewrite aget_set_other by exact E.
    destruct (eqbP a c), (eqbP b d); try reflexivity.
    subst. contradiction.
Qed.

Definition dinv (i : int) (T : array int) : Prop :=
  (φ (PArray.length T)) = ((φ n) * (φ n))%Z /\
  forall a b, inr n a -> inr n b ->
    C n T a b = if (((φ a) =? (φ b))%Z && ((φ a) <? (φ i))%Z)%bool then 0%Z else (φ INF).

Lemma diag_spec : forall z i T H, gap n i = z -> ((φ i) <= (φ n))%Z ->
  dinv i T -> dinv n (diag_loop n i T H).
Proof.
  intros z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i T H Hz Hi [HL HD]. destruct H as [HA]. simpl.
  destruct (bdec (i <? n)) as [Hin | Hin].
  - pose proof Hin as Hi'. rewrite ltb_spec in Hi'.
    assert (Hi1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
    assert (Hir : inr n i) by exact Hi'.
    eapply IH; [ | reflexivity | lia | ].
    + rewrite <- Hz. apply dec_step. exact Hin.
    + split; [rewrite alength_set; exact HL|].
      intros a b Ha Hb. rewrite (C_set T i i a b 0 HL Hir Hir Ha Hb), Hi1.
      destruct (eqbP i a) as [Ea|Ea]; destruct (eqbP i b) as [Eb|Eb]; simpl.
      * subst a b. rewrite Z.eqb_refl. simpl.
        rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
      * rewrite (HD a b Ha Hb). subst a.
        destruct (Z.eqb_spec (φ i) (φ b)) as [E|E];
          [exfalso; apply Eb; apply to_Z_inj; exact E | reflexivity].
      * rewrite (HD a b Ha Hb). subst b.
        destruct (Z.eqb_spec (φ a) (φ i)) as [E|E];
          [exfalso; apply Ea; apply to_Z_inj; symmetry; exact E | reflexivity].
      * rewrite (HD a b Ha Hb).
        destruct (Z.eqb_spec (φ a) (φ b)); [|reflexivity]. simpl.
        destruct (Z.ltb_spec (φ a) (φ i)); destruct (Z.ltb_spec (φ a) ((φ i) + 1));
          try reflexivity; try lia.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hin.
    split; [exact HL|]. intros a b Ha Hb. rewrite (HD a b Ha Hb).
    replace (φ i) with (φ n) by lia. reflexivity.
Qed.

Lemma dinv_base : forall T, dinv n T -> base T.
Proof.
  intros T [HL HD]. constructor.
  - exact HL.
  - intros a b Ha Hb. rewrite (HD a b Ha Hb).
    destruct (_ && _)%bool; rewrite ?INF_val; lia.
  - intros a Ha. rewrite (HD a a Ha Ha). rewrite Z.eqb_refl.
    unfold inr in Ha. destruct (Z.ltb_spec (φ a) (φ n)); [reflexivity | lia].
  - intros a b Ha Hb. rewrite (HD a b Ha Hb).
    destruct (Z.eqb_spec (φ a) (φ b)) as [E|E]; simpl.
    + destruct (_ <? _)%Z; intros Hlt; [| lia].
      assert (a = b) by (apply to_Z_inj; exact E). subst. constructor.
    + intros Hlt; lia.
Qed.

Variables (roads : array (uint * uint * uint)) (m : int).
Local Notation start i := (road_start roads i).
Local Notation finish i := (road_end roads i).
Local Notation weight i := (road_length roads i).
Hypothesis Hedge : forall e, ((φ e) < (φ m))%Z ->
  (1 <= (φ (start e)) <= (φ n))%Z /\ (1 <= (φ (finish e)) <= (φ n))%Z /\
  column_road ri rj rk (Z.to_N (φ (start e))) (Z.to_N (φ (finish e))) (Z.to_N (φ (weight e))).

Definition einv (e : int) (T : array int) : Prop :=
  base T /\ forall e', ((φ e') < (φ e))%Z ->
    (C n T (start e' - 1) (finish e' - 1) <= (φ (weight e')))%Z /\
    (C n T (finish e' - 1) (start e' - 1) <= (φ (weight e')))%Z.

Lemma edge_spec : forall z e T H, gap m e = z -> ((φ e) <= (φ m))%Z ->
  einv e T -> einv m (edge_loop n roads m e T H).
Proof.
  assert (sub_lt : forall a b : Z, (a <= b -> a - 1 < b)%Z) by (intros; lia).
  intros z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros e T H Hz He [HB HE]. destruct H as [HA]. simpl.
  destruct (bdec (e <? m)) as [Hem | Hem].
  - pose proof Hem as He'. rewrite ltb_spec in He'.
    assert (He1 : (φ (e + 1)) = ((φ e) + 1)%Z) by sia.
    destruct (Hedge e He') as (Hi & Hj & Hr).
    assert (Hu : (φ (start e - 1)) = ((φ (start e)) - 1)%Z) by (apply sub1_val; lia).
    assert (Hv : (φ (finish e - 1)) = ((φ (finish e)) - 1)%Z) by (apply sub1_val; lia).
    set (u := start e - 1) in *. set (v := finish e - 1) in *.
    assert (Hur : inr n u).
    { unfold inr. rewrite Hu. exact (sub_lt _ _ (proj2 Hi)). }
    assert (Hvr : inr n v).
    { unfold inr. rewrite Hv. exact (sub_lt _ _ (proj2 Hj)). }
    assert (Vu : vtx u = Z.to_N (φ (start e))) by (unfold vtx; rewrite Hu, Z.sub_add; reflexivity).
    assert (Vv : vtx v = Z.to_N (φ (finish e))) by (unfold vtx; rewrite Hv, Z.sub_add; reflexivity).
    destruct (base_setmin T u v (weight e) HB Hur Hvr)
      as (HB1 & Hm1 & Hc1).
    { rewrite Vu, Vv. apply walk_one. exact Hr. }
    destruct (base_setmin (setmin T (u * n + v) (weight e)) v u (weight e) HB1 Hvr Hur)
      as (HB2 & Hm2 & Hc2).
    { rewrite Vu, Vv. apply walk_one. apply road_sym. exact Hr. }
    assert (Ele : (φ (e + 1) <= φ m)%Z) by (clear - He1 He'; rewrite He1; lia).
    assert (D : Zwf 0 (gap m (e + 1)) z) by (rewrite <- Hz; apply dec_step; exact Hem).
    refine (IH _ D _ _ _ eq_refl Ele _).
    split; [exact HB2|].
      intros e' He''. rewrite He1 in He''.
      destruct (Z.eq_dec (φ e') (φ e)) as [Ee | Ee].
      * assert (e' = e) by (apply to_Z_inj; exact Ee). subst e'. fold u v.
        split; [exact (Z.le_trans _ _ _ (Hm2 u v Hur Hvr) Hc1) | exact Hc2].
      * assert (Hprev : (φ e' < φ e)%Z) by (clear - He'' Ee; lia).
        destruct (HE e' Hprev) as [H1 H2].
        destruct (Hedge e' (Z.lt_trans _ _ _ Hprev He')) as (Hi' & Hj' & _).
        assert (inr n (start e' - 1)) by (unfold inr; rewrite sub1_val by exact (proj1 Hi'); exact (sub_lt _ _ (proj2 Hi'))).
        assert (inr n (finish e' - 1)) by (unfold inr; rewrite sub1_val by exact (proj1 Hj'); exact (sub_lt _ _ (proj2 Hj'))).
        split; eapply Z.le_trans; [apply Hm2 | eapply Z.le_trans; [apply Hm1 | exact H1]
                                 | apply Hm2 | eapply Z.le_trans; [apply Hm1 | exact H2]]; assumption.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hem.
    replace m with e by (apply to_Z_inj; lia). split; assumption.
Qed.

Hypothesis Hroad : forall u v k, column_road ri rj rk u v k -> exists e, ((φ e) < (φ m))%Z /\
  Z.of_N k = (φ (weight e)) /\
  ((Z.of_N u = (φ (start e)) /\ Z.of_N v = (φ (finish e))) \/
   (Z.of_N u = (φ (finish e)) /\ Z.of_N v = (φ (start e)))).

Lemma einv_fwinv : forall T, einv m T -> fwinv n ri rj rk 0 T.
Proof.
  intros T [HB HE]. constructor.
  - exact (ba_len _ HB).
  - exact (ba_bnd _ HB).
  - exact (ba_diag _ HB).
  - exact (ba_walk _ HB).
  - intros a b k Ha Hb Hr.
    destruct (Hroad _ _ _ Hr) as (e & He & Hk & Hab).
    destruct (Hedge e He) as (Hi & Hj & _).
    destruct (HE e He) as [H1 H2].
    unfold vtx in Hab. unfold inr in Ha, Hb.
    pose proof (to_Z_bounded a). pose proof (to_Z_bounded b).
    destruct Hab as [[Ea Eb] | [Ea Eb]].
    + assert (a = start e - 1) by (apply to_Z_inj; rewrite sub1_val; lia).
      assert (b = finish e - 1) by (apply to_Z_inj; rewrite sub1_val; lia).
      subst a b. rewrite Hk. exact H1.
    + assert (a = finish e - 1) by (apply to_Z_inj; rewrite sub1_val; lia).
      assert (b = start e - 1) by (apply to_Z_inj; rewrite sub1_val; lia).
      subst a b. rewrite Hk. exact H2.
  - intros a b c _ _ _ Hc. pose proof (to_Z_bounded c). lia.
Qed.

End Init.

(* ------------------------------------------------------------------ *)
(* Dijkstra                                                            *)
(* ------------------------------------------------------------------ *)

(* the number of unvisited cells among 0 .. k-1 (proof side only) *)
Fixpoint ucnt (vis : array bool) (k : nat) : nat :=
  match k with
  | O => O
  | S k' => (ucnt vis k' + (if vis.[of_Z (Z.of_nat k')] then 0 else 1))%nat
  end.

Lemma ofnat_val : forall k : nat, (Z.of_nat k < 4194304)%Z ->
  (φ (of_Z (Z.of_nat k))) = Z.of_nat k.
Proof.
  intros k Hk. rewrite of_Z_spec. apply Z.mod_small.
  assert (wB = 9223372036854775808%Z) by reflexivity. lia.
Qed.

Lemma ucnt_set : forall vis u, (u <? PArray.length vis) = true -> vis.[u] = false ->
  forall k : nat, (Z.of_nat k < 4194304)%Z ->
  (ucnt (vis.[u <- true]) k + (if ((φ u) <? Z.of_nat k)%Z then 1 else 0) = ucnt vis k)%nat.
Proof.
  intros vis u Hu Hf k. induction k as [| k IH]; intros Hk.
  - simpl. pose proof (to_Z_bounded u). destruct (Z.ltb_spec (φ u) 0); [lia | reflexivity].
  - cbn [ucnt]. specialize (IH ltac:(lia)).
    pose proof (ofnat_val k ltac:(lia)) as Ek.
    destruct (eqbP u (of_Z (Z.of_nat k))) as [E | E].
    + rewrite <- E. rewrite bget_set_same by exact Hu. rewrite Hf.
      assert ((φ u) = Z.of_nat k) by (rewrite E; exact Ek).
      destruct (Z.ltb_spec (φ u) (Z.of_nat k)); [lia|].
      destruct (Z.ltb_spec (φ u) (Z.of_nat (S k))); [|lia]. lia.
    + rewrite bget_set_other by exact E.
      assert ((φ u) <> Z.of_nat k) by (intro F; apply E; apply to_Z_inj; lia).
      destruct (Z.ltb_spec (φ u) (Z.of_nat k));
        destruct (Z.ltb_spec (φ u) (Z.of_nat (S k))); try lia.
Qed.

Lemma ucnt_pos : forall vis u, vis.[u] = false ->
  forall k : nat, (Z.of_nat k < 4194304)%Z -> ((φ u) < Z.of_nat k)%Z ->
  (0 < ucnt vis k)%nat.
Proof.
  intros vis u Hf k. induction k as [| k IH]; intros Hk Hu.
  - lia.
  - simpl. destruct (Z.eq_dec (φ u) (Z.of_nat k)) as [E | E].
    + assert (u = of_Z (Z.of_nat k)) by (apply to_Z_inj; rewrite ofnat_val by lia; exact E).
      subst u. rewrite Hf. lia.
    + specialize (IH ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma ucnt_make : forall M k, ucnt (PArray.make M false) k = k.
Proof.
  intros M k. induction k as [| k IH]; [reflexivity|].
  simpl. rewrite IH, bget_make. lia.
Qed.

Section Dij.

Variables (n M tgt d : int) (V T : array int) (w : int -> int -> Z).
Hypothesis HM : (2 <= (φ M) <= 501)%Z.
Hypothesis Htgt : (0 < (φ tgt) < (φ M))%Z.
Hypothesis Hd : ((φ d) < 2147483648)%Z.
Hypothesis Hw : forall a b, (0 <= w a b)%Z.
Hypothesis Hwdef : forall a b, ((φ a) < (φ M))%Z -> ((φ b) < (φ M))%Z ->
  (φ (T.[V.[a] * n + V.[b]])) = w a b.

Inductive dp : int -> Z -> Prop :=
  | dp_src : dp 0 0
  | dp_step : forall a b L, dp a L -> a <> tgt -> ((φ b) < (φ M))%Z ->
      (w a b <= (φ d))%Z -> dp b (L + w a b).

Lemma dp_range : forall a L, dp a L -> ((φ a) < (φ M))%Z /\ (0 <= L)%Z.
Proof.
  intros a L H. induction H as [| a b L H IH Ha Hb Hw'].
  - change (φ 0) with 0%Z. lia.
  - pose proof (Hw a b). lia.
Qed.

Record dji (vis : array bool) (dist : array int) : Prop := {
  dj_lv : (φ (PArray.length vis)) = (φ M);
  dj_ld : (φ (PArray.length dist)) = (φ M);
  dj_bnd : forall a, ((φ a) < (φ M))%Z -> ((φ (dist.[a])) <= (φ INF))%Z;
  dj_src : (φ (dist.[0])) = 0%Z;
  dj_d1 : forall a, ((φ a) < (φ M))%Z -> ((φ (dist.[a])) < (φ INF))%Z -> dp a (φ (dist.[a]));
  dj_d2 : forall a, ((φ a) < (φ M))%Z -> vis.[a] = true ->
    forall L, dp a L -> ((φ (dist.[a])) <= L)%Z;
  dj_d3 : forall a b, ((φ a) < (φ M))%Z -> ((φ b) < (φ M))%Z -> vis.[a] = true -> vis.[b] = false ->
    a <> tgt -> (w a b <= (φ d))%Z -> ((φ (dist.[b])) <= (φ (dist.[a])) + w a b)%Z;
  dj_tgt : vis.[tgt] = false
}.

Lemma cut : forall vis dist, dji vis dist -> forall a L, dp a L ->
  vis.[a] = true \/
  exists x, ((φ x) < (φ M))%Z /\ vis.[x] = false /\ ((φ (dist.[x])) <= L)%Z.
Proof.
  intros vis dist HI a L H.
  induction H as [| a b L H IH Ha Hb Hw'].
  - destruct (vis.[0]) eqn:E; [left; reflexivity|].
    right. exists 0. change (φ 0) with 0%Z. rewrite (dj_src _ _ HI). split; [lia|].
    split; [exact E | lia].
  - pose proof (dp_range a L H) as [Har HL]. pose proof (Hw a b).
    destruct IH as [Va | (x & Hx & Vx & Dx)].
    + destruct (vis.[b]) eqn:Vb; [left; reflexivity|].
      right. exists b. split; [exact Hb|]. split; [exact Vb|].
      pose proof (dj_d3 _ _ HI a b Har Hb Va Vb Ha Hw').
      pose proof (dj_d2 _ _ HI a Har Va L H). lia.
    + right. exists x. split; [exact Hx|]. split; [exact Vx | lia].
Qed.

(* the selection scan *)
Definition selr (vis : array bool) (dist : array int) (u : int) : Prop :=
  (u = M /\ forall x, ((φ x) < (φ M))%Z -> vis.[x] = false -> ((φ INF) <= (φ (dist.[x])))%Z) \/
  (((φ u) < (φ M))%Z /\ vis.[u] = false /\ ((φ (dist.[u])) < (φ INF))%Z /\
   forall x, ((φ x) < (φ M))%Z -> vis.[x] = false -> ((φ (dist.[u])) <= (φ (dist.[x])))%Z).

Lemma sel_spec : forall vis dist z i b bv H, gap M i = z -> ((φ i) <= (φ M))%Z ->
  ((b = M /\ bv = INF) \/
   (((φ b) < (φ M))%Z /\ vis.[b] = false /\ dist.[b] = bv /\ ((φ bv) < (φ INF))%Z)) ->
  (forall x, ((φ x) < (φ i))%Z -> vis.[x] = false -> ((φ bv) <= (φ (dist.[x])))%Z) ->
  selr vis dist (sel_loop M vis dist i b bv H).
Proof.
  intros vis dist z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i b bv H Hz Hi Hb Hx. destruct H as [HA]. simpl.
  destruct (bdec (i <? M)) as [Him | Him].
  - pose proof Him as Hi'. rewrite ltb_spec in Hi'.
    assert (Hi1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
    assert (Hdec : Zwf 0 (gap M (i + 1)) z) by (rewrite <- Hz; apply dec_step; exact Him).
    destruct (vis.[i]) eqn:Vi.
    + eapply IH; [exact Hdec | reflexivity | lia | exact Hb |].
      intros x Hx' Vx. rewrite Hi1 in Hx'.
      destruct (Z.eq_dec (φ x) (φ i)) as [E|E].
      * assert (x = i) by (apply to_Z_inj; exact E). subst. congruence.
      * apply Hx; [lia | exact Vx].
    + destruct (ltbP (dist.[i]) bv) as [Lt | Ge].
      * eapply IH; [exact Hdec | reflexivity | lia | |].
        -- right. split; [exact Hi'|]. split; [exact Vi|]. split; [reflexivity|].
           destruct Hb as [[_ ->] | (_ & _ & _ & Hbv)]; lia.
        -- intros x Hx' Vx. rewrite Hi1 in Hx'.
           destruct (Z.eq_dec (φ x) (φ i)) as [E|E].
           ++ assert (x = i) by (apply to_Z_inj; exact E). subst. lia.
           ++ pose proof (Hx x ltac:(lia) Vx). lia.
      * eapply IH; [exact Hdec | reflexivity | lia | exact Hb |].
        intros x Hx' Vx. rewrite Hi1 in Hx'.
        destruct (Z.eq_dec (φ x) (φ i)) as [E|E].
        -- assert (x = i) by (apply to_Z_inj; exact E). subst. lia.
        -- apply Hx; [lia | exact Vx].
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Him.
    destruct Hb as [[-> ->] | (Hb & Vb & Db & Hbv)].
    + left. split; [reflexivity|]. intros x Hx' Vx. apply Hx; [lia | exact Vx].
    + right. split; [exact Hb|]. split; [exact Vb|]. rewrite Db. split; [exact Hbv|].
      intros x Hx' Vx. apply Hx; [lia | exact Vx].
Qed.

(* the relaxation *)
Definition fr (vis : array bool) (dist : array int) (u c : int) : Z :=
  if vis.[c] then (φ (dist.[c]))
  else if (w u c <=? (φ d))%Z then Z.min (φ (dist.[c])) ((φ (dist.[u])) + w u c)
  else (φ (dist.[c])).

Lemma rel_spec : forall vis dist u, ((φ u) < (φ M))%Z ->
  ((φ (dist.[u])) < (φ INF))%Z ->
  forall z b D H, gap M b = z -> ((φ b) <= (φ M))%Z ->
  (φ (PArray.length D)) = (φ M) ->
  (forall c, ((φ c) < (φ M))%Z ->
     (φ (D.[c])) = if ((φ c) <? (φ b))%Z then fr vis dist u c else (φ (dist.[c]))) ->
  (φ (PArray.length (rel_loop M V T vis d (V.[u] * n) dist.[u] b D H))) = (φ M) /\
  forall c, ((φ c) < (φ M))%Z ->
    (φ ((rel_loop M V T vis d (V.[u] * n) dist.[u] b D H).[c])) = fr vis dist u c.
Proof.
  intros vis dist u Hu Hdu z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros b D H Hz Hb HL HD. destruct H as [HA]. simpl.
  destruct (bdec (b <? M)) as [Hbm | Hbm].
  - pose proof Hbm as Hb'. rewrite ltb_spec in Hb'.
    assert (Hb1 : (φ (b + 1)) = ((φ b) + 1)%Z) by sia.
    assert (Hdec : Zwf 0 (gap M (b + 1)) z) by (rewrite <- Hz; apply dec_step; exact Hbm).
    assert (Hwb := Hwdef u b Hu Hb').
    set (D' := if vis.[b] then D else
                 if T.[V.[u] * n + V.[b]] <=? d
                 then setmin D b (dist.[u] + T.[V.[u] * n + V.[b]]) else D).
    assert (HL' : (φ (PArray.length D')) = (φ M)).
    { unfold D'. destruct (vis.[b]); [exact HL|].
      destruct (_ <=? d); [rewrite setmin_len|]; exact HL. }
    assert (HD' : forall c, ((φ c) < (φ M))%Z ->
       (φ (D'.[c])) = if ((φ c) <? (φ b) + 1)%Z then fr vis dist u c else (φ (dist.[c]))).
    { intros c Hc.
      destruct (Z.eq_dec (φ c) (φ b)) as [E|E].
      - assert (c = b) by (apply to_Z_inj; exact E). subst c.
        rewrite (proj2 (Z.ltb_lt _ _)) by lia.
        unfold D', fr. destruct (vis.[b]) eqn:Vb.
        + rewrite (HD b Hc). rewrite Z.ltb_irrefl. reflexivity.
        + destruct (lebP (T.[V.[u] * n + V.[b]]) d) as [Le | Gt];
            rewrite Hwb in *.
          * rewrite (proj2 (Z.leb_le _ _)) by exact Le.
            rewrite setmin_get by (rewrite HL; exact Hc). rewrite eqb_refl.
            rewrite (HD b Hc). rewrite Z.ltb_irrefl.
            f_equal. rewrite add_spec, Hwb. apply Z.mod_small.
            pose proof (to_Z_bounded (dist.[u])).
            assert (wB = 9223372036854775808%Z) by reflexivity.
            rewrite INF_val in Hdu. pose proof (Hw u b). lia.
          * rewrite (proj2 (Z.leb_gt _ _)) by lia.
            rewrite (HD b Hc). rewrite Z.ltb_irrefl. reflexivity.
      - assert (Ebc : b <> c) by (intro F; apply E; rewrite F; reflexivity).
        assert (D'.[c] = D.[c]) as ->.
        { unfold D'. destruct (vis.[b]); [reflexivity|].
          destruct (_ <=? d); [|reflexivity].
          unfold setmin. destruct (dist.[u] + T.[V.[u] * n + V.[b]] <? D.[b]); [|reflexivity].
          apply aget_set_other. exact Ebc. }
        rewrite (HD c Hc).
        destruct (Z.ltb_spec (φ c) (φ b)); destruct (Z.ltb_spec (φ c) ((φ b) + 1));
          try reflexivity; lia. }
    eapply IH; [exact Hdec | reflexivity | lia | exact HL' |].
    intros c Hc. rewrite Hb1. exact (HD' c Hc).
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hbm.
    split; [exact HL|]. intros c Hc. rewrite (HD c Hc).
    rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
Qed.

Lemma dij_step_inv : forall vis dist u, dji vis dist -> ((φ u) < (φ M))%Z ->
  vis.[u] = false -> ((φ (dist.[u])) < (φ INF))%Z ->
  (forall x, ((φ x) < (φ M))%Z -> vis.[x] = false -> ((φ (dist.[u])) <= (φ (dist.[x])))%Z) ->
  u <> tgt ->
  dji (vis.[u <- true])
      (rel_loop M V T (vis.[u <- true]) d (V.[u] * n) dist.[u] 0 dist
         (Zwf_well_founded 0 (gap M 0))).
Proof.
  intros vis dist u HI Hu Vu Du Hmin Hut.
  set (vis' := vis.[u <- true]).
  destruct (rel_spec vis' dist u Hu Du _ 0 dist (Zwf_well_founded 0 (gap M 0))
              eq_refl ltac:(change (φ 0) with 0%Z; lia) (dj_ld _ _ HI))
    as [HRL HR].
  { intros c Hc. pose proof (to_Z_bounded c). change (φ 0) with 0%Z.
    destruct (Z.ltb_spec (φ c) 0); [lia | reflexivity]. }
  set (R := rel_loop M V T vis' d (V.[u] * n) dist.[u] 0 dist
              (Zwf_well_founded 0 (gap M 0))) in *.
  assert (Vu' : vis'.[u] = true).
  { unfold vis'. apply bget_set_same. rewrite ltb_spec, (dj_lv _ _ HI). exact Hu. }
  assert (Vo : forall c, c <> u -> vis'.[c] = vis.[c]).
  { intros c Hc. unfold vis'. apply bget_set_other. intro F; apply Hc; symmetry; exact F. }
  assert (D2u : forall L, dp u L -> ((φ (dist.[u])) <= L)%Z).
  { intros L HL. destruct (cut vis dist HI u L HL) as [V1 | (x & Hx & Vx & Dx)].
    - congruence.
    - pose proof (Hmin x Hx Vx). lia. }
  assert (frle : forall c, (fr vis' dist u c <= (φ (dist.[c])))%Z).
  { intros c. unfold fr. destruct (vis'.[c]); [lia|].
    destruct (_ <=? _)%Z; lia. }
  assert (frvis : forall c, vis'.[c] = true -> fr vis' dist u c = (φ (dist.[c]))).
  { intros c Vc. unfold fr. rewrite Vc. reflexivity. }
  assert (frcases : forall c, fr vis' dist u c = (φ (dist.[c])) \/
            (vis'.[c] = false /\ (w u c <= (φ d))%Z /\
             fr vis' dist u c = ((φ (dist.[u])) + w u c)%Z)).
  { intros c. unfold fr. destruct (vis'.[c]) eqn:Vc; [left; reflexivity|].
    destruct (Z.leb_spec (w u c) (φ d)); [|left; reflexivity].
    destruct (Z.min_spec (φ (dist.[c])) ((φ (dist.[u])) + w u c)) as [[_ ->] | [_ ->]];
      [left; reflexivity | right; auto]. }
  assert (HM0 : ((φ 0) < (φ M))%Z) by (change (φ 0) with 0%Z; lia).
  constructor.
  - unfold vis'. rewrite blength_set. exact (dj_lv _ _ HI).
  - exact HRL.
  - intros a Ha. rewrite (HR a Ha). pose proof (frle a). pose proof (dj_bnd _ _ HI a Ha). lia.
  - pose proof (HR 0 HM0) as E0. pose proof (frle 0). pose proof (to_Z_bounded (R.[0])).
    rewrite (dj_src _ _ HI) in *. lia.
  - intros a Ha Hlt. rewrite (HR a Ha) in *.
    destruct (frcases a) as [E | (Va & Hwa & E)]; rewrite E in *.
    + apply (dj_d1 _ _ HI a Ha Hlt).
    + apply dp_step; [ | exact Hut | exact Ha | exact Hwa].
      apply (dj_d1 _ _ HI u Hu Du).
  - intros a Ha Va' L HL. rewrite (HR a Ha), (frvis a Va').
    destruct (eqbP a u) as [Ea | Ea].
    + subst a. apply D2u. exact HL.
    + rewrite (Vo a Ea) in Va'. apply (dj_d2 _ _ HI a Ha Va' L HL).
  - intros a b Ha Hb Va' Vb' Hat Hwab. rewrite (HR a Ha), (HR b Hb), (frvis a Va').
    assert (Hbu : b <> u) by (intro F; subst b; congruence).
    assert (Vb : vis.[b] = false) by (rewrite <- (Vo b Hbu); exact Vb').
    destruct (eqbP a u) as [Ea | Ea].
    + subst a. unfold fr. rewrite Vb'.
      destruct (Z.leb_spec (w u b) (φ d)); [lia | lia].
    + rewrite (Vo a Ea) in Va'.
      pose proof (dj_d3 _ _ HI a b Ha Hb Va' Vb Hat Hwab). pose proof (frle b). lia.
  - rewrite (Vo tgt (fun F => Hut (eq_sym F))). exact (dj_tgt _ _ HI).
Qed.

Definition dij_res (o : option int) : Prop :=
  match o with
  | Some D => dp tgt (φ D) /\ forall L, dp tgt L -> ((φ D) <= L)%Z
  | None => forall L, dp tgt L -> ((φ INF) <= L)%Z
  end.

Lemma dij_spec : forall z r vis dist H, (φ r) = z -> dji vis dist ->
  ucnt vis (Z.to_nat (φ M)) = Z.to_nat (φ r) ->
  dij_res (dij_loop n M tgt V T d r vis dist H).
Proof.
  intros z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros r vis dist H Hz HI Hc. destruct H as [HA]. simpl.
  destruct (bdec (0 <? r)) as [Hr | Hr].
  - pose proof (sel_spec vis dist _ 0 M INF (Zwf_well_founded 0 (gap M 0)) eq_refl
                  ltac:(change (φ 0) with 0%Z; lia) (or_introl (conj eq_refl eq_refl))
                  ltac:(intros x Hx; pose proof (to_Z_bounded x);
                        change (φ 0) with 0%Z in Hx; lia)) as HS.
    set (u := sel_loop M vis dist 0 M INF (Zwf_well_founded 0 (gap M 0))) in *.
    destruct HS as [[Eu Hall] | (Hu & Vu & Du & Hmin)].
    + rewrite Eu, eqb_refl. intros L HL.
      destruct (cut vis dist HI tgt L HL) as [V1 | (x & Hx & Vx & Dx)].
      * rewrite (dj_tgt _ _ HI) in V1. discriminate.
      * pose proof (Hall x Hx Vx). lia.
    + assert (EuM : (u =? M) = false)
        by (apply eqb_false_spec; intro F; rewrite F in Hu; lia).
      rewrite EuM.
      destruct (eqbP u tgt) as [Et | Et].
      * split.
        -- rewrite <- Et. apply (dj_d1 _ _ HI u Hu Du).
        -- intros L HL. rewrite <- Et in HL.
           destruct (cut vis dist HI u L HL) as [V1 | (x & Hx & Vx & Dx)].
           ++ congruence.
           ++ pose proof (Hmin x Hx Vx). lia.
      * assert (Hr' : (0 < (φ r))%Z) by (rewrite ltb_spec in Hr; exact Hr).
        eapply IH; [ | reflexivity | |].
        -- rewrite <- Hz. apply dec_down. exact Hr.
        -- apply dij_step_inv; assumption.
        -- assert (Hlt : (u <? PArray.length vis) = true)
             by (rewrite ltb_spec, (dj_lv _ _ HI); exact Hu).
           pose proof (ucnt_set vis u Hlt Vu (Z.to_nat (φ M)) ltac:(lia)) as E.
           rewrite Z2Nat.id in E by lia.
           destruct (Z.ltb_spec (φ u) (φ M)); [|lia].
           assert ((φ (r - 1)) = ((φ r) - 1)%Z) by sia. lia.
  - exfalso. rewrite <- Bool.not_true_iff_false, ltb_spec in Hr.
    change (φ 0) with 0%Z in Hr.
    pose proof (ucnt_pos vis tgt (dj_tgt _ _ HI) (Z.to_nat (φ M)) ltac:(lia) ltac:(lia)).
    pose proof (to_Z_bounded r). lia.
Qed.

End Dij.

(* ------------------------------------------------------------------ *)
(* The intersections of the Dijkstra nodes                             *)
(* ------------------------------------------------------------------ *)

Definition vxinv (n : int) (xs : array int) (t i : int) (V : array int) : Prop :=
  (φ (PArray.length V)) = ((φ t) + 2)%Z /\ (φ (V.[0])) = 0%Z /\
  (φ (V.[t + 1])) = ((φ n) - 1)%Z /\
  forall a, (1 <= (φ a) <= (φ i))%Z -> (φ (V.[a])) = ((φ (xs.[a - 1])) - 1)%Z.

Lemma vx_spec : forall (n : int) (xs : array int) (t : int), ((φ t) < 500)%Z ->
  (forall i, ((φ i) < (φ t))%Z -> (1 <= (φ (xs.[i])))%Z) ->
  forall z i V H, gap t i = z -> ((φ i) <= (φ t))%Z ->
  vxinv n xs t i V -> vxinv n xs t t (vx_loop xs t i V H).
Proof.
  intros n xs t Ht Hxs z.
  induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros i V H Hz Hi (HL & H0 & Ht1 & HV). destruct H as [HA]. simpl.
  destruct (bdec (i <? t)) as [Hit | Hit].
  - pose proof Hit as Hi'. rewrite ltb_spec in Hi'.
    assert (Hi1 : (φ (i + 1)) = ((φ i) + 1)%Z) by sia.
    assert (Ht1' : (φ (t + 1)) = ((φ t) + 1)%Z) by sia.
    assert (Hlt : (i + 1 <? PArray.length V) = true) by (rewrite ltb_spec; lia).
    eapply IH; [ | reflexivity | lia | ].
    + rewrite <- Hz. apply dec_step. exact Hit.
    + split; [rewrite alength_set; exact HL|].
      split; [rewrite aget_set_other; [exact H0 | intro F;
         assert ((φ (i + 1)) = (φ 0)) by (rewrite F; reflexivity);
         change (φ 0) with 0%Z in *; lia]|].
      split; [rewrite aget_set_other; [exact Ht1 | intro F;
         assert ((φ (i + 1)) = (φ (t + 1))) by (rewrite F; reflexivity); lia]|].
      intros a Ha. rewrite Hi1 in Ha.
      destruct (Z.eq_dec (φ a) ((φ i) + 1)) as [E | E].
      * assert (a = i + 1) by (apply to_Z_inj; lia). subst a.
        rewrite aget_set_same by exact Hlt.
        assert (i + 1 - 1 = i) as -> by (apply to_Z_inj; sia).
        apply sub1_val. apply Hxs. exact Hi'.
      * rewrite aget_set_other by (intro F; apply E; rewrite <- F; lia).
        apply HV. lia.
  - rewrite <- Bool.not_true_iff_false, ltb_spec in Hit.
    replace t with i at 4 by (apply to_Z_inj; lia).
    split; [exact HL|]. split; [exact H0|]. split; [exact Ht1|].
    intros a Ha. apply HV. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Reading the inputs                                                  *)
(* ------------------------------------------------------------------ *)

Lemma repr_len_u : forall (x : array@{Set} int) (l : list N),
  @repr (array uint) (list N) _ x l ->
  (φ (PArray.length@{Set} x)) = Z.of_nat (List.length l).
Proof. intros x l [Hl _]. symmetry. exact Hl. Qed.

Lemma repr_get_u : forall (x : array@{Set} int) (l : list N),
  @repr (array uint) (list N) _ x l ->
  forall i : int, ((φ i) < Z.of_nat (List.length l))%Z ->
  (φ (PArray.get@{Set} x i)) = Z.of_N (Prelude.get l (Z.to_N (φ i))).
Proof.
  intros x l [Hl Hc] i Hi.
  destruct (Hc (Z.to_nat (φ i)) ltac:(lia)) as (m & Hm & Hr).
  unfold repr, repr_uint in Hr.
  rewrite Z2Nat.id in Hr by (pose proof (to_Z_bounded i); lia).
  rewrite of_to_Z in Hr.
  assert (E : Prelude.get l (Z.to_N (φ i)) = m).
  { unfold Prelude.get. rewrite Z_N_nat. apply nth_error_nth. exact Hm. }
  rewrite E, <- Hr. rewrite Z2N.id by apply to_Z_bounded. reflexivity.
Qed.

Lemma Forall2_nth' : forall {A B} (P : A -> B -> Prop) l1 l2 da db,
  Forall2 P l1 l2 -> forall k, (k < List.length l1)%nat -> P (nth k l1 da) (nth k l2 db).
Proof.
  intros A B P l1 l2 da db H. induction H as [| a b l1 l2 Hab H IH]; intros k Hk.
  - simpl in Hk. lia.
  - destruct k as [| k]; simpl; [exact Hab|]. apply IH. simpl in Hk. lia.
Qed.

Lemma dn_min : forall (P : N -> Prop) (k : N), P k ->
  ~ ~ exists D, P D /\ forall m, P m -> (D <= m)%N.
Proof.
  intros P k. induction k as [k IH] using (well_founded_ind N.lt_wf_0).
  intros Hk Hno. apply Hno. exists k. split; [exact Hk|].
  intros m Hm. destruct (N.lt_ge_cases m k) as [Lt | Ge]; [|exact Ge].
  exfalso. exact (IH m Lt Hm Hno).
Qed.

Lemma vtx_inj : forall a b, vtx a = vtx b -> a = b.
Proof.
  intros a b E. unfold vtx in E. pose proof (to_Z_bounded a). pose proof (to_Z_bounded b).
  apply to_Z_inj. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Correctness                                                         *)
(* ------------------------------------------------------------------ *)

Local Open Scope N_scope.
Lemma road_at roads j u v w : nth_error roads (N.to_nat j) = Some (u,v,w) ->
  Prelude.get (starts roads) j = u /\ Prelude.get (ends roads) j = v /\ Prelude.get (lengths roads) j = w.
Proof.
  intros E. unfold Prelude.get, starts, ends, lengths. repeat split; eapply nth_error_nth;
    rewrite nth_error_map; setoid_rewrite E; reflexivity.
Qed.
Lemma road_count roads : len (starts roads) = len roads.
Proof. unfold len, starts. now rewrite length_map. Qed.
Lemma road_fields roads u v w : column_road (starts roads) (ends roads) (lengths roads) u v w <-> road roads u v w.
Proof.
  unfold column_road, road. rewrite road_count. split.
  - intros (k & K & W & D).
    destruct (nth_error roads (N.to_nat k)) as [[[a b] d]|] eqn:E.
    + destruct (road_at roads k a b d E) as (A & B & C).
      rewrite A, B in D. rewrite C in W. destruct D as [(-> & ->)|(-> & ->)]; subst d;
        [left|right]; exact (nth_error_In _ _ E).
    + exfalso. apply nth_error_None in E. apply (proj2 (Nat.nlt_ge _ _) E).
      apply Nat2Z.inj_lt. rewrite <- !nat_N_Z, N2Nat.id. exact (proj1 (N2Z.inj_lt _ _) K).
  - assert (F : forall a b, In (a,b,w) roads -> exists k, k < len roads /\
      Prelude.get (lengths roads) k = w /\ Prelude.get (starts roads) k = a /\ Prelude.get (ends roads) k = b).
    { intros a b I. apply In_nth_error in I as (j & E). exists (N.of_nat j). split.
      - unfold len. apply (proj2 (N2Z.inj_lt _ _)). rewrite !nat_N_Z. apply Nat2Z.inj_lt.
        apply nth_error_Some. intro O. discriminate (eq_trans (eq_sym E) O).
      - destruct (road_at roads (N.of_nat j) a b w ltac:(now rewrite Nat2N.id)) as (A & B & C). auto. }
    intros [I|I]; destruct (F _ _ I) as (k & K & W & A & B); exists k; auto.
Qed.
Lemma walk_fields roads u v w : column_walk (starts roads) (ends roads) (lengths roads) u v w <-> walk roads u v w.
Proof.
  split; intro H; induction H as [u|u x v a b E W IH].
  - constructor.
  - apply (walk_cons roads u x v a b); [exact (proj1 (road_fields roads u x a) E)|exact IH].
  - constructor.
  - apply (column_walk_cons _ _ _ u x v a b); [exact (proj2 (road_fields roads u x a) E)|exact IH].
Qed.
Lemma trip_fields n d st roads u w : column_trip n d st (starts roads) (ends roads) (lengths roads) u w <-> trip n d st roads u w.
Proof.
  split; intro H; induction H as [u a W R|u v a b W R S T IH].
  - apply trip_home; [exact (proj1 (walk_fields roads u n a) W)|exact R].
  - apply (trip_refill n d st roads u v a b); [exact (proj1 (walk_fields roads u v a) W)|exact R|exact S|exact IH].
  - apply column_trip_home; [exact (proj2 (walk_fields roads u n a) W)|exact R].
  - apply (column_trip_refill n d st _ _ _ u v a b); [exact (proj2 (walk_fields roads u v a) W)|exact R|exact S|exact IH].
Qed.
Lemma road_pairs roads : combine (starts roads) (ends roads) = map fst roads.
Proof. unfold starts, ends. induction roads as [|[[a b] w] roads IH]; cbn; [reflexivity|now rewrite IH]. Qed.
Lemma road_endpoint_bounds n d st roads : valid_input n d st roads ->
  Forall2 (fun u v => 1 <= u /\ u < v <= n) (starts roads) (ends roads).
Proof.
  intros [_ _ _ _ _ _ R _ _].
  unfold starts, ends. induction R as [|[[a b] w] roads F R IH]; cbn.
  - apply Forall2_nil.
  - apply Forall2_cons; [exact (conj (proj1 F) (proj1 (proj2 F)))|exact IH].
Qed.

Lemma shortest_bound n d st roads : valid_input n d st roads ->
  forall distance, column_shortest n d st (starts roads) (ends roads) (lengths roads) distance ->
    0 < distance < 2 ^ 31.
Proof.
  intros [_ _ _ _ _ _ _ _ A] dist H. apply A. unfold column_shortest in H.
  unfold shortest. setoid_rewrite trip_fields in H. exact H.
Qed.
Lemma result_fields n d st roads o : column_slowleak_spec n d st roads o -> slowleak_spec n d st roads o.
Proof.
  unfold column_slowleak_spec, slowleak_spec. destruct o; unfold column_shortest, shortest;
    setoid_rewrite trip_fields; exact (fun H => H).
Qed.
Local Close Scope N_scope.

Section Glue.

Variables (n0 d0 : N) (st : list N) (roads : list road_record) (x y : uint) (xs : array int) (xr : array (uint * uint * uint)).
Local Notation ri := (starts roads).
Local Notation rj := (ends roads).
Local Notation rk := (lengths roads).
Local Notation start i := (road_start xr i).
Local Notation finish i := (road_end xr i).
Local Notation weight i := (road_length xr i).
Hypothesis Hv : valid_input n0 d0 st roads.
Hypothesis Hx : repr x n0.
Hypothesis Hy : repr y d0.
Hypothesis Hxs : @repr (array uint) (list N) _ xs st.
Hypothesis Hr : repr xr roads.

Lemma road_field (f : road_record -> N) (g : uint * uint * uint -> uint) :
  (forall p q, repr p q -> repr (g p) (f q)) ->
  forall i : int, ((φ i) < (φ (PArray.length xr)))%Z ->
  (φ (g xr.[i])) = Z.of_N (Prelude.get (map f roads) (Z.to_N (φ i))).
Proof.
  intros Hf i Hi. destruct Hr as [L R]. pose proof (to_Z_bounded i) as Bi.
  assert (B : (Z.to_nat (φ i) < List.length roads)%nat).
  { apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. rewrite L. exact Hi. }
  destruct (R _ B) as (q & E & Hq). pose proof (Hf _ _ Hq) as F.
  unfold repr, repr_uint in F. rewrite Z2Nat.id, of_to_Z in F by lia.
  unfold Prelude.get. rewrite Z_N_nat.
  pose proof (nth_error_map f (Z.to_nat (φ i)) roads) as M. rewrite E in M. simpl in M.
  rewrite (nth_error_nth _ _ _ M), <- F. symmetry. apply Z2N.id, to_Z_bounded.
Qed.

Lemma start_get i : ((φ i) < (φ (PArray.length xr)))%Z -> (φ (start i)) = Z.of_N (Prelude.get ri (Z.to_N (φ i))).
Proof. apply (road_field (fun r => fst (fst r)) (fun r => fst (fst r))). intros p q R. exact (proj1 (proj1 R)). Qed.
Lemma end_get i : ((φ i) < (φ (PArray.length xr)))%Z -> (φ (finish i)) = Z.of_N (Prelude.get rj (Z.to_N (φ i))).
Proof. apply (road_field (fun r => snd (fst r)) (fun r => snd (fst r))). intros p q R. exact (proj2 (proj1 R)). Qed.
Lemma weight_get i : ((φ i) < (φ (PArray.length xr)))%Z -> (φ (weight i)) = Z.of_N (Prelude.get rk (Z.to_N (φ i))).
Proof. apply (road_field snd snd). intros p q R. exact (proj2 R). Qed.

Lemma Hn : (2 <= (φ x) <= 500)%Z.
Proof. destruct Hv. unfold repr, repr_uint in Hx. lia. Qed.

Lemma Hn0 : Z.of_N n0 = (φ x).
Proof. unfold repr, repr_uint in Hx. pose proof (to_Z_bounded x). lia. Qed.

Lemma Hd0 : Z.of_N d0 = (φ y) /\ (0 < (φ y) < 2147483648)%Z.
Proof. destruct Hv. unfold repr, repr_uint in Hy. pose proof (to_Z_bounded y). lia. Qed.

Lemma Hm : (φ (PArray.length xr)) = Z.of_nat (List.length ri) /\
  Z.of_nat (List.length rj) = Z.of_nat (List.length ri) /\
  Z.of_nat (List.length rk) = Z.of_nat (List.length ri) /\
  (Z.of_nat (List.length ri) <= 250000)%Z.
Proof.
  pose proof Hn as HnZ. pose proof Hn0.
  assert (E : (φ (PArray.length xr)) = Z.of_nat (List.length ri)).
  { unfold starts. rewrite length_map. symmetry. exact (proj1 Hr). }
  destruct Hv as [Bounds [_ Count] _ _ _ _ _ _ _].
  unfold len in Count. unfold starts, ends, lengths in *. rewrite !length_map in *.
  split; [exact E|]. split; [lia|]. split; [lia|].
  assert (n0 * (n0 - 1) <= 500 * 500)%N by nia.
  pose proof (N.Div0.div_le_upper_bound (n0 * (n0 - 1)) 2 250000 ltac:(lia)) as Cap.
  rewrite <- nat_N_Z. change (Z.of_N (N.of_nat (List.length roads)) <= Z.of_N 250000)%Z.
  apply (proj1 (N2Z.inj_le _ _)).
  exact (N.le_trans _ _ _ Count Cap).
Qed.

Lemma Hedge_ok : forall e : int, ((φ e) < (φ (PArray.length xr)))%Z ->
  (1 <= (φ (start e)) <= (φ x))%Z /\ (1 <= (φ (finish e)) <= (φ x))%Z /\
  column_road ri rj rk (Z.to_N (φ (start e))) (Z.to_N (φ (finish e))) (Z.to_N (φ (weight e))).
Proof.
  intros e He. destruct Hm as (Hm1 & _).
  pose proof Hn0.
  rewrite (start_get e He), (end_get e He), (weight_get e He). rewrite Hm1 in He.
  pose proof (Forall2_nth' _ _ _ 0%N 0%N (road_endpoint_bounds _ _ _ _ Hv) (Z.to_nat (φ e)) ltac:(lia))
    as Hij.
  unfold Prelude.get. rewrite !Z_N_nat. cbv beta in Hij.
  split; [lia|]. split; [lia|]. rewrite !N2Z.id.
  exists (Z.to_N (φ e)). unfold Prelude.get, len. rewrite !Z_N_nat. split; [lia|].
  split; [reflexivity|]. left. split; reflexivity.
Qed.

Lemma Hroad_ok : forall u v k, column_road ri rj rk u v k -> exists e, ((φ e) < (φ (PArray.length xr)))%Z /\
  Z.of_N k = (φ (weight e)) /\
  ((Z.of_N u = (φ (start e)) /\ Z.of_N v = (φ (finish e))) \/
   (Z.of_N u = (φ (finish e)) /\ Z.of_N v = (φ (start e)))).
Proof.
  intros u v k (e & He & Hk & Huv). destruct Hm as (Hm1 & Hm2 & Hm3 & Hm4).
  unfold len in He.
  exists (of_Z (Z.of_N e)).
  assert (Ee : (φ (of_Z (Z.of_N e))) = Z.of_N e).
  { rewrite of_Z_spec. apply Z.mod_small.
    assert (wB = 9223372036854775808%Z) by reflexivity. lia. }
  rewrite Hm1, Ee.
  assert (B : (φ (of_Z (Z.of_N e)) < φ (PArray.length xr))%Z)
    by (rewrite Hm1, Ee; lia).
  rewrite (start_get _ B), (end_get _ B), (weight_get _ B).
  rewrite Ee, N2Z.id. split; [lia|]. split; [rewrite Hk; reflexivity|].
  destruct Huv as [[-> ->] | [-> ->]]; [left | right]; split; reflexivity.
Qed.

Lemma Hrange_ok : forall u v k, column_road ri rj rk u v k -> (1 <= Z.of_N v <= (φ x))%Z.
Proof.
  intros u v k (e & He & Hk & Huv). pose proof Hn0. destruct Hm as (_ & Hm2 & _).
  unfold len in He.
  pose proof (Forall2_nth' _ _ _ 0%N 0%N (road_endpoint_bounds _ _ _ _ Hv) (N.to_nat e) ltac:(lia))
    as Hij.
  unfold Prelude.get in Huv. cbv beta in Hij.
  destruct Huv as [[_ <-] | [<- _]]; lia.
Qed.

Definition T0 : array int :=
  diag_loop x 0 (PArray.make (x * x) INF) (Zwf_well_founded 0 (gap x 0)).
Definition T1 : array int :=
  edge_loop x xr (PArray.length xr) 0 T0
    (Zwf_well_founded 0 (gap (PArray.length xr) 0)).
Definition TT : array int := fw_k x 0 T1 (Zwf_well_founded 0 (gap x 0)).

Lemma TT_inv : fwinv x ri rj rk (φ x) TT.
Proof.
  pose proof Hn as HnZ.
  unfold TT. eapply fw_k_spec; [exact HnZ | reflexivity | change (φ 0) with 0%Z; lia |].
  change (φ 0) with 0%Z.
  apply (einv_fwinv x ri rj rk xr (PArray.length xr) Hedge_ok Hroad_ok).
  unfold T1. eapply edge_spec; [exact HnZ | exact Hedge_ok | reflexivity
    | change (φ 0) with 0%Z; pose proof (to_Z_bounded (PArray.length xr)); lia |].
  split.
  - apply dinv_base. unfold T0. eapply diag_spec; [exact HnZ | reflexivity
      | change (φ 0) with 0%Z; lia |].
    assert (HL : (φ (PArray.length (PArray.make (x * x) INF))) = ((φ x) * (φ x))%Z).
    { rewrite alength_make.
      assert (Hxx : (φ (x * x)) = ((φ x) * (φ x))%Z).
      { rewrite mul_spec. apply Z.mod_small.
        assert (wB = 9223372036854775808%Z) by reflexivity. nia. }
      replace (x * x <=? PArray.max_length) with true; [exact Hxx|].
      symmetry. rewrite leb_spec, Hxx. change (φ PArray.max_length) with 4194303%Z. nia. }
    split; [exact HL|].
    intros a b Ha Hb. unfold C. rewrite aget_make.
    change (φ 0) with 0%Z. pose proof (to_Z_bounded a).
    destruct (Z.ltb_spec (φ a) 0); [lia|]. rewrite Bool.andb_false_r. reflexivity.
  - intros e' He'. pose proof (to_Z_bounded e'). change (φ 0) with 0%Z in He'. lia.
Qed.

Lemma Ht_ok : (φ (PArray.length xs)) = Z.of_nat (List.length st) /\
  (0 < (φ (PArray.length xs)) < (φ x))%Z.
Proof.
  pose proof (repr_len_u xs st Hxs) as E. pose proof Hn0.
  destruct Hv. unfold len in *. split; [exact E | lia].
Qed.

Lemma Hxs_ok : forall i, ((φ i) < (φ (PArray.length xs)))%Z ->
  (φ (xs.[i])) = Z.of_N (Prelude.get st (Z.to_N (φ i))) /\
  (2 <= (φ (xs.[i])) <= (φ x) - 1)%Z.
Proof.
  intros i Hi. destruct Ht_ok as [E _]. rewrite E in Hi. pose proof Hn0.
  rewrite (repr_get_u xs st Hxs i Hi). split; [reflexivity|].
  pose proof (proj1 (Forall_nth _ _) (vi_st _ _ _ _ Hv) (Z.to_nat (φ i)) 0%N
                ltac:(lia)) as Hs.
  cbv beta in Hs. unfold Prelude.get. rewrite Z_N_nat. lia.
Qed.

Definition tS : int := PArray.length xs.
Definition MM : int := tS + 2.
Definition tg : int := tS + 1.
Definition VV : array int :=
  vx_loop xs tS 0 (PArray.make MM 0).[tS + 1 <- x - 1] (Zwf_well_founded 0 (gap tS 0)).
Definition ww (a b : int) : Z := C x TT (VV.[a]) (VV.[b]).

Lemma MM_val : (φ MM) = ((φ tS) + 2)%Z /\ (φ tg) = ((φ tS) + 1)%Z /\ (0 < (φ tS) < (φ x))%Z.
Proof.
  destruct Ht_ok as [_ Hb]. pose proof Hn. fold tS in Hb.
  unfold MM, tg. split; [|split; [|exact Hb]]; sia.
Qed.

Lemma VV_inv : vxinv x xs tS tS VV.
Proof.
  destruct MM_val as (HM & Htg & Hb). pose proof Hn.
  unfold VV. eapply vx_spec; [lia | | reflexivity | change (φ 0) with 0%Z; lia |].
  - intros i Hi. destruct (Hxs_ok i Hi). lia.
  - assert (HL : (φ (PArray.length (PArray.make MM 0))) = (φ MM)).
    { rewrite alength_make. replace (MM <=? PArray.max_length) with true; [reflexivity|].
      symmetry. rewrite leb_spec. change (φ PArray.max_length) with 4194303%Z. lia. }
    assert (Hlt : (tS + 1 <? PArray.length (PArray.make MM 0)) = true).
    { rewrite ltb_spec, HL. change (tS + 1) with tg. lia. }
    split; [rewrite alength_set, HL; exact HM|].
    split.
    + rewrite aget_set_other, aget_make; [reflexivity|].
      intro F. assert ((φ (tS + 1)) = (φ 0)) by (rewrite F; reflexivity).
      fold tg in *. change (φ 0) with 0%Z in *. lia.
    + split.
      * rewrite aget_set_same by exact Hlt. apply sub1_val. lia.
      * intros a Ha. change (φ 0) with 0%Z in Ha. lia.
Qed.

Lemma node_cases : forall a, ((φ a) < (φ MM))%Z ->
  (a = 0 /\ (φ (VV.[a])) = 0%Z) \/ (a = tg /\ (φ (VV.[a])) = ((φ x) - 1)%Z) \/
  ((1 <= (φ a) <= (φ tS))%Z /\ (φ (VV.[a])) = ((φ (xs.[a - 1])) - 1)%Z).
Proof.
  intros a Ha. destruct MM_val as (HM & Htg & Hb).
  destruct VV_inv as (_ & H0 & H1 & H2).
  destruct (Z.eq_dec (φ a) 0) as [E | E].
  - left. assert (a = 0) by (apply to_Z_inj; exact E). subst. split; [reflexivity | exact H0].
  - destruct (Z.eq_dec (φ a) ((φ tS) + 1)) as [E' | E'].
    + right; left. assert (a = tg) by (apply to_Z_inj; lia). subst.
      split; [reflexivity | exact H1].
    + right; right. split; [lia|]. apply H2. lia.
Qed.

Lemma Vrange : forall a, ((φ a) < (φ MM))%Z -> inr x (VV.[a]).
Proof.
  intros a Ha. pose proof Hn. destruct MM_val as (HM & Htg & Hb). unfold inr.
  destruct (node_cases a Ha) as [(_ & E) | [(_ & E) | (Ha' & E)]]; rewrite E; [lia | lia |].
  assert (Hi : ((φ (a - 1)) < (φ (PArray.length xs)))%Z) by (rewrite sub1_val by lia; change (PArray.length xs) with tS; lia).
  destruct (Hxs_ok _ Hi). lia.
Qed.

Lemma V0 : vtx (VV.[0]) = 1%N.
Proof. destruct VV_inv as (_ & H0 & _). unfold vtx. rewrite H0. reflexivity. Qed.

Lemma Vtg : vtx (VV.[tg]) = n0.
Proof.
  destruct VV_inv as (_ & _ & H1 & _). pose proof Hn0. pose proof Hn.
  unfold vtx, tg. rewrite H1. lia.
Qed.

Lemma refill_node : forall a, ((φ a) < (φ tg))%Z -> refill st (vtx (VV.[a])).
Proof.
  intros a Ha. destruct MM_val as (HM & Htg & Hb).
  destruct (node_cases a ltac:(lia)) as [(-> & _) | [(-> & _) | (Ha' & E)]].
  - rewrite V0. left. reflexivity.
  - lia.
  - right. assert (Hi : ((φ (a - 1)) < (φ (PArray.length xs)))%Z) by (rewrite sub1_val by lia; change (PArray.length xs) with tS; lia).
    destruct (Hxs_ok _ Hi) as [Ex Bx].
    unfold vtx. rewrite E. replace ((φ (xs.[a - 1])) - 1 + 1)%Z with (φ (xs.[a - 1])) by lia.
    rewrite Ex, N2Z.id. unfold Prelude.get. apply nth_In.
    destruct Ht_ok as [EL _]. rewrite sub1_val in * by lia. lia.
Qed.

Lemma node_of_refill : forall v, refill st v ->
  exists c, ((φ c) < (φ tg))%Z /\ vtx (VV.[c]) = v.
Proof.
  intros v [-> | Hin].
  - exists 0. split; [destruct MM_val as (_ & Htg & _); change (φ 0) with 0%Z; lia|].
    exact V0.
  - destruct (In_nth st v 0%N Hin) as (k & Hk & Ek).
    destruct MM_val as (HM & Htg & Hb). destruct Ht_ok as [EL _]. fold tS in EL.
    set (c := of_Z (Z.of_nat k + 1)).
    assert (Ec : (φ c) = (Z.of_nat k + 1)%Z).
    { unfold c. rewrite of_Z_spec. apply Z.mod_small.
      assert (wB = 9223372036854775808%Z) by reflexivity. lia. }
    exists c. split; [lia|].
    destruct (node_cases c ltac:(lia)) as [(E & _) | [(E & _) | (Hc & E)]].
    + subst c. rewrite E in Ec. change (φ 0) with 0%Z in Ec. lia.
    + rewrite E in Ec. lia.
    + assert (Hi : ((φ (c - 1)) < (φ (PArray.length xs)))%Z) by (rewrite sub1_val by lia; change (PArray.length xs) with tS; lia).
      destruct (Hxs_ok _ Hi) as [Ex Bx].
      unfold vtx. rewrite E. replace ((φ (xs.[c - 1])) - 1 + 1)%Z with (φ (xs.[c - 1])) by lia.
      rewrite Ex, N2Z.id. unfold Prelude.get. rewrite sub1_val by lia.
      rewrite Ec. replace (Z.to_N (Z.of_nat k + 1 - 1)) with (N.of_nat k) by lia.
      rewrite Nnat.Nat2N.id. exact Ek.
Qed.

Lemma ww_nonneg : forall a b, (0 <= ww a b)%Z.
Proof. intros. apply C_nonneg. Qed.

Lemma ww_walk : forall a b, ((φ a) < (φ MM))%Z -> ((φ b) < (φ MM))%Z -> (ww a b <= (φ y))%Z ->
  column_walk ri rj rk (vtx (VV.[a])) (vtx (VV.[b])) (Z.to_N (ww a b)) /\
  (Z.to_N (ww a b) <= d0)%N.
Proof.
  intros a b Ha Hb Hw. destruct Hd0 as [Ed Bd]. split; [|lia].
  exact (fi_walk x ri rj rk (φ x) TT TT_inv (VV.[a]) (VV.[b]) (Vrange a Ha) (Vrange b Hb)
           ltac:(unfold ww in Hw; rewrite INF_val; lia)).
Qed.

Lemma HMM : (2 <= (φ MM) <= 501)%Z.
Proof. destruct MM_val as (HM & _ & Hb). pose proof Hn. lia. Qed.

Lemma sound : forall b L, dp MM tg y ww b L ->
  (b <> tg -> forall L', column_trip n0 d0 st ri rj rk (vtx (VV.[b])) L' ->
     column_trip n0 d0 st ri rj rk 1 (Z.to_N L + L')) /\
  (b = tg -> column_trip n0 d0 st ri rj rk 1 (Z.to_N L)).
Proof.
  intros b L H. destruct MM_val as (HM & Htg & Hb).
  induction H as [| a b L H IH Ha Hb' Hwab].
  - split.
    + intros _ L' HT. rewrite V0 in HT. exact HT.
    + intros E. assert ((φ 0) = (φ tg)) by (rewrite E; reflexivity).
      change (φ 0) with 0%Z in *. lia.
  - destruct IH as [IH1 _].
    destruct (dp_range MM tg y ww HMM ww_nonneg a L H) as [Har HL].
    destruct (ww_walk a b Har Hb' Hwab) as [HW Hle].
    pose proof (ww_nonneg a b).
    split.
    + intros Hbt L' HT.
      assert (Hb2 : ((φ b) < (φ tg))%Z).
      { destruct (Z.eq_dec (φ b) (φ tg)) as [E|E]; [|lia].
        exfalso. apply Hbt. apply to_Z_inj. exact E. }
      pose proof (IH1 Ha (Z.to_N (ww a b) + L')%N
        (column_trip_refill _ _ _ _ _ _ _ _ _ _ HW Hle (refill_node b Hb2) HT)) as R.
      rewrite Z2N.inj_add by lia. rewrite <- N.add_assoc. exact R.
    + intros ->. rewrite Vtg in HW.
      pose proof (IH1 Ha (Z.to_N (ww a tg)) (column_trip_home _ _ _ _ _ _ _ _ HW Hle)) as R.
      rewrite Z2N.inj_add by lia. exact R.
Qed.

Lemma complete : forall u L, column_trip n0 d0 st ri rj rk u L ->
  forall a L0, dp MM tg y ww a L0 -> a <> tg -> u = vtx (VV.[a]) ->
  exists L'', dp MM tg y ww tg L'' /\ (L'' <= L0 + Z.of_N L)%Z.
Proof.
  destruct MM_val as (HM & Htg & Hb). destruct Hd0 as [Ed Bd].
  intros u L HT. induction HT as [u L HW HLd | u v L L' HW HLd Hrf HT IH];
    intros a L0 Hdp Hat Hu.
  - destruct (dp_range MM tg y ww HMM ww_nonneg a L0 Hdp) as [Har HL0].
    destruct (fw_lower x Hn ri rj rk TT TT_inv Hrange_ok u n0 L HW (VV.[a])
                (Vrange a Har) Hu) as (b' & Hb' & Eb' & Cb').
    rewrite <- Vtg in Eb'. apply vtx_inj in Eb'. subst b'.
    exists (L0 + ww a tg)%Z. split.
    + apply dp_step; [exact Hdp | exact Hat | lia |]. unfold ww. lia.
    + unfold ww. lia.
  - destruct (dp_range MM tg y ww HMM ww_nonneg a L0 Hdp) as [Har HL0].
    destruct (fw_lower x Hn ri rj rk TT TT_inv Hrange_ok u v L HW (VV.[a])
                (Vrange a Har) Hu) as (b' & Hb' & Eb' & Cb').
    destruct (node_of_refill v Hrf) as (c & Hc & Ec).
    rewrite <- Ec in Eb'. apply vtx_inj in Eb'. subst b'.
    assert (Hdc : dp MM tg y ww c (L0 + ww a c)).
    { apply dp_step; [exact Hdp | exact Hat | lia |]. unfold ww. lia. }
    assert (Hct : c <> tg) by (intro F; subst c; lia).
    destruct (IH c _ Hdc Hct (eq_sym Ec)) as (L'' & HL'' & Hle).
    exists L''. split; [exact HL''|]. unfold ww in *. lia.
Qed.

Lemma init_dji : dji MM tg y ww (PArray.make MM false) (PArray.make MM INF).[0 <- 0].
Proof.
  destruct MM_val as (HM & Htg & Hb). pose proof Hn.
  assert (Hmax : (MM <=? PArray.max_length) = true).
  { rewrite leb_spec. change (φ PArray.max_length) with 4194303%Z. lia. }
  assert (HL : PArray.length (PArray.make MM INF) = MM) by (rewrite alength_make, Hmax; reflexivity).
  assert (H0 : (0 <? PArray.length (PArray.make MM INF)) = true)
    by (rewrite ltb_spec, HL; change (φ 0) with 0%Z; lia).
  assert (Dget : forall a, (φ ((PArray.make MM INF).[0 <- 0].[a])) =
            if (a =? 0) then 0%Z else (φ INF)).
  { intros a. destruct (eqbP a 0) as [-> | E].
    - rewrite aget_set_same by exact H0. reflexivity.
    - rewrite aget_set_other by (intro F; apply E; symmetry; exact F).
      rewrite aget_make. reflexivity. }
  constructor.
  - rewrite blength_make, Hmax. reflexivity.
  - rewrite alength_set, HL. reflexivity.
  - intros a _. rewrite Dget. destruct (a =? 0); rewrite INF_val; lia.
  - rewrite Dget. reflexivity.
  - intros a _ Hlt. rewrite Dget in *. destruct (eqbP a 0) as [Ea | E]; [subst a | lia].
    apply dp_src.
  - intros a _ Va. rewrite bget_make in Va. discriminate.
  - intros a b _ _ Va. rewrite bget_make in Va. discriminate.
  - apply bget_make.
Qed.

Lemma glue_correct : exists o : option N,
  repr (slowleak_impl x y xs xr) o /\ column_slowleak_spec n0 d0 st roads o.
Proof.
  destruct MM_val as (HM & Htg & Hb). destruct Hd0 as [Ed Bd].
  assert (Eimpl : slowleak_impl x y xs xr =
    dij_loop x MM tg VV TT y MM (PArray.make MM false) (PArray.make MM INF).[0 <- 0]
      (Zwf_well_founded 0 (φ MM))) by reflexivity.
  pose proof (dij_spec x MM tg y VV TT ww HMM ltac:(lia) ltac:(lia) ww_nonneg
                ltac:(intros; reflexivity) _ MM _ _ (Zwf_well_founded 0 (φ MM)) eq_refl
                init_dji ltac:(rewrite ucnt_make; reflexivity)) as R.
  rewrite Eimpl.
  destruct (dij_loop x MM tg VV TT y MM (PArray.make MM false) (PArray.make MM INF).[0 <- 0]
              (Zwf_well_founded 0 (φ MM))) as [D |]; simpl in R.
  - destruct R as [R1 R2].
    exists (Some (Z.to_N (φ D))). split; [reflexivity|].
    split.
    + exact (proj2 (sound tg (φ D) R1) eq_refl).
    + intros L HT.
      assert (Ht0 : (0 : int) <> tg) by (intro F; rewrite <- F in Htg; change (φ 0) with 0%Z in Htg; lia).
      destruct (complete 1 L HT 0 0 (dp_src MM tg y ww) Ht0 (eq_sym V0)) as (L'' & HL'' & Hle).
      pose proof (R2 L'' HL''). lia.
  - exists None. split; [exact I|].
    intros L HT.
    apply (dn_min (fun L => column_trip n0 d0 st ri rj rk 1 L) L HT).
    intros (D0 & HD0 & Hmin).
    pose proof (shortest_bound _ _ _ _ Hv D0 (conj HD0 Hmin)) as [_ Hlt].
    assert (Ht0 : (0 : int) <> tg) by (intro F; rewrite <- F in Htg; change (φ 0) with 0%Z in Htg; lia).
    destruct (complete 1 D0 HD0 0 0 (dp_src MM tg y ww) Ht0 (eq_sym V0)) as (L'' & HL'' & Hle).
    pose proof (R L'' HL''). rewrite INF_val in *. lia.
Qed.

End Glue.

Lemma slowleak_impl_correct :
  forall (n d : N) (st : list N) (roads : list road_record)
         (x y : uint) (xs : array uint) (xr : array (uint * uint * uint)),
  valid_input n d st roads ->
  repr x n -> repr y d -> repr xs st ->
  repr xr roads ->
  exists o : option N,
    repr (slowleak_impl x y xs xr) o /\ slowleak_spec n d st roads o.
Proof.
  intros n d st roads x y xs xr V X Y S R.
  destruct (glue_correct n d st roads x y xs xr V X Y S R) as (o & H & P).
  exists o. split; [exact H|now apply result_fields].
Qed.

(* ------------------------------------------------------------------ *)
(* The spec's items, at top level                                      *)
(* ------------------------------------------------------------------ *)

Definition slowleak :
  uint -> uint -> array uint -> array (uint * uint * uint) ->
  option uint := slowleak_impl.

Definition slowleak_correct :
  forall (n d : N) (st : list N) (roads : list road_record)
         (x y : uint) (xs : array uint) (xr : array (uint * uint * uint)),
  valid_input n d st roads ->
  repr x n -> repr y d -> repr xs st ->
  repr xr roads ->
  exists o : option N,
    repr (slowleak x y xs xr) o /\ slowleak_spec n d st roads o
  := slowleak_impl_correct.

(* Cost proofs for the Floyd--Warshall / Dijkstra implementation. *)
Elpi complexity sumbool.
Elpi complexity bdec.
Elpi complexity INF.
Elpi complexity setmin.
Elpi complexity diag_loop.
Elpi complexity fst.
Elpi complexity snd.
Elpi complexity edge_loop.
Elpi complexity fw_j.
Elpi complexity fw_i.
Elpi complexity fw_k.
Elpi complexity vx_loop.
Elpi complexity sel_loop.
Elpi complexity rel_loop.
Elpi complexity dij_loop.
Elpi complexity slowleak_impl.
Elpi complexity slowleak.

From Stdlib Require Import ssreflect.
Arguments Uint63.to_Z : simpl never.
Arguments setmin_cost : simpl never.
Arguments diag_loop_cost : simpl never.
Arguments edge_loop_cost : simpl never.
Arguments fw_j_cost : simpl never.
Arguments fw_i_cost : simpl never.
Arguments fw_k_cost : simpl never.
Arguments vx_loop_cost : simpl never.
Arguments sel_loop_cost : simpl never.
Arguments rel_loop_cost : simpl never.
Arguments dij_loop_cost : simpl never.
Arguments Zwf_well_founded : simpl never.
Open Scope nat_scope.
Definition zn (x : int) := Z.to_nat (φ x).
Lemma bdec_time b bC : cost (bdec_cost stepsCM b bC) <= 2.
Proof. destruct bC; cost_simpl; lia. Qed.
Ltac bound_bdec :=
  repeat match goal with |- context [@cost ?T (bdec_cost stepsCM ?b ?w)] =>
    let H := fresh "Hbdec" in
    have H := (bdec_time b w : (@cost T (bdec_cost stepsCM b w) <= _)%nat);
    let C := fresh "branch_cost" in
    set (C := @cost T (bdec_cost stepsCM b w)) in *; clearbody C end.
Ltac cost_head f c :=
  lazymatch c with extract ?g _ _ => cost_head f g | f stepsCM _ _ => idtac end.
Ltac zero_partial f :=
  repeat match goal with |- context [@cost ?T ?c] =>
    cost_head f c; change (@cost T c) with 0%nat end.
Lemma setmin_time T TC p pC s sC :
  cost (extract (extract (setmin_cost stepsCM T TC) p pC) s sC) <= 30.
Proof.
  unfold setmin_cost. cost_simpl.
  cost_destruct (s <? T.[p])%uint63; cost_simpl; simplify_array_set_costs; lia.
Qed.
Ltac gen_setmin :=
  zero_partial setmin_cost;
  repeat match goal with
  | |- context [@cost ?T (extract (extract (setmin_cost stepsCM ?a ?ac) ?p ?pc) ?s ?sc)] =>
    let H := fresh "Hmin" in have H := setmin_time a ac p pc s sc;
    let C := fresh "min_cost" in
    set (C := @cost T (extract (extract (setmin_cost stepsCM a ac) p pc) s sc)) in *;
    clearbody C end.

Lemma diag_loop_time n nC i iC T TC H HC :
  cost (extract (extract (extract (diag_loop_cost stepsCM n nC) i iC) T TC) H HC)
  <= 50 * Z.to_nat (gap n i) + 50.
Proof.
  unfold diag_loop_cost. cbn.
  match goal with |- context [@cost ?A (?G _ _ _ _ _ _ _ _)] =>
    assert (HG : forall N n' i' T' h, Z.to_nat (gap n' i') <= N ->
      forall nc ic tc hc,
      cost (G n' nc i' ic T' tc h hc) <= 50*N+50)
  end.
  { induction N as [|N IH]; intros n' i' T' [g] HN nc ic tc hc;
      cost_simpl; bound_bdec; simplify_array_set_costs;
      cost_destruct (bdec (i' <? n')%uint63); cost_simpl; simplify_array_set_costs.
    - pose proof (dec_step _ _ e). unfold Zwf, gap in *. lia.
    - lia.
    - pose proof (dec_step _ _ e) as [D E].
      match goal with |- context [@cost ?A (?G ?n ?nc (?i+1)%uint63 ?ic ?t ?tc ?h ?hc)] =>
        have HI := (IH n (i+1)%uint63 t h ltac:(lia) nc ic tc hc
          : (@cost A (G n nc (i+1)%uint63 ic t tc h hc) <= _)%nat) end.
      match type of HI with (?C <= _)%nat =>
        let c := fresh "recursive_cost" in set (c := C) in *; clearbody c end.
      lia.
    - lia. }
  exact (HG _ _ _ _ _ (le_n _) _ _ _ _).
Qed.

(* Reconstruct curried translations from generated recursive applications. *)
Ltac named_cost f c :=
  lazymatch c with ?g ?a ?ac =>
    lazymatch g with
    | ?h ?b ?bc => let prev := named_cost f g in constr:(extract prev a ac)
    | _ => constr:(f stepsCM a ac)
    end end.
Ltac refold_cost f :=
  repeat match goal with |- context [@cost ?T ?c] =>
    let q := named_cost f c in
    progress change (@cost T c) with (cost q) end.
Ltac instantiate_bound lemma c :=
  lazymatch c with
  | extract ?g ?a ?ac => let p := instantiate_bound lemma g in constr:(p a ac)
  | ?f stepsCM ?a ?ac => constr:(lemma a ac)
  end.
Ltac bound_named f lemma :=
  refold_cost f; zero_partial f;
  repeat match goal with |- context [@cost ?T ?c] =>
    cost_head f c;
    let B := fresh "Hloop" in
    let q := instantiate_bound lemma c in pose proof q as B;
    let C := fresh "loop_cost" in set (C := @cost T c) in *; clearbody C end.

Lemma edge_loop_time n nC xr xrC m mC ee eeC T TC H HC :
  cost (extract (extract (extract (extract (extract
    (edge_loop_cost stepsCM n nC) xr xrC) m mC) ee eeC) T TC) H HC)
  <= 150 * Z.to_nat (gap m ee) + 50.
Proof.
  unfold edge_loop_cost. cbn -[setmin_cost].
  match goal with |- context [@cost ?A (?G _ _ _ _ _ _ _ _ _ _ _ _)] =>
    assert (HG : forall N e ec T tc H hc, Z.to_nat (gap m e) <= N ->
      cost (G n nC xr xrC m mC e ec T tc H hc) <= 150*N+50) end.
  { induction N as [|N IH]; intros e' ec T' tc [g] hc HN;
      match goal with |- (_ <= ?rhs)%nat => remember rhs as budget eqn:Hbudget end;
      cost_simpl; bound_bdec; cost_destruct (bdec (e' <? m)%uint63); cost_simpl.
    - exfalso. pose proof (proj1 (ltb_spec _ _) e). unfold gap in HN. lia.
    - lia.
    - unfold fst_cost, snd_cost.
      set (wr := array_element xrC e') in *.
      set (r := xr.[e']) in *.
      clearbody r wr. destruct wr as [uv wuv road_w road_wC]. destruct wuv. cost_simpl.
      gen_setmin.
      pose proof (dec_step _ _ e) as [D E].
      match goal with |- context [@cost ?A (?G ?n ?nc ?xr ?xrc ?m ?mc ?ee ?ec ?t ?tc ?h ?hc)] =>
        have HI := (IH ee ec t tc h hc ltac:(lia)
          : (@cost A (G n nc xr xrc m mc ee ec t tc h hc) <= _)%nat) end.
      match type of HI with (?C <= _)%nat =>
        let c := fresh "recursive_cost" in set (c := C) in *; clearbody c end.
      lia.
    - lia. }
  exact (HG _ _ _ _ _ _ _ (le_n _)).
Qed.

Lemma fw_j_time n nC ri riC rk rkC a aC j jC T TC H HC :
  cost (extract (extract (extract (extract (extract (extract
    (fw_j_cost stepsCM n nC) ri riC) rk rkC) a aC) j jC) T TC) H HC)
  <= 100 * Z.to_nat (gap n j) + 50.
Proof.
  unfold fw_j_cost. cbn -[setmin_cost].
  match goal with |- context [@cost ?A (?G _ _ _ _ _ _ _ _ _ _ _ _ _ _)] =>
    assert (HG : forall N j jc T tc H hc, Z.to_nat (gap n j) <= N ->
      cost (G n nC ri riC rk rkC a aC j jc T tc H hc) <= 100*N+50) end.
  { induction N as [|N IH]; intros j' jc T' tc [g] hc HN;
      match goal with |- (_ <= ?rhs)%nat => remember rhs as budget eqn:Hbudget end;
      cost_simpl; bound_bdec; cost_destruct (bdec (j' <? n)%uint63); cost_simpl.
    - exfalso. pose proof (proj1 (ltb_spec _ _) e). unfold gap in HN. lia.
    - lia.
    - gen_setmin. pose proof (dec_step _ _ e) as [D E].
      match goal with |- context [@cost ?A (?G ?n ?nc ?ri ?ric ?rk ?rkc ?a ?ac ?j ?jc ?t ?tc ?h ?hc)] =>
        have HI := (IH j jc t tc h hc ltac:(lia)
          : (@cost A (G n nc ri ric rk rkc a ac j jc t tc h hc) <= _)%nat) end.
      lia.
    - lia. }
  exact (HG _ _ _ _ _ _ _ (le_n _)).
Qed.

Lemma vx_loop_time xs xsC t tC i iC V VC H HC :
  cost (extract (extract (extract (extract (vx_loop_cost stepsCM xs xsC) t tC) i iC) V VC) H HC)
  <= 100 * Z.to_nat (gap t i) + 50.
Proof.
  unfold vx_loop_cost. cbn.
  match goal with |- context [@cost ?A (?G _ _ _ _ _ _ _ _ _ _)] =>
    assert (HG : forall N i ic V vc H hc, Z.to_nat (gap t i) <= N ->
      cost (G xs xsC t tC i ic V vc H hc) <= 100*N+50) end.
  { induction N as [|N IH]; intros i' ic V' vc [g] hc HN;
      match goal with |- (_ <= ?rhs)%nat => remember rhs as budget eqn:Hbudget end;
      cost_simpl; bound_bdec; cost_destruct (bdec (i' <? t)%uint63); cost_simpl; simplify_array_set_costs.
    - exfalso. pose proof (proj1 (ltb_spec _ _) e). unfold gap in HN. lia.
    - lia.
    - pose proof (dec_step _ _ e) as [D E].
      match goal with |- context [@cost ?A (?G ?xs ?xc ?t ?tc ?i ?ic ?v ?vc ?h ?hc)] =>
        have HI := (IH i ic v vc h hc ltac:(lia)
          : (@cost A (G xs xc t tc i ic v vc h hc) <= _)%nat) end.
      lia.
    - lia. }
  exact (HG _ _ _ _ _ _ _ (le_n _)).
Qed.

Lemma sel_loop_time M MC vis visC dist distC i iC b bC bv bvC H HC :
  cost (extract (extract (extract (extract (extract (extract
    (sel_loop_cost stepsCM M MC) vis visC) dist distC) i iC) b bC) bv bvC) H HC)
  <= 100 * Z.to_nat (gap M i) + 50.
Proof.
  unfold sel_loop_cost. cbn.
  match goal with |- context [@cost ?A (?G _ _ _ _ _ _ _ _ _ _ _ _ _ _)] =>
    assert (HG : forall N i ic b bc bv bvc H hc, Z.to_nat (gap M i) <= N ->
      cost (G M MC vis visC dist distC i ic b bc bv bvc H hc) <= 100*N+50) end.
  { induction N as [|N IH]; intros i' ic b' bc bv' bvc [g] hc HN;
      match goal with |- (_ <= ?rhs)%nat => remember rhs as budget eqn:Hbudget end;
      cost_simpl; bound_bdec; cost_destruct (bdec (i' <? M)%uint63); cost_simpl.
    - exfalso. pose proof (proj1 (ltb_spec _ _) e). unfold gap in HN. lia.
    - lia.
    - pose proof (dec_step _ _ e) as [D E].
      set (wv := array_element visC i') in *.
      set (v := vis.[i']) in *.
      clearbody v wv. destruct wv;
        cost_simpl; try (
          lazymatch goal with |- context [if ?b then _ else _] => cost_destruct b end; cost_simpl);
        match goal with |- context [@cost ?A (?G ?m ?mc ?v ?vc ?d ?dc ?i ?ic ?b ?bc ?bv ?bvc ?h ?hc)] =>
          have HI := (IH i ic b bc bv bvc h hc ltac:(lia)
            : (@cost A (G m mc v vc d dc i ic b bc bv bvc h hc) <= _)%nat) end; lia.
    - lia. }
  exact (HG _ _ _ _ _ _ _ _ _ (le_n _)).
Qed.

Ltac make_simpl :=
  zero_partial make_cost;
  repeat match goal with |- context [@cost ?T ?c] =>
    lazymatch c with extract (extract (make_cost _ _ _) ?d _) _ _ =>
      let H := fresh "Hmake" in
      cost_bound c using cost_array_make_saturated_le as H;
      lazymatch type of H with (?charge <= _)%nat =>
        change (charge <= 1 + zn d)%nat in H end
    end end.

Lemma add_two_bound x : zn (x+2)%uint63 <= zn x+2.
Proof.
  unfold zn. pose proof (to_Z_bounded x) as Hx.
  rewrite add_spec. change (φ 2) with 2%Z.
  pose proof (Z.mod_le (φ x+2) wB ltac:(lia) ltac:(unfold wB; lia)) as Hmod.
  lia.
Qed.

Lemma rel_loop_time M MC V VC T TC vis visC d dC ru ruC du duC b bC dist distC H HC :
  cost (extract (extract (extract (extract (extract (extract (extract (extract (extract
    (rel_loop_cost stepsCM M MC) V VC) T TC) vis visC) d dC) ru ruC) du duC) b bC) dist distC) H HC)
  <= 150 * Z.to_nat (gap M b) + 50.
Proof.
  unfold rel_loop_cost. cbn -[setmin_cost].
  match goal with |- context [@cost ?A (?G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)] =>
    assert (HG : forall N b bc dist dc H hc, Z.to_nat (gap M b) <= N ->
      cost (G M MC V VC T TC vis visC d dC ru ruC du duC b bc dist dc H hc) <= 150*N+50) end.
  { induction N as [|N IH]; intros b' bc dist' dc [g] hc HN;
      match goal with |- (_ <= ?rhs)%nat => remember rhs as budget eqn:Hbudget end;
      cost_simpl; bound_bdec; cost_destruct (bdec (b' <? M)%uint63); cost_simpl.
    - exfalso. pose proof (proj1 (ltb_spec _ _) e). unfold gap in HN. lia.
    - lia.
    - pose proof (dec_step _ _ e) as [D E].
      match goal with |- context [@cost ?A (?G ?m ?mc ?v ?vc ?t ?tc ?vis ?visc ?d ?dc ?ru ?ruc ?du ?duc ?b ?bc ?dist ?dc0 ?h ?hc)] =>
        have HI := (IH b bc dist dc0 h hc ltac:(lia)
          : (@cost A (G m mc v vc t tc vis visc d dc ru ruc du duc b bc dist dc0 h hc) <= _)%nat) end.
      match type of HI with (?C <= _)%nat =>
        let c := fresh "recursive_cost" in set (c := C) in *; clearbody c end.
      set (wv := array_element visC b') in *.
      set (v := vis.[b']) in *.
      clearbody v wv. destruct wv; cost_simpl;
      repeat (
        lazymatch goal with |- context [if ?b then _ else _] => cost_destruct b end; cost_simpl);
        gen_setmin; lia.
    - lia. }
  exact (HG _ _ _ _ _ _ _ (le_n _)).
Qed.

Lemma gap0 x : Z.to_nat (gap x 0) = zn x.
Proof. unfold gap, zn. change (φ 0) with 0%Z. rewrite Z.sub_0_r. reflexivity. Qed.

Lemma fw_i_time n nC k kC rk rkC i iC T TC H HC :
  cost (extract (extract (extract (extract (extract
    (fw_i_cost stepsCM n nC) k kC) rk rkC) i iC) T TC) H HC)
  <= 200 * (zn n+1) * Z.to_nat (gap n i) + 50.
Proof.
  unfold fw_i_cost. cbn -[fw_j_cost].
  match goal with |- context [@cost ?A (?G _ _ _ _ _ _ _ _ _ _ _ _)] =>
    assert (HG : forall N i ic T tc H hc, Z.to_nat (gap n i) <= N ->
      cost (G n nC k kC rk rkC i ic T tc H hc) <= 200*(zn n+1)*N+50) end.
  { induction N as [|N IH]; intros i' ic T' tc [g] hc HN;
      match goal with |- (_ <= ?rhs)%nat => remember rhs as budget eqn:Hbudget end;
      cost_simpl; bound_bdec; cost_destruct (bdec (i' <? n)%uint63); cost_simpl.
    - exfalso. pose proof (proj1 (ltb_spec _ _) e). unfold gap in HN. lia.
    - lia.
    - bound_named fw_j_cost fw_j_time.
      pose proof (dec_step _ _ e) as [D E].
      match goal with |- context [@cost ?A (?G ?n ?nc ?k ?kc ?rk ?rkc ?i ?ic ?t ?tc ?h ?hc)] =>
        have HI := (IH i ic t tc h hc ltac:(lia)
          : (@cost A (G n nc k kc rk rkc i ic t tc h hc) <= _)%nat) end.
      repeat match goal with H : context [Z.to_nat (gap ?x 0)] |- _ => rewrite (gap0 x) in H end.
      nia.
    - lia. }
  exact (HG _ _ _ _ _ _ _ (le_n _)).
Qed.

Lemma fw_k_time n nC k kC T TC H HC :
  cost (extract (extract (extract (fw_k_cost stepsCM n nC) k kC) T TC) H HC)
  <= 300 * (zn n+1)*(zn n+1) * Z.to_nat (gap n k) + 50.
Proof.
  unfold fw_k_cost. cbn -[fw_i_cost].
  match goal with |- context [@cost ?A (?G _ _ _ _ _ _ _ _)] =>
    assert (HG : forall N k kc T tc H hc, Z.to_nat (gap n k) <= N ->
      cost (G n nC k kc T tc H hc) <= 300*(zn n+1)*(zn n+1)*N+50) end.
  { induction N as [|N IH]; intros k' kc T' tc [g] hc HN;
      match goal with |- (_ <= ?rhs)%nat => remember rhs as budget eqn:Hbudget end;
      cost_simpl; bound_bdec; cost_destruct (bdec (k' <? n)%uint63); cost_simpl.
    - exfalso. pose proof (proj1 (ltb_spec _ _) e). unfold gap in HN. lia.
    - lia.
    - bound_named fw_i_cost fw_i_time.
      pose proof (dec_step _ _ e) as [D E].
      match goal with |- context [@cost ?A (?G ?n ?nc ?k ?kc ?t ?tc ?h ?hc)] =>
        have HI := (IH k kc t tc h hc ltac:(lia)
          : (@cost A (G n nc k kc t tc h hc) <= _)%nat) end.
      repeat match goal with H : context [Z.to_nat (gap ?x 0)] |- _ => rewrite (gap0 x) in H end.
      nia.
    - lia. }
  exact (HG _ _ _ _ _ _ _ (le_n _)).
Qed.

Lemma dij_loop_time n nC M MC tgt tgtC V VC T TC d dC r rC vis visC dist distC H HC :
  cost (extract (extract (extract (extract (extract (extract (extract (extract (extract
    (dij_loop_cost stepsCM n nC) M MC) tgt tgtC) V VC) T TC) d dC) r rC) vis visC) dist distC) H HC)
  <= 500 * (zn M+1) * zn r + 100.
Proof.
  unfold dij_loop_cost. cbn -[sel_loop_cost rel_loop_cost].
  match goal with |- context [@cost ?A (?G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)] =>
    assert (HG : forall N r rc vis vc dist dc H hc, zn r <= N ->
      cost (G n nC M MC tgt tgtC V VC T TC d dC r rc vis vc dist dc H hc)
      <= 500*(zn M+1)*N+100) end.
  { induction N as [|N IH]; intros r' rc vis' vc dist' dc [g] hc HN;
      match goal with |- (?lhs <= ?rhs)%nat =>
        pose (budget := rhs);
        assert (Hbudget : budget = rhs) by reflexivity;
        change (lhs <= budget)%nat end.
    all: cost_simpl.
    all: bound_bdec.
    all: cost_destruct_witness (bdec (0 <? r')%uint63) as [e ew | e ew]; cost_peel; simplify_array_set_costs.
    - exfalso. pose proof (proj1 (ltb_spec _ _) e). unfold zn in HN. change (φ 0) with 0%Z in H0. lia.
    - lia.
    - bound_named sel_loop_cost sel_loop_time.
      repeat (
        lazymatch goal with |- context [if ?b then _ else _] => cost_destruct b end; cost_simpl);
        try (repeat match goal with H : context [Z.to_nat (gap ?x 0)] |- _ => rewrite (gap0 x) in H end; nia).
      bound_named rel_loop_cost rel_loop_time. simplify_array_set_costs.
      pose proof (dec_down _ e) as [D E].
      match goal with |- context [@cost ?A (?G ?n ?nc ?m ?mc ?tg ?tgc ?v ?vc ?t ?tc ?d ?dc ?r ?rc ?vis ?visc ?dist ?distc ?h ?hc)] =>
        have HI := (IH r rc vis visc dist distc h hc ltac:(unfold zn in *; lia)
          : (@cost A (G n nc m mc tg tgc v vc t tc d dc r rc vis visc dist distc h hc) <= _)%nat) end.
      repeat match goal with H : context [Z.to_nat (gap ?x 0)] |- _ => rewrite (gap0 x) in H end.
      nia.
    - lia. }
  exact (HG _ _ _ _ _ _ _ _ _ (le_n _)).
Qed.

Local Opaque diag_loop edge_loop fw_k vx_loop dij_loop
  diag_loop_cost edge_loop_cost fw_k_cost vx_loop_cost dij_loop_cost.

Lemma slowleak_time_raw x y xs xr :
  cost4 slowleak_cost x y xs xr <=
    3000 * (Cost.size x * Cost.size x * Cost.size x + Cost.size xr
      + Cost.size xs * Cost.size xs + 1) + 5000.
Proof.
  match goal with |- (?lhs <= ?rhs)%nat =>
    pose (budget := rhs);
    assert (Hbudget : budget = rhs) by reflexivity;
    change (lhs <= budget)%nat; clearbody budget end.
  unfold cost4, slowleak_cost, slowleak_impl_cost. cost_simpl.
  bound_named diag_loop_cost diag_loop_time.
  bound_named edge_loop_cost edge_loop_time.
  bound_named fw_k_cost fw_k_time.
  bound_named vx_loop_cost vx_loop_time.
  bound_named dij_loop_cost dij_loop_time.
  make_simpl. simplify_array_set_costs.
  repeat match goal with H : context [Z.to_nat (gap ?x 0)] |- _ => rewrite (gap0 x) in H end.
  pose proof (add_two_bound (PArray.length@{Set} xs)) as HM.
  pose proof (uint_mul_size_le x x) as Hmul.
  change (zn (x*x)%uint63 <= zn x * zn x)%nat in Hmul.
  assert (Hmatrix : charge <= 1 + zn x * zn x) by lia.
  rewrite Hbudget.
  cbv delta [uint] in *.
  change (Cost.size x) with (zn x).
  change (Cost.size xr) with (zn (PArray.length@{Set} xr)).
  change (Cost.size xs) with (zn (PArray.length@{Set} xs)).
  set (N := zn x) in *; clearbody N.
  set (R := zn (PArray.length@{Set} xr)) in *; clearbody R.
  set (S := zn (PArray.length@{Set} xs)) in *; clearbody S.
  set (M := zn (PArray.length@{Set} xs + 2)%uint63) in *; clearbody M.
  match goal with |- (?lhs <= _)%nat =>
    change (lhs <= 3000*(N*N*N+R+S*S+1)+5000)%nat end.
  assert (HN : N <= N*N*N) by (destruct N; nia).
  assert (HN2 : N*N <= N*N*N) by (destruct N; nia).
  assert (HS : S <= S*S+1) by nia.
  clear - Hloop Hloop0 Hloop1 Hloop2 Hloop3 HM HN HN2 HS
    Hmatrix Hmake0 Hmake1 Hmake2.
  assert (HD : 500*(M+1)*M <= 500*(S+3)*(S+2)) by nia.
  assert (HD' : loop_cost3 <= 500*(S+3)*(S+2)+100) by lia.
  assert (Halloc : charge0 + charge1 + charge2 <= 3*(S+3)) by lia.
  clear Hloop3 HD HM Hmake0 Hmake1 Hmake2 M.
  assert (HF : loop_cost1 <= 1200*(N*N*N)+50) by nia.
  assert (HSsquare : S <= S*S) by (destruct S; nia).
  assert (HDpoly : 500*(S+3)*(S+2) <= 2800*S*S+3200).
  { clear - S. destruct S as [|[|S]]; nia. }
  assert (HDfinal : loop_cost3 <= 2800*S*S+3300) by lia.
  assert (Hmatrix' : charge <= 1+N*N*N) by lia.
  clear Hloop1 HN2 Hmatrix HD' HDpoly.
  lia.
Qed.

Theorem slowleak_time : exists c1 c2 : nat,
  forall (intersection_count tire_range : N)
         (stations : list N) (roads : list road_record)
         (intersection_count_int tire_range_int : uint)
         (stations_arr : array uint) (roads_arr : array (uint * uint * uint)),
  valid_input intersection_count tire_range stations roads ->
  repr intersection_count_int intersection_count ->
  repr tire_range_int tire_range -> repr stations_arr stations ->
  repr roads_arr roads ->
  slowleak_time_spec c1 c2 (Cost.size intersection_count_int)
    (Cost.size roads_arr) (Cost.size stations_arr)
    (cost4 slowleak_cost intersection_count_int tire_range_int stations_arr roads_arr).
Proof. exists 3000, 5000. intros. apply slowleak_time_raw. Qed.

Print Assumptions slowleak_correct.
Print Assumptions slowleak_time.
