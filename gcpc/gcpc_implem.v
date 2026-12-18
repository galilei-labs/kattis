(* Implementation of gcpc (gcpc.spec): an order-statistic AVL tree.

   Code.  Every team k (1 <= k <= n) has a key, one 63-bit word that
   encodes its score and its number,
       key = (C - solved) * 2^44 + penalty * 2^17 + k,     C = 2^17 - 1,
   so that the keys are pairwise distinct and a smaller key is a better
   score (more solved problems, or as many and a smaller penalty; the team
   number only breaks ties).  The current key of every team lives in one
   flat array [keys] indexed by team; all n keys live in an AVL tree
   (an inductive, updated functionally, every node carrying its subtree
   size and height; the balancing function is the one of OCaml's Set).
   An event (a, q) deletes team a's old key from the tree, inserts the new
   one, old - 2^44 + q * 2^17, and the rank of team 1 is one plus the
   number of keys below key(1) - 1 (the keys whose score is better),
   counted with the subtree sizes along one root-to-leaf path.
   The bounds of the contract (solved <= 10^5 < 2^17, penalty <=
   10^8 < 2^27, k <= 10^5 < 2^17) keep the key below 2^62.

   Termination: the two loops (initialisation over the teams, the events)
   recurse structurally on an erased [Acc (Zwf 0) (gap m i)] proof as in
   template/polymul1; the tree functions recurse structurally on the
   tree.  No nat, no Z, no list in the code.

   Proof.  The tree is read through its in-order list [elements]: [ok]
   says the size fields are right, [sorted] that the list is strictly
   increasing.  The balancing function does not change the in-order list,
   so insert / delete are the list functions [ins_list] / [del_list] and
   their effect on the multiset of keys is a [Permutation].  The loop
   invariant says that the keys of the tree are, up to permutation, the
   keys of the teams 1..n after the first j events, and the rank query
   then counts, through the encoding, the teams with a better score. *)

From Gcpc.spec Require Import Prelude.
From StdGalilei Require Import repr.
From Stdlib Require Import ZArith NArith List Uint63 PArray ZifyUint63 Lia Zwf.
From Stdlib Require Import Permutation.
From KattisLib Require Import Cost.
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

Lemma alength_bound : forall (t : array int), ((φ (PArray.length t)) <= 4194303)%Z.
Proof.
  intros t. pose proof (leb_length int t) as H.
  rewrite leb_spec, max_length_val in H. exact H.
Qed.

Lemma ltb_true : forall x y : int, (x <? y) = true <-> ((φ x) < (φ y))%Z.
Proof. intros. apply ltb_spec. Qed.

Lemma ltb_false : forall x y : int, (x <? y) = false <-> ((φ y) <= (φ x))%Z.
Proof.
  intros. rewrite <- Bool.not_true_iff_false, ltb_spec. lia.
Qed.

Lemma eqb_true : forall x y : int, (x =? y) = true <-> x = y.
Proof. intros. apply eqb_spec. Qed.

Lemma phi_inj : forall x y : int, (φ x) = (φ y) -> x = y.
Proof. intros. apply to_Z_inj. assumption. Qed.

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

(* ------------------------------------------------------------------ *)
(* The AVL tree with subtree sizes                                     *)
(* ------------------------------------------------------------------ *)

(* Node l k r size height *)
Inductive tree : Set :=
| Leaf : tree
| Node : tree -> int -> tree -> int -> int -> tree.
Elpi complexity tree.

Definition height (t : tree) : int :=
  match t with Leaf => 0 | Node _ _ _ _ h => h end.
Elpi complexity height.
Arguments height_cost : simpl never.

Definition size (t : tree) : int :=
  match t with Leaf => 0 | Node _ _ _ s _ => s end.
Elpi complexity size.
Arguments size_cost : simpl never.

Definition mk (l : tree) (k : int) (r : tree) : tree :=
  Node l k r (size l + size r + 1)
    (if height l <? height r then height r + 1 else height l + 1).
Elpi complexity mk.
Arguments mk_cost : simpl never.

(* The rebalancing of OCaml's Set.bal: l and r differ in height by at most
   3 on entry. *)
Definition bal (l : tree) (k : int) (r : tree) : tree :=
  let hl := height l in
  let hr := height r in
  if hr + 2 <? hl then
    match l with
    | Leaf => mk l k r
    | Node ll lk lr _ _ =>
        if height lr <=? height ll then mk ll lk (mk lr k r)
        else match lr with
             | Leaf => mk l k r
             | Node lrl lrk lrr _ _ => mk (mk ll lk lrl) lrk (mk lrr k r)
             end
    end
  else if hl + 2 <? hr then
    match r with
    | Leaf => mk l k r
    | Node rl rk rr _ _ =>
        if height rl <=? height rr then mk (mk l k rl) rk rr
        else match rl with
             | Leaf => mk l k r
             | Node rll rlk rlr _ _ => mk (mk l k rll) rlk (mk rlr rk rr)
             end
    end
  else mk l k r.
Elpi complexity bal.
Arguments bal_cost : simpl never.

Fixpoint insert (x : int) (t : tree) : tree :=
  match t with
  | Leaf => mk Leaf x Leaf
  | Node l k r _ _ =>
      if x <? k then bal (insert x l) k r
      else if k <? x then bal l k (insert x r)
      else t
  end.
Elpi complexity insert.
Arguments insert_cost : simpl never.

(* The minimum of Node l k r, and the tree without it. *)
Fixpoint remove_min (l : tree) (k : int) (r : tree) : int * tree :=
  match l with
  | Leaf => (k, r)
  | Node ll lk lr _ _ =>
      let (m, l') := remove_min ll lk lr in (m, bal l' k r)
  end.
Elpi complexity remove_min.
Arguments remove_min_cost : simpl never.

Definition merge (l r : tree) : tree :=
  match l, r with
  | Leaf, _ => r
  | _, Leaf => l
  | _, Node rl rk rr _ _ => let (m, r') := remove_min rl rk rr in bal l m r'
  end.
Elpi complexity merge.
Arguments merge_cost : simpl never.

Fixpoint delete (x : int) (t : tree) : tree :=
  match t with
  | Leaf => Leaf
  | Node l k r _ _ =>
      if x <? k then bal (delete x l) k r
      else if k <? x then bal l k (delete x r)
      else merge l r
  end.
Elpi complexity delete.
Arguments delete_cost : simpl never.

(* The number of keys below q (OS-RANK). *)
Fixpoint count_lt (q : int) (t : tree) : int :=
  match t with
  | Leaf => 0
  | Node l k r _ _ =>
      if k <? q then size l + 1 + count_lt q r else count_lt q l
  end.
Elpi complexity count_lt.
Arguments count_lt_cost : simpl never.

(* ------------------------------------------------------------------ *)
(* The tree through its in-order list                                  *)
(* ------------------------------------------------------------------ *)

Fixpoint elements (t : tree) : list int :=
  match t with
  | Leaf => []
  | Node l k r _ _ => elements l ++ k :: elements r
  end.

Fixpoint ok (t : tree) : Prop :=
  match t with
  | Leaf => True
  | Node l k r s _ =>
      ok l /\ ok r /\
      (φ s) = Z.of_nat (List.length (elements l) + List.length (elements r) + 1)
  end.

Definition nel (t : tree) : Z := Z.of_nat (List.length (elements t)).

Lemma nel_node : forall l k r s h,
  nel (Node l k r s h) = (nel l + nel r + 1)%Z.
Proof. intros. unfold nel. simpl. rewrite length_app. simpl. lia. Qed.

Lemma nel_nonneg : forall t, (0 <= nel t)%Z.
Proof. intros. unfold nel. lia. Qed.

Lemma size_ok : forall t, ok t -> (φ (size t)) = nel t.
Proof.
  intros [| l k r s h] H; [reflexivity|].
  simpl in H. destruct H as (_ & _ & Hs). simpl. rewrite Hs.
  unfold nel. simpl. rewrite length_app. simpl. lia.
Qed.

Lemma ok_bound : forall t, ok t -> (nel t < wB)%Z.
Proof.
  intros t H. rewrite <- size_ok by exact H. apply to_Z_bounded.
Qed.

Lemma ok_mk : forall l k r, ok l -> ok r -> (nel l + nel r + 1 < wB)%Z ->
  ok (mk l k r).
Proof.
  intros l k r Hl Hr Hb. simpl. split; [exact Hl|]. split; [exact Hr|].
  pose proof (size_ok l Hl). pose proof (size_ok r Hr).
  pose proof (nel_nonneg l). pose proof (nel_nonneg r).
  unfold nel in *.
  rewrite add_spec, add_spec, H, H0. change (φ 1) with 1%Z.
  rewrite (Z.mod_small (_ + _)) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Lemma elements_mk : forall l k r,
  elements (mk l k r) = elements l ++ k :: elements r.
Proof. reflexivity. Qed.

Lemma ok_node : forall l k r s h, ok (Node l k r s h) -> ok l /\ ok r.
Proof. intros l k r s h (H1 & H2 & _). split; assumption. Qed.

Ltac nel_simpl := repeat rewrite ?nel_node in *.

Lemma bal_spec : forall l k r, ok l -> ok r -> (nel l + nel r + 1 < wB)%Z ->
  ok (bal l k r) /\ elements (bal l k r) = elements l ++ k :: elements r.
Proof.
  intros l k r Hl Hr Hb.
  pose proof (nel_nonneg l). pose proof (nel_nonneg r).
  unfold bal.
  destruct (height r + 2 <? height l).
  - destruct l as [| ll lk lr ls lh].
    + split; [apply ok_mk; auto | reflexivity].
    + destruct (ok_node _ _ _ _ _ Hl) as [Hll Hlr].
      rewrite nel_node in *.
      pose proof (nel_nonneg ll). pose proof (nel_nonneg lr).
      destruct (height lr <=? height ll).
      * split.
        -- apply ok_mk; auto; [apply ok_mk; auto; lia|]. unfold mk; rewrite nel_node. lia.
        -- simpl. rewrite <- app_assoc. reflexivity.
      * destruct lr as [| lrl lrk lrr lrs lrh].
        -- split; [apply ok_mk; auto; rewrite ?nel_node; lia | reflexivity].
        -- destruct (ok_node _ _ _ _ _ Hlr) as [Hlrl Hlrr].
           rewrite nel_node in *.
           pose proof (nel_nonneg lrl). pose proof (nel_nonneg lrr).
           split.
           ++ apply ok_mk; [apply ok_mk; auto; lia | apply ok_mk; auto; lia |].
              unfold mk; rewrite !nel_node. lia.
           ++ simpl. rewrite <- ?app_assoc. simpl. rewrite <- ?app_assoc.
              reflexivity.
  - destruct (height l + 2 <? height r).
    + destruct r as [| rl rk rr rs rh].
      * split; [apply ok_mk; auto | reflexivity].
      * destruct (ok_node _ _ _ _ _ Hr) as [Hrl Hrr].
        rewrite nel_node in *.
        pose proof (nel_nonneg rl). pose proof (nel_nonneg rr).
        destruct (height rl <=? height rr).
        -- split.
           ++ apply ok_mk; auto; [apply ok_mk; auto; lia|]. unfold mk; rewrite nel_node. lia.
           ++ simpl. rewrite <- app_assoc. reflexivity.
        -- destruct rl as [| rll rlk rlr rls rlh].
           ++ split; [apply ok_mk; auto; rewrite ?nel_node; lia | reflexivity].
           ++ destruct (ok_node _ _ _ _ _ Hrl) as [Hrll Hrlr].
              rewrite nel_node in *.
              pose proof (nel_nonneg rll). pose proof (nel_nonneg rlr).
              split.
              ** apply ok_mk; [apply ok_mk; auto; lia | apply ok_mk; auto; lia |].
                 unfold mk; rewrite !nel_node. lia.
              ** simpl. rewrite <- ?app_assoc. simpl. rewrite <- ?app_assoc.
                 reflexivity.
    + split; [apply ok_mk; auto | reflexivity].
Qed.

(* ------------------------------------------------------------------ *)
(* Sorted lists, insertion and deletion on lists                       *)
(* ------------------------------------------------------------------ *)

Fixpoint sorted (l : list int) : Prop :=
  match l with
  | [] => True
  | x :: l' => (forall y, In y l' -> ((φ x) < (φ y))%Z) /\ sorted l'
  end.

Lemma sorted_app : forall l1 l2, sorted (l1 ++ l2) ->
  sorted l1 /\ sorted l2 /\
  (forall x y, In x l1 -> In y l2 -> ((φ x) < (φ y))%Z).
Proof.
  induction l1 as [| a l1 IH]; intros l2 H; simpl in *.
  - split; [exact I|]. split; [exact H|]. intros x y [].
  - destruct H as [Ha H]. destruct (IH l2 H) as (H1 & H2 & H3).
    split; [split; [intros y Hy; apply Ha; apply in_or_app; left; exact Hy | exact H1]|].
    split; [exact H2|].
    intros x y [<- | Hx] Hy.
    + apply Ha. apply in_or_app. right. exact Hy.
    + apply H3; assumption.
Qed.

Lemma sorted_node : forall l k r, sorted (l ++ k :: r) ->
  sorted l /\ sorted r /\ (forall y, In y l -> ((φ y) < (φ k))%Z) /\
  (forall y, In y r -> ((φ k) < (φ y))%Z).
Proof.
  intros l k r H. destruct (sorted_app l (k :: r) H) as (H1 & [H2 H4] & H3).
  split; [exact H1|]. split; [exact H4|]. split; [|exact H2].
  intros y Hy. apply H3; [exact Hy | left; reflexivity].
Qed.

Fixpoint ins_list (x : int) (l : list int) : list int :=
  match l with
  | [] => [x]
  | y :: l' => if x <? y then x :: l else if x =? y then l else y :: ins_list x l'
  end.

Fixpoint del_list (x : int) (l : list int) : list int :=
  match l with
  | [] => []
  | y :: l' => if x <? y then l else if x =? y then l' else y :: del_list x l'
  end.

Lemma ins_app_lt : forall x k l1 l2, ((φ x) < (φ k))%Z ->
  ins_list x (l1 ++ k :: l2) = ins_list x l1 ++ k :: l2.
Proof.
  intros x k l1 l2 Hk. induction l1 as [| y l1 IH]; simpl.
  - replace (x <? k) with true by (symmetry; apply ltb_true; exact Hk). reflexivity.
  - destruct (x <? y); [reflexivity|]. destruct (x =? y); [reflexivity|].
    rewrite IH. reflexivity.
Qed.

Lemma ins_app_gt : forall x l1 l2, (forall y, In y l1 -> ((φ y) < (φ x))%Z) ->
  ins_list x (l1 ++ l2) = l1 ++ ins_list x l2.
Proof.
  intros x l1 l2 H. induction l1 as [| y l1 IH]; simpl; [reflexivity|].
  assert (Hy : ((φ y) < (φ x))%Z) by (apply H; left; reflexivity).
  replace (x <? y) with false by (symmetry; apply ltb_false; lia).
  replace (x =? y) with false
    by (symmetry; apply Bool.not_true_iff_false; rewrite eqb_true; intros ->; lia).
  rewrite IH by (intros z Hz; apply H; right; exact Hz). reflexivity.
Qed.

Lemma ins_same : forall k l, ins_list k (k :: l) = k :: l.
Proof.
  intros k l. simpl.
  replace (k <? k) with false by (symmetry; apply ltb_false; lia).
  replace (k =? k) with true by (symmetry; apply eqb_true; reflexivity).
  reflexivity.
Qed.

Lemma del_app_lt : forall x k l1 l2, ((φ x) < (φ k))%Z ->
  del_list x (l1 ++ k :: l2) = del_list x l1 ++ k :: l2.
Proof.
  intros x k l1 l2 Hk. induction l1 as [| y l1 IH]; simpl.
  - replace (x <? k) with true by (symmetry; apply ltb_true; exact Hk). reflexivity.
  - destruct (x <? y); [reflexivity|]. destruct (x =? y); [reflexivity|].
    rewrite IH. reflexivity.
Qed.

Lemma del_app_gt : forall x l1 l2, (forall y, In y l1 -> ((φ y) < (φ x))%Z) ->
  del_list x (l1 ++ l2) = l1 ++ del_list x l2.
Proof.
  intros x l1 l2 H. induction l1 as [| y l1 IH]; simpl; [reflexivity|].
  assert (Hy : ((φ y) < (φ x))%Z) by (apply H; left; reflexivity).
  replace (x <? y) with false by (symmetry; apply ltb_false; lia).
  replace (x =? y) with false
    by (symmetry; apply Bool.not_true_iff_false; rewrite eqb_true; intros ->; lia).
  rewrite IH by (intros z Hz; apply H; right; exact Hz). reflexivity.
Qed.

Lemma del_same : forall k l, del_list k (k :: l) = l.
Proof.
  intros k l. simpl.
  replace (k <? k) with false by (symmetry; apply ltb_false; lia).
  replace (k =? k) with true by (symmetry; apply eqb_true; reflexivity).
  reflexivity.
Qed.

Lemma ins_length : forall x l,
  (List.length (ins_list x l) <= S (List.length l))%nat.
Proof.
  intros x l. induction l as [| y l IH]; simpl; [lia|].
  destruct (x <? y); simpl; [lia|]. destruct (x =? y); simpl; lia.
Qed.

Lemma del_length : forall x l,
  (List.length (del_list x l) <= List.length l)%nat.
Proof.
  intros x l. induction l as [| y l IH]; simpl; [lia|].
  destruct (x <? y); simpl; [lia|]. destruct (x =? y); simpl; lia.
Qed.

Lemma in_ins : forall x l z, In z (ins_list x l) -> z = x \/ In z l.
Proof.
  intros x l z. induction l as [| y l IH]; simpl.
  - intros [-> | []]. left; reflexivity.
  - destruct (x <? y).
    + intros [-> | H]; [left; reflexivity | right; exact H].
    + destruct (x =? y); [intros H; right; exact H|].
      intros [-> | H]; [right; left; reflexivity|].
      destruct (IH H) as [-> | H']; [left; reflexivity | right; right; exact H'].
Qed.

Lemma in_del : forall x l z, In z (del_list x l) -> In z l.
Proof.
  intros x l z. induction l as [| y l IH]; simpl; [tauto|].
  destruct (x <? y); [tauto|]. destruct (x =? y); [tauto|].
  intros [-> | H]; [left; reflexivity | right; apply IH; exact H].
Qed.

Lemma ins_sorted : forall x l, sorted l -> sorted (ins_list x l).
Proof.
  intros x l. induction l as [| y l IH]; simpl; intros Hs.
  - split; [intros z []| exact I].
  - destruct Hs as [Hy Hs].
    destruct (x <? y) eqn:E1.
    + rewrite ltb_true in E1. simpl. split; [|split; assumption].
      intros z [<- | Hz]; [exact E1|]. specialize (Hy z Hz). lia.
    + destruct (x =? y) eqn:E2; [simpl; split; assumption|].
      rewrite ltb_false in E1.
      assert (Hne : (φ y) <> (φ x))
        by (intro F; apply phi_inj in F; subst y;
            rewrite (proj2 (eqb_true x x) eq_refl) in E2; discriminate).
      simpl. split; [| apply IH; exact Hs].
      intros z Hz. destruct (in_ins x l z Hz) as [-> | Hz']; [lia | apply Hy; exact Hz'].
Qed.

Lemma del_sorted : forall x l, sorted l -> sorted (del_list x l).
Proof.
  intros x l. induction l as [| y l IH]; simpl; intros Hs; [exact I|].
  destruct Hs as [Hy Hs].
  destruct (x <? y); [simpl; split; assumption|].
  destruct (x =? y); [exact Hs|].
  simpl. split; [| apply IH; exact Hs].
  intros z Hz. apply Hy. apply (in_del x). exact Hz.
Qed.

Lemma ins_perm : forall x l, ~ In x l -> Permutation (ins_list x l) (x :: l).
Proof.
  intros x l. induction l as [| y l IH]; simpl; intros Hn; [reflexivity|].
  destruct (x <? y); [reflexivity|].
  destruct (x =? y) eqn:E.
  - rewrite eqb_true in E. subst y. exfalso. apply Hn. left. reflexivity.
  - eapply perm_trans; [apply perm_skip; apply IH; tauto|]. apply perm_swap.
Qed.

Lemma del_perm : forall x l, sorted l -> In x l ->
  Permutation (x :: del_list x l) l.
Proof.
  intros x l. induction l as [| y l IH]; simpl; intros Hs Hin; [destruct Hin|].
  destruct Hs as [Hy Hs].
  destruct (x <? y) eqn:E1.
  - rewrite ltb_true in E1. exfalso.
    destruct Hin as [-> | Hin]; [lia|]. specialize (Hy x Hin). lia.
  - destruct (x =? y) eqn:E2.
    + rewrite eqb_true in E2. subst y. reflexivity.
    + assert (Hin' : In x l).
      { destruct Hin as [-> | Hin]; [|exact Hin].
        rewrite (proj2 (eqb_true x x) eq_refl) in E2. discriminate. }
      eapply perm_trans; [apply perm_swap|]. apply perm_skip. apply IH; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* The tree operations, on the in-order list                           *)
(* ------------------------------------------------------------------ *)

Lemma insert_spec : forall x t, ok t -> sorted (elements t) -> (nel t + 1 < wB)%Z ->
  ok (insert x t) /\ elements (insert x t) = ins_list x (elements t).
Proof.
  intros x t. induction t as [| l IHl k r IHr s h]; intros Hok Hs Hb.
  - split; [apply ok_mk; [exact I | exact I | unfold nel; simpl; rewrite wB_val; lia] | reflexivity].
  - destruct (ok_node _ _ _ _ _ Hok) as [Hl Hr].
    simpl in Hs. destruct (sorted_node _ _ _ Hs) as (Hsl & Hsr & Hlk & Hkr).
    rewrite nel_node in Hb.
    pose proof (nel_nonneg l). pose proof (nel_nonneg r).
    simpl insert. destruct (x <? k) eqn:E1.
    + rewrite ltb_true in E1.
      destruct (IHl Hl Hsl ltac:(lia)) as [Hok' He'].
      assert (Hn : (nel (insert x l) <= nel l + 1)%Z).
      { unfold nel. rewrite He'. pose proof (ins_length x (elements l)). lia. }
      destruct (bal_spec (insert x l) k r Hok' Hr ltac:(lia)) as [Hb1 Hb2].
      split; [exact Hb1|]. rewrite Hb2, He'. simpl. rewrite ins_app_lt by exact E1.
      reflexivity.
    + destruct (k <? x) eqn:E2.
      * rewrite ltb_true in E2.
        destruct (IHr Hr Hsr ltac:(lia)) as [Hok' He'].
        assert (Hn : (nel (insert x r) <= nel r + 1)%Z).
        { unfold nel. rewrite He'. pose proof (ins_length x (elements r)). lia. }
        destruct (bal_spec l k (insert x r) Hl Hok' ltac:(lia)) as [Hb1 Hb2].
        split; [exact Hb1|]. rewrite Hb2, He'. simpl.
        replace (elements l ++ k :: elements r) with ((elements l ++ [k]) ++ elements r)
          by (rewrite <- app_assoc; reflexivity).
        rewrite ins_app_gt.
        -- rewrite <- app_assoc. reflexivity.
        -- intros y Hy. apply in_app_or in Hy. destruct Hy as [Hy | [<- | []]];
             [specialize (Hlk y Hy); lia | exact E2].
      * rewrite ltb_false in E1, E2.
        assert (x = k) by (apply phi_inj; lia). subst x.
        split; [exact Hok|]. simpl.
        rewrite ins_app_gt by exact Hlk. rewrite ins_same. reflexivity.
Qed.

Lemma remove_min_spec : forall l k r, ok l -> ok r -> (nel l + nel r + 1 < wB)%Z ->
  ok (snd (remove_min l k r)) /\
  fst (remove_min l k r) :: elements (snd (remove_min l k r))
  = elements l ++ k :: elements r.
Proof.
  intros l. induction l as [| ll IH lk lr _ ls lh]; intros k r Hl Hr Hb.
  - simpl. split; [exact Hr | reflexivity].
  - destruct (ok_node _ _ _ _ _ Hl) as [Hll Hlr].
    rewrite nel_node in Hb.
    pose proof (nel_nonneg ll). pose proof (nel_nonneg lr). pose proof (nel_nonneg r).
    destruct (IH lk lr Hll Hlr ltac:(lia)) as [Hok He].
    simpl. destruct (remove_min ll lk lr) as [m l'] eqn:Er. simpl in Hok, He |- *.
    assert (Hn : (nel l' + 1 = nel ll + nel lr + 1)%Z).
    { unfold nel. pose proof (f_equal (@List.length int) He) as HL.
      simpl in HL. rewrite length_app in HL. simpl in HL. lia. }
    destruct (bal_spec l' k r Hok Hr ltac:(lia)) as [Hb1 Hb2].
    split; [exact Hb1|]. rewrite Hb2.
    change (m :: elements l' ++ k :: elements r) with ((m :: elements l') ++ k :: elements r).
    rewrite He. rewrite <- app_assoc. reflexivity.
Qed.

Lemma merge_spec : forall l r, ok l -> ok r -> (nel l + nel r < wB)%Z ->
  ok (merge l r) /\ elements (merge l r) = elements l ++ elements r.
Proof.
  intros l r Hl Hr Hb.
  destruct l as [| ll lk lr ls lh]; [split; [exact Hr | reflexivity]|].
  destruct r as [| rl rk rr rs rh]; [split; [exact Hl | simpl; rewrite app_nil_r; reflexivity]|].
  destruct (ok_node _ _ _ _ _ Hr) as [Hrl Hrr].
  rewrite (nel_node rl) in Hb.
  pose proof (nel_nonneg rl). pose proof (nel_nonneg rr). pose proof (nel_nonneg (Node ll lk lr ls lh)).
  destruct (remove_min_spec rl rk rr Hrl Hrr ltac:(lia)) as [Hok He].
  unfold merge. destruct (remove_min rl rk rr) as [m r'] eqn:Er. simpl in Hok, He.
  assert (Hn : (nel r' + 1 = nel rl + nel rr + 1)%Z).
  { unfold nel. pose proof (f_equal (@List.length int) He) as HL.
      simpl in HL. rewrite length_app in HL. simpl in HL. lia. }
  destruct (bal_spec (Node ll lk lr ls lh) m r' Hl Hok ltac:(lia)) as [Hb1 Hb2].
  split; [exact Hb1|]. rewrite Hb2, He. reflexivity.
Qed.

Lemma delete_spec : forall x t, ok t -> sorted (elements t) ->
  ok (delete x t) /\ elements (delete x t) = del_list x (elements t).
Proof.
  intros x t. induction t as [| l IHl k r IHr s h]; intros Hok Hs.
  - simpl. split; [exact I | reflexivity].
  - destruct (ok_node _ _ _ _ _ Hok) as [Hl Hr].
    pose proof (ok_bound _ Hok) as Hb. rewrite nel_node in Hb.
    simpl in Hs. destruct (sorted_node _ _ _ Hs) as (Hsl & Hsr & Hlk & Hkr).
    pose proof (nel_nonneg l). pose proof (nel_nonneg r).
    simpl delete. destruct (x <? k) eqn:E1.
    + rewrite ltb_true in E1.
      destruct (IHl Hl Hsl) as [Hok' He'].
      assert (Hn : (nel (delete x l) <= nel l)%Z).
      { unfold nel. rewrite He'. pose proof (del_length x (elements l)). lia. }
      pose proof (nel_nonneg (delete x l)).
      destruct (bal_spec (delete x l) k r Hok' Hr ltac:(lia)) as [Hb1 Hb2].
      split; [exact Hb1|]. rewrite Hb2, He'. simpl. rewrite del_app_lt by exact E1.
      reflexivity.
    + destruct (k <? x) eqn:E2.
      * rewrite ltb_true in E2.
        destruct (IHr Hr Hsr) as [Hok' He'].
        assert (Hn : (nel (delete x r) <= nel r)%Z).
        { unfold nel. rewrite He'. pose proof (del_length x (elements r)). lia. }
        pose proof (nel_nonneg (delete x r)).
        destruct (bal_spec l k (delete x r) Hl Hok' ltac:(lia)) as [Hb1 Hb2].
        split; [exact Hb1|]. rewrite Hb2, He'. simpl.
        replace (elements l ++ k :: elements r) with ((elements l ++ [k]) ++ elements r)
          by (rewrite <- app_assoc; reflexivity).
        rewrite del_app_gt.
        -- rewrite <- app_assoc. reflexivity.
        -- intros y Hy. apply in_app_or in Hy. destruct Hy as [Hy | [<- | []]];
             [specialize (Hlk y Hy); lia | exact E2].
      * rewrite ltb_false in E1, E2.
        assert (x = k) by (apply phi_inj; lia). subst x.
        destruct (merge_spec l r Hl Hr ltac:(lia)) as [Hm1 Hm2].
        split; [exact Hm1|]. rewrite Hm2. simpl.
        rewrite del_app_gt by exact Hlk. rewrite del_same. reflexivity.
Qed.

Lemma filter_all : forall (f : int -> bool) l, (forall y, In y l -> f y = true) ->
  filter f l = l.
Proof.
  intros f l H. induction l as [| y l IH]; simpl; [reflexivity|].
  rewrite H by (left; reflexivity). rewrite IH by (intros z Hz; apply H; right; exact Hz).
  reflexivity.
Qed.

Lemma filter_none : forall (f : int -> bool) l, (forall y, In y l -> f y = false) ->
  filter f l = [].
Proof.
  intros f l H. induction l as [| y l IH]; simpl; [reflexivity|].
  rewrite H by (left; reflexivity). apply IH. intros z Hz; apply H; right; exact Hz.
Qed.

Lemma count_lt_spec : forall q t, ok t -> sorted (elements t) ->
  (φ (count_lt q t)) = Z.of_nat (List.length (filter (fun y => y <? q) (elements t))).
Proof.
  intros q t. induction t as [| l IHl k r IHr s h]; intros Hok Hs; [reflexivity|].
  destruct (ok_node _ _ _ _ _ Hok) as [Hl Hr].
  pose proof (ok_bound _ Hok) as Hb. rewrite nel_node in Hb.
  simpl in Hs. destruct (sorted_node _ _ _ Hs) as (Hsl & Hsr & Hlk & Hkr).
  simpl count_lt. simpl elements. rewrite filter_app. simpl filter.
  destruct (k <? q) eqn:E.
  - rewrite ltb_true in E.
    rewrite (filter_all _ (elements l))
      by (intros y Hy; apply ltb_true; specialize (Hlk y Hy); lia).
    pose proof (IHr Hr Hsr) as Hc. pose proof (size_ok l Hl) as Hsz.
    assert (Hcr : (Z.of_nat (List.length (filter (fun y => (y <? q)%uint63) (elements r))) <= nel r)%Z).
    { unfold nel. pose proof (filter_length_le (fun y => (y <? q)%uint63) (elements r)). lia. }
    rewrite length_app. simpl length.
    pose proof (nel_nonneg l). unfold nel in *.
    rewrite add_spec, add_spec, Hsz, Hc. change (φ 1) with 1%Z.
    rewrite (Z.mod_small (_ + 1)) by lia. rewrite Z.mod_small by lia.
    cbn [List.length]. lia.
  - rewrite ltb_false in E.
    rewrite (filter_none _ (elements r))
      by (intros y Hy; apply ltb_false; specialize (Hkr y Hy); lia).
    rewrite app_nil_r. apply IHl; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* The program                                                         *)
(* ------------------------------------------------------------------ *)

Definition KD : int := 17592186044416.        (* 2^44 *)
Definition KE : int := 131072.                (* 2^17 *)
Definition K0 : int := 2305825417027649536.   (* (2^17 - 1) * 2^44 *)
Elpi complexity KD.
Elpi complexity KE.
Elpi complexity K0.

(* Teams k .. n1 - 1 receive their initial key K0 + k (score (0, 0)),
   in [keys] and in the tree. *)
Fixpoint init_loop (n1 k : int) (keys : array int) (T : tree)
    (H : Acc (Zwf 0) (gap n1 k)) {struct H} : array int * tree :=
  match bdec (k <? n1) with
  | left Hk =>
      let key := K0 + k in
      init_loop n1 (k + 1) keys.[k <- key] (insert key T)
        (Acc_inv H (dec_step n1 k Hk))
  | right _ => (keys, T)
  end.
Elpi complexity init_loop.
Arguments init_loop_cost : simpl never.

Lemma init_loop_eq : forall n1 k keys T H,
  init_loop n1 k keys T H =
  match bdec (k <? n1) with
  | left Hk =>
      let key := K0 + k in
      init_loop n1 (k + 1) keys.[k <- key] (insert key T)
        (Acc_inv H (dec_step n1 k Hk))
  | right _ => (keys, T)
  end.
Proof. intros. destruct H. reflexivity. Qed.

Definition event_array := array (uint * uint).
Elpi complexity event_array.

Elpi complexity fst.
Elpi complexity snd.

Lemma event_length_bound : forall (xt : event_array), (φ (PArray.length xt) <= 4194303)%Z.
Proof.
  intros xt. pose proof (leb_length (uint * uint) xt) as H.
  rewrite leb_spec, max_length_val in H. exact H.
Qed.

(* Events j .. m - 1: team a = (fst xt.[j]) solves a problem with penalty
   snd event; out.[j] receives the rank of team 1 after it. *)
Fixpoint ev_loop (xt : event_array) (m j : int) (keys : array int) (T : tree)
    (out : array int) (H : Acc (Zwf 0) (gap m j)) {struct H} : array int :=
  match bdec (j <? m) with
  | left Hj =>
      let event := xt.[j] in
      let a := fst event in
      let old := keys.[a] in
      let new := old - KD + snd event * KE in
      let keys' := keys.[a <- new] in
      let T' := insert new (delete old T) in
      let ans := count_lt (keys'.[1] - 1) T' + 1 in
      ev_loop xt m (j + 1) keys' T' out.[j <- ans]
        (Acc_inv H (dec_step m j Hj))
  | right _ => out
  end.
Elpi complexity ev_loop.
Arguments ev_loop_cost : simpl never.

Lemma ev_loop_eq : forall xt m j keys T out H,
  ev_loop xt m j keys T out H =
  match bdec (j <? m) with
  | left Hj =>
      let event := xt.[j] in
      let a := fst event in
      let old := keys.[a] in
      let new := old - KD + snd event * KE in
      let keys' := keys.[a <- new] in
      let T' := insert new (delete old T) in
      let ans := count_lt (keys'.[1] - 1) T' + 1 in
      ev_loop xt m (j + 1) keys' T' out.[j <- ans]
        (Acc_inv H (dec_step m j Hj))
  | right _ => out
  end.
Proof. intros. destruct H. reflexivity. Qed.

Definition gcpc_impl (n : uint) (xt : event_array) : array uint :=
  let m := PArray.length xt in
  let n1 := n + 1 in
  let (keys, T) :=
    init_loop n1 1 (PArray.make n1 0) Leaf (Zwf_well_founded 0 (gap n1 1)) in
  ev_loop xt m 0 keys T (PArray.make m 0) (Zwf_well_founded 0 (gap m 0)).
Elpi complexity gcpc_impl.

(* ------------------------------------------------------------------ *)
(* Prop side: the encoding of a score                                  *)
(* ------------------------------------------------------------------ *)

Definition enc (s pe a : Z) : Z := ((131071 - s) * 17592186044416 + pe * 131072 + a)%Z.

Lemma enc_better : forall (s pe s1 pe1 a : N),
  (s <= 100000)%N -> (pe <= 100000000)%N -> (s1 <= 100000)%N -> (pe1 <= 100000000)%N ->
  (1 <= a <= 100000)%N ->
  (enc (Z.of_N s) (Z.of_N pe) (Z.of_N a) <? enc (Z.of_N s1) (Z.of_N pe1) 1 - 1)%Z
  = better (s, pe) (s1, pe1).
Proof.
  intros s pe s1 pe1 a Hs Hp Hs1 Hp1 Ha.
  set (A := ((131071 - Z.of_N s) * 134217728 + Z.of_N pe)%Z).
  set (A1 := ((131071 - Z.of_N s1) * 134217728 + Z.of_N pe1)%Z).
  assert (E1 : enc (Z.of_N s) (Z.of_N pe) (Z.of_N a) = (A * 131072 + Z.of_N a)%Z)
    by (unfold enc, A; ring).
  assert (E2 : (enc (Z.of_N s1) (Z.of_N pe1) 1 - 1 = A1 * 131072)%Z)
    by (unfold enc, A1; ring).
  rewrite E1, E2.
  assert (Hlex : (A < A1)%Z <-> (s1 < s)%N \/ (s = s1 /\ pe < pe1)%N).
  { unfold A, A1. split; intros H.
    - destruct (N.lt_trichotomy s1 s) as [H1 | [H1 | H1]]; [left; exact H1| |];
        [subst; right; split; [reflexivity | lia] | exfalso; lia].
    - destruct H as [H | [-> H]]; lia. }
  unfold better.
  destruct (Z.ltb_spec (A * 131072 + Z.of_N a) (A1 * 131072)) as [H | H].
  - assert (HA : (A < A1)%Z) by lia. apply Hlex in HA.
    symmetry. apply Bool.orb_true_iff.
    destruct HA as [HA | [-> HA]]; [left; apply N.ltb_lt; exact HA|].
    right. rewrite N.eqb_refl. apply N.ltb_lt. exact HA.
  - assert (HA : ~ (A < A1)%Z) by lia. rewrite Hlex in HA.
    symmetry. apply Bool.orb_false_iff. split.
    + apply N.ltb_ge. lia.
    + apply Bool.andb_false_iff. destruct (N.eqb_spec s s1) as [-> | Hne]; [|left; reflexivity].
      right. apply N.ltb_ge. lia.
Qed.

Lemma enc_team : forall s pe a s' pe' a' : Z,
  (0 <= s <= 100000)%Z -> (0 <= pe <= 100000000)%Z ->
  (0 <= s' <= 100000)%Z -> (0 <= pe' <= 100000000)%Z ->
  (0 <= a < 131072)%Z -> (0 <= a' < 131072)%Z ->
  enc s pe a = enc s' pe' a' -> a = a'.
Proof.
  intros s pe a s' pe' a' Hs Hp Hs' Hp' Ha Ha' H. unfold enc in H.
  assert (Hm : (((131071 - s) * 134217728 + pe - ((131071 - s') * 134217728 + pe')) * 131072
               = a' - a)%Z) by lia.
  set (X := ((131071 - s) * 134217728 + pe - ((131071 - s') * 134217728 + pe'))%Z) in Hm.
  destruct (Z.lt_trichotomy X 0) as [HX | [HX | HX]]; lia.
Qed.

Lemma Z_ltb_int : forall x y : int, (x <? y)%uint63 = ((φ x) <? (φ y))%Z.
Proof.
  intros x y. destruct (x <? y)%uint63 eqn:E.
  - rewrite ltb_true in E. symmetry. apply Z.ltb_lt. exact E.
  - rewrite ltb_false in E. symmetry. apply Z.ltb_ge. exact E.
Qed.

(* ------------------------------------------------------------------ *)
(* Prop side: lists                                                    *)
(* ------------------------------------------------------------------ *)

Lemma firstn_S_app : forall (l : list N) j, (j < List.length l)%nat ->
  firstn (S j) l = firstn j l ++ [nth j l 0%N].
Proof.
  induction l as [| x l IH]; intros [| j] H; simpl in *; try lia; [reflexivity|].
  f_equal. apply IH. lia.
Qed.

Lemma combine_app_eq : forall (l1 l2 l1' l2' : list N),
  List.length l1 = List.length l1' ->
  combine (l1 ++ l2) (l1' ++ l2') = combine l1 l1' ++ combine l2 l2'.
Proof.
  induction l1 as [| x l1 IH]; intros l2 [| y l1'] l2' H; simpl in *; try lia;
    [reflexivity|]. f_equal. apply IH. lia.
Qed.

Lemma fold_add : forall (x : N) l, fold_right N.add x l = (fold_right N.add 0 l + x)%N.
Proof. intros x l. induction l as [| y l IH]; simpl; lia. Qed.

Lemma perm_filter_length : forall (A : Type) (f : A -> bool) (l l' : list A),
  Permutation l l' -> List.length (filter f l) = List.length (filter f l').
Proof.
  intros A f l l' H. induction H; simpl.
  - reflexivity.
  - destruct (f x); simpl; lia.
  - destruct (f x), (f y); simpl; lia.
  - lia.
Qed.

Lemma filter_length_map : forall (A B : Type) (f : B -> bool) (h : A -> B) l,
  List.length (filter f (map h l)) = List.length (filter (fun x => f (h x)) l).
Proof.
  intros A B f h l. induction l as [| x l IH]; simpl; [reflexivity|].
  destruct (f (h x)); simpl; lia.
Qed.

Lemma NoDup_map_inj : forall (A B : Type) (f : A -> B) l,
  (forall x y, f x = f y -> x = y) -> NoDup l -> NoDup (map f l).
Proof.
  intros A B f l Hf Hl. induction Hl as [| x l Hx Hl IH]; simpl; constructor; auto.
  intro Hin. apply in_map_iff in Hin. destruct Hin as (y & Hy & Hin).
  apply Hf in Hy. subst y. contradiction.
Qed.

Lemma in_teams : forall n a, In a (teams n) <-> (1 <= a <= n)%N.
Proof.
  intros n a. unfold teams. rewrite in_map_iff. split.
  - intros (i & <- & Hi). apply in_seq in Hi. lia.
  - intros H. exists (N.to_nat a). split; [lia|]. apply in_seq. lia.
Qed.

Lemma teams_NoDup : forall n, NoDup (teams n).
Proof.
  intros n. unfold teams. apply NoDup_map_inj; [intros; lia|]. apply seq_NoDup.
Qed.

Lemma teams_length : forall n, List.length (teams n) = N.to_nat n.
Proof. intros n. unfold teams. rewrite length_map, length_seq. reflexivity. Qed.

Lemma event_field (xt : event_array) (rows : list (N * N))
    (f : uint * uint -> uint) (g : N * N -> N) :
  repr xt rows -> (forall x r, repr x r -> repr (f x) (g r)) ->
  forall k : int, (φ k < Z.of_nat (List.length (map g rows)))%Z ->
  φ (f xt.[k]) = Z.of_N (nth (Z.to_nat (φ k)) (map g rows) 0%N).
Proof.
  intros [_ H] F k K. rewrite length_map in K.
  pose proof (to_Z_bounded k) as B.
  assert (I : (Z.to_nat (φ k) < List.length rows)%nat)
    by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by exact (proj1 B); exact K).
  destruct (H _ I) as (r & E & R).
  rewrite Z2Nat.id, of_to_Z in R by exact (proj1 B).
  pose proof (eq_trans (nth_error_map g _ rows) (f_equal (option_map g) E)) as G.
  rewrite (nth_error_nth _ _ 0%N G).
  pose proof (F _ _ R) as V. unfold repr, repr_uint in V.
  transitivity (Z.of_N (Z.to_N (φ (f xt.[k])))).
  - symmetry. apply Z2N.id, to_Z_bounded.
  - exact (f_equal Z.of_N V).
Qed.

(* The initialisation loop                                             *)
(* ------------------------------------------------------------------ *)

Lemma init_loop_spec : forall (nz : Z) (n1 : int),
  (φ n1) = (nz + 1)%Z -> (0 <= nz <= 100000)%Z ->
  forall z (k : int) (keys : array int) (T : tree) (H : Acc (Zwf 0) (gap n1 k)),
  gap n1 k = z -> (1 <= (φ k) <= (φ n1))%Z ->
  (φ (PArray.length keys)) = (φ n1) ->
  (forall i : int, (1 <= (φ i) < (φ k))%Z -> (φ (keys.[i])) = ((φ K0) + (φ i))%Z) ->
  ok T -> sorted (elements T) ->
  Permutation (map to_Z (elements T))
              (map (fun i => (φ K0) + Z.of_nat i)%Z (seq 1 (Z.to_nat (φ k) - 1))) ->
  (φ (PArray.length (fst (init_loop n1 k keys T H)))) = (φ n1) /\
  (forall i : int, (1 <= (φ i) <= nz)%Z ->
     (φ ((fst (init_loop n1 k keys T H)).[i])) = ((φ K0) + (φ i))%Z) /\
  ok (snd (init_loop n1 k keys T H)) /\
  sorted (elements (snd (init_loop n1 k keys T H))) /\
  Permutation (map to_Z (elements (snd (init_loop n1 k keys T H))))
              (map (fun i => (φ K0) + Z.of_nat i)%Z (seq 1 (Z.to_nat nz))).
Proof.
  intros nz n1 Hn1 Hnz z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros k keys T H Hz Hk Hkl Hkeys Hok Hs Hperm.
  rewrite init_loop_eq.
  destruct (bdec (k <? n1)) as [Hlt | Hge].
  - pose proof Hlt as Hlt'. rewrite ltb_true in Hlt'.
    assert (Hk1 : (φ (k + 1)) = ((φ k) + 1)%Z)
      by (rewrite add_spec; change (φ 1) with 1%Z; apply Z.mod_small; rewrite wB_val; lia).
    assert (Hkey : (φ (K0 + k)) = ((φ K0) + (φ k))%Z)
      by (rewrite add_spec; apply Z.mod_small;
          change (φ K0) with 2305825417027649536%Z; rewrite wB_val; lia).
    assert (Hnin : ~ In (K0 + k) (elements T)).
    { intros Hi. apply (in_map to_Z) in Hi. apply (Permutation_in _ Hperm) in Hi.
      apply in_map_iff in Hi. destruct Hi as (i & Hi & Hiin). apply in_seq in Hiin. lia. }
    assert (Hb : (nel T + 1 < wB)%Z).
    { unfold nel. pose proof (Permutation_length Hperm) as HL.
      rewrite !length_map, length_seq in HL. rewrite wB_val. lia. }
    destruct (insert_spec (K0 + k) T Hok Hs Hb) as [Hok' He'].
    cbv zeta. eapply IH; [ | reflexivity | lia | | | | | ].
    + rewrite <- Hz. apply dec_step. exact Hlt.
    + rewrite alength_set. exact Hkl.
    + intros i Hi. rewrite Hk1 in Hi. destruct (Z.eq_dec (φ i) (φ k)) as [E | E].
      * assert (i = k) by (apply phi_inj; exact E). subst i.
        rewrite aget_set_same by (apply ltb_true; lia). exact Hkey.
      * rewrite aget_set_other by (intro F; apply E; rewrite F; reflexivity).
        apply Hkeys. lia.
    + exact Hok'.
    + rewrite He'. apply ins_sorted. exact Hs.
    + rewrite He'. eapply perm_trans; [apply Permutation_map; apply ins_perm; exact Hnin|].
      cbn [map]. rewrite Hkey.
      replace (Z.to_nat (φ (k + 1)) - 1)%nat with (S (Z.to_nat (φ k) - 1)) by lia.
      rewrite seq_S, map_app. cbn [map].
      replace ((φ K0) + Z.of_nat (1 + (Z.to_nat (φ k) - 1)))%Z with ((φ K0) + (φ k))%Z by lia.
      eapply perm_trans; [apply perm_skip; exact Hperm|]. apply Permutation_cons_append.
  - rewrite ltb_false in Hge. cbn [fst snd].
    split; [exact Hkl|]. split; [intros i Hi; apply Hkeys; lia|].
    split; [exact Hok|]. split; [exact Hs|].
    replace (Z.to_nat nz) with (Z.to_nat (φ k) - 1)%nat by lia. exact Hperm.
Qed.

(* ------------------------------------------------------------------ *)
(* The events                                                          *)
(* ------------------------------------------------------------------ *)

(** The number of problems solved by [team] in the supplied event prefix. *)
Definition solved (team : N) (event_teams : list N) : N :=
  len (filter (fun event_team => (event_team =? team)%N)
    event_teams).

(** The total penalty accumulated by [team] in the supplied event prefix. *)
Fixpoint penalty (team : N)
  (event_teams event_penalties : list N) : N :=
  match event_teams, event_penalties with
  | event_team :: teams, event_penalty :: penalties =>
      ((if (event_team =? team)%N then event_penalty else 0) + penalty team teams penalties)%N
  | _, _ => 0%N
  end.

(** The pair of solved-problem count and total penalty for [team] after the supplied
    events. *)
Definition column_score (team : N)
  (event_teams event_penalties : list N)
    : N * N :=
  (solved team event_teams, penalty team event_teams
    event_penalties).

(** One plus the number of teams whose column_score is better than team one's column_score after
    the supplied events. *)
Definition column_rank (team_count : N)
  (event_teams event_penalties : list N)
    : N :=
  (1 + len (filter (fun team => better (column_score team
    event_teams
            event_penalties)
            (column_score 1 event_teams
            event_penalties))
                  (teams team_count)))%N.

(** ** Correctness *)

Definition gcpc_columns_spec (team_count : N)
  (event_teams event_penalties : list N)
    (output : list N) : Prop :=
  len output = len event_teams /\
  forall i : nat, (i < List.length event_teams)%nat ->
    nth i output 0%N =
      column_rank team_count (firstn (S i) event_teams)
        (firstn (S i) event_penalties).

Lemma event_score team events : score team events = column_score team (map fst events) (map snd events).
Proof.
  unfold score, column_score. f_equal.
  - unfold solved, len.
    assert (E : map fst (filter (fun e => (fst e =? team)%N) events) =
                filter (fun a => (a =? team)%N) (map fst events)).
    { induction events as [|[a p] rest IH]; [reflexivity|].
      cbn [map filter fst]. destruct (a =? team)%N; [|exact IH].
      cbn [map fst]. now rewrite IH. }
    now rewrite <- E, length_map.
  - induction events as [|[a p] rest IH]; [reflexivity|].
    cbn [map filter fst snd penalty]. destruct (a =? team)%N; cbn [total_penalty]; rewrite IH; lia.
Qed.

Lemma event_rank n events : rank n events = column_rank n (map fst events) (map snd events).
Proof.
  unfold rank, column_rank.
  assert (E : filter (fun team => better (score team events) (score 1%N events)) (teams n) =
    filter (fun team => better (column_score team (map fst events) (map snd events))
      (column_score 1%N (map fst events) (map snd events))) (teams n)).
  { apply filter_ext. intro team. now rewrite !event_score. }
  now rewrite E.
Qed.

Section Events.

Variables (n : N) (t p : list N).
Hypothesis TeamCount : (1 <= n <= 10 ^ 5)%N.
Hypothesis EventCount : (1 <= len t <= 10 ^ 5)%N.
Hypothesis EqualLengths : len p = len t.
Hypothesis TeamBounds : Forall (fun team => (1 <= team <= n)%N) t.
Hypothesis PenaltyBounds : Forall (fun penalty => (1 <= penalty <= 1000)%N) p.

Lemma vi_facts : (1 <= n <= 100000)%N /\ ((1 <= List.length t)%nat /\ (N.of_nat (List.length t) <= 100000)%N) /\
  List.length p = List.length t /\
  (forall j, (j < List.length t)%nat ->
     (1 <= nth j t 0 <= n)%N /\ (1 <= nth j p 0 <= 1000)%N).
Proof.
  pose proof TeamCount as Hn. pose proof EventCount as Hm. pose proof EqualLengths as Hpl.
  pose proof TeamBounds as Ht. pose proof PenaltyBounds as Hp. unfold len in *.
  change (10 ^ 5)%N with 100000%N in *.
  split; [exact Hn|]. split; [lia|]. split; [lia|].
  intros j Hj. rewrite Forall_forall in Ht, Hp. split.
  - apply Ht. apply nth_In. exact Hj.
  - apply Hp. apply nth_In. lia.
Qed.

Lemma solved_step : forall j a, (j < List.length t)%nat ->
  solved a (firstn (S j) t)
  = (solved a (firstn j t) + if (nth j t 0 =? a)%N then 1 else 0)%N.
Proof.
  intros j a Hj. unfold solved, len. rewrite firstn_S_app by exact Hj.
  rewrite filter_app, length_app. simpl. destruct (nth j t 0 =? a)%N; simpl; lia.
Qed.

Lemma penalty_fold : forall team teams penalties,
  penalty team teams penalties =
  fold_right N.add 0%N
    (map (fun '(event_team, event_penalty) =>
      if (event_team =? team)%N then event_penalty else 0%N)
      (combine teams penalties)).
Proof.
  intros team teams. induction teams as [|a teams IH]; intros [|event_penalty penalties];
    cbn [penalty combine map fold_right]; try reflexivity.
  rewrite IH. reflexivity.
Qed.

Lemma penalty_step : forall j a, (j < List.length t)%nat ->
  penalty a (firstn (S j) t) (firstn (S j) p)
  = (penalty a (firstn j t) (firstn j p) + if (nth j t 0 =? a)%N then nth j p 0 else 0)%N.
Proof.
  intros j a Hj. destruct vi_facts as (_ & _ & Hpl & _).
  rewrite !penalty_fold. rewrite (firstn_S_app t j), (firstn_S_app p j) by lia.
  rewrite combine_app_eq by (rewrite !length_firstn; lia).
  rewrite map_app, fold_right_app. cbn [combine map fold_right].
  rewrite (fold_add (_ + 0)%N). lia.
Qed.

Lemma solved_bound : forall j a, (j <= List.length t)%nat ->
  (solved a (firstn j t) <= N.of_nat j)%N.
Proof.
  induction j as [| j IH]; intros a Hj.
  - unfold solved, len. simpl. lia.
  - rewrite solved_step by lia. specialize (IH a ltac:(lia)).
    destruct (_ =? _)%N; lia.
Qed.

Lemma penalty_bound : forall j a, (j <= List.length t)%nat ->
  (penalty a (firstn j t) (firstn j p) <= 1000 * N.of_nat j)%N.
Proof.
  induction j as [| j IH]; intros a Hj.
  - unfold penalty. simpl. lia.
  - rewrite penalty_step by lia. specialize (IH a ltac:(lia)).
    destruct vi_facts as (_ & _ & _ & Hev). destruct (Hev j ltac:(lia)) as [_ Hpj].
    destruct (_ =? _)%N; lia.
Qed.

(* The key of team a after the first j events. *)
Definition keyf (j : nat) (a : N) : Z :=
  enc (Z.of_N (solved a (firstn j t))) (Z.of_N (penalty a (firstn j t) (firstn j p)))
      (Z.of_N a).

Lemma keyf_step : forall j a, (j < List.length t)%nat ->
  keyf (S j) a = if (nth j t 0 =? a)%N
                 then (keyf j a - 17592186044416 + Z.of_N (nth j p 0%N) * 131072)%Z
                 else keyf j a.
Proof.
  intros j a Hj. unfold keyf. rewrite solved_step, penalty_step by exact Hj.
  destruct (_ =? _)%N; unfold enc; lia.
Qed.

Lemma keyf_0 : forall a, keyf 0 a = (2305825417027649536 + Z.of_N a)%Z.
Proof using t p.
  clear TeamCount EventCount EqualLengths TeamBounds PenaltyBounds n.
  intros a. unfold keyf. rewrite !firstn_0. unfold solved, penalty, len.
  cbn [filter combine map fold_right List.length]. unfold enc. lia.
Qed.

(* The column_rank query. *)
Lemma rank_count : forall j (T : tree) (q : int), (1 <= j <= List.length t)%nat ->
  ok T -> sorted (elements T) ->
  Permutation (map to_Z (elements T)) (map (keyf j) (teams n)) ->
  (φ q) = (keyf j 1 - 1)%Z ->
  (φ (count_lt q T + 1)) = Z.of_N (column_rank n (firstn j t) (firstn j p)).
Proof.
  intros j T q Hj Hok Hs Hperm Hq.
  destruct vi_facts as (Hn & Hm & _ & _).
  rewrite add_spec. rewrite (count_lt_spec q T Hok Hs).
  assert (Hc : List.length (filter (fun y => (y <? q)%uint63) (elements T))
     = List.length (filter (fun a => better (column_score a (firstn j t) (firstn j p))
                                          (column_score 1 (firstn j t) (firstn j p))) (teams n))).
  { transitivity (List.length (filter (fun z => (z <? (φ q))%Z) (map to_Z (elements T)))).
    - rewrite filter_length_map. f_equal. apply filter_ext. intros y. apply Z_ltb_int.
    - rewrite (perm_filter_length _ _ _ _ Hperm). rewrite filter_length_map. f_equal.
      apply filter_ext_in. intros a Ha. apply in_teams in Ha.
      rewrite Hq. unfold keyf, column_score.
      pose proof (solved_bound j a ltac:(lia)). pose proof (penalty_bound j a ltac:(lia)).
      pose proof (solved_bound j 1 ltac:(lia)). pose proof (penalty_bound j 1 ltac:(lia)).
      apply enc_better; lia. }
  rewrite Hc. unfold column_rank, len. change (φ 1) with 1%Z.
  match goal with |- context [List.length (filter ?f (teams n))] =>
    pose proof (filter_length_le f (teams n)) as Hle end.
  rewrite teams_length in Hle.
  rewrite Z.mod_small by (rewrite wB_val; lia). lia.
Qed.

Variable xt : event_array.
Hypothesis Lt : (φ (PArray.length xt) = Z.of_nat (List.length t))%Z.
Hypothesis Ht : (forall i : int, (φ i < Z.of_nat (List.length t))%Z ->
    φ (fst xt.[i]) = Z.of_N (nth (Z.to_nat (φ i)) t 0%N)).
Hypothesis Hp : (forall i : int, (φ i < Z.of_nat (List.length p))%Z ->
    φ (snd xt.[i]) = Z.of_N (nth (Z.to_nat (φ i)) p 0%N)).

Definition Inv (j : int) (keys : array int) (T : tree) (out : array int) : Prop :=
  (φ (PArray.length keys)) = (Z.of_N n + 1)%Z /\
  (forall i : int, (1 <= (φ i) <= Z.of_N n)%Z ->
     (φ (keys.[i])) = keyf (Z.to_nat (φ j)) (Z.to_N (φ i))) /\
  ok T /\ sorted (elements T) /\
  Permutation (map to_Z (elements T)) (map (keyf (Z.to_nat (φ j))) (teams n)) /\
  PArray.length out = PArray.length xt /\
  (forall i : int, ((φ i) < (φ j))%Z ->
     (φ (out.[i])) = Z.of_N (column_rank n (firstn (S (Z.to_nat (φ i))) t)
                                  (firstn (S (Z.to_nat (φ i))) p))).

Lemma step_inv : forall (j : int) keys T out,
  ((φ j) < (φ (PArray.length xt)))%Z -> Inv j keys T out ->
  Inv (j + 1) keys.[(fst xt.[j]) <- keys.[(fst xt.[j])] - KD + (snd xt.[j]) * KE]
    (insert (keys.[(fst xt.[j])] - KD + (snd xt.[j]) * KE) (delete (keys.[(fst xt.[j])]) T))
    out.[j <- count_lt (keys.[(fst xt.[j]) <- keys.[(fst xt.[j])] - KD + (snd xt.[j]) * KE].[1] - 1)
                 (insert (keys.[(fst xt.[j])] - KD + (snd xt.[j]) * KE) (delete (keys.[(fst xt.[j])]) T)) + 1].
Proof.
  intros j keys T out Hj (Hkl & Hk & Hok & Hs & Hperm & Hol & Ho).
  destruct vi_facts as (Hn & Hm & Hpl & Hev).

  pose proof (to_Z_bounded j) as Bj.
  assert (Hj1 : (φ (j + 1)) = ((φ j) + 1)%Z)
    by (rewrite add_spec; change (φ 1) with 1%Z; apply Z.mod_small; rewrite wB_val; lia).
  assert (Hjn : (Z.to_nat (φ j) < List.length t)%nat) by lia.
  assert (Hta : (φ ((fst xt.[j]))) = Z.of_N (nth (Z.to_nat (φ j)) t 0%N))
    by (apply Ht; lia).
  assert (Hpa : (φ ((snd xt.[j]))) = Z.of_N (nth (Z.to_nat (φ j)) p 0%N))
    by (apply Hp; lia).
  assert (Hjn1 : Z.to_nat (φ (j + 1)) = S (Z.to_nat (φ j))) by lia.
  unfold Inv. rewrite Hjn1.
  set (jn := Z.to_nat (φ j)) in *.
  destruct (Hev jn Hjn) as [Hta' Hpa'].
  set (ta := nth jn t 0%N) in *. set (pa := nth jn p 0%N) in *.
  set (a := (fst xt.[j])) in *.
  set (old := keys.[a]).
  assert (Hold : (φ old) = keyf jn ta)
    by (unfold old; rewrite Hk by lia; rewrite Hta, N2Z.id; reflexivity).
  pose proof (solved_bound jn ta ltac:(lia)) as Bs.
  pose proof (penalty_bound jn ta ltac:(lia)) as Bp.
  set (new := old - KD + (snd xt.[j]) * KE).
  assert (BK : (17592186044416 <= keyf jn ta <= 2305843009213693952)%Z)
    by (unfold keyf, enc; lia).
  assert (Hnew : (φ new) = keyf (S jn) ta).
  { rewrite keyf_step by exact Hjn. fold ta pa. rewrite N.eqb_refl.
    unfold new. rewrite add_spec, sub_spec, mul_spec, Hold, Hpa.
    change (φ KD) with 17592186044416%Z. change (φ KE) with 131072%Z.
    rewrite (Z.mod_small (keyf jn ta - _)) by (rewrite wB_val; lia).
    rewrite (Z.mod_small (Z.of_N pa * _)) by (rewrite wB_val; lia).
    rewrite Z.mod_small by (rewrite wB_val; unfold keyf, enc; lia). reflexivity. }
  assert (Hlta : (a <? PArray.length keys) = true) by (apply ltb_true; rewrite Hkl; lia).
  set (keys' := keys.[a <- new]).
  assert (Hk' : forall i : int, (1 <= (φ i) <= Z.of_N n)%Z ->
                (φ (keys'.[i])) = keyf (S jn) (Z.to_N (φ i))).
  { intros i Hi. unfold keys'. destruct (Z.eq_dec (φ i) (φ a)) as [E | E].
    - assert (i = a) by (apply phi_inj; exact E). subst i.
      rewrite aget_set_same by exact Hlta. rewrite Hnew, Hta, N2Z.id. reflexivity.
    - rewrite aget_set_other by (intros F; apply E; rewrite F; reflexivity).
      rewrite Hk by exact Hi. rewrite keyf_step by exact Hjn. fold ta.
      destruct (N.eqb_spec ta (Z.to_N (φ i))); [exfalso; lia | reflexivity]. }
  (* the tree *)
  set (E := elements T) in *.
  assert (Hin_old : In old E).
  { assert (Hi : In (keyf jn ta) (map to_Z E)).
    { apply (Permutation_in _ (Permutation_sym Hperm)). apply in_map. apply in_teams. lia. }
    apply in_map_iff in Hi. destruct Hi as (x & Hx & Hxin).
    assert (x = old) by (apply phi_inj; lia). subst x. exact Hxin. }
  destruct (delete_spec old T Hok Hs) as [Hok1 He1].
  fold E in He1.
  set (D := del_list old E) in *.
  pose proof (del_perm old E Hs Hin_old) as HpD.
  destruct (in_split ta (teams n)) as (A & B & HAB); [apply in_teams; lia|].
  pose proof (teams_NoDup n) as Hnd. rewrite HAB in Hnd.
  pose proof (NoDup_remove_2 _ _ _ Hnd) as HnAB.
  assert (HgA : map (keyf (S jn)) A = map (keyf jn) A).
  { apply map_ext_in. intros b Hb. rewrite keyf_step by exact Hjn. fold ta.
    destruct (N.eqb_spec ta b); [|reflexivity].
    subst b. exfalso. apply HnAB. apply in_or_app. left. exact Hb. }
  assert (HgB : map (keyf (S jn)) B = map (keyf jn) B).
  { apply map_ext_in. intros b Hb. rewrite keyf_step by exact Hjn. fold ta.
    destruct (N.eqb_spec ta b); [|reflexivity].
    subst b. exfalso. apply HnAB. apply in_or_app. right. exact Hb. }
  assert (HD : Permutation (map to_Z D) (map (keyf jn) A ++ map (keyf jn) B)).
  { apply (Permutation_cons_inv (a := (φ old))).
    change ((φ old) :: map to_Z D) with (map to_Z (old :: D)).
    eapply perm_trans; [apply Permutation_map; exact HpD|].
    eapply perm_trans; [exact Hperm|]. rewrite HAB, map_app. cbn [map].
    rewrite Hold. apply Permutation_sym. apply Permutation_middle. }
  assert (Hnin : ~ In new D).
  { intros Hi. apply (in_map to_Z) in Hi. apply (Permutation_in _ HD) in Hi.
    rewrite <- map_app in Hi. apply in_map_iff in Hi. destruct Hi as (b & Hb & Hbin).
    assert (Hbt : In b (teams n)).
    { rewrite HAB. apply in_app_or in Hbin. apply in_or_app.
      destruct Hbin as [Hbin | Hbin]; [left; exact Hbin | right; right; exact Hbin]. }
    apply in_teams in Hbt.
    rewrite Hnew in Hb. unfold keyf in Hb.
    pose proof (solved_bound jn b ltac:(lia)). pose proof (penalty_bound jn b ltac:(lia)).
    pose proof (solved_bound (S jn) ta ltac:(lia)).
    pose proof (penalty_bound (S jn) ta ltac:(lia)).
    apply enc_team in Hb; try lia.
    assert (b = ta) by lia. subst b. apply HnAB. exact Hbin. }
  assert (Hlen_D : (nel (delete old T) + 1 < wB)%Z).
  { unfold nel. rewrite He1. pose proof (Permutation_length HD) as HL.
    rewrite length_map, length_app, !length_map in HL.
    pose proof (teams_length n) as TL. rewrite HAB, length_app in TL. cbn [List.length] in TL.
    rewrite wB_val. lia. }
  assert (Hs1 : sorted (elements (delete old T))) by (rewrite He1; apply del_sorted; exact Hs).
  destruct (insert_spec new _ Hok1 Hs1 Hlen_D) as [Hok2 He2].
  set (T' := insert new (delete old T)) in *.
  assert (Hs2 : sorted (elements T')) by (rewrite He2; apply ins_sorted; exact Hs1).
  assert (Hperm2 : Permutation (map to_Z (elements T')) (map (keyf (S jn)) (teams n))).
  { rewrite He2, He1. eapply perm_trans; [apply Permutation_map; apply ins_perm; exact Hnin|].
    cbn [map]. rewrite HAB, map_app. cbn [map]. rewrite HgA, HgB, Hnew.
    eapply perm_trans; [apply perm_skip; exact HD|]. apply Permutation_middle. }
  split; [unfold keys'; rewrite alength_set; exact Hkl|].
  split; [exact Hk'|].
  split; [exact Hok2|]. split; [exact Hs2|]. split; [exact Hperm2|].
  split; [rewrite alength_set; exact Hol|].
  intros i Hi. rewrite Hj1 in Hi.
  destruct (Z.eq_dec (φ i) (φ j)) as [Eij | Nij].
  - assert (i = j) by (apply phi_inj; exact Eij). subst i.
    rewrite aget_set_same by (apply ltb_true; rewrite Hol; lia).
    fold jn. apply rank_count; [lia | exact Hok2 | exact Hs2 | exact Hperm2 |].
    assert (H1 : (φ (keys'.[1])) = keyf (S jn) 1) by (rewrite Hk'; [reflexivity | change (φ 1) with 1%Z; lia]).
    assert (B1 : (1 <= keyf (S jn) 1)%Z).
    { unfold keyf, enc.
      pose proof (solved_bound (S jn) 1 ltac:(lia)). pose proof (penalty_bound (S jn) 1 ltac:(lia)).
      lia. }
    rewrite sub_spec, H1. change (φ 1) with 1%Z. apply Z.mod_small.
    pose proof (to_Z_bounded (keys'.[1])). lia.
  - rewrite aget_set_other by (intro F; apply Nij; rewrite F; reflexivity).
    apply Ho. lia.
Qed.

Lemma ev_loop_spec : forall z (j : int) keys T out
  (H : Acc (Zwf 0) (gap (PArray.length xt) j)),
  gap (PArray.length xt) j = z -> ((φ j) <= (φ (PArray.length xt)))%Z -> Inv j keys T out ->
  PArray.length (ev_loop xt (PArray.length xt) j keys T out H) = PArray.length xt /\
  forall i : int, ((φ i) < (φ (PArray.length xt)))%Z ->
    (φ ((ev_loop xt (PArray.length xt) j keys T out H).[i]))
    = Z.of_N (column_rank n (firstn (S (Z.to_nat (φ i))) t) (firstn (S (Z.to_nat (φ i))) p)).
Proof.
  intros z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros j keys T out H Hz Hjm HI. rewrite ev_loop_eq.
  destruct (bdec (j <? PArray.length xt)) as [Hj | Hj].
  - pose proof Hj as Hj'. rewrite ltb_true in Hj'.
    pose proof (event_length_bound xt).
    assert (Hj1 : (φ (j + 1)) = ((φ j) + 1)%Z)
      by (rewrite add_spec; change (φ 1) with 1%Z; apply Z.mod_small; rewrite wB_val;
          pose proof (to_Z_bounded j); lia).
    cbv zeta. eapply IH; [ | reflexivity | lia | apply step_inv; assumption ].
    rewrite <- Hz. apply dec_step. exact Hj.
  - rewrite ltb_false in Hj. destruct HI as (_ & _ & _ & _ & _ & Hol & Ho).
    split; [exact Hol|]. intros i Hi. apply Ho. lia.
Qed.

End Events.

(* ------------------------------------------------------------------ *)
(* The contract                                                        *)
(* ------------------------------------------------------------------ *)

(* The output list: the column_rank of team 1 after each prefix of events. *)
Definition out_list (n : N) (t p : list N) : list N :=
  map (fun i => column_rank n (firstn (S i) t) (firstn (S i) p)) (seq 0 (List.length t)).

Lemma out_correct : forall (n : N) (t p : list N) (r : array@{Set} uint),
  Z.of_nat (List.length t) = (φ (PArray.length@{Set} r)) ->
  (forall i : int, ((φ i) < Z.of_nat (List.length t))%Z ->
     (φ (PArray.get@{Set} r i))
     = Z.of_N (column_rank n (firstn (S (Z.to_nat (φ i))) t) (firstn (S (Z.to_nat (φ i))) p))) ->
  repr r (out_list n t p) /\ gcpc_columns_spec n t p (out_list n t p).
Proof.
  intros n t p r Hrl0 Hrc0.
  assert (Hrl : Z.of_nat (List.length t) = (φ (PArray.length@{repr_array.u0} r))) by exact Hrl0.
  assert (Hrc : forall i : int, ((φ i) < Z.of_nat (List.length t))%Z ->
     (φ (PArray.get@{repr_array.u0} r i))
     = Z.of_N (column_rank n (firstn (S (Z.to_nat (φ i))) t) (firstn (S (Z.to_nat (φ i))) p)))
    by exact Hrc0.
  clear Hrl0 Hrc0.
  assert (Hlen : List.length (out_list n t p) = List.length t).
  { unfold out_list. rewrite length_map, length_seq. reflexivity. }
  assert (Hnth : forall i, (i < List.length t)%nat ->
            nth_error (out_list n t p) i = Some (column_rank n (firstn (S i) t) (firstn (S i) p))).
  { intros i Hi. unfold out_list. rewrite nth_error_map, nth_error_seq.
    destruct (Nat.ltb_spec i (List.length t)); [reflexivity | lia]. }
  pose proof (to_Z_bounded (PArray.length@{repr_array.u0} r)) as Bl.
  split.
  - split.
    + rewrite Hlen. exact Hrl.
    + intros i Hi. rewrite Hlen in Hi.
      exists (column_rank n (firstn (S i) t) (firstn (S i) p)). split; [apply Hnth; exact Hi|].
      unfold repr, repr_uint.
      assert (Hi' : (φ (of_Z (Z.of_nat i))) = Z.of_nat i).
      { rewrite of_Z_spec. apply Z.mod_small. lia. }
      change (Uint63.of_nat i) with (of_Z (Z.of_nat i)).
      rewrite Hrc by lia. rewrite Hi', Nat2Z.id, N2Z.id. reflexivity.
  - split.
    + unfold len. rewrite Hlen. reflexivity.
    + intros i Hi. erewrite nth_error_nth; [reflexivity|]. apply Hnth. exact Hi.
Qed.

Lemma gcpc_impl_correct : forall (n : N) (t p : list N) (xn : uint) (xt : event_array),
  (1 <= n <= 10 ^ 5)%N ->
  (1 <= len t <= 10 ^ 5)%N ->
  len p = len t ->
  Forall (fun team => (1 <= team <= n)%N) t ->
  Forall (fun penalty => (1 <= penalty <= 1000)%N) p -> repr xn n -> (φ (PArray.length xt) = Z.of_nat (List.length t))%Z ->
  (forall i : int, (φ i < Z.of_nat (List.length t))%Z ->
    φ (fst xt.[i]) = Z.of_N (nth (Z.to_nat (φ i)) t 0%N)) ->
  (forall i : int, (φ i < Z.of_nat (List.length p))%Z ->
    φ (snd xt.[i]) = Z.of_N (nth (Z.to_nat (φ i)) p 0%N)) ->
  exists o : list N, repr (gcpc_impl xn xt) o /\ gcpc_columns_spec n t p o.
Proof.
  intros n t p xn xt TeamCount EventCount EqualLengths TeamBounds PenaltyBounds Hn Lt Ht Hp.
  destruct (vi_facts n t p TeamCount EventCount EqualLengths TeamBounds PenaltyBounds) as (Hnb & Hm & Hpl & _).
  assert (Hxn : (φ xn) = Z.of_N n).
  { unfold repr, repr_uint in Hn. pose proof (to_Z_bounded xn). lia. }
  assert (Hn1 : (φ (xn + 1)) = (Z.of_N n + 1)%Z)
    by (rewrite add_spec, Hxn; change (φ 1) with 1%Z; apply Z.mod_small; rewrite wB_val; lia).

  exists (out_list n t p).
  unfold gcpc_impl.
  set (n1 := xn + 1) in *.
  assert (Hmk : (φ (PArray.length (PArray.make n1 0))) = (φ n1)).
  { rewrite alength_make.
    replace (n1 <=? PArray.max_length) with true; [reflexivity|].
    symmetry. apply leb_spec. rewrite max_length_val. lia. }
  destruct (init_loop_spec (Z.of_N n) n1 Hn1 ltac:(lia) _ 1 (PArray.make n1 0) Leaf
              (Zwf_well_founded 0 (gap n1 1)) eq_refl
              ltac:(change (φ 1) with 1%Z; lia) Hmk
              ltac:(intros i Hi; change (φ 1) with 1%Z in Hi; lia) I I
              ltac:(change (φ 1) with 1%Z; apply perm_nil))
    as (Hkl & Hk & Hok & Hs & Hperm).
  destruct (init_loop n1 1 (PArray.make n1 0) Leaf (Zwf_well_founded 0 (gap n1 1)))
    as [keys T].
  cbn [fst snd] in Hkl, Hk, Hok, Hs, Hperm.
  set (m := PArray.length xt).
  assert (HmL : PArray.length (PArray.make m 0) = m).
  { rewrite alength_make.
    replace (m <=? PArray.max_length) with true; [reflexivity|].
    symmetry. apply leb_spec. exact (event_length_bound xt). }
  assert (HI : Inv n t p xt 0 keys T (PArray.make m 0)).
  { unfold Inv. change (φ 0) with 0%Z. cbn [Z.to_nat].
    split; [rewrite Hkl; exact Hn1|].
    split.
    { intros i Hi. rewrite Hk by exact Hi. rewrite keyf_0.
      change (φ K0) with 2305825417027649536%Z. lia. }
    split; [exact Hok|]. split; [exact Hs|].
    split.
    { replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) in Hperm by lia. eapply perm_trans; [exact Hperm|]. unfold teams. rewrite map_map.
      apply Permutation_refl'. apply map_ext. intros i. rewrite keyf_0.
      change (φ K0) with 2305825417027649536%Z. lia. }
    split; [exact HmL|].
    intros i Hi. pose proof (to_Z_bounded i). lia. }
  destruct (ev_loop_spec n t p TeamCount EventCount EqualLengths TeamBounds PenaltyBounds xt Lt Ht Hp _ 0 keys T (PArray.make m 0)
              (Zwf_well_founded 0 (gap m 0)) eq_refl
              ltac:(change (φ 0) with 0%Z; pose proof (to_Z_bounded m); lia) HI)
    as [Hrl Hrc].
  unfold m in *.
  apply out_correct.
  - pose proof (f_equal to_Z Hrl) as H'. rewrite Lt in H'. exact (eq_sym H').
  - intros i Hi. exact (Hrc i ltac:(lia)).
Qed.

(* ------------------------------------------------------------------ *)
(* The spec's items, at top level                                      *)
(* ------------------------------------------------------------------ *)

Definition gcpc : uint -> event_array -> array uint := gcpc_impl.
Elpi complexity gcpc.

Lemma gcpc_correct :
  forall (n : N) (events : list (N * N)) (xn : uint) (xt : array (uint * uint)),
  valid_input n events -> repr xn n -> repr xt events ->
  exists o : list N, repr (gcpc xn xt) o /\ gcpc_spec n events o.
Proof.
  intros n events xn xt Hv Hn Hr.
  destruct Hv as [TeamCount Count Entries].
  set (t := map fst events) in *. set (p := map snd events) in *.
  assert (EventCount : (1 <= len t <= 10 ^ 5)%N) by (unfold len, t; now rewrite length_map).
  assert (EqualLengths : len p = len t) by (unfold len, p, t; now rewrite !length_map).
  assert (TeamBounds : Forall (fun team => (1 <= team <= n)%N) t).
  { unfold t. rewrite Forall_map. eapply Forall_impl; [|exact Entries]. intros [team penalty] H. exact (proj1 H). }
  assert (PenaltyBounds : Forall (fun penalty => (1 <= penalty <= 1000)%N) p).
  { unfold p. rewrite Forall_map. eapply Forall_impl; [|exact Entries]. intros [team penalty] H. exact (proj2 H). }
  assert (Lt : φ (PArray.length xt) = Z.of_nat (List.length t))
    by (unfold t; rewrite length_map; symmetry; exact (proj1 Hr)).
  pose proof (event_field xt events fst fst Hr (fun _ _ R => proj1 R)) as Ht.
  pose proof (event_field xt events snd snd Hr (fun _ _ R => proj2 R)) as Hp.
  fold t in Ht. fold p in Hp.
  destruct (gcpc_impl_correct n t p xn xt TeamCount EventCount EqualLengths TeamBounds PenaltyBounds Hn Lt Ht Hp) as (o & Ho & Hlen & Hout).
  exists o. split; [exact Ho|]. split.
  - unfold len in *. unfold t in Hlen. now rewrite length_map in Hlen.
  - intros j Hj. unfold t, p in Hout.
    specialize (Hout j ltac:(now rewrite length_map)).
    rewrite Hout, event_rank, !firstn_map. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Cost: the bound gcpc_time                                           *)
(* ------------------------------------------------------------------ *)

(* The cost twins of the tree functions are bounded by the depth of their
   argument (height/size/mk/bal: constants; insert, delete, count_lt,
   remove_min, merge: linear in the depth).  The balance invariant [avl]
   (heights stored right, children's depths differ by at most 2, as in
   OCaml's Set) is preserved by bal / insert / remove_min / merge / delete
   and bounds the depth by 3 log2 (cnt + 1) + 2.  The two loops are bounded
   by induction on their gap, the tree having at most n keys (exactly n in
   the event loop, by the correctness invariant [Inv]). *)

Lemma height_time t (tC : tree_cost stepsCM t) : (cost (height_cost stepsCM t tC) <= 2)%nat.
Proof. destruct tC; unfold height_cost; cost_simpl; lia. Qed.
Lemma size_time t (tC : tree_cost stepsCM t) : (cost (size_cost stepsCM t tC) <= 2)%nat.
Proof. destruct tC; unfold size_cost; cost_simpl; lia. Qed.

Lemma mk_time l lC k kC r rC : (cost (mk_cost stepsCM l lC) = 0 /\
  cost (extract (mk_cost stepsCM l lC) k kC) = 0 /\
  cost (extract (extract (mk_cost stepsCM l lC) k kC) r rC) <= 30)%nat.
Proof.
  unfold mk_cost. split; [reflexivity|]. split; [reflexivity|]. cost_simpl.
  pose proof (height_time l lC). pose proof (height_time r rC).
  pose proof (size_time l lC). pose proof (size_time r rC).
  cost_destruct (height l <? height r); cost_simpl; lia.
Qed.

Ltac mk_bounds :=
  repeat match goal with
  | |- context [@cost ?T ?m] =>
      lazymatch m with
      | extract (extract (mk_cost _ ?l ?lC) ?k ?kC) ?r ?rC =>
          let c := fresh "c" in let Hc := fresh "Hc" in
          destruct (mk_time l lC k kC r rC) as (_ & _ & Hc); cost_align Hc;
          set (c := @cost T m) in *; clearbody c
      | extract (mk_cost _ ?l ?lC) ?k ?kC => change (@cost T m) with 0%nat
      | mk_cost _ ?l ?lC => change (@cost T m) with 0%nat
      | height_cost _ ?l ?lC =>
          let c := fresh "c" in let Hc := fresh "Hc" in
          pose proof (height_time l lC) as Hc; cost_align Hc;
          set (c := @cost T m) in *; clearbody c
      end
  end.

Lemma bal_time l lC k kC r rC : (call_cost3 (bal_cost stepsCM) l lC k kC r rC <= 200)%nat.
Proof.
  unfold bal_cost.
  destruct lC as [| ll llC lk lkC lr lrC ls lsC lh lhC]; [| destruct lrC];
  destruct rC as [| rl rlC rk rkC rr rrC rs rsC rh rhC]; try destruct rlC;
  cost_simpl; mk_bounds.
  all: repeat (match goal with |- context [if ?b then _ else _] => cost_destruct b end; cost_simpl; mk_bounds).
  all: lia.
Qed.

Ltac bal_bounds :=
  repeat match goal with
  | |- context [@cost ?T ?m] =>
      lazymatch m with
      | extract (extract (bal_cost _ ?l ?lC) ?k ?kC) ?r ?rC =>
          let c := fresh "c" in let Hc := fresh "Hc" in
          pose proof (bal_time l lC k kC r rC) as Hc; unfold call_cost3 in Hc; rewrite call_cost2_eq in Hc;
          change (cost (bal_cost stepsCM l lC)) with 0%nat in Hc;
          change (cost (extract (bal_cost stepsCM l lC) k kC)) with 0%nat in Hc;
          cost_align Hc;
          set (c := @cost T m) in *; clearbody c
      | extract (bal_cost _ ?l ?lC) ?k ?kC => change (@cost T m) with 0%nat
      | bal_cost _ ?l ?lC => change (@cost T m) with 0%nat
      end
  end.
Ltac tbounds := mk_bounds; bal_bounds; mk_bounds.

Ltac name_costs H :=
  repeat match type of H with
  | context [@cost ?T ?m] => let c := fresh "ci" in set (c := @cost T m) in *; clearbody c
  end.

Fixpoint depth (t : tree) : nat :=
  match t with Leaf => 0 | Node l _ r _ _ => S (Nat.max (depth l) (depth r)) end.

Lemma insert_time x xC t tC : (call_cost2 (insert_cost stepsCM) x xC t tC <= depth t * 250 + 50)%nat.
Proof.
  rewrite call_cost2_eq. change (cost (insert_cost stepsCM x xC)) with 0%nat.
  induction tC as [| l lC IHl k kC r rC IHr s sC h hC].
  - unfold insert_cost. cost_simpl. tbounds. lia.
  - unfold insert_cost in *. cost_simpl. cbn in IHl, IHr. cost_align IHl. cost_align IHr. name_costs IHl. name_costs IHr. tbounds.
    repeat (match goal with |- context [if ?b then _ else _] => cost_destruct b end; cost_simpl; tbounds).
    all: cbn [depth]; try lia.
Qed.

Lemma remove_min_time l lC k kC r rC :
  (call_cost3 (remove_min_cost stepsCM) l lC k kC r rC <= depth l * 250 + 50)%nat.
Proof.
  revert k kC r rC.
  induction lC as [| ll llC IHl lk lkC lr lrC IHr s sC h hC]; intros k kC r rC.
  - unfold remove_min_cost. cost_simpl. tbounds. lia.
  - specialize (IHl lk lkC lr lrC). unfold call_cost3 in *.
    rewrite ?call_cost2_eq in *.
    unfold remove_min_cost in *.
    cost_simpl. cbn in IHl. cost_align IHl. name_costs IHl. tbounds. clear IHr.
    cost_destruct_witness (remove_min ll lk lr) as [m mC l' l'C] eqn:E. cost_simpl. tbounds. cbn [depth]. lia.
Qed.

Ltac rm_bounds :=
  repeat match goal with
  | |- context [@cost ?T ?m] =>
      lazymatch m with
      | extract (extract (remove_min_cost _ ?l ?lC) ?k ?kC) ?r ?rC =>
          let Hc := fresh "Hc" in
          pose proof (remove_min_time l lC k kC r rC) as Hc; unfold call_cost3 in Hc; rewrite call_cost2_eq in Hc;
          cost_align Hc; name_costs Hc
      end
  end.

Lemma merge_time l lC r rC :
  (call_cost2 (merge_cost stepsCM) l lC r rC <= depth r * 250 + 400)%nat.
Proof.
  rewrite call_cost2_eq. unfold merge_cost.
  destruct lC as [| ll llC lk lkC lr lrC ls lsC lh lhC];
  destruct rC as [| rl rlC rk rkC rr rrC rs rsC rh rhC];
  cost_simpl; tbounds; rm_bounds; try lia.
  cost_destruct_witness (remove_min rl rk rr) as [m mC r' r'C] eqn:E. cost_simpl. tbounds. cbn [depth]. lia.
Qed.

Lemma delete_time x xC t tC : (call_cost2 (delete_cost stepsCM) x xC t tC <= depth t * 260 + 500)%nat.
Proof.
  rewrite call_cost2_eq. change (cost (delete_cost stepsCM x xC)) with 0%nat.
  induction tC as [| l lC IHl k kC r rC IHr s sC h hC].
  - unfold delete_cost. cost_simpl. tbounds. lia.
  - unfold delete_cost in *. cost_simpl. cbn in IHl, IHr. cost_align IHl. cost_align IHr. name_costs IHl. name_costs IHr. tbounds.
    repeat (match goal with |- context [if ?b then _ else _] => cost_destruct b end; cost_simpl; tbounds).
    all: cbn [depth]; try lia.
    pose proof (merge_time l lC r rC) as Hm. rewrite call_cost2_eq in Hm. cost_align Hm. name_costs Hm. lia.
Qed.

Lemma count_lt_time q qC t tC : (call_cost2 (count_lt_cost stepsCM) q qC t tC <= depth t * 50 + 50)%nat.
Proof.
  rewrite call_cost2_eq. change (cost (count_lt_cost stepsCM q qC)) with 0%nat.
  induction tC as [| l lC IHl k kC r rC IHr s sC h hC].
  - unfold count_lt_cost. cost_simpl. lia.
  - unfold count_lt_cost in *. cost_simpl. cbn in IHl, IHr.
    pose proof (size_time l lC) as Hs. cost_align Hs. name_costs Hs.
    cost_destruct (k <? q); cost_simpl; cost_align IHl; cost_align IHr; name_costs IHl; name_costs IHr; cbn [depth]; lia.
Qed.

Fixpoint avl (t : tree) : Prop :=
  match t with
  | Leaf => True
  | Node l _ r _ h =>
      avl l /\ avl r /\ (depth l <= depth r + 2)%nat /\ (depth r <= depth l + 2)%nat /\
      φ h = Z.of_nat (S (Nat.max (depth l) (depth r)))
  end.

Lemma height_avl : forall t, avl t -> φ (height t) = Z.of_nat (depth t).
Proof. intros [| l k r s h] H; [reflexivity|]. simpl in H |- *. tauto. Qed.

Lemma hplus : forall t (c : int), avl t -> (depth t < 1000)%nat -> (φ c <= 2)%Z ->
  φ (height t + c) = (Z.of_nat (depth t) + φ c)%Z.
Proof.
  intros t c H Hd Hc. rewrite add_spec, height_avl by exact H. apply Z.mod_small.
  pose proof (to_Z_bounded c). rewrite wB_val. lia.
Qed.

Lemma mk_avl : forall l k r, avl l -> avl r ->
  (depth l <= depth r + 2)%nat -> (depth r <= depth l + 2)%nat ->
  (depth l < 1000)%nat -> (depth r < 1000)%nat -> avl (mk l k r).
Proof.
  intros l k r Hl Hr H1 H2 H3 H4. simpl. do 4 (split; [assumption|]).
  pose proof (height_avl l Hl). pose proof (height_avl r Hr).
  destruct (height l <? height r) eqn:E.
  - rewrite ltb_true in E. rewrite hplus by (auto; change (φ 1) with 1%Z; lia).
    change (φ 1) with 1%Z. lia.
  - rewrite ltb_false in E. rewrite hplus by (auto; change (φ 1) with 1%Z; lia).
    change (φ 1) with 1%Z. lia.
Qed.

Lemma depth_mk : forall l k r, depth (mk l k r) = S (Nat.max (depth l) (depth r)).
Proof. reflexivity. Qed.

Lemma cmp2 : forall a b, avl a -> avl b -> (depth a < 1000)%nat -> (depth b < 1000)%nat ->
  (height a + 2 <? height b) = Nat.ltb (depth a + 2) (depth b).
Proof.
  intros a b Ha Hb Da Db. destruct (Nat.ltb_spec (depth a + 2) (depth b)) as [E|E].
  - apply ltb_true. rewrite hplus by (auto; change (φ 2) with 2%Z; lia).
    rewrite height_avl by exact Hb. change (φ 2) with 2%Z. lia.
  - apply ltb_false. rewrite hplus by (auto; change (φ 2) with 2%Z; lia).
    rewrite height_avl by exact Hb. change (φ 2) with 2%Z. lia.
Qed.

Lemma cmple : forall a b, avl a -> avl b ->
  (height a <=? height b) = Nat.leb (depth a) (depth b).
Proof.
  intros a b Ha Hb. pose proof (height_avl a Ha). pose proof (height_avl b Hb).
  destruct (Nat.leb_spec (depth a) (depth b)) as [E|E].
  - apply leb_spec. lia.
  - apply Bool.not_true_iff_false. rewrite leb_spec. lia.
Qed.

Lemma bal_avl : forall l k r, avl l -> avl r ->
  (depth l <= depth r + 3)%nat -> (depth r <= depth l + 3)%nat ->
  (depth l < 999)%nat -> (depth r < 999)%nat ->
  avl (bal l k r) /\
  (Nat.max (depth l) (depth r) <= depth (bal l k r) <= S (Nat.max (depth l) (depth r)))%nat /\
  ((depth l <= depth r + 2)%nat -> (depth r <= depth l + 2)%nat ->
   depth (bal l k r) = S (Nat.max (depth l) (depth r))).
Proof.
  intros l k r Hl Hr H1 H2 H3 H4. unfold bal.
  rewrite (cmp2 r l Hr Hl) by lia. rewrite (cmp2 l r Hl Hr) by lia.
  destruct (Nat.ltb_spec (depth r + 2) (depth l)) as [E1|E1].
  - destruct l as [| ll lk lr ls lh]; [simpl in E1; lia|].
    simpl in Hl. destruct Hl as (Hll & Hlr & B1 & B2 & _).
    simpl depth in *.
    rewrite (cmple lr ll Hlr Hll).
    destruct (Nat.leb_spec (depth lr) (depth ll)) as [E2|E2].
    + assert (avl (mk lr k r)) by (apply mk_avl; auto; lia).
      split; [apply mk_avl; auto; rewrite ?depth_mk; lia|].
      rewrite ?depth_mk; simpl depth; lia.
    + destruct lr as [| lrl lrk lrr lrs lrh]; [simpl in E2; lia|].
      simpl in Hlr. destruct Hlr as (Hlrl & Hlrr & C1 & C2 & _).
      simpl depth in *.
      assert (avl (mk ll lk lrl)) by (apply mk_avl; auto; lia).
      assert (avl (mk lrr k r)) by (apply mk_avl; auto; lia).
      split; [apply mk_avl; auto; rewrite ?depth_mk; lia|].
      rewrite ?depth_mk; simpl depth; lia.
  - destruct (Nat.ltb_spec (depth l + 2) (depth r)) as [E3|E3].
    + destruct r as [| rl rk rr rs rh]; [simpl in E3; lia|].
      simpl in Hr. destruct Hr as (Hrl & Hrr & B1 & B2 & _).
      simpl depth in *.
      rewrite (cmple rl rr Hrl Hrr).
      destruct (Nat.leb_spec (depth rl) (depth rr)) as [E2|E2].
      * assert (avl (mk l k rl)) by (apply mk_avl; auto; lia).
        split; [apply mk_avl; auto; rewrite ?depth_mk; lia|].
        rewrite ?depth_mk; simpl depth; lia.
      * destruct rl as [| rll rlk rlr rls rlh]; [simpl in E2; lia|].
        simpl in Hrl. destruct Hrl as (Hrll & Hrlr & C1 & C2 & _).
        simpl depth in *.
        assert (avl (mk l k rll)) by (apply mk_avl; auto; lia).
        assert (avl (mk rlr rk rr)) by (apply mk_avl; auto; lia).
        split; [apply mk_avl; auto; rewrite ?depth_mk; lia|].
        rewrite ?depth_mk; simpl depth; lia.
    + split; [apply mk_avl; auto; lia|]. rewrite ?depth_mk; simpl depth; lia.
Qed.

Lemma insert_avl : forall x t, avl t -> (depth t < 900)%nat ->
  avl (insert x t) /\ (depth t <= depth (insert x t) <= S (depth t))%nat.
Proof.
  intros x t. induction t as [| l IHl k r IHr s h]; intros Ht Hd.
  - split; [apply mk_avl; simpl; auto; lia | simpl; lia].
  - simpl in Ht. destruct Ht as (Hl & Hr & B1 & B2 & Hh). simpl depth in Hd.
    simpl insert. destruct (x <? k).
    + destruct (IHl Hl ltac:(lia)) as [A D].
      destruct (bal_avl (insert x l) k r A Hr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (A' & D1 & D2).
      split; [exact A'|]. simpl depth.
      destruct (Nat.le_gt_cases (depth (insert x l)) (depth r + 2)); [rewrite D2 by lia|]; lia.
    + destruct (k <? x).
      * destruct (IHr Hr ltac:(lia)) as [A D].
        destruct (bal_avl l k (insert x r) Hl A ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (A' & D1 & D2).
        split; [exact A'|]. simpl depth.
        destruct (Nat.le_gt_cases (depth (insert x r)) (depth l + 2)); [rewrite D2 by lia|]; lia.
      * split; [simpl; auto | lia].
Qed.

Lemma remove_min_avl : forall l k r, avl l -> avl r ->
  (depth l <= depth r + 2)%nat -> (depth r <= depth l + 2)%nat ->
  (depth l < 900)%nat -> (depth r < 900)%nat ->
  avl (snd (remove_min l k r)) /\
  (Nat.max (depth l) (depth r) <= depth (snd (remove_min l k r)) <= S (Nat.max (depth l) (depth r)))%nat.
Proof.
  intros l. induction l as [| ll IH lk lr _ ls lh]; intros k r Hl Hr B1 B2 D1 D2.
  - simpl. split; [exact Hr|]. simpl in *. lia.
  - simpl in Hl. destruct Hl as (Hll & Hlr & C1 & C2 & _). simpl depth in *.
    destruct (IH lk lr Hll Hlr C1 C2 ltac:(lia) ltac:(lia)) as [A D].
    simpl remove_min. destruct (remove_min ll lk lr) as [m l'] eqn:E. cbn [snd] in A, D |- *.
    destruct (bal_avl l' k r A Hr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (A' & E1 & E2).
    split; [exact A'|].
    destruct (Nat.le_gt_cases (depth r) (depth l' + 2)); [rewrite E2 by lia|]; lia.
Qed.

Lemma merge_avl : forall l r, avl l -> avl r ->
  (depth l <= depth r + 2)%nat -> (depth r <= depth l + 2)%nat ->
  (depth l < 900)%nat -> (depth r < 900)%nat ->
  avl (merge l r) /\
  (Nat.max (depth l) (depth r) <= depth (merge l r) <= S (Nat.max (depth l) (depth r)))%nat.
Proof.
  intros l r Hl Hr B1 B2 D1 D2.
  destruct l as [| ll lk lr ls lh]; [split; [exact Hr | simpl; lia]|].
  destruct r as [| rl rk rr rs rh]; [split; [exact Hl | simpl; lia]|].
  pose proof Hr as Hr0. simpl in Hr. destruct Hr as (Hrl & Hrr & C1 & C2 & _).
  assert (DR : depth (Node rl rk rr rs rh) = S (Nat.max (depth rl) (depth rr))) by reflexivity.
  set (L := Node ll lk lr ls lh) in *.
  destruct (remove_min_avl rl rk rr Hrl Hrr C1 C2 ltac:(lia) ltac:(lia)) as [A D].
  change (merge L (Node rl rk rr rs rh)) with (let (m, r') := remove_min rl rk rr in bal L m r').
  destruct (remove_min rl rk rr) as [m r'] eqn:E. cbn [snd] in A, D.
  destruct (bal_avl L m r' Hl A ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (A' & E1 & E2).
  split; [exact A'|]. rewrite DR.
  destruct (Nat.le_gt_cases (depth L) (depth r' + 2)); [rewrite E2 by lia|]; lia.
Qed.

Lemma delete_avl : forall x t, avl t -> (depth t < 900)%nat ->
  avl (delete x t) /\ (depth t <= S (depth (delete x t)) /\ depth (delete x t) <= depth t)%nat.
Proof.
  intros x t. induction t as [| l IHl k r IHr s h]; intros Ht Hd.
  - split; [exact I | simpl; lia].
  - simpl in Ht. destruct Ht as (Hl & Hr & B1 & B2 & Hh). simpl depth in Hd.
    simpl delete. destruct (x <? k).
    + destruct (IHl Hl ltac:(lia)) as [A D].
      destruct (bal_avl (delete x l) k r A Hr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (A' & D1 & D2).
      split; [exact A'|]. simpl depth.
      destruct (Nat.le_gt_cases (depth r) (depth (delete x l) + 2)); [rewrite D2 by lia|]; lia.
    + destruct (k <? x).
      * destruct (IHr Hr ltac:(lia)) as [A D].
        destruct (bal_avl l k (delete x r) Hl A ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (A' & D1 & D2).
        split; [exact A'|]. simpl depth.
        destruct (Nat.le_gt_cases (depth l) (depth (delete x r) + 2)); [rewrite D2 by lia|]; lia.
      * destruct (merge_avl l r Hl Hr B1 B2 ltac:(lia) ltac:(lia)) as [A D].
        split; [exact A|]. simpl depth. lia.
Qed.

Definition cnt (t : tree) : nat := List.length (elements t).

Lemma cnt_node : forall l k r s h, cnt (Node l k r s h) = (cnt l + cnt r + 1)%nat.
Proof. intros. unfold cnt. simpl. rewrite length_app. simpl. lia. Qed.

Lemma avl_pow : forall t, avl t -> (2 ^ (depth t / 3) <= cnt t + 1)%nat.
Proof.
  induction t as [| l IHl k r IHr s h]; intros Ht; [simpl; lia|].
  simpl in Ht. destruct Ht as (Hl & Hr & B1 & B2 & _).
  specialize (IHl Hl). specialize (IHr Hr). rewrite cnt_node. simpl depth.
  set (d := S (Nat.max (depth l) (depth r))).
  destruct (Nat.lt_ge_cases d 3) as [Hd|Hd].
  - rewrite Nat.div_small by exact Hd. simpl. lia.
  - assert (Q : (d / 3 = S ((d - 3) / 3))%nat).
    { replace d with ((d - 3) + 1 * 3)%nat at 1 by lia. rewrite Nat.div_add by lia. lia. }
    rewrite Q, Nat.pow_succ_r'.
    assert (Ml : (2 ^ ((d - 3) / 3) <= 2 ^ (depth l / 3))%nat \/ (2 ^ ((d - 3) / 3) <= 2 ^ (depth r / 3))%nat).
    { destruct (Nat.le_ge_cases (depth l) (depth r)).
      - right. apply Nat.pow_le_mono_r; [lia|]. apply Nat.Div0.div_le_mono; lia.
      - left. apply Nat.pow_le_mono_r; [lia|]. apply Nat.Div0.div_le_mono; lia. }
    assert (Ml2 : (2 ^ ((d - 3) / 3) <= 2 ^ (depth l / 3))%nat /\ (2 ^ ((d - 3) / 3) <= 2 ^ (depth r / 3))%nat).
    { split; apply Nat.pow_le_mono_r; try lia; apply Nat.Div0.div_le_mono; lia. }
    lia.
Qed.

Lemma avl_depth_log : forall t, avl t -> (depth t <= 3 * Nat.log2 (cnt t + 1) + 2)%nat.
Proof.
  intros t Ht. pose proof (avl_pow t Ht) as P.
  assert (L : (depth t / 3 <= Nat.log2 (cnt t + 1))%nat).
  { apply Nat.log2_le_pow2; [lia | exact P]. }
  pose proof (Nat.div_mod (depth t) 3 ltac:(lia)). pose proof (Nat.mod_upper_bound (depth t) 3 ltac:(lia)).
  lia.
Qed.

Lemma bdec_time b (w : bool_cost stepsCM b) : (cost (bdec_cost stepsCM b w) <= 2)%nat.
Proof. destruct w; cbn; lia. Qed.

Ltac op_bounds :=
  repeat match goal with
  | |- context [@cost ?T ?m] =>
      lazymatch m with
      | extract (extract (extract (set_cost _ _ _) _ _) _ _) _ _ => change (@cost T m) with 1%nat
      | extract (extract (set_cost _ _ _) _ _) _ _ => change (@cost T m) with 0%nat
      | extract (set_cost _ _ _) _ _ => change (@cost T m) with 0%nat
      | set_cost _ _ _ => change (@cost T m) with 0%nat
      | insert_cost _ _ _ => change (@cost T m) with 0%nat
      | delete_cost _ _ _ => change (@cost T m) with 0%nat
      | count_lt_cost _ _ _ => change (@cost T m) with 0%nat
      | extract (insert_cost _ ?x ?xC) ?t ?tC =>
          let Hc := fresh "Hc" in
          pose proof (insert_time x xC t tC) as Hc; rewrite call_cost2_eq in Hc;
          change (cost (insert_cost stepsCM x xC)) with 0%nat in Hc;
          cost_align Hc; name_costs Hc
      | extract (delete_cost _ ?x ?xC) ?t ?tC =>
          let Hc := fresh "Hc" in
          pose proof (delete_time x xC t tC) as Hc; rewrite call_cost2_eq in Hc;
          change (cost (delete_cost stepsCM x xC)) with 0%nat in Hc;
          cost_align Hc; name_costs Hc
      | extract (count_lt_cost _ ?x ?xC) ?t ?tC =>
          let Hc := fresh "Hc" in
          pose proof (count_lt_time x xC t tC) as Hc; rewrite call_cost2_eq in Hc;
          change (cost (count_lt_cost stepsCM x xC)) with 0%nat in Hc;
          cost_align Hc; name_costs Hc
      end
  end.

Lemma init_time n1 n1C (N D : nat) :
  φ n1 = Z.of_nat (N + 1) -> (D < 899)%nat ->
  (forall T, avl T -> (cnt T <= N)%nat -> (depth T <= D)%nat) ->
  forall k kC keys keysC T TC H HC,
  (1 <= φ k)%Z -> avl T -> ok T -> sorted (elements T) -> (Z.of_nat (cnt T) + 1 <= φ k)%Z ->
  (cost (extract (extract (extract (extract (init_loop_cost stepsCM n1 n1C) k kC) keys keysC) T TC) H HC)
    <= Z.to_nat (gap n1 k) * (D * 260 + 400) + 10)%nat.
Proof.
  intros Hn1 HD HDT. unfold init_loop_cost. cbn.
  match goal with |- forall k kC keys keysC T TC H HC, _ -> _ -> _ -> _ -> _ -> (@cost ?Ty (?G n1 n1C k kC keys keysC T TC H HC) <= _)%nat =>
    enough (HG : forall m k kC keys keysC T TC H HC, (Z.to_nat (gap n1 k) <= m)%nat ->
       (1 <= φ k)%Z -> avl T -> ok T -> sorted (elements T) -> (Z.of_nat (cnt T) + 1 <= φ k)%Z ->
       (@cost Ty (G n1 n1C k kC keys keysC T TC H HC) <= m * (D * 260 + 400) + 10)%nat)
      by (intros; apply HG; auto) end.
  induction m as [|m IH]; intros k kC keys keysC T TC [g] HC Hm Hk1 HA HO HS HC1;
    cost_simpl;
    pose proof (bdec_time (k <? n1) (bool_w (k <? n1))) as HB;
    unfold bool_w in HB;
    cost_destruct_witness (bdec (k <? n1)) as [e ew | e ew]; cost_peel.
  - exfalso. pose proof (proj1 (Uint63.ltb_spec _ _) e). unfold gap in Hm. lia.
  - lia.
  - op_bounds.
    pose proof (proj1 (Uint63.ltb_spec _ _) e) as Hlt.
    assert (Hk' : φ (k + 1) = (φ k + 1)%Z) by (rewrite add_spec; change (φ 1) with 1%Z; apply Z.mod_small; rewrite wB_val; lia).
    assert (HcT : (cnt T <= N)%nat) by lia.
    pose proof (HDT T HA HcT) as HdT.
    assert (Hb : (nel T + 1 < wB)%Z) by (unfold nel; fold (cnt T); rewrite wB_val; lia).
    destruct (insert_spec (2305825417027649536 + k) T HO HS Hb) as [HO' HE'].
    destruct (insert_avl (2305825417027649536 + k) T HA ltac:(lia)) as [HA' _].
    assert (HcT' : (cnt (insert (2305825417027649536 + k) T) <= S (cnt T))%nat)
      by (unfold cnt; rewrite HE'; apply ins_length).
    match goal with |- context [@cost ?Ty (?G' n1 n1C ?k' ?w1 ?ks ?w2 ?T' ?w3 ?h ?e)] =>
      pose proof (IH k' w1 ks w2 T' w3 h e : _ -> _ -> _ -> _ -> _ -> _ -> (@cost Ty (G' n1 n1C k' w1 ks w2 T' w3 h e) <= _)%nat) as HI end.
    specialize (HI ltac:(unfold gap in *; lia) ltac:(lia) HA' HO' ltac:(rewrite HE'; apply ins_sorted; exact HS) ltac:(lia)).
    cost_align HI. name_costs HI.
    lia.
  - lia.
Qed.


Lemma cnt_inv : forall n t p xt j keys T out, Inv n t p xt j keys T out -> cnt T = N.to_nat n.
Proof.
  intros n t p xt j keys T out (_ & _ & _ & _ & HP & _).
  unfold cnt. pose proof (Permutation.Permutation_length HP) as L.
  pose proof (length_map to_Z (elements T)). match type of L with _ = Datatypes.length (map ?f ?l) => pose proof (length_map f l) end. pose proof (teams_length n). lia.
Qed.

Lemma ev_time (n : N) (t p : list N) (xt : event_array) :
  (1 <= n <= 10 ^ 5)%N ->
  (1 <= len t <= 10 ^ 5)%N ->
  len p = len t ->
  Forall (fun team => (1 <= team <= n)%N) t ->
  Forall (fun penalty => (1 <= penalty <= 1000)%N) p -> (φ (PArray.length xt) = Z.of_nat (List.length t))%Z ->
  (forall i : int, (φ i < Z.of_nat (List.length t))%Z ->
    φ (fst xt.[i]) = Z.of_N (nth (Z.to_nat (φ i)) t 0%N)) ->
  (forall i : int, (φ i < Z.of_nat (List.length p))%Z ->
    φ (snd xt.[i]) = Z.of_N (nth (Z.to_nat (φ i)) p 0%N)) ->
  forall xtC mC (D : nat), (D < 899)%nat ->
  (forall T, avl T -> (cnt T <= N.to_nat n)%nat -> (depth T <= D)%nat) ->
  forall j jC keys keysC T TC out outC H HC,
  (φ j <= φ (PArray.length xt))%Z -> Inv n t p xt j keys T out -> avl T ->
  (cost (extract (extract (extract (extract (extract (extract
     (ev_loop_cost stepsCM xt xtC) (PArray.length xt) mC) j jC) keys keysC) T TC) out outC) H HC)
    <= Z.to_nat (gap (PArray.length xt) j) * (D * 600 + 700) + 10)%nat.
Proof.
  intros TeamCount EventCount EqualLengths TeamBounds PenaltyBounds Lt Ht Hp xtC mC D HD HDT. unfold ev_loop_cost. cbn.
  match goal with |- forall j jC keys keysC T TC out outC H HC, _ -> _ -> _ -> (@cost ?Ty (?G xt xtC ?m mC j jC keys keysC T TC out outC H HC) <= _)%nat =>
    enough (HG : forall z j jC keys keysC T TC out outC H HC, (Z.to_nat (gap m j) <= z)%nat ->
       (φ j <= φ m)%Z -> Inv n t p xt j keys T out -> avl T ->
       (@cost Ty (G xt xtC m mC j jC keys keysC T TC out outC H HC) <= z * (D * 600 + 700) + 10)%nat)
      by (intros; apply HG; auto) end.
  induction z as [|z IH]; intros j jC keys keysC T TC out outC [g] HC Hz Hjm HI HA;
    cost_simpl;
    match goal with |- context [bdec ?b] =>
      pose proof (bdec_time b (bool_w b)) as HB; unfold bool_w in HB;
      cost_destruct_witness (bdec b) as [e ew | e ew] end; cost_peel.
  - exfalso. pose proof (proj1 (Uint63.ltb_spec _ _) e). unfold gap in Hz. lia.
  - lia.
  - op_bounds.
    pose proof (proj1 (Uint63.ltb_spec _ _) e) as Hlt.
    pose proof (event_length_bound xt) as Bx.
    assert (Hj' : φ (j + 1) = (φ j + 1)%Z) by (rewrite add_spec; change (φ 1) with 1%Z; apply Z.mod_small; rewrite wB_val; lia).
    pose proof (cnt_inv _ _ _ _ _ _ _ _ HI) as Hcn.
    pose proof (HDT T HA ltac:(lia)) as HdT.
    pose proof (step_inv n t p TeamCount EventCount EqualLengths TeamBounds PenaltyBounds xt Lt Ht Hp j keys T out Hlt HI) as HI'.
    destruct (delete_avl (keys.[(fst xt.[j])]) T HA ltac:(lia)) as (HA1 & _ & HD1).
    destruct (insert_avl (keys.[(fst xt.[j])] - KD + (snd xt.[j]) * KE) _ HA1 ltac:(lia)) as (HA2 & _).
    pose proof (cnt_inv _ _ _ _ _ _ _ _ HI') as Hcn'.
    pose proof (HDT _ HA2 ltac:(lia)) as HdT'.
    match goal with |- context [@cost ?Ty (?G' xt xtC ?m' mC ?k' ?w1 ?ks ?w2 ?T' ?w3 ?o ?w4 ?h ?e)] =>
      pose proof (IH k' w1 ks w2 T' w3 o w4 h e : _ -> _ -> _ -> _ -> (@cost Ty (G' xt xtC m' mC k' w1 ks w2 T' w3 o w4 h e) <= _)%nat) as HIH end.
    specialize (HIH ltac:(unfold gap in *; lia) ltac:(lia) HI' HA2).
    cost_align HIH. name_costs HIH.
    match type of Hc0 with context [depth ?X] => assert (E0 : (depth X <= D)%nat) by (eapply Nat.le_trans; [exact HD1 | exact HdT]) end.
    match type of Hc1 with context [depth ?X] => assert (E1 : (depth X <= D)%nat) by exact HdT' end.
    clear -HIH E0 E1 Hc Hc0 Hc1 HB HdT.
    set (eventC := array_element xtC j) in *. clearbody eventC.
    set (event := @PArray.get (uint * uint) xt j) in *.
    change (prod_cost stepsCM uint (int_cost stepsCM) uint (int_cost stepsCM) event) in eventC.
    clearbody event. destruct eventC.
    cbn [fst_cost snd_cost extract projT1 projT2 fst snd cost] in *.
    unfold fst_cost, snd_cost; cbn [extract pure step bind m_case]; cost_simpl.
    lia.
  - lia.
Qed.

Lemma log_small : forall a, (Z.of_nat a <= 100001)%Z -> (Nat.log2 a <= 16)%nat.
Proof.
  intros a H. transitivity (Nat.log2 100001).
  - apply Nat.log2_le_mono. apply Nat2Z.inj_le. exact H.
  - vm_compute. lia.
Qed.

Lemma init_loop_avl : forall (N : nat) (n1 : int), φ n1 = Z.of_nat (N + 1) -> (Z.of_nat N <= 100000)%Z ->
  forall z (k : int) (keys : array int) (T : tree) (H : Acc (Zwf 0) (gap n1 k)),
  gap n1 k = z -> (1 <= φ k)%Z -> avl T -> ok T -> sorted (elements T) ->
  (Z.of_nat (cnt T) + 1 <= φ k)%Z ->
  avl (snd (init_loop n1 k keys T H)).
Proof.
  intros N n1 Hn1 HN z. induction z as [z IH] using (well_founded_ind (Zwf_well_founded 0)).
  intros k keys T H Hz Hk HA HO HS HC.
  rewrite init_loop_eq.
  destruct (bdec (k <? n1)) as [Hlt | Hge].
  - pose proof Hlt as Hlt'. rewrite ltb_true in Hlt'.
    assert (Hk1 : φ (k + 1) = (φ k + 1)%Z)
      by (rewrite add_spec; change (φ 1) with 1%Z; apply Z.mod_small; rewrite wB_val; lia).
    assert (Hb : (nel T + 1 < wB)%Z) by (unfold nel; fold (cnt T); rewrite wB_val; lia).
    destruct (insert_spec (K0 + k) T HO HS Hb) as [HO' HE'].
    pose proof (avl_depth_log T HA) as Hd.
    assert (Hl : (Nat.log2 (cnt T + 1) <= 16)%nat) by (apply log_small; lia).
    destruct (insert_avl (K0 + k) T HA ltac:(lia)) as [HA' _].
    assert (HcT' : (cnt (insert (K0 + k) T) <= S (cnt T))%nat)
      by (unfold cnt; rewrite HE'; apply ins_length).
    cbv zeta. eapply IH; [ | reflexivity | lia | exact HA' | exact HO' | | lia ].
    + rewrite <- Hz. apply dec_step. exact Hlt.
    + rewrite HE'. apply ins_sorted. exact HS.
  - exact HA.
Qed.

Lemma init_facts : forall (n : N) (t p : list N) (xn : uint) (xt : event_array),
  (1 <= n <= 10 ^ 5)%N ->
  (1 <= len t <= 10 ^ 5)%N ->
  len p = len t ->
  Forall (fun team => (1 <= team <= n)%N) t ->
  Forall (fun penalty => (1 <= penalty <= 1000)%N) p -> repr xn n -> (φ (PArray.length xt) = Z.of_nat (List.length t))%Z ->
  Inv n t p xt 0 (fst (init_loop (xn + 1) 1 (PArray.make (xn + 1) 0) Leaf (Zwf_well_founded 0 (gap (xn + 1) 1))))
    (snd (init_loop (xn + 1) 1 (PArray.make (xn + 1) 0) Leaf (Zwf_well_founded 0 (gap (xn + 1) 1))))
    (PArray.make (PArray.length xt) 0) /\
  avl (snd (init_loop (xn + 1) 1 (PArray.make (xn + 1) 0) Leaf (Zwf_well_founded 0 (gap (xn + 1) 1)))).
Proof.
  intros n t p xn xt TeamCount EventCount EqualLengths TeamBounds PenaltyBounds Hn Lt.
  destruct (vi_facts n t p TeamCount EventCount EqualLengths TeamBounds PenaltyBounds) as (Hnb & Hm & Hpl & _).
  assert (Hxn : (φ xn) = Z.of_N n).
  { unfold repr, repr_uint in Hn. pose proof (to_Z_bounded xn). lia. }
  assert (Hn1 : (φ (xn + 1)) = (Z.of_N n + 1)%Z)
    by (rewrite add_spec, Hxn; change (φ 1) with 1%Z; apply Z.mod_small; rewrite wB_val; lia).
  set (n1 := xn + 1) in *.
  assert (Hmk : (φ (PArray.length (PArray.make n1 0))) = (φ n1)).
  { rewrite alength_make.
    replace (n1 <=? PArray.max_length) with true; [reflexivity|].
    symmetry. apply leb_spec. rewrite max_length_val. lia. }
  split.
  2:{ eapply (init_loop_avl (N.to_nat n)); [lia | lia | reflexivity | change (φ 1) with 1%Z; lia | exact I | exact I | exact I | change (φ 1) with 1%Z; simpl; lia]. }
  destruct (init_loop_spec (Z.of_N n) n1 Hn1 ltac:(lia) _ 1 (PArray.make n1 0) Leaf
              (Zwf_well_founded 0 (gap n1 1)) eq_refl
              ltac:(change (φ 1) with 1%Z; lia) Hmk
              ltac:(intros i Hi; change (φ 1) with 1%Z in Hi; lia) I I
              ltac:(change (φ 1) with 1%Z; apply Permutation.perm_nil))
    as (Hkl & Hk & Hok & Hs & Hperm).
  set (m := PArray.length xt).
  assert (HmL : PArray.length (PArray.make m 0) = m).
  { rewrite alength_make.
    replace (m <=? PArray.max_length) with true; [reflexivity|].
    symmetry. apply leb_spec. rewrite max_length_val. exact (event_length_bound xt). }
  unfold Inv. change (φ 0) with 0%Z. cbn [Z.to_nat].
  split; [rewrite Hkl; exact Hn1|].
  split.
  { intros i Hi. rewrite Hk by exact Hi. rewrite keyf_0.
    change (φ K0) with 2305825417027649536%Z. lia. }
  split; [exact Hok|]. split; [exact Hs|].
  split.
  { replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) in Hperm by lia.
    eapply Permutation.perm_trans; [exact Hperm|]. unfold teams. rewrite map_map.
    apply Permutation.Permutation_refl'. apply map_ext. intros i. rewrite keyf_0.
    change (φ K0) with 2305825417027649536%Z. lia. }
  split; [exact HmL|].
  intros i Hi. pose proof (to_Z_bounded i). lia.
Qed.

Ltac layer_zero :=
  repeat match goal with
  | |- context [@cost ?T ?m] =>
      lazymatch m with
      | make_cost _ _ _ => change (@cost T m) with 0%nat
      | extract (make_cost _ _ _) _ _ => change (@cost T m) with 0%nat
      | init_loop_cost _ _ _ => change (@cost T m) with 0%nat
      | extract (init_loop_cost _ _ _) _ _ => change (@cost T m) with 0%nat
      | extract (extract (init_loop_cost _ _ _) _ _) _ _ => change (@cost T m) with 0%nat
      | extract (extract (extract (init_loop_cost _ _ _) _ _) _ _) _ _ => change (@cost T m) with 0%nat
      | ev_loop_cost _ _ _ => change (@cost T m) with 0%nat
      | extract (ev_loop_cost _ _ _) _ _ => change (@cost T m) with 0%nat
      | extract (extract (ev_loop_cost _ _ _) _ _) _ _ => change (@cost T m) with 0%nat
      | extract (extract (extract (ev_loop_cost _ _ _) _ _) _ _) _ _ => change (@cost T m) with 0%nat
      | extract (extract (extract (extract (ev_loop_cost _ _ _) _ _) _ _) _ _) _ _ => change (@cost T m) with 0%nat
      | extract (extract (extract (extract (extract (ev_loop_cost _ _ _) _ _) _ _) _ _) _ _) _ _ => change (@cost T m) with 0%nat
      | extract (extract (extract (extract (extract (extract (ev_loop_cost _ _ _) _ _) _ _) _ _) _ _) _ _) _ _ => change (@cost T m) with 0%nat
      | gcpc_impl_cost _ _ _ => change (@cost T m) with 0%nat
      | extract (gcpc_impl_cost _ _ _) _ _ => change (@cost T m) with 0%nat
      end
  end.

Theorem gcpc_time : exists c1 c2 : nat,
  forall (n : N) (events : list (N * N)) (xn : uint) (xt : array (uint * uint)),
  valid_input n events -> repr xn n -> repr xt events ->
  gcpc_time_spec c1 c2 (Cost.size xn) (Cost.size xt) (cost2 gcpc_cost xn xt).
Proof.
  exists 4000%nat, 300%nat.
  intros n events xn xt Hv Hn Hr. unfold gcpc_time_spec.
  destruct Hv as [TeamCount Count Entries].
  set (t := map fst events) in *. set (p := map snd events) in *.
  assert (EventCount : (1 <= len t <= 10 ^ 5)%N) by (unfold len, t; now rewrite length_map).
  assert (EqualLengths : len p = len t) by (unfold len, p, t; now rewrite !length_map).
  assert (TeamBounds : Forall (fun team => (1 <= team <= n)%N) t).
  { unfold t. rewrite Forall_map. eapply Forall_impl; [|exact Entries]. intros [team penalty] H. exact (proj1 H). }
  assert (PenaltyBounds : Forall (fun penalty => (1 <= penalty <= 1000)%N) p).
  { unfold p. rewrite Forall_map. eapply Forall_impl; [|exact Entries]. intros [team penalty] H. exact (proj2 H). }
  assert (Lt : φ (PArray.length xt) = Z.of_nat (List.length t))
    by (unfold t; rewrite length_map; symmetry; exact (proj1 Hr)).
  pose proof (event_field xt events fst fst Hr (fun _ _ R => proj1 R)) as Ht.
  pose proof (event_field xt events snd snd Hr (fun _ _ R => proj2 R)) as Hp.
  fold t in Ht. fold p in Hp.
  match goal with |- (_ <= ?R)%nat => remember R as RHS eqn:ER end.
  unfold cost2. rewrite call_cost2_eq. unfold gcpc_cost. cost_simpl. layer_zero. unfold gcpc_impl_cost. cost_simpl. layer_zero.
  destruct (vi_facts n t p TeamCount EventCount EqualLengths TeamBounds PenaltyBounds) as (Hnb & Hm & Hpl & _).
  assert (Hxn : (φ xn) = Z.of_N n).
  { unfold repr, repr_uint in Hn. pose proof (to_Z_bounded xn). lia. }
  assert (Hn1 : (φ (xn + 1)) = Z.of_nat (N.to_nat n + 1))
    by (rewrite add_spec, Hxn; change (φ 1) with 1%Z; rewrite Z.mod_small; [|rewrite wB_val]; lia).

  set (N0 := N.to_nat n) in *.
  set (D := (3 * Nat.log2 (N0 + 1) + 2)%nat).
  assert (HL : (Nat.log2 (N0 + 1) <= 16)%nat) by (apply log_small; lia).
  assert (HD : (D < 899)%nat) by (unfold D; lia).
  assert (HDT : forall T, avl T -> (cnt T <= N0)%nat -> (depth T <= D)%nat).
  { intros T HA HC. pose proof (avl_depth_log T HA). unfold D.
    pose proof (Nat.log2_le_mono (cnt T + 1) (N0 + 1) ltac:(lia)). lia. }
  destruct (init_facts n t p xn xt TeamCount EventCount EqualLengths TeamBounds PenaltyBounds Hn Lt) as [IF1 IF2].
  match goal with |- context [@cost ?Ty (extract (extract (extract (extract (init_loop_cost _ ?n1 ?n1C) ?k ?kC) ?ks ?ksC) ?T ?TC) ?H ?HC)] =>
    pose proof (init_time n1 n1C N0 D Hn1 HD HDT k kC ks ksC T TC H HC ltac:(change (φ 1) with 1%Z; lia) I I I ltac:(change (φ 1) with 1%Z; simpl; lia)) as HI0
  end.
  cost_align HI0. name_costs HI0.
  match goal with |- context [init_loop ?a ?b ?c ?d ?e] =>
    cost_destruct_witness (init_loop a b c d e) as [keys keysC T TC] eqn:E end.
  cost_simpl. layer_zero. cbn [fst snd] in IF1, IF2.
  match goal with |- context [@cost ?Ty (extract (extract (extract (extract (extract (extract
       (ev_loop_cost _ _ ?xtC) _ ?mC) ?j ?jC) ?ks ?ksC) ?T ?TC) ?o ?oC) ?H ?HC)] =>
    pose proof (ev_time n t p xt TeamCount EventCount EqualLengths TeamBounds PenaltyBounds Lt Ht Hp xtC mC D HD HDT j jC ks ksC T TC o oC H HC
                  ltac:(change (φ 0) with 0%Z; pose proof (to_Z_bounded (PArray.length xt)); lia) IF1 IF2) as HE0
  end.
  cost_align HE0. name_costs HE0.
  repeat match goal with
  | |- context [@cost ?Ty (extract (extract (make_cost ?A ?AC ?sz) ?len ?lenC) ?v ?vC)] =>
      let X := constr:(extract (extract (make_cost A AC sz) len lenC) v vC) in
      let Hmake := fresh "Hmake" in
      cost_bound X using cost_array_make_saturated_le as Hmake
  end.
  assert (G1 : Z.to_nat (gap (xn + 1) 1) = N0) by (unfold gap; rewrite Hn1; change (φ 1) with 1%Z; lia).
  assert (S1 : Cost.size xn = N0) by (unfold Cost.size, size_uint; rewrite Hxn; lia).
  set (M := Cost.size xt) in *.
  assert (G2 : Z.to_nat (gap (PArray.length xt) 0) = M) by (unfold gap; change (φ 0) with 0%Z; rewrite Z.sub_0_r; reflexivity).
  rewrite G1 in HI0. setoid_rewrite G2 in HE0.
  rewrite S1 in ER.
  pose proof (Nat.log2_succ_le N0) as HLs.
  set (L := Nat.log2 N0) in *.
  assert (HDL : (D <= 3 * L + 5)%nat) by (unfold D; rewrite Nat.add_1_r; lia).
  change (charge <= 1 + Z.to_nat (φ (xn + 1)))%nat in Hmake.
  rewrite Hn1, Nat2Z.id in Hmake.
  change (charge0 <= 1 + M)%nat in Hmake0.
  clearbody D. subst RHS.
  assert (A1 : (N0 * (D * 260 + 400) <= N0 * (L * 1800 + 3700))%nat) by (apply Nat.mul_le_mono_l; lia).
  assert (A2 : (M * (D * 600 + 700) <= M * (L * 1800 + 3700))%nat) by (apply Nat.mul_le_mono_l; lia).
  assert (A3 : (N0 * (L * 1800 + 3700) + M * (L * 1800 + 3700) + N0 + M <= 4000 * ((N0 + M + 1) * (L + 1)))%nat) by nia.
  clear -HI0 HE0 A1 A2 A3 Hmake Hmake0. lia.
Qed.

Print Assumptions gcpc_time.
