(** * General lemmas: permutation (anonymity), D4/translation invariance,
    independence of far clusters, at most one cell per round. *)
From Stdlib Require Import ZArith List Bool Lia Permutation.
Import ListNotations.
Require Import Model Exec.
Open Scope Z_scope.

(** ** The group D4 *)

Definition sym_comp (g h : sym) : sym :=
  match g, h with
  | Sym f1 r1, Sym f2 r2 =>
      Sym (xorb f1 f2) (Nat.modulo (r1 + (if f1 then 4 - Nat.modulo r2 4 else r2)) 4)
  end.

Definition sym_inv (g : sym) : sym :=
  match g with
  | Sym true r => Sym true r
  | Sym false r => Sym false (Nat.modulo (4 - Nat.modulo r 4) 4)
  end.

Ltac d4_cases H := simpl in H; repeat destruct H as [<-|H]; try contradiction.
Ltac d4s := simpl; unfold rot90; simpl.

Lemma sym_comp_spec g h v : In g D4 -> In h D4 ->
  sym_apply (sym_comp g h) v = sym_apply g (sym_apply h v).
Proof.
  intros Hg Hh. destruct v as [x y].
  d4_cases Hg; d4_cases Hh; d4s; f_equal; lia.
Qed.

Lemma sym_comp_D4 g h : In g D4 -> In h D4 -> In (sym_comp g h) D4.
Proof. intros Hg Hh. d4_cases Hg; d4_cases Hh; simpl; tauto. Qed.

Lemma sym_inv_D4 g : In g D4 -> In (sym_inv g) D4.
Proof. intros Hg. d4_cases Hg; simpl; tauto. Qed.

Lemma sym_inv_l g v : In g D4 -> sym_apply (sym_inv g) (sym_apply g v) = v.
Proof. intros Hg. destruct v as [x y]. d4_cases Hg; d4s; f_equal; lia. Qed.

Lemma sym_inv_r g v : In g D4 -> sym_apply g (sym_apply (sym_inv g) v) = v.
Proof. intros Hg. destruct v as [x y]. d4_cases Hg; d4s; f_equal; lia. Qed.

Lemma sym_linear g u v : In g D4 ->
  sym_apply g (vadd u v) = vadd (sym_apply g u) (sym_apply g v).
Proof.
  intros Hg. destruct u as [x y], v as [x' y']. unfold vadd.
  d4_cases Hg; d4s; f_equal; lia.
Qed.

Lemma sym_idle g : In g D4 -> sym_apply g idle = idle.
Proof. intros Hg. d4_cases Hg; reflexivity. Qed.

Definition dist (p q : loc) : Z := Z.abs (fst p - fst q) + Z.abs (snd p - snd q).

Lemma sym_dist g p q : In g D4 -> dist (sym_apply g p) (sym_apply g q) = dist p q.
Proof.
  intros Hg. destruct p as [x y], q as [x' y']. unfold dist.
  d4_cases Hg; d4s; lia.
Qed.

(** ** Isometries of the grid: [x |-> g x + t] *)

Definition isoP (g : sym) (t : loc) (p : loc) : loc := vadd (sym_apply g p) t.
Definition isoR (g : sym) (t : loc) (rb : robot) : robot := (isoP g t (fst rb), snd rb).
Definition isoC (g : sym) (t : loc) (c : config) : config := map (isoR g t) c.

Definition inv_t (g : sym) (t : loc) : loc :=
  (- fst (sym_apply (sym_inv g) t), - snd (sym_apply (sym_inv g) t)).

Lemma sym_neg g v : In g D4 ->
  sym_apply g (- fst v, - snd v) = (- fst (sym_apply g v), - snd (sym_apply g v)).
Proof. intros Hg. destruct v as [x y]. d4_cases Hg; d4s; f_equal; lia. Qed.

Lemma isoP_inv_l g t p : In g D4 -> isoP (sym_inv g) (inv_t g t) (isoP g t p) = p.
Proof.
  intros Hg. unfold isoP, inv_t. rewrite sym_linear by (apply sym_inv_D4; auto).
  rewrite sym_inv_l by auto. destruct p, (sym_apply (sym_inv g) t). unfold vadd; simpl; f_equal; lia.
Qed.

Lemma isoP_inv_r g t p : In g D4 -> isoP g t (isoP (sym_inv g) (inv_t g t) p) = p.
Proof.
  intros Hg. unfold isoP, inv_t. rewrite sym_linear by auto.
  rewrite sym_inv_r, sym_neg, sym_inv_r by auto.
  destruct p, t. unfold vadd; simpl; f_equal; lia.
Qed.

Lemma isoC_inv_l g t c : In g D4 -> isoC (sym_inv g) (inv_t g t) (isoC g t c) = c.
Proof.
  intros Hg. unfold isoC. rewrite map_map. erewrite map_ext_in; [apply map_id|].
  intros [p col] _. unfold isoR; simpl. rewrite isoP_inv_l; auto.
Qed.

Lemma isoC_inv_r g t c : In g D4 -> isoC g t (isoC (sym_inv g) (inv_t g t) c) = c.
Proof.
  intros Hg. unfold isoC. rewrite map_map. erewrite map_ext_in; [apply map_id|].
  intros [p col] _. unfold isoR; simpl. rewrite isoP_inv_r; auto.
Qed.

Lemma isoP_inj g t p q : In g D4 -> isoP g t p = isoP g t q -> p = q.
Proof.
  intros Hg H. rewrite <- (isoP_inv_l g t p), <- (isoP_inv_l g t q); auto. congruence.
Qed.

Lemma isoP_vadd g t p u : In g D4 -> isoP g t (vadd p u) = vadd (isoP g t p) (sym_apply g u).
Proof.
  intros Hg. unfold isoP. rewrite sym_linear by auto.
  destruct (sym_apply g p), (sym_apply g u), t. unfold vadd; simpl; f_equal; lia.
Qed.

Lemma isoP_dist g t p q : In g D4 -> dist (isoP g t p) (isoP g t q) = dist p q.
Proof.
  intros Hg. rewrite <- (sym_dist g p q) by auto. unfold isoP, dist, vadd.
  destruct (sym_apply g p), (sym_apply g q), t; simpl. lia.
Qed.

Lemma in_isoC g t c q col : In g D4 ->
  In (isoP g t q, col) (isoC g t c) <-> In (q, col) c.
Proof.
  intros Hg. unfold isoC. rewrite in_map_iff. split.
  - intros [[p d] [Heq Hin]]. unfold isoR in Heq.
    pose proof (f_equal fst Heq) as E1; pose proof (f_equal snd Heq) as E2; cbn [fst snd] in E1, E2.
    apply isoP_inj in E1; auto. subst; auto.
  - intros H. exists (q, col). split; auto.
Qed.

Lemma holds_iso g t c q o : In g D4 -> holds (isoC g t c) (isoP g t q) o <-> holds c q o.
Proof.
  intros Hg. destruct o as [col|]; simpl.
  - apply in_isoC; auto.
  - split; intros H col Hin; apply (H col).
    + apply in_isoC; auto.
    + apply in_isoC in Hin; auto.
Qed.

Lemma Forall2_map_both {X Y} (P : X -> X -> Prop) (Q : Y -> Y -> Prop) (f : X -> Y) l l' :
  (forall x y, P x y -> Q (f x) (f y)) -> Forall2 P l l' -> Forall2 Q (map f l) (map f l').
Proof. intros H HF; induction HF; simpl; constructor; auto. Qed.

Section Rules.
Variable rules : list rule.
Hypothesis Hne : forall r, In r rules -> r_moves r <> [].
Hypothesis Hunit : forall r m, In r rules -> In m (r_moves r) -> dist m idle <= 1.

Lemma applies_iso g t r h c p col : In g D4 ->
  applies rules r h c p col -> applies rules r (sym_comp g h) (isoC g t c) (isoP g t p) col.
Proof.
  intros Hg (Hr & Hh & Hc & H1 & H2 & H3 & H4).
  repeat split; auto using sym_comp_D4;
  rewrite sym_comp_spec, <- isoP_vadd, holds_iso; auto.
Qed.

Lemma applies_iso_rev g t r h c p col : In g D4 ->
  applies rules r h (isoC g t c) (isoP g t p) col ->
  applies rules r (sym_comp (sym_inv g) h) c p col.
Proof.
  intros Hg Hap.
  pose proof (applies_iso (sym_inv g) (inv_t g t) r h _ _ col (sym_inv_D4 g Hg) Hap) as H.
  rewrite isoC_inv_l, isoP_inv_l in H; auto.
Qed.

Lemma allowed_iso g t c p col m col' : In g D4 ->
  allowed rules c p col m col' ->
  allowed rules (isoC g t c) (isoP g t p) col (sym_apply g m) col'.
Proof.
  intros Hg [[r [h [Hap [[m0 [Hm0 ->]] ->]]]] | [Hno [-> ->]]].
  - left. exists r, (sym_comp g h). split. apply applies_iso; auto.
    split; auto. exists m0. split; auto. rewrite sym_comp_spec; auto. destruct Hap as (_&?&_); auto.
  - right. split; [|split; auto using sym_idle].
    intros r h Hap. apply applies_iso_rev in Hap; auto. eapply Hno; eauto.
Qed.

Lemma step_iso g t c c' : In g D4 ->
  step rules c c' -> step rules (isoC g t c) (isoC g t c').
Proof.
  intros Hg H. unfold step in *. unfold isoC at 2 3.
  assert (Hc : forall rb rb', (exists m, allowed rules c (fst rb) (snd rb) m (snd rb') /\ fst rb' = vadd (fst rb) m) ->
     exists m, allowed rules (isoC g t c) (fst (isoR g t rb)) (snd (isoR g t rb)) m (snd (isoR g t rb')) /\ fst (isoR g t rb') = vadd (fst (isoR g t rb)) m).
  { intros [p col] [p' col'] [m [Hal Heq]]; simpl in *. exists (sym_apply g m). split.
    - apply allowed_iso; auto.
    - subst. apply isoP_vadd; auto. }
  exact (Forall2_map_both _ _ (isoR g t) c c' Hc H).
Qed.

Lemma step_iso_rev g t c d' : In g D4 ->
  step rules (isoC g t c) d' -> exists c', d' = isoC g t c' /\ step rules c c'.
Proof.
  intros Hg H. exists (isoC (sym_inv g) (inv_t g t) d'). split.
  - rewrite isoC_inv_r; auto.
  - apply step_iso with (g := sym_inv g) (t := inv_t g t) in H; auto using sym_inv_D4.
    rewrite isoC_inv_l in H; auto.
Qed.


Lemma moves_ok_map (f : loc -> loc) ms :
  (forall x y, f x = f y -> x = y) ->
  moves_ok ms -> moves_ok (map (fun xy => (f (fst xy), f (snd xy))) ms).
Proof.
  intros Hinj [Hnd Hsw]. split.
  - rewrite map_map. simpl. rewrite <- (map_map snd f).
    clear Hsw. induction Hnd as [|x l Hx Hnd IH]; simpl; constructor; auto.
    intro Hin. apply in_map_iff in Hin as [y [Hy Hin]]. apply Hinj in Hy; subst; auto.
  - intros x y Hin Hxy Hin'. apply in_map_iff in Hin as [[u v] [Heq Hin]].
    apply in_map_iff in Hin' as [[u' v'] [Heq' Hin']]. simpl in *.
    inversion Heq; inversion Heq'; subst.
    assert (u' = v) by (apply Hinj; congruence).
    assert (v' = u) by (apply Hinj; congruence). subst.
    apply (Hsw u v); auto. congruence.
Qed.

Lemma combine_map_iso g t c c' :
  combine (map fst (isoC g t c)) (map fst (isoC g t c')) =
  map (fun xy => (isoP g t (fst xy), isoP g t (snd xy))) (combine (map fst c) (map fst c')).
Proof.
  unfold isoC. revert c'. induction c as [|x c IH]; intros [|y c']; simpl; auto.
  f_equal. apply IH.
Qed.

Lemma safe_iso g t c : In g D4 -> safe rules c -> safe rules (isoC g t c).
Proof.
  intros Hg Hs d' Hst. apply step_iso_rev in Hst as [c' [-> Hst]]; auto.
  rewrite combine_map_iso. apply moves_ok_map; [|apply Hs; auto].
  intros x y. apply isoP_inj; auto.
Qed.

Lemma safe_iso_rev g t c : In g D4 -> safe rules (isoC g t c) -> safe rules c.
Proof.
  intros Hg Hs. rewrite <- (isoC_inv_l g t c); auto. apply safe_iso; auto using sym_inv_D4.
Qed.

(** ** Anonymity: configurations matter up to permutation *)

Lemma holds_perm c d q o : Permutation c d -> holds c q o -> holds d q o.
Proof.
  intros Hp. destruct o as [col|]; simpl.
  - intro H. eapply Permutation_in; eauto.
  - intros H col Hin. apply (H col). eapply Permutation_in; [symmetry|]; eauto.
Qed.

Lemma applies_perm r g c d p col : Permutation c d ->
  applies rules r g c p col -> applies rules r g d p col.
Proof.
  intros Hp (Hr & Hg & Hc & H1 & H2 & H3 & H4). repeat split; auto; eapply holds_perm; eauto.
Qed.

Lemma allowed_perm c d p col m col' : Permutation c d ->
  allowed rules c p col m col' -> allowed rules d p col m col'.
Proof.
  intros Hp [[r [g [Hap Hm]]] | [Hno Hm]].
  - left. exists r, g. split; auto. eapply applies_perm; eauto.
  - right. split; auto. intros r g Hap. apply (Hno r g).
    eapply applies_perm; [symmetry; exact Hp | exact Hap].
Qed.

Definition R (c : config) (rb rb' : robot) : Prop :=
  exists m, allowed rules c (fst rb) (snd rb) m (snd rb') /\ fst rb' = vadd (fst rb) m.

Lemma Forall2_perm {X Y} (P : X -> Y -> Prop) l1 l2 l1' :
  Permutation l1 l2 -> Forall2 P l1 l1' ->
  exists l2', Forall2 P l2 l2' /\ Permutation (combine l1 l1') (combine l2 l2').
Proof.
  intros Hp. revert l1'. induction Hp; intros l1' HF.
  - inversion HF; subst. exists []. split; auto.
  - inversion HF as [|? y ? l1'' Hxy HF']; subst.
    destruct (IHHp _ HF') as [l2' [HF2 Hp2]]. exists (y :: l2'). split; auto.
    simpl. constructor; auto.
  - inversion HF as [|? y1 ? l1'' Hxy HF']; subst.
    inversion HF' as [|? y2 ? l3 Hxy2 HF'']; subst.
    exists (y2 :: y1 :: l3). split; auto. simpl. constructor.
  - destruct (IHHp1 _ HF) as [l2' [HF2 Hq2]].
    destruct (IHHp2 _ HF2) as [l3' [HF3 Hq3]].
    exists l3'. split; auto. etransitivity; eauto.
Qed.

Lemma Forall2_length' {X Y} (P : X -> Y -> Prop) l l' : Forall2 P l l' -> length l = length l'.
Proof. induction 1; simpl; auto. Qed.

Lemma combine_split_fst {X Y} (l : list X) (l' : list Y) : length l = length l' ->
  map fst (combine l l') = l.
Proof. revert l'; induction l; intros [|y l'] H; simpl in *; try discriminate; auto. f_equal; auto. Qed.

Lemma combine_split_snd {X Y} (l : list X) (l' : list Y) : length l = length l' ->
  map snd (combine l l') = l'.
Proof. revert l'; induction l; intros [|y l'] H; simpl in *; try discriminate; auto. f_equal; auto. Qed.

Lemma step_perm c d c' : Permutation c d -> step rules c c' ->
  exists d', step rules d d' /\ Permutation (combine c c') (combine d d').
Proof.
  intros Hp Hs.
  assert (HF : Forall2 (R d) c c').
  { eapply Forall2_impl; [|exact Hs]. intros rb rb' [m [Ha He]]. exists m. split; auto.
    eapply allowed_perm; eauto. }
  destruct (Forall2_perm _ _ _ _ Hp HF) as [d' [HF' Hp']]. exists d'. split; auto.
Qed.

Lemma step_perm' c d c' : Permutation c d -> step rules c c' ->
  exists d', step rules d d' /\ Permutation c' d'.
Proof.
  intros Hp Hs. destruct (step_perm _ _ _ Hp Hs) as [d' [Hs' Hp']]. exists d'. split; auto.
  rewrite <- (combine_split_snd c c'), <- (combine_split_snd d d').
  - apply Permutation_map; auto.
  - eapply Forall2_length'; eauto.
  - eapply Forall2_length'; eauto.
Qed.

Lemma combine_map_fst (c c' : config) :
  combine (map fst c) (map fst c') = map (fun xy => (fst (fst xy), fst (snd xy))) (combine c c').
Proof. revert c'. induction c; intros [|y c']; simpl; auto. f_equal; auto. Qed.

Lemma moves_ok_perm ms ms' : Permutation ms ms' -> moves_ok ms -> moves_ok ms'.
Proof.
  intros Hp [Hnd Hsw]. split.
  - eapply Permutation_NoDup; [apply Permutation_map|]; eauto.
  - intros x y Hin Hxy Hin'. apply (Hsw x y); auto; eapply Permutation_in; [symmetry| |symmetry|]; eauto.
Qed.

Lemma safe_perm c d : Permutation c d -> safe rules c -> safe rules d.
Proof.
  intros Hp Hs d' Hst. symmetry in Hp.
  destruct (step_perm _ _ _ Hp Hst) as [c' [Hst' Hp']].
  rewrite combine_map_fst. eapply moves_ok_perm.
  - apply Permutation_map. symmetry. exact Hp'.
  - rewrite <- combine_map_fst. apply Hs; auto.
Qed.

(** ** Each robot moves at most one cell per round *)

Lemma allowed_dist c p col m col' : allowed rules c p col m col' -> dist m idle <= 1.
Proof.
  intros [[r [g [(Hr & Hg & _) [[m0 [Hm0 ->]] _]]]] | [_ [-> _]]].
  - rewrite <- (sym_idle g Hg), sym_dist by auto. eapply Hunit; eauto.
  - unfold dist; simpl; lia.
Qed.

Lemma step_dist c c' : step rules c c' ->
  Forall2 (fun rb rb' => dist (fst rb) (fst rb') <= 1) c c'.
Proof.
  intro H. eapply Forall2_impl; [|exact H]. intros [p col] [p' col'] [m [Ha He]]; simpl in *.
  apply allowed_dist in Ha. subst. destruct p, m. unfold dist, vadd, idle in *; simpl in *. lia.
Qed.

Lemma step_near c c' q' : step rules c c' -> In q' (map fst c') ->
  exists q, In q (map fst c) /\ dist q q' <= 1.
Proof.
  intros H Hin. apply step_dist in H. induction H; simpl in *; [contradiction|].
  destruct Hin as [<-|Hin].
  - exists (fst x). auto.
  - destruct (IHForall2 Hin) as [q [Hq Hd]]. eauto.
Qed.

(** ** Far clusters evolve independently *)

Definition far (k : Z) (c1 c2 : config) : Prop :=
  forall p q, In p (map fst c1) -> In q (map fst c2) -> k <= dist p q.

Lemma far_step k c1 c2 c1' c2' : far k c1 c2 -> step rules c1 c1' -> step rules c2 c2' ->
  far (k - 2) c1' c2'.
Proof.
  intros Hf H1 H2 p' q' Hp Hq.
  destruct (step_near _ _ _ H1 Hp) as [p [Hp0 Hdp]].
  destruct (step_near _ _ _ H2 Hq) as [q [Hq0 Hdq]].
  specialize (Hf p q Hp0 Hq0). unfold dist in *. lia.
Qed.

Lemma unit_dirs g d : In g D4 -> In d [dN; dE; dS; dW] -> dist (sym_apply g d) idle = 1.
Proof.
  intros Hg Hd. pose proof (sym_unit g d Hg Hd) as H. simpl in H.
  repeat destruct H as [<-|H]; try contradiction; reflexivity.
Qed.

Lemma holds_app_l c1 c2 p u o : far 3 [(p, A)] c2 -> dist u idle = 1 ->
  holds (c1 ++ c2) (vadd p u) o <-> holds c1 (vadd p u) o.
Proof.
  intros Hf Hu.
  assert (Hn : forall col, ~ In (vadd p u, col) c2).
  { intros col Hin. assert (In (vadd p u) (map fst c2)) as Hq by (apply in_map_iff; exists (vadd p u, col); auto).
    specialize (Hf p _ (or_introl eq_refl) Hq). destruct p, u. unfold dist, vadd, idle in *; simpl in *. lia. }
  destruct o as [col|]; simpl.
  - rewrite in_app_iff. split; [intros [H|H]; auto; exfalso; eapply Hn; eauto | auto].
  - split; intros H col Hin; apply (H col); [apply in_app_iff; auto|].
    apply in_app_iff in Hin as [Hin|Hin]; auto. exfalso; eapply Hn; eauto.
Qed.

Lemma far_single k c1 c2 p col : far k c1 c2 -> In (p, col) c1 -> far k [(p, A)] c2.
Proof.
  intros Hf Hin p' q Hp Hq. simpl in Hp. destruct Hp as [<-|[]].
  apply Hf; auto. apply in_map_iff. exists (p, col); auto.
Qed.

Lemma applies_app_l r g c1 c2 p col : far 3 [(p, A)] c2 -> In g D4 ->
  applies rules r g (c1 ++ c2) p col <-> applies rules r g c1 p col.
Proof.
  intros Hf Hg. unfold applies.
  rewrite !holds_app_l by (auto; apply unit_dirs; simpl; tauto). tauto.
Qed.

Lemma allowed_app_l c1 c2 p col m col' : far 3 [(p, A)] c2 ->
  allowed rules (c1 ++ c2) p col m col' <-> allowed rules c1 p col m col'.
Proof.
  intros Hf. unfold allowed. split.
  - intros [[r [g [Hap Hm]]] | [Hno Hm]].
    + left. exists r, g. split; auto. pose proof Hap as (Hr & Hg & _).
      apply applies_app_l in Hap; auto.
    + right. split; auto. intros r g Hap. apply (Hno r g).
      pose proof Hap as (Hr & Hg & _). apply applies_app_l; auto.
  - intros [[r [g [Hap Hm]]] | [Hno Hm]].
    + left. exists r, g. split; auto. pose proof Hap as (Hr & Hg & _).
      apply applies_app_l; auto.
    + right. split; auto. intros r g Hap. apply (Hno r g).
      pose proof Hap as (Hr & Hg & _). apply applies_app_l in Hap; auto.
Qed.

Lemma far_sym k c1 c2 : far k c1 c2 -> far k c2 c1.
Proof. intros H p q Hp Hq. specialize (H q p Hq Hp). unfold dist in *. lia. Qed.

Lemma Forall2_app_inv_l' {X Y} (P : X -> Y -> Prop) l1 l2 l' :
  Forall2 P (l1 ++ l2) l' -> exists l1' l2', l' = l1' ++ l2' /\ Forall2 P l1 l1' /\ Forall2 P l2 l2'.
Proof.
  revert l'; induction l1 as [|x l1 IH]; intros l' H; simpl in *.
  - exists [], l'. auto.
  - inversion H as [|? y ? l'' Hxy H']; subst.
    destruct (IH _ H') as [l1' [l2' [-> [H1 H2]]]]. exists (y :: l1'), l2'. auto.
Qed.

Lemma Forall2_impl_in {X Y} (P Q : X -> Y -> Prop) l l' :
  (forall x y, In x l -> P x y -> Q x y) -> Forall2 P l l' -> Forall2 Q l l'.
Proof.
  intros H HF. induction HF; constructor.
  - apply H; simpl; auto.
  - apply IHHF. intros; apply H; simpl; auto.
Qed.

Lemma step_app c1 c2 c' : far 3 c1 c2 -> step rules (c1 ++ c2) c' ->
  exists c1' c2', c' = c1' ++ c2' /\ step rules c1 c1' /\ step rules c2 c2'.
Proof.
  intros Hf Hs. unfold step in Hs. apply Forall2_app_inv_l' in Hs as [c1' [c2' [-> [H1 H2]]]].
  exists c1', c2'. split; auto. split.
  - eapply Forall2_impl_in; [|exact H1]. intros [p col] rb' Hin [m [Ha He]].
    exists m. split; auto. eapply allowed_app_l; eauto. eapply far_single; eauto.
  - eapply Forall2_impl_in; [|exact H2]. intros [p col] rb' Hin [m [Ha He]].
    exists m. split; auto. simpl in *.
    apply (allowed_perm _ (c2 ++ c1)) in Ha; [|apply Permutation_app_comm].
    eapply allowed_app_l; eauto. eapply far_single; eauto. apply far_sym; auto.
Qed.

End Rules.
