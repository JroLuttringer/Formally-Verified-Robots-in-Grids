(** * [leads X Y Cov]: every execution from [X] reaches [Y] (up to robot
    renaming) after at least one round, without collision on the way, and
    visits every node of [Cov] in between. *)
From Stdlib Require Import ZArith List Bool Lia Permutation.
Import ListNotations.
Require Import Model Exec Inv Sym Clusters Algo.
Open Scope Z_scope.

Lemma rules_ne : forall r, In r rules -> r_moves r <> [].
Proof.
  assert (H : forallb (fun r => match r_moves r with [] => false | _ => true end) rules = true)
    by (vm_compute; reflexivity).
  intros r Hr Hm. rewrite forallb_forall in H. specialize (H r Hr). rewrite Hm in H. discriminate.
Qed.

Lemma rules_unit : forall r m, In r rules -> In m (r_moves r) -> dist m idle <= 1.
Proof.
  assert (H : forallb (fun r => forallb (fun m => Z.leb (dist m idle) 1) (r_moves r)) rules = true)
    by (vm_compute; reflexivity).
  intros r m Hr Hm. rewrite forallb_forall in H. specialize (H r Hr).
  rewrite forallb_forall in H. apply Z.leb_le. auto.
Qed.

Definition leads (X Y : config) (Cov : loc -> Prop) : Prop :=
  forall e, exec_from rules X e ->
  exists T, (1 <= T)%nat /\ Permutation (e T) Y /\
    (forall t, (t < T)%nat -> safe rules (e t)) /\
    (forall v, Cov v -> exists t, (t <= T)%nat /\ occupied (e t) v).

Lemma leads_trans X Y Z C1 C2 : leads X Y C1 -> leads Y Z C2 -> leads X Z (fun v => C1 v \/ C2 v).
Proof.
  intros H1 H2 e He. destruct (H1 e He) as [T1 [HT1 [Hp1 [Hs1 Hc1]]]].
  destruct (H2 _ (exec_shift rules _ _ T1 _ He Hp1)) as [T2 [HT2 [Hp2 [Hs2 Hc2]]]].
  exists (T1 + T2)%nat. split; [lia|]. split; [auto|]. split.
  - intros t Ht. destruct (Nat.lt_ge_cases t T1); auto.
    replace t with (T1 + (t - T1))%nat by lia. apply Hs2. lia.
  - intros v [Hv|Hv].
    + destruct (Hc1 v Hv) as [t [Ht Ho]]. exists t. split; [lia|auto].
    + destruct (Hc2 v Hv) as [t [Ht Ho]]. exists (T1 + t)%nat. split; [lia|auto].
Qed.

Lemma leads_mono X Y C C' : (forall v, C' v -> C v) -> leads X Y C -> leads X Y C'.
Proof.
  intros Hm H e He. destruct (H e He) as [T [H1 [H2 [H3 H4]]]]. exists T.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. intros v Hv. apply H4, Hm, Hv.
Qed.

Lemma leads_perm X X' Y Y' C : Permutation X X' -> Permutation Y Y' -> leads X Y C -> leads X' Y' C.
Proof.
  intros Px Py H e [He0 Hs]. destruct (H e) as [T [H1 [H2 [H3 H4]]]].
  - split; auto. rewrite He0. symmetry; auto.
  - exists T. split; [exact H1|]. split; [rewrite H2; exact Py|]. split; [exact H3|exact H4].
Qed.

Lemma occupied_iso g t c q : occupied c q -> occupied (isoC g t c) (isoP g t q).
Proof.
  unfold occupied, isoC. rewrite map_map. intros H. apply in_map_iff in H as [rb [<- Hin]].
  apply in_map_iff. exists rb. auto.
Qed.

Lemma leads_iso g t X Y C : In g D4 -> leads X Y C ->
  leads (isoC g t X) (isoC g t Y) (fun v => C (isoP (sym_inv g) (inv_t g t) v)).
Proof.
  intros Hg H e [He0 Hs].
  set (e' := fun n => isoC (sym_inv g) (inv_t g t) (e n)).
  assert (He' : exec_from rules X e').
  { split.
    - unfold e'. rewrite <- (isoC_inv_l g t X) by auto. apply Permutation_map; auto.
    - intros n. apply step_iso; auto using sym_inv_D4. }
  assert (Hee : forall n, e n = isoC g t (e' n)).
  { intros n. unfold e'. rewrite isoC_inv_r; auto. }
  destruct (H e' He') as [T [H1 [H2 [H3 H4]]]]. exists T. split; auto. split; [|split].
  - rewrite Hee. apply Permutation_map; auto.
  - intros n Hn. rewrite Hee. apply safe_iso; [exact Hg | apply H3; exact Hn].
  - intros v Hv. destruct (H4 _ Hv) as [n [Hn Ho]]. exists n. split; auto.
    rewrite Hee. apply occupied_iso with (g := g) (t := t) in Ho.
    rewrite isoP_inv_r in Ho; auto.
Qed.

Lemma isoC_comp g h t u c : In g D4 -> In h D4 ->
  isoC g t (isoC h u c) = isoC (sym_comp g h) (isoP g t u) c.
Proof.
  intros Hg Hh. unfold isoC. rewrite map_map. apply map_ext. intros [p col].
  unfold isoR, isoP; simpl. f_equal. rewrite sym_linear, sym_comp_spec by auto.
  destruct (sym_apply g (sym_apply h p)), (sym_apply g u), t. unfold vadd; simpl. f_equal; lia.
Qed.
