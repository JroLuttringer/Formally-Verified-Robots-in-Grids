(** * Far clusters: joint rounds, safety, and periodic fast-forward. *)
From Stdlib Require Import ZArith List Bool Lia Permutation.
Import ListNotations.
Require Import Model Exec Inv Sym.
Open Scope Z_scope.

Lemma NoDup_app' {X} (l1 l2 : list X) : NoDup l1 -> NoDup l2 ->
  (forall x, In x l1 -> In x l2 -> False) -> NoDup (l1 ++ l2).
Proof.
  induction 1 as [|x l1 Hx Hn IH]; simpl; intros H2 Hd; auto.
  constructor.
  - rewrite in_app_iff. intros [H|H]; [contradiction | eapply Hd; eauto].
  - apply IH; auto. intros y Hy1 Hy2. eapply Hd; eauto.
Qed.

Lemma moves_ok_app ms1 ms2 : moves_ok ms1 -> moves_ok ms2 ->
  (forall x y u v, In (x, y) ms1 -> In (u, v) ms2 -> y <> v /\ ~ (x = v /\ y = u)) ->
  moves_ok (ms1 ++ ms2).
Proof.
  intros [N1 S1] [N2 S2] H. split.
  - rewrite map_app. apply NoDup_app'; auto. intros y Hy1 Hy2.
    apply in_map_iff in Hy1 as [[x y1] [Hy1 Hin1]]. apply in_map_iff in Hy2 as [[u y2] [Hy2 Hin2]].
    simpl in *; subst. destruct (H _ _ _ _ Hin1 Hin2) as [Hne _]. auto.
  - intros x y Hin Hxy Hin'. apply in_app_iff in Hin, Hin'.
    destruct Hin as [Hin|Hin], Hin' as [Hin'|Hin'].
    + eapply S1; eauto.
    + destruct (H _ _ _ _ Hin Hin') as [_ Hn]. auto.
    + destruct (H _ _ _ _ Hin' Hin) as [_ Hn]. auto.
    + eapply S2; eauto.
Qed.

Lemma combine_app' {X Y} (l1 l2 : list X) (m1 m2 : list Y) : length l1 = length m1 ->
  combine (l1 ++ l2) (m1 ++ m2) = combine l1 m1 ++ combine l2 m2.
Proof. revert m1; induction l1; intros [|y m1] H; simpl in *; try discriminate; auto. f_equal; auto. Qed.

Section C.
Variable rules : list rule.
Hypothesis Hne : forall r, In r rules -> r_moves r <> [].
Hypothesis Hunit : forall r m, In r rules -> In m (r_moves r) -> dist m idle <= 1.

Lemma combine_step_in c c' x y : step rules c c' ->
  In (x, y) (combine (map fst c) (map fst c')) -> In x (map fst c) /\ dist x y <= 1.
Proof.
  intros Hs. apply (step_dist rules Hunit) in Hs. induction Hs; simpl; [tauto|].
  intros [Heq|Hin].
  - inversion Heq; subst. auto.
  - destruct (IHHs Hin). auto.
Qed.

Lemma safe_app c1 c2 : far 3 c1 c2 -> safe rules c1 -> safe rules c2 -> safe rules (c1 ++ c2).
Proof.
  intros Hf S1 S2 c' Hs. destruct (step_app _ _ _ _ Hf Hs) as [c1' [c2' [-> [H1 H2]]]].
  rewrite !map_app, combine_app' by (rewrite !length_map; eapply Forall2_length'; eauto).
  apply moves_ok_app; [apply S1; auto | apply S2; auto |].
  intros x y u v Hxy Huv.
  destruct (combine_step_in _ _ _ _ H1 Hxy) as [Hx Hdx].
  destruct (combine_step_in _ _ _ _ H2 Huv) as [Hu Hdu].
  specialize (Hf _ _ Hx Hu). unfold dist in *. split.
  - intros ->. lia.
  - intros [-> ->]. lia.
Qed.

Lemma step_concat cs c' : pw_far 3 cs -> step rules (concat cs) c' ->
  exists cs', c' = concat cs' /\ Forall2 (step rules) cs cs'.
Proof.
  revert c'; induction cs as [|c cs IH]; intros c' Hf Hs; simpl in *.
  - inversion Hs; subst. exists []. auto.
  - destruct Hf as [Hf1 Hf2]. apply step_app in Hs as [c1 [c2 [-> [H1 H2]]]].
    2: apply far_concat; auto.
    destruct (IH _ Hf2 H2) as [cs' [-> H3]]. exists (c1 :: cs'). auto.
Qed.

Lemma safe_concat cs : pw_far 3 cs -> Forall (safe rules) cs -> safe rules (concat cs).
Proof.
  induction cs as [|c cs IH]; simpl; intros Hf Hs.
  - intros c' H. inversion H; subst. split; simpl; [constructor | tauto].
  - destruct Hf as [Hf1 Hf2]. inversion Hs; subst. apply safe_app; auto. apply far_concat; auto.
Qed.

Lemma far_perm k c1 c2 d1 d2 : far k c1 c2 -> Permutation c1 d1 -> Permutation c2 d2 -> far k d1 d2.
Proof.
  intros H P1 P2 p q Hp Hq. apply H.
  - eapply Permutation_in; [apply Permutation_map; symmetry; exact P1|]; auto.
  - eapply Permutation_in; [apply Permutation_map; symmetry; exact P2|]; auto.
Qed.

Lemma pw_far_step k cs ds : pw_far k cs -> Forall2 (step rules) cs ds -> pw_far (k - 2) ds.
Proof.
  intros Hf HF. revert Hf. induction HF as [|c d cs ds Hcd HF IH]; simpl; auto.
  intros [H1 H2]. split; auto. clear IH H2.
  induction HF as [|c' d' cs' ds' Hcd' HF' IH']; constructor.
  - inversion H1; subst. eapply far_step; eauto.
  - apply IH'. inversion H1; auto.
Qed.

Lemma pw_far_perm k cs ds : pw_far k cs -> Forall2 (@Permutation robot) cs ds -> pw_far k ds.
Proof.
  intros Hf HF. revert Hf. induction HF as [|c d cs ds Hcd HF IH]; simpl; auto.
  intros [H1 H2]. split; auto. clear IH H2.
  induction HF as [|c' d' cs' ds' Hcd' HF' IH']; constructor.
  - inversion H1; subst. eapply far_perm; eauto.
  - apply IH'. inversion H1; auto.
Qed.

Lemma Permutation_concat_F2 (cs ds : list config) : Forall2 (@Permutation robot) cs ds ->
  Permutation (concat cs) (concat ds).
Proof. induction 1; simpl; auto. apply Permutation_app; auto. Qed.

(** ** Movers: a cluster whose isolated evolution is deterministic for [P] rounds *)
Record mover := Mv { m_anchor : loc; m_traj : list config; m_V : loc }.

Definition mstate (j : Z) (s : nat) (m : mover) : config :=
  tr (vadd (m_anchor m) (j * fst (m_V m), j * snd (m_V m))) (nth s (m_traj m) []).

Definition gstate (ms : list mover) (j : Z) (s : nat) : config := concat (map (fun m => mstate j s m) ms).

Variable P : nat.

Definition mover_ok (m : mover) : Prop :=
  (forall s, (s < P)%nat ->
     safe rules (nth s (m_traj m) []) /\
     forall q, step rules (nth s (m_traj m) []) q -> Permutation q (nth (S s) (m_traj m) [])) /\
  Permutation (nth P (m_traj m) []) (tr (m_V m) (nth 0 (m_traj m) [])).

Lemma sym_id4 p : sym_apply id4 p = p.
Proof. destruct p; reflexivity. Qed.

Lemma tr_tr u v c : tr u (tr v c) = tr (vadd v u) c.
Proof.
  unfold tr, isoC. rewrite map_map. apply map_ext. intros [[x y] col].
  unfold isoR, isoP. rewrite !sym_id4. destruct u, v. unfold vadd; simpl. f_equal. f_equal; lia.
Qed.

Lemma tr_perm v c d : Permutation c d -> Permutation (tr v c) (tr v d).
Proof. apply Permutation_map. Qed.

Lemma mstate_step j s m q : mover_ok m -> (s < P)%nat -> step rules (mstate j s m) q ->
  Permutation q (mstate j (S s) m).
Proof.
  intros [Hd _] Hs Hst. unfold mstate, tr in *.
  apply step_iso_rev in Hst as [q' [-> Hq']]; [|apply id4_D4].
  apply tr_perm. apply (Hd s Hs); auto.
Qed.

Lemma mstate_safe j s m : mover_ok m -> (s < P)%nat -> safe rules (mstate j s m).
Proof.
  intros [Hd _] Hs. unfold mstate, tr. apply safe_iso; [apply id4_D4|]. apply (Hd s Hs).
Qed.

Lemma mstate_wrap j m : mover_ok m -> Permutation (mstate j P m) (mstate (j + 1) 0 m).
Proof.
  intros [_ Hr]. unfold mstate. rewrite (tr_perm _ _ _ Hr), tr_tr.
  assert (E : vadd (m_V m) (vadd (m_anchor m) (j * fst (m_V m), j * snd (m_V m))) =
              vadd (m_anchor m) ((j + 1) * fst (m_V m), (j + 1) * snd (m_V m))).
  { destruct (m_anchor m), (m_V m). unfold vadd; simpl. f_equal; ring. }
  rewrite E. apply Permutation_refl.
Qed.

Definition exec_from (c : config) (e : nat -> config) : Prop :=
  Permutation (e O) c /\ forall t, step rules (e t) (e (S t)).

Lemma exec_shift c e k d : exec_from c e -> Permutation (e k) d -> exec_from d (fun t => e (k + t)%nat).
Proof.
  intros [_ Hs] Hp. split.
  - rewrite Nat.add_0_r. auto.
  - intros t. replace (k + S t)%nat with (S (k + t)) by lia. apply Hs.
Qed.

(** one period *)
Lemma period ms j e :
  Forall mover_ok ms ->
  pw_far (2 * Z.of_nat P + 1) (map (fun m => mstate j 0 m) ms) ->
  exec_from (gstate ms j 0) e ->
  (forall s, (s <= P)%nat -> Permutation (e s) (gstate ms j s)) /\
  (forall s, (s < P)%nat -> safe rules (e s)).
Proof.
  intros Hok Hf [He0 Hst].
  assert (Hind : forall s, (s <= P)%nat -> Permutation (e s) (gstate ms j s) /\
             pw_far (2 * Z.of_nat P + 1 - 2 * Z.of_nat s) (map (fun m => mstate j s m) ms)).
  { induction s as [|s IH]; intros Hs.
    - split; auto. replace (2 * Z.of_nat P + 1 - 2 * Z.of_nat 0) with (2 * Z.of_nat P + 1) by lia. auto.
    - destruct IH as [Hp Hfs]; [lia|].
      destruct (step_perm' rules _ _ _ Hp (Hst s)) as [d' [Hd' Hpd]].
      apply step_concat in Hd' as [ds [-> HF]].
      2:{ eapply pw_far_mono; [|exact Hfs]. lia. }
      assert (HP : Forall2 (@Permutation robot) ds (map (fun m => mstate j (S s) m) ms)).
      { clear -HF Hok Hs. revert ds HF. induction ms as [|m ms IH]; intros ds HF; simpl in *.
        - inversion HF; constructor.
        - inversion HF as [|? d ? ds' Hmd HF']; subst. inversion Hok; subst. constructor.
          + eapply mstate_step; eauto; lia.
          + apply IH; auto. }
      split.
      + rewrite Hpd. apply Permutation_concat_F2; auto.
      + apply pw_far_perm with (cs := ds); auto.
        replace (2 * Z.of_nat P + 1 - 2 * Z.of_nat (S s)) with (2 * Z.of_nat P + 1 - 2 * Z.of_nat s - 2) by lia.
        eapply pw_far_step; eauto. }
  split.
  - intros s Hs. apply Hind; auto.
  - intros s Hs. destruct (Hind s ltac:(lia)) as [Hp Hfs].
    eapply safe_perm; [symmetry; exact Hp|]. apply safe_concat.
    + eapply pw_far_mono; [|exact Hfs]. lia.
    + apply Forall_forall. intros x Hx. apply in_map_iff in Hx as [m [<- Hm]].
      apply mstate_safe; auto. rewrite Forall_forall in Hok; auto.
Qed.

Lemma gstate_wrap ms j : Forall mover_ok ms -> Permutation (gstate ms j P) (gstate ms (j + 1) 0).
Proof.
  intros Hok. unfold gstate. induction ms as [|m ms IH]; simpl; auto.
  inversion Hok; subst. apply Permutation_app; auto. apply mstate_wrap; auto.
Qed.

(** [K] periods *)
Lemma fast_forward ms K e :
  (0 < P)%nat ->
  Forall mover_ok ms ->
  (forall j, 0 <= j < K -> pw_far (2 * Z.of_nat P + 1) (map (fun m => mstate j 0 m) ms)) ->
  0 <= K ->
  exec_from (gstate ms 0 0) e ->
  Permutation (e (Z.to_nat K * P)%nat) (gstate ms K 0) /\
  (forall t, (t < Z.to_nat K * P)%nat -> safe rules (e t)) /\
  (forall j s, 0 <= j < K -> (s < P)%nat -> Permutation (e (Z.to_nat j * P + s)%nat) (gstate ms j s)).
Proof.
  intros HP Hok Hf HK He.
  assert (Hind : forall n, (Z.of_nat n <= K) ->
    Permutation (e (n * P)%nat) (gstate ms (Z.of_nat n) 0) /\
    (forall t, (t < n * P)%nat -> safe rules (e t)) /\
    (forall j s, 0 <= j < Z.of_nat n -> (s < P)%nat -> Permutation (e (Z.to_nat j * P + s)%nat) (gstate ms j s))).
  { induction n as [|n IH]; intros Hn.
    - simpl. split; [apply He|]. split; [intros; lia|]. intros; lia.
    - destruct IH as [Hp [Hs Hc]]; [lia|].
      pose proof (exec_shift _ _ _ _ He Hp) as He'.
      destruct (period ms (Z.of_nat n) _ Hok (Hf (Z.of_nat n) ltac:(lia)) He') as [Hp' Hs'].
      split; [|split].
      + replace (S n * P)%nat with (n * P + P)%nat by lia.
        rewrite (Hp' P (le_n _)). replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia.
        apply gstate_wrap; auto.
      + intros t Ht. destruct (Nat.lt_ge_cases t (n * P)) as [Hlt|Hge]; auto.
        replace t with (n * P + (t - n * P))%nat by lia. apply Hs'. nia.
      + intros j s Hj Hs0. destruct (Z.eq_dec j (Z.of_nat n)) as [->|Hneq].
        * rewrite Nat2Z.id. apply (Hp' s); lia.
        * apply Hc; auto; lia. }
  destruct (Hind (Z.to_nat K) ltac:(lia)) as [H1 [H2 H3]].
  rewrite Z2Nat.id in H1 by lia. split; auto. split; auto. intros j s Hj Hs.
  apply H3; auto. lia.
Qed.

End C.
