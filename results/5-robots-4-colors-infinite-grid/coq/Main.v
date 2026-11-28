(** * Main theorem: the 4-color algorithm explores the infinite grid perpetually. *)
From Stdlib Require Import ZArith List Bool Lia Permutation.
Import ListNotations.
Require Import Model Algo Exec Inv Sym Clusters Shapes Leads Trips Cert_B.
Open Scope Z_scope.

Definition rot2 : sym := Sym false 2.

Lemma rot2_D4 : In rot2 D4.
Proof. simpl; tauto. Qed.

Lemma sym_comp_id4 g : In g D4 -> sym_comp g id4 = g.
Proof. intros Hg. d4_cases Hg; reflexivity. Qed.

Lemma sym_comp_rot2_twice g : In g D4 -> sym_comp (sym_comp g rot2) rot2 = g.
Proof. intros Hg. d4_cases Hg; reflexivity. Qed.

Lemma isoP_shift g t u p : In g D4 -> isoP g (isoP g t u) p = isoP g t (vadd p u).
Proof.
  intros Hg. unfold isoP. rewrite sym_linear by auto.
  destruct (sym_apply g p), (sym_apply g u), t. unfold vadd; simpl. f_equal; lia.
Qed.

Lemma odd_cases a lo hi : lo <= a <= hi -> Z.odd a = true ->
  In a (filter Z.odd (map (fun i => lo + Z.of_nat i) (seq 0 (Z.to_nat (hi - lo + 1))))).
Proof.
  intros Hr Ho. apply filter_In. split; auto. apply in_map_iff.
  exists (Z.to_nat (a - lo)). split; [lia|]. apply in_seq. lia.
Qed.

(** One trip in the identity frame, for every (a, b) met by the induction:
    a, b odd, a >= 9, b >= 5, a + b >= 38 (uses T, TA or TB). *)
Lemma trip0 a b : Z.odd a = true -> Z.odd b = true -> 9 <= a -> 5 <= b -> 38 <= a + b ->
  leads (S_list a b) (Sconf (Sym false 0) (2, 0) (a + 2) (b - 2)) (trip_cov a b).
Proof.
  intros Ha Hb Ha9 Hb5 Hab.
  destruct (Z.le_gt_cases a 19) as [Hle|Hgt].
  - apply obligation_TA; [|lia].
    pose proof (odd_cases a 9 19 ltac:(lia) Ha) as Hc. vm_compute in Hc. exact Hc.
  - destruct (Z.le_gt_cases 19 b).
    + apply obligation_T; lia.
    + apply obligation_TB; [|lia].
      pose proof (odd_cases b 5 19 ltac:(lia) Hb) as Hc. vm_compute in Hc. exact Hc.
Qed.

Lemma trip_any g t a b : In g D4 ->
  Z.odd a = true -> Z.odd b = true -> 9 <= a -> 5 <= b -> 38 <= a + b ->
  leads (Sconf g t a b) (Sconf g (isoP g t (2, 0)) (a + 2) (b - 2))
        (fun v => exists x y, v = isoP g t (x, y) /\ 0 <= x <= 1 /\ 8 <= y <= a + b).
Proof.
  intros Hg Ha Hb Ha9 Hb5 Hab.
  pose proof (leads_iso g t _ _ _ Hg (trip0 a b Ha Hb Ha9 Hb5 Hab)) as H.
  unfold Sconf in *. rewrite isoC_comp, sym_comp_id4 in H by (auto; apply id4_D4).
  eapply leads_mono; [|exact H]. intros v [x [y [-> [Hx Hy]]]].
  rewrite isoP_inv_l by auto. unfold trip_cov; simpl. lia.
Qed.

Lemma corner_any g t a : In g D4 -> 20 <= a ->
  leads (Sconf g t a 3) (Sconf (sym_comp g rot2) (isoP g t (-7, a + 5)) 9 (a - 4)) (fun _ => False).
Proof.
  intros Hg Ha.
  pose proof (leads_iso g t _ _ _ Hg (obligation_C a Ha)) as H.
  unfold Sconf in *. rewrite isoC_comp in H by (auto; apply rot2_D4).
  eapply leads_mono; [|exact H]. intros v [].
Qed.

(** m+1 consecutive trips *)
Lemma trips g (m : nat) : In g D4 -> forall t a b,
  Z.odd a = true -> Z.odd b = true -> 9 <= a -> 5 <= b - 2 * Z.of_nat m -> 38 <= a + b ->
  leads (Sconf g t a b) (Sconf g (isoP g t (2 * Z.of_nat (S m), 0)) (a + 2 * Z.of_nat (S m)) (b - 2 * Z.of_nat (S m)))
        (fun v => exists x y, v = isoP g t (x, y) /\ 0 <= x < 2 * Z.of_nat (S m) /\ 8 <= y <= a + b).
Proof.
  intros Hg. induction m as [|m IH]; intros t a b Ha Hb Ha9 Hb5 Hab.
  - replace (2 * Z.of_nat 1) with 2 by lia.
    eapply leads_mono; [|apply trip_any; auto; lia].
    intros v [x [y [-> [Hx Hy]]]]. exists x, y. split; auto. lia.
  - pose proof (trip_any g t a b Hg Ha Hb Ha9 ltac:(lia) Hab) as H1.
    assert (Ha' : Z.odd (a + 2) = true) by (rewrite Z.odd_add; rewrite Ha; reflexivity).
    assert (Hb' : Z.odd (b - 2) = true) by (rewrite Z.odd_sub; rewrite Hb; reflexivity).
    pose proof (IH (isoP g t (2, 0)) (a + 2) (b - 2) Ha' Hb' ltac:(lia) ltac:(lia) ltac:(lia)) as H2.
    rewrite isoP_shift in H2 by auto.
    replace (vadd (2 * Z.of_nat (S m), 0) (2, 0)) with (2 * Z.of_nat (S (S m)), 0) in H2
      by (unfold vadd; cbn [fst snd]; f_equal; lia).
    replace (a + 2 + 2 * Z.of_nat (S m)) with (a + 2 * Z.of_nat (S (S m))) in H2 by lia.
    replace (b - 2 - 2 * Z.of_nat (S m)) with (b - 2 * Z.of_nat (S (S m))) in H2 by lia.
    eapply leads_mono; [|exact (leads_trans _ _ _ _ _ H1 H2)].
    intros v [x [y [-> [Hx Hy]]]].
    destruct (Z.le_gt_cases x 1).
    + left. exists x, y. split; auto. lia.
    + right. exists (x - 2), y. split; [|lia]. rewrite isoP_shift by auto.
      replace (vadd (x - 2, y) (2, 0)) with (x, y) by (unfold vadd; cbn [fst snd]; f_equal; lia). reflexivity.
Qed.

(** half-phase: trips S(9, N-9) -> ... -> S(N-3, 3), then the corner *)
Definition rect (g : sym) (t : loc) (N : Z) (v : loc) : Prop :=
  exists x y, v = isoP g t (x, y) /\ 0 <= x < N - 12 /\ 8 <= y <= N.

Lemma half g t N : In g D4 -> 38 <= N -> Z.even N = true ->
  leads (Sconf g t 9 (N - 9)) (Sconf (sym_comp g rot2) (isoP g t (N - 19, N + 2)) 9 (N - 7)) (rect g t N).
Proof.
  intros Hg HN Hev.
  assert (Hk : exists k, N = 2 * k) by (exists (Z.div2 N); rewrite (Z.div2_odd N) at 1; rewrite <- Z.negb_even, Hev; simpl; lia).
  destruct Hk as [k ->].
  set (m := Z.to_nat (k - 7)).
  assert (Hm : Z.of_nat (S m) = k - 6) by (unfold m; lia).
  assert (Hb : Z.odd (2 * k - 9) = true) by (rewrite Z.odd_sub, Z.odd_mul; reflexivity).
  pose proof (trips g m Hg t 9 (2 * k - 9) eq_refl Hb ltac:(lia) ltac:(lia) ltac:(lia)) as H1.
  rewrite Hm in H1.
  replace (9 + 2 * (k - 6)) with (2 * k - 3) in H1 by lia.
  replace (2 * k - 9 - 2 * (k - 6)) with 3 in H1 by lia.
  pose proof (corner_any g (isoP g t (2 * (k - 6), 0)) (2 * k - 3) Hg ltac:(lia)) as H2.
  rewrite isoP_shift in H2 by auto.
  replace (vadd (-7, 2 * k - 3 + 5) (2 * (k - 6), 0)) with (2 * k - 19, 2 * k + 2) in H2
    by (unfold vadd; cbn [fst snd]; f_equal; lia).
  replace (2 * k - 3 - 4) with (2 * k - 7) in H2 by lia.
  eapply leads_mono; [|exact (leads_trans _ _ _ _ _ H1 H2)].
  intros v [x [y [-> [Hx Hy]]]]. left. exists x, y. split; auto. lia.
Qed.

(** a phase: two half-phases, (X0, Y0, N) -> (X0-2, Y0-2, N+4) in frame g *)
Lemma phase g t N : In g D4 -> 38 <= N -> Z.even N = true ->
  leads (Sconf g t 9 (N - 9)) (Sconf g (isoP g t (-2, -2)) 9 (N + 4 - 9)) (rect g t N).
Proof.
  intros Hg HN Hev.
  pose proof (half g t N Hg HN Hev) as H1.
  assert (Hg1 : In (sym_comp g rot2) D4) by (apply sym_comp_D4; auto; apply rot2_D4).
  assert (Hev2 : Z.even (N + 2) = true) by (rewrite Z.even_add, Hev; reflexivity).
  pose proof (half (sym_comp g rot2) (isoP g t (N - 19, N + 2)) (N + 2) Hg1 ltac:(lia) Hev2) as H2.
  rewrite sym_comp_rot2_twice in H2 by auto.
  assert (E : isoP (sym_comp g rot2) (isoP g t (N - 19, N + 2)) (N + 2 - 19, N + 2 + 2) = isoP g t (-2, -2)).
  { unfold isoP. rewrite sym_comp_spec by (auto; apply rot2_D4).
    assert (R : sym_apply rot2 (N + 2 - 19, N + 2 + 2) = (- (N - 17), - (N + 4))).
    { unfold rot2, sym_apply, rotn, rot90. cbn [fst snd]. f_equal; lia. }
    rewrite R.
    assert (S2 : (-2, -2) = vadd (- (N - 17), - (N + 4)) (N - 19, N + 2)).
    { unfold vadd; cbn [fst snd]. f_equal; lia. }
    rewrite S2, sym_linear by auto.
    destruct (sym_apply g (- (N - 17), - (N + 4))), (sym_apply g (N - 19, N + 2)), t.
    unfold vadd; cbn [fst snd]. f_equal; lia. }
  rewrite E in H2. replace (N + 2 - 7) with (N - 5) in H2 by lia.
  replace (N + 2 - 9) with (N - 7) in H2 by lia.
  replace (N + 4 - 9) with (N - 5) by lia.
  eapply leads_mono; [|exact (leads_trans _ _ _ _ _ H1 H2)]. intros v Hv. left; auto.
Qed.

(** The main theorem. *)
Theorem five_robots_four_colors_explore : explores rules init.
Proof.
  intros e [He0 Hst].
  assert (He : exec_from rules init e) by (split; [rewrite He0; auto | auto]).
  set (g := B_g). assert (Hg : In g D4) by apply B_g_D4.
  set (tk := fun k : nat => isoP g B_t (-2 * Z.of_nat k, -2 * Z.of_nat k)).
  set (Nk := fun k : nat => 38 + 4 * Z.of_nat k).
  assert (Hph : forall k, exists T, (k <= T)%nat /\ Permutation (e T) (Sconf g (tk k) 9 (Nk k - 9)) /\
                             forall t, (t < T)%nat -> safe rules (e t)).
  { induction k as [|k IH].
    - destruct (obligation_B e He) as [T [HT [Hp [Hs _]]]]. exists T. split; [lia|]. split; auto.
    - destruct IH as [T [HT [Hp Hs]]].
      assert (He' := exec_shift rules _ _ T _ He Hp).
      assert (Hev : Z.even (Nk k) = true).
      { unfold Nk. rewrite Z.even_add, Z.even_mul. reflexivity. }
      destruct (phase g (tk k) (Nk k) Hg ltac:(unfold Nk; lia) Hev _ He') as [T' [HT' [Hp' [Hs' _]]]].
      exists (T + T')%nat. split; [lia|]. split.
      + rewrite Hp'. apply Permutation_refl'.
        assert (E1 : isoP g (tk k) (-2, -2) = tk (S k)).
        { unfold tk. rewrite isoP_shift by auto. unfold vadd; cbn [fst snd].
          replace (-2 + -2 * Z.of_nat k) with (-2 * Z.of_nat (S k)) by lia. reflexivity. }
        assert (E2 : Nk k + 4 - 9 = Nk (S k) - 9) by (unfold Nk; lia).
        rewrite E1, E2. reflexivity.
      + intros t Ht. destruct (Nat.lt_ge_cases t T); auto.
        replace t with (T + (t - T))%nat by lia. apply Hs'. lia. }
  split.
  - intros t. destruct (Hph (S t)) as [T [HT [_ Hs]]]. apply Hs. lia.
  - intros v t0.
    destruct (isoP (sym_inv g) (inv_t g B_t) v) as [x0 y0] eqn:Ev.
    set (k := Nat.max t0 (Z.to_nat (Z.abs x0 + Z.abs y0 + 13))).
    destruct (Hph k) as [T [HT [Hp Hs]]].
    assert (He' := exec_shift rules _ _ T _ He Hp).
    assert (Hev : Z.even (Nk k) = true).
    { unfold Nk. rewrite Z.even_add, Z.even_mul. reflexivity. }
    destruct (phase g (tk k) (Nk k) Hg ltac:(unfold Nk; lia) Hev _ He') as [T' [HT' [Hp' [Hs' Hc']]]].
    assert (Hk1 : (t0 <= k)%nat) by lia.
    assert (Hk2 : Z.abs x0 + Z.abs y0 + 13 <= Z.of_nat k) by lia.
    destruct (Hc' v) as [t [Ht Ho]].
    + exists (x0 + 2 * Z.of_nat k), (y0 + 2 * Z.of_nat k). split.
      * unfold tk. rewrite isoP_shift by auto.
        replace (vadd (x0 + 2 * Z.of_nat k, y0 + 2 * Z.of_nat k) (-2 * Z.of_nat k, -2 * Z.of_nat k)) with (x0, y0)
          by (unfold vadd; cbn [fst snd]; f_equal; lia).
        rewrite <- Ev, isoP_inv_r; auto.
      * unfold Nk. lia.
    + exists (T + t)%nat. split; [lia|]. exact Ho.
Qed.

(** ** Non-vacuity: executions exist (every robot always has an allowed action). *)
Lemma actions_nonempty c p col : actions rules c p col <> [].
Proof.
  unfold actions. destruct (raw_actions rules (view_at c p) col) as [|x l] eqn:E; [discriminate|].
  intros H. assert (In x (dedup act_eqb (x :: l))) as Hx by (apply (in_dedup act_eqb act_eqb_eq); left; auto).
  rewrite H in Hx. contradiction.
Qed.

Lemma choices_nonempty {X Y} (f : X -> list Y) l :
  (forall x, In x l -> f x <> []) -> choices (map f l) <> [].
Proof.
  induction l as [|x l IH]; intros Hl; simpl; [discriminate|].
  destruct (f x) as [|y ys] eqn:E; [exfalso; apply (Hl x); simpl; auto|].
  simpl. destruct (choices (map f l)) as [|z zs] eqn:E2.
  - exfalso. apply IH; auto. intros x' Hx'. apply Hl. simpl; auto.
  - discriminate.
Qed.

Lemma succs_nonempty c : succs rules c <> [].
Proof.
  unfold succs. apply choices_nonempty. intros rb _. unfold nexts.
  destruct (actions rules c (fst rb) (snd rb)) eqn:E; [|discriminate].
  exfalso. eapply actions_nonempty; eauto.
Qed.

Fixpoint some_run (t : nat) : config :=
  match t with
  | O => init
  | S t' => hd [] (succs rules (some_run t'))
  end.

Theorem execution_exists : execution rules init some_run.
Proof.
  split; [reflexivity|]. intros t. simpl. apply succs_spec; [apply rules_ne|].
  destruct (succs rules (some_run t)) eqn:E; [exfalso; apply (succs_nonempty _ E)|]. simpl; auto.
Qed.
