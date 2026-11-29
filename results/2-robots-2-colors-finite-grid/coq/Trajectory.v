From Stdlib Require Import Bool List ZArith Lia PeanoNat.
From SplitV2 Require Import Model Rules Frames.
Import ListNotations.
Open Scope Z_scope.

Section Iteration.
Context {A : Type} (next : A -> A).

Fixpoint run (n : nat) (s : A) : A :=
  match n with O => s | S k => next (run k s) end.

Lemma run_add n m s : run (n + m) s = run m (run n s).
Proof.
  induction m as [|m IH].
  - now rewrite Nat.add_0_r.
  - now rewrite Nat.add_succ_r; cbn; rewrite IH.
Qed.

Lemma run_repeat n period s : run period s = s -> run (n * period) s = s.
Proof.
  intros H; induction n; cbn; [reflexivity|].
  rewrite Nat.add_comm, run_add, IHn. exact H.
Qed.
End Iteration.

Definition explores w h (s : pair) : Prop :=
  let f := step rules w h in
  (forall n, valid w h (run f n s) /\ no_swap (run f n s) (run f (S n) s)) /\
  (forall p n, inside w h p = true ->
    exists k, (n <= k)%nat /\ occupied (run f k s) p).

Definition round_okb w h (s t : pair) : bool :=
  let '(p, q) := (fst (fst s), fst (snd s)) in
  let '(p', q') := (fst (fst t), fst (snd t)) in
  inside w h p && inside w h q && negb (point_eqb p q) &&
  negb (point_eqb p q' && point_eqb q p').

Lemma round_okb_sound w h s t :
  round_okb w h s t = true -> valid w h s /\ no_swap s t.
Proof.
  unfold round_okb, valid, no_swap. rewrite !andb_true_iff, !negb_true_iff.
  intros [[[Hp Hq] Hdistinct] Hswap]. repeat split; auto.
  - intros E. now rewrite (proj2 (point_eqb_eq _ _) E) in Hdistinct.
  - intros [Ep Eq]. rewrite (proj2 (point_eqb_eq _ _) Ep),
      (proj2 (point_eqb_eq _ _) Eq) in Hswap. discriminate.
Qed.

Lemma periodic_explores w h s prefix period :
  let f := step rules w h in
  (0 < period)%nat ->
  run f (prefix + period) s = run f prefix s ->
  (forall n, (n < prefix + period)%nat ->
    valid w h (run f n s) /\ no_swap (run f n s) (run f (S n) s)) ->
  (forall p, inside w h p = true ->
    exists j, (j < period)%nat /\ occupied (run f (prefix + j) s) p) ->
  explores w h s.
Proof.
  cbn beta zeta. set (f := step rules w h).
  intros Hpos Hcycle Hsafe Hvisit.
  rewrite run_add in Hcycle.
  assert (Hperiod : forall q r, run f (prefix + q * period + r) s = run f (prefix + r) s).
  { intros q r. rewrite !run_add, (run_repeat _ _ _ _ Hcycle). reflexivity. }
  split.
  - intros n. destruct (Nat.lt_ge_cases n (prefix + period)) as [Hlt|Hge]; [auto|].
    set (k := (n - prefix)%nat).
    pose proof (Nat.div_mod k period ltac:(lia)) as E.
    pose proof (Nat.mod_upper_bound k period ltac:(lia)) as Hr.
    replace n with (prefix + k / period * period + k mod period)%nat by (unfold k in *; nia).
    rewrite Hperiod. replace (S (prefix + k / period * period + k mod period))
      with (prefix + k / period * period + S (k mod period))%nat by lia.
    rewrite Hperiod. replace (prefix + S (k mod period))%nat
      with (S (prefix + k mod period)) by lia. apply Hsafe. lia.
  - intros p n Hp. destruct (Hvisit p Hp) as [j [_ Hj]].
    exists (prefix + n * period + j)%nat. rewrite Hperiod. split; [nia|exact Hj].
Qed.
