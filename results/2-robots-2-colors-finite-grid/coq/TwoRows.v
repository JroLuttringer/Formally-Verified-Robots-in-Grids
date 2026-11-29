From Stdlib Require Import Bool List ZArith Lia.
From SplitV2 Require Import Model Rules Trajectory Compute.
Open Scope Z_scope.

Definition two_rows_state (w t : Z) : pair :=
  if t =? 0 then (((0, 0), Blue), ((1, 1), Red))
  else if t =? 1 then (((1, 0), Red), ((0, 1), Red))
  else if t <? w then (((t, 0), Red), ((t - 1, 1), Blue))
  else if t =? w then (((w - 2, 0), Blue), ((w - 1, 1), Blue))
  else (((2 * w - 2 - t, 0), Blue), ((2 * w - 1 - t, 1), Red)).

Lemma two_rows_next w t : 3 <= w -> 0 <= t < 2 * w - 2 ->
  step rules w 2 (two_rows_state w t) = two_rows_state w (t + 1).
Proof.
  intros Hw Ht.
  assert (t = 0 \/ t = 1 \/ 2 <= t < w - 1 \/ t = w - 1 \/ t = w \/ w < t) as Cases by lia.
  destruct Cases as [H|[H|[H|[H|[H|H]]]]];
    unfold two_rows_state; reduce_comparisons; evaluate_round.
Qed.

Lemma two_rows_valid w t : 3 <= w -> 0 <= t <= 2 * w - 2 ->
  valid w 2 (two_rows_state w t).
Proof.
  intros Hw Ht.
  assert (t = 0 \/ t = 1 \/ 2 <= t < w \/ t = w \/ w < t) as Cases by lia.
  destruct Cases as [H|[H|[H|[H|H]]]]; unfold two_rows_state; reduce_comparisons;
    unfold valid; cbn [fst snd];
    repeat split; try (apply (proj2 (inside_spec w 2 _ ltac:(lia) ltac:(lia))); cbn [fst snd]; lia);
    discriminate.
Qed.

Lemma two_rows_levels w t :
  snd (fst (fst (two_rows_state w t))) = 0 /\
  snd (fst (snd (two_rows_state w t))) = 1.
Proof.
  unfold two_rows_state.
  destruct (t =? 0), (t =? 1), (t <? w), (t =? w); split; reflexivity.
Qed.

Lemma two_rows_run w n : 3 <= w -> Z.of_nat n <= 2 * w - 2 ->
  run (step rules w 2) n (two_rows_state w 0) = two_rows_state w (Z.of_nat n).
Proof.
  intros Hw. induction n as [|n IH]; intros Hn; [reflexivity|].
  cbn [run]. rewrite IH by lia. rewrite two_rows_next by lia.
  f_equal. lia.
Qed.

Lemma two_rows_explores w : 3 <= w -> explores w 2 (two_rows_state w 0).
Proof.
  intros Hw. set (period := Z.to_nat (2 * w - 2)).
  assert (Hp : Z.of_nat period = 2 * w - 2) by (unfold period; lia).
  apply (periodic_explores _ _ _ 0 period).
  - lia.
  - cbn [Nat.add]. rewrite two_rows_run by lia.
    rewrite Hp. unfold two_rows_state. reduce_comparisons; cbn [run].
    repeat first [solve [lia] | progress f_equal].
  - cbn [Nat.add]. intros n Hn. rewrite !two_rows_run by lia.
    split; [apply two_rows_valid; lia|].
    unfold no_swap. intros [E _].
    pose proof (two_rows_levels w (Z.of_nat n)) as [E0 _].
    pose proof (two_rows_levels w (Z.of_nat (S n))) as [_ E1].
    apply (f_equal (@snd Z Z)) in E. lia.
  - cbn [Nat.add]. intros [x y] Hxy.
    apply (proj1 (inside_spec w 2 (x, y) ltac:(lia) ltac:(lia))) in Hxy.
    change (0 <= x < w /\ 0 <= y < 2) in Hxy.
    assert (y = 0 \/ y = 1) as [->| ->] by lia.
    + exists (Z.to_nat x). split; [lia|].
      rewrite two_rows_run by lia.
      rewrite Z2Nat.id by lia.
      left. unfold two_rows_state.
      assert (x = 0 \/ x = 1 \/ 2 <= x < w) as [H|[H|H]] by lia;
        reduce_comparisons; cbn [fst snd]; f_equal; lia.
    + exists (Z.to_nat (x + 1)). split; [lia|].
      rewrite two_rows_run by lia.
      rewrite Z2Nat.id by lia.
      right. unfold two_rows_state.
      assert (x = 0 \/ 1 <= x < w - 1 \/ x = w - 1) as [H|[H|H]] by lia;
        reduce_comparisons; cbn [fst snd]; f_equal; lia.
Qed.

Definition square_start : pair := (((0, 0), Red), ((1, 1), Red)).

Lemma two_by_two_explores : explores 2 2 square_start.
Proof.
  apply (periodic_explores 2 2 square_start 0 2); [lia|reflexivity| |].
  - intros [|[|n]] Hn; try lia; apply round_okb_sound; reflexivity.
  - intros [x y] Hin.
    apply (proj1 (inside_spec 2 2 (x,y) ltac:(lia) ltac:(lia))) in Hin.
    cbn [fst snd] in Hin.
    assert (x = 0 \/ x = 1) as [->| ->] by lia;
      assert (y = 0 \/ y = 1) as [->| ->] by lia.
    + exists 0%nat. split; [lia|now left].
    + exists 1%nat. split; [lia|now left].
    + exists 1%nat. split; [lia|now right].
    + exists 0%nat. split; [lia|now right].
Qed.
