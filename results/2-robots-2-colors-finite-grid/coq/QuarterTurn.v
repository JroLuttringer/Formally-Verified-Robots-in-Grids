From Stdlib Require Import Bool ZArith Lia.
From SplitV2 Require Import Model Rules Frames Trajectory.
Open Scope Z_scope.

Definition quarter h := frame R90 (h - 1, 0).
Definition quarter_robot h (r : robot) : robot := (quarter h (fst r), snd r).
Definition quarter_pair h (s : pair) : pair := (quarter_robot h (fst s), quarter_robot h (snd s)).

Lemma quarter_position h x y : quarter h (x, y) = (h - 1 - y, x).
Proof. unfold quarter, frame, plus, rotate; cbn [fst snd]. f_equal; lia. Qed.

Lemma quarter_injective h p q : quarter h p = quarter h q -> p = q.
Proof.
  intros H. apply (proj1 (point_eqb_eq _ _)). unfold quarter in H.
  rewrite <- (frame_eqb R90 (h - 1, 0)), H. now apply point_eqb_eq.
Qed.

Lemma quarter_corners w h p :
  in_corners (quarter h stay) (quarter h (corner w h)) p = inside h w p.
Proof.
  destruct p as [x y]. unfold corner, stay, inside.
  rewrite !quarter_position.
  replace (h - 1 - (h - 1)) with 0 by lia.
  replace (h - 1 - 0) with (h - 1) by lia.
  unfold in_corners; cbn [fst snd].
  assert (E : between (h - 1) 0 x = between 0 (h - 1) x)
    by (apply eq_true_iff_eq; rewrite !between_spec; tauto).
  now rewrite E.
Qed.

Lemma quarter_inside w h p : inside h w (quarter h p) = inside w h p.
Proof.
  rewrite <- quarter_corners. apply in_corners_frame.
Qed.

Lemma quarter_move w h r other :
  move_robot rules h w (quarter_robot h r) (quarter_robot h other) =
  quarter_robot h (move_robot rules w h r other).
Proof.
  destruct r as [p c], other as [q d].
  unfold move_robot, quarter_robot. cbn [fst snd].
  assert (E : observe stay (corner h w) (quarter h p) (quarter h q, d)
      = rotate_view R90 (observe stay (corner w h) p (q, d))).
  { rewrite <- (observe_frame R90 (h - 1, 0) stay (corner w h) p (q, d)).
    unfold observe, cell_at. fold (quarter h).
    now rewrite !quarter_corners. }
  rewrite E, decide_rotates. destruct (decide _ _ _) as [delta col].
  unfold rotate_robot, quarter. cbn [fst snd].
  now rewrite frame_shift.
Qed.

Lemma quarter_step w h s :
  step rules h w (quarter_pair h s) = quarter_pair h (step rules w h s).
Proof. unfold step, quarter_pair; cbn [fst snd]. now rewrite !quarter_move. Qed.

Lemma quarter_run w h n s :
  run (step rules h w) n (quarter_pair h s) =
  quarter_pair h (run (step rules w h) n s).
Proof. induction n; cbn [run]; [reflexivity|now rewrite IHn, quarter_step]. Qed.

Lemma quarter_explores w h s :
  explores w h s -> explores h w (quarter_pair h s).
Proof.
  intros [Hsafe Hvisit]; split.
  - intros n. rewrite !quarter_run.
    specialize (Hsafe n) as [[Hp [Hq Hd]] Hswap].
    unfold valid, no_swap, quarter_pair, quarter_robot in *.
    cbn [fst snd] in *. rewrite !quarter_inside.
    repeat split; auto.
    + intros H. apply Hd, (quarter_injective h), H.
    + intros [H1 H2]. apply Hswap. split; apply (quarter_injective h); assumption.
  - intros [x y] n Hxy.
    set (p := (y, h - 1 - x)).
    assert (E : quarter h p = (x, y)).
    { unfold p. rewrite quarter_position. f_equal. lia. }
    rewrite <- E, quarter_inside in Hxy.
    destruct (Hvisit p n Hxy) as [k [Hk Hv]].
    exists k; split; [exact Hk|]. rewrite quarter_run.
    unfold occupied, quarter_pair, quarter_robot in *; cbn [fst snd] in *.
    rewrite <- E. destruct Hv as [Hv|Hv]; [left|right]; now rewrite <- Hv.
Qed.
