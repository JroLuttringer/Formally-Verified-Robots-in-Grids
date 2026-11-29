From Stdlib Require Import ZArith Lia.
Require Import Pactole.Setting Pactole.Util.Fin Pactole.Spaces.Grid Pactole.Models.NoByzantine.
From SplitV2 Require Import Model Rules Frames PactoleModel.
Open Scope Z_scope.

Remove Hints eq_setoid : typeclass_instances.

Definition orientation (a : angle) : turn :=
  match a with angle0 => R0 | angle1 => R90 | angle2 => R180 | angle3 => R270 end.

Lemma frame_choice_spec (t : point) (a : angle) p :
  frame_choice_bijection (t, a) p =
  frame (orientation a) (rotate (orientation a) t) p.
Proof.
  destruct a, t, p; unfold frame, plus; cbn; f_equal; lia.
Qed.

Definition transform (f : point -> point) (s : state) : state :=
  (f (state_pos s), f (snd (fst (fst s))), f (snd (fst s)), snd s).

Lemma local_program r t a b self other :
  program (transform (frame r t) (state_at a b self),
           observe (frame r t a) (frame r t b) (frame r t (fst self))
             (frame r t (fst other), snd other)) =
  let '(d, new) := decide rules (snd self) (observe a b (fst self) other) in
  transform (frame r t) (state_at a b (plus (fst self) d, new)).
Proof.
  destruct self as [p c].
  unfold program, transform, state_at, state_pos. cbn [fst snd].
  rewrite observe_frame, decide_rotates.
  destruct (decide _ _ _) as [d new].
  unfold rotate_robot. cbn [fst snd].
  now rewrite frame_shift.
Qed.

Lemma encode_first w h s :
  encode w h s (Good first) = state_at stay (corner w h) (fst s).
Proof. reflexivity. Qed.

Lemma encode_second w h s :
  encode w h s (Good second) = state_at stay (corner w h) (snd s).
Proof. reflexivity. Qed.

Lemma first_observes_other r t w h s :
  observe_config (fun id => transform (frame r t) (encode w h s id))
    (transform (frame r t) (encode w h s (Good first))) =
  (transform (frame r t) (state_at stay (corner w h) (fst s)),
   observe (frame r t stay) (frame r t (corner w h)) (frame r t (fst (fst s)))
     (frame r t (fst (snd s)), snd (snd s))).
Proof.
  unfold observe_config. rewrite !encode_first, !encode_second.
  unfold transform, state_at, state_pos.
  cbn [fst snd]. rewrite frame_eqb.
  rewrite (proj2 (point_eqb_eq _ _) eq_refl). reflexivity.
Qed.

Lemma second_observes_other r t w h s :
  fst (fst s) <> fst (snd s) ->
  observe_config (fun id => transform (frame r t) (encode w h s id))
    (transform (frame r t) (encode w h s (Good second))) =
  (transform (frame r t) (state_at stay (corner w h) (snd s)),
   observe (frame r t stay) (frame r t (corner w h)) (frame r t (fst (snd s)))
     (frame r t (fst (fst s)), snd (fst s))).
Proof.
  destruct s as [[p c] [q d]]. cbn [fst snd]. intros H.
  unfold observe_config. rewrite !encode_first, !encode_second.
  unfold transform, state_at, state_pos.
  cbn [fst snd]. rewrite frame_eqb.
  assert (E : point_eqb q p = false).
  { destruct (point_eqb q p) eqn:Heq; [|reflexivity].
    apply point_eqb_eq in Heq. symmetry in Heq. contradiction. }
  now rewrite E.
Qed.

Lemma transform_inverse (f : Bijection.bijection node) (s : state) :
  transform (Bijection.retraction f) (transform f s) = s.
Proof.
  destruct s as [[[p a] b] c]. unfold transform, state_pos; cbn [fst snd].
  assert (E : forall x, Bijection.retraction f (f x) = x)
    by (intros x; exact (Bijection.retraction_section f x)).
  now rewrite !E.
Qed.

Lemma observe_config_ext cfg cfg' s s' :
  cfg (Good first) = cfg' (Good first) ->
  cfg (Good second) = cfg' (Good second) ->
  s = s' -> observe_config cfg s = observe_config cfg' s'.
Proof.
  intros Hfirst Hsecond ->. destruct s' as [[[p a] b] c].
  unfold observe_config. now rewrite Hfirst, Hsecond.
Qed.

Lemma round_encoded w h s da :
  FSYNC_da da -> valid w h s ->
  forall id, round split_v2 da (encode w h s) id = encode w h (step rules w h s) id.
Proof.
  intros Hsync [_ [_ Hdistinct]] [g|b]; [|exact (False_rect _ (no_byz_fun b))].
  unfold round. rewrite Hsync.
  generalize (change_frame da (encode w h s) g). intros [t a].
  set (f := frame_choice_bijection (t, a)).
  change (transform (Bijection.retraction f) (program
      (observe_config (fun id => transform f (encode w h s id))
                       (transform f (encode w h s (Good g))))) = encode w h (step rules w h s) (Good g)).
  assert (Hf : forall p, f p = frame (orientation a) (rotate (orientation a) t) p)
    by apply frame_choice_spec.
  assert (Htransform : forall s, transform f s =
    transform (frame (orientation a) (rotate (orientation a) t)) s).
  { intros [[[p lo] hi] c]. unfold transform, state_pos; cbn [fst snd]. now rewrite !Hf. }
  pose (fr := frame (orientation a) (rotate (orientation a) t)).
  assert (Hobs : observe_config (fun id => transform f (encode w h s id))
                         (transform f (encode w h s (Good g))) =
                  observe_config (fun id => transform fr (encode w h s id))
                         (transform fr (encode w h s (Good g)))).
  { apply observe_config_ext; apply Htransform. }
  rewrite Hobs. unfold fr.
  destruct (good_cases g) as [-> | ->]; destruct s as [[p c] [q col]].
  - rewrite first_observes_other.
    rewrite local_program.
    rewrite encode_first. unfold step, move_robot.
    cbn [fst snd]. destruct (decide rules c (observe stay (corner w h) p (q, col))).
    now rewrite <- Htransform, transform_inverse.
  - rewrite second_observes_other by exact Hdistinct.
    rewrite local_program.
    rewrite encode_second. unfold step, move_robot.
    cbn [fst snd]. destruct (decide rules col (observe stay (corner w h) q (p, c))).
    now rewrite <- Htransform, transform_inverse.
Qed.

Lemma round_encoded_fun w h s da :
  FSYNC_da da -> valid w h s ->
  round split_v2 da (encode w h s) == encode w h (step rules w h s).
Proof.
  intros Hsync Hvalid id. rewrite (round_encoded _ _ _ _ Hsync Hvalid id).
  reflexivity.
Qed.
