From Stdlib Require Import Bool List ZArith Lia.
From SplitV2 Require Import Model Rules.
Import ListNotations.
Open Scope Z_scope.

Definition all_views : list view :=
  map (fun '(n, e, s, w) => (n, e, s, w))
    (list_prod (list_prod (list_prod cells cells) cells) cells).

Lemma turns_all r : In r turns.
Proof. destruct r; cbn; auto. Qed.

Lemma colors_all c : In c colors.
Proof. destruct c; cbn; auto. Qed.

Lemma cells_all c : In c cells.
Proof. destruct c as [| | []]; cbn; auto. Qed.

Lemma all_views_complete v : In v all_views.
Proof.
  destruct v as [[[n e] s] w]. apply in_map_iff.
  exists (n, e, s, w). split; [reflexivity|].
  repeat rewrite in_prod_iff. auto using cells_all.
Qed.

Definition rotate_robot r (s : robot) : robot := (rotate r (fst s), snd s).
Definition robot_eqb (a b : robot) : bool :=
  point_eqb (fst a) (fst b) && color_eqb (snd a) (snd b).

Lemma robot_eqb_eq a b : robot_eqb a b = true <-> a = b.
Proof.
  destruct a as [p []], b as [q []]; unfold robot_eqb; cbn [fst snd color_eqb];
    rewrite andb_true_iff, point_eqb_eq; intuition congruence.
Qed.

Lemma decide_rotates r c v :
  decide rules c (rotate_view r v) = rotate_robot r (decide rules c v).
Proof.
  assert (H : forallb (fun k => forallb (fun c => forallb (fun v =>
      robot_eqb (decide rules c (rotate_view k v))
        (rotate_robot k (decide rules c v))) all_views) colors) turns = true)
    by (vm_compute; reflexivity).
  apply robot_eqb_eq.
  apply forallb_forall with (x := r) in H; [|apply turns_all].
  apply forallb_forall with (x := c) in H; [|apply colors_all].
  now apply forallb_forall with (x := v) in H; [|apply all_views_complete].
Qed.

(* For this table, rule order does not affect the outcome. *)
Lemma all_matches_agree c v r k :
  In (r,k) (list_prod rules turns) -> matches c v (r,k) = true ->
  decide rules c v = (rotate k (displacement r), new_color r).
Proof.
  assert (Checked : forallb (fun c => forallb (fun v =>
    forallb (fun rk =>
      if matches c v rk then
        robot_eqb (decide rules c v)
          (rotate (snd rk) (displacement (fst rk)), new_color (fst rk))
      else true) (list_prod rules turns)) all_views) colors = true)
    by (vm_compute; reflexivity).
  intros Hin Hmatches.
  apply forallb_forall with (x := c) in Checked; [|apply colors_all].
  apply forallb_forall with (x := v) in Checked; [|apply all_views_complete].
  apply forallb_forall with (x := (r,k)) in Checked; [|exact Hin].
  cbn beta in Checked. rewrite Hmatches in Checked.
  now apply robot_eqb_eq.
Qed.

Lemma between_spec a b x :
  between a b x = true <-> (a <= x <= b) \/ (b <= x <= a).
Proof.
  unfold between. rewrite orb_true_iff, !andb_true_iff, !Z.leb_le. tauto.
Qed.

Lemma between_add a b x t : between (a + t) (b + t) (x + t) = between a b x.
Proof.
  apply eq_true_iff_eq. rewrite !between_spec. lia.
Qed.

Lemma between_neg a b x : between (-a) (-b) (-x) = between a b x.
Proof.
  apply eq_true_iff_eq. rewrite !between_spec. lia.
Qed.

Definition frame (r : turn) (t p : point) : point := plus (rotate r p) t.

Lemma rotate_inverse r p : rotate (inverse r) (rotate r p) = p.
Proof. destruct r, p; cbn; f_equal; lia. Qed.

Lemma frame_shift r t p d : frame r t (plus p d) = plus (frame r t p) (rotate r d).
Proof.
  destruct r, t, p, d; unfold frame, plus, rotate; cbn; f_equal; lia.
Qed.

Lemma frame_eqb r t p q : point_eqb (frame r t p) (frame r t q) = point_eqb p q.
Proof.
  apply eq_true_iff_eq. rewrite !point_eqb_eq.
  destruct r, t, p, q; unfold frame, plus, rotate; cbn; split; intros H; inversion H; f_equal; lia.
Qed.

Lemma in_corners_frame r t a b p :
  in_corners (frame r t a) (frame r t b) (frame r t p) = in_corners a b p.
Proof.
  destruct r, t, a, b, p; unfold in_corners, frame, plus, rotate; cbn [fst snd];
  rewrite !between_add, ?between_neg; try reflexivity; apply andb_comm.
Qed.

Lemma cell_at_frame r t a b other q :
  cell_at (frame r t a) (frame r t b) (frame r t (fst other), snd other)
    (frame r t q) = cell_at a b other q.
Proof. unfold cell_at. cbn [fst snd]. now rewrite in_corners_frame, frame_eqb. Qed.

Lemma observe_frame r t a b p other :
  observe (frame r t a) (frame r t b) (frame r t p) (frame r t (fst other), snd other)
  = rotate_view r (observe a b p other).
Proof.
  unfold observe. destruct r;
    repeat match goal with
    | |- context [cell_at (frame ?k ?t ?a) (frame ?k ?t ?b)
          (frame ?k ?t (fst ?other), snd ?other) (plus (frame ?k ?t ?p) ?d)] =>
      let d' := eval vm_compute in (rotate (inverse k) d) in
      replace d with (rotate k d') by reflexivity;
      rewrite <- frame_shift, cell_at_frame
    end; reflexivity.
Qed.
