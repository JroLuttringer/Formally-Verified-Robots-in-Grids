From Stdlib Require Import Bool List ZArith Lia.
From SplitV2 Require Import Model Rules Compute Routes.
Open Scope Z_scope.

Definition crossing y x : pair := (((x, y), Red), ((x+1, y), Blue)).
Definition departure y := crossing y 0.
Definition row w y (p : point) : Prop := 0 <= fst p < w /\ snd p = y.
Definition column h x (p : point) : Prop := fst p = x /\ 0 <= snd p < h.

Ltac prove_inside w h :=
  apply (proj2 (inside_spec w h _ ltac:(lia) ltac:(lia))); cbn [fst snd]; lia.

Lemma crossing_route w h y :
  3 <= w -> 1 <= y <= h-2 ->
  route w h (departure y) (crossing y (w-2)) (row w y).
Proof.
  intros Hw Hy. apply (route_path w h (crossing y) (w-2)); [lia| | |].
  - intros x Hx. unfold crossing.
    destruct (Z.eq_dec x 0); evaluate_round.
  - intros x Hx. unfold crossing, valid, no_swap; cbn [fst snd].
    repeat split; try prove_inside w h.
    + intros E. apply (f_equal (@fst Z Z)) in E. cbn [fst] in E. lia.
    + intros [E _]. apply (f_equal (@fst Z Z)) in E. cbn [fst] in E. lia.
  - intros [x r] [Hx Hr]. cbn [fst snd] in *. subst r.
    destruct (Z.eq_dec x (w-1)) as [->|H].
    + exists (w-2). split; [lia|right]. unfold crossing; cbn [fst snd]. f_equal; lia.
    + exists x. split; [lia|now left].
Qed.

Definition contact_wall w y : pair := (((w-1,y), Red), ((w-1,y-1), Blue)).

Lemma crossing_arrives w h y :
  3 <= w -> 1 <= y <= h-2 ->
  route w h (crossing y (w-2)) (contact_wall w y) (fun _ => False).
Proof.
  intros Hw Hy.
  eapply route_weaken; [apply route_round|contradiction].
  - unfold crossing, contact_wall. evaluate_round.
  - unfold crossing, valid; cbn [fst snd]. repeat split; try prove_inside w h.
    intros E. apply (f_equal (@fst Z Z)) in E. cbn [fst] in E. lia.
  - unfold crossing, contact_wall, no_swap; cbn [fst snd].
    intros [E _]. apply (f_equal (@fst Z Z)) in E. cbn [fst] in E. lia.
Qed.

Definition wall_walk w h y t : pair :=
  let a := h-1-y in let b := y-1 in
  (if t <=? a then ((w-1,y+t), Red) else ((w-1,2*(h-1)-y-t), Blue),
   if t <=? b then ((w-1,y-1-t), Blue) else ((w-1,t-y+1), Red)).

Lemma wall_walk_next w h y t :
  3 <= w -> 2 <= y <= h-2 -> 0 <= t < h-2 ->
  step rules w h (wall_walk w h y t) = wall_walk w h y (t+1).
Proof.
  intros Hw Hy Ht.
  destruct (Z.lt_trichotomy t (h-1-y)) as [Ha|[Ha|Ha]];
    destruct (Z.lt_trichotomy t (y-1)) as [Hb|[Hb|Hb]];
    destruct (Z.eq_dec t 0);
    try (exfalso; lia);
    unfold wall_walk; reduce_comparisons; evaluate_round.
Qed.

Lemma wall_walk_ordered w h y t :
  3 <= w -> 2 <= y <= h-2 -> 0 <= t <= h-2 ->
  let s := wall_walk w h y t in
  valid w h s /\ snd (fst (snd s)) < snd (fst (fst s)).
Proof.
  intros Hw Hy Ht. unfold wall_walk.
  destruct (t <=? h-1-y) eqn:Ha, (t <=? y-1) eqn:Hb;
    try apply Z.leb_le in Ha; try apply Z.leb_le in Hb;
    try apply Z.leb_gt in Ha; try apply Z.leb_gt in Hb;
    unfold valid; cbn zeta; cbn [fst snd];
    repeat split; try prove_inside w h; try lia;
    intros E; apply (f_equal (@snd Z Z)) in E; cbn [snd] in E; lia.
Qed.

Lemma wall_walk_route w h y :
  3 <= w -> 2 <= y <= h-2 ->
  route w h (contact_wall w y) (((w-1,h-y), Blue), ((w-1,h-1-y), Red))
    (column h (w-1)).
Proof.
  intros Hw Hy.
  assert (E0 : wall_walk w h y 0 = contact_wall w y).
  { unfold wall_walk, contact_wall. reduce_comparisons. repeat first [solve [lia] | progress f_equal]. }
  assert (E1 : wall_walk w h y (h-2) = (((w-1,h-y), Blue), ((w-1,h-1-y), Red))).
  { unfold wall_walk. reduce_comparisons. repeat first [solve [lia] | progress f_equal]. }
  rewrite <- E0, <- E1. apply route_path; [lia| | |].
  - intros t Ht. now apply wall_walk_next.
  - intros t Ht. destruct (wall_walk_ordered w h y t Hw Hy ltac:(lia)) as [Hvalid Horder].
    destruct (wall_walk_ordered w h y (t+1) Hw Hy ltac:(lia)) as [_ Horder'].
    split; [exact Hvalid|]. unfold no_swap. intros [E1' E2'].
    apply (f_equal (@snd Z Z)) in E1'. apply (f_equal (@snd Z Z)) in E2'. lia.
  - intros [x r] [Hx Hr]. cbn [fst snd] in *. subst x.
    destruct (Z_le_gt_dec y r).
    + exists (r-y). split; [lia|left].
      unfold wall_walk. reduce_comparisons. cbn [fst snd]. f_equal. lia.
    + exists (y-1-r). split; [lia|right].
      unfold wall_walk. reduce_comparisons. cbn [fst snd]. f_equal. lia.
Qed.

Lemma wall_leaves w h y :
  3 <= w -> 2 <= y <= h-2 ->
  route w h (((w-1,h-y), Blue), ((w-1,h-1-y), Red))
    (((w-2,h-y), Blue), ((w-1,h-y), Red)) (fun _ => False).
Proof.
  intros Hw Hy. eapply route_weaken; [apply route_round|contradiction].
  - evaluate_round.
  - unfold valid; cbn [fst snd]. repeat split; try prove_inside w h.
    intros E. apply (f_equal (@snd Z Z)) in E. cbn [snd] in E. lia.
  - unfold no_swap; cbn [fst snd]. intros [_ E]. apply (f_equal (@fst Z Z)) in E. cbn [fst] in E. lia.
Qed.

Theorem departure_next w h y :
  3 <= w -> 2 <= y <= h-2 ->
  route w h (departure y) (((w-2,h-y), Blue), ((w-1,h-y), Red))
    (fun p => row w y p \/ column h (w-1) p).
Proof.
  intros Hw Hy.
  eapply route_weaken.
  - eapply route_append; [apply crossing_route; lia|].
    eapply route_append; [apply crossing_arrives; lia|].
    eapply route_append; [apply wall_walk_route; lia|apply wall_leaves; lia].
  - firstorder.
Qed.
