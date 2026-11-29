From Stdlib Require Import Bool ZArith Lia Ring.
From SplitV2 Require Import Model Rules Compute Routes Sweeps.
Open Scope Z_scope.

(* A single walker moves from 0 to its limit, then back to 0, repeatedly. *)
Definition residue limit t := t mod (2*limit).
Definition walker limit t : Z * bool :=
  let r := residue limit t in
  if r =? 0 then (0, false)
  else if r <=? limit then (r, true) else (2*limit-r, false).

Definition advance limit (s : Z * bool) : Z * bool :=
  let '(x, outward) := s in
  if x =? 0 then (1, true)
  else if x =? limit then (limit-1, false)
  else if outward then (x+1, true) else (x-1, false).

Lemma residue_range l t : 0 < l -> 0 <= residue l t < 2*l.
Proof. intros H. apply Z.mod_pos_bound; lia. Qed.

Lemma residue_id l t : 0 <= t < 2*l -> residue l t = t.
Proof. apply Z.mod_small. Qed.

Lemma residue_succ l t : 0 < l ->
  residue l (t+1) = if residue l t + 1 <? 2*l then residue l t + 1 else 0.
Proof.
  intros Hl. pose proof (residue_range l t Hl) as Hr. unfold residue in *.
  rewrite <- Z.add_mod_idemp_l by lia.
  destruct (t mod (2*l) + 1 <? 2*l) eqn:E.
  - apply Z.ltb_lt in E. apply Z.mod_small. lia.
  - apply Z.ltb_ge in E.
    replace (t mod (2*l) + 1) with (2*l) by lia. apply Z.mod_same; lia.
Qed.

Lemma walker_next l t : 2 <= l -> walker l (t+1) = advance l (walker l t).
Proof.
  intros Hl. pose proof (residue_range l t ltac:(lia)) as Hr.
  unfold walker. rewrite residue_succ by lia.
  set (r := residue l t) in *.
  assert (r = 0 \/ 1 <= r < l \/ r = l \/ l < r < 2*l-1 \/ r = 2*l-1)
    as [H|[H|[H|[H|H]]]] by lia;
    unfold advance; reduce_comparisons; cbn [fst snd];
    repeat first [solve [lia] | progress f_equal].
Qed.

Lemma walker_range l t : 0 < l ->
  0 <= fst (walker l t) <= l.
Proof.
  intros Hl. pose proof (residue_range l t Hl) as Hr. unfold walker.
  destruct (residue l t =? 0) eqn:E, (residue l t <=? l) eqn:F;
    try apply Z.eqb_eq in E; try apply (proj1 (Z.leb_le _ _)) in F; try apply (proj1 (Z.leb_gt _ _)) in F;
    cbn [fst]; lia.
Qed.

Lemma walker_same_parity l t : 0 < l ->
  exists k, fst (walker l t) = t+2*k.
Proof.
  intros Hl. unfold walker. pose proof (Z.div_mod t (2*l) ltac:(lia)) as H.
  change (t = 2*l*(t/(2*l))+residue l t) in H.
  destruct (residue l t =? 0) eqn:E.
  - apply Z.eqb_eq in E. exists (-l*(t/(2*l))). cbn [fst]. nia.
  - destruct (residue l t <=? l).
    + exists (-l*(t/(2*l))). cbn [fst]. nia.
    + exists (l - l*(t/(2*l)) - residue l t). cbn [fst]. nia.
Qed.

Lemma walker_colour_at_ends l t : 0 < l ->
  (fst (walker l t) = 0 -> snd (walker l t) = false) /\
  (fst (walker l t) = l -> snd (walker l t) = true).
Proof.
  intros Hl. pose proof (residue_range l t Hl) as Hr. unfold walker.
  destruct (residue l t =? 0) eqn:E.
  - cbn [fst snd]. split; intros; [reflexivity|exfalso; lia].
  - apply (proj1 (Z.eqb_neq _ _)) in E.
    destruct (residue l t <=? l) eqn:F.
    + cbn [fst snd]. split; intros; [contradiction|reflexivity].
    + apply (proj1 (Z.leb_gt _ _)) in F. cbn [fst snd].
      split; intros; [reflexivity|exfalso; lia].
Qed.

Definition bounce_state w h t : pair :=
  let '(u, a) := walker (h-1) (t+1) in
  let '(v, b) := walker (w-1) t in
  (((w-1,u), if a then Red else Blue),
   ((w-1-v,0), if (t =? 0) || b then Blue else Red)).

Definition distance w h t :=
  fst (walker (h-1) (t+1)) + fst (walker (w-1) t).

Lemma distance_nonzero w h t : 3 <= w -> 3 <= h -> distance w h t <> 0.
Proof.
  intros Hw Hh. unfold distance.
  destruct (walker_same_parity (h-1) (t+1) ltac:(lia)) as [a ->].
  destruct (walker_same_parity (w-1) t ltac:(lia)) as [b ->].
  lia.
Qed.

Lemma bounce_valid w h t : 3 <= w -> 3 <= h -> valid w h (bounce_state w h t).
Proof.
  intros Hw Hh.
  pose proof (walker_range (h-1) (t+1) ltac:(lia)) as Ha.
  pose proof (walker_range (w-1) t ltac:(lia)) as Hb.
  pose proof (distance_nonzero w h t Hw Hh) as Hd.
  unfold distance in Hd. unfold bounce_state.
  destruct (walker (h-1) (t+1)), (walker (w-1) t).
  unfold valid; cbn [fst snd] in *. repeat split; try prove_inside w h.
  intros E. injection E. lia.
Qed.

Lemma bounce_no_swap w h t : 3 <= w -> 3 <= h ->
  no_swap (bounce_state w h t) (bounce_state w h (t+1)).
Proof.
  intros Hw Hh. pose proof (distance_nonzero w h t Hw Hh) as Hd.
  unfold no_swap, bounce_state, distance in *.
  destruct (walker (h-1) (t+1)), (walker (w-1) t),
    (walker (h-1) (t+1+1)), (walker (w-1) (t+1)).
  cbn [fst snd] in *. intros [E1 E2].
  injection E1; injection E2; lia.
Qed.

Lemma first_bounce_step w h : 3 <= w -> 3 <= h ->
  bounce_state w h 0 = contact_wall w 1 /\
  step rules w h (bounce_state w h 0) = bounce_state w h 1.
Proof.
  intros Hw Hh. unfold bounce_state, walker. rewrite !residue_id by lia.
  reduce_comparisons; cbn [andb orb].
  unfold contact_wall. split; [solve [repeat first [solve [lia] | progress f_equal]]|].
  evaluate_round.
Qed.

Definition vertical_robot (w u : Z) (a : bool) : robot := ((w-1,u), if a then Red else Blue).
Definition horizontal_robot (w v : Z) (b : bool) : robot := ((w-1-v,0), if b then Blue else Red).

Lemma vertical_move w h u v a b :
  3 <= w -> 3 <= h -> 0 <= u <= h-1 -> 0 <= v <= w-1 -> 2 <= u+v ->
  (u = 0 -> a = false) -> (u = h-1 -> a = true) ->
  move_robot rules w h (vertical_robot w u a) (horizontal_robot w v b) =
  let '(next, tag) := advance (h-1) (u, a) in vertical_robot w next tag.
Proof.
  intros Hw Hh Hu Hv Hfar Hbottom Htop.
  destruct (Z.eq_dec u 0), (Z.eq_dec u (h-1)), a, b;
    try (exfalso; solve [congruence]);
    try (exfalso; lia);
    unfold vertical_robot, horizontal_robot, advance; reduce_comparisons; evaluate_move.
Qed.

Lemma horizontal_move w h u v a b :
  3 <= w -> 3 <= h -> 0 <= u <= h-1 -> 0 <= v <= w-1 -> 2 <= u+v ->
  (v = 0 -> b = false) -> (v = w-1 -> b = true) ->
  move_robot rules w h (horizontal_robot w v b) (vertical_robot w u a) =
  let '(next, tag) := advance (w-1) (v, b) in horizontal_robot w next tag.
Proof.
  intros Hw Hh Hu Hv Hfar Hnear Hfarend.
  destruct (Z.eq_dec v 0), (Z.eq_dec v (w-1)), a, b;
    try (exfalso; solve [congruence]);
    try (exfalso; lia);
    unfold vertical_robot, horizontal_robot, advance; reduce_comparisons; evaluate_move.
Qed.

Lemma bounce_next w h t :
  3 <= w -> 3 <= h -> 0 <= t -> (0 < t -> distance w h t <> 1) ->
  step rules w h (bounce_state w h t) = bounce_state w h (t+1).
Proof.
  intros Hw Hh Ht Hclear. destruct (Z.eq_dec t 0) as [->|Hnz].
  { exact (proj2 (first_bounce_step w h Hw Hh)). }
  pose proof (walker_range (h-1) (t+1) ltac:(lia)) as Ha.
  pose proof (walker_range (w-1) t ltac:(lia)) as Hb.
  pose proof (walker_colour_at_ends (h-1) (t+1) ltac:(lia)) as [Ha0 HaL].
  pose proof (walker_colour_at_ends (w-1) t ltac:(lia)) as [Hb0 HbL].
  specialize (Hclear ltac:(lia)). pose proof (distance_nonzero w h t Hw Hh) as Hd.
  unfold distance in *. unfold bounce_state.
  rewrite (walker_next (h-1) (t+1)), (walker_next (w-1) t) by lia.
  destruct (walker (h-1) (t+1)) as [u a], (walker (w-1) t) as [v b].
  cbn [fst snd] in *. reduce_comparisons. cbn [orb].
  unfold step; cbn [fst snd].
  fold (vertical_robot w u a) (horizontal_robot w v b).
  rewrite vertical_move, horizontal_move by (auto; lia).
  now destruct (advance (h-1) (u,a)), (advance (w-1) (v,b)).
Qed.

Lemma residue_prev_zero l t : 0 < l -> residue l t = 0 ->
  residue l (t-1) = 2*l-1.
Proof.
  intros Hl H. replace t with (t-1+1) in H at 1 by lia.
  rewrite residue_succ in H by lia.
  pose proof (residue_range l (t-1) Hl).
  destruct (residue l (t-1) + 1 <? 2*l) eqn:E;
    [apply Z.ltb_lt in E|apply Z.ltb_ge in E]; lia.
Qed.

Lemma residue_prev_one l t : 0 < l -> residue l t = 1 ->
  residue l (t-1) = 0.
Proof.
  intros Hl H. replace t with (t-1+1) in H at 1 by lia.
  rewrite residue_succ in H by lia.
  destruct (residue l (t-1) + 1 <? 2*l); lia.
Qed.

Lemma walker_at_zero l t : 0 < l -> fst (walker l t) = 0 <-> residue l t = 0.
Proof.
  intros Hl. pose proof (residue_range l t Hl) as Hr. unfold walker.
  destruct (residue l t =? 0) eqn:E;
    [apply (proj1 (Z.eqb_eq _ _)) in E; cbn [fst]; tauto|apply (proj1 (Z.eqb_neq _ _)) in E].
  destruct (residue l t <=? l); cbn [fst]; lia.
Qed.

Lemma walker_at_one l t : 2 <= l ->
  fst (walker l t) = 1 <-> residue l t = 1 \/ residue l t = 2*l-1.
Proof.
  intros Hl. pose proof (residue_range l t ltac:(lia)) as Hr. unfold walker.
  destruct (residue l t =? 0) eqn:E;
    [apply Z.eqb_eq in E|apply Z.eqb_neq in E].
  all: destruct (residue l t <=? l) eqn:F;
    [apply Z.leb_le in F|apply Z.leb_gt in F]; cbn [fst]; lia.
Qed.

Lemma walker_at_residue l t :
  0 < residue l t <= l -> walker l t = (residue l t, true).
Proof. intros Hr. unfold walker. reduce_comparisons. reflexivity. Qed.

Lemma walker_ascending l t : 1 <= t <= l -> walker l t = (t, true).
Proof.
  intros H. pose proof (residue_id l t ltac:(lia)) as E.
  rewrite walker_at_residue, E; [reflexivity|lia].
Qed.

Lemma bounce_hit_exists w h : 3 <= w -> 3 <= h ->
  exists t, 0 < t /\ distance w h t = 1.
Proof.
  intros Hw Hh.
  set (a := h-1). set (b := w-1).
  assert (Ha : 2 <= a) by (unfold a; lia).
  assert (Hb : 2 <= b) by (unfold b; lia).
  exists (2*a*b-1). split; [nia|].
  unfold distance. fold a b.
  assert (A : residue a (2*a*b-1+1) = 0).
  { unfold residue. replace (2*a*b-1+1) with (0+b*(2*a)) by ring.
    rewrite Z.mod_add by lia. apply Z.mod_0_l; lia. }
  assert (B : residue b (2*a*b-1) = 2*b-1).
  { unfold residue. replace (2*a*b-1) with ((2*b-1)+(a-1)*(2*b)) by ring.
    rewrite Z.mod_add by lia. apply Z.mod_small; lia. }
  unfold walker. rewrite A, B. reduce_comparisons. cbn [fst]. lia.
Qed.

Lemma least_in_prefix (P : nat -> Prop) (decide_P : forall n, {P n} + {~P n}) n :
  (exists k, (k <= n)%nat /\ P k /\ forall j, (j < k)%nat -> ~ P j) \/
  (forall k, (k <= n)%nat -> ~P k).
Proof.
  induction n as [|n [IH|IH]].
  - destruct (decide_P O) as [H|H].
    + left. exists O. repeat split; auto; lia.
    + right. intros k Hk. assert (k = 0)%nat by lia. now subst.
  - left. destruct IH as [k [Hk H]]. exists k. split; [lia|exact H].
  - destruct (decide_P (S n)) as [H|H].
    + left. exists (S n). split; [lia|]. split; [exact H|].
      intros j Hj. apply IH. lia.
    + right. intros k Hk. destruct (Nat.eq_dec k (S n)) as [->|Hneq]; [exact H|].
      apply IH. lia.
Qed.

Lemma first_contact w h : 3 <= w -> 3 <= h ->
  exists t, 0 < t /\ distance w h t = 1 /\
    forall j, 0 < j < t -> distance w h j <> 1.
Proof.
  intros Hw Hh. destruct (bounce_hit_exists w h Hw Hh) as [t [Ht E]].
  pose (P n := distance w h (Z.of_nat n+1) = 1).
  assert (P (Z.to_nat (t-1))).
  { unfold P. rewrite Z2Nat.id by lia. replace (t-1+1) with t by lia. exact E. }
  destruct (least_in_prefix P (fun n => Z.eq_dec (distance w h (Z.of_nat n+1)) 1)
    (Z.to_nat (t-1))) as [[k [Hk [Hit First]]]|None]; [|now apply (None _ (Nat.le_refl _)) in H].
  exists (Z.of_nat k+1). repeat split; try lia; [exact Hit|].
  intros j Hj. specialize (First (Z.to_nat (j-1)) ltac:(lia)).
  unfold P in First. rewrite Z2Nat.id in First by lia.
  replace (j-1+1) with j in First by lia. exact First.
Qed.

Lemma first_contact_after_one w h t : 3 <= w -> 3 <= h ->
  0 < t -> distance w h t = 1 -> 1 < t.
Proof.
  intros Hw Hh Ht Hd.
  destruct (Z.eq_dec t 1); [subst t|lia].
  unfold distance in Hd.
  rewrite !walker_ascending in Hd by lia. cbn [fst] in Hd. lia.
Qed.

Definition contact_I w : pair := (((w-1,1), Blue), ((w-1,0), Red)).
Definition contact_IV w : pair := (((w-1,0), Blue), ((w-2,0), Red)).

(* The first contact excludes the two cases that have a contact one round earlier. *)
Lemma bounce_contact_state w h t :
  3 <= w -> 3 <= h -> 0 < t -> distance w h t = 1 ->
  (forall j, 0 < j < t -> distance w h j <> 1) ->
  bounce_state w h t = contact_I w \/ bounce_state w h t = contact_IV w.
Proof.
  intros Hw Hh Ht Hit Hfirst.
  pose proof (first_contact_after_one w h t Hw Hh Ht Hit) as Hlate.
  set (a := h-1). set (b := w-1).
  assert (Ha : 2 <= a) by (unfold a; lia).
  assert (Hb : 2 <= b) by (unfold b; lia).
  unfold distance in Hit, Hfirst. fold a b in Hit, Hfirst.
  pose proof (walker_range a (t+1) ltac:(lia)) as Ra.
  pose proof (walker_range b t ltac:(lia)) as Rb.
  assert (Cases :
    (fst (walker a (t+1)) = 1 /\ fst (walker b t) = 0) \/
    (fst (walker a (t+1)) = 0 /\ fst (walker b t) = 1)) by lia.
  destruct Cases as [[A B]|[A B]].
  - apply (walker_at_one a (t+1) Ha) in A.
    apply (walker_at_zero b t ltac:(lia)) in B.
    destruct A as [A|A].
    + exfalso. apply (Hfirst (t-1) ltac:(lia)).
      apply residue_prev_one in A; [|lia].
      apply residue_prev_zero in B; [|lia].
      apply (walker_at_zero a (t+1-1) ltac:(lia)) in A.
      assert (Bx : fst (walker b (t-1)) = 1)
        by (apply (proj2 (walker_at_one b (t-1) Hb)); now right).
      replace (t-1+1) with (t+1-1) by lia. lia.
    + left. unfold bounce_state. fold a b. unfold walker.
      rewrite A, B. reduce_comparisons. cbn [orb].
      unfold contact_I. repeat first [solve [lia] | progress f_equal].
  - apply (walker_at_zero a (t+1) ltac:(lia)) in A.
    apply (walker_at_one b t Hb) in B.
    destruct B as [B|B].
    + exfalso. apply (Hfirst (t-1) ltac:(lia)).
      apply residue_prev_zero in A; [|lia].
      apply residue_prev_one in B; [|lia].
      assert (Ax : fst (walker a (t+1-1)) = 1)
        by (apply (walker_at_one a _ Ha); now right).
      apply (walker_at_zero b (t-1) ltac:(lia)) in B.
      replace (t-1+1) with (t+1-1) by lia. lia.
    + right. unfold bounce_state. fold a b. unfold walker.
      rewrite A, B. reduce_comparisons. cbn [orb].
      unfold contact_IV. repeat first [solve [lia] | progress f_equal].
Qed.

Lemma contact_late_enough w h t :
  3 <= w -> 3 <= h -> 0 < t -> distance w h t = 1 ->
  h-2 <= t /\ w-1 <= t.
Proof.
  intros Hw Hh Ht Hhit.
  pose proof (first_contact_after_one w h t Hw Hh Ht Hhit) as Hlate.
  unfold distance in Hhit. split.
  - destruct (Z_lt_le_dec t (h-2)); [|lia].
    rewrite (walker_ascending (h-1) (t+1)) in Hhit by lia.
    pose proof (walker_range (w-1) t ltac:(lia)); cbn [fst] in *; lia.
  - destruct (Z_lt_le_dec t (w-1)); [|lia].
    rewrite (walker_ascending (w-1) t) in Hhit by lia.
    pose proof (walker_range (h-1) (t+1) ltac:(lia)); cbn [fst] in *; lia.
Qed.

Theorem bounce_route w h :
  3 <= w -> 3 <= h ->
  exists s, (s = contact_I w \/ s = contact_IV w) /\
    route w h (contact_wall w 1) s (fun p => row w 0 p \/ column h (w-1) p).
Proof.
  intros Hw Hh. destruct (first_contact w h Hw Hh) as [t [Ht [Hit Hfirst]]].
  pose proof (contact_late_enough w h t Hw Hh Ht Hit) as [Ha Hb].
  exists (bounce_state w h t). split; [now apply bounce_contact_state|].
  rewrite <- (proj1 (first_bounce_step w h Hw Hh)).
  apply route_path; [lia| | |].
  - intros j Hj. apply bounce_next; [exact Hw|exact Hh|lia|].
    intros Hj'. apply Hfirst; lia.
  - intros j Hj. split; [now apply bounce_valid|now apply bounce_no_swap].
  - intros [x y] H. assert (Hbase : forall x, 0 <= x < w ->
        exists j, 0 <= j <= t /\ occupied (bounce_state w h j) (x, 0)).
    { intros z Hz. exists (w-1-z). split; [lia|right].
      unfold bounce_state.
      destruct (walker (h-1) (w-1-z+1)).
      destruct (Z.eq_dec z (w-1)) as [->|Hnz].
      - replace (w-1-(w-1)) with 0 by lia.
        unfold walker. rewrite (residue_id (w-1) 0) by lia.
        cbn [fst snd]. cbn. f_equal; lia.
      - rewrite walker_ascending by lia. cbn [fst snd].
        f_equal; lia. }
    destruct H as [[Hx Hy]|[Hx Hy]]; cbn [fst snd] in *.
    + subst y. now apply Hbase.
    + subst x. destruct (Z.eq_dec y 0) as [->|Hnz].
      * apply Hbase. lia.
      * exists (y-1). split; [lia|left].
        unfold bounce_state.
        replace (y-1+1) with y by lia.
        rewrite walker_ascending by lia.
        destruct (walker (w-1) (y-1)). reflexivity.
Qed.
