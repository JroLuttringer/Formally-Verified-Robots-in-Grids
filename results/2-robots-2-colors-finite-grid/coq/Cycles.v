From Stdlib Require Import Bool ZArith Lia PeanoNat.
From SplitV2 Require Import Model Rules Compute Trajectory QuarterTurn Routes Sweeps Corner.
Open Scope Z_scope.

Definition half_point w h (p : point) : point := (w-1-fst p, h-1-snd p).
Definition map_pair (f : point -> point) (s : pair) : pair :=
  ((f (fst (fst s)), snd (fst s)), (f (fst (snd s)), snd (snd s))).

Definition half_pair w h := map_pair (half_point w h).
Definition reverse_pair w h s := swap (half_pair w h s).

Lemma quarter_twice w h p : quarter w (quarter h p) = half_point w h p.
Proof.
  destruct p as [x y]. rewrite !quarter_position.
  unfold half_point; cbn [fst snd]. repeat first [solve [lia] | progress f_equal].
Qed.

Lemma half_pair_quarters w h s :
  half_pair w h s = quarter_pair w (quarter_pair h s).
Proof. unfold half_pair, map_pair, quarter_pair, quarter_robot; cbn [fst snd]. now rewrite !quarter_twice. Qed.

Lemma half_point_twice w h p : half_point w h (half_point w h p) = p.
Proof. destruct p. unfold half_point; cbn [fst snd]; f_equal; lia. Qed.

Lemma reverse_pair_twice w h s : reverse_pair w h (reverse_pair w h s) = s.
Proof.
  destruct s as [[p c] [q d]]. unfold reverse_pair, half_pair, map_pair, swap; cbn [fst snd].
  now rewrite !half_point_twice.
Qed.

Lemma half_route w h s t c :
  route w h s t c ->
  route w h (half_pair w h s) (half_pair w h t)
    (fun p => exists q, p = half_point w h q /\ c q).
Proof.
  intros H. rewrite !half_pair_quarters.
  eapply route_weaken; [apply quarter_route, quarter_route, H|].
  intros p [q [-> Hq]]. exists (quarter h q). split; [symmetry; apply quarter_twice|].
  exists q. auto.
Qed.

Lemma reverse_route w h s t c :
  route w h s t c ->
  route w h (reverse_pair w h s) (reverse_pair w h t)
    (fun p => exists q, p = half_point w h q /\ c q).
Proof. intros H. now apply swap_route, half_route. Qed.

Lemma next_is_reversed w h y :
  reverse_pair w h (departure (y-1)) = (((w-2,h-y), Blue), ((w-1,h-y), Red)).
Proof.
  unfold reverse_pair, swap, half_pair, map_pair, half_point, departure, crossing; cbn [fst snd].
  repeat first [solve [lia] | progress f_equal].
Qed.

Definition sweep_y h n j :=
  let y := Z.of_nat n + 1 - Z.of_nat j in
  if Nat.even j then y else h-1-y.

Definition sweep_boundary (h : Z) (n : nat) :=
  if Nat.even n then 0 else h-1.

Definition phase_covers w h n p :=
  (exists j, (j <= n)%nat /\ row w (sweep_y h n j) p) \/
  row w (sweep_boundary h n) p \/ column h (w-1) p.

Definition phase_end w h n :=
  if Nat.even n then north_departure else reverse_pair w h north_departure.

Lemma phase_end_succ w h n : phase_end w h (S n) = reverse_pair w h (phase_end w h n).
Proof.
  unfold phase_end. rewrite Nat.even_succ, <- Nat.negb_even.
  destruct (Nat.even n); cbn [negb]; [reflexivity|now rewrite reverse_pair_twice].
Qed.

Lemma sweep_y_first h n : sweep_y h n O = Z.of_nat n+1.
Proof. unfold sweep_y; cbn [Nat.even Z.of_nat]; lia. Qed.

Lemma sweep_y_succ h n j : sweep_y h (S n) (S j) = h-1-sweep_y h n j.
Proof.
  unfold sweep_y. rewrite Nat.even_succ, <- Nat.negb_even.
  destruct (Nat.even j); cbn [negb]; lia.
Qed.

Lemma sweep_boundary_succ h n : sweep_boundary h (S n) = h-1-sweep_boundary h n.
Proof.
  unfold sweep_boundary. rewrite Nat.even_succ, <- Nat.negb_even.
  destruct (Nat.even n); cbn [negb]; lia.
Qed.

Lemma flip_row w h y p : row w (h-1-y) p -> row w y (half_point w h p).
Proof. intros Hp. unfold row, half_point in *; cbn [fst snd]; lia. Qed.

(* A sweep alternates direction after each row. At row one it turns north. *)
Theorem phase_route w h n : 3 <= w -> Z.of_nat n+3 <= h ->
  route w h (departure (Z.of_nat n+1)) (phase_end w h n) (phase_covers w h n).
Proof.
  intros Hw. induction n as [|n IH]; intros Hh.
  - eapply route_weaken; [apply departure_turn; cbn in Hh; lia|].
    intros p [[j [Hj Hrow]]|H].
    + assert (j = O) by lia. subst. rewrite sweep_y_first in Hrow. now left.
    + now right.
  - rewrite phase_end_succ.
    replace (Z.of_nat (S n)+1) with (Z.of_nat n+2) by lia.
    eapply route_weaken.
    + eapply route_append with (t := reverse_pair w h (departure (Z.of_nat n+1))).
      * replace (Z.of_nat n+1) with (Z.of_nat n+2-1) by lia.
        rewrite next_is_reversed. apply departure_next; lia.
      * apply reverse_route, IH. lia.
    + intros p [[j [Hj Hrow]]|[Hb|Hcol]].
      * destruct j as [|j].
        -- left. left. replace (sweep_y h (S n) 0) with (Z.of_nat n+2) in Hrow
             by (rewrite sweep_y_first; lia). exact Hrow.
        -- right. exists (half_point w h p). split; [now rewrite half_point_twice|].
           left. exists j. split; [lia|].
           rewrite sweep_y_succ in Hrow. now apply flip_row.
      * right. exists (half_point w h p). split; [now rewrite half_point_twice|].
        right. left. rewrite sweep_boundary_succ in Hb. now apply flip_row.
      * left. now right.
Qed.

Definition turn_north w (s : pair) := swap (quarter_pair w s).
Definition turn_if w h (even : bool) (s : pair) :=
  if even then turn_north w s else reverse_pair w h (turn_north w s).

Lemma north_is_rotated w : north_departure = turn_north w (departure (w-2)).
Proof.
  unfold turn_north, north_departure, swap, quarter_pair, quarter_robot, departure, crossing.
  cbn [fst snd]. rewrite !quarter_position.
  repeat first [solve [lia] | progress f_equal].
Qed.

(* Two sweeps return to the original axis, with a half turn or exchanged labels. *)
Lemma two_turns w h e f s :
  turn_if w h e (turn_if h w f s) =
  if Bool.eqb e f then half_pair w h s else swap s.
Proof.
  destruct e, f, s as [[[x y] c] [[u v] d]];
    unfold turn_if, turn_north, reverse_pair, half_pair, quarter_pair, map_pair,
      quarter_robot, swap, half_point;
    cbn [fst snd Bool.eqb];
    repeat (rewrite !quarter_position; cbn [fst snd]);
    repeat first [solve [lia] | progress f_equal].
Qed.

Lemma phase_end_as_turn w h n :
  phase_end w h n = turn_if w h (Nat.even n) (departure (w-2)).
Proof. unfold phase_end, turn_if. now rewrite <- north_is_rotated. Qed.

Definition trip_covers w h n p :=
  phase_covers w h n p \/ (Nat.even n = true /\ row w (h-1) p).

Definition trip_end w h n m s :=
  if Bool.eqb (Nat.even n) (Nat.even m) then half_pair w h s else swap s.

Lemma combine_phases w h n m :
  3 <= w -> 3 <= h -> h = Z.of_nat n+3 -> w = Z.of_nat m+3 ->
  route w h (departure (h-2)) (trip_end w h n m (departure (h-2))) (trip_covers w h n).
Proof.
  intros Hw Hh Hn Hm.
  pose proof (phase_route w h n Hw ltac:(lia)) as Hhorizontal.
  pose proof (phase_route h w m Hh ltac:(lia)) as Hvertical.
  replace (Z.of_nat n+1) with (h-2) in Hhorizontal by lia.
  replace (Z.of_nat m+1) with (w-2) in Hvertical by lia.
  rewrite !phase_end_as_turn in Hhorizontal, Hvertical.
  pose proof (quarter_route _ _ _ _ _ Hvertical) as Hrotated.
  apply swap_route in Hrotated. fold (turn_north w) in Hrotated.
  unfold trip_end. rewrite <- two_turns.
  unfold trip_covers.
  destruct (Nat.even n) eqn:Even; cbn [turn_if] in Hhorizontal |- *.
  - eapply route_weaken.
    { eapply route_append with (t := turn_north w (departure (w-2))).
      - exact Hhorizontal.
      - exact Hrotated. }
    intros p [Hp|[_ Hp]]; [now left|right].
    destruct p as [x y]. destruct Hp as [Hx Hy]; cbn [fst snd] in *; subst y.
    exists (h-1,w-1-x). split.
    + rewrite quarter_position. f_equal; lia.
    + unfold phase_covers. right. right. unfold column; cbn [fst snd]. lia.
  - eapply route_weaken.
    { eapply route_append with (t := reverse_pair w h (turn_north w (departure (w-2)))).
      - exact Hhorizontal.
      - exact (reverse_route _ _ _ _ _ Hrotated). }
    intros p [Hp|[E _]]; [now left|discriminate].
Qed.

Lemma of_nat_even n : Z.even (Z.of_nat n) = Nat.even n.
Proof.
  apply eq_true_iff_eq. rewrite Z.even_spec, Nat.even_spec.
  unfold Z.Even, Nat.Even. split.
  - intros [k E]. assert (0 <= k) by lia.
    exists (Z.to_nat k). lia.
  - intros [k E]. exists (Z.of_nat k). lia.
Qed.

Lemma to_nat_even n : 0 <= n -> Nat.even (Z.to_nat n) = Z.even n.
Proof. intros H. now rewrite <- of_nat_even, Z2Nat.id. Qed.

Lemma sweep_even_index w h n x y :
  h = Z.of_nat n+3 -> 0 <= x < w -> 1 <= y <= h-2 ->
  Z.even y = Z.even (h-2) ->
  phase_covers w h n (x,y).
Proof.
  intros Hh Hx Hy E.
  left. exists (Z.to_nat (h-2-y)). split; [lia|].
  unfold sweep_y. rewrite to_nat_even by lia.
  rewrite Z.even_sub, E, Bool.eqb_reflx.
  rewrite Z2Nat.id by lia. unfold row; cbn [fst snd]. lia.
Qed.

Lemma trip_odd_height_covers_all w h n p :
  3 <= w -> 3 <= h -> h = Z.of_nat n+3 -> Nat.even n = true ->
  inside w h p = true -> trip_covers w h n p.
Proof.
  intros Hw Hh Hdim Heven Hin. destruct p as [x y].
  apply (proj1 (inside_spec w h (x,y) ltac:(lia) ltac:(lia))) in Hin.
  cbn [fst snd] in Hin.
  unfold trip_covers.
  destruct (Z.eq_dec y 0) as [->|Hzero].
  { left. right. left. unfold sweep_boundary, row. rewrite Heven. cbn [fst snd]. lia. }
  destruct (Z.eq_dec y (h-1)) as [->|Htop].
  { right. split; [exact Heven|]. unfold row; cbn [fst snd]. lia. }
  assert (E : Z.even (h-2) = false).
  { replace (h-2) with (Z.of_nat n+1) by lia.
    now rewrite Z.even_add, of_nat_even, Heven. }
  left. destruct (Z.even y) eqn:Ey.
  - left. exists (Z.to_nat (y-1)). split; [lia|].
    unfold sweep_y. rewrite to_nat_even by lia. rewrite Z.even_sub, Ey.
    cbn [Z.even Bool.eqb]. rewrite Z2Nat.id by lia.
    unfold row; cbn [fst snd]. lia.
  - apply sweep_even_index; lia || congruence.
Qed.

Lemma trip_even_height_covers_half w h n p :
  3 <= w -> 3 <= h -> h = Z.of_nat n+3 -> Nat.even n = false ->
  inside w h p = true -> trip_covers w h n p \/ trip_covers w h n (half_point w h p).
Proof.
  intros Hw Hh Hdim Hodd Hin. destruct p as [x y].
  apply (proj1 (inside_spec w h (x,y) ltac:(lia) ltac:(lia))) in Hin.
  cbn [fst snd] in Hin.
  assert (E : Z.even (h-2) = true).
  { replace (h-2) with (Z.of_nat n+1) by lia.
    now rewrite Z.even_add, of_nat_even, Hodd. }
  destruct (Z.eq_dec y 0) as [->|Hzero].
  { right. left. right. left. unfold sweep_boundary, row, half_point.
    rewrite Hodd; cbn [fst snd]; lia. }
  destruct (Z.eq_dec y (h-1)) as [->|Htop].
  { left. left. right. left. unfold sweep_boundary, row.
    rewrite Hodd; cbn [fst snd]; lia. }
  destruct (Z.even y) eqn:Ey.
  - left. left. apply sweep_even_index; try lia; congruence.
  - right. left. unfold half_point; cbn [fst snd]. apply sweep_even_index; try lia.
    replace (h-1) with ((h-2)+1) by lia.
    now rewrite Z.even_sub, Z.even_add, E, Ey.
Qed.

Lemma swap_twice s : swap (swap s) = s.
Proof. now destruct s. Qed.

Lemma half_pair_twice w h s : half_pair w h (half_pair w h s) = s.
Proof. destruct s as [[p c] [q d]]. unfold half_pair, map_pair; cbn [fst snd].
  now rewrite !half_point_twice.
Qed.

Theorem explore_when_height_odd_or_width_even w h :
  3 <= w -> 3 <= h ->
  (Z.even (h-3) = true \/ Z.even (w-3) = false) ->
  explores w h (departure (h-2)).
Proof.
  intros Hw Hh Hpar.
  set (n := Z.to_nat (h-3)). set (m := Z.to_nat (w-3)).
  assert (Hn : h = Z.of_nat n+3) by (unfold n; lia).
  assert (Hm : w = Z.of_nat m+3) by (unfold m; lia).
  assert (E : Nat.even n = true \/ Nat.even m = false).
  { unfold n, m. rewrite !to_nat_even by lia. exact Hpar. }
  pose proof (combine_phases w h n m Hw Hh Hn Hm) as Htrip.
  apply covering_route.
  - unfold trip_end in Htrip.
    destruct (Nat.even n) eqn:En, (Nat.even m) eqn:Em; cbn [Bool.eqb] in Htrip.
    + eapply route_weaken.
      * eapply route_append; [exact Htrip|].
        pose proof (half_route _ _ _ _ _ Htrip) as H.
        rewrite half_pair_twice in H. exact H.
      * intros p Hp. left. now apply trip_odd_height_covers_all.
    + eapply route_weaken.
      * eapply route_append; [exact Htrip|].
        pose proof (swap_route _ _ _ _ _ Htrip) as H.
        rewrite swap_twice in H. exact H.
      * intros p Hp. left. now apply trip_odd_height_covers_all.
    + destruct E; discriminate.
    + eapply route_weaken.
      * eapply route_append; [exact Htrip|].
        pose proof (half_route _ _ _ _ _ Htrip) as H.
        rewrite half_pair_twice in H. exact H.
      * intros p Hp. destruct (trip_even_height_covers_half w h n p Hw Hh Hn En Hp)
          as [H|H]; [now left|right].
        exists (half_point w h p). now rewrite half_point_twice.
  - exists (0,0). split; [prove_inside w h|].
    unfold occupied, departure, crossing; cbn [fst snd].
    intros [E'|E']; injection E'; lia.
Qed.

Theorem split_v2_wide_rectangles w h :
  3 <= w -> 3 <= h -> exists s, explores w h s.
Proof.
  intros Hw Hh.
  destruct (Z.even (h-3)) eqn:Eh.
  { exists (departure (h-2)). apply explore_when_height_odd_or_width_even; auto. }
  destruct (Z.even (w-3)) eqn:Ew.
  - exists (quarter_pair w (departure (w-2))).
    apply quarter_explores, explore_when_height_odd_or_width_even; auto.
  - exists (departure (h-2)). apply explore_when_height_odd_or_width_even; auto.
Qed.
