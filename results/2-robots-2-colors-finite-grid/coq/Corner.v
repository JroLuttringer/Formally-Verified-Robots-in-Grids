From Stdlib Require Import ZArith Lia.
From SplitV2 Require Import Model Rules Compute Routes Sweeps Bounce.
Open Scope Z_scope.

Ltac local_leg w h :=
  eapply route_weaken with (d := fun _ => False); [apply route_round|intros _ []];
  [ evaluate_round
  | unfold valid; cbn [fst snd]; repeat split; try prove_inside w h;
    let E := fresh "Heq" in intro E; injection E; lia
  | unfold no_swap; cbn [fst snd]; let E1 := fresh "H1" in let E2 := fresh "H2" in
    intros [E1 E2];
    first [apply (f_equal (@fst Z Z)) in E1; cbn [fst] in E1; solve [lia]
          |apply (f_equal (@snd Z Z)) in E1; cbn [snd] in E1; solve [lia]
          |apply (f_equal (@fst Z Z)) in E2; cbn [fst] in E2; solve [lia]
          |apply (f_equal (@snd Z Z)) in E2; cbn [snd] in E2; lia] ].

Lemma approach_I w h :
  3 <= w -> 3 <= h -> route w h (contact_IV w) (contact_I w) (fun _ => False).
Proof.
  intros Hw Hh. unfold contact_IV, contact_I.
  eapply route_weaken.
  - eapply route_append with (t := (((w-1,1), Red), ((w-1,0), Red)));
      local_leg w h.
  - tauto.
Qed.

Definition sideways x c : pair := (((x,1), c), ((x,0), c)).
Definition north_departure : pair := (((1,1), Blue), ((1,0), Red)).

Lemma from_I w h :
  3 <= w -> 3 <= h -> route w h (contact_I w) (sideways (w-2) Red) (fun _ => False).
Proof.
  intros Hw Hh. unfold contact_I, sideways.
  eapply route_weaken.
  - eapply route_append with (t := (((w-2,1), Blue), ((w-1,0), Red))).
    + local_leg w h.
    + eapply route_append with (t := (((w-2,1), Blue), ((w-2,0), Blue)));
        local_leg w h.
  - tauto.
Qed.

Lemma westward w h :
  3 <= w -> 3 <= h ->
  route w h (sideways (w-2) Red) (sideways 0 Red) (fun _ => False).
Proof.
  intros Hw Hh.
  assert (E : w-2-(w-2) = 0) by lia. rewrite <- E at 1.
  replace (sideways (w-2) Red) with (sideways (w-2-0) Red) by (f_equal; lia).
  change (route w h ((fun t => sideways (w-2-t) Red) 0)
                     ((fun t => sideways (w-2-t) Red) (w-2)) (fun _ => False)).
  apply route_path; [lia| | |contradiction].
  - intros t Ht. unfold sideways. evaluate_round.
  - intros t Ht. unfold sideways, valid, no_swap. cbn [fst snd].
    repeat split; try prove_inside w h.
    + discriminate.
    + intros [E' _]. discriminate.
Qed.

Lemma at_west w h :
  3 <= w -> 3 <= h ->
  route w h (sideways 0 Red) north_departure (fun _ => False).
Proof.
  intros Hw Hh. unfold sideways, north_departure.
  eapply route_weaken.
  - eapply route_append with (t := (((0,1), Blue), ((0,0), Blue))).
    + local_leg w h.
    + eapply route_append with (t := (((1,1), Blue), ((0,0), Blue)));
        local_leg w h.
  - tauto.
Qed.

Theorem departure_turn w h :
  3 <= w -> 3 <= h ->
  route w h (departure 1) north_departure
    (fun p => row w 1 p \/ row w 0 p \/ column h (w-1) p).
Proof.
  intros Hw Hh.
  destruct (bounce_route w h Hw Hh) as [s [[Es|Es] Hr]]; subst s.
  all: eapply route_weaken.
  all: try (eapply route_append; [apply crossing_route; lia|];
    eapply route_append; [apply crossing_arrives; lia|];
    eapply route_append; [exact Hr|]).
  - eapply route_append; [apply from_I; lia|].
    eapply route_append; [apply westward; lia|apply at_west; lia].
  - intros p; tauto.
  - eapply route_append; [apply approach_I; lia|].
    eapply route_append; [apply from_I; lia|].
    eapply route_append; [apply westward; lia|apply at_west; lia].
  - intros p; tauto.
Qed.
