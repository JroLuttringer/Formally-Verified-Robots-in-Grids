From Stdlib Require Import ZArith Lia.
Require Import Pactole.Setting Pactole.Util.Fin Pactole.Spaces.Grid Pactole.Models.NoByzantine.
Require Import Pactole.CaseStudies.Exploration.Definitions.
From SplitV2 Require Import Model Rules Frames.
Open Scope Z_scope.

Remove Hints eq_setoid : typeclass_instances.

#[export] Instance N2 : Names := Robots 2 0.
#[export] Instance NoByz : NoByzantine.
Proof. now split. Qed.

#[export] Instance color_Setoid : Setoid color := eq_setoid color.
#[export] Instance color_EqDec : EqDec color_Setoid.
Proof. intros a b. change ({a = b} + {a <> b}). decide equality. Defined.

(* The corners describe the walls in any local frame, even after a quarter turn
   of a non-square rectangle. Only the four neighbouring cells affect a move. *)
Definition state := (point * point * point * color)%type.
#[export] Instance St : State state :=
  AddInfo color (AddLocation _ (AddLocation _ (OnlyLocation (fun _ => unit)))).

Definition state_pos (s : state) : point := fst (fst (fst s)).
Definition state_robot (s : state) : robot := (state_pos s, snd s).
Definition state_at (a b : point) (s : robot) : state := (fst s, a, b, snd s).

Definition first : G := @Fin 2 0 ltac:(lia).
Definition second : G := @Fin 2 1 ltac:(lia).

Lemma good_cases (g : G) : g = first \/ g = second.
Proof.
  pose proof (fin_lt g) as Hg. change (fin2nat g < 2)%nat in Hg.
  assert (fin2nat g = 0%nat \/ fin2nat g = 1%nat) by lia.
  destruct g as [n Hn]. cbn in H. destruct H as [-> | ->]; [left | right]; unfold first, second; f_equal; apply le_unique.
Qed.

Lemma first_second : first <> second.
Proof. intro H. discriminate (f_equal (@fin2nat 2) H). Qed.

Definition obs := (state * view)%type.

Definition observe_config (cfg : configuration) (s : state) : obs :=
  let '((p, a, b, _)) := s in
  let rob :=
    if point_eqb p (state_pos (cfg (Good first))) then cfg (Good second)
    else cfg (Good first) in
  (s, observe a b p (state_robot rob)).

Lemma state_eq (a b : state) : a == b -> a = b.
Proof.
  destruct a as [[[p lo] hi] c], b as [[[q lo'] hi'] d].
  intros [[[Hp Ha] Hb] Hc]. cbn in *. now subst.
Qed.

Lemma obs_eq_dec (a b : obs) : {a = b} + {a <> b}.
Proof. repeat decide equality; apply Z.eq_dec. Defined.

#[export] Instance Obs : Observation.
Proof.
  refine {| observation := obs; observation_Setoid := eq_setoid obs;
            obs_from_config := observe_config;
            obs_is_ok o cfg s := o = observe_config cfg s |}.
  - intros a b. destruct (obs_eq_dec a b); [left | right]; auto.
  - intros a b Hcfg s t Hst. apply state_eq in Hst. subst.
    unfold observe_config. destruct t as [[[p lo] hi] c].
    rewrite !(state_eq _ _ (Hcfg (Good first))), !(state_eq _ _ (Hcfg (Good second))).
    reflexivity.
  - reflexivity.
Defined.

Definition program (o : obs) : state :=
  let '((p, a, b, c), v) := o in
  let '(d, new) := decide rules c v in
  (plus p d, a, b, new).

#[export] Instance RC : robot_choice state := {| robot_choice_Setoid := state_Setoid |}.
Definition split_v2 : robogram.
Proof. refine {| pgm := program |}. Defined.

#[export] Instance FC : frame_choice (node * angle) := FCRigidMotion.
#[export] Instance UC : update_choice unit := {| update_choice_EqDec := unit_EqDec |}.
#[export] Instance IC : inactive_choice unit := {| inactive_choice_EqDec := unit_EqDec |}.

#[export] Instance Upd : update_function state (node * angle) unit.
Proof. refine {| update := fun _ _ _ target _ => target |}. now repeat intro. Defined.
#[export] Instance Ina : inactive_function unit.
Proof. refine {| inactive := fun cfg id _ => cfg id |}. repeat intro; subst; auto. Defined.

(* An always-active execution with fixed frames is available in the model. *)
Definition always_active : demonic_action.
Proof.
  refine {| activate := fun _ => true;
            relocate_byz := fun _ b => False_rect _ (no_byz_fun b);
            change_frame := fun _ _ => (stay, angle0);
            choose_update := fun _ _ _ => tt;
            choose_inactive := fun _ _ => tt;
            precondition_satisfied := fun _ _ => tt;
            precondition_satisfied_inv := fun _ _ => tt |};
    repeat intro; subst; reflexivity.
Defined.

Lemma fsync_demon_exists : exists d : demon, FSYNC d.
Proof.
  exists (Stream.constant always_active). cofix IH.
  constructor; [intros id; reflexivity|exact IH].
Qed.

Definition encode w h (s : pair) : configuration := fun id =>
  match id with
  | Good g => state_at stay (corner w h)
      (if Nat.eqb (fin2nat g) 0 then fst s else snd s)
  | Byz b => False_rect _ (no_byz_fun b)
  end.

Definition exclusive_round (c next : configuration) : Prop :=
  (forall i j, i <> j -> get_location (next i) =/= get_location (next j)) /\
  (forall i j, i <> j ->
    ~ (get_location (c i) == get_location (next j) /\
       get_location (c j) == get_location (next i))).

Definition exclusive (e : execution) : Prop :=
  Stream.forever (fun s => exclusive_round (Stream.hd s) (Stream.hd (Stream.tl s))) e.

Definition explores_rectangle w h (e : execution) : Prop :=
  Stream.forever (fun s => forall p, inside w h p = true -> Will_be_visited p s) e.
