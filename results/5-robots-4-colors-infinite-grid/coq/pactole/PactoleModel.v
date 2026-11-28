(** * The algorithm in the Pactole framework.

    Setting (all from Pactole, commit aa062c4):
    - 5 good robots, no Byzantine robot ([Robots 5 0], [NoByzantine]);
    - space: the grid Z² of [Pactole.Spaces.Grid] ([Loc], [node]);
    - state: location + light ([AddInfo color (OnlyLocation _)]); lights are not
      affected by changes of frame;
    - frame changes chosen by the demon: [FCSimilarity] of [Grid.v], i.e. every
      isometry of Z² (4 rotations, optional reflection, any translation); the demon
      picks one per robot and per round (self-inconsistent compass, no chirality);
    - observation: the robot's own (local) state and, for each of its 4 local
      neighbours, the colors of the robots there (visibility range 1);
    - robogram: the first rule (in file order) whose pattern equals the local view
      in some symmetry [h] (first in a fixed order of D4) gives the target
      [h(first listed move)] and the new color; no rule: stay, keep the color;
    - rigid moves: the robot reaches the target computed by the robogram;
    - FSYNC demons ([FSYNC]).
    Exploration is Pactole's own [perpetual_exploration]
    ([CaseStudies/Exploration/Definitions.v]). *)

Require Import Utf8 Lia.
From Stdlib Require Import ZArith.
Require Import Pactole.Setting.
Require Import Pactole.Util.Fin.
Require Import Pactole.Spaces.Grid.
Require Import Pactole.Models.NoByzantine.
Require Import Pactole.CaseStudies.Exploration.Definitions.
From Robots Require Model Exec Algo.
Import List.ListNotations.
Open Scope Z_scope.

Remove Hints eq_setoid : typeclass_instances.

(** ** Robots *)
#[export] Instance N5 : Names := Robots 5 0.
#[export] Instance NoByz : NoByzantine.
Proof. now split. Qed.

(** ** Lights *)
Definition color := Model.color.
#[export] Instance color_Setoid : Setoid color := eq_setoid color.
#[export] Instance color_EqDec : EqDec color_Setoid.
Proof. intros x y. change ({x = y} + {x <> y}). decide equality. Defined.

Definition info := (location * color)%type.
#[export] Instance St : State info := AddInfo color (OnlyLocation (fun _ => unit)).

(** ** Observation: own state + colors on the 4 neighbouring nodes *)
Definition colors_on (config : configuration) (q : location) : list color :=
  List.map (fun id => snd (config id))
    (List.filter (fun id => if fst (config id) =?= q then true else false) names).

Definition obs_t := (info * (list color * list color * list color * list color))%type.

Definition obs_of (config : configuration) (st : info) : obs_t :=
  let p := fst st in
  (st, (colors_on config (fst p, (snd p + 1)%Z), colors_on config ((fst p + 1)%Z, snd p),
        colors_on config (fst p, (snd p - 1)%Z), colors_on config ((fst p - 1)%Z, snd p))).


Lemma obs_t_eq_dec : forall x y : obs_t, {x = y} + {x <> y}.
Proof.
  intros x y. repeat decide equality; try apply Z.eq_dec.
Defined.

Lemma info_eq : forall x y : info, x == y -> x = y.
Proof. intros [p c] [p' c'] [H1 H2]. cbn in *. now subst. Qed.

#[export] Instance Obs : Observation.
Proof.
refine {| observation := obs_t;
          observation_Setoid := eq_setoid obs_t;
          obs_from_config := obs_of;
          obs_is_ok o config st := o = obs_of config st |}.
+ intros x y. destruct (obs_t_eq_dec x y); [left | right]; auto.
+ intros c1 c2 Hc st1 st2 Hst. apply info_eq in Hst. subst.
  assert (Hcol : forall q, colors_on c1 q = colors_on c2 q).
  { intros q. unfold colors_on.
    rewrite (List.filter_ext (fun id => if fst (c1 id) =?= q then true else false)
                             (fun id => if fst (c2 id) =?= q then true else false)).
    - apply List.map_ext. intros id. now rewrite (info_eq _ _ (Hc id)).
    - intros id. now rewrite (info_eq _ _ (Hc id)). }
  unfold obs_of. rewrite !Hcol. reflexivity.
+ reflexivity.
Defined.

(** ** Robogram *)
#[export] Instance RC : robot_choice info := {| robot_choice_Setoid := state_Setoid |}.

(** the first (rule, symmetry) whose pattern matches the local view *)
Definition first_match (v : Exec.gview) (col : color) : option (Model.rule * Model.sym) :=
  List.find (fun rh => Exec.appliesv (fst rh) (snd rh) v col) (List.list_prod Algo.rules Model.D4).

Definition pgm45 (o : obs_t) : info :=
  let '((p, col), (vN, vE, vS, vW)) := o in
  match first_match (Exec.GV vN vE vS vW) col with
  | Some (r, h) => (Model.vadd p (Model.sym_apply h (List.hd Model.idle (Model.r_moves r))), Model.r_new r)
  | None => (p, col)
  end.

Definition algo45 : robogram.
Proof.
refine {| pgm := pgm45 |}.
Defined.

(** ** Demon choices: frames are isometries of Z² ([FCSimilarity] from Grid.v),
    the update is rigid, no other choice. *)
#[export] Instance FC : frame_choice (bool * node * angle) := FCSimilarity.
#[export] Instance UC : update_choice unit := {| update_choice_EqDec := unit_EqDec |}.
#[export] Instance IC : inactive_choice unit := {| inactive_choice_EqDec := unit_EqDec |}.

#[export] Instance UpdFun : update_function info (bool * node * angle) unit.
Proof. refine {| update := fun _ _ _ target _ => target |}. now repeat intro. Defined.

#[export] Instance InaFun : inactive_function unit.
Proof. refine {| inactive := fun config id _ => config id |}. repeat intro; subst; auto. Defined.

(** ** Initial configuration ([Algo.init] from the .web-algo file) *)
Definition config0 : configuration :=
  fun id => match id with
            | Good g => List.nth (fin2nat g) Algo.init ((0, 0), Model.A)
            | Byz _ => ((0, 0), Model.A)
            end.

(** ** Exclusivity in an execution: no two robots on a node, no swap *)
Definition exclusive_round (c c' : configuration) : Prop :=
  (forall id id', id <> id' -> get_location (c' id) =/= get_location (c' id')) /\
  (forall id id', id <> id' -> get_location (c id) =/= get_location (c id') ->
     ~ (get_location (c' id) == get_location (c id') /\ get_location (c' id') == get_location (c id))).

Definition exclusive (e : execution) : Prop :=
  Stream.forever (fun s => exclusive_round (Stream.hd s) (Stream.hd (Stream.tl s))) e.
