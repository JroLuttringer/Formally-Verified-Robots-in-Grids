(** * Every FSYNC round of the Pactole robogram is a step of [Model]. *)
Require Import Utf8 Lia.
From Stdlib Require Import ZArith.
Require Import Pactole.Setting.
Require Import Pactole.Util.Fin.
Require Import Pactole.Spaces.Grid.
Require Import Pactole.Models.NoByzantine.
Require Import Pactole.CaseStudies.Exploration.Definitions.
From Robots Require Model Exec Inv Sym Algo Leads Main.
From Robots Require Import PactoleModel.
Import List.ListNotations.
Open Scope Z_scope.

Remove Hints eq_setoid : typeclass_instances.

(** ** Frames of [FCSimilarity] are the isometries [x |-> g x + t] of [Inv] *)
Definition angle_nat (a : angle) : nat :=
  match a with angle0 => 0 | angle1 => 1 | angle2 => 2 | angle3 => 3 end.

Definition fc_sym (fc : bool * node * angle) : Model.sym :=
  let '(b, v, a) := fc in
  Inv.sym_comp (Model.Sym false (angle_nat a)) (if b then Model.Sym true 2 else Sym.id4).

Definition fc_t (fc : bool * node * angle) : Model.loc :=
  let '(b, v, a) := fc in Model.sym_apply (Model.Sym false (angle_nat a)) v.

Lemma fc_sym_D4 fc : List.In (fc_sym fc) Model.D4.
Proof. destruct fc as [[[] v] []]; cbn; tauto. Qed.

Lemma fc_spec fc x : frame_choice_bijection fc x = Inv.isoP (fc_sym fc) (fc_t fc) x.
Proof.
  destruct fc as [[b [v1 v2]] a], x as [x1 x2].
  destruct b, a; cbn; unfold Inv.isoP, Model.vadd, Model.rot90; cbn; f_equal; lia.
Qed.

Lemma fc_inv_spec (fc : bool * node * angle) (y : Z * Z) :
  Bijection.retraction (frame_choice_bijection fc) y =
  Inv.isoP (Inv.sym_inv (fc_sym fc)) (Inv.inv_t (fc_sym fc) (fc_t fc)) y.
Proof.
  pose proof (Bijection.section_retraction (frame_choice_bijection fc) y) as H.
  rewrite fc_spec in H.
  assert (H' : Inv.isoP (fc_sym fc) (fc_t fc) (Bijection.retraction (frame_choice_bijection fc) y) = y) by exact H.
  rewrite <- H' at 2. rewrite Inv.isoP_inv_l by apply fc_sym_D4. reflexivity.
Qed.

(** ** Configurations as lists (robot [i] = [Good] robot number [i]) *)
Definition to_list (c : configuration) : Model.config := List.map (fun g => c (Good g)) Gnames.

Lemma names_good : names = List.map Good Gnames.
Proof. unfold names. rewrite Bnames_nil. exact (List.app_nil_r _). Qed.

Lemma F_eq_iff (fc : bool * node * angle) (x q : Z * Z) :
  frame_choice_bijection fc x = q <-> x = Bijection.retraction (frame_choice_bijection fc) q.
Proof.
  pose proof (Bijection.retraction_section (frame_choice_bijection fc) x) as H1.
  pose proof (Bijection.section_retraction (frame_choice_bijection fc) q) as H2.
  split; intros H.
  - subst q. symmetry. exact H1.
  - subst x. exact H2.
Qed.

Lemma retr_self (fc : bool * node * angle) (p : Z * Z) :
  Bijection.retraction (frame_choice_bijection fc) (frame_choice_bijection fc p) = p.
Proof. symmetry. apply F_eq_iff. reflexivity. Qed.

Lemma retr_shift (fc : bool * node * angle) (p u : Z * Z) :
  Bijection.retraction (frame_choice_bijection fc) (Model.vadd (frame_choice_bijection fc p) u) =
  Model.vadd p (Model.sym_apply (Inv.sym_inv (fc_sym fc)) u).
Proof.
  rewrite fc_inv_spec, fc_spec, Inv.isoP_vadd, Inv.isoP_inv_l; auto using fc_sym_D4, Inv.sym_inv_D4.
Qed.

Lemma map_filter_good {A} (l : list G) (P : ident -> bool) (Q : A -> bool)
  (f : ident -> color) (h : G -> A) (k : A -> color) :
  (forall g, P (Good g) = Q (h g)) -> (forall g, f (Good g) = k (h g)) ->
  List.map f (List.filter P (List.map Good l)) = List.map k (List.filter Q (List.map h l)).
Proof.
  intros HP Hf. induction l as [|g l IH]; cbn; auto.
  rewrite HP. destruct (Q (h g)); cbn; rewrite ?Hf, IH; auto.
Qed.

Lemma colors_local (c : configuration) (fc : bool * node * angle) (q : Z * Z) :
  colors_on (map_config (fun x : node * color => (frame_choice_bijection fc (fst x), snd x)) c) q =
  Exec.colors_at (to_list c) (Bijection.retraction (frame_choice_bijection fc) q).
Proof.
  unfold colors_on, Exec.colors_at, to_list. rewrite names_good.
  apply map_filter_good; [|reflexivity]. intros g. unfold map_config. cbn [fst].
  match goal with |- (if ?t then _ else _) = _ => destruct t as [E|E] end;
  match goal with |- _ = Exec.loc_eqb ?a ?b => destruct (Exec.loc_eqb a b) eqn:E2 end;
  try reflexivity; exfalso.
  - apply Bool.diff_false_true. rewrite <- E2. apply Exec.loc_eqb_eq. exact (proj1 (F_eq_iff fc _ _) E).
  - apply E. apply (proj2 (F_eq_iff fc _ _)). apply Exec.loc_eqb_eq. exact E2.
Qed.

Lemma appliesv_ext r g g' v col : (forall x, Model.sym_apply g x = Model.sym_apply g' x) ->
  Exec.appliesv r g v col = Exec.appliesv r g' v col.
Proof. intros H. unfold Exec.appliesv. rewrite !H. reflexivity. Qed.

Lemma first_match_some v col r h : first_match v col = Some (r, h) ->
  List.In r Algo.rules /\ List.In h Model.D4 /\ Exec.appliesv r h v col = true.
Proof.
  unfold first_match. intros H. apply List.find_some in H as [Hin Ha].
  apply List.in_prod_iff in Hin as [Hr Hh]. auto.
Qed.

Lemma first_match_none v col r h : first_match v col = None ->
  List.In r Algo.rules -> List.In h Model.D4 -> Exec.appliesv r h v col = false.
Proof.
  unfold first_match. intros H Hr Hh. apply (List.find_none _ _ H (r, h)).
  apply List.in_prod_iff. auto.
Qed.

Lemma nb_N (P : Z * Z) : (fst P, snd P + 1) = Model.vadd P Model.dN.
Proof. destruct P; unfold Model.vadd, Model.dN; cbn; f_equal; lia. Qed.
Lemma nb_E (P : Z * Z) : (fst P + 1, snd P) = Model.vadd P Model.dE.
Proof. destruct P; unfold Model.vadd, Model.dE; cbn; f_equal; lia. Qed.
Lemma nb_S (P : Z * Z) : (fst P, snd P - 1) = Model.vadd P Model.dS.
Proof. destruct P; unfold Model.vadd, Model.dS; cbn; f_equal; lia. Qed.
Lemma nb_W (P : Z * Z) : (fst P - 1, snd P) = Model.vadd P Model.dW.
Proof. destruct P; unfold Model.vadd, Model.dW; cbn; f_equal; lia. Qed.

Section Round.
Variable da : demonic_action.
Hypothesis Hfs : FSYNC_da da.
Variable c : configuration.

Lemma round_eq g : let fc := change_frame da c g in
  round algo45 da c (Good g) =
  (Bijection.retraction (frame_choice_bijection fc)
     (fst (pgm45 (obs_of (map_config (fun x : node * color => (frame_choice_bijection fc (fst x), snd x)) c)
                         (frame_choice_bijection fc (fst (c (Good g))), snd (c (Good g)))))),
   snd (pgm45 (obs_of (map_config (fun x : node * color => (frame_choice_bijection fc (fst x), snd x)) c)
                      (frame_choice_bijection fc (fst (c (Good g))), snd (c (Good g)))))).
Proof. intros fc. unfold round. rewrite (Hfs (Good g)). reflexivity. Qed.

Lemma round_robot g : exists m,
  Model.allowed Algo.rules (to_list c) (fst (c (Good g))) (snd (c (Good g))) m (snd (round algo45 da c (Good g))) /\
  fst (round algo45 da c (Good g)) = Model.vadd (fst (c (Good g))) m.
Proof.
  rewrite round_eq. cbv zeta. generalize (change_frame da c g). intros fc.
  destruct (c (Good g)) as [p col] eqn:Ec. cbn [fst snd].
  unfold obs_of. cbn [fst snd].
  rewrite !colors_local, nb_N, nb_E, nb_S, nb_W, !retr_shift.
  set (L := to_list c). set (gs := fc_sym fc).
  assert (Hgs : List.In gs Model.D4) by apply fc_sym_D4.
  assert (Hgi : List.In (Inv.sym_inv gs) Model.D4) by (apply Inv.sym_inv_D4; auto).
  unfold pgm45. cbv beta iota.
  match goal with |- context [first_match ?v col] => set (Vloc := v) end.
  assert (Hpick : forall u, List.In u [Model.dN; Model.dE; Model.dS; Model.dW] ->
            Exec.pick Vloc u = Exec.colors_at L (Model.vadd p (Model.sym_apply (Inv.sym_inv gs) u))).
  { intros u Hu. simpl in Hu. repeat destruct Hu as [<-|Hu]; try contradiction; reflexivity. }
  assert (Hloc : forall r h, List.In h Model.D4 ->
            Exec.appliesv r h Vloc col = Exec.appliesv r (Inv.sym_comp (Inv.sym_inv gs) h) (Exec.view_at L p) col).
  { intros r h Hh. unfold Exec.appliesv.
    assert (E : forall d, List.In d [Model.dN; Model.dE; Model.dS; Model.dW] ->
              Exec.pick Vloc (Model.sym_apply h d) =
              Exec.pick (Exec.view_at L p) (Model.sym_apply (Inv.sym_comp (Inv.sym_inv gs) h) d)).
    { intros d Hd. rewrite Hpick by (apply Exec.sym_unit; auto).
      rewrite Exec.pick_spec by (apply Exec.sym_unit; auto using Inv.sym_comp_D4).
      rewrite Inv.sym_comp_spec by auto. reflexivity. }
    rewrite !E by (simpl; tauto). reflexivity. }
  destruct (first_match Vloc col) as [[r h]|] eqn:Em.
  - apply first_match_some in Em as [Hr [Hh Ha]].
    set (m0 := List.hd Model.idle (Model.r_moves r)).
    exists (Model.sym_apply (Inv.sym_comp (Inv.sym_inv gs) h) m0). cbn [fst snd]. split.
    + left. exists r, (Inv.sym_comp (Inv.sym_inv gs) h). split.
      * apply (Exec.appliesv_spec Algo.rules); auto using Inv.sym_comp_D4. rewrite <- Hloc; auto.
      * split; [|reflexivity]. exists m0. split; [|reflexivity].
        unfold m0. pose proof (Leads.rules_ne r Hr). destruct (Model.r_moves r); [contradiction|left; reflexivity].
    + rewrite retr_shift. fold gs. rewrite Inv.sym_comp_spec by auto. reflexivity.
  - exists Model.idle. cbn [fst snd]. split.
    + right. split; [|split; reflexivity]. intros r g' Hap.
      pose proof Hap as (Hr & Hg' & _).
      apply (Exec.appliesv_spec Algo.rules) in Hap; auto.
      assert (Hf := first_match_none _ _ r (Inv.sym_comp gs g') Em Hr ltac:(apply Inv.sym_comp_D4; auto)).
      rewrite Hloc in Hf by (apply Inv.sym_comp_D4; auto).
      rewrite (appliesv_ext _ _ g') in Hf; [congruence|].
      intros x. rewrite !Inv.sym_comp_spec by (auto using Inv.sym_comp_D4, Inv.sym_inv_D4).
      apply Inv.sym_inv_l; auto.
    + rewrite retr_self. destruct p. unfold Model.vadd, Model.idle; cbn. f_equal; lia.
Qed.

Lemma Forall2_map_map {X Y} (P : Y -> Y -> Prop) (f f' : X -> Y) l :
  (forall x, P (f x) (f' x)) -> List.Forall2 P (List.map f l) (List.map f' l).
Proof. intros H. induction l; cbn; constructor; auto. Qed.

Lemma round_step : Model.step Algo.rules (to_list c) (to_list (round algo45 da c)).
Proof.
  unfold Model.step. unfold to_list at 2 3. apply Forall2_map_map. intros g. apply round_robot.
Qed.
End Round.
