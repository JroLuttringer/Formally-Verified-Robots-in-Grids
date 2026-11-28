(** * Executable semantics: boolean/computable versions of [Model], proved
    equivalent (so that concrete runs can be checked by [vm_compute]). *)
From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
Require Import Model.
Open Scope Z_scope.

Definition color_eqb (x y : color) : bool :=
  match x, y with A, A | B, B | C, C | D, D => true | _, _ => false end.

Lemma color_eqb_eq x y : color_eqb x y = true <-> x = y.
Proof. destruct x, y; simpl; split; congruence. Qed.

Definition loc_eqb (u v : loc) : bool :=
  if Z.eqb (fst u) (fst v) then Z.eqb (snd u) (snd v) else false.

Lemma loc_eqb_eq u v : loc_eqb u v = true <-> u = v.
Proof.
  destruct u as [x y], v as [x' y']; unfold loc_eqb; simpl.
  destruct (Z.eqb_spec x x'); destruct (Z.eqb_spec y y'); split; intro H;
    try congruence; inversion H; congruence.
Qed.

Definition robot_eqb (r s : robot) : bool :=
  if loc_eqb (fst r) (fst s) then color_eqb (snd r) (snd s) else false.

Lemma robot_eqb_eq r s : robot_eqb r s = true <-> r = s.
Proof.
  destruct r as [p c], s as [q d]; unfold robot_eqb; simpl.
  destruct (loc_eqb p q) eqn:E.
  - apply loc_eqb_eq in E; subst. rewrite color_eqb_eq. split; congruence.
  - split; intro H; [discriminate|]. inversion H; subst.
    assert (loc_eqb q q = true) by (apply loc_eqb_eq; auto). congruence.
Qed.

(** colors of the robots standing on [q] *)
Definition colors_at (c : config) (q : loc) : list color :=
  map snd (filter (fun rb => loc_eqb (fst rb) q) c).

Lemma in_colors_at c q col : In col (colors_at c q) <-> In (q, col) c.
Proof.
  unfold colors_at. rewrite in_map_iff. split.
  - intros [[p d] [<- Hf]]. apply filter_In in Hf as [Hi He].
    apply loc_eqb_eq in He. simpl in *. subst. auto.
  - intro H. exists (q, col). split; auto. apply filter_In. split; auto.
    apply loc_eqb_eq. auto.
Qed.

Definition holdsl (l : list color) (o : option color) : bool :=
  match o with
  | None => match l with [] => true | _ => false end
  | Some col => existsb (color_eqb col) l
  end.

Lemma holdsl_spec c q o : holdsl (colors_at c q) o = true <-> holds c q o.
Proof.
  destruct o as [col|]; simpl.
  - rewrite existsb_exists. split.
    + intros [x [Hx He]]. apply color_eqb_eq in He; subst. apply in_colors_at; auto.
    + intro H. exists col. split. apply in_colors_at; auto. apply color_eqb_eq; auto.
  - split.
    + intros H col Hin. apply in_colors_at in Hin.
      destruct (colors_at c q); [inversion Hin | discriminate].
    + intros H. destruct (colors_at c q) eqn:E; auto.
      exfalso. apply (H c0). apply in_colors_at. rewrite E. left; auto.
Qed.

(** view of a robot at [p]: colors on the 4 global neighbours *)
Record gview := GV { vN : list color; vE : list color; vS : list color; vW : list color }.

Definition view_at (c : config) (p : loc) : gview :=
  GV (colors_at c (vadd p dN)) (colors_at c (vadd p dE))
     (colors_at c (vadd p dS)) (colors_at c (vadd p dW)).

(** content on the global unit vector [d] *)
Definition pick (v : gview) (d : loc) : list color :=
  if loc_eqb d dN then vN v else if loc_eqb d dE then vE v else
  if loc_eqb d dS then vS v else vW v.

Lemma sym_unit g d : In g D4 -> In d [dN; dE; dS; dW] ->
  In (sym_apply g d) [dN; dE; dS; dW].
Proof.
  intros Hg Hd. simpl in Hg.
  repeat destruct Hg as [<-|Hg]; try contradiction;
  simpl in Hd; repeat destruct Hd as [<-|Hd]; try contradiction;
  unfold dN, dE, dS, dW; simpl; tauto.
Qed.

Lemma pick_spec c p d : In d [dN; dE; dS; dW] ->
  pick (view_at c p) d = colors_at c (vadd p d).
Proof.
  intros Hd. simpl in Hd. repeat destruct Hd as [<-|Hd]; try contradiction;
  reflexivity.
Qed.

Definition appliesv (r : rule) (g : sym) (v : gview) (col : color) : bool :=
  if color_eqb (r_center r) col then
  if holdsl (pick v (sym_apply g dN)) (r_N r) then
  if holdsl (pick v (sym_apply g dE)) (r_E r) then
  if holdsl (pick v (sym_apply g dS)) (r_S r) then
     holdsl (pick v (sym_apply g dW)) (r_W r)
  else false else false else false else false.

Lemma appliesv_spec rules r g c p col : In r rules -> In g D4 ->
  (appliesv r g (view_at c p) col = true <-> applies rules r g c p col).
Proof.
  intros Hr Hg. unfold appliesv, applies.
  rewrite !pick_spec by (apply sym_unit; simpl; tauto).
  destruct (color_eqb (r_center r) col) eqn:E1;
  [apply color_eqb_eq in E1 | ];
  destruct (holdsl (colors_at c (vadd p (sym_apply g dN))) (r_N r)) eqn:E2;
  destruct (holdsl (colors_at c (vadd p (sym_apply g dE))) (r_E r)) eqn:E3;
  destruct (holdsl (colors_at c (vadd p (sym_apply g dS))) (r_S r)) eqn:E4;
  destruct (holdsl (colors_at c (vadd p (sym_apply g dW))) (r_W r)) eqn:E5;
  rewrite ?holdsl_spec in *;
  repeat match goal with H : holdsl _ _ = false |- _ =>
           apply not_true_iff_false in H; rewrite holdsl_spec in H end;
  split; intros; try tauto; try discriminate;
  try (destruct E1; congruence);
  try (exfalso; intuition; apply color_eqb_eq in H2; congruence);
  try (exfalso; destruct (color_eqb (r_center r) col) eqn:EE; [apply color_eqb_eq in EE; tauto | ]);
  try (intuition; apply color_eqb_eq in H0; congruence).
  all: try (destruct H as (_ & _ & H & _); apply color_eqb_eq in H; congruence).
Qed.

Definition raw_actions (rules : list rule) (v : gview) (col : color) : list (loc * color) :=
  flat_map (fun r => flat_map (fun g =>
     if appliesv r g v col then map (fun m0 => (sym_apply g m0, r_new r)) (r_moves r) else [])
     D4) rules.

Definition act_eqb (x y : loc * color) : bool :=
  if loc_eqb (fst x) (fst y) then color_eqb (snd x) (snd y) else false.

Lemma act_eqb_eq x y : act_eqb x y = true <-> x = y.
Proof. apply robot_eqb_eq. Qed.

Fixpoint dedup {X} (eqb : X -> X -> bool) (l : list X) : list X :=
  match l with
  | [] => []
  | x :: xs => if existsb (eqb x) xs then dedup eqb xs else x :: dedup eqb xs
  end.

Lemma in_dedup {X} eqb (Heq : forall x y : X, eqb x y = true <-> x = y) l x :
  In x (dedup eqb l) <-> In x l.
Proof.
  induction l as [|y l IH]; simpl; [tauto|].
  destruct (existsb (eqb y) l) eqn:E.
  - rewrite IH. apply existsb_exists in E as [z [Hz Hyz]]. apply Heq in Hyz; subst.
    split; [tauto|]. intros [<-|H]; auto.
  - simpl. rewrite IH. tauto.
Qed.

Definition actions (rules : list rule) (c : config) (p : loc) (col : color) : list (loc * color) :=
  match raw_actions rules (view_at c p) col with
  | [] => [(idle, col)]
  | l => dedup act_eqb l
  end.

Lemma in_raw_actions rules c p col m col' :
  In (m, col') (raw_actions rules (view_at c p) col) <->
  exists r g, applies rules r g c p col /\
     (exists m0, In m0 (r_moves r) /\ m = sym_apply g m0) /\ col' = r_new r.
Proof.
  unfold raw_actions. rewrite in_flat_map. split.
  - intros [r [Hr Hin]]. apply in_flat_map in Hin as [g [Hg Hin]].
    destruct (appliesv r g (view_at c p) col) eqn:E; [|inversion Hin].
    apply (appliesv_spec rules) in E; auto.
    apply in_map_iff in Hin as [m0 [Heq Hm0]]. inversion Heq; subst.
    exists r, g. split; auto. split; eauto.
  - intros [r [g [Hap [[m0 [Hm0 ->]] ->]]]].
    destruct Hap as [Hr [Hg Hrest]] eqn:Hap'.
    exists r. split; auto. apply in_flat_map. exists g. split; auto.
    assert (appliesv r g (view_at c p) col = true) as ->.
    { apply (appliesv_spec rules); auto. }
    apply in_map_iff. eauto.
Qed.

Lemma actions_spec rules c p col m col' :
  (forall r, In r rules -> r_moves r <> []) ->
  In (m, col') (actions rules c p col) <-> allowed rules c p col m col'.
Proof.
  intros Hne. unfold actions, allowed.
  destruct (raw_actions rules (view_at c p) col) as [|x l] eqn:E.
  - simpl. split.
    + intros [H|[]]. injection H as <- <-. right. split; auto.
      intros r g Hap. destruct (r_moves r) as [|m0 ms] eqn:Em.
      { destruct Hap as [Hr _]. apply (Hne r Hr Em). }
      assert (In (sym_apply g m0, r_new r) (raw_actions rules (view_at c p) col)) as H0.
      { apply in_raw_actions. exists r, g. split; auto. split; auto. exists m0. rewrite Em; simpl; auto. }
      rewrite E in H0. inversion H0.
    + intros [[r [g [Hap [[m0 [Hm0 ->]] ->]]]] | [_ [-> ->]]].
      * assert (In (sym_apply g m0, r_new r) (raw_actions rules (view_at c p) col)) as H.
        { apply in_raw_actions. exists r, g. split; [exact Hap|]. split; [eauto|reflexivity]. }
        rewrite E in H. inversion H.
      * auto.
  - rewrite <- E. rewrite (in_dedup act_eqb act_eqb_eq). rewrite in_raw_actions.
    split; [tauto|]. intros [H|[H _]]; auto.
    exfalso. assert (In x (raw_actions rules (view_at c p) col)) as H0 by (rewrite E; left; auto).
    destruct x as [m1 c1]. apply in_raw_actions in H0 as [r [g [Hap _]]]. eapply H; eauto.
Qed.

(** ** All successor configurations *)

Definition nexts (rules : list rule) (c : config) (rb : robot) : list robot :=
  map (fun a => (vadd (fst rb) (fst a), snd a)) (actions rules c (fst rb) (snd rb)).

Fixpoint choices {X} (l : list (list X)) : list (list X) :=
  match l with
  | [] => [[]]
  | x :: xs => flat_map (fun a => map (cons a) (choices xs)) x
  end.

Lemma in_choices {X Y} (f : X -> list Y) (l : list X) (l' : list Y) :
  In l' (choices (map f l)) <-> Forall2 (fun x y => In y (f x)) l l'.
Proof.
  revert l'; induction l as [|x l IH]; intros l'; simpl.
  - split. intros [<-|[]]; constructor. intros H; inversion H; auto.
  - rewrite in_flat_map. split.
    + intros [y [Hy Hin]]. apply in_map_iff in Hin as [l0 [<- Hl0]].
      constructor; auto. apply IH; auto.
    + intros H; inversion H as [|? y ? l0 Hy Hl]; subst.
      exists y. split; auto. apply in_map_iff. exists l0. split; auto. apply IH; auto.
Qed.

Definition succs (rules : list rule) (c : config) : list config :=
  choices (map (nexts rules c) c).

Lemma succs_spec rules c c' :
  (forall r, In r rules -> r_moves r <> []) ->
  In c' (succs rules c) <-> step rules c c'.
Proof.
  intros Hne. unfold succs, step. rewrite (in_choices (nexts rules c) c c'). split; intro H;
  (eapply Forall2_impl; [|exact H]); intros [p col] [p' col']; simpl.
  - unfold nexts. rewrite in_map_iff. intros [[m c1] [Heq Hin]]. simpl in *.
    inversion Heq; subst. exists m. split; auto. apply actions_spec; auto.
  - intros [m [Hal ->]]. unfold nexts. apply in_map_iff. exists (m, col'). split; auto.
    apply actions_spec; auto.
Qed.

(** ** Collision check *)

Fixpoint nodupb (l : list loc) : bool :=
  match l with
  | [] => true
  | x :: xs => if existsb (loc_eqb x) xs then false else nodupb xs
  end.

Lemma nodupb_spec l : nodupb l = true -> NoDup l.
Proof.
  induction l as [|x l IH]; simpl; intros H; constructor.
  - destruct (existsb (loc_eqb x) l) eqn:E; [discriminate|].
    intro Hin. assert (existsb (loc_eqb x) l = true); [|congruence].
    apply existsb_exists. exists x. split; auto. apply loc_eqb_eq; auto.
  - destruct (existsb (loc_eqb x) l); [discriminate|auto].
Qed.

Definition noswapb (ms : list (loc * loc)) : bool :=
  forallb (fun xy => if loc_eqb (fst xy) (snd xy) then true else
              negb (existsb (fun uv => if loc_eqb (fst uv) (snd xy) then loc_eqb (snd uv) (fst xy) else false) ms)) ms.

Definition moves_okb (ms : list (loc * loc)) : bool :=
  if nodupb (map snd ms) then noswapb ms else false.

Lemma moves_okb_spec ms : moves_okb ms = true -> moves_ok ms.
Proof.
  unfold moves_okb, moves_ok. destruct (nodupb (map snd ms)) eqn:E; [|discriminate].
  intros H. split; [apply nodupb_spec; auto|].
  intros x y Hin Hne Hin'. unfold noswapb in H. rewrite forallb_forall in H.
  specialize (H _ Hin). simpl in H.
  destruct (loc_eqb x y) eqn:Exy; [apply loc_eqb_eq in Exy; contradiction|].
  apply negb_true_iff in H. apply not_true_iff_false in H. apply H.
  apply existsb_exists. exists (y, x). split; auto. simpl.
  assert (loc_eqb y y = true) as -> by (apply loc_eqb_eq; auto). apply loc_eqb_eq; auto.
Qed.

Definition safeb (rules : list rule) (c : config) : bool :=
  forallb (fun c' => moves_okb (combine (map fst c) (map fst c'))) (succs rules c).

Lemma safeb_spec rules c :
  (forall r, In r rules -> r_moves r <> []) ->
  safeb rules c = true -> safe rules c.
Proof.
  intros Hne H c' Hs. unfold safeb in H. rewrite forallb_forall in H.
  apply moves_okb_spec, H. apply succs_spec; auto.
Qed.
