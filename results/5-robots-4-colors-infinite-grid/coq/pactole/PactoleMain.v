(** * Main theorem in Pactole terms. *)
Require Import Utf8 Lia.
From Stdlib Require Import ZArith.
Require Import Pactole.Setting.
Require Import Pactole.Util.Fin.
Require Import Pactole.Spaces.Grid.
Require Import Pactole.Models.NoByzantine.
Require Import Pactole.CaseStudies.Exploration.Definitions.
From Robots Require Model Exec Inv Sym Algo Leads Main.
From Robots Require Import PactoleModel PactoleBridge.
Import List.ListNotations.
Open Scope Z_scope.

Remove Hints eq_setoid : typeclass_instances.

(** ** Streams by index *)
Fixpoint stl {A} (n : nat) (s : Stream.t A) : Stream.t A :=
  match n with O => s | S n => stl n (Stream.tl s) end.

Lemma stl_add {A} n k (s : Stream.t A) : stl k (stl n s) = stl (n + k) s.
Proof. revert s; induction n; intros s; cbn; auto. Qed.

Lemma stl_tl {A} n : forall (s : Stream.t A), Stream.tl (stl n s) = stl (S n) s.
Proof. induction n; intros s; cbn; auto. Qed.

Lemma forever_stl {A} (P : Stream.t A -> Prop) s : Stream.forever P s -> forall n, P (stl n s).
Proof.
  intros H n. revert s H. induction n; intros s H; cbn.
  - destruct H; auto.
  - apply IHn. destruct H; auto.
Qed.

Lemma stl_forever {A} (P : Stream.t A -> Prop) : forall s, (forall n, P (stl n s)) -> Stream.forever P s.
Proof.
  cofix CH. intros s H. constructor.
  - exact (H O).
  - apply CH. intros n. exact (H (S n)).
Qed.

Lemma stl_eventually {A} (P : Stream.t A -> Prop) n : forall s, P (stl n s) -> Stream.eventually P s.
Proof.
  induction n; intros s H; cbn in H.
  - now constructor 1.
  - constructor 2. now apply IHn.
Qed.

(** configurations of an execution *)
Fixpoint cfgs (n : nat) (d : demon) (c : configuration) : configuration :=
  match n with O => c | S n => cfgs n (Stream.tl d) (round algo45 (Stream.hd d) c) end.

Lemma stl_execute n : forall d c, stl n (execute algo45 d c) = execute algo45 (stl n d) (cfgs n d c).
Proof. induction n; intros d c; cbn; auto. Qed.

Lemma cfgs_S n : forall d c, cfgs (S n) d c = round algo45 (Stream.hd (stl n d)) (cfgs n d c).
Proof. induction n; intros d c; cbn; auto. apply IHn. Qed.

Lemma hd_stl_execute n d c : Stream.hd (stl n (execute algo45 d c)) = cfgs n d c.
Proof. rewrite stl_execute. reflexivity. Qed.

(** ** Lists *)
Lemma to_list_config0 : to_list config0 = Algo.init.
Proof. vm_compute. reflexivity. Qed.

Lemma NoDup_map_neq {X Y} (f : X -> Y) l x y :
  List.NoDup (List.map f l) -> List.In x l -> List.In y l -> x <> y -> f x <> f y.
Proof.
  induction l as [|z l IH]; cbn; [tauto|]. intros Hnd Hx Hy Hxy Hf.
  inversion Hnd as [|? ? Hz Hnd']; subst.
  destruct Hx as [<-|Hx], Hy as [<-|Hy].
  - contradiction.
  - apply Hz. rewrite Hf. apply List.in_map; auto.
  - apply Hz. rewrite <- Hf. apply List.in_map; auto.
  - eapply IH; eauto.
Qed.

Lemma in_combine_map {X Y Z} (f : X -> Y) (f' : X -> Z) l x :
  List.In x l -> List.In (f x, f' x) (List.combine (List.map f l) (List.map f' l)).
Proof. induction l; cbn; [tauto|]. intros [<-|H]; auto. Qed.

Lemma map_snd_combine {X Y} (l : list X) (l' : list Y) :
  length l = length l' -> List.map snd (List.combine l l') = l'.
Proof. revert l'; induction l; intros [|y l'] H; cbn in *; try discriminate; auto. f_equal; auto. Qed.

Lemma good_only (P : ident -> Prop) : (forall g, P (Good g)) -> forall id, P id.
Proof. intros H [g|b]; [apply H | exact (no_byz_fun b)]. Qed.

(** ** The theorem *)
Theorem pactole_five_robots_four_colors : forall d : demon, FSYNC d ->
  (forall id id', id <> id' -> get_location (config0 id) =/= get_location (config0 id')) /\
  exclusive (execute algo45 d config0) /\
  perpetual_exploration (execute algo45 d config0).
Proof.
  intros d Hd.
  set (m := fun n => to_list (cfgs n d config0)).
  assert (Hfs : forall n, FSYNC_da (Stream.hd (stl n d))).
  { intros n. exact (forever_stl _ _ Hd n). }
  assert (Hex : Model.execution Algo.rules Algo.init m).
  { split.
    - unfold m. cbn. apply to_list_config0.
    - intros n. unfold m. rewrite cfgs_S. apply round_step. apply Hfs. }
  destruct (Main.five_robots_four_colors_explore m Hex) as [Hsafe Hvis].
  (* the move list of round n *)
  assert (Hmoves : forall n, Model.moves_ok
     (List.combine (List.map fst (m n)) (List.map fst (m (S n))))).
  { intros n. apply Hsafe. apply Hex. }
  split; [|split].
  - (* distinct initial positions *)
    assert (Hnd : List.NoDup (List.map fst (to_list config0))).
    { rewrite to_list_config0. apply Exec.nodupb_spec. vm_compute. reflexivity. }
    unfold to_list in Hnd. rewrite List.map_map in Hnd.
    intros [g|b] [g'|b']; try exact (no_byz_fun b); try exact (no_byz_fun b'). intros Hne Heq.
    apply (NoDup_map_neq (fun g => fst (config0 (Good g))) Gnames g g' Hnd);
      auto using In_Gnames; congruence.
  - (* exclusivity *)
    unfold exclusive. apply stl_forever. intros n.
    rewrite (hd_stl_execute n), stl_tl.
    rewrite (hd_stl_execute (S n)).
    destruct (Hmoves n) as [Hnd Hsw].
    assert (Hlen : length (List.map fst (m n)) = length (List.map fst (m (S n)))).
    { unfold m, to_list. rewrite !List.length_map. reflexivity. }
    rewrite map_snd_combine in Hnd by exact Hlen.
    unfold m, to_list in Hnd, Hsw. rewrite !List.map_map in Hnd, Hsw.
    split.
    + intros [g|b] [g'|b']; try exact (no_byz_fun b); try exact (no_byz_fun b'). intros Hne Heq.
      apply (NoDup_map_neq (fun g => fst (cfgs (S n) d config0 (Good g))) Gnames g g' Hnd);
        auto using In_Gnames; congruence.
    + intros [g|b] [g'|b']; try exact (no_byz_fun b); try exact (no_byz_fun b'). intros Hne Hdiff [H1 H2].
      assert (H1' : fst (cfgs (S n) d config0 (Good g)) = fst (cfgs n d config0 (Good g'))) by exact H1.
      assert (H2' : fst (cfgs (S n) d config0 (Good g')) = fst (cfgs n d config0 (Good g))) by exact H2.
      assert (Hd' : fst (cfgs n d config0 (Good g)) <> fst (cfgs n d config0 (Good g'))) by exact Hdiff.
      clear H1 H2 Hdiff.
      apply (Hsw (fst (cfgs n d config0 (Good g))) (fst (cfgs (S n) d config0 (Good g)))).
      * apply (in_combine_map (fun g => fst (cfgs n d config0 (Good g)))
                              (fun g => fst (cfgs (S n) d config0 (Good g)))). apply In_Gnames.
      * congruence.
      * rewrite H1', <- H2'.
        apply (in_combine_map (fun g => fst (cfgs n d config0 (Good g)))
                              (fun g => fst (cfgs (S n) d config0 (Good g)))). apply In_Gnames.
  - (* perpetual exploration *)
    unfold perpetual_exploration. apply stl_forever. intros n pt.
    destruct (Hvis pt n) as [t [Ht Hocc]].
    unfold Will_be_visited. apply (stl_eventually _ (t - n)).
    rewrite stl_add. replace (n + (t - n))%nat with t by lia.
    unfold Stream.instant. rewrite hd_stl_execute.
    unfold Model.occupied, m, to_list in Hocc. rewrite List.map_map in Hocc.
    apply List.in_map_iff in Hocc as [g [Hg _]]. exists g. exact Hg.
Qed.
