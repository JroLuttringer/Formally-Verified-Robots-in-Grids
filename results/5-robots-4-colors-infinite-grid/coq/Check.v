(** * The certificate checker and its soundness.

    A certificate is a DAG of symbolic nodes (edges go to larger indices).
    Each node is checked by recomputing its successors with the verified
    executable semantics:
    - [KStep]: clusters pairwise at distance >= 3, one concrete round for each
      cluster pattern, every successor must be (up to permutation) a listed node;
    - [KFF k P]: every cluster is deterministic and [P]-periodic in isolation,
      the clusters stay >= 2P+1 apart during [k] periods (checked at the two
      ends, distances being piecewise linear), the result is a listed node;
    - [KTerm]: the node is the target.
    Nothing produced by the Python engine is trusted. *)
From Stdlib Require Import ZArith List Bool Lia Permutation.
Import ListNotations.
Require Import Model Exec Inv Sym Clusters.
Open Scope Z_scope.

Inductive kind := KTerm | KStep | KFF (k : aff) (P : nat).
Record cnode := CN { c_node : node; c_kind : kind; c_succ : list Z }.

Section Check.
Variable rules : list rule.
Hypothesis Hne : forall r, In r rules -> r_moves r <> [].
Hypothesis Hunit : forall r m, In r rules -> In m (r_moves r) -> dist m idle <= 1.
Variables la lb : Z.

(** ** Concrete round on a symbolic node *)
Definition step_succs (n : node) : list node :=
  choices (map (fun cl => map (fun p => Cl (cx cl) (cy cl) p) (succs rules (cpat cl))) n).

Definition step_ok (n : node) : bool :=
  if far_pw la lb 3 n then forallb (fun cl => safeb rules (cpat cl)) n else false.

Lemma step_succs_sound n va vb c' : indom la lb va vb -> step_ok n = true ->
  step rules (den va vb n) c' -> exists n', In n' (step_succs n) /\ c' = den va vb n'.
Proof.
  intros Hd Hok Hs. unfold step_ok in Hok.
  destruct (far_pw la lb 3 n) eqn:Hf; [|discriminate].
  apply (far_pw_sound _ _ _ _ va vb Hd) in Hf.
  unfold den in Hs. apply step_concat in Hs as [cs' [-> HF]]; auto.
  assert (H : exists n', Forall2 (fun cl cl' => In cl' (map (fun p => Cl (cx cl) (cy cl) p) (succs rules (cpat cl)))) n n'
                      /\ cs' = map (cl_den va vb) n').
  { clear Hf Hok. revert cs' HF. induction n as [|cl n IH]; intros cs' HF; simpl in *.
    - inversion HF; subst. exists []. auto.
    - inversion HF as [|? c1 ? cs'' H1 HF']; subst.
      destruct (IH _ HF') as [n'' [Hn'' ->]].
      unfold cl_den, tr in H1. apply step_iso_rev in H1 as [p' [-> Hp']]; [|apply id4_D4].
      exists (Cl (cx cl) (cy cl) p' :: n''). split; auto. constructor; auto.
      apply in_map_iff. exists p'. split; auto. apply succs_spec; auto. }
  destruct H as [n' [HF' ->]]. exists n'. split; auto.
  unfold step_succs. apply (in_choices (fun cl => map (fun p => Cl (cx cl) (cy cl) p) (succs rules (cpat cl)))). auto.
Qed.

Lemma step_ok_safe n va vb : indom la lb va vb -> step_ok n = true -> safe rules (den va vb n).
Proof.
  intros Hd Hok. unfold step_ok in Hok.
  destruct (far_pw la lb 3 n) eqn:Hf; [|discriminate].
  apply (far_pw_sound _ _ _ _ va vb Hd) in Hf. unfold den. apply safe_concat; auto.
  apply Forall_forall. intros c Hc. apply in_map_iff in Hc as [cl [<- Hcl]].
  rewrite forallb_forall in Hok. unfold cl_den, tr. apply safe_iso; [apply id4_D4|].
  apply safeb_spec; auto.
Qed.

(** ** Deterministic periodic clusters *)
Definition det_next (p : config) : option config :=
  if safeb rules p then
    match succs rules p with
    | [] => None
    | q :: qs => if forallb (fun q' => rperm q' q) qs then Some q else None
    end
  else None.

Lemma det_next_spec p q : det_next p = Some q ->
  safe rules p /\ forall q', step rules p q' -> Permutation q' q.
Proof.
  unfold det_next. destruct (safeb rules p) eqn:Hs; [|discriminate].
  destruct (succs rules p) as [|q0 qs] eqn:E; [discriminate|].
  destruct (forallb (fun q' => rperm q' q0) qs) eqn:Ha; [|discriminate].
  intros H; inversion H; subst. split; [apply safeb_spec; auto|].
  intros q' Hq'. apply succs_spec in Hq'; auto. rewrite E in Hq'. destruct Hq' as [<-|Hq'].
  - auto.
  - rewrite forallb_forall in Ha. apply rperm_spec, Ha; auto.
Qed.

Fixpoint traj (P : nat) (p : config) : option (list config) :=
  match P with
  | O => Some [p]
  | S P' => match det_next p with
            | Some q => match traj P' q with Some l => Some (p :: l) | None => None end
            | None => None
            end
  end.

Lemma traj_spec P p tj : traj P p = Some tj ->
  nth 0 tj [] = p /\ forall s, (s < P)%nat -> det_next (nth s tj []) = Some (nth (S s) tj []).
Proof.
  revert p tj; induction P as [|P IH]; intros p tj H; simpl in H.
  - inversion H; subst. split; auto. intros; lia.
  - destruct (det_next p) as [q|] eqn:Ed; [|discriminate].
    destruct (traj P q) as [l|] eqn:Et; [|discriminate]. inversion H; subst.
    destruct (IH _ _ Et) as [H0 Hs]. split; auto.
    intros [|s] Hlt; simpl.
    + rewrite H0. auto.
    + apply Hs. lia.
Qed.

Definition minx (p : config) : Z :=
  match p with [] => 0 | r :: rs => fold_left (fun m rb => Z.min m (fst (fst rb))) rs (fst (fst r)) end.
Definition miny (p : config) : Z :=
  match p with [] => 0 | r :: rs => fold_left (fun m rb => Z.min m (snd (fst rb))) rs (snd (fst r)) end.

Definition ffinfo (P : nat) (cl : clus) : option (clus * (list config * loc)) :=
  match traj P (cpat cl) with
  | Some tj =>
      let pP := nth P tj [] in
      let V := (minx pP - minx (cpat cl), miny pP - miny (cpat cl)) in
      if rperm pP (tr V (cpat cl)) then Some (cl, (tj, V)) else None
  | None => None
  end.

Fixpoint ff_infos (P : nat) (n : node) : option (list (clus * (list config * loc))) :=
  match n with
  | [] => Some []
  | cl :: n' => match ffinfo P cl, ff_infos P n' with
                | Some i, Some is => Some (i :: is)
                | _, _ => None
                end
  end.

Definition ff_rob (M : Z) (k : aff) (W : loc) (r1 r2 : srob) : bool :=
  let dx0 := asub (fst (fst r1)) (fst (fst r2)) in
  let dy0 := asub (snd (fst r1)) (snd (fst r2)) in
  let km1 := asub k (acst 1) in
  let dx1 := aadd dx0 (ascale (fst W) km1) in
  let dy1 := aadd dy0 (ascale (snd W) km1) in
  existsb (fun s =>
    if nonneg la lb (asub (aadd (ascale (fst s) dx0) (ascale (snd s) dy0)) (acst M))
    then nonneg la lb (asub (aadd (ascale (fst s) dx1) (ascale (snd s) dy1)) (acst M)) else false) signs.

Definition ff_pair (M : Z) (k : aff) (i1 i2 : clus * (list config * loc)) : bool :=
  let W := (fst (snd (snd i1)) - fst (snd (snd i2)), snd (snd (snd i1)) - snd (snd (snd i2))) in
  forallb (fun r1 => forallb (ff_rob M k W r1) (cl_flat (fst i2))) (cl_flat (fst i1)).

Fixpoint ff_pw (M : Z) (k : aff) (l : list (clus * (list config * loc))) : bool :=
  match l with
  | [] => true
  | i :: is => if forallb (ff_pair M k i) is then ff_pw M k is else false
  end.

Definition ff_next (k : aff) (l : list (clus * (list config * loc))) : node :=
  map (fun i => Cl (aadd (cx (fst i)) (ascale (fst (snd (snd i))) k))
                   (aadd (cy (fst i)) (ascale (snd (snd (snd i))) k)) (cpat (fst i))) l.

Definition ff_ok (P : nat) (k : aff) (l : list (clus * (list config * loc))) : bool :=
  if Nat.ltb 0 P then if nonneg la lb (asub k (acst 1)) then ff_pw (2 * Z.of_nat P + 1) k l
  else false else false.

Section V.
Variables va vb : Z.
Hypothesis Hd : indom la lb va vb.

Definition movers (l : list (clus * (list config * loc))) : list mover :=
  map (fun i => Mv (aev va vb (cx (fst i)), aev va vb (cy (fst i))) (fst (snd i)) (snd (snd i))) l.

Lemma ff_infos_spec P n l : ff_infos P n = Some l ->
  map fst l = n /\ Forall (fun i => traj P (cpat (fst i)) = Some (fst (snd i)) /\
     rperm (nth P (fst (snd i)) []) (tr (snd (snd i)) (cpat (fst i))) = true) l.
Proof.
  revert l; induction n as [|cl n IH]; intros l H; simpl in H.
  - inversion H; subst; auto.
  - destruct (ffinfo P cl) as [i|] eqn:Ei; [|discriminate].
    destruct (ff_infos P n) as [is|] eqn:Eis; [|discriminate]. inversion H; subst.
    destruct (IH _ eq_refl) as [Hm Hf]. unfold ffinfo in Ei.
    destruct (traj P (cpat cl)) as [tj|] eqn:Et; [|discriminate].
    match type of Ei with (if ?b then _ else _) = _ => destruct b eqn:Er end; [|discriminate].
    inversion Ei; subst. simpl. split; [f_equal; auto|]. constructor; auto.
Qed.

Lemma movers_ok P l : Forall (fun i => traj P (cpat (fst i)) = Some (fst (snd i)) /\
     rperm (nth P (fst (snd i)) []) (tr (snd (snd i)) (cpat (fst i))) = true) l ->
  Forall (mover_ok rules P) (movers l).
Proof.
  intros H. unfold movers. apply Forall_map. eapply Forall_impl; [|exact H].
  intros [cl [tj V]] [Ht Hr]; simpl in *. apply traj_spec in Ht as [H0 Hs].
  unfold mover_ok; simpl. split.
  - intros s Hlt. apply det_next_spec. apply Hs; auto.
  - rewrite H0. apply rperm_spec; auto.
Qed.

Lemma mstate_den0 i : nth 0 (fst (snd i)) [] = cpat (fst i) ->
  mstate 0 0 (Mv (aev va vb (cx (fst i)), aev va vb (cy (fst i))) (fst (snd i)) (snd (snd i))) =
  cl_den va vb (fst i).
Proof.
  intros H. unfold mstate, cl_den. cbn [m_anchor m_traj m_V]. f_equal; [|exact H].
  unfold vadd; simpl. f_equal; lia.
Qed.

Lemma gstate0 P l n : ff_infos P n = Some l -> gstate (movers l) 0 0 = den va vb n.
Proof.
  intros H. destruct (ff_infos_spec _ _ _ H) as [Hm Hf]. subst n.
  unfold gstate, den, movers. rewrite !map_map. f_equal. apply map_ext_in.
  intros i Hi. rewrite Forall_forall in Hf. destruct (Hf i Hi) as [Ht _].
  apply traj_spec in Ht as [H0 _]. apply mstate_den0; auto.
Qed.

Lemma gstateK P k l n : ff_infos P n = Some l ->
  gstate (movers l) (aev va vb k) 0 = den va vb (ff_next k l).
Proof.
  intros H. destruct (ff_infos_spec _ _ _ H) as [Hm Hf].
  unfold gstate, den, movers, ff_next. rewrite !map_map. f_equal. apply map_ext_in.
  intros i Hi. rewrite Forall_forall in Hf. destruct (Hf i Hi) as [Ht _].
  apply traj_spec in Ht as [H0 _]. unfold mstate, cl_den. cbn [m_anchor m_traj m_V fst snd cx cy cpat]. f_equal; [|exact H0].
  unfold vadd; simpl. rewrite !aev_add, !aev_scale. apply injective_projections; simpl; rewrite (Z.mul_comm (aev va vb k)); reflexivity.
Qed.

Lemma lin_interp A B M K j : M <= A -> M <= A + (K - 1) * B -> 0 <= j <= K - 1 -> M <= A + j * B.
Proof. intros. destruct (Z.le_gt_cases 0 B); nia. Qed.

Lemma ff_rob_sound M k W r1 r2 j : ff_rob M k W r1 r2 = true -> 0 <= j < aev va vb k ->
  M <= Z.abs (aev va vb (fst (fst r1)) - aev va vb (fst (fst r2)) + j * fst W) +
       Z.abs (aev va vb (snd (fst r1)) - aev va vb (snd (fst r2)) + j * snd W).
Proof.
  unfold ff_rob. intros H Hj. apply existsb_exists in H as [[sx sy] [Hs H]].
  match type of H with (if ?b then _ else _) = _ => destruct b eqn:E1 end; [|discriminate].
  apply (nonneg_sound la lb _ va vb Hd) in E1. apply (nonneg_sound la lb _ va vb Hd) in H.
  cbv zeta in *. repeat rewrite ?aev_sub, ?aev_add, ?aev_scale, ?aev_cst in *. simpl in *.
  set (DX := aev va vb (fst (fst r1)) - aev va vb (fst (fst r2))) in *.
  set (DY := aev va vb (snd (fst r1)) - aev va vb (snd (fst r2))) in *.
  set (K := aev va vb k) in *. destruct W as [Wx Wy]; simpl in *.
  assert (Hl : M <= (sx * DX + sy * DY) + j * (sx * Wx + sy * Wy)).
  { apply (lin_interp _ _ _ K); [lia| |lia]. nia. }
  repeat destruct Hs as [Hs|Hs]; try contradiction; inversion Hs; subst; nia.
Qed.

Lemma in_tr_fst v c p : In p (map fst (tr v c)) -> exists q col, In (q, col) c /\ p = vadd q v.
Proof.
  unfold tr, isoC. rewrite map_map, in_map_iff. intros [[q col] [<- Hin]]. exists q, col.
  split; auto.
Qed.

Lemma ff_pair_sound M k i1 i2 j :
  nth 0 (fst (snd i1)) [] = cpat (fst i1) -> nth 0 (fst (snd i2)) [] = cpat (fst i2) ->
  ff_pair M k i1 i2 = true -> 0 <= j < aev va vb k ->
  far M (mstate j 0 (Mv (aev va vb (cx (fst i1)), aev va vb (cy (fst i1))) (fst (snd i1)) (snd (snd i1))))
        (mstate j 0 (Mv (aev va vb (cx (fst i2)), aev va vb (cy (fst i2))) (fst (snd i2)) (snd (snd i2)))).
Proof.
  intros H1 H2 H Hj p q Hp Hq. unfold mstate in Hp, Hq. cbn [m_anchor m_traj m_V] in Hp, Hq.
  rewrite H1 in Hp. rewrite H2 in Hq.
  apply in_tr_fst in Hp as [p0 [c1 [Hp ->]]]. apply in_tr_fst in Hq as [q0 [c2 [Hq ->]]].
  unfold ff_pair in H. rewrite forallb_forall in H.
  assert (Hr1 : In (aadd (cx (fst i1)) (acst (fst p0)), aadd (cy (fst i1)) (acst (snd p0)), c1) (cl_flat (fst i1))).
  { unfold cl_flat. apply in_map_iff. exists (p0, c1). auto. }
  assert (Hr2 : In (aadd (cx (fst i2)) (acst (fst q0)), aadd (cy (fst i2)) (acst (snd q0)), c2) (cl_flat (fst i2))).
  { unfold cl_flat. apply in_map_iff. exists (q0, c2). auto. }
  specialize (H _ Hr1). rewrite forallb_forall in H. specialize (H _ Hr2).
  apply ff_rob_sound with (j := j) in H; auto. simpl in H. rewrite !aev_add, !aev_cst in H.
  destruct p0, q0, (snd (snd i1)), (snd (snd i2)). unfold dist, vadd; simpl in *. nia.
Qed.

Lemma ff_pw_far M k l j :
  Forall (fun i => nth 0 (fst (snd i)) [] = cpat (fst i)) l ->
  ff_pw M k l = true -> 0 <= j < aev va vb k ->
  pw_far M (map (fun m => mstate j 0 m) (movers l)).
Proof.
  intros H0 H Hj. induction l as [|i is IH]; simpl; auto.
  inversion H0 as [|? ? Hi0 H0']; subst.
  simpl in H. destruct (forallb (ff_pair M k i) is) eqn:E; [|discriminate]. split; [|apply IH; auto].
  rewrite forallb_forall in E. apply Forall_forall. intros c Hc.
  unfold movers in Hc. rewrite map_map in Hc. apply in_map_iff in Hc as [i2 [<- Hi2]].
  rewrite Forall_forall in H0'. apply ff_pair_sound with (k := k); auto.
Qed.

End V.
End Check.
