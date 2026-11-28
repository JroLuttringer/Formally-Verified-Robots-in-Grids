(** * Soundness of a whole certificate graph, with coverage. *)
From Stdlib Require Import ZArith List Bool Lia Permutation.
Import ListNotations.
Require Import Model Exec Inv Sym Clusters Check.
Open Scope Z_scope.

Section Graph.
Variable rules : list rule.
Hypothesis Hne : forall r, In r rules -> r_moves r <> [].
Hypothesis Hunit : forall r m, In r rules -> In m (r_moves r) -> dist m idle <= 1.
Variables la lb : Z.

Lemma ff_sound P k n l va vb e : indom la lb va vb ->
  ff_infos rules P n = Some l -> ff_ok la lb P k l = true ->
  exec_from rules (den va vb n) e ->
  1 <= aev va vb k /\ (0 < P)%nat /\
  Permutation (e (Z.to_nat (aev va vb k) * P)%nat) (den va vb (ff_next k l)) /\
  (forall t, (t < Z.to_nat (aev va vb k) * P)%nat -> safe rules (e t)) /\
  (forall j s, 0 <= j < aev va vb k -> (s < P)%nat ->
     Permutation (e (Z.to_nat j * P + s)%nat) (gstate (movers va vb l) j s)).
Proof.
  intros Hd Hi Hok He. unfold ff_ok in Hok.
  destruct (Nat.ltb_spec 0 P) as [HP|]; [|discriminate].
  destruct (nonneg la lb (asub k (acst 1))) eqn:Hk; [|discriminate].
  apply (nonneg_sound _ _ _ va vb Hd) in Hk. rewrite aev_sub, aev_cst in Hk.
  destruct (ff_infos_spec rules P n l Hi) as [Hm Hf].
  assert (Hok' := movers_ok rules Hne va vb P l Hf).
  assert (H0 : Forall (fun i => nth 0 (fst (snd i)) [] = cpat (fst i)) l).
  { eapply Forall_impl; [|exact Hf]. intros i [Ht _]. apply traj_spec in Ht. tauto. }
  rewrite <- (gstate0 rules va vb P l n Hi) in He.
  destruct (fast_forward rules Hunit P (movers va vb l) (aev va vb k) e HP Hok') as [H1 [H2 H3]]; auto.
  - intros j Hj. apply (ff_pw_far la lb va vb Hd _ k); auto.
  - lia.
  - split; [lia|]. split; [auto|]. split; [rewrite <- (gstateK rules va vb P k l n Hi); exact H1|].
    split; auto.
Qed.

Variable get : Z -> option cnode.
Variable N : Z.

Fixpoint zr (n : nat) (z : Z) : list Z :=
  match n with O => [] | S n' => z :: zr n' (z + 1) end.

Lemma in_zr n z i : In i (zr n z) <-> z <= i < z + Z.of_nat n.
Proof.
  revert z; induction n as [|n IH]; intros z; simpl; [lia|].
  rewrite IH. lia.
Qed.

Definition zrange (n : Z) : list Z := zr (Z.to_nat n) 0.
Variable target : list srob.

Definition succ_found (i : Z) (cn : cnode) (n' : node) : bool :=
  existsb (fun j => if Z.ltb i j then if Z.ltb j N then
      match get j with Some cj => sperm (flat n') (flat (c_node cj)) | None => false end
      else false else false) (c_succ cn).

Definition check_node (i : Z) (cn : cnode) : bool :=
  match c_kind cn with
  | KTerm => sperm (flat (c_node cn)) target
  | KStep => if step_ok rules la lb (c_node cn) then forallb (succ_found i cn) (step_succs rules (c_node cn)) else false
  | KFF k P => match ff_infos rules P (c_node cn) with
               | Some l => if ff_ok la lb P k l then succ_found i cn (ff_next k l) else false
               | None => false
               end
  end.

Definition check_graph : bool :=
  forallb (fun i => match get i with Some cn => check_node i cn | None => false end) (zrange N).

Definition node_cells (va vb : Z) (cn : cnode) (v : loc) : Prop :=
  occupied (den va vb (c_node cn)) v \/
  match c_kind cn with
  | KFF k P => exists l, ff_infos rules P (c_node cn) = Some l /\
       exists j s, 0 <= j < aev va vb k /\ (s < P)%nat /\ occupied (gstate (movers va vb l) j s) v
  | _ => False
  end.

Definition mem (j : Z) (R : list Z) : bool := existsb (Z.eqb j) R.

Lemma mem_In j R : mem j R = true <-> In j R.
Proof.
  unfold mem. rewrite existsb_exists. split.
  - intros [x [Hx He]]. apply Z.eqb_eq in He. subst; auto.
  - intros H. exists j. split; auto. apply Z.eqb_refl.
Qed.

(** [R]: nodes reachable from the start while avoiding [d]; [avoid_ok] checks
    that it is closed and contains no terminal, so [d] is unavoidable. *)
Definition avoid_ok (d : Z) (R : list Z) : bool :=
  (if Z.eqb d 0 then true else mem 0 R) &&
  forallb (fun i => negb (Z.eqb i d) &&
     match get i with
     | Some cn => match c_kind cn with
                  | KTerm => false
                  | _ => forallb (fun j => Z.eqb j d || mem j R) (c_succ cn)
                  end
     | None => false
     end) R.

Definition compute_R (d : Z) : list Z :=
  fold_left (fun acc i =>
    if Z.eqb i d then acc else
    if Z.eqb i 0 then i :: acc else
    if existsb (fun i' => match get i' with Some cn => mem i (c_succ cn) | None => false end) acc
    then i :: acc else acc) (zrange N) [].

Lemma occupied_perm c d v : Permutation c d -> occupied c v -> occupied d v.
Proof. intros Hp H. unfold occupied in *. eapply Permutation_in; [apply Permutation_map|]; eauto. Qed.

Lemma succ_found_spec i cn n' : succ_found i cn n' = true ->
  exists j cj, In j (c_succ cn) /\ i < j < N /\ get j = Some cj /\
    forall va vb, Permutation (den va vb n') (den va vb (c_node cj)).
Proof.
  unfold succ_found. intros H. apply existsb_exists in H as [j [Hj H]].
  destruct (Z.ltb_spec i j); [|discriminate]. destruct (Z.ltb_spec j N); [|discriminate].
  destruct (get j) as [cj|] eqn:Eg; [|discriminate].
  exists j, cj. repeat split; auto. intros va vb. apply den_perm; auto.
Qed.

Lemma avoid_step d R i cn j : avoid_ok d R = true -> In i R -> get i = Some cn -> In j (c_succ cn) ->
  j = d \/ In j R.
Proof.
  unfold avoid_ok. intros H Hi Hg Hj. apply andb_true_iff in H as [_ H].
  rewrite forallb_forall in H. specialize (H i Hi). rewrite Hg in H.
  apply andb_true_iff in H as [_ H].
  destruct (c_kind cn); try discriminate; rewrite forallb_forall in H; specialize (H j Hj);
  apply orb_true_iff in H as [H|H]; [left; apply Z.eqb_eq; auto | right; apply mem_In; auto
                                    |left; apply Z.eqb_eq; auto | right; apply mem_In; auto].
Qed.

Lemma avoid_noterm d R i cn : avoid_ok d R = true -> In i R -> get i = Some cn -> c_kind cn <> KTerm.
Proof.
  unfold avoid_ok. intros H Hi Hg Hk. apply andb_true_iff in H as [_ H].
  rewrite forallb_forall in H. specialize (H i Hi). rewrite Hg, Hk in H.
  rewrite andb_false_r in H. discriminate.
Qed.

Lemma avoid_start d R : avoid_ok d R = true -> 0 = d \/ In 0 R.
Proof.
  unfold avoid_ok. intros H. apply andb_true_iff in H as [H _].
  destruct (Z.eqb_spec d 0); auto. right. apply mem_In; auto.
Qed.

Lemma check_graph_node i : check_graph = true -> 0 <= i < N ->
  exists cn, get i = Some cn /\ check_node i cn = true.
Proof.
  unfold check_graph. intros H Hi. rewrite forallb_forall in H.
  specialize (H i ltac:(unfold zrange; apply in_zr; lia)). destruct (get i) as [cn|]; [|discriminate]. eauto.
Qed.

Definition result (va vb : Z) (i : Z) (e : nat -> config) (T : nat) : Prop :=
  Permutation (e T) (map (srob_den va vb) target) /\ (forall t, (t < T)%nat -> safe rules (e t)) /\
  forall d R cd, get d = Some cd -> avoid_ok d R = true -> (i = d \/ In i R) ->
    forall v, node_cells va vb cd v -> exists t, (t <= T)%nat /\ occupied (e t) v.

Lemma graph_sound_aux va vb : check_graph = true -> indom la lb va vb ->
  forall m i cn, (Z.to_nat (N - i) <= m)%nat -> 0 <= i < N -> get i = Some cn ->
  forall e, exec_from rules (den va vb (c_node cn)) e ->
  exists T, result va vb i e T /\ (c_kind cn <> KTerm -> (1 <= T)%nat).
Proof.
  intros Hc Hd m. induction m as [|m IH]; intros i cn Hm Hi Hg e He; [lia|].
  destruct (check_graph_node i Hc Hi) as [cn' [Hg' Hck]]. rewrite Hg in Hg'. inversion Hg'; subst cn'.
  pose proof He as [He0 Hes].
  (* coverage at the node itself, time 0 *)
  assert (Hself : forall v, occupied (den va vb (c_node cn)) v -> occupied (e 0%nat) v).
  { intros v Hv. eapply occupied_perm; [symmetry; exact He0|]; auto. }
  unfold check_node in Hck. destruct (c_kind cn) as [| |k P] eqn:Ek.
  - (* terminal *)
    exists 0%nat. split; [|intros Hk; congruence]. split; [|split].
    + rewrite He0, den_flat. apply Permutation_map, sperm_spec; auto.
    + intros; lia.
    + intros d R cd Hgd Hav [<-|HiR] v Hv.
      * rewrite Hg in Hgd. inversion Hgd; subst cd. exists 0%nat. split; auto.
        destruct Hv as [Hv|Hv]; [auto|]. rewrite Ek in Hv. contradiction.
      * exfalso. eapply avoid_noterm; eauto.
  - (* concrete round *)
    destruct (step_ok rules la lb (c_node cn)) eqn:Hok; [|discriminate].
    destruct (step_perm' rules _ _ _ He0 (Hes 0%nat)) as [d' [Hd' Hp']].
    destruct (step_succs_sound rules Hne la lb _ va vb _ Hd Hok Hd') as [n' [Hn' ->]].
    rewrite forallb_forall in Hck. specialize (Hck _ Hn').
    destruct (succ_found_spec _ _ _ Hck) as [j [cj [Hj [Hij [Hgj Hpj]]]]].
    assert (He' := exec_shift rules _ _ 1 _ He (perm_trans Hp' (Hpj va vb))).
    destruct (IH j cj ltac:(lia) ltac:(lia) Hgj _ He') as [T' [[HT1 [HT2 HT3]] _]].
    exists (S T'). split; [|intros; lia]. split; [|split].
    + exact HT1.
    + intros [|t] Ht.
      * eapply safe_perm; [symmetry; exact He0|]. eapply step_ok_safe; eauto.
      * apply (HT2 t). lia.
    + intros d R cd Hgd Hav [<-|HiR] v Hv.
      * rewrite Hg in Hgd. inversion Hgd; subst cd. exists 0%nat. split; [lia|].
        destruct Hv as [Hv|Hv]; [auto|]. rewrite Ek in Hv. contradiction.
      * destruct (HT3 d R cd Hgd Hav (avoid_step d R i cn j Hav HiR Hg Hj) v Hv) as [t [Ht Hocc]].
        exists (S t). split; [lia|]. auto.
  - (* fast-forward *)
    destruct (ff_infos rules P (c_node cn)) as [l|] eqn:Hi'; [|discriminate].
    destruct (ff_ok la lb P k l) eqn:Hok; [|discriminate].
    destruct (ff_sound P k _ l va vb e Hd Hi' Hok He) as [HK [HP [Hp [Hs Hcov]]]].
    destruct (succ_found_spec _ _ _ Hck) as [j [cj [Hj [Hij [Hgj Hpj]]]]].
    set (KP := (Z.to_nat (aev va vb k) * P)%nat) in *.
    assert (He' := exec_shift rules _ _ KP _ He (perm_trans Hp (Hpj va vb))).
    destruct (IH j cj ltac:(lia) ltac:(lia) Hgj _ He') as [T' [[HT1 [HT2 HT3]] _]].
    exists (KP + T')%nat. split.
    2:{ intros _. assert (1 <= Z.to_nat (aev va vb k))%nat by lia. unfold KP. nia. }
    split; [|split].
    + exact HT1.
    + intros t Ht. destruct (Nat.lt_ge_cases t KP) as [Hlt|Hge]; auto.
      replace t with (KP + (t - KP))%nat by lia. apply HT2. lia.
    + intros d R cd Hgd Hav [<-|HiR] v Hv.
      * rewrite Hg in Hgd. inversion Hgd; subst cd.
        destruct Hv as [Hv|Hv]; [exists 0%nat; split; [lia|auto]|]. rewrite Ek in Hv.
        destruct Hv as [l' [Hl' [jj [s [Hjj [Hss Hocc]]]]]]. rewrite Hi' in Hl'. inversion Hl'; subst l'.
        exists (Z.to_nat jj * P + s)%nat. split.
        -- unfold KP. assert (Z.to_nat jj + 1 <= Z.to_nat (aev va vb k))%nat by lia. nia.
        -- eapply occupied_perm; [symmetry; apply Hcov; auto|]. auto.
      * destruct (HT3 d R cd Hgd Hav (avoid_step d R i cn j Hav HiR Hg Hj) v Hv) as [t [Ht Hocc]].
        exists (KP + t)%nat. split; [lia|]. auto.
Qed.

(** ** Coverage items: a robot of an unavoidable node, or the sweep of a robot
    during an unavoidable fast-forward.  [item_iv] gives the column and the
    interval of rows covered. *)
Inductive item := IPt (d : Z) (r : nat) | IRay (d : Z) (ci s r : nat).

Definition item_d (it : item) : Z := match it with IPt d _ => d | IRay d _ _ _ => d end.

Definition item_iv (it : item) : option (aff * aff * aff) :=
  match it with
  | IPt d r =>
      match get d with
      | Some cd => match nth_error (flat (c_node cd)) r with
                   | Some (x, y, _) => Some (x, y, y)
                   | None => None
                   end
      | None => None
      end
  | IRay d ci s r =>
      match get d with
      | Some cd =>
          match c_kind cd with
          | KFF k P =>
              if Nat.ltb s P then
              match ff_infos rules P (c_node cd) with
              | Some l =>
                  match nth_error l ci with
                  | Some (cl, (tj, V)) =>
                      match nth_error (nth s tj []) r with
                      | Some ((px, py), _) =>
                          let x := aadd (cx cl) (acst px) in
                          let y0 := aadd (cy cl) (acst py) in
                          if Z.eqb (fst V) 0 then
                            if Z.eqb (snd V) 1 then Some (x, y0, aadd y0 (asub k (acst 1)))
                            else if Z.eqb (snd V) (-1) then Some (x, asub y0 (asub k (acst 1)), y0)
                            else None
                          else None
                      | None => None
                      end
                  | None => None
                  end
              | None => None
              end
              else None
          | _ => None
          end
      | None => None
      end
  end.

Lemma in_gstate ms j s m v : In m ms -> occupied (mstate j s m) v -> occupied (gstate ms j s) v.
Proof.
  intros Hm Hv. unfold gstate, occupied in *. rewrite concat_map, map_map.
  apply in_concat. exists (map fst (mstate j s m)). split; auto.
  apply in_map_iff. exists m. auto.
Qed.

Lemma item_iv_sound va vb it x lo hi : indom la lb va vb -> item_iv it = Some (x, lo, hi) ->
  forall y, aev va vb lo <= y <= aev va vb hi ->
  exists cd, get (item_d it) = Some cd /\ node_cells va vb cd (aev va vb x, y).
Proof.
  intros Hd H y Hy. destruct it as [d r | d ci s r]; simpl in *.
  - destruct (get d) as [cd|]; [|discriminate]. exists cd. split; auto. left.
    destruct (nth_error (flat (c_node cd)) r) as [[[x' y'] col]|] eqn:E; [|discriminate].
    injection H as Hx Hlo Hhi. subst x lo hi.
    assert (y = aev va vb y') by lia. subst y.
    unfold occupied. rewrite den_flat, map_map. apply in_map_iff.
    exists (x', y', col). split; auto. apply nth_error_In with r; auto.
  - destruct (get d) as [cd|]; [|discriminate]. exists cd. split; auto. right.
    destruct (c_kind cd) as [| |k P]; try discriminate.
    destruct (Nat.ltb_spec s P) as [Hs|]; [|discriminate].
    destruct (ff_infos rules P (c_node cd)) as [l|] eqn:El; [|discriminate].
    destruct (nth_error l ci) as [[cl [tj [Vx Vy]]]|] eqn:Ec; [|discriminate].
    destruct (nth_error (nth s tj []) r) as [[[px py] col]|] eqn:Er; [|discriminate].
    simpl in H. exists l. split; auto.
    set (m := Mv (aev va vb (cx cl), aev va vb (cy cl)) tj (Vx, Vy)).
    assert (Hm : In m (movers va vb l)).
    { unfold movers. apply in_map_iff. exists (cl, (tj, (Vx, Vy))). split; auto.
      apply nth_error_In with ci; auto. }
    assert (Hin : In ((px, py), col) (nth s tj [])) by (apply nth_error_In with r; auto).
    assert (Hocc : forall j, occupied (mstate j s m) (vadd (px, py) (vadd (aev va vb (cx cl), aev va vb (cy cl)) (j * Vx, j * Vy)))).
    { intros j. unfold occupied, mstate, tr, isoC. simpl. rewrite map_map. apply in_map_iff.
      exists ((px, py), col). split; auto. }
    destruct (Z.eqb_spec Vx 0); [|discriminate]. subst Vx.
    destruct (Z.eqb_spec Vy 1).
    + inversion H; subst. repeat rewrite ?aev_add, ?aev_sub, ?aev_cst in Hy. rewrite aev_add, aev_cst.
      set (j := y - (aev va vb (cy cl) + py)).
      exists j, s. split; [lia|]. split; auto. eapply in_gstate; eauto.
      specialize (Hocc j). unfold vadd in Hocc; simpl in Hocc.
      replace (aev va vb (cx cl) + px) with (px + (aev va vb (cx cl) + j * 0)) by lia.
      replace y with (py + (aev va vb (cy cl) + j * 1)) by lia. auto.
    + destruct (Z.eqb_spec Vy (-1)).
      * inversion H; subst. repeat rewrite ?aev_add, ?aev_sub, ?aev_cst in Hy. rewrite aev_add, aev_cst.
        set (j := (aev va vb (cy cl) + py) - y).
        exists j, s. split; [lia|]. split; auto. eapply in_gstate; eauto.
        specialize (Hocc j). unfold vadd in Hocc; simpl in Hocc.
        replace (aev va vb (cx cl) + px) with (px + (aev va vb (cx cl) + j * 0)) by lia.
        replace y with (py + (aev va vb (cy cl) + j * -1)) by lia. auto.
      * discriminate.
Qed.

Fixpoint chain (xc reach : aff) (ivs : list (aff * aff * aff)) (hi : aff) : bool :=
  match ivs with
  | [] => nonneg la lb (asub reach hi)
  | (x, s, e) :: rest =>
      if aeqb x xc then if nonneg la lb (asub (aadd reach (acst 1)) s) then chain xc e rest hi else false
      else false
  end.

Lemma chain_sound va vb xc reach ivs hi : indom la lb va vb -> chain xc reach ivs hi = true ->
  forall y, aev va vb reach < y <= aev va vb hi ->
  exists s e, In (xc, s, e) ivs /\ aev va vb s <= y <= aev va vb e.
Proof.
  intros Hd. revert reach. induction ivs as [|[[x s] e] rest IH]; intros reach H y Hy; simpl in H.
  - apply (nonneg_sound _ _ _ va vb Hd) in H. rewrite aev_sub in H. lia.
  - destruct (aeqb x xc) eqn:Ex; [|discriminate]. apply aeqb_eq in Ex; subst x.
    destruct (nonneg la lb (asub (aadd reach (acst 1)) s)) eqn:Hs; [|discriminate].
    apply (nonneg_sound _ _ _ va vb Hd) in Hs. rewrite aev_sub, aev_add, aev_cst in Hs.
    destruct (Z.le_gt_cases y (aev va vb e)).
    + exists s, e. split; [left; auto|]. lia.
    + destruct (IH e H y ltac:(lia)) as [s' [e' [Hin Hy']]]. exists s', e'. split; [right|]; auto.
Qed.

Fixpoint opt_all {X} (l : list (option X)) : option (list X) :=
  match l with
  | [] => Some []
  | Some x :: l' => match opt_all l' with Some r => Some (x :: r) | None => None end
  | None :: _ => None
  end.

Lemma opt_all_in {X Y} (f : Y -> option X) l r x : opt_all (map f l) = Some r -> In x r ->
  exists y, In y l /\ f y = Some x.
Proof.
  revert r; induction l as [|y l IH]; intros r H Hx; simpl in H.
  - inversion H; subst. contradiction.
  - destruct (f y) as [x'|] eqn:Ef; [|discriminate].
    destruct (opt_all (map f l)) as [r'|] eqn:Er; [|discriminate]. inversion H; subst.
    destruct Hx as [<-|Hx].
    + exists y. split; [left|]; auto.
    + destruct (IH r' eq_refl Hx) as [y' [Hy' Hf]]. exists y'. split; [right|]; auto.
Qed.

Definition cov_check (xc lo hi : aff) (its : list item) : bool :=
  if forallb (fun it => avoid_ok (item_d it) (compute_R (item_d it))) its then
    match opt_all (map item_iv its) with
    | Some ivs => chain xc (asub lo (acst 1)) ivs hi
    | None => false
    end
  else false.

Theorem cert_sound va vb cn0 e : check_graph = true -> 0 < N -> get 0 = Some cn0 ->
  indom la lb va vb -> exec_from rules (den va vb (c_node cn0)) e ->
  exists T, (c_kind cn0 <> KTerm -> (1 <= T)%nat) /\ Permutation (e T) (map (srob_den va vb) target) /\
    (forall t, (t < T)%nat -> safe rules (e t)) /\
    forall xc lo hi its, cov_check xc lo hi its = true ->
      forall y, aev va vb lo <= y <= aev va vb hi ->
        exists t, (t <= T)%nat /\ occupied (e t) (aev va vb xc, y).
Proof.
  intros Hc HN Hg Hd He.
  destruct (graph_sound_aux va vb Hc Hd (Z.to_nat N) 0 cn0 ltac:(lia) ltac:(lia) Hg e He) as [T [[H1 [H2 H3]] H4]].
  exists T. split; auto. split; auto. split; auto.
  intros xc lo hi its Hcov y Hy. unfold cov_check in Hcov.
  destruct (forallb (fun it => avoid_ok (item_d it) (compute_R (item_d it))) its) eqn:Hav; [|discriminate].
  destruct (opt_all (map item_iv its)) as [ivs|] eqn:Eo; [|discriminate].
  destruct (chain_sound va vb xc _ ivs hi Hd Hcov y) as [s [e' [Hin Hy']]].
  { rewrite aev_sub, aev_cst. lia. }
  destruct (opt_all_in item_iv its ivs _ Eo Hin) as [it [Hit Hiv]].
  destruct (item_iv_sound va vb it xc s e' Hd Hiv y Hy') as [cd [Hgd Hcells]].
  rewrite forallb_forall in Hav. specialize (Hav it Hit).
  eapply H3; eauto. apply avoid_start in Hav. destruct Hav; auto.
Qed.

End Graph.
