(** * Symbolic configurations: clusters with concrete patterns and anchors that
    are affine in two integer parameters [a], [b] (assumed [a >= la], [b >= lb]). *)
From Stdlib Require Import ZArith List Bool Lia Permutation.
Import ListNotations.
Require Import Model Exec Inv.
Open Scope Z_scope.

(** ** Affine expressions [k + ca*a + cb*b] *)
Record aff := Aff { ak : Z; aa : Z; ab : Z }.

Definition aev (va vb : Z) (e : aff) : Z := ak e + aa e * va + ab e * vb.
Definition acst (k : Z) : aff := Aff k 0 0.
Definition aadd (e f : aff) : aff := Aff (ak e + ak f) (aa e + aa f) (ab e + ab f).
Definition ascale (n : Z) (e : aff) : aff := Aff (n * ak e) (n * aa e) (n * ab e).
Definition asub (e f : aff) : aff := aadd e (ascale (-1) f).

Lemma aev_cst va vb k : aev va vb (acst k) = k.
Proof. unfold aev, acst; simpl; lia. Qed.
Lemma aev_add va vb e f : aev va vb (aadd e f) = aev va vb e + aev va vb f.
Proof. unfold aev, aadd; simpl; lia. Qed.
Lemma aev_scale va vb n e : aev va vb (ascale n e) = n * aev va vb e.
Proof. unfold aev, ascale; simpl; lia. Qed.
Lemma aev_sub va vb e f : aev va vb (asub e f) = aev va vb e - aev va vb f.
Proof. unfold asub. rewrite aev_add, aev_scale. lia. Qed.

Definition aeqb (e f : aff) : bool :=
  if Z.eqb (ak e) (ak f) then if Z.eqb (aa e) (aa f) then Z.eqb (ab e) (ab f) else false else false.

Lemma aeqb_eq e f : aeqb e f = true <-> e = f.
Proof.
  destruct e as [k a b], f as [k' a' b']; unfold aeqb; simpl.
  destruct (Z.eqb_spec k k'), (Z.eqb_spec a a'), (Z.eqb_spec b b'); split; intro H;
    subst; try congruence; inversion H; congruence.
Qed.

(** symbolic robot: (x, y, color) *)
Definition srob := (aff * aff * color)%type.

Definition srob_eqb (r s : srob) : bool :=
  if aeqb (fst (fst r)) (fst (fst s)) then
  if aeqb (snd (fst r)) (snd (fst s)) then color_eqb (snd r) (snd s) else false else false.

Lemma srob_eqb_eq r s : srob_eqb r s = true <-> r = s.
Proof.
  destruct r as [[x y] c], s as [[x' y'] c']; unfold srob_eqb; simpl.
  destruct (aeqb x x') eqn:E1; [apply aeqb_eq in E1; subst|].
  - destruct (aeqb y y') eqn:E2; [apply aeqb_eq in E2; subst|].
    + rewrite color_eqb_eq. split; congruence.
    + split; intro H; [discriminate|]. inversion H; subst.
      assert (aeqb y' y' = true) by (apply aeqb_eq; auto). congruence.
  - split; intro H; [discriminate|]. inversion H; subst.
    assert (aeqb x' x' = true) by (apply aeqb_eq; auto). congruence.
Qed.

(** ** Multiset equality *)
Fixpoint remove1 {X} (eqb : X -> X -> bool) (x : X) (l : list X) : option (list X) :=
  match l with
  | [] => None
  | y :: ys => if eqb x y then Some ys else
               match remove1 eqb x ys with Some r => Some (y :: r) | None => None end
  end.

Fixpoint perm_eqb {X} (eqb : X -> X -> bool) (l1 l2 : list X) : bool :=
  match l1 with
  | [] => match l2 with [] => true | _ => false end
  | x :: xs => match remove1 eqb x l2 with Some l2' => perm_eqb eqb xs l2' | None => false end
  end.

Lemma remove1_perm {X} eqb (Heq : forall x y : X, eqb x y = true <-> x = y) x l l' :
  remove1 eqb x l = Some l' -> Permutation l (x :: l').
Proof.
  revert l'; induction l as [|y ys IH]; intros l' H; simpl in H; [discriminate|].
  destruct (eqb x y) eqn:E.
  - apply Heq in E; subst. inversion H; subst. auto.
  - destruct (remove1 eqb x ys) as [r|] eqn:Er; [|discriminate]. inversion H; subst.
    specialize (IH r eq_refl). rewrite IH. apply perm_swap.
Qed.

Lemma perm_eqb_spec {X} eqb (Heq : forall x y : X, eqb x y = true <-> x = y) l1 l2 :
  perm_eqb eqb l1 l2 = true -> Permutation l1 l2.
Proof.
  revert l2; induction l1 as [|x xs IH]; intros l2 H; simpl in H.
  - destruct l2; [auto|discriminate].
  - destruct (remove1 eqb x l2) as [l2'|] eqn:E; [|discriminate].
    apply remove1_perm in E; auto. rewrite E. constructor. apply IH; auto.
Qed.

Definition rperm (c d : config) : bool := perm_eqb robot_eqb c d.
Lemma rperm_spec c d : rperm c d = true -> Permutation c d.
Proof. apply perm_eqb_spec, robot_eqb_eq. Qed.

Definition sperm (c d : list srob) : bool := perm_eqb srob_eqb c d.
Lemma sperm_spec c d : sperm c d = true -> Permutation c d.
Proof. apply perm_eqb_spec, srob_eqb_eq. Qed.

(** ** Clusters and symbolic nodes *)
Record clus := Cl { cx : aff; cy : aff; cpat : config }.
Definition node := list clus.

Definition id4 : sym := Sym false 0.
Definition tr (v : loc) (c : config) : config := isoC id4 v c.

Lemma id4_D4 : In id4 D4.
Proof. simpl; tauto. Qed.

Section Val.
Variables va vb : Z.

Definition cl_den (cl : clus) : config := tr (aev va vb (cx cl), aev va vb (cy cl)) (cpat cl).
Definition den (n : node) : config := concat (map cl_den n).

Definition srob_den (r : srob) : robot := ((aev va vb (fst (fst r)), aev va vb (snd (fst r))), snd r).

Definition cl_flat (cl : clus) : list srob :=
  map (fun rb => (aadd (cx cl) (acst (fst (fst rb))), aadd (cy cl) (acst (snd (fst rb))), snd rb)) (cpat cl).
Definition flat (n : node) : list srob := concat (map cl_flat n).

Lemma cl_den_flat cl : cl_den cl = map srob_den (cl_flat cl).
Proof.
  unfold cl_den, cl_flat, tr, isoC. rewrite map_map. apply map_ext.
  intros [[x y] col]. unfold isoR, isoP, srob_den, vadd; simpl. rewrite !aev_add, !aev_cst.
  f_equal. f_equal; lia.
Qed.

Lemma den_flat n : den n = map srob_den (flat n).
Proof.
  unfold den, flat. induction n as [|cl n IH]; simpl; auto.
  rewrite map_app, IH, cl_den_flat. auto.
Qed.

Lemma den_perm n n' : sperm (flat n) (flat n') = true -> Permutation (den n) (den n').
Proof. intros H. rewrite !den_flat. apply Permutation_map, sperm_spec; auto. Qed.

End Val.

(** ** Sound sign test on the domain [a >= la, b >= lb] *)
Section Dom.
Variables la lb : Z.

Definition nonneg (e : aff) : bool :=
  if Z.leb 0 (aa e) then if Z.leb 0 (ab e) then Z.leb 0 (ak e + aa e * la + ab e * lb) else false else false.

Definition indom (va vb : Z) : Prop := la <= va /\ lb <= vb.

Lemma nonneg_sound e va vb : indom va vb -> nonneg e = true -> 0 <= aev va vb e.
Proof.
  unfold nonneg, aev, indom. intros [Ha Hb].
  destruct (Z.leb_spec 0 (aa e)); destruct (Z.leb_spec 0 (ab e)); try discriminate.
  intros Hk. apply Z.leb_le in Hk. nia.
Qed.

(** [M <= |dx| + |dy|] by exhibiting signs *)
Definition signs : list (Z * Z) := [(1, 1); (1, -1); (-1, 1); (-1, -1)].

Definition lin_ge (M : Z) (dx dy : aff) : bool :=
  existsb (fun s => nonneg (asub (aadd (ascale (fst s) dx) (ascale (snd s) dy)) (acst M))) signs.

Lemma lin_ge_sound M dx dy va vb : indom va vb -> lin_ge M dx dy = true ->
  M <= Z.abs (aev va vb dx) + Z.abs (aev va vb dy).
Proof.
  intros Hd H. apply existsb_exists in H as [[sx sy] [Hs H]].
  apply (nonneg_sound _ va vb Hd) in H.
  rewrite aev_sub, aev_add, !aev_scale, aev_cst in H. simpl in *.
  repeat destruct Hs as [Hs|Hs]; try contradiction; inversion Hs; subst; lia.
Qed.

Definition far_s (M : Z) (r1 r2 : srob) : bool :=
  lin_ge M (asub (fst (fst r1)) (fst (fst r2))) (asub (snd (fst r1)) (snd (fst r2))).

Definition far_cls (M : Z) (c1 c2 : clus) : bool :=
  forallb (fun r1 => forallb (far_s M r1) (cl_flat c2)) (cl_flat c1).

Fixpoint far_pw (M : Z) (n : node) : bool :=
  match n with
  | [] => true
  | c :: cs => if forallb (far_cls M c) cs then far_pw M cs else false
  end.

Lemma far_cls_sound M c1 c2 va vb : indom va vb -> far_cls M c1 c2 = true ->
  far M (cl_den va vb c1) (cl_den va vb c2).
Proof.
  intros Hd H p q Hp Hq. rewrite cl_den_flat, map_map in Hp, Hq.
  apply in_map_iff in Hp as [r1 [<- Hr1]]. apply in_map_iff in Hq as [r2 [<- Hr2]].
  unfold far_cls in H. rewrite forallb_forall in H. specialize (H r1 Hr1).
  rewrite forallb_forall in H. specialize (H r2 Hr2).
  apply (lin_ge_sound _ _ _ va vb Hd) in H. rewrite !aev_sub in H.
  unfold dist, srob_den; simpl. lia.
Qed.

End Dom.

(** ** Concrete lemmas on lists of clusters *)
Fixpoint pw_far (M : Z) (l : list config) : Prop :=
  match l with
  | [] => True
  | c :: cs => Forall (far M c) cs /\ pw_far M cs
  end.

Lemma far_concat M c cs : Forall (far M c) cs -> far M c (concat cs).
Proof.
  intros H p q Hp Hq. rewrite concat_map in Hq. apply in_concat in Hq as [l [Hl Hq]].
  apply in_map_iff in Hl as [c' [<- Hc']]. rewrite Forall_forall in H. apply (H c'); auto.
Qed.

Lemma far_pw_sound la lb M n va vb : indom la lb va vb -> far_pw la lb M n = true ->
  pw_far M (map (cl_den va vb) n).
Proof.
  intros Hd. induction n as [|c cs IH]; simpl; auto.
  destruct (forallb (far_cls la lb M c) cs) eqn:E; [|discriminate]. intros H. split; auto.
  rewrite forallb_forall in E. apply Forall_forall. intros x Hx.
  apply in_map_iff in Hx as [c' [<- Hc']]. eapply far_cls_sound; eauto.
Qed.

Lemma far_mono M M' c1 c2 : M' <= M -> far M c1 c2 -> far M' c1 c2.
Proof. intros Hm H p q Hp Hq. specialize (H p q Hp Hq). lia. Qed.

Lemma pw_far_mono M M' l : M' <= M -> pw_far M l -> pw_far M' l.
Proof.
  induction l as [|c cs IH]; simpl; auto. intros Hm [H1 H2]. split; auto.
  eapply Forall_impl; [|exact H1]. intros; eapply far_mono; eauto.
Qed.
