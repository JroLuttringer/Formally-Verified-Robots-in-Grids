(** * The shape S(a, b), concrete and symbolic. *)
From Stdlib Require Import ZArith List Bool Lia Permutation.
Import ListNotations.
Require Import Model Exec Inv Sym.
Open Scope Z_scope.

(** [S(a,b)] in its own frame: bottom beacon [A] at (0,0), moving group
    [D,A] at (0,8),(0,9), pebble [C] at (-1,a), top beacon [A] at (-1,a+b). *)
Definition S_list (a b : Z) : config :=
  [((0, 0), A); ((0, 8), D); ((0, 9), A); ((-1, a), C); ((-1, a + b), A)].

(** [S(a,b)] placed by the isometry [x |-> g x + t] *)
Definition Sconf (g : sym) (t : loc) (a b : Z) : config := isoC g t (S_list a b).

Definition S_sym (ea eb : aff) : list srob :=
  [(acst 0, acst 0, A); (acst 0, acst 8, D); (acst 0, acst 9, A);
   (acst (-1), ea, C); (acst (-1), aadd ea eb, A)].

Definition sshift (dx dy : aff) (l : list srob) : list srob :=
  map (fun r => (aadd (fst (fst r)) dx, aadd (snd (fst r)) dy, snd r)) l.

Definition srot180 (l : list srob) : list srob :=
  map (fun r => (ascale (-1) (fst (fst r)), ascale (-1) (snd (fst r)), snd r)) l.

Definition trip_target (ea eb : aff) : list srob :=
  sshift (acst 2) (acst 0) (S_sym (aadd ea (acst 2)) (asub eb (acst 2))).

Definition corner_target (ea : aff) : list srob :=
  sshift (acst (-7)) (aadd ea (acst 5)) (srot180 (S_sym (acst 9) (asub ea (acst 4)))).

Lemma S_sym_den va vb ea eb :
  map (srob_den va vb) (S_sym ea eb) = S_list (aev va vb ea) (aev va vb eb).
Proof. unfold S_sym, S_list, srob_den; simpl. rewrite !aev_add, !aev_cst. reflexivity. Qed.

Lemma trip_target_den va vb ea eb :
  map (srob_den va vb) (trip_target ea eb) =
  Sconf (Sym false 0) (2, 0) (aev va vb ea + 2) (aev va vb eb - 2).
Proof.
  unfold trip_target, sshift, S_sym, Sconf, S_list, isoC, isoR, isoP, srob_den, vadd; simpl.
  repeat rewrite ?aev_add, ?aev_sub, ?aev_cst. repeat f_equal; lia.
Qed.

Lemma corner_target_den va vb ea :
  map (srob_den va vb) (corner_target ea) =
  Sconf (Sym false 2) (-7, aev va vb ea + 5) 9 (aev va vb ea - 4).
Proof.
  unfold corner_target, sshift, srot180, S_sym, Sconf, S_list, isoC, isoR, isoP, srob_den, vadd; simpl.
  unfold rot90; simpl.
  repeat rewrite ?aev_add, ?aev_sub, ?aev_scale, ?aev_cst. repeat f_equal; lia.
Qed.
