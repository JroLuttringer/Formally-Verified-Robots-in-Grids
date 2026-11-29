From Stdlib Require Import Bool List ZArith Lia.
From SplitV2 Require Import Model Rules.

Ltac reduce_comparisons :=
  repeat match goal with
  | |- context [Z.leb ?x ?y] =>
      first [replace (Z.leb x y) with true by (symmetry; apply Z.leb_le; lia)
            |replace (Z.leb x y) with false by (symmetry; apply Z.leb_gt; lia)]
  | |- context [Z.ltb ?x ?y] =>
      first [replace (Z.ltb x y) with true by (symmetry; apply Z.ltb_lt; lia)
            |replace (Z.ltb x y) with false by (symmetry; apply Z.ltb_ge; lia)]
  | |- context [Z.eqb ?x ?y] =>
      first [replace (Z.eqb x y) with true by (symmetry; apply Z.eqb_eq; lia)
            |replace (Z.eqb x y) with false by (symmetry; apply Z.eqb_neq; lia)]
  end.

Ltac reduce_point_equalities :=
  repeat match goal with
  | |- context [point_eqb (?x, ?y) (?a, ?b)] =>
    first [replace (point_eqb (x,y) (a,b)) with true by
             (symmetry; apply point_eqb_eq; f_equal; lia)
          |replace (point_eqb (x,y) (a,b)) with false by
             (symmetry; apply Bool.not_true_is_false;
              let Heq := fresh "Heq" in intro Heq;
              apply point_eqb_eq in Heq; injection Heq; lia)]
  end.

Ltac evaluate_move :=
  unfold move_robot, observe, cell_at, in_corners, between, corner,
    plus, stay, north, east, south, west;
  cbn [fst snd]; reduce_point_equalities;
  unfold point_eqb; cbn [fst snd]; reduce_comparisons;
  cbn [andb orb fst snd rules decide find list_prod List.app List.map turns
    matches own pattern view_eqb cell_eqb color_eqb rotate_view displacement new_color
    rotate north east south west stay];
  cbn [fst snd]; repeat first [solve [lia] | progress f_equal].

Ltac evaluate_round := unfold step; evaluate_move.
