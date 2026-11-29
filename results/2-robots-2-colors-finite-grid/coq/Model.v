From Stdlib Require Import Bool List ZArith Lia.
Import ListNotations.
Open Scope Z_scope.

Definition point := (Z * Z)%type.
Definition plus (p q : point) : point := (fst p + fst q, snd p + snd q).
Definition north : point := (0, 1).
Definition east : point := (1, 0).
Definition south : point := (0, -1).
Definition west : point := (-1, 0).
Definition stay : point := (0, 0).

Definition point_eqb (p q : point) : bool :=
  Z.eqb (fst p) (fst q) && Z.eqb (snd p) (snd q).

Lemma point_eqb_eq p q : point_eqb p q = true <-> p = q.
Proof.
  destruct p, q. unfold point_eqb; cbn.
  rewrite andb_true_iff, !Z.eqb_eq. intuition congruence.
Qed.

Inductive color := Red | Blue.
Inductive cell := Empty | Wall | Light (c : color).
Definition colors := [Red; Blue].
Definition cells := [Empty; Wall; Light Red; Light Blue].

Definition color_eqb (a b : color) : bool :=
  match a, b with Red, Red | Blue, Blue => true | _, _ => false end.
Definition cell_eqb (a b : cell) : bool :=
  match a, b with
  | Empty, Empty | Wall, Wall => true
  | Light c, Light d => color_eqb c d
  | _, _ => false
  end.

Definition robot := (point * color)%type.
Definition pair := (robot * robot)%type.
Definition view := (cell * cell * cell * cell)%type.

Inductive turn := R0 | R90 | R180 | R270.
Definition turns := [R0; R90; R180; R270].
Definition rotate (r : turn) (p : point) : point :=
  match r with
  | R0 => p
  | R90 => (- snd p, fst p)
  | R180 => (- fst p, - snd p)
  | R270 => (snd p, - fst p)
  end.
Definition inverse (r : turn) : turn :=
  match r with R0 => R0 | R90 => R270 | R180 => R180 | R270 => R90 end.

(* Rotating a view moves each of its cells to the rotated offset. *)
Definition rotate_view (r : turn) (v : view) : view :=
  let '(n, e, s, w) := v in
  match r with
  | R0 => v
  | R90 => (e, s, w, n)
  | R180 => (s, w, n, e)
  | R270 => (w, n, e, s)
  end.

Definition view_eqb (a b : view) : bool :=
  let '(an, ae, as_, aw) := a in
  let '(bn, be, bs, bw) := b in
  cell_eqb an bn && cell_eqb ae be && cell_eqb as_ bs && cell_eqb aw bw.

Record rule := Rule {
  own : color;
  pattern : view;
  displacement : point;
  new_color : color
}.

Definition matches (c : color) (v : view) (r : rule * turn) : bool :=
  color_eqb c (own (fst r)) && view_eqb v (rotate_view (snd r) (pattern (fst r))).

Definition decide (rules : list rule) (c : color) (v : view) : robot :=
  match find (matches c v) (list_prod rules turns) with
  | Some (r, k) => (rotate k (displacement r), new_color r)
  | None => (stay, c)
  end.

(* A rectangle uses opposite corners. The corner order may change in a local frame. *)
Definition between (a b x : Z) : bool :=
  ((a <=? x) && (x <=? b)) || ((b <=? x) && (x <=? a)).
Definition in_corners (a b p : point) : bool :=
  between (fst a) (fst b) (fst p) && between (snd a) (snd b) (snd p).
Definition corner (w h : Z) : point := (w - 1, h - 1).
Definition inside (w h : Z) (p : point) : bool := in_corners stay (corner w h) p.

Lemma inside_spec w h p : 1 <= w -> 1 <= h ->
  inside w h p = true <-> 0 <= fst p < w /\ 0 <= snd p < h.
Proof.
  intros Hw Hh. destruct p.
  unfold inside, in_corners, corner, stay, between. cbn.
  rewrite !andb_true_iff, !orb_true_iff, !andb_true_iff, !Z.leb_le. lia.
Qed.

Definition cell_at (a b : point) (other : robot) (q : point) : cell :=
  if in_corners a b q then
    if point_eqb (fst other) q then Light (snd other) else Empty
  else Wall.

Definition observe (a b : point) (p : point) (other : robot) : view :=
  let at_offset := fun d => cell_at a b other (plus p d) in
  (at_offset north, at_offset east, at_offset south, at_offset west).

Definition move_robot rules w h (self other : robot) : robot :=
  let '(p, c) := self in
  let '(d, new) := decide rules c (observe stay (corner w h) p other) in
  (plus p d, new).

Definition step rules w h (s : pair) : pair :=
  (move_robot rules w h (fst s) (snd s), move_robot rules w h (snd s) (fst s)).

Definition valid w h (s : pair) : Prop :=
  inside w h (fst (fst s)) = true /\ inside w h (fst (snd s)) = true /\
  fst (fst s) <> fst (snd s).

Definition no_swap (s t : pair) : Prop :=
  ~ (fst (fst s) = fst (snd t) /\ fst (snd s) = fst (fst t)).

Definition occupied (s : pair) (p : point) : Prop :=
  p = fst (fst s) \/ p = fst (snd s).
