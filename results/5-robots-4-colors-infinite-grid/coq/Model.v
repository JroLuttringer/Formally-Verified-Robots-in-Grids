(** * The model (trusted base).

    Bramas, Lafourcade, Devismes, "Infinite grid exploration with synchronous
    myopic robots without chirality", DAM 375 (2025):
    - the infinite grid Z^2;
    - luminous robots: each robot carries a color (light);
    - FSYNC: in every round, every robot looks, computes and moves;
    - visibility range 1: a robot sees its own color and the content of the
      4 neighbouring nodes;
    - no common compass and no chirality, self-inconsistent: in every round
      and for every robot, the adversary picks the robot's local frame among
      the 8 symmetries of the square (D4).  An algorithm is a list of rules
      written in the local frame; a rule applies when its pattern equals the
      view expressed in the local frame.  When the view is symmetric several
      frames give the same local view and the adversary picks among the
      images of the rule's move;
    - exclusive: two robots on the same node or two robots swapping along an
      edge is a failure (collision).

    The definitions in this file are the only ones a reader must check
    (together with [Algo.v], the 46 rules, and the statement of the main
    theorem in [Main.v]). *)

From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Inductive color := A | B | C | D.

Notation loc := (Z * Z)%type.
Notation robot := (loc * color)%type.
(** A configuration lists the robots (robot [i] is the [i]-th element). *)
Notation config := (list robot).

Definition vadd (u v : loc) : loc := (fst u + fst v, snd u + snd v).

(** Global unit vectors.  Local names used by rules: front = N, back = S,
    left = W, right = E (the rule's picture is drawn with front up). *)
Definition dN : loc := (0, 1).
Definition dE : loc := (1, 0).
Definition dS : loc := (0, -1).
Definition dW : loc := (-1, 0).
Definition idle : loc := (0, 0).

(** The 8 symmetries of the square: [Sym refl r] is "rotate by r quarter
    turns (counterclockwise), after mirroring x -> -x if refl". *)
Inductive sym := Sym (refl : bool) (r : nat).

Definition rot90 (v : loc) : loc := (- snd v, fst v).

Fixpoint rotn (r : nat) (v : loc) : loc :=
  match r with O => v | S r' => rot90 (rotn r' v) end.

Definition sym_apply (g : sym) (v : loc) : loc :=
  match g with
  | Sym refl r => rotn r (if refl then (- fst v, snd v) else v)
  end.

Definition D4 : list sym :=
  [Sym false 0; Sym false 1; Sym false 2; Sym false 3;
   Sym true 0; Sym true 1; Sym true 2; Sym true 3].

(** A rule: own color, content of the 4 local neighbours (None = empty),
    possible local moves, new color. *)
Record rule := Rule {
  r_center : color;
  r_N : option color; r_E : option color; r_S : option color; r_W : option color;
  r_moves : list loc;
  r_new : color }.

(** content of node [q]: [Some col] if a robot of color [col] is there *)
Definition holds (c : config) (q : loc) (o : option color) : Prop :=
  match o with
  | None => forall col, ~ In (q, col) c
  | Some col => In (q, col) c
  end.

(** rule [r] applies, in local frame [g], to a robot of color [col] at [p]:
    the local direction [d] is the global direction [sym_apply g d]. *)
Definition applies (rules : list rule) (r : rule) (g : sym) (c : config) (p : loc) (col : color) : Prop :=
  In r rules /\ In g D4 /\ r_center r = col /\
  holds c (vadd p (sym_apply g dN)) (r_N r) /\
  holds c (vadd p (sym_apply g dE)) (r_E r) /\
  holds c (vadd p (sym_apply g dS)) (r_S r) /\
  holds c (vadd p (sym_apply g dW)) (r_W r).

(** Possible actions (global move, new color) of a robot.  If no rule
    applies the robot stays idle and keeps its color. *)
Definition allowed (rules : list rule) (c : config) (p : loc) (col : color) (m : loc) (col' : color) : Prop :=
  (exists r g, applies rules r g c p col /\
     (exists m0, In m0 (r_moves r) /\ m = sym_apply g m0) /\ col' = r_new r)
  \/ ((forall r g, ~ applies rules r g c p col) /\ m = idle /\ col' = col).

(** One FSYNC round: every robot performs one of its possible actions. *)
Definition step (rules : list rule) (c c' : config) : Prop :=
  Forall2 (fun rb rb' => exists m, allowed rules c (fst rb) (snd rb) m (snd rb') /\
                                   fst rb' = vadd (fst rb) m) c c'.

(** Exclusivity: in a round, given the list of (origin, destination) of all
    robots, no two robots end on the same node and no two robots swap. *)
Definition moves_ok (ms : list (loc * loc)) : Prop :=
  NoDup (map snd ms) /\
  (forall x y, In (x, y) ms -> x <> y -> ~ In (y, x) ms).

(** [safe c]: whatever the adversary does from [c], the round is collision-free. *)
Definition safe (rules : list rule) (c : config) : Prop :=
  forall c', step rules c c' -> moves_ok (combine (map fst c) (map fst c')).

Definition occupied (c : config) (v : loc) : Prop := In v (map fst c).

(** An execution: an infinite sequence of rounds chosen by the adversary. *)
Definition execution (rules : list rule) (c0 : config) (e : nat -> config) : Prop :=
  e O = c0 /\ forall t, step rules (e t) (e (S t)).

(** Perpetual exploration without collision. *)
Definition explores (rules : list rule) (c0 : config) : Prop :=
  forall e, execution rules c0 e ->
    (forall t, safe rules (e t)) /\
    (forall v t0, exists t, (t0 <= t)%nat /\ occupied (e t) v).
