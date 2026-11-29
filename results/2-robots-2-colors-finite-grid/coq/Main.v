From Stdlib Require Import ZArith Lia.
Require Import Pactole.Setting Pactole.Spaces.Grid.
From SplitV2 Require Import Model Trajectory QuarterTurn TwoRows Cycles PactoleModel PactoleProof.
Open Scope Z_scope.

Theorem split_v2_rectangles w h :
  2 <= w -> 2 <= h -> exists s, explores w h s.
Proof.
  intros Hw Hh.
  destruct (Z.eq_dec h 2) as [->|Hh'].
  - destruct (Z.eq_dec w 2) as [->|Hw'].
    + exists square_start. exact two_by_two_explores.
    + exists (two_rows_state w 0). apply two_rows_explores. lia.
  - destruct (Z.eq_dec w 2) as [->|Hw'].
    + exists (quarter_pair 2 (two_rows_state h 0)).
      apply quarter_explores, two_rows_explores. lia.
    + apply split_v2_wide_rectangles; lia.
Qed.

Theorem pactole_split_v2_rectangles w h :
  2 <= w -> 2 <= h ->
  exists s : pair, forall d : demon, FSYNC d ->
    (forall i j, i <> j -> get_location (encode w h s i) =/= get_location (encode w h s j)) /\
    Stream.forever (fun e => forall id,
      inside w h (get_location (Stream.hd e id)) = true) (execute split_v2 d (encode w h s)) /\
    exclusive (execute split_v2 d (encode w h s)) /\
    explores_rectangle w h (execute split_v2 d (encode w h s)).
Proof.
  intros Hw Hh.
  destruct (split_v2_rectangles _ _ Hw Hh) as [s Hs].
  exists s. now apply pactole_of_explores.
Qed.

Print Assumptions pactole_split_v2_rectangles.
