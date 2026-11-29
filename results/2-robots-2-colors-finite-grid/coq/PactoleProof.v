From Stdlib Require Import ZArith Lia.
Require Import Pactole.Setting Pactole.Spaces.Grid Pactole.Models.NoByzantine.
Require Import Pactole.CaseStudies.Exploration.Definitions.
From SplitV2 Require Import Model Rules Trajectory PactoleModel PactoleBridge.
Open Scope Z_scope.

Fixpoint suffix {A} (n : nat) (s : Stream.t A) : Stream.t A :=
  match n with O => s | S k => suffix k (Stream.tl s) end.

Lemma suffix_add {A} (s : Stream.t A) n m :
  suffix m (suffix n s) = suffix (n + m) s.
Proof. revert s; induction n; intros s; cbn; auto. Qed.

Lemma forever_suffix {A} (P : Stream.t A -> Prop) s :
  Stream.forever P s -> forall n, P (suffix n s).
Proof. intros H n; revert s H; induction n; intros s H; destruct H; cbn; auto. Qed.

Lemma suffix_forever {A} (P : Stream.t A -> Prop) :
  forall s, (forall n, P (suffix n s)) -> Stream.forever P s.
Proof.
  cofix CH. intros s H; constructor.
  - exact (H O).
  - apply CH. intros n. exact (H (S n)).
Qed.

Lemma suffix_eventually {A} (P : Stream.t A -> Prop) n :
  forall s, P (suffix n s) -> Stream.eventually P s.
Proof.
  induction n; intros s H; cbn in H.
  - now constructor 1.
  - constructor 2. now apply IHn.
Qed.

Lemma suffix_succ {A} n (s : Stream.t A) :
  suffix (S n) s = Stream.tl (suffix n s).
Proof. revert s; induction n; intros s; [reflexivity|exact (IHn (Stream.tl s))]. Qed.

Lemma suffix_round n d c :
  Stream.hd (suffix (S n) (execute split_v2 d c)) =
  round split_v2 (Stream.hd (suffix n d)) (Stream.hd (suffix n (execute split_v2 d c))).
Proof. revert d c; induction n; intros d c; [reflexivity|apply IHn]. Qed.

Lemma good_id_cases i : i = Good first \/ i = Good second.
Proof.
  destruct i as [g|b]; [|exact (False_rect _ (no_byz_fun b))].
  now destruct (good_cases g) as [->| ->]; auto.
Qed.

Lemma valid_distinct w h s :
  valid w h s ->
  forall i j, i <> j -> get_location (encode w h s i) =/= get_location (encode w h s j).
Proof.
  intros [_ [_ Hneq]] i j Hij E.
  destruct (good_id_cases i) as [->| ->], (good_id_cases j) as [->| ->];
    try contradiction; apply Hneq; first [exact E | symmetry; exact E].
Qed.

Lemma encoded_exclusive w h s t :
  valid w h t -> no_swap s t -> exclusive_round (encode w h s) (encode w h t).
Proof.
  intros Hvalid Hswap. split; [now apply valid_distinct|].
  intros i j Hij [E1 E2].
  destruct (good_id_cases i) as [->| ->], (good_id_cases j) as [->| ->];
    try contradiction; apply Hswap; now split.
Qed.

Lemma encode_inside w h s :
  valid w h s -> forall id, inside w h (get_location (encode w h s id)) = true.
Proof. intros [H1 [H2 _]] id. now destruct (good_id_cases id) as [->| ->]. Qed.

Theorem pactole_of_explores w h s : explores w h s ->
  forall d : demon, FSYNC d ->
    (forall i j, i <> j -> get_location (encode w h s i) =/= get_location (encode w h s j)) /\
    Stream.forever (fun e => forall id,
      inside w h (get_location (Stream.hd e id)) = true) (execute split_v2 d (encode w h s)) /\
    exclusive (execute split_v2 d (encode w h s)) /\
    explores_rectangle w h (execute split_v2 d (encode w h s)).
Proof.
  intros [Hsafe Hvisit] d Hd.
  pose (e := execute split_v2 d (encode w h s)).
  assert (Hcfg : forall n, Stream.hd (suffix n e) == encode w h (run (step rules w h) n s)).
  { unfold e. induction n as [|n IH].
    - reflexivity.
    - rewrite suffix_round. transitivity (round split_v2 (Stream.hd (suffix n d))
          (encode w h (run (step rules w h) n s))).
      + now apply round_compat.
      + apply round_encoded_fun.
        * exact (forever_suffix _ _ Hd n).
        * apply Hsafe.
  }
  assert (Heq : forall n i, Stream.hd (suffix n e) i = encode w h (run (step rules w h) n s) i)
    by (intros n i; apply state_eq, Hcfg).
  fold e.
  split.
  - apply valid_distinct. exact (proj1 (Hsafe 0%nat)).
  - split.
    + apply suffix_forever. intros n id. rewrite Heq.
      apply encode_inside, Hsafe.
    + split.
      * unfold exclusive. apply suffix_forever. intros n.
        rewrite <- suffix_succ.
        unfold exclusive_round.
        pose proof (encoded_exclusive w h (run (step rules w h) n s)
                       (run (step rules w h) (S n) s)
                       (proj1 (Hsafe (S n))) (proj2 (Hsafe n))) as [Hdistinct Hswap].
        split; intros i j Hij; rewrite !Heq; auto.
      * unfold explores_rectangle. apply suffix_forever. intros n p Hp.
        destruct (Hvisit p n Hp) as [k [Hk Hocc]].
        unfold Will_be_visited. apply (suffix_eventually _ (k-n)%nat).
        rewrite suffix_add. replace (n + (k - n))%nat with k by lia.
        unfold Stream.instant, is_visited.
        destruct Hocc as [Hocc|Hocc].
        -- exists first. now rewrite Heq, encode_first.
        -- exists second. now rewrite Heq, encode_second.
Qed.
