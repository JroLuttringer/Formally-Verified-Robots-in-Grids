From Stdlib Require Import ZArith Lia.
From SplitV2 Require Import Model Rules Trajectory QuarterTurn.
Open Scope Z_scope.

Definition route w h (s t : pair) (covers : point -> Prop) : Prop :=
  let f := step rules w h in
  exists n, run f n s = t /\
    (forall k, (k < n)%nat -> valid w h (run f k s) /\
      no_swap (run f k s) (run f (S k) s)) /\
    (forall p, covers p -> exists k, (k <= n)%nat /\ occupied (run f k s) p).

Lemma route_weaken w h s t c d :
  route w h s t c -> (forall p, d p -> c p) -> route w h s t d.
Proof.
  intros [n [Hn [Hsafe Hcover]]] H. exists n. auto.
Qed.

Lemma route_append w h s t u c d :
  route w h s t c -> route w h t u d ->
  route w h s u (fun p => c p \/ d p).
Proof.
  intros [n [Hn [Hsafe Hc]]] [m [Hm [Hsafe' Hd]]].
  exists (n+m)%nat. split; [now rewrite run_add, Hn|].
  split.
  - intros k Hk. destruct (Nat.lt_ge_cases k n) as [H|H]; [auto|].
    replace k with (n + (k - n))%nat by lia.
    replace (S (n + (k - n))) with (n + S (k - n))%nat by lia.
    rewrite !run_add, Hn. apply Hsafe'. lia.
  - intros p [Hp|Hp].
    + destruct (Hc p Hp) as [k [Hk Ho]]. exists k. split; [lia|exact Ho].
    + destruct (Hd p Hp) as [k [Hk Ho]]. exists (n+k)%nat.
      rewrite run_add, Hn. split; [lia|exact Ho].
Qed.

Lemma route_path w h path length covers :
  0 <= length ->
  (forall t, 0 <= t < length ->
    step rules w h (path t) = path (t+1)) ->
  (forall t, 0 <= t < length ->
    valid w h (path t) /\ no_swap (path t) (path (t+1))) ->
  (forall p, covers p -> exists t, 0 <= t <= length /\ occupied (path t) p) ->
  route w h (path 0) (path length) covers.
Proof.
  intros Hlen Hstep Hsafe Hvisit.
  assert (Hrun : forall n, Z.of_nat n <= length ->
      run (step rules w h) n (path 0) = path (Z.of_nat n)).
  { induction n as [|n IH]; intros H; [reflexivity|].
    cbn [run]. rewrite IH, Hstep by lia. f_equal. lia. }
  exists (Z.to_nat length).
  split; [now rewrite Hrun, Z2Nat.id by lia|].
  split.
  - intros n Hn. rewrite !Hrun by lia. replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia.
    apply Hsafe. lia.
  - intros p Hp. destruct (Hvisit p Hp) as [t [Ht Hocc]].
    exists (Z.to_nat t). split; [lia|]. now rewrite Hrun, Z2Nat.id by lia.
Qed.

Lemma route_round w h s t :
  step rules w h s = t -> valid w h s -> no_swap s t ->
  route w h s t (fun p => occupied s p \/ occupied t p).
Proof.
  intros E Hsafe Hswap. exists 1%nat. cbn [run]. split; [exact E|]. split.
  - intros [|n] Hn; [|lia]. cbn [run]. rewrite E. auto.
  - intros p [Hp|Hp]; [exists 0%nat|exists 1%nat]; cbn [run]; rewrite ?E; auto with arith.
Qed.

Lemma route_same w h s : route w h s s (occupied s).
Proof.
  exists 0%nat. cbn [run]. repeat split; intros; try lia.
  now exists 0%nat.
Qed.

Lemma quarter_route w h s t c :
  route w h s t c ->
  route h w (quarter_pair h s) (quarter_pair h t)
    (fun p => exists q, p = quarter h q /\ c q).
Proof.
  intros [n [Hn [Hsafe Hc]]]. exists n. split; [now rewrite quarter_run, Hn|].
  split.
  - intros k Hk. rewrite !quarter_run.
    specialize (Hsafe k Hk) as [[Hp [Hq Hd]] Hswap].
    unfold valid, no_swap, quarter_pair, quarter_robot in *.
    cbn [fst snd] in *. rewrite !quarter_inside.
    repeat split; auto.
    + intros H. apply Hd, (quarter_injective h), H.
    + intros [H1 H2]. apply Hswap. split; apply (quarter_injective h); assumption.
  - intros p [q [-> Hq]]. destruct (Hc q Hq) as [k [Hk Hv]].
    exists k. split; [exact Hk|]. rewrite quarter_run.
    unfold occupied, quarter_pair, quarter_robot in *. cbn [fst snd] in *.
    destruct Hv as [Hv|Hv]; [left|right]; now rewrite <- Hv.
Qed.

Definition swap (s : pair) : pair := (snd s, fst s).

Lemma swap_step w h s : step rules w h (swap s) = swap (step rules w h s).
Proof. reflexivity. Qed.

Lemma swap_run w h n s :
  run (step rules w h) n (swap s) = swap (run (step rules w h) n s).
Proof. induction n; cbn [run]; [reflexivity|now rewrite IHn, swap_step]. Qed.

Lemma swap_route w h s t c : route w h s t c -> route w h (swap s) (swap t) c.
Proof.
  intros [n [Hn [Hsafe Hvisit]]]. exists n.
  split; [now rewrite swap_run, Hn|].
  split.
  - intros k Hk. rewrite !swap_run.
    specialize (Hsafe k Hk) as [[Hp [Hq Hd]] Hswap].
    unfold valid, no_swap, swap in *. cbn [fst snd] in *.
    repeat split; [exact Hq|exact Hp| |].
    + intros E. apply Hd. symmetry. exact E.
    + intros [E1 E2]. apply Hswap. now split.
  - intros p Hp. destruct (Hvisit p Hp) as [k [Hk Hocc]].
    exists k. rewrite swap_run. unfold occupied, swap in *. cbn [fst snd] in *. tauto.
Qed.

Lemma covering_route w h s :
  route w h s s (fun p => inside w h p = true) ->
  (exists p, inside w h p = true /\ ~ occupied s p) ->
  explores w h s.
Proof.
  intros [n [Hcycle [Hsafe Hvisit]]] [p [Hp Hnot]].
  assert (Hn : (0 < n)%nat).
  { destruct n; [|lia].
    destruct (Hvisit p Hp) as [k [Hk Hocc]].
    assert (k = 0)%nat by lia. subst. contradiction. }
  apply (periodic_explores _ _ _ 0 n); [exact Hn|exact Hcycle|exact Hsafe|].
  intros q Hq. destruct (Hvisit q Hq) as [k [Hk Hocc]].
  destruct (Nat.eq_dec k n) as [->|H]; [|exists k; split; [lia|exact Hocc]].
  exists 0%nat. now rewrite Hcycle in Hocc.
Qed.
