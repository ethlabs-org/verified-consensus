module
public import ConsensusLeanTest.Outage.Rival.Goldilocks
import all ConsensusLeanTest.Outage.Goldilocks
import ConsensusLeanTest.Outage.Rival.Accept
import ConsensusLeanTest.Outage.Rival.Store
import ConsensusLeanTest.Outage.Attack.Engine
import ConsensusLeanTest.Outage.Attack.Counted
import ConsensusLeanTest.Outage.Attack.Votes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.ReadSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Votes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.GoldilocksLink
import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Obligations.Main
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.MergedOpponents

@[expose] public section

/-! # In an outage a faulty validator votes for its conflicting block, and the locks hold the head

`goldilocks_attackedOutage` extends the run of `Outage/Rival`, for Goldilocks, with five validators,
at every message delay above 1 and with the outage as late as wished. The faulty leader `f` now also
votes for its block in the next slot. `RivalOutage` holds as before; `Attacked` adds, in the
outage:

* The vote of `f` counts for the honest node `w`: `w` had it, and the block `Y` that it names,
  before the vote freeze (`vote`). Only votes of `w` and that vote count (`only`).
* `w` voted for the branch of the stable transaction `x` before and after that freeze (`own`,
  `next`). That branch and `Y` conflict in the tree of `w` (`conflict`).

The votes do not decide this, the locks of `w` do. `votes_keep_stable` proves it for every run in
the outage regime, whatever the faulty validators send: a node that is awake throughout votes in the
outage only for blocks above the block of a transaction that a ready node read as stable at `T`. So
no attack in this regime moves the head at which such a node votes off that branch.

**What the theorem does not say:**

* That the votes alone would have moved the head. In the run they are one for each branch.
* What a node does that wakes up in the outage: no example covers it.
* Anything for ePBS, for a setup with vote committees (`hvote`), or for the lock depth `k = 2`. With
  `3 ≤ k` the outage lasts long enough for the second vote of `w`.
* That the votes which the slot's proposal declares add nothing: `Ballots` leaves them out.

The run is a second construction: `exists_rivalOutage` lets `f` sign only its block. -/

namespace Consensus.Goldilocks
open Model AsChainShape Shape Simulation Blocks TableRule _root_.Consensus.Outages
open AC (Vote)

/-- How a state of the protocol shows the votes of a slot that count when the node votes in the next
slot. -/
abbrev Ballots (F : ProtocolFamily schema) :=
  ∀ pub : Public, 1 ≤ pub.n → (F pub).State → Nat → List (Vote pub.n)

/-- The votes of slot `s` that a node held, with the block that they name, before the vote freeze
of slot `s + 1`: the support votes of `voteViewList`, which `mergedVoteView` uses. -/
noncomputable def goldilocksBallots (S : Setup) : Ballots (goldilocksFamily S) := fun pub hn st s =>
  let node := (goldilocksHost S pub hn).node st
  (AC.voteViewList node.ac (Node.frame node) s
    (AC.ETime.of (AC.freeze (S.params pub hn) (s + 1)))).2

section Statement
variable {F : ProtocolFamily schema} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- The attack. At cut `i`, when the outage starts, the honest node `w` holds the block `Y` of `f`.
At cut `j`, still in the outage, it has voted in the next two slots, for blocks above `X`, which
carries `x` and conflicts with `Y`. Of the votes of the first of these slots, its own and one of `f`
for `Y` count for the second. -/
structure Attacked (N : Host F (pubOf E)) (B : (F (pubOf E)).State → Nat → List (Vote (pubOf E).n))
    (carries : N.A.Blk → Tx → Prop) (rho : Model.Run F E) (b₀ b₁ : Time) (w f : V) (x : Tx)
    (i j : Nat) (X Y : N.A.Blk) (v a b : Vote (pubOf E).n) : Prop where
  start : HonestCut rho w i ∧ rho.cutTime i = b₀
  later : HonestCut rho w j ∧ b₀ < rho.cutTime j ∧ rho.cutTime j < b₁
  block : Y ∈ (nodeAt N rho w i).fg.tree ∧ Y.proposer.val = (rho.ownKey f).val
  vote : v ∈ B (rho.stateBefore j w).st (Y.slot + 1) ∧ v.val = rho.ownKey f ∧ v.head = Y.root
  only : ∀ c ∈ B (rho.stateBefore j w).st (Y.slot + 1), c = v ∨ c.val = rho.ownKey w
  conflict : X ∈ (nodeAt N rho w j).fg.tree ∧ Y ∈ (nodeAt N rho w j).fg.tree ∧ carries X x ∧
    ¬ Goldilocks.Compatible (nodeAt N rho w j).fg.tree X Y
  own : a ∈ B (rho.stateBefore j w).st (Y.slot + 1) ∧ a.val = rho.ownKey w ∧
    ∃ H ∈ (nodeAt N rho w j).fg.tree, H.root = a.head ∧ Anc (nodeAt N rho w j).fg.tree X H
  next : b ∈ B (rho.stateBefore j w).st (Y.slot + 2) ∧ b.val = rho.ownKey w ∧
    ∃ H ∈ (nodeAt N rho w j).fg.tree, H.root = b.head ∧ Anc (nodeAt N rho w j).fg.tree X H

end Statement

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V]

private noncomputable def compiledBallots (S : Setup) : Ballots (compiled (goldilocks S)) :=
  fun pub hn st s =>
    let node := (compiledHost S pub hn).node st
    (AC.voteViewList node.ac (Node.frame node) s
      (AC.ETime.of (AC.freeze (S.params pub hn) (s + 1)))).2

private theorem of_compiled_ballots (S : Setup)
    {p : ∀ F : ProtocolFamily schema, Leaders F → (∀ pub : Public, 1 ≤ pub.n → Host F pub) →
      Ballots F → Prop}
    (h : p (compiled (goldilocks S)) (shapeLeaders S) (compiledHost S) (compiledBallots S)) :
    p (goldilocksFamily S) (goldilocksLeaders S) (goldilocksHost S) (goldilocksBallots S) := by
  have e := goldilocksFamily_eq S
  have hl := leaders_heq S
  have hh : HEq (goldilocksHost S) (compiledHost S) :=
    host_heq e (P := fun pub hn => (S.params pub hn).toParams)
      (A := fun pub hn => goldilocksNode (S.params pub hn)) HEq.rfl HEq.rfl
  have hb : HEq (goldilocksBallots S) (compiledBallots S) := HEq.rfl
  revert hl hh hb
  generalize goldilocksHost S = N
  generalize goldilocksLeaders S = L
  generalize goldilocksBallots S = B
  revert L N B
  rw [e]
  intro L N B hl hh hb
  cases hl
  cases hh
  cases hb
  exact h

omit [DecidableEq V] in
/-- If the setup has no committees, everybody votes. -/
private theorem on_committee (hvote : S.vote.participationKind = none) {E : Env V}
    {rho : Model.Run (compiled (goldilocks S)) E} (hsel : rho.SelValid) (s : Nat)
    (k : Fin (Fintype.card V)) : k ∈ rho.sel (S.vote.voteRole s) := by
  have h : S.vote.voteRole s = .poll := by unfold VoteBinding.voteRole; rw [hvote]
  rw [h]
  have h1 : rho.sel .poll = Finset.univ := hsel .poll
  exact (congrArg (k ∈ ·) h1).mpr (Finset.mem_univ k)

/-- **The run.** -/
private theorem compiled_attack [S.Stock] (hvote : S.vote.participationKind = none)
    (hk3 : 3 ≤ S.k) (A : ContractAssumptions S) (h5 : Fintype.card V = 5)
    (hn : 1 ≤ Fintype.card V) (correct : SleepyCorrect (shapeLeaders S) (goldilocksAdvert A))
    {Δ : Time} (hΔ : 1 < Δ) (k : Nat) :
    ∃ (E : Env V) (rho : Model.Run (compiled (goldilocks S)) E) (T b₀ b₁ : Time) (w f : V) (x : Tx)
      (i j : Nat) (X Y : Blk (S.params (pubOf E) hn)) (v a b : Vote (pubOf E).n),
      (k : Time) * Δ ≤ T ∧ RivalOutage (shapeLeaders S) (goldilocksAdvert A)
        (compiledHost S (pubOf E) hn) (fun X x => x ∈ decodeTxs X.input) Δ rho T b₀ b₁ w f x ∧
      Attacked (compiledHost S (pubOf E) hn) (compiledBallots S (pubOf E) hn)
        (fun X x => x ∈ decodeTxs X.input) rho b₀ b₁ w f x i j X Y v a b := by
  classical
  have hΔ0 := zero_lt_one.trans hΔ
  let K := goldilocksAdvert A
  have ha : K.params.Admissible := Obligations.meetsObligations_admissible S A
  have hroom : K.params.Room (Fintype.card V) :=
    (Obligations.meetsObligations_optimalFaultTolerance S A).room_iff _ |>.2 (by omega)
  have lead : ∀ E : Env V, CanLead (shapeLeaders S) (pubOf E) := fun E =>
    exists_lead_selection (goldilocks S) (shapeLeaders_observes S)
      (fun pub s => congrFun (congrFun (shapeLeaders_role S) pub) s) E
      (Obligations.meetsObligations_progressFits S A .final ⟨1, A.deepAdmits_one⟩ (pubOf E)) hn
  obtain ⟨ix⟩ := K.idx_nonempty
  obtain ⟨f, s, q, w, C, hq, hfs, hw, scene⟩ :=
    exists_scene (L := shapeLeaders S) (by omega : 4 ≤ Fintype.card V) hΔ lead
  have nn : ∀ m : Nat, 0 ≤ (m : Time) * Δ := fun m => mul_nonneg (Int.natCast_nonneg m) hΔ0.le
  let T : Time := (k : Time) * Δ + Δ + (K.params.latency .stable ix : Time) * Δ
  have hT : 0 ≤ T + (K.params.lag : Time) * Δ := by
    have := nn k; have := nn (K.params.latency .stable ix); have := nn K.params.lag
    dsimp only [T]; linarith
  let E : Env V := ⟨Δ, hΔ0, Shape.asleepAlways s⟩
  let P := S.params (pubOf E) hn
  have hgrid : ∀ n : Nat, ((shapeLeaders S).grid (pubOf E)).slotTime n = P.ts n := fun n => by
    rw [shapeLeaders_grid]
    change (n : Int) * (4 * E.ΔAC) = 4 * E.ΔAC * (n : Int)
    ring
  have hPΔ : P.Δ = Δ := rfl
  have hPΔ' : (S.params (pubOf E) hn).Δ = Δ := rfl
  have hsucc : ∀ n : Nat, P.ts ((n + 1 : Nat) : Int) = P.ts n + 4 * Δ := fun n => by
    simp only [AC.ACParams.ts, hPΔ]; push_cast; ring
  obtain ⟨m, hm⟩ := exists_slot ((shapeLeaders S).grid (pubOf E)) hT
  rw [hgrid] at hm
  let b₀ := P.ts ((m + 1 : Nat) : Int)
  have hb₀ : b₀ = P.ts m + 4 * Δ := hsucc m
  let b₁ := b₀ + (K.params.budget : Time) * Δ
  have hbudget : 7 * Δ ≤ (K.params.budget : Time) * Δ :=
    mul_le_mul_of_nonneg_right (by
      change ((7 : Nat) : Time) ≤ ((4 * S.k - 5 : Nat) : Time)
      exact_mod_cast (by omega : 7 ≤ 4 * S.k - 5)) hΔ0.le
  obtain ⟨base, S₀, hp, hsel⟩ := scene (fun _ => {f}) monotone_const (fun _ => Finset.Subset.refl _)
    (b₁ + (K.params.recovery : Time) * Δ)
    (fun v t => if v = q ∧ t = (k : Time) * Δ then [0] else [])
    (by have := nn K.params.recovery; have := nn K.params.lag
        dsimp only [b₁]; linarith)
    {m} (fun _ _ _ => [])
    (fun m' hm' n h => by
      obtain rfl := hm'; rw [shapeLeaders_role] at h; exact ShapeRole.proposer.inj h)
    (fun _ _ _ _ h => absurd h List.not_mem_nil)
  -- the block of `f` and its vote for it reach `w` when the outage starts
  let kf := base.key.symm f
  let fv : Vote (Fintype.card V) := ⟨kf, m + 1, (rival S base hn kf m).root⟩
  let inj : Time → V → List (protoOf (compiled (goldilocks S)) E).Object := fun t v =>
    if t = b₀ ∧ v = w then [rivalObj S kf m, voteObj fv] else []
  have hfault : ∀ t, base.faultyAt t = {f} := fun t =>
    congrFun (congrArg EnvPoint.faultyAt hp) t
  have hinj : base.Injects inj := by
    have key : ∀ t v o, o ∈ inj t v → ∀ d, Obj.Contains o d →
        d = rivalObj S kf m ∨ d = voteObj fv := by
      intro t v o ho d hd
      dsimp only [inj] at ho
      split_ifs at ho
      · rcases List.mem_cons.1 ho with rfl | ho
        · rcases hd.cases with rfl | ⟨c, hc, -⟩
          · exact Or.inl rfl
          · cases hc
        · obtain rfl := List.mem_singleton.1 ho
          rcases hd.cases with rfl | ⟨c, hc, -⟩
          · exact Or.inr rfl
          · cases hc
      · cases ho
    refine ⟨fun t v o ho d hd k r hk => ?_, fun t v o ho d hd u hu => ?_⟩
    · rcases key t v o ho d hd with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Auth.signed.inj hk
        have := hsel m rfl
        rw [shapeLeaders_role] at this
        exact (congrArg (kf ∈ ·) this).mpr (Finset.mem_singleton_self _)
      · obtain ⟨rfl, rfl⟩ := Auth.signed.inj hk
        exact on_committee hvote S₀.sel _ _
    · rw [hfault, Finset.mem_singleton]
      rcases key t v o ho d hd with rfl | rfl <;>
        exact (Option.some.inj hu).symm.trans (base.key.apply_symm_apply f)
  have S' : Scene (shapeLeaders S) base f s q C {m} inj := { S₀ with injects := hinj }
  let rho := base.blackout b₀ b₁ inj
  have hv : rho.ExecutionValid := S'.valid
  have hc : ¬ rho.HashCollision := S'.clean
  have hfa : ∀ t, rho.point.faultyAt t = {f} := fun t => by rw [Run.blackout_point, hp]
  have hh : rho.horizon = b₁ + (K.params.recovery : Time) * Δ :=
    (Run.withEvents_horizon _ _).trans (congrArg EnvPoint.horizon hp)
  have hkey : rho.key = base.key := Run.withEvents_key _ _
  have hown : rho.ownKey f = kf := by unfold Run.ownKey; rw [hkey]
  have hhash : rho.hash = base.hash := by simp only [rho, Run.withEvents_eq]
  have hsub : rho.submit = fun v t => if v = q ∧ t = (k : Time) * Δ then [0] else [] :=
    (congrArg EnvPoint.submit Run.blackout_point).trans (congrArg EnvPoint.submit hp)
  have haw : ∀ v ≠ s, ∀ t, E.awake v t = true := fun v hv t => (S'.awake v t).trans (by simp [hv])
  have hon : ∀ v ≠ f, ∀ t, rho.point.HonestAt v t := fun v hv t h => by
    rw [hfa] at h; exact hv (Finset.mem_singleton.1 h)
  have hww : ∀ t, rho.point.HonestAt w t ∧ E.awake w t = true := fun t =>
    ⟨hon w hw.2.1 t, haw w hw.2.2 t⟩
  have l1 := nn k; have l2 := nn (K.params.latency .stable ix); have l3 := nn K.params.lag
  have l5 := nn K.params.recovery
  have hT0 : 0 ≤ T := by dsimp only [T]; linarith
  have hTm : T < P.ts m := by linarith
  have hTb : T + (K.params.lag : Time) * Δ < b₀ := by linarith
  have hb1 : b₀ + Δ ≤ b₁ := by dsimp only [b₁]; linarith
  have hhb : b₁ ≤ rho.horizon := by rw [hh]; linarith
  have hwr : ∀ t, rho.point.Ready ((K.params.catchUp : Time) * Δ) w t := fun t =>
    S'.ready hw.2.1 hw.2.2 _ t
  have mono : ∀ {i j}, i ≤ j → j ≤ rho.events.length → rho.cutTime i ≤ rho.cutTime j :=
    fun h h' => ((sysOf_laws schema (compiled (goldilocks S)) V).trace ⟨E, rho⟩ hv).cutTime_mono
      _ _ h h'
  have hbase : base.horizon = b₁ + (K.params.recovery : Time) * Δ := congrArg EnvPoint.horizon hp
  -- the stable read
  have hread : 0 ∈ (reads rho).readAt .confirmed w T := by
    refine S'.live ha hroom correct (cap := .stable) (by decide) rfl ix (t := (k : Time) * Δ)
      ⟨q, _, l1, le_rfl, ?_, haw q hq.2 _, ?_⟩ l1 le_rfl (by linarith) ?_ ?_ ?_
    · rw [hp]; exact fun h => hq.1 (Finset.mem_singleton.1 h)
    · rw [hp]; simp
    · rw [hbase]; linarith
    · rintro n rfl; rw [hgrid]; exact hTm
    · rw [← Run.blackout_point (b₀ := b₀) (b₁ := b₁) (inj := inj)]; exact hwr T
  let j₀ := (reads rho).endCut T
  have hj₀ : j₀ ≤ rho.events.length := Nat.findGreatest_le _
  have hct : rho.cutTime j₀ ≤ T :=
    Nat.findGreatest_spec (P := fun i => rho.cutTime i ≤ T) (Nat.zero_le _) hT0
  have hcT : HonestCut rho w j₀ := ⟨hj₀, (hww _).1⟩
  have hout : Outage (shapeLeaders S) K rho T b₀ b₁ :=
    S'.outage ha hroom ⟨hT0, hTb.le, by dsimp only [b₁]; linarith, le_rfl⟩
  -- what `f` and the sleeper signed
  have silent : ∀ v i d u, d ∈ rho.ViewIdx v i → rho.signerOf d = some u → u = f ∨ u = s →
      d = rivalObj S kf m ∨ d = voteObj fv := by
    intro v i d u hview hsig hu
    rcases Run.blackout_origin S'.injects hview hsig with ⟨t, j, hse, -⟩ | ⟨t, v', p, hp', hc'⟩
    · exfalso
      obtain ⟨e, he, hnode, htime⟩ := hse.exists_event
      have hmem := List.mem_of_getElem? he
      rcases hu with rfl | rfl
      · refine hv.honest_only e hmem ?_
        change _ ∈ rho.point.faultyAt _
        rw [hfa, hnode]; exact Finset.mem_singleton_self _
      · have : E.awake u t = true := by
          rcases hse with h' | ⟨o, h'⟩
          · exact hv.tick_awake _ _ (List.mem_of_getElem? h')
          · exact hv.deliver_awake _ _ _ (List.mem_of_getElem? h')
        rw [S'.awake] at this
        simp at this
    · dsimp only [inj] at hp'
      split_ifs at hp'
      · rcases List.mem_cons.1 hp' with rfl | hp'
        · rcases hc'.cases with rfl | ⟨c, hc, -⟩
          · exact Or.inl rfl
          · cases hc
        · obtain rfl := List.mem_singleton.1 hp'
          rcases hc'.cases with rfl | ⟨c, hc, -⟩
          · exact Or.inr rfl
          · cases hc
      · cases hp'
  -- so three of five sign attestations, which is no quorum
  let sig : Finset (Fin (Fintype.card V)) := (Finset.univ.erase (rho.ownKey f)).erase (rho.ownKey s)
  have hsig : sig.card < P.toParams.fg.q := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, h5]
    · change 5 - 1 - 1 < (2 * Fintype.card V + 2) / 3
      omega
    · exact Finset.mem_erase.2 ⟨rho.key.symm.injective.ne hfs.symm, Finset.mem_univ _⟩
  have hatt : ∀ v i (a : FG.Att (Fintype.card V)), attObj a ∈ rho.ViewIdx v i → a.val ∈ sig := by
    intro v i a ha
    have key : ∀ u, u = f ∨ u = s → a.val ≠ rho.ownKey u := fun u hu e => by
      have h1 : rho.signerOf (attObj a) = some u := by
        change some (rho.key a.val) = _
        rw [e]; exact congrArg some (rho.key.apply_symm_apply u)
      rcases silent v i _ u ha h1 hu with h | h <;> cases congrArg Obj.msg h
    exact Finset.mem_erase.2 ⟨key s (Or.inr rfl), Finset.mem_erase.2 ⟨key f (Or.inl rfl),
      Finset.mem_univ _⟩⟩
  have hnode : ∀ i, i ≤ rho.events.length → nodeAt (compiledHost S (pubOf E) hn) rho w i =
      (simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn i) := fun i h => by
    have := simTraceAt_state_all S rho hn hv.toStructuralValid w i h
    rw [stateAt_eq] at this
    exact this
  have hmonoT : ∀ {i j}, i ≤ j → j ≤ rho.events.length →
      ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn i)).fg.tree ⊆
        ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn j)).fg.tree := by
    intro i j hij hj
    obtain ⟨hrun, hy, hst⟩ := prefix_reader_at S rho hn hv hj (hww _).1
    have := Compose.tree_mono hrun.toLocalRun hy (cutMap_mono S rho hn hij)
    rwa [hst, upTo_state_cutMap S rho hn hv hij hj] at this
  -- the two deliveries
  have hb0 : 0 ≤ b₀ := by linarith
  have deliver : ∀ o ∈ inj b₀ w, ∃ i : Nat, rho.events[i]? = some (.deliver w o b₀) := fun o ho =>
    Run.blackout_injected (b₀ := b₀) (b₁ := b₁) S'.injects hb0
      (by rw [hbase]; linarith) (fun h => hw.2.1 (Finset.mem_singleton.1 (S'.faulty _ h)))
      (haw w hw.2.2 _) ho
  have hinjb : inj b₀ w = [rivalObj S kf m, voteObj fv] := ite_eq_left ⟨rfl, rfl⟩
  obtain ⟨ir, hir⟩ := deliver (rivalObj S kf m) (by rw [hinjb]; exact List.mem_cons_self)
  obtain ⟨iv, hiv⟩ := deliver (voteObj fv) (by
    rw [hinjb]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hirl : ir < rho.events.length := (List.getElem?_eq_some_iff.1 hir).1
  have hivl : iv < rho.events.length := (List.getElem?_eq_some_iff.1 hiv).1
  have htime : ∀ {i o}, rho.events[i]? = some (.deliver w o b₀) → rho.cutTime (i + 1) = b₀ := by
    intro i o h; unfold Run.cutTime; simp only [h, Event.time]
  have hrival : rival S rho hn kf m = rival S base hn kf m := by
    unfold rival; rw [hhash]
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp [AC.ACParams.ts] at hTm; linarith
    · exact h
  have hsel' : rho.sel (.proposer m) = {kf} := by
    have := hsel m rfl
    rw [shapeLeaders_role] at this
    exact (congrFun (Run.withEvents_sel _ _) _).trans this
  have hslotb : P.toParams.slotOf b₀ = m + 1 := by
    have h1 := (AC.ts_le_iff_le_slot P hb0 ((m + 1 : Nat) : Int)).1 le_rfl
    have h2 : ¬ ((m + 2 : Nat) : Int) ≤ P.slot b₀ := fun h => by
      have := (AC.ts_le_iff_le_slot P hb0 ((m + 2 : Nat) : Int)).2 h
      have := hsucc (m + 1)
      linarith
    have h3 : (P.slot b₀ : Int) = ((m + 1 : Nat) : Int) := by omega
    exact_mod_cast h3
  have hY0 := rival_held (hn := hn) hv (by rw [hhash]; exact S'.hash) hsel' hir hm0
    (hslotb.symm ▸ Nat.le_succ m) hsig (hatt w ir)
  rw [hrival] at hY0
  let Y := rival S base hn kf m
  let i₀ := max ir iv + 1
  have hi₀ : i₀ ≤ rho.events.length := by dsimp only [i₀]; omega
  have hi₀t : rho.cutTime i₀ = b₀ := by
    dsimp only [i₀]
    rcases max_choice ir iv with h | h <;> rw [h]
    exacts [htime hir, htime hiv]
  have hYi : Y ∈ ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn i₀)).fg.tree :=
    hmonoT (by dsimp only [i₀]; omega) hi₀ hY0
  -- the block of the transaction, and the votes of `w`
  have hout' := (outage_iff (shapeLeaders_observes S) rho T b₀ b₁).2 hout
  obtain ⟨X, hX, hXg, hXx, keep⟩ := Attack.votes_keep_stable A rho hn hv hc hout'
    (by linarith) (hwr T) hww hread
  replace hX : X ∈ ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn j₀)).fg.tree := hX
  have ht5 : b₀ + 5 * Δ ≤ rho.horizon := by linarith
  obtain ⟨j, hj, hjt, hjall⟩ := Attack.cut_after A rho hn hv hww (t := b₀ + 5 * Δ) (by linarith) ht5
  have hsel1 := fun s => on_committee (rho := rho) hvote hv.selValid s (rho.ownKey w)
  obtain ⟨ka, a, hka, has, hka0, hka1⟩ := casts hn hv hww hc hsel1 (s := m + 1)
    (by change b₀ + Δ ≤ _; linarith)
  obtain ⟨kb, b, hkb, hbs, hkb0, hkb1⟩ := casts hn hv hww hc hsel1 (s := m + 2)
    (by change P.ts ((m + 1 + 1 : Nat) : Int) + Δ ≤ _; rw [hsucc]; linarith)
  change b₀ ≤ _ at hka0
  change _ ≤ b₀ + Δ at hka1
  have hb2 : P.ts ((m + 2 : Nat) : Int) = b₀ + 4 * Δ := hsucc (m + 1)
  change P.ts ((m + 2 : Nat) : Int) ≤ _ at hkb0
  change _ ≤ P.ts ((m + 2 : Nat) : Int) + Δ at hkb1
  have hkaj := hjall ka (by linarith)
  have hkbj := hjall kb (by linarith)
  have hjb : b₀ < rho.cutTime j := by
    have := cutMap_time_le S rho hn hv hj kb hkbj
    linarith
  have hij : i₀ ≤ j := by
    by_contra h
    have := mono (not_le.1 h).le hi₀
    linarith
  have hj₀j : j₀ ≤ j := by
    by_contra h
    have := mono (not_le.1 h).le hj₀
    linarith
  have hjb₁ : rho.cutTime j < b₁ := by linarith
  have hkfw : kf ≠ rho.ownKey w := by
    rw [← hown]; exact rho.key.symm.injective.ne hw.2.1.symm
  have hobj : ∀ c : Vote (Fintype.card V),
      (voteObj c : (protoOf (compiled (goldilocks S)) E).Object) = rivalObj S kf m ∨
        (voteObj c : (protoOf (compiled (goldilocks S)) E).Object) = voteObj fv → c = fv := by
    rintro c (h | h)
    · cases congrArg Obj.msg h
    · have h1 : encodeVote c = encodeVote fv := by
        have := congrArg Obj.msg h
        injection this with this
        injection this
      have h2 := congrArg (decodeVote (Fintype.card V)) h1
      rw [decodeVote_encodeVote, decodeVote_encodeVote] at h2
      exact Option.some.inj h2
  have hsigner : ∀ c : Vote (Fintype.card V),
      rho.signerOf (voteObj c : (protoOf (compiled (goldilocks S)) E).Object) =
        some (rho.key c.val) := fun c => rfl
  -- `w` holds the vote of `f` from the start of the outage on
  have hfv : ∀ n, i₀ ≤ n → n ≤ rho.events.length →
      fv ∈ ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn n)).ac.pool (m + 1) := by
    intro n h h'
    have one : ∀ x ∈ ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn n)).ac.pool
        (m + 1), x.val = kf → x = fv := fun x hx hxv => by
      rcases (held_vote_source hn hv hww hc h' hx).2 with h2 | h2
      · exact absurd (hxv.symm.trans h2) hkfw
      · refine hobj x (silent w n _ f h2 ?_ (Or.inl rfl))
        rw [hsigner, hxv, ← hown]; exact congrArg some (rho.key.apply_symm_apply f)
    rcases delivered_vote_held hn hv hww hc (by dsimp only [i₀] at h; omega : iv < n) h' hiv
      (by exact_mod_cast hslotb) with h2 | ⟨x, hx, y, hy, hne, hxv, hyv⟩
    · exact h2
    · exact absurd ((one x hx hxv).trans (one y hy hyv).symm) hne
  have honly : ∀ c ∈ ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn j)).ac.pool
      (m + 1), c = fv ∨ c.val = rho.ownKey w := by
    intro c hcp
    obtain ⟨hcs, h | hview⟩ := held_vote_source hn hv hww hc hj hcp
    · exact Or.inr h
    by_cases hu : rho.key c.val = f ∨ rho.key c.val = s
    · exact Or.inl (hobj c (silent w j _ _ hview (hsigner c) hu))
    by_cases huw : rho.key c.val = w
    · exact Or.inr (rho.key.eq_symm_apply.2 huw)
    rcases Run.blackout_view S'.injects hv hj hjb₁ hview (hsigner c) huw with
      ⟨t, ht, hrel⟩ | ⟨t, v', p, hp', hc'⟩
    · have := released_vote_late hn hv hc hrel
      rw [hcs] at this
      exact absurd (this.trans_lt ht) (lt_irrefl _)
    · refine Or.inl (hobj c ?_)
      dsimp only [inj] at hp'
      split_ifs at hp'
      · rcases List.mem_cons.1 hp' with rfl | hp'
        · rcases hc'.cases with h | ⟨c, hc, -⟩
          · exact Or.inl h
          · cases hc
        · obtain rfl := List.mem_singleton.1 hp'
          rcases hc'.cases with h | ⟨c, hc, -⟩
          · exact Or.inr h
          · cases hc
      · cases hp'
  -- the conflict
  have hYs : Y.slot = m := rival_slot
  have takes : ∀ n, i₀ ≤ n → n ≤ rho.events.length → ∀ Z ∈ ((simTraceAt S rho hn).state
      (rho.ownKey w) (cutMap S rho hn j₀)).fg.tree, Z.root ≠ P.toParams.genesisRoot →
      Z ∈ ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn n)).fg.tree ∧
        ¬ Goldilocks.Compatible
          ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn n)).fg.tree Z Y := by
    intro n h h' Z hZ hZg
    have hj₀n : j₀ ≤ n := by
      by_contra h2
      have h3 := mono (not_le.1 h2).le hj₀
      have h4 := mono h h'
      linarith
    obtain ⟨hrun, hy, hst⟩ := prefix_reader_at S rho hn hv h' (hww _).1
    have hr := Compose.fg_reachable hrun.toLocalRun hy (cutMap S rho hn n)
    rw [hst] at hr
    have hstart := compiled_starts rho hn hv hcT Z (by dsimp only; rw [hnode j₀ hj₀]; exact hZ)
    refine ⟨hmonoT hj₀n h' hZ,
      ProtocolBlocks.genesis_child_conflicts hr rival_parent (hmonoT hj₀n h' hZ) hZg ?_⟩
    rw [rival_slot]
    exact (Params.slotTime_strictMono P.toParams).lt_iff_lt.1
      ((hstart.trans hct).trans_lt hTm)
  -- the votes that count
  have hgen : ∀ i ≤ cutMap S rho hn j, ((simTraceAt S rho hn).state (rho.ownKey w) i).fg.F =
      P.toParams.genesisBlock ([], []) := by
    intro i hi
    obtain ⟨hrun, hy, hst⟩ := prefix_reader_at S rho hn hv hj (hww _).1
    have hr := Compose.fg_reachable hrun.toLocalRun hy i
    have hsub := Compose.tree_mono hrun.toLocalRun hy hi
    rw [hst] at hsub
    rw [Trace.upTo_state _ _ fun q hq => cutMap_time_le S rho hn hv hj q (hq.trans_le hi)]
      at hr hsub
    have : P.toParams.fg.StockRule := ⟨Setup.Stock.quorum_eq (S := S) _⟩
    exact ProtocolBlocks.finalized_eq_genesis hr hsig fun B hB a ha =>
      hatt w j a (held_att_in_view_at S rho hn hv hj (hww _).1 (hsub hB) ha)
  have hdat : ∀ s : Nat, compiledBallots S (pubOf E) hn (rho.stateBefore j w).st s =
      (AC.voteViewList ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn j)).ac
        (Node.frame ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn j))) s
          (AC.ETime.of (P.ts s + 3 * Δ))).2 := fun s => by
    have h : AC.freeze P (s + 1) = P.ts s + 3 * Δ := by
      unfold AC.freeze
      rw [hPΔ]; push_cast; rw [add_sub_cancel_right]
    rw [← h]
    exact congrArg (fun st : NodeState _ => (AC.voteViewList st.ac (Node.frame st) s
      (AC.ETime.of (AC.freeze P (s + 1)))).2) (hnode j hj)
  have head_ne : ∀ {H : Blk P}, H ∈ ((simTraceAt S rho hn).state (rho.ownKey w)
      (cutMap S rho hn j)).fg.tree → Anc ((simTraceAt S rho hn).state (rho.ownKey w)
        (cutMap S rho hn j)).fg.tree X H → H.root ≠ P.genesisRoot := by
    intro H hH hXH hroot
    obtain ⟨hrun, hy, hst⟩ := prefix_reader_at S rho hn hv hj (hww _).1
    have hr := Compose.fg_reachable hrun.toLocalRun hy (cutMap S rho hn j)
    rw [hst] at hr
    obtain ⟨-, hU, hgm, -⟩ := Store.accepted_tree _ _ _ _ hr
    rcases hXH.cases_tail with rfl | ⟨A, -, -, -, hpar⟩
    · exact hXg hroot
    · obtain rfl := hU.1 hH hgm hroot
      cases hpar
  have hrunS := simTraceAt_goldilocksRun S rho hn hv
  have hheadA := own_vote_head hn hv hww hc hj hkaj hka (keep ka a hka hka0 (by linarith))
  have hheadB := own_vote_head hn hv hww hc hj hkbj hkb (keep kb b hkb (by linarith) (by linarith))
  have hcountA := own_vote_counted hn hv hww hc hj hkaj hka (T := P.ts a.msg.slot + 3 * Δ)
    (by rw [has]; change _ < b₀ + 3 * Δ; linarith) (by rw [hPΔ']; linarith)
    (by obtain ⟨H, hH, hr, hXH⟩ := hheadA; rw [← hr]; exact head_ne hH hXH) hgen
  have hcountB := own_vote_counted hn hv hww hc hj hkbj hkb (T := P.ts b.msg.slot + 3 * Δ)
    (by rw [hbs]; linarith) (by rw [hPΔ']; linarith)
    (by obtain ⟨H, hH, hr, hXH⟩ := hheadB; rw [← hr]; exact head_ne hH hXH) hgen
  rw [has] at hcountA
  rw [hbs] at hcountB
  have hiT : ∀ r < cutMap S rho hn i₀, (simTraceAt S rho hn).time r < P.ts ((m + 1 : Nat) : Int) +
      3 * Δ := fun r hr => by
    have := cutMap_time_le S rho hn hv hi₀ r hr
    change _ < b₀ + 3 * Δ
    linarith
  have hiq : cutMap S rho hn i₀ < cutMap S rho hn j := lt_of_le_of_lt (not_lt.1 fun h => by
    have := cutMap_time_le S rho hn hv hi₀ kb h
    linarith) hkbj
  have hcountF := held_vote_counted hn hv hww hc hj hiq hiT hiq.le hiT (v := fv)
    (by change b₀ + Δ < b₀ + 3 * Δ; linarith) (hfv i₀ le_rfl hi₀) hYi rfl
    (by rw [hYs]; exact Nat.le_succ m)
    (by simp only [Y, rival, blockOf_eq]; exact taggedRoot_ne _ _) hgen
  have live := (correct V E rho hv.toStructuralValid).resolve_right (not_or.2 ⟨hv.unforged, hc⟩)
  refine ⟨E, rho, T, b₀, b₁, w, f, 0, i₀, j, X, Y, fv, a.msg, b.msg,
    by dsimp only [T]; linarith, ?_, ?_⟩
  · refine ⟨S'.cleanAt, hout, ⟨hT0, by linarith, hb1, ⟨w, hwr T⟩, ⟨s, b₀, le_rfl, by linarith,
        hon s hfs.symm _, (S'.awake s b₀).trans (by simp)⟩, ⟨w, rho.horizon, hh.ge, le_rfl, hwr _⟩⟩,
      fun t => (hfa t).symm ▸ Finset.mem_singleton_self f, hww,
      ⟨q, (k : Time) * Δ, by dsimp only [T]; linarith, hon q hq.1 _, haw q hq.2 _, by
        rw [hsub]; simp⟩, fun g hg => by cases hg; exact hread,
      ⟨X, by rw [hnode j₀ hj₀]; exact hX, hXg, hXx⟩,
      ⟨i₀, Y, ⟨hi₀, (hww _).1⟩, hi₀t.ge, by rw [hi₀t]; linarith,
        by rw [hnode i₀ hi₀]; exact hYi,
        ⟨kf, by simp [Y, rival, blockOf_eq], ?_, ?_⟩, fun Z hZ hZg => ?_⟩, ?_,
      fun v i hi g hg => ?_,
      ⟨fun v t h1 h2 h3 g hg => ?_, w, rho.horizon, hh.ge, le_rfl, hwr _⟩⟩
    · rw [← hown]; exact rho.key.apply_symm_apply f
    · rw [hYs, shapeLeaders_role]; exact hsel'
    · rw [hnode j₀ hj₀] at hZ
      rw [hnode i₀ hi₀]
      exact takes i₀ le_rfl hi₀ Z hZ hZg
    · exact S'.late (compiled_leadersSend A) (Nat.succ_pos m) (by simp) (hgrid (m + 1)).symm hb1
        (by rw [hbase]; linarith) hw
    · cases hg
      exact read_final_nil hv hi.1 hi.2 hsig (hatt v i)
    · cases hg
      have h := live.persists _ rfl T b₀ b₁ hout w (hwr T) t h1 h2 v h3
      exact h.subset hread
  · refine ⟨⟨⟨hi₀, (hww _).1⟩, hi₀t⟩, ⟨⟨hj, (hww _).1⟩, hjb, hjb₁⟩,
      ⟨by rw [hnode i₀ hi₀]; exact hYi, by rw [hown]; simp [Y, rival, blockOf_eq]⟩,
      ⟨?_, hown.symm, rfl⟩, ?_, ?_, ⟨?_, own_vote_val hn hv hc hka, ?_⟩,
      ⟨?_, own_vote_val hn hv hc hkb, ?_⟩⟩
    · rw [hYs, hdat]; exact hcountF
    · rw [hYs, hdat]
      exact fun c hcp => honly c (AC.mem_voteViewList_snd.1 hcp).1.1
    · rw [hnode j hj]
      obtain ⟨h1, h2⟩ := takes j hij hj X hX hXg
      exact ⟨h1, hmonoT hij hj hYi, hXx, h2⟩
    · rw [hYs, hdat]; exact hcountA
    · rw [hnode j hj]; exact hheadA
    · rw [hYs, hdat]; exact hcountB
    · rw [hnode j hj]; exact hheadB

/-- **In a Goldilocks outage an honest node counts the vote of a faulty validator for a conflicting
block, and votes on for the block of the stable transaction.** -/
theorem goldilocks_attackedOutage (S : Setup) (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn)
    (hvote : S.vote.participationKind = none) (hk3 : 3 ≤ S.k) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V] (h5 : Fintype.card V = 5) {Δ : Time} (hΔ : 1 < Δ)
    (k : Nat) :
    have hn : 1 ≤ Fintype.card V := by omega
    ∃ (E : Env V) (rho : Model.Run (goldilocksFamily S) E) (T b₀ b₁ : Time) (w f : V) (x : Tx)
      (i j : Nat) (X Y : (goldilocksHost S (pubOf E) hn).A.Blk) (v a b : Vote (pubOf E).n),
      (k : Time) * Δ ≤ T ∧ RivalOutage (goldilocksLeaders S) (goldilocksAdvert A)
        (goldilocksHost S (pubOf E) hn) (fun X x => x ∈ decodeTxs X.input) Δ rho T b₀ b₁ w f x ∧
      Attacked (goldilocksHost S (pubOf E) hn) (goldilocksBallots S (pubOf E) hn)
        (fun X x => x ∈ decodeTxs X.input) rho b₀ b₁ w f x i j X Y v a b := by
  intro hn
  have : S.Stock := ⟨hq⟩
  exact of_compiled_ballots S (p := fun F L N B => SleepyCorrect L (goldilocksAdvert A) →
    ∃ (E : Env V) (rho : Model.Run F E) (T b₀ b₁ : Time) (w f : V) (x : Tx) (i j : Nat)
      (X Y : (N (pubOf E) hn).A.Blk) (v a b : Vote (pubOf E).n), (k : Time) * Δ ≤ T ∧
      RivalOutage L (goldilocksAdvert A) (N (pubOf E) hn) (fun X x => x ∈ decodeTxs X.input) Δ rho
        T b₀ b₁ w f x ∧
      Attacked (N (pubOf E) hn) (B (pubOf E) hn) (fun X x => x ∈ decodeTxs X.input) rho b₀ b₁ w f x
        i j X Y v a b)
    (fun correct => compiled_attack hvote hk3 A h5 hn correct hΔ k)
    ((Growing.goldilocks_correct.2 S hq).2 A).2.1

end Consensus.Goldilocks
end
