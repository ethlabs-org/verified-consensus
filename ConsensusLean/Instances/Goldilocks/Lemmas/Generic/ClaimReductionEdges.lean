module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.ClaimTransports
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.EngineEdges
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.ChainRepresentationEdges
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.CorrectnessEdges
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.OutageSupply
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SleepyTransport
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws

public section

/-! # The claims of a run from its suppliers

Each theorem takes one valid run, its map `M` to a protocol run and the record
`LocalClaimSuppliers` of what the protocol proves about it, and gives one claim of that run or a
hash collision. What a claim needs of the quorum rule is a separate premise: `FaultyFail` for a
sleepy run or an outage, `HealthyFacts` for a healthy run. So the theorems hold for every rule.
`meetsObligations_of_local` adds the bounds of a fixed validator set.

Outputs are read through the one stored-read context and its transport: engine-cut reads at the
stored read, claim-time reads at `endCut t`. Healed safety's same-reader ancestry is never inferred
from compatibility.
-/

set_option autoImplicit false
namespace Consensus.Goldilocks.Generic
open Shape Blocks

variable {P : Params} {A : NodeAC P} {O : OutputSchema} {Info : Type}
  [DecidableEq Info] [Countable Info]
  {F : ChainShapeFamily O Info} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {rho : Model.Run (compiled F) E} {payload : A.Blk → Set Nat}

section StoredReads

/-- The engine cut at the end of `t ≥ 0` is at a time `≤ t`. -/
theorem cutTime_endCut_le (rho : Model.Run (compiled F) E) {t : Time} (ht : 0 ≤ t) :
    rho.cutTime ((chainTrace rho).endCut t) ≤ t :=
  Nat.findGreatest_spec (P := fun i => rho.cutTime i ≤ t) (Nat.zero_le _)
    (by simpa [Model.Run.cutTime] using ht)

/-- A confirmed-tip output of a node honest at its engine cut is the chain of its stored read tip
in its store at the stored read's cut. -/
theorem stored_output_eq {M : RunMap rho payload} {R : StoredReadContext M}
    (hR : StoredReadTransport M R) (hv : rho.ExecutionValid) {g : O.Id}
    (hg : ∀ st t, M.tip g st t = A.confirmed st.ac (Node.frame st) t) {v : V} {i : Nat}
    (hi : i ≤ rho.events.length) (hh : rho.point.HonestAt v (rho.cutTime i)) :
    (chainTrace rho).read g v i =
      (M.chain (M.trace.state (M.validator.symm v) (R.cut v i)) (R.tip v i)).map M.header := by
  change (F (Model.pubOf E)).out g (rho.stateBefore i v).st.1 = _
  rw [M.output_eq g v i hi, M.state_eq v i hi hh, hg, hR.source_state hv v i hi,
    hR.current_tip hv v i hi hh]
  rfl

/-- A confirmed-tip output read at the end of a time `t` at which its reader is ready is the chain
of the confirmed read at `t` in its store at the mapped cut of `endCut t`. -/
theorem end_read_output_eq {M : RunMap rho payload} {R : StoredReadContext M}
    (hR : StoredReadTransport M R) (hv : rho.ExecutionValid) {g : O.Id}
    (hg : ∀ st t, M.tip g st t = A.confirmed st.ac (Node.frame st) t) {c : Time} (hc : 0 ≤ c)
    {v : V} {t : Time} (ht : 0 ≤ t) (hth : t ≤ rho.horizon) (hr : rho.point.Ready c v t) :
    (chainTrace rho).readAt g v t =
      (M.chain (M.trace.state (M.validator.symm v) (M.cut ((chainTrace rho).endCut t)))
        (confirmedRead M.trace (M.validator.symm v) (M.cut ((chainTrace rho).endCut t))
          t)).map M.header := by
  have hi : (chainTrace rho).endCut t ≤ rho.events.length := Nat.findGreatest_le _
  have hh : rho.point.HonestAt v (rho.cutTime ((chainTrace rho).endCut t)) := fun h =>
    hr.1 (rho.faultyAt_mono (cutTime_endCut_le rho ht) h)
  change (chainTrace rho).read g v ((chainTrace rho).endCut t) = _
  rw [stored_output_eq hR hv hg hi hh, hR.source_tip, (hR.end_read hv c hc v t ht hth hr).1]
  unfold confirmedRead
  rw [hR.source_state hv v _ hi]

end StoredReads

variable {M : RunMap rho payload} {fgHold : Time} {L : ACCorrectLocal A M.signer fgHold}
  {K : Contract ProgressReq} {Led : K.Idx → Time → Prop} {D : OutagePolicy M}
  {R : StoredReadContext M}

/-- Honest ancestry of two blocks held at honest cuts is a prefix of their chains. -/
private theorem held_prefix (h : SleepyClaimSuppliers M L K D R) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) {u v : V} {i j : Nat} (hi : i ≤ rho.events.length)
    (hj : j ≤ rho.events.length) (hu : rho.point.HonestAt u (rho.cutTime i))
    (hv' : rho.point.HonestAt v (rho.cutTime j)) {X Y : A.Blk}
    (hX : X ∈ (M.trace.state (M.validator.symm u) (M.cut i)).fg.tree)
    (hY : Y ∈ (M.trace.state (M.validator.symm v) (M.cut j)).fg.tree)
    (hXY : Anc (M.trace.HonestBlocksAt M.honest) X Y) :
    (M.chain (M.trace.state (M.validator.symm u) (M.cut i)) X).map M.header <+:
      (M.chain (M.trace.state (M.validator.symm v) (M.cut j)) Y).map M.header := by
  have hsub : ∀ w k, k ≤ rho.events.length → rho.point.HonestAt w (rho.cutTime k) →
      (M.trace.state (M.validator.symm w) (M.cut k)).fg.tree ⊆ M.trace.HonestBlocksAt M.honest :=
    fun w k hk hh Z hZ =>
      let hr := h.engineRead.honest hv w k hk hh
      ⟨_, _, _, hr.2.2.1, hr.2.1.1, hr.1, hZ⟩
  exact h.reads.ancestor_prefix u v i j hi hj hu hv' (h.honestReads.reachable hv u i hi hu)
    (h.honestReads.reachable hv v j hj hv') (h.honestReads.roots hv u i hi hu)
    (h.honestReads.roots hv v j hj hv') (h.coherent hc) (hsub u i hi hu) (hsub v j hj hv')
    _ _ hX hY hXY

/-- An honest ancestor of a block held at an honest cut is in that block's chain. -/
private theorem header_mem (h : SleepyClaimSuppliers M L K D R) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) {v : V} {i : Nat} (hi : i ≤ rho.events.length)
    (hh : rho.point.HonestAt v (rho.cutTime i)) {X Y : A.Blk}
    (hY : Y ∈ (M.trace.state (M.validator.symm v) (M.cut i)).fg.tree)
    (hXY : Anc (M.trace.HonestBlocksAt M.honest) X Y) (hX : X.root ≠ P.genesisRoot) :
    M.header X ∈ (M.chain (M.trace.state (M.validator.symm v) (M.cut i)) Y).map M.header := by
  have hr := h.engineRead.honest hv v i hi hh
  have hXt := mem_of_honest_anc_at_from (L.run.run_local (h.run.run hv))
    (h.run.no_collision hv hc) hr.2.2.1 hr.2.1.1 hr.1 hXY hY
  exact (held_prefix h hv hc hi hi hh hh hXt hY hXY).subset (h.reads.tip_in_chain _ _ hXt hX)

/-- A reader ready at `t` is honest at the engine cut that ends there. -/
private theorem honest_endCut {c t : Time} {v : V} (ht : 0 ≤ t) (hr : rho.point.Ready c v t) :
    rho.point.HonestAt v (rho.cutTime ((chainTrace rho).endCut t)) :=
  fun hf => hr.1 (rho.faultyAt_mono (cutTime_endCut_le rho ht) hf)

section OutputAccountabilityProofs

/-- Accountable safety of the final output. A hash collision is the
claim's excuse. Otherwise two final reads at honest engine cuts are the chains of the readers'
finalized caches (`HonestChainReads`). Compatible caches give a chain prefix
(`ReadRepresentation.ancestor_prefix` in the coherent honest universe). Incompatible caches give
`2q − n` validators with slashable attestation pairs on the two finality chains
(`ActualReadAccountability`), which the readers' views hold (`chain_att_view`), and
`α·n ≤ 2q − n` (`AccountableFractionFit`). -/
theorem finalAccountabilityReduction (hv : rho.ExecutionValid)
    (h : LocalClaimSuppliers M L K Led D R) (hacc : ActualReadAccountability M L.run)
    (hfit : AccountableFractionFit P K) (g : O.Id) (hg : O.output .final = some g) :
    (chainTrace rho).AccountablySafe rho.ViewIdx rho.Slashable K.params.α g 0 ∨
      rho.HashCollision := by
  by_cases hc : rho.HashCollision
  · exact Or.inr hc
  refine Or.inl ?_
  have hrun := h.run.run hv
  have hread : ∀ v i, i ≤ rho.events.length → rho.point.HonestAt v (rho.cutTime i) →
      (chainTrace rho).read g v i =
        (M.chain (mappedReadState M v i) (mappedReadState M v i).fg.F).map M.header := by
    intro v i hi hh
    rw [h.honestChains.output_read v i hi hh g, h.honestChains.finalized_tip g hg]
  intro u v i j hi hj hu hv'
  rw [hread u i hi.1 hu, hread v j hj.1 hv']
  by_cases hcomp : Compatible (M.trace.HonestBlocksAt M.honest)
      (M.trace.finalizedAt (M.validator.symm u) (M.cut i))
      (M.trace.finalizedAt (M.validator.symm v) (M.cut j))
  · left
    rcases hcomp with hanc | hanc
    · exact Or.inl (held_prefix h.toSleepyClaimSuppliers hv hc hi.1 hj.1 hu hv'
        (h.honestChains.finalized_held hv u i hi.1 hu)
        (h.honestChains.finalized_held hv v j hj.1 hv') hanc)
    · exact Or.inr (held_prefix h.toSleepyClaimSuppliers hv hc hj.1 hi.1 hv' hu
        (h.honestChains.finalized_held hv v j hj.1 hv')
        (h.honestChains.finalized_held hv u i hi.1 hu) hanc)
  · right
    obtain ⟨X, -, Y, -, W, hW, hWatt⟩ := hacc hrun (h.run.no_collision hv hc) _ _ _ _ _ _
      (h.engineRead.honest hv u i hi.1 hu) (h.engineRead.honest hv v j hj.1 hv') hcomp
    have hview : ∀ a ∈ BlockFinality.ChainAtts M.trace (M.validator.symm u) (M.cut i) X ∪
        BlockFinality.ChainAtts M.trace (M.validator.symm v) (M.cut j) Y,
        M.attObject a ∈ rho.ViewIdx u i ∪ rho.ViewIdx v j := by
      intro a ha
      rcases ha with ha | ha
      · exact Or.inl (h.honestReads.chain_att_view hv u i hi.1 hu X a ha)
      · exact Or.inr (h.honestReads.chain_att_view hv v j hj.1 hv' Y a ha)
    have hconv : W.map M.validator.toEmbedding ⊆
        Consensus.convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j) := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨a, ha, b, hb, haw, hab⟩ := hWatt w hw
      classical
      simp only [Consensus.convicted, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨M.attObject a, hview a ha, M.attObject b, hview b hb, ?_, ?_, M.att_conflict a b hab⟩
      · rw [M.att_signer, haw]; rfl
      · rw [M.att_signer, ← hab.1, haw]; rfl
    have hcard := Finset.card_le_card hconv
    rw [Finset.card_map] at hcard
    have hV : Fintype.card V = P.n := by
      simpa using (Fintype.card_congr M.validator).symm
    have hacc' : K.params.α * (P.n : ℚ) ≤ ((2 * P.q - P.n : Nat) : ℚ) := hfit
    rw [hV]
    calc (P.n : ℚ) * K.params.α = K.params.α * P.n := mul_comm _ _
      _ ≤ ((2 * P.q - P.n : Nat) : ℚ) := hacc'
      _ ≤ W.card := by exact_mod_cast hW
      _ ≤ _ := by exact_mod_cast hcard

end OutputAccountabilityProofs

section PersistenceProof

/-- Persistence of the stable output. A hash collision is the claim's
excuse. Otherwise both reads are confirmed reads at the readers' end cuts
(`end_read_output_eq`, with `confirmed_tip` and `ResilienceTipTransport`). The outage
policy's protection (`OutageReadPoint.protection`) relates them in the honest universe from the
recovery point on: the outage times and service come from `Outage` (`OutageServiceSupply`), its
participation at the local catch-up from `OutageTransport.participation_local`, the policy
durations from `OutageRecoveryBinding`, and both ready read points from
`StoredReadTransport.end_read` at the local catch-up `C.catchUp ≤ cDur`. Their honest ancestry
gives a chain prefix (`ReadRepresentation.ancestor_prefix`), with both tips held
(`LocalReadPoint.held`). -/
theorem persistenceReduction (hv : rho.ExecutionValid) (h : SleepyClaimSuppliers M L K D R)
    (g : O.Id) (hg : O.output .stable = some g) (T b₀ b₁ : Time)
    (hout : (Sys F V).Outage (shapeProgress F V).toExternal K T b₀ b₁ ⟨E, rho⟩)
    (hfail : FaultyFail M.trace M.honest rho.horizon) :
    (chainTrace rho).ProtectedReadyFrom ((Sys F V).cDur K ⟨E, rho⟩) g
      (resilienceTarget O g) T ((Sys F V).recoveryAt K b₁ ⟨E, rho⟩) ∨ rho.HashCollision := by
  by_cases hc : rho.HashCollision
  · exact Or.inr hc
  refine Or.inl ?_
  have hrun := h.run.run hv
  obtain ⟨hsvc, hgst⟩ := h.outageService hv hc T b₀ b₁ hout
  obtain ⟨hpop, hcom⟩ := h.outage.participation_local h.recovery hv hout
  obtain ⟨htimes, -⟩ := hout
  change 0 ≤ T ∧ T + (K.params.lag : Time) * E.ΔAC ≤ b₀ ∧ b₀ ≤ b₁ ∧
    b₁ ≤ b₀ + (K.params.budget : Time) * E.ΔAC at htimes
  obtain ⟨hT0, hlag, hb01, hbud⟩ := htimes
  have hΔ : 0 < E.ΔAC := by rw [← M.delta_eq]; exact P.hΔ
  have hcDur : 0 ≤ (Sys F V).cDur K ⟨E, rho⟩ := by
    change 0 ≤ (K.params.catchUp : Time) * E.ΔAC
    positivity
  have hcu : L.catchUp ≤ (Sys F V).cDur K ⟨E, rho⟩ := by
    linarith [h.recovery.catchUp]
  have hlag0 : (0 : Time) ≤ (K.params.lag : Time) * E.ΔAC := by positivity
  have hrec0 : (0 : Time) ≤ (K.params.recovery : Time) * E.ΔAC := by positivity
  have hmono : ∀ {y i t}, ReadyReadPoint M.trace M.honest rho.horizon
      ((Sys F V).cDur K ⟨E, rho⟩) y i t →
      ReadyReadPoint M.trace M.honest rho.horizon L.catchUp y i t :=
    fun hr => ⟨hr.1, fun u hu hut => hr.2 u ((max_le_max le_rfl (by linarith)).trans hu) hut⟩
  intro v hvT t ht₀ ht w hwt
  change b₁ + (K.params.recovery : Time) * E.ΔAC ≤ t at ht₀
  have hTt : T ≤ t := by linarith
  have hTh : T ≤ rho.horizon := hTt.trans ht
  have ht0 : 0 ≤ t := hT0.trans hTt
  obtain ⟨-, hsv, hpv, hbv⟩ := h.storedRead.end_read hv _ hcDur v T hT0 hTh hvT
  obtain ⟨-, hsw, hpw, hbw⟩ := h.storedRead.end_read hv _ hcDur w t ht0 ht hwt
  rw [end_read_output_eq h.storedRead hv (h.reads.confirmed_tip g hg) hcDur hT0 hTh hvT,
    end_read_output_eq h.storedRead hv (h.resilience g hg) hcDur ht0 ht hwt]
  have hanc := h.outageRead.protection _ _ _ _ _ D.point E.ΔAC T b₀ b₁
    ((Sys F V).recoveryAt K b₁ ⟨E, rho⟩) hrun (h.run.no_collision hv hc) D.binding
    hT0 (by rw [h.recovery.lag]; exact hlag) hb01 (by rw [h.recovery.budget]; exact hbud)
    (by change b₁ ≤ b₁ + (K.params.recovery : Time) * E.ΔAC; linarith)
    (by rw [h.recovery.duration]; exact le_rfl) hsvc hgst hpop hcom
    (by rw [D.horizon]; exact hfail) _ _ _ _ _
    (by rw [D.horizon]; exact hmono hpv) hbv hsv ht₀
    (by rw [D.horizon]; exact hmono hpw) hbw hsw
  exact held_prefix h hv hc (Nat.findGreatest_le _) (Nat.findGreatest_le _)
    (honest_endCut hT0 hvT) (honest_endCut ht0 hwt) (h.localRead.held _ _ _ _ _ hrun _ _ _ _ hpv.1)
    (h.localRead.held _ _ _ _ _ hrun _ _ _ _ hpw.1) hanc

end PersistenceProof

section HealedSafetyProof

/-- Healed safety of a nonfinal output. A hash collision is the
claim's excuse, and without validators past the horizon no cut is from the heal point. Every
read at an engine cut is the chain of the reader's stored read tip (`stored_output_eq`), held in
its store (`LocalReadPoint.held` at the stored read point of `StoredReadTransport.ready_point`).
- Monotonicity: the same reader's tips are ancestors (`HealedReadAncestry`).
- Agreement: the selected reset and its opening (`ResetHealBudgetSupply`) with the premises
  (`PreparationPremisesSupply`) and the healing bound
  (`ACHealing.heal_after_reset`) give compatible tips at the opening's margin
  (`HealthyReadPoint.healed`): the stored reads are at `R.now ≥ cutTime − 1 ≥ heal − 1`.
Honest ancestry of two held tips is a chain prefix (`ReadRepresentation.ancestor_prefix`). -/
theorem healedSafetyReduction (hcf : CommitteeHalfFit K) (hv : rho.ExecutionValid)
    (h : LocalClaimSuppliers M L K Led D R) (cap : Capability) (g : O.Id)
    (hcap : cap = .available ∨ cap = .stable) (hg : O.output cap = some g) (idx : K.Idx)
    (gst : Time) (hH : HealthyFacts M K gst)
    (hprog : (Sys F V).prog (shapeProgress F V) K cap idx ((Sys F V).ready K gst ⟨E, rho⟩)
      ((Sys F V).heal K cap idx gst ⟨E, rho⟩) ⟨E, rho⟩) :
    (chainTrace rho).ReadySafe ((Sys F V).cDur K ⟨E, rho⟩) g
      ((Sys F V).heal K cap idx gst ⟨E, rho⟩) ∨ rho.HashCollision := by
  by_cases hc : rho.HashCollision
  · exact Or.inr hc
  refine Or.inl ?_
  have hrun := h.run.run hv
  set heal := (Sys F V).heal K cap idx gst ⟨E, rho⟩
  have hlaws := (Model.sysOf_laws O (compiled F) V).trace ⟨E, rho⟩ hv
  by_cases hb : heal ≤ rho.horizon
  swap
  · have hnone : ∀ k, ¬ (chainTrace rho).InCuts heal k := fun k hk =>
      hb (hk.2.trans (hlaws.cutTime_le_horizon k hk.1))
    exact ⟨fun _ _ i _ hi => (hnone i hi).elim, fun _ i _ hi => (hnone i hi).elim⟩
  have hΔ : 0 < E.ΔAC := by rw [← M.delta_eq]; exact P.hΔ
  have hheal0 : 0 ≤ heal := by
    change 0 ≤ max gst 0 + (K.params.heal cap idx : Time) * E.ΔAC
    have := le_max_right gst 0
    positivity
  set c := (Sys F V).cDur K ⟨E, rho⟩
  have hcu0 := L.durations.2.1
  have hcu := h.deadlines.catchUp
  have hc0 : 0 ≤ c - 1 := by linarith
  have hgtip : ∀ st t, M.tip g st t = A.confirmed st.ac (Node.frame st) t := by
    rcases hcap with rfl | rfl
    · exact M.available_tip g hg
    · exact h.reads.confirmed_tip g hg
  -- the stored read of a reader ready at an engine cut, and its tip held at the mapped cut
  have hread : ∀ v i, (chainTrace rho).InCuts heal i → rho.point.Ready c v (rho.cutTime i) →
      ReadyReadPoint M.trace M.honest rho.horizon (c - 1) (M.validator.symm v)
        (R.cut v i) (R.now v i) ∧
      ReadBoundary M.trace (M.validator.symm v) (R.cut v i) ∧
      rho.cutTime i - 1 ≤ R.now v i ∧
      (chainTrace rho).read g v i =
        (M.chain (M.trace.state (M.validator.symm v) (M.cut i)) (R.tip v i)).map
          M.header ∧
      R.tip v i ∈ (M.trace.state (M.validator.symm v) (M.cut i)).fg.tree := by
    intro v i hi hr
    obtain ⟨hp, hbd, hnow⟩ := h.storedRead.ready_point hv (c - 1) hc0 v i hi.1
      (by rwa [sub_add_cancel])
    have hheld := h.localRead.held _ _ _ _ _ hrun _ _ _ _ hp.1
    rw [← h.storedRead.source_tip, h.storedRead.source_state hv v i hi.1] at hheld
    refine ⟨hp, hbd, hnow, ?_, hheld⟩
    rw [stored_output_eq h.storedRead hv hgtip hi.1 hr.1, h.storedRead.source_state hv v i hi.1]
  refine ⟨fun u v i j hi hj hu hv' => ?_, fun v i j hi hij hj hvi hvj => ?_⟩
  · obtain ⟨hpu, hbu, hnu, hru, hmu⟩ := hread u i hi hu
    obtain ⟨hpv, hbv, hnv, hrv, hmv⟩ := hread v j hj hv'
    rw [hru, hrv]
    have hP := h.preparation hv hc cap idx gst hcap hH hprog hb
    obtain ⟨a, ha, hab, hbudget, -, -, s₁, z, k, X, hs₁, hgs₁, h6, hms₁, hX⟩ :=
      h.resetBudget hv hc cap idx gst hcap hH hprog hb
    have hheal := L.healing.heal_after_reset hcf hrun hP ha hab hbudget
    have hheal₁ : HealedFrom M.trace M.honest M.proposer s₁ rho.horizon :=
      fun s s' z z' k k' X X' hs => hheal s s' z z' k k' X X' (hs₁.trans hs)
    have hmono : ∀ {y i t}, ReadyReadPoint M.trace M.honest rho.horizon (c - 1) y i t →
        ReadyReadPoint M.trace M.honest rho.horizon L.catchUp y i t :=
      fun hr => ⟨hr.1, fun w hw hwt => hr.2 w ((max_le_max le_rfl (by linarith)).trans hw) hwt⟩
    have hg0 : max gst 0 ≤ P.slotTime s₁ := by
      change AC.gbar gst + 4 * P.Δ ≤ P.slotTime s₁ at hgs₁
      have := P.hΔ
      unfold AC.gbar at hgs₁
      linarith
    have hcomp := ((h.healthyRead.healed _ _ _ _ _ _ _ _ _ _ _ hcf
      hrun hP ha hab hbudget hs₁ hheal₁ hg0).1
      ⟨z, k, X, hX⟩ h6 hgs₁ _ _ _ _ _ _
      (by have := hi.2; change heal ≤ rho.cutTime i at this; linarith)
      (by have := hj.2; change heal ≤ rho.cutTime j at this; linarith)
      (hmono hpu) (hmono hpv) hbu hbv)
    rw [← h.storedRead.source_tip, ← h.storedRead.source_tip] at hcomp
    rcases hcomp with hXY | hXY
    · exact Or.inl (held_prefix h.toSleepyClaimSuppliers hv hc hi.1 hj.1 hu.1 hv'.1 hmu hmv hXY)
    · exact Or.inr (held_prefix h.toSleepyClaimSuppliers hv hc hj.1 hi.1 hv'.1 hu.1 hmv hmu hXY)
  · obtain ⟨-, -, -, hri, hmi⟩ := hread v i hi hvi
    obtain ⟨-, -, -, hrj, hmj⟩ := hread v j hj hvj
    rw [hri, hrj]
    exact held_prefix h.toSleepyClaimSuppliers hv hc hi.1 hj.1 hvi.1 hvj.1 hmi hmj
      (h.healedAncestry hv hc cap idx gst hcap hH hprog hheal0 hb v i j hi hij hj hvi hvj
        (h.storedRead.now_bound hv v j hj.1 hvj.1))

end HealedSafetyProof

section HealthyLivenessProof

/-- **A final window that every ready reader has finalized**: for a query `t` from the heal point
on, anchors proposed after `t`, whose heights grow, and the first anchor is on the finalized
chain of every reader that is ready at the deadline. -/
theorem finalWindow_read (hcf : CommitteeHalfFit K) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) (h : LocalClaimSuppliers M L K Led D R) (idx : K.Idx) (gst : Time)
    (hH : HealthyFacts M K gst)
    (hled : Led idx gst) {t : Time} (ht : (Sys F V).heal K .final idx gst ⟨E, rho⟩ ≤ t)
    (htD : t + (K.params.latency .final idx : Time) * E.ΔAC ≤ rho.horizon)
    (hex : ∃ v, rho.point.Ready ((Sys F V).cDur K ⟨E, rho⟩) v
      (t + (K.params.latency .final idx : Time) * E.ΔAC)) :
    ∃ W : FinalProductionWindow M L.catchUp L.hold t
        (t + (K.params.latency .final idx : Time) * E.ΔAC),
      (W.block 0).root ≠ P.genesisRoot ∧
      rho.point.Ready ((Sys F V).cDur K ⟨E, rho⟩) (M.validator (W.block 0).proposer)
        (M.trace.time (W.cut 0)) ∧
      FinalHeightSupply M L.catchUp L.hold t
        (t + (K.params.latency .final idx : Time) * E.ΔAC) W ∧
      ∀ w, rho.point.Ready ((Sys F V).cDur K ⟨E, rho⟩) w
          (t + (K.params.latency .final idx : Time) * E.ΔAC) →
        Anc (M.trace.HonestBlocksAt M.honest) (W.block 0)
          (M.trace.finalizedAt (M.validator.symm w)
            (M.cut ((chainTrace rho).endCut
              (t + (K.params.latency .final idx : Time) * E.ΔAC)))) := by
  obtain ⟨W, hroot, hready0, hacc, hanc, hheights⟩ :=
    h.finalWindow hv hc idx gst t hH hled ht htD hex
  refine ⟨W, hroot, hready0, ⟨hacc, hanc, hheights⟩, fun w hwr => ?_⟩
  have hP := h.deadlinePremises hv hc idx gst t hH ht htD hex
  have hcu := h.deadlines.catchUp
  have hc0 : 0 ≤ (Sys F V).cDur K ⟨E, rho⟩ := by linarith [L.durations.2.1]
  have hD0 : 0 ≤ t + (K.params.latency .final idx : Time) * E.ΔAC := by
    have h0 : 0 ≤ (Sys F V).heal K .final idx gst ⟨E, rho⟩ :=
      (le_max_right gst 0).trans (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) E.ΔAC_pos.le))
    exact (h0.trans ht).trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) E.ΔAC_pos.le))
  obtain ⟨-, -, hp, hbd⟩ := h.storedRead.end_read hv _ hc0 w _ hD0 htD hwr
  exact h.finalReads.cache _ gst t _ W hcf (h.run.run hv) hP ⟨hacc, hanc, hheights⟩ _ _ _ le_rfl
    ⟨hp.1, fun u hu hut => hp.2 u ((max_le_max le_rfl (by linarith)).trans hu) hut⟩ hbd
    (certsAgree_truncH_iff.1 hP.quorum.agree)

/-- **Honest proposals after the heal point are on one chain**, except in the last six delays. -/
theorem healedFrom_heal (hcf : CommitteeHalfFit K) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) (h : LocalClaimSuppliers M L K Led D R) {cap : Capability}
    (hcap : cap = .available ∨ cap = .stable) (idx : K.Idx) (gst : Time) (hH : HealthyFacts M K gst)
    (hprog : (Sys F V).prog (shapeProgress F V) K cap idx ((Sys F V).ready K gst ⟨E, rho⟩)
      ((Sys F V).heal K cap idx gst ⟨E, rho⟩) ⟨E, rho⟩)
    (hb : (Sys F V).heal K cap idx gst ⟨E, rho⟩ ≤ rho.horizon) {s : Nat}
    (hs : (Sys F V).heal K cap idx gst ⟨E, rho⟩ ≤ P.slotTime s) :
    HealedFrom M.trace M.honest M.proposer s rho.horizon := by
  obtain ⟨a, ha, hab, hbudget, -, hdrain, -⟩ := h.resetBudget hv hc cap idx gst hcap hH hprog hb
  have hle : P.slotOf a + L.healing.drain ≤ s :=
    P.slotTime_strictMono.le_iff_le.1 (by linarith [L.durations.2.2.1])
  intro s₁ s₂ z z' k k' X X' h1
  exact L.healing.heal_after_reset hcf (h.run.run hv)
    (h.preparation hv hc cap idx gst hcap hH hprog hb) ha hab hbudget s₁ s₂ z z' k k' X X'
    (hle.trans h1)

/-- Healthy liveness. A hash collision is the claim's excuse. For a
query `t` from the heal point with a ready reader at the deadline `D = t + latency·ΔAC`, the
proposal witness is released after `t` by a proposer ready then, as an honest engine proposal
(`ProposalProgressTransport.proposal`). Every reader ready at `D` reads, at the end cut of `D`
(`StoredReadTransport.end_read`), a chain whose tip has the proposal as an honest ancestor:
- nonfinal outputs: `ProposalWitnessRefinement.healthy` selects the proposal, and
  `HealthyReadPoint.proposal` (L7) includes it in the confirmed read, with the premises
  (`PreparationPremisesSupply`) and the reset and its opening (`ResetHealBudgetSupply`) on
  `[ready, heal]`;
- the final output: `FinalWindowSupply` selects the window of honest anchors, and
  `FinalReadTransport` includes its first anchor in the finalized read, with the deadline
  premises (`DeadlinePremisesSupply`).
The ancestor is held in the reader's store (`mem_of_honest_anc_at_from`), so its header is in
the read (`ReadRepresentation.tip_in_chain` and `ancestor_prefix`). -/
theorem healthyLivenessReduction (hcf : CommitteeHalfFit K) (hv : rho.ExecutionValid)
    (h : LocalClaimSuppliers M L K Led D R) (cap : Capability) (g : O.Id)
    (hg : O.output cap = some g) (idx : K.Idx) (gst : Time) (hH : HealthyFacts M K gst)
    (hled : cap = .final → Led idx gst)
    (hprog : cap = .available ∨ cap = .stable → (Sys F V).prog (shapeProgress F V) K cap idx
      ((Sys F V).ready K gst ⟨E, rho⟩) rho.horizon ⟨E, rho⟩) :
    ProposalLiveReady rho ((Sys F V).cDur K ⟨E, rho⟩) g ((Sys F V).heal K cap idx gst ⟨E, rho⟩)
      (K.params.latency cap idx) ∨ rho.HashCollision := by
  by_cases hc : rho.HashCollision
  · exact Or.inr hc
  refine Or.inl ?_
  have hrun := h.run.run hv
  set heal := (Sys F V).heal K cap idx gst ⟨E, rho⟩
  set c := (Sys F V).cDur K ⟨E, rho⟩
  have hΔ : 0 < E.ΔAC := by rw [← M.delta_eq]; exact P.hΔ
  have hcu0 := L.durations.2.1
  have hm0 := L.durations.2.2.1
  have hcu := h.deadlines.catchUp
  have hc0 : 0 ≤ c := by linarith
  have hheal0 : 0 ≤ heal := by
    change 0 ≤ max gst 0 + (K.params.heal cap idx : Time) * E.ΔAC
    have := le_max_right gst 0
    positivity
  have hmono : ∀ {y i u}, ReadyReadPoint M.trace M.honest rho.horizon c y i u →
      ReadyReadPoint M.trace M.honest rho.horizon L.catchUp y i u :=
    fun hr => ⟨hr.1, fun w hw hwt => hr.2 w ((max_le_max le_rfl (by linarith)).trans hw) hwt⟩
  intro t ht htD hex
  set D := t + (K.params.latency cap idx : Time) * E.ΔAC
  have ht0 : 0 ≤ t := hheal0.trans ht
  have hD0 : 0 ≤ D := by positivity
  have htD' : t ≤ D := le_add_of_nonneg_right (by positivity)
  by_cases hfin : cap = .final
  · subst hfin
    obtain ⟨W, hroot, hready0, -, hread⟩ :=
      finalWindow_read hcf hv hc h idx gst hH (hled rfl) ht htD hex
    have hy0 := (W.ready 0 W.timely.first).1
    refine ⟨M.trace.time (W.cut 0), M.keyIndex (W.block 0).proposer, M.header (W.block 0),
      W.fresh, by rw [M.key_eq]; exact hready0,
      h.progress.proposal _ _ (W.proposals 0 W.timely.first) hy0, fun w hwr => ?_⟩
    have hi : (chainTrace rho).endCut D ≤ rho.events.length := Nat.findGreatest_le _
    have hh := honest_endCut hD0 hwr
    have hF := hread w hwr
    have hFt : (M.trace.state (M.validator.symm w)
        (M.cut ((chainTrace rho).endCut D))).fg.F ∈ (M.trace.state (M.validator.symm w)
        (M.cut ((chainTrace rho).endCut D))).fg.tree :=
      (Store.cache_invariants _ _ _ _ (h.honestReads.reachable hv w _ hi hh)).1
    change M.header (W.block 0) ∈ (chainTrace rho).read g w ((chainTrace rho).endCut D)
    change M.header (W.block 0) ∈
      (F (Model.pubOf E)).out g (rho.stateBefore ((chainTrace rho).endCut D) w).st.1
    rw [M.output_eq g w _ hi, M.state_eq w _ hi hh, h.reads.finalized_tip g hg]
    exact header_mem h.toSleepyClaimSuppliers hv hc hi hh hFt hF hroot
  have hcap : cap = .available ∨ cap = .stable := by
    cases cap
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hfin
  have hheal : heal ≤ rho.horizon := ht.trans (htD'.trans htD)
  replace hprog := hprog hcap
  have hprog' := (shapeProgress F V).mono le_rfl hheal hprog
  have hP := h.preparation hv hc _ idx gst hcap hH hprog' hheal
  obtain ⟨a, ha, hab, hbudget, -, hdrain, s₁, -, -, -, -, hgs₁, -, hms₁, -⟩ :=
    h.resetBudget hv hc _ idx gst hcap hH hprog' hheal
  obtain ⟨X, k, htk, hXr, hkm, hroot, hk0, hkh, hkr⟩ :=
    h.proposalWitness.healthy hv hc _ idx gst t hcap hprog ht htD hex
  have hgtip : ∀ st u, M.tip g st u = A.confirmed st.ac (Node.frame st) u := by
    rcases hcap with rfl | rfl
    · exact M.available_tip g hg
    · exact h.reads.confirmed_tip g hg
  have hslot : M.trace.time k = P.slotTime X.slot := hXr.1.2.2
  have hdX : P.slotOf a + L.healing.drain ≤ X.slot := by
    by_contra hlt
    have := P.slotTime_strictMono.monotone (not_le.1 hlt).le
    linarith
  refine ⟨M.trace.time k, M.keyIndex X.proposer, M.header X, htk,
    by rw [M.key_eq]; exact hkr, h.progress.proposal _ _ hXr.1 hXr.2.1.1, fun w hwr => ?_⟩
  obtain ⟨-, hlt, hp, hbd⟩ := h.storedRead.end_read hv c hc0 w D hD0 htD hwr
  have hanc := h.healthyRead.proposal _ _ _ _ _ _ _ _ _ _ heal hcf hrun hP ha hab hbudget
    (h.deadlines.healthy_start _ idx gst hcap) X k _ _ D hXr hdX
    (by change AC.gbar gst + 4 * P.Δ ≤ P.slotTime s₁ at hgs₁; linarith) hk0
    (by linarith [hkh, L.durations.2.2.2.2]) hkh (by linarith)
    (by linarith [h.deadlines.latency_le_margin]) (hmono hp) hbd hlt
  have hCt := h.localRead.held _ _ _ _ _ hrun _ _ _ _ hp.1
  rw [end_read_output_eq h.storedRead hv hgtip hc0 hD0 htD hwr]
  exact header_mem h.toSleepyClaimSuppliers hv hc (Nat.findGreatest_le _) (honest_endCut hD0 hwr)
    hCt hanc hroot

end HealthyLivenessProof

section SleepyReductions

private theorem sleepy_windows {M : RunMap rho payload} {K : Contract ProgressReq}
    {fgHold : Time} {C : ACCorrectLocal A M.signer fgHold} (hw : SleepyWindowSupply M K C)
    (hf : OutageRecoveryBinding M K C) (hv : rho.ExecutionValid)
    (hs : (Sys F V).Sleepy (shapeProgress F V).toExternal K ⟨E, rho⟩) :
    ∃ p, RunPointBinding M.trace M.honest p ∧
      SleepyLayer1.CommitteeWindow C p M.committee rho.horizon := by
  obtain ⟨p, hp, hb, h0, h1, hcl, hw⟩ := hw
  have hc : C.catchUp ≤ (Sys F V).cDur K ⟨E, rho⟩ :=
    (le_add_of_nonneg_right zero_le_one).trans hf.catchUp
  exact ⟨p, hp,
    SleepyLayer1.committee_transport M C p rho.horizon _ _ hb.ge hc rfl h0 h1 (hw hv hs)⟩

/-- Bounded explicit-read sleepy safety, preserving the original collision excuse. -/
theorem sleepy_safety_reduction (hv : rho.ExecutionValid) (h : SleepyClaimSuppliers M L K D R)
    (cap : Capability) (g : O.Id) (hcap : cap = .available ∨ cap = .stable)
    (hg : O.output cap = some g)
    (hs : (Sys F V).Sleepy (shapeProgress F V).toExternal K ⟨E, rho⟩)
    (hfail : FaultyFail M.trace M.honest rho.horizon) :
    (chainTrace rho).ReadySafe ((Sys F V).cDur K ⟨E, rho⟩) g 0 ∨ rho.HashCollision := by
  by_cases hcollision : rho.HashCollision
  · exact Or.inr hcollision
  left
  have hrun := h.run.run hv
  have hnc := h.run.no_collision hv hcollision
  obtain ⟨p, hp, hK⟩ := sleepy_windows h.sleepyWindows h.recovery hv hs
  have hsafe := h.sleepyRead E.ΔAC rho.horizon p le_rfl hrun hnc hp
    (h.regime.sleepy hv hcollision hs) hK hfail
  have htip : ∀ st t, M.tip g st t = A.confirmed st.ac (Node.frame st) t := by
    rcases hcap with rfl | rfl
    · exact M.available_tip g hg
    · exact h.reads.confirmed_tip g hg
  have ready {v i} (hi : i ≤ rho.events.length)
      (hr : rho.point.Ready ((Sys F V).cDur K ⟨E, rho⟩) v (rho.cutTime i)) :
      ReadyReadPoint M.trace M.honest rho.horizon L.catchUp
        (M.validator.symm v) (R.cut v i)
        (R.now v i) ∧
      ReadBoundary M.trace (M.validator.symm v) (R.cut v i) ∧
      rho.cutTime i - 1 ≤ R.now v i := by
    apply h.storedRead.ready_point hv L.catchUp L.durations.2.1 v i hi
    refine ⟨hr.1, fun u hu hut => hr.2 u ?_ hut⟩
    apply le_trans (max_le_max_left 0 ?_) hu
    have hc := h.recovery.catchUp
    change L.catchUp + 1 ≤ (Sys F V).cDur K ⟨E, rho⟩ at hc
    linarith
  have chainPrefix {u v i j} (hi : i ≤ rho.events.length) (hj : j ≤ rho.events.length)
      (hu : rho.point.Ready ((Sys F V).cDur K ⟨E, rho⟩) u (rho.cutTime i))
      (hv' : rho.point.Ready ((Sys F V).cDur K ⟨E, rho⟩) v (rho.cutTime j))
      (ha : Anc (M.trace.HonestBlocksAt M.honest)
        (R.tip u i) (R.tip v j)) :
      (chainTrace rho).read g u i <+: (chainTrace rho).read g v j := by
    obtain ⟨hui, hub, _⟩ := ready hi hu
    obtain ⟨hvj, hvb, _⟩ := ready hj hv'
    have heldU := h.localRead.held _ _ _ _ _ hrun _ _ _ _ hui.1
    have heldV := h.localRead.held _ _ _ _ _ hrun _ _ _ _ hvj.1
    rw [← h.storedRead.source_tip] at heldU heldV
    rw [h.storedRead.source_state hv u i hi] at heldU
    rw [h.storedRead.source_state hv v j hj] at heldV
    rw [stored_output_eq h.storedRead hv htip hi hu.1,
      stored_output_eq h.storedRead hv htip hj hv'.1,
      h.storedRead.source_state hv u i hi, h.storedRead.source_state hv v j hj]
    exact held_prefix h hv hcollision hi hj hu.1 hv'.1 heldU heldV ha
  constructor
  · intro u v i j hi hj hu hv'
    obtain ⟨hui, hub, _⟩ := ready hi.1 hu
    obtain ⟨hvj, hvb, _⟩ := ready hj.1 hv'
    have ha := hsafe.1 _ _ _ _ _ _ hui hvj hub hvb
    rw [← h.storedRead.source_tip, ← h.storedRead.source_tip] at ha
    exact ha.elim (fun h => Or.inl (chainPrefix hi.1 hj.1 hu hv' h))
      (fun h => Or.inr (chainPrefix hj.1 hi.1 hv' hu h))
  · intro v i j hi hij hj hvi hvj
    obtain ⟨hri, hbi, _⟩ := ready hi.1 hvi
    obtain ⟨hrj, hbj, _⟩ := ready hj.1 hvj
    have ha := hsafe.2 _ _ _ _ _ hri hrj hbi hbj
      (h.storedRead.cut_mono v hij) (h.storedRead.now_mono hv v hij)
    rw [← h.storedRead.source_tip, ← h.storedRead.source_tip] at ha
    exact chainPrefix hi.1 hj.1 hvi hvj ha

/-- Reader-conditional proposal liveness from the jointly admissible witness. -/
theorem sleepy_liveness_reduction (hv : rho.ExecutionValid) (h : SleepyClaimSuppliers M L K D R)
    (cap : Capability) (g : O.Id) (hcap : cap = .available ∨ cap = .stable)
    (hg : O.output cap = some g) (idx : K.Idx)
    (hs : (Sys F V).Sleepy (shapeProgress F V).toExternal K ⟨E, rho⟩)
    (hfail : FaultyFail M.trace M.honest rho.horizon)
    (hprog : (Sys F V).prog (shapeProgress F V) K cap idx 0 rho.horizon ⟨E, rho⟩) :
    ProposalLiveReady rho ((Sys F V).cDur K ⟨E, rho⟩) g 0 (K.params.latency cap idx) ∨
      rho.HashCollision := by
  by_cases hcollision : rho.HashCollision
  · exact Or.inr hcollision
  left
  have hrun := h.run.run hv
  have hnc := h.run.no_collision hv hcollision
  obtain ⟨p, hp, hK⟩ := sleepy_windows h.sleepyWindows h.recovery hv hs
  have htip : ∀ st t, M.tip g st t = A.confirmed st.ac (Node.frame st) t := by
    rcases hcap with rfl | rfl
    · exact M.available_tip g hg
    · exact h.reads.confirmed_tip g hg
  intro t ht hb hr
  obtain ⟨X, k, htk, hP, hmargin, hnonroot, hk, hhold, hready⟩ :=
    h.sleepyWitness hv hcollision cap idx t hcap hprog ht hb hr
  refine ⟨M.trace.time k, M.keyIndex X.proposer, M.header X, htk, ?_,
    h.progress.proposal X k hP.1 hP.2.1.1, ?_⟩
  · rw [M.key_eq]
    exact hready
  · intro v hvready
    let d := t + (K.params.latency cap idx : Time) * E.ΔAC
    have hd : 0 ≤ d := ht.trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (by have := E.ΔAC_pos; linarith)))
    have hvlocal : rho.point.Ready L.catchUp v d := by
      refine ⟨hvready.1, fun u hu hut => hvready.2 u ?_ hut⟩
      apply le_trans (max_le_max_left 0 ?_) hu
      have hc := h.recovery.catchUp
      change L.catchUp + 1 ≤ (Sys F V).cDur K ⟨E, rho⟩ at hc
      linarith
    obtain ⟨_, hstrict, hreader, hboundary⟩ :=
      h.storedRead.end_read hv L.catchUp L.durations.2.1 v d hd hb hvlocal
    have hkb : M.trace.time k ≤ rho.horizon :=
      (le_add_of_nonneg_right L.durations.2.2.2.2).trans hhold
    have hanc := h.sleepyProposal E.ΔAC rho.horizon p le_rfl hrun hnc hp
      (h.regime.sleepy hv hcollision hs) hK hfail X k _ _ d
      hP hk hhold hkb hmargin hreader hboundary hstrict
    have hheld := h.localRead.held _ _ _ _ _ hrun _ _ _ _ hreader.1
    rw [end_read_output_eq h.storedRead hv htip L.durations.2.1 hd hb hvlocal]
    exact header_mem h hv hcollision (Nat.findGreatest_le _) (honest_endCut hd hvready) hheld hanc
      hnonroot

end SleepyReductions

section Capstone

/-- **The obligations of a fixed validator set**, from the suppliers of every valid run. Without
validators every claim is vacuous (`shapeClaimsAt_of_isEmpty`). -/
theorem meetsObligations_of_local (F : ChainShapeFamily O Info) (K : Contract ProgressReq)
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Model.Run (compiled F) E),
      1 ≤ Fintype.card V → rho.ExecutionValid →
        ∃ (P : Params) (A : NodeAC P) (payload : A.Blk → Set Nat) (M : RunMap rho payload)
          (fgHold : Time) (L : ACCorrectLocal A M.signer fgHold) (D : OutagePolicy M)
          (R : StoredReadContext M) (Led : K.Idx → Time → Prop),
          LocalClaimSuppliers M L K Led D R ∧ FixedSetSuppliers M L K ∧
          ∀ idx gst, (Sys F V).prog (shapeProgress F V) K .final idx
            ((Sys F V).ready K gst ⟨E, rho⟩) rho.horizon ⟨E, rho⟩ → Led idx gst)
    (admissible : K.params.Admissible) (serves : O.Serves) (fits : ProgressFits K F)
    (tolerant : ProgressTolerant O K) (guardIdle : GuardIdleAlways F)
    (hcf : CommitteeHalfFit K) : ShapeObligations F K := by
  refine ⟨fun V _ _ => ?_, admissible, serves, fits, tolerant, guardIdle⟩
  by_cases hn : 1 ≤ Fintype.card V
  swap
  · exact shapeClaimsAt_of_isEmpty F K V
      (Fintype.card_eq_zero_iff.mp (Nat.lt_one_iff.mp (Nat.lt_of_not_le hn)))
  refine
    { outputValid := fun ⟨E, rho⟩ hv _ g _ => ?_
      nested := fun c₁ c₂ g₁ g₂ hc h₁ h₂ ⟨E, rho⟩ hv => ?_
      finalMonotone := fun g hg ⟨E, rho⟩ hv => ?_
      finalAccountable := fun g hg ⟨E, rho⟩ hv _ => ?_
      healthyLive := fun cap g hg idx gst ⟨E, rho⟩ hv hs => ?_
      sleepySafe := fun cap g hcap hg ⟨E, rho⟩ hv hs => ?_
      sleepyLive := fun cap g hcap hg idx ⟨E, rho⟩ hv hs => ?_
      healedSafe := fun cap g hcap hg idx gst ⟨E, rho⟩ hv hs => ?_
      persists := fun g hg T b₀ b₁ ⟨E, rho⟩ hv hs => ?_ }
  all_goals obtain ⟨P, A, payload, M, fgHold, L, D, R, Led, hL, hK, hled⟩ := h V E rho hn hv
  · exact (outputValidityEdge_iff _).1 hL.outputValidity hL.reads hL.honestReads hv g
  · exact nestedChainEdge hL.chains hL.honestChains hv c₁ c₂ g₁ g₂ hc h₁ h₂
  · exact finalMonotoneChainEdge hL.chains hL.honestChains hv g hg
  · exact finalAccountabilityReduction hv hL hK.accountability hK.accountableFraction g hg
  · exact healthyLivenessReduction hcf hv hL cap g hg idx gst (hK.healthy gst hs.1)
      (by rintro rfl; exact hled idx gst hs.2) fun _ => hs.2
  · exact sleepy_safety_reduction hv hL.toSleepyClaimSuppliers cap g hcap hg hs (hK.sleepy hv hs)
  · exact sleepy_liveness_reduction hv hL.toSleepyClaimSuppliers cap g hcap hg idx hs.1
      (hK.sleepy hv hs.1) hs.2
  · exact healedSafetyReduction hcf hv hL cap g hcap hg idx gst (hK.healthy gst hs.1) hs.2
  · exact persistenceReduction hv hL.toSleepyClaimSuppliers g hg T b₀ b₁ hs
      (hK.outage hv T b₀ b₁ hs)

end Capstone

end Consensus.Goldilocks.Generic

end
