module
public import ConsensusLeanLayers.Framed.Backed
public import ConsensusLeanLayers.Slots.TodayRunQuorum
public import ConsensusLeanLayers.Slots.TodayRunSigns
import ConsensusLeanLayers.Check.Highest
import ConsensusLeanLayers.Check.TodayCallsRun
import ConsensusLeanLayers.Check.TodayCallsSign
import ConsensusLeanLayers.Check.TodayCallsStep
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunBacked
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunGood
import ConsensusLeanLayers.Slots.TodayRunHeads
import ConsensusLeanLayers.Slots.TodayRunKnown
import ConsensusLeanLayers.Slots.TodayRunLeaders
import ConsensusLeanLayers.Slots.TodayRunHealthySlots
import ConsensusLeanLayers.Slots.TodayRunSeen
import ConsensusLeanLayers.Slots.TodayRunSettling
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.ProposalHeight
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLeanLayers.Slots.TodayRunCatchUp

public section

/-! # What the renewal in time asks of a node that signs or proposes

`Settling.recent` and `Settling.lifts` for the run of nodes of today's engine, on any network, and
`Settling.reached` and `Settling.led` for a healthy one.

None of them uses today's argument that a run is renewed. They do use facts about single steps from
`Goldilocks/Lemmas/Healing`: `Cut/Run`, `Projection/Run`, `Projection/Inclusion`, `AC/Setting`. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain Finality

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool} [Ordered S rho hn] {c W η : Time}

/-- **A validator signs for a block on which it holds a lock then**, or did up to 2 delays before, or for one at or below its root. -/
theorem recent (hc : Faithful S rho on) (hW : 4 * E.ΔAC ≤ W) (hf : (run S rho hn c W η on).Follows) (G D : Nat) {t : Nat} {u : V} {X : Name S rho hn} (h : (gadget S rho hn c W η G D on).source u t = some X) :
    (∃ t', t' ≤ t ∧ t ≤ t' + 2 ∧ (locksOf on (run S rho hn c W η on)).holds u t' X) ∨ X ≤ ((run S rho hn c W η on).knows u (t + 1)).root := by
  obtain ⟨C, k, ⟨ℓ, hL, hC⟩, rfl⟩ := (source_iff hc).1 h
  obtain ⟨i, hi, e, hK, hS⟩ := knows_at (c := c) (W := W) (η := η) (G := G) (D := D) hc hL
  rw [e] at hK
  rcases source_held hc hL.call hL.time hK hS hC with ⟨L, hLm, hCL⟩ | hR
  · obtain ⟨t', h1, h2, h3⟩ := holds_sign hc hW hf hi hLm
    exact .inl ⟨t', h1, h2, holds_below hCL h3⟩
  · exact .inr (hR.le.trans (TodayCalls.own_known hf hi).2.2)

/-- **A leader's block is above the height that the leader knows as justified** (`Settling.lifts`), if it is on a block where a head may stop (`Framed.leader_stops`). The leader has the votes that justified the pair, and its block carries those that are not on the chain yet. -/
theorem lifts {till : Time} (hc : Faithful S rho on) (hC : Counted S rho hn till) (hf : (run S rho hn c W η on).Follows) {s : Nat} {p : V} {Q : Proposal V (Name S rho hn)} (hQ : (p, Q) ∈ (run S rho hn c W η on).leaders (s + 1))
    (stop : Q.parent ∈ (((run S rho hn c W η on).knows p (4 * (s + 1))).limits (text S rho hn).record).stop) {h : Nat} {J : Name S rho hn} (hJ : ((run S rho hn c W η on).knows p (4 * (s + 1))).justified = some (h, J)) :
    h < (text S rho hn).record.height Q.block := by
  obtain ⟨B, k, hBh, rfl, hb, -, hacc, hpos, ht⟩ := own_block hc hf hQ
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid
  have mono := fun {i j : Nat} (h : i ≤ j) => simTraceAt_time_mono S rho hn hc.valid h
  have hy := simTraceAt_call_honest S rho hn hc.valid hacc
  obtain ⟨j, ℓ, d, pay, x, rfl, ht1, hℓ, hcall, hd, hmk, hfg⟩ := own_built hc hacc hpos ht
  have hy1 := simTraceAt_call_honest S rho hn hc.valid hℓ
  -- the leader knows what is in its store when it proposes
  have A := (readsAgree (startAgrees S rho hn) (callsAgree S rho hn)).proposing c W η hc p (4 * s + 4) (j + 1) ℓ hℓ hcall ht1
  have hs := sees_at hc ⟨_, hℓ⟩ A.known
  have e : (run S rho hn c W η on).at p (4 * s + 4) = (run S rho hn c W η on).state p (4 * s + 4) := TodayCalls.at_id (by omega)
  change _ ∈ (((run S rho hn c W η on).at p (4 * s + 4)).known.limits _).stop at stop
  change ((run S rho hn c W η on).at p (4 * s + 4)).known.justified = _ at hJ
  rw [e] at stop hJ
  obtain ⟨D, ⟨hD, -, hv⟩, eD⟩ := (stop_iff hc (h0 _) (fun i hi => mono (Nat.le_of_lt hi)) hy1 A.known _).1 stop
  have same : ((simTraceAt S rho hn).state (rho.ownKey p) (j + 2)).fg = ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1)).fg := by
    have h := (simTraceAt_cutLaw S rho hn hc.valid _ _ _ hℓ).2.2.1
    rwa [← Trace.state_succ_of_call _ hℓ] at h
  have g := isStore hc (h0 (j + 1)) (fun i hi => mono (Nat.le_of_lt hi)) hy1
  -- its block is on this head, with the votes of this store
  have hp : B.parent = some d.head.root := by rw [hmk]; rfl
  have hm : d.head ∈ ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1)).fg.tree := by
    rw [(AC.acProposal_data hd).1]
    exact (AC.getHead_mem hs.ok (fun _ h => h.1) _ _ _ _).1
  rw [(proposal_eq hc hBh).2.2, hp] at eD
  obtain rfl : D = d.head := (coherent hc).1 (g.sub hD) (g.sub hm) eD
  have hl := (simTraceAt_cutLaw S rho hn hc.valid _ _ _ hacc).2.1
  rw [← Trace.state_succ_of_call _ hacc, same] at hl
  obtain ⟨_, hp', hσ⟩ := ProtocolBlocks.onBlock_σ hl
  obtain rfl := Option.some.inj (hp.symm.trans hp')
  have hatts : B.fgView.atts = ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1)).fg.proposalAttestations d.head := by
    rw [← same, hfg]
    exact congrArg (·.fgView.atts) hmk
  have hlt := ProtocolBlocks.hj_lt_of_isViable g.reachable hD hv (same_entry hc hC (h0 (j + 1)) (fun i hi => mono (Nat.le_of_lt hi)) hy1 hD) (fun a ha => hatts.symm ▸ ha) hσ
  rw [A.known.justified] at hJ
  split at hJ
  swap
  · cases hJ
  cases hJ
  have hBt : B ∈ ((simTraceAt S rho hn).state (rho.ownKey p) (j + 2 + 1)).fg.tree := by
    rw [(Store.tree_grows _ _ _ _ g.reachable).1 B _ hl]
    exact .inl rfl
  rw [hb]
  change _ < (chain S rho hn ⟨B.root⟩).h
  rwa [chain_eq hc (h0 (j + 2)) (fun i hi => mono (Nat.lt_succ_iff.1 hi)) hy hBt]

section Healthy
variable {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst till : Time} {s₀ g : Nat} (hc : Faithful S rho on) (h : ServiceRun S rho A X gst s₀ W till) (hg : s₀ ≤ g)
include hc h hg

/-- **What anybody had when a healthy stretch began, all have by the next slot**, unless their root is against it. It does not matter if the first node turned faulty since: it passed on what it took when it took it. -/
theorem passed (hW : 4 * E.ΔAC ≤ W) (hgz : time E (4 * g + 6) ≤ till) (v : V) : ∀ b ∈ (healthyRun S rho hn A W on).paper.has v (4 * g + 2), ∀ u ∈ (healthyRun S rho hn A W on).paper.up (g + 1) 2,
    ((healthyRun S rho hn A W on).knows u (4 * (g + 1) + 2)).root ≤ b → b ∈ (healthyRun S rho hn A W on).paper.has u (4 * (g + 1) + 2) := by
  intro b hb u hu hr
  have hu := hu.resolve_right fun h => absurd h.1 (by decide)
  have hz : time E (4 * g + 2) ≤ rho.horizon := (time_le (by omega)).trans (hu.1 (4 * (g + 1) + 2) (by omega) le_rfl).2.2
  exact block_reaches (d := 5) _ W 0 hc hz (worldGood hn hc hW h hg hz).1 (by omega) le_rfl (by omega) hb (.inl (counted hc h g hg le_rfl hgz u hu)) nofun hr

/-- **`Settling.reached`**: `H` is the greatest height that anybody had when the stretch began. -/
theorem reached (hW : 4 * E.ΔAC ≤ W) (hgz : time E (4 * g + 6) ≤ till) {L enough enough'} {honest : Set V} (hf : (text S rho hn).record.Rules enough') (few : (text S rho hn).record.Binds)
    (ht : Framed.Tied (text S rho hn).record (text S rho hn).justified (healthyRun S rho hn A W on).knows L (healthyRun S rho hn A W on).paper honest enough) :
    ∃ H, (∀ v, ∀ b ∈ (healthyRun S rho hn A W on).paper.has v (4 * g + 2), (text S rho hn).record.height b ≤ H) ∧
      ∀ u ∈ (healthyRun S rho hn A W on).paper.up (g + 1) 2, ∃ b ∈ (healthyRun S rho hn A W on).paper.has u (4 * (g + 1) + 2), H ≤ (text S rho hn).record.height b :=
  have : Nonempty V := Fintype.card_pos_iff.1 hn
  Framed.highest_passed hf few ht (passed hc h hg hW hgz)

omit hg in
/-- **`Settling.led`**: every `X` slots in a row have one with a sole honest leader, as long as the healthy stretch lasts. -/
theorem led (hV : (text S rho hn).Valid (counts S rho hn)) {n : Nat} (hn' : time E (4 * n + 6) ≤ healFrom (healthyAdvert A) rho .available X gst) {s : Nat} (hs : s₀ ≤ s) (hX : s + (X.1 : Nat) ≤ n + 1) :
    ∃ i, s ≤ i ∧ i < s + (X.1 : Nat) ∧ ∃ p Q, (outcomeOf on (healthyRun S rho hn A W on)).onlyLeader i p Q := by
  have hst : gst ≤ time E (4 * s₀) := by
    have h1 : max gst 0 + catchUp rho + 1 ≤ time E (4 * s₀) := h.ready
    have c12 := catchUp_ge (rho := rho)
    push_cast at h1
    linarith [le_max_left gst 0, E.ΔAC_pos]
  obtain ⟨i, p, Q, h1, h2, h3, -⟩ := (brings (X := X.1) (W := W) (η := 0) hc hV h.service.sync hst h.led h.ready (h.reached.trans h.service.within)).next hs ((time_le (by omega)).trans hn')
  exact ⟨i, h1, h2, p, Q, by cases on <;> exact h3⟩

end Healthy

end Consensus.Layers.Slots.TodayRun
end
