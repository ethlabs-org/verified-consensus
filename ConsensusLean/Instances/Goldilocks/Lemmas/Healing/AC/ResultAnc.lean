module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Nodes

public section

/-! # Goldilocks AC: A1.8 for an ancestor of the result

A1.8 (`result_transfer`) with its hypotheses and conclusion about a block `D ⪯ C` of the result
`C` (a slow lock's block is on its result's path). The counted supporters of `C` support
`D`, and they are a strict majority of the writer's participants. -/

namespace Consensus.Goldilocks.AC

variable (sp : ACParams)

/-- A strict majority result has an earlier honest counted supporter when its
participants number at least twice its faulty participants. -/
theorem result_honest_supporter_of_participants {FGP : Type}
    {H : Set (Fin sp.n)} {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    {proposer : Nat → Fin sp.n} {ini} (hrun : ACRun proposer tr H U ini)
    {x : Fin sp.n} (hx : x ∈ H) {i s : Nat} {B C : Blk sp.n FGP}
    {CV : Set (Vote sp.n)} (hR : ResultAt tr x i s C CV) (hBC : Anc U B C)
    (hparticipants : 2 * (Hᶜ ∩ voters {v | v ∈ (tr.state x i).pool s}).ncard ≤
      (voters {v | v ∈ (tr.state x i).pool s}).ncard) :
    ∃ z ∈ H, ∃ q < i, ∃ e, VoteAt tr z q e ∧ e.msg ∈ CV ∧
      e.msg.slot = s ∧ VoteExtends U e.msg B := by
  have hmaj := result_majority hR
  obtain ⟨z, ⟨v, hv, hvz⟩, hz⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := Hᶜ ∩ voters {v | v ∈ (tr.state x i).pool s}) (t := {w | ∃ v ∈ CV, v.val = w})
    (by omega)
  obtain ⟨ℓ, hupd, _, hCV⟩ := hR
  have hv' := hv
  rw [hCV] at hv'
  obtain ⟨hvp, _, _, R, hRt, hroot, hCR⟩ := hv'
  have hvH : v.val ∈ H := by
    by_contra hvH
    exact hz ⟨hvz ▸ hvH, v, hvp, hvz⟩
  obtain ⟨q, hq, e, he, hmsg⟩ := hrun.honest.pool_vote x hx i s v hvp hvH
  have hslot := state_pool_slot sp hrun.localRun hrun.vstart hx i s v hvp
  refine ⟨v.val, hvH, q, hq, e, he, hmsg.symm ▸ hv, ?_, ?_⟩
  · simpa only [hmsg] using hslot
  · rw [hmsg]
    have hΦU := (frameIn_of_callAt hrun.localRun hx hupd.1).2
    exact ⟨R, hΦU hRt, hroot, hBC.trans (Anc.mono hΦU hCR)⟩

end Consensus.Goldilocks.AC

end
