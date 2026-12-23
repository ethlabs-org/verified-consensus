module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.GrowingPremises
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ProposalCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Healing.Proposal

public section

/-! # The first proposal after an optimistic write, under growing faults

The writer is honest at its write and the proposer at its proposal call, independently. The
writer's pool and counted voters are read on the prefix through the write; the proposer's view,
equivocators and locks on the prefix through the proposal, over the validators honest there,
which is where the fault count is charged. -/

namespace Consensus.Goldilocks.AC.Growing

variable {FGP : Type} {sp : ACParams}
  {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {proposer : Nat → Fin sp.n}

/-- **The first proposal after an optimistic write**: with every counted vote of the write held at
the proposal, `B ⪯ D` in the frame, and the high locks compatible, `B` is an ancestor of the duty
head of an honest proposal of the next slot. The counted voters and the proposer's pool are
members of the slot-`σ` committee (P), fewer than half of whose members are faulty at the
proposal. -/
theorem optimistic_first_proposal_stored_at {ini : Fin sp.n → ACState sp.n}
    (hrun : ACRun proposer tr H U ini) (K : CommitteeDict sp.n) (hPK : CommitteePAt K tr H)
    (hsize : ∀ s, (K.committee s).ncard = sp.committeeSize)
    {X : Fin sp.n} {i₀ σ : Nat} (hX : X ∈ H (tr.time i₀)) {D : Blk sp.n FGP}
    {CV : Set (Vote sp.n)} (hopt : OptimisticLockAt tr X i₀ σ D CV) {B : Blk sp.n FGP}
    (hBD : Anc U B D) {x : Fin sp.n} {i : Nat} (hx : x ∈ H (tr.time i))
    (hf : 2 * (K.committee σ ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt x i ℓ)
    (hslot : sp.slot (tr.time i) = σ + 1) {d : DutyHead sp.n FGP (Payload sp.n)}
    {pay : Payload sp.n}
    (hprop : (acProposal sp (tr.state x i) ℓ.frame (tr.time i)).2 = some (d, pay))
    (hV : B ∈ ℓ.frame.tree ∧
      (B ∈ ℓ.frame.viableTree ℓ.frame.tree ∨ ℓ.frame.Anc B ℓ.frame.F))
    (hP : ∀ v ∈ CV, HeldAtProposal (tr.state x i) ℓ.frame σ v)
    (hhigh : HighLocksCompatible U (tr.state x i) (tr.time i) σ B) :
    Anc U B d.head :=
  ProposalSources.optimistic_first_proposal_anc_at hrun hPK (hsize σ) hf hX hopt hBD hx hc hslot
    hprop hV hP hhigh

end Consensus.Goldilocks.AC.Growing

end
