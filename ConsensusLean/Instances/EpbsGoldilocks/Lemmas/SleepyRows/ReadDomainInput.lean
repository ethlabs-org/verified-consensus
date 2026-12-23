module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start

/-! # Named inputs: the earlier read stays in the reader's walk domain

`ReadHeadCover` replays the reader's raw head at a later ready cut `k` over the earlier confirmed
read `x = confirmedReadAtCut r y i`. Both routes need `x` in the walk's domain `AC.domain`: at the
read cut `k` (the majority route, `ReadDomainAt`), and at every AC call of the reader from its
selection of the record above `x` to `k` (the lock route, in the form `AC.step_keeps_armed_lock`
takes: the call's erased frame and erased pre-state). Neither is required once the finalized floor
covers `x`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **Named input: the earlier read, from the start on, is in the walk domain at the later ready
cut.** -/
def ReadDomainAt (r : (epbsSystem ep V).Run) (s₀ : Start) : Prop :=
  ∀ y i k, i ≤ k → ReadFrom r s₀ y i → ReadyCut r y k →
    let x := confirmedReadAtCut r y i
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    ¬ RunExtends r x ⟨Φ.F.root, .pending⟩ → AC.domain (Family.params L) L.node.ac Φ Φ.tree x

theorem readDomainAt_iff {r : (epbsSystem ep V).Run} {s₀ : Start} : ReadDomainAt r s₀ ↔
    ∀ y i k, i ≤ k → ReadFrom r s₀ y i → ReadyCut r y k →
      let x := confirmedReadAtCut r y i
      let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      ¬ RunExtends r x ⟨Φ.F.root, .pending⟩ →
        AC.domain (Family.params L) L.node.ac Φ Φ.tree x := Iff.rfl

end Consensus.EpbsGoldilocks

end
