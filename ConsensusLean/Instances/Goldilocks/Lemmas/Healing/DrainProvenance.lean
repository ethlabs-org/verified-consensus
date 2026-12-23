module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers

public section

/-! # Goldilocks Healing, HS.2: stored slow-lock provenance

Every lock that is not fast and that an honest node holds sits below (inside `U`) the **stored**
block `Φ.viableAncestor D` of a slow lock of its slot that the node itself wrote at an earlier cut
(`D` the slow selection of `SlowLockAt`, `Φ` the frame of the writing call). This is the slow case
of `lock_selection_candidate_provenance` (`AC/Steps/Provenance`), whose fast case is
`stored_fast_lock_provenance` (`Retention/Provenance`). `slow_lock_provenance` (`AC/SlowLock`) is
its corollary for the raw selection `D`. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams}

variable {U : Set (Blk sp.n FGP)}

variable {H : Set (Fin sp.n)} {tr : GTrace sp FGP}

/-- **Stored slow-lock provenance**: every lock that is not fast and that an
honest node holds before cut `i` sits below (inside `U`) the stored block
`ℓ.frame.viableAncestor D` of a slow lock of its slot (selection `D`) that the
node wrote at an earlier cut `j` (call label `ℓ`). -/
theorem slow_lock_provenance_stored
    {ini} (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {x : Fin sp.n} (hx : x ∈ H) (i : Nat) :
    ∀ l ∈ (tr.state x i).locks, l.fast = false →
      ∃ j < i, ∃ ℓ D, tr.CallAt x j ℓ ∧ SlowLockAt tr x j l.slot D ∧
        ∃ L ∈ U, L.root = l.block ∧ Anc U L (ℓ.frame.viableAncestor D) := by
  intro l hl hf
  obtain ⟨j, hj, ℓ, D, hc, -, ⟨hf', -⟩ | ⟨-, hs⟩, hL⟩ :=
    lock_selection_candidate_provenance hr hini hx i l hl
  · exact absurd (hf'.symm.trans hf) (by decide)
  · exact ⟨j, hj, ℓ, D, hc, hs, hL⟩

end Consensus.Goldilocks.AC

end
