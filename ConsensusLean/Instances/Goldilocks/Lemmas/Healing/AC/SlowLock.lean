module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.DrainProvenance

public section

/-! # Goldilocks Healing: where a node's slow locks come from

Every lock that is not fast and that an honest node holds sits below (inside `U`) the block of a
slow lock of its slot that the node itself wrote at an earlier cut (`SlowLockAt`, the update of
that slot writing the lock block of `update_confirmation` that is not the fast test's block):
the AC's lock functions only move locks back and keep their slot and fast bit (A0.4 (c)), a
restart keeps the locks (A0.7), an optimistic confirmation writes only fast locks, and an update
writes a lock that is not fast only as its slow lock. `fast_lock_provenance` (A1.5) is the fast
case. The slow one is the stored slow-lock provenance `slow_lock_provenance_stored`
(`Healing/DrainProvenance`), weakened from the stored block `Φ.viableAncestor D` to the selection
`D` itself, which the stored block is an ancestor of. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {U : Set (Blk sp.n FGP)}
variable {H : Set (Fin sp.n)} {tr : GTrace sp FGP}

/-- **Slow lock provenance**: every lock that is not fast and that an honest node holds before cut
`i` sits below (inside `U`) the block of a slow lock of its slot that the node wrote at an earlier
cut. -/
theorem slow_lock_provenance
    {ini} (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) (i : Nat) :
    ∀ l ∈ (tr.state y i).locks, l.fast = false →
      ∃ j < i, ∃ B, SlowLockAt tr y j l.slot B ∧
        ∃ L ∈ U, L.root = l.block ∧ Anc U L B := by
  intro l hl hf
  obtain ⟨j, hj, ℓ, D, hc, hsl, L, hL, hLr, hLA⟩ :=
    slow_lock_provenance_stored hr hini hy i l hl hf
  obtain ⟨ℓ', C, hu, hC, hD⟩ := id hsl
  obtain rfl : ℓ = ℓ' := Option.some.inj (hc.2.symm.trans hu.1.2)
  have hΦ := frameIn_of_callAt hr hy hc
  exact ⟨j, hj, D, hsl, L, hL, hLr,
    hLA.trans ((viableAncestor_anc hΦ.1 (deepest_mem hD).1.1.1).2.mono hΦ.2)⟩

end Consensus.Goldilocks.AC

end
