module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Attest
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkFacts

public section

/-! # Goldilocks Healing, HR.4: stored fast-lock provenance

`AC.fast_lock_provenance` places every fast lock below the **raw** selection `D` of a fast-lock
write; HR.4's attestations need the **stored** block `O = Φ.viableAncestor D` of that write (`Φ` the
frame of the writing call), since `Q ⪯ D` and `O ⪯ D` do not give `Q ⪯ O`.
`stored_fast_lock_provenance` keeps `O`: it is the fast case of
`AC.lock_selection_candidate_provenance` (`AC/Steps/Provenance`). A fast-lock write is joined
(`joined_of_fastLockAt`): the update's guard, or the optimistic check's guard at a substep that
keeps `restart_time`. -/

namespace Consensus.Goldilocks.Healing

open AC

variable {FGP : Type} {sp : ACParams} {U : Set (Blk sp.n FGP)}
  {H : Set (Fin sp.n)} {tr : GTrace sp FGP}
  {ini : Fin sp.n → ACState sp.n}

/-- **Stored fast-lock provenance.** Every fast lock that an honest node holds before cut `i`
sits below (inside `U`) the stored block `O = Φ.viableAncestor D` of a fast-lock write of its
slot at an earlier cut of the node, `D` the write's selection and `Φ` the frame of its call. -/
theorem stored_fast_lock_provenance (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {x : Fin sp.n} (hx : x ∈ H) (i : Nat) :
    ∀ l ∈ (tr.state x i).locks, l.fast = true →
      ∃ r < i, ∃ CV ℓ D, tr.CallAt x r ℓ ∧ FastLockAt tr x r l.slot D CV ∧
        ∃ L ∈ U, L.root = l.block ∧ Anc U L (ℓ.frame.viableAncestor D) := by
  intro l hl hf
  obtain ⟨r, hr', ℓ, D, hc, -, ⟨-, CV, hfl⟩ | ⟨hf', -⟩, hL⟩ :=
    lock_selection_candidate_provenance hr hini hx i l hl
  · exact ⟨r, hr', CV, ℓ, D, hc, hfl, hL⟩
  · exact absurd (hf.symm.trans hf') (by decide)

/-! ## The joined guard of a write -/

/-- **A fast-lock write is joined**: its call is not a restart, and the state before it is
joined at its time (the update's guard; the optimistic check's guard at a substep that keeps
`restart_time`). -/
theorem joined_of_fastLockAt (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {x : Fin sp.n}
    (hx : x ∈ H) {i s : Nat} {D : Blk sp.n FGP} {CV : Set (Vote sp.n)}
    (h : FastLockAt tr x i s D CV) :
    joined sp (tr.state x i) (tr.time i) ∧
      ∃ ℓ, tr.CallAt x i ℓ ∧ ℓ.call ≠ .restart := by
  rcases h with ⟨ℓ, C, ⟨hc, htick, -, hj⟩, -⟩ | ⟨ℓ, A, ⟨hc, hA⟩, -, hsel, -⟩
  · exact ⟨hj, ℓ, hc, by simp [htick]⟩
  have hjA : joined sp A (tr.time i) := optimisticSelect_joined hsel
  rcases hA with ⟨m, hm, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨e, he, -⟩
  · unfold joined at hjA ⊢
    exact ⟨admitVote_restartTime (sp := sp) _ _ _ ▸ hjA, ℓ, hc, by simp [hm]⟩
  · unfold joined at hjA ⊢
    exact ⟨blockReceipt_restartTime (sp := sp) _ _ _ ▸ hjA, ℓ, hc, by simp [hB]⟩
  · obtain ⟨-, hcall, hj, -⟩ := voteBranchAt_iff.1 (voteBranchAt_of_castAt hr hx ⟨hc, he⟩)
    exact ⟨hj, ℓ, hc, by rcases hcall with ⟨h, -⟩ | ⟨m, h⟩ | ⟨B, h⟩ <;> simp [h]⟩

end Consensus.Goldilocks.Healing

end
