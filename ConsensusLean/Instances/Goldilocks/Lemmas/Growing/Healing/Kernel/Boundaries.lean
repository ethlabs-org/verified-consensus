module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.PreAdvance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.CallLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AnchorPrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FreshLock
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Client
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowLocal
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The growing drain kernel's steps

The finite reset record from a bounded reset and a snapshot (`resetPremisesUpTo_of_reset_at`).
The reset bound is the healing supplier's `Generic.exists_reset_within`; the finite reset lower
bound is proved in `Kernel/ResetSource`. No deadline is lengthened here. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- Step 4 packaging: a bounded reset and a snapshot supply the finite reset record at a
committee `cm` of which fewer than half are faulty. -/
theorem resetPremisesUpTo_of_reset_at
    {cm : Time → Finset (Fin sp.n)}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot (Generic.dictOfTime sp cm)))
    (hnc : Compose.NoCollRun dg tr) {g a b : Time}
    (hsvc : ACResetService tr H g)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hfail : FaultyFail tr H b) (hagree : CertsAgree tr H b)
    (hreset : IsReset tr H g a) (hab : a ≤ b)
    (hsnapshot : ∃ k, FirstCutAfter tr k (cutZ sp.toParams g) ∧ tr.time k ≤ b)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartUpTo tr H (gbar g) b)
    (hH : (H b).Nonempty)
    (hfacts : Compose.Growing.CommitteeFacts tr H (Generic.dictOfTime sp cm))
    (hpos : 0 < sp.committeeSize)
    (hcf : Generic.CommitteeFaultsUpTo (1 / 2) cm H g b)
    (hdeep : ∀ D, sp.deepDepth = some D →
      b ≤ cutZ sp.toParams g + 4 * D * sp.Δ ∨ HighSourceCover tr H g a b) :
    ResetPremisesUpTo tr H proposer dg g a b cm := by
  exact ⟨hrun, hpos, hfacts, hcf, hnc, hsvc, hawake, hfail, hagree,
    hreset, hab, hsnapshot, hcatch, noRestartUpTo_iff.mp hnr, hH, hdeep⟩

end Consensus.Goldilocks.Healing.Growing

end
