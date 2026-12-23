module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.FastVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SlowVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.SameSlot
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLock
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.UpdateSlot
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Live locks at a call compare with the unanimous head, under growing faults

`call_locks_compatible_of_unanimous_at`: through the update deadline, the
normalized live locks of a call of a node honest at it compare with the head `P` of a unanimous
slot `u`. Each live lock comes from an earlier write of the caller (honest then, as it is honest at
the later call):

* of a label below `u`, clean after the drain: its block is below the head of an actual slot-`u`
  cast, by clean-source vote retention;
* of label `u`: below `P` (`same_slot_source_below_unanimous_at`);
* of label `u + 1`: an optimistic selection before the call, compatible with `P` by `hnext`
  (a later label cannot be written by the update deadline). -/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- **Through the update deadline, normalized live locks compare with the unanimous head**, at a
call of a node honest at it. Older and same-label source ancestry are derived from actual bounded
votes. -/
theorem call_locks_compatible_of_unanimous_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hPU : P ∈ tr.HonestBlocksAt H) (hts : cutZ sp.toParams g ≤ sp.ts u)
    (hun : ∀ z q e, z ∈ H (tr.time q) → AC.VoteAt tr.projAC z q e → tr.time q ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hvote : ∃ z q ell e, z ∈ H (tr.time q) ∧ AC.CastAt tr.projAC z q ell e ∧
      tr.time q ≤ b ∧ e.msg.slot = u)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ell : ACLabel (goldilocksNode sp)}
    (hcall : tr.projAC.CallAt y j ell) (hjb : tr.time j ≤ b)
    (hafter : drainTime sp a ≤ tr.time j) (hbefore : tr.time j ≤ sp.ts u + 6 * sp.Δ)
    (hnext : ∀ r < j, ∀ B CV, AC.OptimisticLockAt tr.projAC y r (u + 1) B CV →
      Compatible (tr.HonestBlocksAt H) B P) :
    ∀ L ∈ AC.liveLockBlocks sp (tr.projAC.state y j).locks ell.frame (tr.time j),
      Compatible (tr.HonestBlocksAt H) L P := by
  have hac := Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl
  have hm := hp.run.time_mono
  have hU := hac.localRun.coherent
  have hr := (hac.upTo (hp.run.time_nonneg j)).localRun
  have hst : (tr.projAC.upTo (tr.time j)).state y j = tr.projAC.state y j :=
    Trace.upTo_state tr.projAC y (fun _ hk => hm hk.le)
  obtain ⟨hPhi, hPhiU⟩ := Compose.Growing.frameIn_at hp.run hp.noColl hy hcall
  rintro L ⟨hLt, l', ⟨l, hl, B, hB, hBr, hlive, rfl⟩, hLr⟩
  obtain rfl : L = ell.frame.viableAncestor B := hPhi.coherent.1 hLt
    (AC.viableAncestor_anc hPhi hB).1 hLr.symm
  have hwf := AC.locksWF_state (hr := hr) hac.vstart hy j
  rw [hst] at hwf
  have hs := drain_live_locks hwf hafter _ ⟨l, hl, B, hB, hBr, hlive, rfl⟩
  -- the lock's earlier write
  rw [← hst] at hl
  obtain ⟨r, hrj, D, horig, X, hX, hXr, hXD⟩ : ∃ r < j, ∃ D,
      ((∃ CV, AC.FastLockAt tr.projAC y r l.slot D CV) ∨ AC.SlowLockAt tr.projAC y r l.slot D) ∧
      ∃ X ∈ tr.HonestBlocksAt H, X.root = l.block ∧ Anc (tr.HonestBlocksAt H) X D := by
    cases hf : l.fast
    · obtain ⟨r, hrj, D, h, hX⟩ := AC.slow_lock_provenance hr hac.vstart hy j l hl hf
      exact ⟨r, hrj, D, Or.inr (Compose.Growing.SleepyKernel.slowLockAt_of_upTo hm h).2, hX⟩
    · obtain ⟨r, hrj, D, CV, h, hX⟩ := AC.fast_lock_provenance hr hac.vstart hy j l hl hf
      exact ⟨r, hrj, D, Or.inl ⟨CV, ((AC.upTo_fastLockAt hm).mp h).2⟩, hX⟩
  obtain rfl : B = X := (hU.1 hX (hPhiU hB) (hXr.trans hBr.symm)).symm
  have hrt := hm hrj.le
  have hyr : y ∈ H (tr.time r) := hp.run.antitone hrt hy
  have hrb := hrt.trans hjb
  refine Compose.Growing.compatible_of_anc_left hU
    (((AC.anc_viableAncestor ell.frame B).mono hPhiU).trans hXD) ?_
  rcases lt_trichotomy l.slot u with hlu | hlu | hlu
  · obtain ⟨z, q, ellq, e, hz, hcast, hqb, hes⟩ := hvote
    obtain ⟨Q, hQ, hQr, hDQ⟩ : AC.VoteExtends (tr.HonestBlocksAt H) e.msg D := by
      rcases horig with ⟨CV, hf⟩ | hslo
      · exact hp.fast_source_votes_before_at hyr hf hs hrb q hqb z hz ellq e hcast (hes ▸ hlu)
      · exact hp.slow_source_votes_before_at hyr hslo hs hrb q hqb z hz ellq e hcast (hes ▸ hlu)
    obtain rfl : Q = P := hU.1 hQ hPU (hQr.trans (hun z q e hz ⟨ellq, hcast⟩ hqb hes))
    exact Or.inl hDQ
  · exact Or.inl (hp.same_slot_source_below_unanimous_at hyr (hlu ▸ horig) hrb hts hPU hun)
  -- an update of a later label is too late, an optimistic selection has the slot of its write
  have hlate (ht : tr.time r = sp.ts l.slot + 6 * sp.Δ) : False := by
    have := (AC.ts_lt_iff sp).2 (show (u : Int) < l.slot by omega)
    linarith
  rcases horig with ⟨CV, ⟨_, _, hupd, _⟩ | hop⟩ | ⟨_, _, hupd, _⟩
  · exact (hlate hupd.2.2.1).elim
  · have hsl : sp.slot (tr.time r) = l.slot := hop.choose_spec.choose_spec.2.1
    have hslot := AC.slot_mono sp (hp.run.time_nonneg r) (hrt.trans hbefore)
    rw [hsl, AC.update_slot] at hslot
    exact hnext r hrj D CV (show l.slot = u + 1 by omega ▸ hop)
  · exact (hlate hupd.2.2.1).elim

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
