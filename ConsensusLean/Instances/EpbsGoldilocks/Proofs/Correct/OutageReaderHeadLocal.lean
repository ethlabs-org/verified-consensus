module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderHeadDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger

/-! # The outage reader head from the joint post-window lines

The run-local raw head at one post-recovery read (`outageReaderHead_at_read`) with its inputs
supplied by the joint post-window induction: the successor carry is its restored cast line at
slots after the first restored one, and the anchor and domain triple at the read is
`outage_reader_head_domain_of_read_cut` from the holder and live-fast lines and the stored locks
at the reader's honest end cut. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **The outage raw head extends the source read, from the joint post-window lines.** At a
post-recovery read cut the raw head extends `a` above the floor. -/
theorem outageReaderHead_of_lines {r : (epbsSystem ep V).Run}
    {T b₀ b₁ : Time} {x y : V} {t : Time}
    (clean : CleanRun r) (hfail : FaultyShort r) (hout : OutagePolicy r T b₀ b₁)
    (post : PostStopService r b₁) (hx : ReadyRead ep r x T)
    (ht : b₁ + 9 * r.1.ΔAC ≤ t) (hy : ReadyRead ep r y t)
    (lines : OutageLines r (Fintype.card_pos_iff.mpr ⟨x⟩) T b₀ b₁ (confirmedRead r x T)) :
    let a := confirmedRead r x T
    let k := ((epbsSystem ep V).trace r).endCut t
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    Extends Φ ⟨Φ.F.root, .pending⟩ a → Extends Φ a (headReadAtCut r y k) := by
  intro a k Φ
  have hk : HonestCut r y k := honestCut_endCut clean.1 hy.1 hy.2.2.1
  exact outageReaderHead_at_read (x := x) clean hout post ht hy
    (fun v i hE h => lines.cast v i hE (Or.inl h))
    (outage_reader_head_domain_of_read_cut clean hfail hout post hx ht hy
      (fun n hn => ⟨lines.holder n hn, lines.fast n hn⟩)
      (outageReaderStoredLocks_iff.mpr fun l hl _ _ => lines.locks k hk.1 y hk l hl))

end Consensus.EpbsGoldilocks.Correct

end
