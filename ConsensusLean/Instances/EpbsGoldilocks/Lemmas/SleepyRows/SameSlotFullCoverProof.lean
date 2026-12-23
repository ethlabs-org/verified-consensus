module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotFullPreCutoff
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.EarlyReadCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadFrameProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.RecordLockSeedProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWildcardQuorum
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay

/-! # The same-slot FULL record cover, by the read's clock

`SameSlotFullCover` in three windows of the read cut `k`, split first on the reader's clock and
then on the cut's time: before the slot's support cutoff `ts(s) + 2Δ` the record's lock covers it
(`sameSlotFull_cover_before_cutoff`); from the cutoff while the cut is before `ts(s + 1) + 2Δ` the
score view scores the selection's optimistic tally (`sameSlotRead_wildcard_between_cutoffs`);
afterwards `SameSlotFullAfterCutoff` (`sameSlotFullAfterCutoff_of_sleepy`, from C-inv's
`sameSlotFull_cover_after_cutoff`). So directional read extension holds with no named input
(`read_extension_of_sleepy`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Named input: the same-slot FULL record cover after both cutoffs**: `SameSlotFullCover` at a
read cut whose clock is at least `ts(s) + 2Δ` and whose time is at least `ts(s + 1) + 2Δ`. -/
def SameSlotFullAfterCutoff (r : (epbsSystem ep V).Run) (s₀ : Start) : Prop :=
  ∀ y i k, i ≤ k → ReadFrom r s₀ y i → ReadyCut r y k →
    ∀ j₀ q s, j₀ < i →
      SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
      s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) →
    let x := confirmedReadAtCut r y i
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    x = (Reads.atCut r y i).node.ac.latestConfirmed → x.status = .full →
    (Family.params L).slot L.time ≤ s + 1 → ¬ RunExtends r x ⟨Φ.F.root, .pending⟩ →
    4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ L.time → 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ r.2.cutTime k →
      (∃ l₀ : Lock, l₀ ∈ L.node.ac.locks ∧ (Family.params L).slot L.time ≤ l₀.expiry ∧
        (∃ C ∈ Φ.tree, C.root = l₀.target.root) ∧ Extends Φ x l₀.target) ∨
      ReadWildcardCover r y k x

theorem sameSlotFullAfterCutoff_iff {r : (epbsSystem ep V).Run} {s₀ : Start} :
    SameSlotFullAfterCutoff r s₀ ↔
    ∀ y i k, i ≤ k → ReadFrom r s₀ y i → ReadyCut r y k →
      ∀ j₀ q s, j₀ < i →
        SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
        s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) →
      let x := confirmedReadAtCut r y i
      let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      x = (Reads.atCut r y i).node.ac.latestConfirmed → x.status = .full →
      (Family.params L).slot L.time ≤ s + 1 → ¬ RunExtends r x ⟨Φ.F.root, .pending⟩ →
      4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ L.time → 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ r.2.cutTime k →
        (∃ l₀ : Lock, l₀ ∈ L.node.ac.locks ∧ (Family.params L).slot L.time ≤ l₀.expiry ∧
          (∃ C ∈ Φ.tree, C.root = l₀.target.root) ∧ Extends Φ x l₀.target) ∨
        ReadWildcardCover r y k x := Iff.rfl

variable {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- **`SameSlotFullCover` on the Sleepy path**, from the after-cutoff case. -/
theorem sameSlotFullCover_of_sleepy (hrun : SleepyFrom r s₀)
    (hsvc : ACService r s₀.gst r.2.horizon)
    (hpost : SameSlotFullAfterCutoff r s₀) : SameSlotFullCover r s₀ := by
  rw [sameSlotFullCover_iff]
  intro y i k hik hi hk j₀ q s hj₀ hS hopt x L Φ hx hfull hsl hF
  by_cases hpre : (Reads.atCut r y k).time < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC
  · exact sameSlotFull_cover_before_cutoff hrun hsvc hik hi hk hj₀ hS hopt hx hfull hsl hF
      hpre
  have hself : RunExtends r x x := by
    rcases hi.compatible hrun hsvc hi with h | h <;> exact h
  by_cases hmid : r.2.cutTime k < 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
  · refine Or.inr (sameSlotRead_wildcard_between_cutoffs hrun hsvc hj₀ hik hi hk
      (hi.record j₀ q s hj₀ hS (hx ▸ hself)) (hx ▸ hS) hopt (not_lt.mp hpre) hmid hF)
  · exact sameSlotFullAfterCutoff_iff.mp hpost y i k hik hi hk j₀ q s hj₀ hS hopt hx hfull hsl hF
      (not_lt.mp hpre) (not_lt.mp hmid)

/-- **`SameSlotFullAfterCutoff` on the Sleepy path** (C-inv's `sameSlotFull_cover_after_cutoff`):
every honest HEAD of slot `s + 1` extends the record (`SleepyFrom.confirmed_le_vote`). -/
theorem sameSlotFullAfterCutoff_of_sleepy (hrun : SleepyFrom r s₀)
    (hsvc : ACService r s₀.gst r.2.horizon) :
    SameSlotFullAfterCutoff r s₀ := by
  refine sameSlotFullAfterCutoff_iff.mpr ?_
  intro y i k hik hi hk j₀ q s hj₀ hS hopt x L Φ hx _ hsl hF hlo hpost
  change confirmedReadAtCut r y i = (Reads.atCut r y i).node.ac.latestConfirmed at hx
  refine sameSlotFull_cover_after_cutoff hrun hsvc hik hi hk hj₀ hS hopt hx (fun a j ha has => ?_)
    hsl hF hlo hpost
  have hy₀ := (honestCut_of_le hrun.clean.1 (Nat.succ_le_of_lt hj₀) hi.honest).2
  have hself : RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y i) := by
    rcases hi.compatible hrun hsvc hi with h | h <;> exact h
  exact hrun.confirmed_le_vote hsvc hy₀ (hi.record j₀ q s hj₀ hS (hx ▸ hself)) (hx ▸ hS) ha
    (by omega)

/-- **Directional read extension in a sleepy run**: a reader's confirmed read from the start on is
at or below its confirmed read at every later ready cut. No named input remains. -/
theorem read_extension_of_sleepy (hrun : SleepyFrom r s₀) (hsvc : ACService r s₀.gst r.2.horizon) :
    ∀ y i j, i ≤ j → ReadFrom r s₀ y i → ReadyCut r y j →
      RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j) :=
  have hAt := readDomainAt_of_sleepy hrun hsvc
  have hFrame := readFrameAt_of_sleepy hrun hsvc
  have hSame := sameSlotCoverAt_of_seed hrun hsvc (recordLockSeed_of_sleepy hrun hsvc)
    (sameSlotFullCover_of_sleepy hrun hsvc (sameSlotFullAfterCutoff_of_sleepy hrun hsvc))
  sleepy_read_extension_of_inputs hrun hsvc hAt hFrame hSame
    (earlyReadCover_of_sameSlot hrun hsvc hAt hFrame hSame)

end Consensus.EpbsGoldilocks

end
