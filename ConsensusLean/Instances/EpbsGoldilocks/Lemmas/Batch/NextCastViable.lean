module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ViableFullBranch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFullRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Honest casts two slots after a FULL candidate are above it

`nextSlotBallot_above_full`: in a run drained at `σ = b.slot + 1` with the slot-`σ` prompt heads
above `⟨b, FULL⟩` and `b`'s envelope promptly released, the honest ballots of slots `σ` and `σ + 1`
are at or above `⟨b, FULL⟩`. By strong induction on the event index, a cast of slot `σ + 1` is by
`nextCast_above`, with the high joint locks on `b`'s line from the earlier ballots
(`rootsComparable_high_next`) and the walk domain of the line from `CastRead.lineWalked_full`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks Goldilocks.AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The candidate's payload is ready at the voter before the freeze of slot `σ = b.slot + 1`**, at
an honest cast of slot `σ + 1`, when the envelope is promptly released. -/
private theorem payload_ready_before_freeze (hv : (epbsSystem ep V).Valid r)
    {g aR z : Time} {b : Beacon (Fintype.card V)} (hD : DrainedFrom r g rh aR (b.slot + 1) z)
    (hz : 4 * r.1.ΔAC * (b.slot + 1 : Nat) + 5 * r.1.ΔAC ≤ z) (hPR : PromptEnvelope ep r b)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (has : a.slot = b.slot + 1 + 1) :
    ∃ m ≤ j, r.2.cutTime m < 4 * r.1.ΔAC * (b.slot + 1 : Nat) + 3 * r.1.ΔAC ∧
      ReadyPayload b (Reads.atCut r (r.2.key a.signer) m).node.ac.holds
        (Reads.atCut r (r.2.key a.signer) m).node.ac.sampled id := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hzH : z ≤ r.2.horizon := hD.le_horizon
  obtain ⟨q, hq, hem, hvh⟩ := emittedAt_iff.mp ha
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  obtain ⟨⟨-, -, e, he, -⟩, hct, hjlo, hjhi⟩ := head_cast_sends hv hq hem
  rw [has] at hjlo hjhi
  push_cast at hjlo hjhi hz ⊢
  rw [← hct] at hvh
  have honest_le (τ : Time) (hτ : τ ≤ evtTime r j) : r.2.point.HonestAt (r.2.key a.signer) τ :=
    fun hf => hvh (r.2.point.faultyAt_mono hτ hf)
  have hjz : evtTime r j ≤ z := by linarith
  have hb0 : (0 : Time) ≤ 4 * r.1.ΔAC * b.slot := by positivity
  have hgb : g ≤ 4 * r.1.ΔAC * b.slot := by
    simpa using gst_le_prevSlot_of_drained hD
  have hmax := max_self (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC : Time)
  obtain ⟨m, hml, -, hmt, hR⟩ := payload_ready_of_envelope hv hD.reset.net hPR (by linarith) hvh
    ⟨hjl, List.ne_nil_of_mem he⟩ hjz
    (fun j' hj' hrst => by
      have hjk := evtTime_mono hv hj' hjl
      have := hD.reset.restart _ j' (honest_le _ hjk) hrst (hjk.trans hjz)
      have : max g 0 ≤ 4 * r.1.ΔAC * b.slot := max_le hgb hb0
      linarith)
    (by linarith) (w := 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) (by linarith)
    (by rw [hmax]; linarith) (by rw [hmax]; exact honest_le _ (by linarith))
    (by
      rw [hmax]
      exact fun d hd₀ hd₁ => hD.healthy.awake _ d (max_le (by linarith) (by linarith))
        (le_trans (by linarith) hzH) (honest_le _ (by linarith)))
  rw [hmax] at hmt
  refine ⟨m, ?_, by linarith, hR⟩
  by_contra hmj
  have : evtTime r j ≤ r.2.cutTime m := cutTime_le hv (show j + 1 ≤ m by omega) hml
  linarith

/-- **Seated, horizon-honest ballots of slots `σ` and `σ + 1` are above a FULL candidate**
(`σ = b.slot + 1`): slot `σ` by `promptBallot_runExtends`, slot `σ + 1` by `nextCast_above` with
the claim for the earlier events (strong induction on the event index); the FG input of each cast is
derived inside the induction from the earlier ballots. -/
theorem nextSlotBallot_above_full (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {b : Beacon (Fintype.card V)}
    (hD : DrainedFrom r g rh aR (b.slot + 1) z)
    (hz : 4 * r.1.ΔAC * ((b.slot + 2 : Nat) : Int) + r.1.ΔAC ≤ z)
    (hfb : HeadFaultBound ep r (b.slot + 1) 3 r.2.horizon)
    {requireArrival : Bool}
    (hPH : PromptHeads ep r (b.slot + 1) ⟨b.root, .full⟩ requireArrival)
    (hbH : b ∈ HonestBlocks r) (hPR : PromptEnvelope ep r b) :
    ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → b.slot + 1 ≤ a.slot → a.slot ≤ b.slot + 2 →
      RunExtends r ⟨b.root, .full⟩ a.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hzH : z ≤ r.2.horizon := hD.le_horizon
  have hz5 : 4 * r.1.ΔAC * (b.slot + 1 : Nat) + 5 * r.1.ΔAC ≤ z := by push_cast at hz ⊢; linarith
  have hH : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC ≤ r.2.horizon := by linarith
  have hBase : ∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.slot = b.slot + 1 → RunExtends r ⟨b.root, .full⟩ c.target := fun c jc hc hch hcs =>
    promptBallot_runExtends hv hPH hH hc hcs hch
  intro a j
  induction j using Nat.strong_induction_on generalizing a with
  | _ j ih =>
  intro ha hah _ hlo hhi
  rcases (by omega : a.slot = b.slot + 1 ∨ a.slot = b.slot + 1 + 1) with has | has
  · exact hBase a j ha hah has
  have hBal : ∀ c jc, jc < j → EmittedAt r c jc →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → b.slot + 1 ≤ c.slot →
      RunExtends r ⟨b.root, .full⟩ c.target := fun c jc hjc hc hch hcs =>
    ih jc hjc c hc hch (emittedAt_seated hv hc) hcs (has ▸ emittedAt_slot_mono hv hc ha hjc.le)
  have : Nonempty V := ⟨r.2.key a.signer⟩
  have hF := committeeHonestHalf_of_healthy_gst hv hD.healthy
    (g_le_floor g (4 * r.1.ΔAC) (by linarith))
  have hK := jointCarryStep_of_rowSources hv hnc (g := g) (rh := rh)
    (fun _ _ _ hD _ => castRowSources_of_drained hv hnc hD)
  have hg := gst_le_prevSlot_of_drained hD
  have hFs := committeeHonestHalf_of_healthy_gst hv hD.healthy (σ := b.slot + 1) (hg.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le _ 1) (by linarith)))
  obtain ⟨c₀, j₀, hc₀, hc₀s, -, hc₀x⟩ := exists_promptBallot hv (by decide : 1 ≤ 3) hfb hPH hH
  have hc₀z : r.2.cutTime (j₀ + 1) ≤ z := (emittedAt_time hv hc₀).2.trans (by rw [hc₀s]; linarith)
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  have hjz : r.2.cutTime j ≤ z := by
    have h₁ := cutTime_le hv (Nat.le_succ j) hjl
    have h₂ := (emittedAt_time hv ha).2
    rw [has] at h₂
    push_cast at h₂ hz5
    exact (h₁.trans h₂).trans (by linarith)
  have hlines : ∀ l n, n ≤ j → HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) rh l n →
      RootsComparable r l.target.root b.root := fun l n hn hl =>
    rootsComparable_high_next hv hnc hD hbH hF hK
      ⟨c₀, j₀, hc₀, hc₀z, hc₀s.ge, ballotAbove_of_runExtends_honest hv hnc hbH hc₀x⟩ hl
      (hn.trans hjl.le) ((cutTime_le hv hn hjl.le).trans hjz) fun c jc hc hcH hjc hcs T hT hTr =>
        Or.inr (honest_anc_of_runExtends hv hnc (hBal c jc (by omega) hc hcH hcs) hbH rfl hT hTr)
  refine nextCast_above hv hnc hD hF hK hbH (Nat.le_add_left 1 _) (Nat.le_succ _) le_rfl
    (fun _ => le_rfl) le_rfl hg hz5 hFs hBase hc₀ hc₀s hc₀x ha has hBal hlines
    (fun _ => payload_ready_before_freeze hv hD hz5 hPR ha has) ?_
  intro L L' q st A hR hst hcut hHigh hslot hb hFb hCR
  exact hR.lineWalked_full hv hnc hD hF hbH hcut hBal hlines hHigh hslot hst hb hFb hCR

end Consensus.EpbsGoldilocks

end
