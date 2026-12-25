module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderObligations
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderRegular
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderFloors
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.PrefixSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

/-! # The outage reader: the gate cover

At a post-recovery reader's regular gate, holders counted at the gate's own deadline cast in the
gate's slot, which is a restored one, and the joint lines put every such cast above the protected
node (`OutageLines.holder_cast`). So the gate's actual regular result is above the node, unless the
reader's finalized tip already is (`outage_reader_gate_cover_of_lines`). The file also splits the
source read into its genesis cases and a slotted origin (`outage_reader_source`), and compares the
anchor of a call with a node that every stored lock is comparable with
(`gate_anchor_comparable_of_locks`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC Consensus.ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **The anchor is comparable with a node every unexpired stored lock is comparable with.** In
one frame, with `b` above the finalized root: every live lock is a stored unexpired lock rooted
in the frame, moved down to an ancestor (`AC.mem_live`), so it is comparable with `b`
(`comparable_of_extends`), and the anchor, a live target or the finalized root, is too
(`AC.anchor_comparable`). -/
theorem gate_anchor_comparable_of_locks {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {t : Time} (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {b : Node}
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ b)
    (hlocks : ∀ l ∈ A.locks, sp.slot t ≤ l.expiry → (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ b l.target ∨ Extends Φ l.target b) :
    Extends Φ b (AC.anchor sp A Φ t) ∨ Extends Φ (AC.anchor sp A Φ t) b := by
  refine AC.anchor_comparable hFb fun m hm => ?_
  obtain ⟨l, hl, hexp, hroot, -, -, -, -, hml⟩ := AC.mem_live hm
  exact comparable_of_extends hRoot (hlocks l hl hexp hroot) hml

/-- **The source read's kernel and provenance.** The restricted prefix kernel through the stop
(`outagePrefixSupply`) and the case split of `PrefixKernel.readOrigin` for the source read
`a = confirmedRead x T`: `a` is at or below genesis, or it lies below a slotted origin by `T` of
a slot starting by `T` (directly, or through the finalized floor of the read). The origin is
moved to `b₀`, where the kernel compares it. -/
theorem outage_reader_source {r : (epbsSystem ep V).Run}
    {T b₀ b₁ : Time} (clean : CleanRun r) (hfail : FaultyShort r)
    (hout : OutagePolicy r T b₀ b₁) (hb : b₀ ≤ r.2.horizon) (pre : ACServiceBefore r b₀) {x : V}
    (hx : ReadyRead ep r x T) :
    PrefixKernel r b₀ ∧ (confirmedRead r x T = ⟨ep.genesisRoot, .pending⟩ ∨
      RunExtends r (confirmedRead r x T) ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ σ P, OriginBy r b₀ σ P ∧ 4 * r.1.ΔAC * σ ≤ T ∧
        RunExtends r (confirmedRead r x T) P) := by
  obtain ⟨_, hlag, -, -⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  have hTb : T ≤ b₀ := (le_add_of_nonneg_right (by positivity [r.1.ΔAC_pos])).trans hlag
  have kernel :=
    outagePrefixSupply_iff.mp outagePrefixSupply r T b₀ b₁ clean hfail hout hb pre
  refine ⟨kernel, ?_⟩
  rcases kernel.readOrigin x T hTb hx with he | ⟨σ, P, ho, hs, ha⟩ |
      ⟨hf, he | ⟨σ, P, ho, hs, ha⟩⟩
  · exact Or.inl he
  · exact Or.inr (Or.inr ⟨σ, P, ho.mono hTb, hs, ha⟩)
  · exact Or.inr (Or.inl (he ▸ hf))
  · exact Or.inr (Or.inr ⟨σ, P, ho.mono hTb, hs, hf.trans ha⟩)

open Classical in
/-- A restored cast of a caster counted as a holder at `d` is above the protected node. At the
first restored slot the count must look back to the start of the arming window. -/
theorem OutageLines.holder_cast {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time} {a : Node}
    {hn : 0 < (Model.pubOf r.1).n} (lines : OutageLines r hn T b₀ b₁ a)
    {v : HeadVote (Fintype.card V)} {i : Nat} {d : Time} (hem : EmittedAt r v i)
    (hs : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ≤ v.slot) (hid : evtTime r i ≤ d) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    (v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ →
      max 0 (d - η) ≤ outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon) →
    r.2.key v.signer ∈ (r.2.point.retain d).readyAt c d → RunExtends r a v.target := by
  intro η c hlook hready
  refine lines.cast v i hem (hs.lt_or_eq.imp_right fun h => ⟨h.symm, fun u hu hui => ?_⟩)
  exact (outage_holder_awake_at_endpoint hn (hlook h.symm) hready).1 u hu (hui.trans hid)

open Classical in
/-- The restored reader's actual regular result covers the source, unless the
finalized floor already does. Count retained holders at the gate's own deadline. -/
theorem outage_reader_gate_cover_of_lines {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time} {a : Node}
    {y : V} {s j : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    (hn : 0 < (Model.pubOf r.1).n)
    (hs : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ≤ s)
    (honest : r.2.point.HonestAt y (evtTime r j)) (G : RegularGate r y j s e ℓ)
    (haw : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
    (floor : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (lines : OutageLines r hn T b₀ b₁ a) :
    let sp := Family.params (Reads.atCut r y j)
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∃ x', Confirmation.getConfirmation Φ s { A.headView Φ s ⊤ with
        support := (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support } = some x' ∧
        Extends Φ a x' := by
  intro sp A Φ
  let d : Time := 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  let R := (r.2.point.retain d).readyAt c d
  let K := r.2.sel (.c1 s)
  let H := K.filter fun k => r.2.key k ∈ R
  let B := K.filter fun k => r.2.key k ∈
    ((r.2.point.retain d).awakeIn (max 0 (d - η)) d \ R) ∪ r.2.point.faultyAt d
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hj := (List.getElem?_eq_some_iff.mp G.tick).1
  have hd : evtTime r j = d := evtTime_of_getElem G.tick
  have hdh : d ≤ r.2.horizon := hd ▸ (evtTime_bounds hv hj).2
  have hc : r.2.cutTime j ≤ d := (cutTime_le hv (Nat.le_succ j) hj).trans_eq hd
  obtain ⟨hs₁, hrestore⟩ := outage_restored_slot hout hn hs
  have hstart : max 0 (d - η) ≤ 4 * r.1.ΔAC * s := by
    refine max_le (by positivity) ?_
    dsimp only [d, η]
    nlinarith [mul_nonneg (show (0 : Time) ≤ ep.k by positivity) hΔ.le]
  have hne : K.Nonempty := by
    rw [← Finset.card_pos, Compat.headCommittee_card hv]
    exact lt_min hn ep.headSeats_pos
  have hcount : B.card < H.card := (outage_vote_signer_counts hout s d hdh hne
    ⟨hstart.trans (le_add_of_nonneg_right hΔ.le), by dsimp only [d]; linarith⟩).1
  have hheads := (tick_first_payload_state hv G.tick
    (hv.tick_awake _ _ (List.mem_of_getElem? G.tick)) G.log).2.2.2
  have backed : ∀ v ∈ (A.headView Φ s ⊤).held,
      v.slot = s ∧ (Reads.atCut r y j).node.ac.heads.counts v := by
    intro v hv'
    obtain ⟨u, hvu, hvs⟩ := AC.mem_headView_held (A := A) (Φ := Φ) (cut := ⊤) hv'
    exact ⟨hvs, Or.inl (List.mem_map.mpr ⟨(v, u), hheads ▸ hvu, rfl⟩)⟩
  refine restored_gate_cover_or_result_of_holder_casts hv clean.2 post G.tick haw hrestore G.log
    G.cut ⟨hj.le, fun hf => honest (r.2.point.faultyAt_mono (hd ▸ hc) hf)⟩ honest floor hcount
    (fun k hk hf => (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).2.1
      (r.2.point.faultyAt_mono hc hf))
    (outage_declaration_signers hv hj.le backed hstart hc).1 G.heads G.envelopes fun k hk => ?_
  obtain ⟨hseat, hready⟩ := Finset.mem_filter.mp hk
  obtain ⟨i, v, rfl, rfl, hem, htime⟩ := restored_gate_holder_cast hv hs₁ hseat hdh hready
  obtain ⟨q, hq, hvq, hhon⟩ := emittedAt_iff.mp hem
  refine ⟨i, v, q, rfl, rfl, hq, hvq, (head_cast_sends hv hq hvq).2.1 ▸ hhon,
    lines.holder_cast hem hs (htime.trans (by dsimp only [d]; linarith)) (fun h => ?_) hready⟩
  exact first_restored_cast_arming_lookback hout hn hv.horizon_nonneg (by rw [← h]) hdh

end Consensus.EpbsGoldilocks.Correct

end
