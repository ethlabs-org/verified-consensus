module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastStatus
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadHeadReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover

/-! # The proposer's walk cover of a node, in a Sleepy run

The Sleepy analogue of `proposerStatusCover_of_casts`: at a ready proposal of slot `s + 1`, a
cover of `x` in the proposer's slot-`s` view (`ProposerViewCover`) makes its walk cover `x`
(`ProposerStatusCover`, consumed by `runExtends_of_proposerStatusCover`). A member's ballot that is
honest and above `x` in the run is supported and above `x` in the frame, since the target block and,
for a FULL target, the envelope reach the proposer before the proposal
(`SlotReader.vote_supported`). Without the half-committee bound the unlock need not drop older
locks, so the anchor's comparability with `x` takes every unexpired stored lock rooted in the frame
comparable with `x` (`AC.unlock_anchor_comparable_all`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **The proposer's walk covers a node that its read covers** (`ProposerViewCover`), in a Sleepy
run, when its unexpired locks are comparable with the node and its domain holds the line below. -/
theorem proposerStatusCover_of_sleepy {i s : Nat} {C : Beacon (Fintype.card V)}
    (hP : SleepyProposal r s₀ i C) (hs : C.slot = s + 1) {x : Node}
    (hcov : ProposerViewCover r i C x)
    (hLocks : ∀ l ∈ (eraseState (proposerRead r i C).node.ac).locks, C.slot ≤ l.expiry →
      (∃ B ∈ (proposerFrame r i C).tree, B.root = l.target.root) →
      Extends (proposerFrame r i C) x l.target ∨ Extends (proposerFrame r i C) l.target x)
    (hDom : ∀ y, Extends (proposerFrame r i C) y x →
      AC.domain (Family.params (proposerRead r i C)) (eraseState (proposerRead r i C).node.ac)
        (proposerFrame r i C) (proposerFrame r i C).tree y) :
    ProposerStatusCover r i C x := by
  have hclean := hP.run.clean
  have hv := hclean.1
  have R := hP.reader hs
  have hΔ := r.1.ΔAC_pos
  have hΦ := proposerFrame_eq (r := r) (i := i) hs
  have ht : 4 * r.1.ΔAC * C.slot = 4 * r.1.ΔAC * (s + 1 : Nat) := by rw [hs]
  have ht0 : (0 : Time) ≤ 4 * r.1.ΔAC * C.slot := by positivity
  have hti := proposed_time hP.proposed
  have hslot : (Family.params (proposerRead r i C)).slot (4 * r.1.ΔAC * C.slot) = C.slot := by
    rw [ht, hs]; exact Family.slot_slotStart _ s
  obtain ⟨-, hchain⟩ := Family.lockSlot_proposalRead r hv ht hP.proposed.1
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp hchain
  have hRoot := AC.erase_injOn hr
  obtain ⟨B, hB, hBr, hBs, hst⟩ := hcov.frame
  have hFx := AC.erase_anchored hb x ⟨B, hB, hBr⟩
  have hxi : ∃ X ∈ (eraseFrame (Goldilocks.Node.frame
      (Reads.atCut r (r.2.key C.proposer) i).node)).tree, X.root = x.root := ⟨B, hΦ ▸ hB, hBr⟩
  -- `x` is above the proposer's finalized block, so every honest HEAD above `x` is
  have hFxR : RunExtends r
      ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩ x := by
    obtain ⟨X, ⟨X', hX', rfl⟩, hXr⟩ := hxi
    exact runExtends_of_honestCut hv R.cut ((rawFrame_wellFormed r _ i).2.2.2 x
      ⟨X', hX', (eraseBlock_root X').symm.trans hXr⟩)
  have hrec := proposalRead_receipts hv (r.2.key C.proposer) i ht0
  have hV := proposer_view_eq (eraseState (proposerRead r i C).node.ac) (proposerFrame r i C)
    (hslot.trans hs)
  obtain ⟨S, hS, hcount⟩ := hcov.votes
  refine proposerStatusCover_iff.mpr ⟨AC.erase_finite hr, hRoot, AC.erase_F_mem hr, B, hB, hBr,
    hBs.trans_eq hslot.symm, fun h => (hst h).trans_eq hslot.symm, ⟨S, fun k hk => ?_, hcount⟩,
    AC.unlock_anchor_comparable_all hRoot hFx (by rw [hslot]; exact hLocks), hDom⟩
  obtain ⟨hkP, h1 | h2 | ⟨hkh, hkx⟩⟩ := hS k hk
  · exact ⟨hkP, Or.inl h1⟩
  · exact ⟨hkP, Or.inr h2⟩
  -- an honest member's ballot is its emission, which the read supports
  obtain ⟨a, haW, rfl⟩ := Finset.mem_image.mp hkP
  have hxa := hkx a haW rfl
  obtain ⟨u, hu, has⟩ := held_top_iff.mp (hV ▸ haW)
  obtain ⟨j, -, hj⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt R.lt_length)
    (proposalRead_heads_after hv hP.proposed _ hu) (honestAt_of_le hti.le hkh)
  obtain ⟨hsu, X, hX, hXr⟩ := R.vote_supported (A := eraseState (proposerRead r i C).node.ac)
    (Φ := proposerFrame r i C) hj has
    (honestAt_of_le ((cutTime_le hv (Nat.le_succ i) R.lt_length).trans hti.le) hkh)
    (hFxR.trans hxa) (fun _ h _ => proposalRead_heads (r := r) _ i ht0 _ h)
    (fun x hx he => List.mem_map.mpr ⟨x, hrec.1 _ hx, Prod.ext he rfl⟩) hrec.2
    fun T hT he _ => hΦ ▸ ⟨T, hT, he⟩
  refine ⟨hkP, Or.inr ⟨a, haW, rfl, hV ▸ support_top hsu, ?_⟩⟩
  change Extends (proposerFrame r i C) x a.target
  rw [hΦ] at hX ⊢
  exact extends_frame_of_run hclean R.cut hxi ⟨X, hX, hXr⟩ hxa

end Consensus.EpbsGoldilocks

end
