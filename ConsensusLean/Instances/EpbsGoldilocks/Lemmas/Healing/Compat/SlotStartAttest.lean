module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LiveStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TickHeadCalls
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix

/-! # The fast locks at a slot-start attest tick

At node `w`'s tick at `ts(s)`, every HEAD ballot of slot `s` in its pool is its own: older pool
entries are stamped before the slot (`PoolInv`), and the tick processes only its own HEAD ballots
(`eventLog_tick_head_own`). A fast lock of slot `s` the tick writes before its attest duty is an
optimistic write, counted by three quarters of the committee among the pooled ballots, so the
committee has one seat, held by `w`; its ballot is the honest ballot of the slot, so the lock is
below its target (`slotStartAttestLocks_of_valid`). -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The HEAD ballots of the slot in a node's pool after its slot-start tick are its own.** -/
theorem slotStart_pool_own (hv : (epbsSystem ep V).Valid r) {w : V} {j s : Nat}
    (he : r.2.events[j]? = some (.tick w (4 * r.1.ΔAC * (s + 1 : Nat))))
    (hw : r.2.point.HonestAt w (evtTime r j))
    {b : HeadVote (Fintype.card V)} {u : Time}
    (hb : (b, u) ∈ (Reads.atCut r w (j + 1)).node.ac.heads) (hbs : s + 1 ≤ b.slot) :
    r.2.key b.signer = w := by
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hxn : (b, u) ∉ (Reads.atCut r w j).node.ac.heads := by
    intro hin
    obtain ⟨-, hslot, hstamp⟩ := poolInv_iff.mp (poolInv hv w j)
    obtain ⟨hu0, hbu⟩ := slotOk_iff.mp hslot _ hin
    obtain ⟨e, hej, hse, hue⟩ := hstamp _ hin
    obtain ⟨τ, hev | ⟨o, hev⟩⟩ := sends_iff.mp hse
    · have hlt := events_before_slotStart r hv rfl he e hej _ hev rfl (by simp [Model.Event.phase])
      rw [evtTime_of_getElem hev] at hue
      have h1 := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r w j)) hu0
        ((s + 1 : Nat) : Int)).not.mp (by
          change ¬ (4 * r.1.ΔAC * ((s + 1 : Nat) : Int) ≤ u)
          exact not_le.mpr (lt_of_le_of_lt hue hlt))
      exact h1 (by exact_mod_cast hbs.trans hbu)
    · have hlt := events_before_slotStart r hv rfl he e hej _ hev rfl (by simp [Model.Event.phase])
      rw [evtTime_of_getElem hev] at hue
      have h1 := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r w j)) hu0
        ((s + 1 : Nat) : Int)).not.mp (by
          change ¬ (4 * r.1.ΔAC * ((s + 1 : Nat) : Int) ≤ u)
          exact not_le.mpr (lt_of_le_of_lt hue hlt))
      exact h1 (by exact_mod_cast hbs.trans hbu)
  obtain ⟨hsa, -⟩ := admitted_event hv w j hb hxn
  obtain ⟨ℓ, ⟨-, e, hej, hc⟩, hcase⟩ := msgCallAt_of_sendOrAdmit hv hsa
  rcases hcase with hm | hem
  · rw [eventLog_tick_head_own hv he hej hc hm]
    exact r.2.key.apply_symm_apply w
  · obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hej
    obtain ⟨q, hq, hqb, -⟩ := tally_of_honestHeadAt hv
      (honestHeadAt_iff.mpr ⟨hjl, hw, e, hp, ℓ, hc, hem⟩)
    exact emitted_signer_key hv hq hqb

end Consensus.EpbsGoldilocks

end
