module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGAttObj
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NetDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RelayDeliver
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnBlock
import Mathlib.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ReceiptFG
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Trace
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Reach
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Model.Laws

public section

/-! # NetService from Healthy: the signed row, and the whole service

An honest signature is released in its own tick event as the signer's FG object, signed in the
FG role, with a well-formed attestation (`signAt_fgObject`). Under Healthy, partial synchrony's
FG row has every node honest by `max τ g + fgDelay·Δ − 1` hold it (`held_fg_of_healthy`); a held FG
attestation was released by or delivered to the node, so it is in the node's `seen` after that
event and was processed by an attestation call no later (`ReceiptFG`). With the message and
block rows (`MsgTimely`) this is `NetService r g r.2.horizon` (`netService_of_valid`), the
`healthy` field of `RegimeService` (`regimeService_healthy`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

open Goldilocks in
/-- **An honest signature's FG object.** A logged signature of `x` at event `i` is released in
that event, at its time, as an object saying the attestation, signed by the attestation's
validator in the FG role and carrying nothing; the attestation is well formed. -/
theorem signAt_fgObject {r : (epbsSystem ep V).Run} {x : V} {i : Nat}
    {a : FG.Att (Fintype.card V)} (hs : SignAt r x i a) :
    ∃ O, r.2.SendsAt x i (evtTime r i) ∧ O ∈ r.2.releasesAt i ∧ O.msg = .data (.fg a) ∧
      O.auth = .signed a.val .fg ∧ O.carried = [] ∧ a.WellFormed := by
  obtain ⟨t, O, hsend, hO, hm, hau, hb⟩ := signAt_released_signed hs
  obtain ⟨q, -, B, Λ', hatt⟩ := signAt_attest hs
  unfold Store.attest at hatt
  have hval : a.val = r.2.ownKey x := by
    obtain ⟨h, -⟩ := FG.Record.createAtt_some hatt
    rw [h]
    exact atCut_key r x i
  obtain ⟨h1, h2⟩ := Store.entry_input (reachable_fgBeforeCall (r := r) x i q)
    ((fgBeforeCall r x i q).σ B.root).Th
  refine ⟨O, ?_, hO, hm, hval ▸ hau, hb, Compose.createAtt_wellFormed h1 h2 hatt⟩
  rwa [(sendsAt_time hsend).1]

end Consensus.EpbsGoldilocks

end
