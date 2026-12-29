module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Calls
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Blocked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

public section

/-! # Relay of a HEAD ballot before the next slot's freeze

A HEAD ballot sent or admitted by an honest node before `ts(s) + 2Δ` reaches every honest node
whose relay deadline falls before the freeze `ts(s+1) − Δ = ts(s) + 3Δ` of the next slot; when the
receiver did not restart after `ts(s)`, its pool still holds the ballot, stamped before the
freeze, or two other slot-`s` ballots of the same signer (the equivocation cap of the pool)
(`head_held_before_freeze`). This is stock Goldilocks' `CarryAt.holds` under its `joined` premise
(`Milestones/Spec/AC/Premises.lean`), at the event cut of the receiver.

The AC pool only grows, with fixed stamps, except at a restart (`HeadStep`); an AC receipt of
the ballot, or the node's own emission of it, leaves it pooled or capped (`HeadIn`).

At a cast the premises of the head relay hold: a HEAD in a tally is the caster's send in its
slot's voting window (`head_cast_sends`), and the caster did not restart after the previous
slot's start (`head_cast_restarts`, the cast's `joined`). So the previous slot's honest casts are
held at every later cast (`heads_relayed_at_cast`).

Every pooled HEAD was admitted, or emitted, by its node at its stamp (`pool_head_admitted`), and a
regular tally reads the whole pre-call pool of its slot at `ts(s+1) + 2Δ`, supporting only entries
stamped before `ts(s) + 2Δ` (`AC.RegTally`). So two regular reads of one slot hold each other's
resolved support, or an equivocation of its signer. -/

namespace Consensus.EpbsGoldilocks

open Family in
/-- **A sent or admitted envelope is not rooted at genesis.** No AC call emits an envelope, and
a call adds only envelopes rooted away from genesis (`AC.envelopes_step_new`). -/
theorem envelope_root_ne_of_sendOrAdmit {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat}
    {P : Envelope (Fintype.card V)} (hs : SendOrAdmitAt r x i (.envelope P)) :
    P.root ≠ ep.genesisRoot := by
  obtain ⟨-, -, e, he, ℓ, hℓ, hcase⟩ := hs
  obtain ⟨self, hst⟩ := eventLog_ac_step r hv he hℓ
  rcases hcase with ⟨em, hem, hm⟩ | ⟨-, hpre, u, hu⟩
  · by_cases hc : ℓ.call = .restart
    · rw [hc] at hst
      have h2 : [] = ℓ.emits := congrArg Prod.snd hst
      rw [← h2] at hem
      cases hem
    · exact absurd hm ((AC.envelopes_step e.acPre ℓ.frame (evtTime r i) self ℓ.call hc).2.2 em
        (by rw [hst]; exact hem) P)
  · exact (AC.envelopes_step_new e.acPre ℓ.frame (evtTime r i) self ℓ.call (P, u)
      (by rw [hst]; exact hu)).resolve_left fun h => hpre ⟨u, h⟩

open Family in
/-- **A cast is a send at a time in its slot's voting window.** An emitted HEAD `a` in a tally
of `v` at event `j` is sent by `v` at `j`, at the tally's time, which lies in
`[ts(a.slot), ts(a.slot) + Δ]`. -/
theorem head_cast_sends {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) :
    SendOrAdmitAt r v j (.head a) ∧ evtTime r j = q.time ∧
      4 * r.1.ΔAC * a.slot ≤ evtTime r j ∧ evtTime r j ≤ 4 * r.1.ΔAC * a.slot + r.1.ΔAC := by
  obtain ⟨e, he, het⟩ := cast_event r hv hq ha
  have ht : evtTime r j = q.time := (evtTime_of_getElem he).trans het
  obtain ⟨⟨c, hc, ℓ, hℓ, em, hem, hm⟩, -⟩ := mem_talliesAt hv hq ha
  obtain ⟨A, -, hs, hd, -⟩ := walkInput_of_head_cast r hv hq ha
  have hts := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r v j))
    (het ▸ (hv.in_horizon e (List.mem_of_getElem? he)).1) _).2 le_rfl
  rw [← hs] at hts hd
  exact ⟨⟨trivial, (List.getElem?_eq_some_iff.mp he).1, c, hc, ℓ, hℓ, .inl ⟨em, hem, hm⟩⟩, ht,
    ht ▸ hts, ht ▸ hd⟩

open Family in
/-- **A stored block's FULL-bound parent has its payload ready.** A block `D` in `y`'s store at
a cut `m ≤ length` whose header binds its stored parent `C` FULL: `y` holds an envelope binding
`C` and a sample of its payload at that cut. `D` was admitted only with that payload ready
(`missingDependency`), and envelopes and samples persist. Stock Goldilocks has no payload and
no analogue. -/
theorem full_parent_ready {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {y : V} {m : Nat}
    (hm : m ≤ r.2.events.length) {D C : Beacon (Fintype.card V)} {ρ : Nat}
    (hD : D ∈ (Reads.atCut r y m).node.fg.tree) (hp : D.parent = some ρ)
    (hC : (Reads.atCut r y m).node.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) :
    ReadyPayload C (Reads.atCut r y m).node.ac.holds (Reads.atCut r y m).node.ac.sampled id := by
  rcases tree_first y hD with h0 | ⟨i, hi, hn, hD1⟩
  · cases (tree_zero_parent h0).symm.trans hp
  obtain ⟨-, ρ', C', hp', hC', hr⟩ := new_block hv y hn hD1
  obtain rfl : ρ' = ρ := Option.some.inj (hp'.symm.trans hp)
  obtain rfl : C' = C := Option.some.inj ((fg_blocks_mono hv y hi hC').symm.trans hC)
  exact readyPayload_mono (hr hf) (fun _ h => envelope_mono r.2 hv y hi hm h)
    fun _ h => samples_mono r.2 y hi h

open Family in
/-- `full_parent_ready` at the cut after `y` accepts `D`. -/
theorem full_parent_ready_of_accept {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {D C : Beacon (Fintype.card V)} {ρ : Nat} (hA : AcceptAt r y i D) (hp : D.parent = some ρ)
    (hC : (Reads.atCut r y (i + 1)).node.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) :
    ReadyPayload C (Reads.atCut r y (i + 1)).node.ac.holds
      (Reads.atCut r y (i + 1)).node.ac.sampled id :=
  full_parent_ready hv hA.1 (accept_tree hv hA) hp hC hf

end Consensus.EpbsGoldilocks

end
