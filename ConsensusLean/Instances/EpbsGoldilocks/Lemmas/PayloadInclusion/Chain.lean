module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger

public section

/-! # What a good builder's block brings into the ledger

An available transaction is in the payload of the block of a good builder, or in a payload that the
block builds on (`GoodBuilder`). In the second case that payload is FULL on the block's chain
(`OnChainOf.full`), so a reader of the block lists the transaction in both cases. -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

theorem BlockAccepted.honest (hv : (epbsSystem ep V).Valid r) {A : Beacon (Fintype.card V)}
    (h : BlockAccepted r.2 A) : A ∈ HonestBlocks r :=
  let ⟨_, _, hi, hA⟩ := h
  honestBlocks_of_cut hv hi hA

/-- **A payload that an honest block builds on is that of a block after genesis**, and an envelope
carries it. -/
private theorem full_parent (hclean : CleanRun r) {A B : Beacon (Fintype.card V)}
    (hA : A ∈ HonestBlocks r) (hB : B ∈ HonestBlocks r) (h : ChildBinds A B .full) :
    A.slot ≠ 0 ∧ ∃ P : Envelope (Fintype.card V), P.Binds A id := by
  have hv := hclean.1
  obtain ⟨y, i, t, hi, ht, hle, hy, hBt⟩ := id hB
  obtain ⟨C, hC, hCr, -⟩ := retained_parent r y i ((Family.store_header_retained r y i B).mp hBt)
    h.1
  obtain rfl : C = A := honestBlocks_root_inj hclean ⟨y, i, t, hi, ht, hle, hy, hC⟩ hA hCr
  obtain ⟨P, hP, hb⟩ := full_parent_envelope_atCut r y i hC hBt h
  refine ⟨?_, P, hb⟩
  obtain ⟨j, -, hs⟩ := Family.envelope_admitted hv y hP
  have hg : C.root ≠ ep.genesisRoot := hb.2.2.1 ▸ envelope_root_ne_of_sendOrAdmit hv hs
  obtain ⟨-, -, -, -, -, -, it, -, -, hw⟩ :=
    (honestBlock_cases hA).resolve_right fun h => hg h.2
  obtain ⟨D, -, -, hlt⟩ := retained_parent r y i ((Family.store_header_retained r y i C).mp hC)
    (congrArg Goldilocks.Block.parent hw)
  omega

/-- **A transaction on the chain of an honest block is in a payload that the block builds on.** -/
theorem OnChainOf.full (hclean : CleanRun r) {x : Tx} {B : Beacon (Fintype.card V)}
    (h : OnChainOf r.2 x B) (hB : B ∈ HonestBlocks r) :
    ∃ A ∈ HonestBlocks r, A.slot ≠ 0 ∧ (∃ P : Envelope (Fintype.card V), P.Binds A id) ∧
      x ∈ Blocks.decodeTxs A.acPayload.bid.digest ∧
      RunExtends r ⟨A.root, .full⟩ ⟨B.root, .pending⟩ := by
  have binds {A B : Beacon (Fintype.card V)} (hA : A ∈ HonestBlocks r) (hB : B ∈ HonestBlocks r)
      (hp : B.parent = some A.root) :=
    honestChildBinds_iff.1 (honestChildBinds hclean.1 hclean.2) A hA B hB hp
  induction h with
  | @parent A B hA hp hd hx =>
    have hA' := hA.honest hclean.1
    have hb : ChildBinds A B .full := (binds hA' hB hp).resolve_right fun h => by
      rw [show B.acPayload.parentPayload = none from h.2.2] at hd; cases hd
    obtain ⟨h0, hP⟩ := full_parent hclean hA' hB hb
    exact ⟨A, hA', h0, hP, hx, A, hA', .single ⟨A, hA', rfl, .inr ⟨rfl, B, hB, rfl, hb⟩⟩⟩
  | @earlier A B hA hp _ ih =>
    have hA' := hA.honest hclean.1
    obtain ⟨C, hC, h0, hP, hx, hCA⟩ := ih hA'
    refine ⟨C, hC, h0, hP, hx, hCA.trans ?_⟩
    have step {s : Status} (hs : s ≠ .pending) (hb : ChildBinds A B s) :
        RunExtends r ⟨A.root, .pending⟩ ⟨B.root, .pending⟩ :=
      ⟨A, hA', .tail (b := ⟨A.root, s⟩) (.single ⟨A, hA', rfl, .inl ⟨rfl, rfl, hs⟩⟩)
        ⟨A, hA', rfl, .inr ⟨rfl, B, hB, rfl, hb⟩⟩⟩
    rcases binds hA' hB hp with hb | hb
    · exact step (by simp) hb
    · exact step (by simp) hb

/-- **A confirmed payload puts its transactions in the confirmed ledger**: `y` is ready at `u` and
its confirmed read then is at or above FULL of the honest block `B`. -/
theorem mem_confirmed_of_payload (hclean : CleanRun r) {B : Beacon (Fintype.card V)}
    (hB : B ∈ HonestBlocks r) (hpos : B.slot ≠ 0) {y : V} {u : Time} (hy : ReadyRead ep r y u)
    (h : RunExtends r ⟨B.root, .full⟩ (confirmedRead r y u)) {x : Tx}
    (hx : x ∈ Blocks.decodeTxs B.acPayload.bid.digest) :
    x ∈ ((epbsSystem ep V).trace r).readAt .confirmed y u := by
  obtain ⟨s, hs, hon⟩ := onChain_of_honest hclean hB hy h
  obtain rfl : Status.full = s := hs.resolve_left (by simp)
  change x ∈ Family.out (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)) .confirmed
  rw [out_confirmed_eq, List.mem_eraseDups, List.mem_flatMap]
  exact ⟨(B, .full), hon, mem_canonicalTxs_full hpos hx⟩

/-- **What is above FULL of a good builder's block has every available transaction below it**, in
the payload of an honest block. -/
theorem GoodBuilder.full (hclean : CleanRun r) {B : Beacon (Fintype.card V)}
    (h : GoodBuilder r.2 B) (hB : B ∈ HonestBlocks r) (hpos : B.slot ≠ 0)
    (hP : ∃ P : Envelope (Fintype.card V), P.Binds B id) {x : Tx} (hx : Available r.2 x B.slot)
    {z : Node} (hz : RunExtends r ⟨B.root, .full⟩ z) :
    ∃ A ∈ HonestBlocks r, A.slot ≠ 0 ∧ (∃ P : Envelope (Fintype.card V), P.Binds A id) ∧
      x ∈ Blocks.decodeTxs A.acPayload.bid.digest ∧ RunExtends r ⟨A.root, .full⟩ z := by
  rcases h x hx with h | h
  · obtain ⟨A, hA, h0, hP, hxA, hAB⟩ := h.full hclean hB
    exact ⟨A, hA, h0, hP, hxA, hAB.trans
      (.trans ⟨B, hB, .single ⟨B, hB, rfl, .inl ⟨rfl, rfl, by simp⟩⟩⟩ hz)⟩
  · exact ⟨B, hB, hpos, hP, h, hz⟩

end Consensus.EpbsGoldilocks

end
