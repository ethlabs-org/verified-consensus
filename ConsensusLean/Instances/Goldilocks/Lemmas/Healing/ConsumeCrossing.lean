module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ConsumeBase
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service

public section

/-! # Goldilocks Healing, HS.5: the pool facts of the mature crossing

Processed attestations stay in an honest node's attestation pool (`processed_att_retained`), and
an honest validator signs its own attestations (`signAt_val`). The crossing itself, part of HS.5's
consumption, is removed with HS.4 and HR.3 (retired, owner decision). -/

namespace Consensus.Goldilocks.Healing

/-! ## The pool of an honest node (any AC) -/

section Pool

variable {P : Params} {A : NodeAC P} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {H : Set (Fin P.n)} {sg : A.Msg → Fin P.n} {tr : RunTrace A} {proposer : Nat → Fin P.n}
  {ini : Fin P.n → A.State}

/-- An accepted block keeps the pool and adds its payload. -/
private theorem mem_onBlock {ACP : Type} {st st' : Store P ACP} {B : NodeBlock P ACP}
    (hB : st.onBlock B = some st') {a : FG.Att P.n}
    (h : a ∈ st.atts ∨ a ∈ B.fgPayload) : a ∈ st'.atts := by
  obtain ⟨pr, σ', -, -, -, -, -, rfl⟩ := Goldilocks.Store.onBlock_eq_some hB
  exact Goldilocks.Store.mem_addAtts
    (h.imp_left ((Goldilocks.Store.updateFinality_spec _ σ').2.2.1.symm ▸ ·))

/-- **The pool of an honest node only grows.** -/
private theorem atts_mono (h : Node.LocalRun proposer dg H sg tr ini)
    {y : Fin P.n} (hy : y ∈ H) {i j : Nat}
    (hij : i ≤ j) {a : FG.Att P.n} (ha : a ∈ (tr.state y i).fg.atts) :
    a ∈ (tr.state y j).fg.atts := by
  induction j, hij using Nat.le_induction with
  | base => exact ha
  | succ j _ ih =>
    rcases fg_step h hy j with he | ⟨B, -, hB⟩ | ⟨b, -, he⟩
    · rwa [he]
    · exact mem_onBlock hB (Or.inl ih)
    · exact he ▸ Goldilocks.Store.mem_onAttestation (Or.inl ih)

/-- A processed attestation is in the pool after the cut. -/
private theorem mem_atts_of_process (h : Node.LocalRun proposer dg H sg tr ini)
    {y : Fin P.n} (hy : y ∈ H)
    {k : Nat} {a : FG.Att P.n} (hp : tr.ProcessAttAt y k a) :
    a ∈ (tr.state y (k + 1)).fg.atts := by
  rcases hp with hc | ⟨B, hc, ha⟩
  · rw [tr.state_succ_of_call hc, (h.cutLaw y hy k _ hc).1]
    exact Goldilocks.Store.mem_onAttestation (Or.inr rfl)
  · rw [tr.state_succ_of_call hc]
    exact mem_onBlock (h.cutLaw y hy k _ hc).2.1 (Or.inr ha)

/-- Processed attestations persist in the honest node's durable attestation pool. -/
theorem processed_att_retained (h : Node.LocalRun proposer dg H sg tr ini)
    {y : Fin P.n} (hy : y ∈ H) {k j : Nat} {a : FG.Att P.n}
    (hp : tr.ProcessAttAt y k a) (hkj : k < j) : a ∈ (tr.state y j).fg.atts :=
  atts_mono h hy hkj (mem_atts_of_process h hy hp)

/-- An honest validator signs its own attestations. -/
theorem signAt_val (h : Node.LocalRun proposer dg H sg tr ini)
    {y : Fin P.n} (hy : y ∈ H) {k : Nat}
    {att : FG.Att P.n} (hs : tr.SignAt y k att) : att.val = y := by
  obtain ⟨src, hc⟩ := hs
  exact (FG.Record.createAtt_some (h.cutLaw y hy k _ hc).1).1

end Pool

end Consensus.Goldilocks.Healing

end
