module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.ClientStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.FGProjection

public section

/-! # Client-record provenance over any node run

The client record starts empty and changes only by recording an attestation the node signs.
These facts use no retention premise or Goldilocks AC operation.
-/

namespace Consensus.Goldilocks.Healing

open Node

variable {P : Params} {A : NodeAC P} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {proposer : Nat → Fin P.n} {H : Set (Fin P.n)} {sg : A.Msg → Fin P.n}
  {tr : RunTrace A} {ini : Fin P.n → A.State} {y : Fin P.n}

/-- **A record step under the cut law**: when every call at `(y, i)` obeys the cut law, the
record at `i + 1` is the record at `i` or records an attestation signed at `i`. -/
theorem record_step_of_cutLaw {law : OnBlockLaw P A.Payload} (y : Fin P.n) (i : Nat)
    (hlaw : ∀ c, tr.CallAt y i c →
      Node.CutStepWith law y (tr.time i) (tr.state y i) c (tr.post i)) :
    (tr.state y (i + 1)).record = (tr.state y i).record ∨
      ∃ att, tr.SignAt y i att ∧
        (tr.state y (i + 1)).record = (tr.state y i).record.recordAtt att := by
  by_cases hc : ∃ c, tr.CallAt y i c
  · obtain ⟨c, hc⟩ := hc
    have hlaw := hlaw c hc
    have hsucc := tr.state_succ_of_call hc
    cases c with
    | ac ℓ => exact Or.inl (by rw [hsucc]; exact hlaw.2.2.2)
    | fg ℓ =>
      rcases ℓ with ⟨B, _ | _⟩ | a' | ⟨C, _ | a'⟩
      · exact Or.inl (by rw [hsucc, hlaw.2])
      · exact Or.inl (by rw [hsucc]; exact hlaw.2.2.2)
      · exact Or.inl (by rw [hsucc]; exact hlaw.2.2)
      · exact Or.inl (by rw [hsucc, hlaw.2])
      · exact Or.inr ⟨a', ⟨C, hc⟩, hsucc ▸ (FG.Record.createAtt_some hlaw.1).2.1⟩
  · exact Or.inl (by rw [tr.state_succ_of_not fun c hc' => hc ⟨c, hc'⟩])

/-- An honest record changes only by recording an attestation signed at that cut. -/
theorem record_step_from (hrun : LocalRun proposer dg H sg tr ini) (hy : y ∈ H) (i : Nat) :
    (tr.state y (i + 1)).record = (tr.state y i).record ∨
      ∃ att, tr.SignAt y i att ∧
        (tr.state y (i + 1)).record = (tr.state y i).record.recordAtt att :=
  record_step_of_cutLaw y i fun c hc => hrun.cutLaw y hy i c hc

/-- Target, timeout and lock records have their actual earlier signing witnesses. -/
theorem client_record_origin_from (hrun : LocalRun proposer dg H sg tr ini) (hy : y ∈ H)
    (h r : Nat) (i : Nat) :
    ((tr.state y i).record.target h = some r ∨ r ∈ (tr.state y i).record.timeout h →
      ∃ k < i, ∃ att, tr.SignAt y k att ∧ att.h = h ∧ att.T = r) ∧
    ((tr.state y i).record.lock h = some r →
      ∃ k < i, ∃ att, tr.SignAt y k att ∧ att.fin = some (h, r)) := by
  induction i with
  | zero =>
    rw [Trace.state, hrun.init y hy]
    refine ⟨fun hx => ?_, fun hx => ?_⟩ <;> simp [Node.initWith, FG.Record.empty] at hx
  | succ i ih =>
    have lift {q : FG.Att P.n → Prop} : (∃ k < i, ∃ att, tr.SignAt y k att ∧ q att) →
        ∃ k < i + 1, ∃ att, tr.SignAt y k att ∧ q att :=
      fun ⟨k, hk, h⟩ => ⟨k, hk.trans (Nat.lt_succ_self i), h⟩
    rcases record_step_from hrun hy i with he | ⟨a, ⟨C, hc⟩, he⟩ <;> rw [he]
    · exact ⟨fun hx => lift (ih.1 hx), fun hx => lift (ih.2 hx)⟩
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨-, -, -, -, -, -, -, -, ht⟩ :=
        FG.Record.createAtt_some (hrun.cutLaw y hy i _ hc).1
      rcases (FG.Record.recordAtt_entry_iff ht.mp).1 hx with hx | hx
      · exact lift (ih.1 hx)
      · exact ⟨i, Nat.lt_succ_self i, a, ⟨C, hc⟩, hx⟩
    · dsimp only [FG.Record.recordAtt] at hx
      rcases hf : a.fin with _ | ⟨p₁, p₂⟩ <;> rw [hf] at hx
      · exact lift (ih.2 hx)
      dsimp only at hx
      rw [Function.update_apply] at hx
      split_ifs at hx with hh
      · cases Option.some.inj hx
        exact ⟨i, Nat.lt_succ_self i, a, ⟨C, hc⟩, by rw [hf, hh]⟩
      · exact lift (ih.2 hx)

/-- An honest signature is well formed at its signing cut. -/
theorem signAt_wellFormed_from (hrun : LocalRun proposer dg H sg tr ini) (hy : y ∈ H) {k : Nat}
    {att : FG.Att P.n} (hs : tr.SignAt y k att) : att.WellFormed := by
  obtain ⟨src, hc⟩ := hs
  have hcl := (hrun.cutLaw y hy k _ hc).1
  obtain ⟨h1, h2, h3⟩ := Goldilocks.Store.entry_input (Compose.fg_reachable hrun hy k)
    ((tr.state y k).fg.σ src.root).Th
  exact Compose.createAtt_wellFormed h1 h2 h3 hcl

end Consensus.Goldilocks.Healing

end
