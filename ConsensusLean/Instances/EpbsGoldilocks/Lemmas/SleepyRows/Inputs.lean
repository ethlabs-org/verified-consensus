module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSubset

/-! # What the sleepy rows take from other lanes

`SleepyRowInputs` collects frozen fields verbatim: the anchored frames, the two fields of
the Sleepy invariant and the sleepy service. `SleepyReadInputs` states what inclusion needs beyond
the invariant: the deadline replay inputs of a held proposal. -/

public section

namespace Consensus.EpbsGoldilocks

variable (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V]

/-- What the sleepy rows take from other lanes, each field verbatim: the `frames`,
`EventSafety`, `Extension` and `OutputProvenance` fields of `SleepyLayer1` and
`RegimeService.sleepy`. -/
structure SleepyRowInputs : Prop where
  frames : ∀ (r : (epbsSystem ep V).Run), RunSleepy r → AnchoredFrames r
  service : ∀ (r : (epbsSystem ep V).Run), (epbsSystem ep V).Valid r →
    ¬ (epbsSystem ep V).Excuse r → (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal
    (epbsContract ep) r →
    ACServiceBefore r r.2.horizon
  EventSafety : ∀ (r : (epbsSystem ep V).Run), RunSleepy r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ i x y, i ≤ r.2.events.length →
    EventWithin r i x → EventWithin r i y → CompatibleNodes r x y
  Extension : ∀ (r : (epbsSystem ep V).Run), RunSleepy r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ y i j, i ≤ j → ReadyCut r y i → ReadyCut r y j →
    RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j)
  OutputProvenance : ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ y i, HonestCut r y i →
    let c := confirmedReadAtCut r y i
    let L := Reads.atCut r y i
    (∃ B ∈ L.node.fg.tree, B.root = c.root) ∧
      (Anchored r i c ∨ RunExtends r c ⟨L.node.fg.F.root, .pending⟩)

variable {ep V}

theorem SleepyRowInputs.of_layer1 (h : AnyRule.SleepyLayer1 ep V) (s : AnyRule.RegimeService ep V) :
    SleepyRowInputs ep V :=
  ⟨h.frames, s.sleepy, h.EventSafety, h.Extension, h.OutputProvenance⟩

variable (ep V) in
/-- **The deadline replay inputs of a held proposal** (`DeadlineCastInputsSubset`), for every
proposal after the start of a sleepy run whose proposer is ready at its slot start and honest one
delay later: the proposer's old tree is included in the caster's, with the walk-set condition on the
caster's extra old blocks. Tree equality is not available: a faulty validator can show the caster
alone a late block of an old slot. -/
structure SleepyReadInputs : Prop where
  deadlineCast : ∀ (r : (epbsSystem ep V).Run) (st : Start), SleepyFrom r st →
    ACService r st.gst r.2.horizon →
    ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B → st.slot < B.slot →
    ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
    r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
    DeadlineCastInputsSubset r i B

end Consensus.EpbsGoldilocks

end
