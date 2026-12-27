module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSubset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry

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

/-- **A held proposal of a Sleepy run**: `B`, of a slot after the start, is proposed at event `i` of
a Sleepy run served through its horizon, by a proposer ready at its slot start and honest one delay
later. -/
structure SleepyProposal (r : (epbsSystem ep V).Run) (st : Start) (i : Nat)
    (B : Beacon (Fintype.card V)) : Prop where
  run : SleepyFrom r st
  service : ACService r st.gst r.2.horizon
  proposed : Proposed ep r i B
  after : st.slot < B.slot
  ready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i)
  hold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC)

/-- The proposer of a held proposal is honest one delay after its slot start. -/
theorem SleepyProposal.honest {r : (epbsSystem ep V).Run} {st : Start} {i : Nat}
    {B : Beacon (Fintype.card V)} (h : SleepyProposal r st i B) : HonestProposal r i B :=
  ⟨h.proposed, proposed_evtTime h.proposed ▸ h.hold⟩

/-- The read of `C`'s proposer at its slot start, in event `i`. -/
noncomputable abbrev proposerRead (r : (epbsSystem ep V).Run) (i : Nat)
    (C : Beacon (Fintype.card V)) :=
  proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)

/-- The erased frame of the proposer's read. -/
noncomputable abbrev proposerFrame (r : (epbsSystem ep V).Run) (i : Nat)
    (C : Beacon (Fintype.card V)) :=
  eraseFrame (Goldilocks.Node.frame (proposerRead r i C).node)

/-- The proposer reads the frame of its cut before the proposal. -/
theorem proposerFrame_eq {r : (epbsSystem ep V).Run} {i s : Nat} {C : Beacon (Fintype.card V)}
    (hs : C.slot = s + 1) :
    proposerFrame r i C =
      eraseFrame (Goldilocks.Node.frame (Reads.atCut r (r.2.key C.proposer) i).node) := by
  change eraseFrame (proposalRead ep r i _ (4 * r.1.ΔAC * C.slot)).node.fg.toFrame = _
  rw [hs, show 4 * r.1.ΔAC * (s + 1 : Nat) = slotStart r (s + 1) from rfl,
    proposalRead_fg_eq_atCut]
  rfl

/-- **The proposer's read covers a node `x`**: `x`'s block is an old block of its frame, and a set
of the participants of its view, each an equivocator, a supported extender of `x`, or honest at
the proposal with every held ballot above `x`, outnumbers the participants outside it or
equivocating. -/
structure ProposerViewCover (r : (epbsSystem ep V).Run) (i : Nat) (C : Beacon (Fintype.card V))
    (x : Node) : Prop where
  frame : ∃ B ∈ (proposerFrame r i C).tree, B.root = x.root ∧ B.slot < C.slot ∧
    (x.status ≠ .pending → B.slot + 1 < C.slot)
  votes : let sp := Family.params (proposerRead r i C)
    let W := AC.views sp (eraseState (proposerRead r i C).node.ac) (proposerFrame r i C)
      (4 * r.1.ΔAC * C.slot) true
    ∃ S : Finset (Fin sp.n), (∀ k ∈ S, k ∈ W.participants ∧
        (1 < (W.held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
          (∃ a ∈ W.held, a.signer = k ∧ a ∈ W.support ∧
            Extends (proposerFrame r i C) x a.target) ∨
          (r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * C.slot) ∧
            ∀ a ∈ W.held, a.signer = k → RunExtends r x a.target))) ∧
      (W.participants.filter fun k => k ∉ S ∨
        1 < (W.held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card

end Consensus.EpbsGoldilocks

end
