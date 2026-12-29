module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Certificates
public import ConsensusLeanLayers.Slots.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
public import ConsensusLean.Spec.Dynamic.Correct
public import ConsensusLeanLayers.Combined.TodayEpbsBacked
public import ConsensusLeanLayers.Finality.ByChain
public import ConsensusLeanLayers.Slots.EpbsRunObligations
public import ConsensusLeanLayers.Slots.EpbsRunRecovery

@[expose] public section

/-! # Runs of today's ePBS engine, for any quorum rule: the statements

**`Faithful` says nothing about the quorum rule.** The rule is the engine's own: the chain of a
block says which votes its next block takes for enough (`tested`). What the proofs need of faulty
validators is a premise of each situation, and it counts no validators:

* sleepy, and through an outage: when an honest node is the first to accept a block, those who are
  faulty then are no quorum for it (`NoneAlone`);
* healthy: also, those who are honest when an honest node proposes are a quorum for its block, and
  no chain leaves a height with another block than the one that is finalized there (`Quorate`).

**There is no condition on validators who left.** The faulty ones matter at the moment when a block
is first accepted, and only by the sets that test this block. Who turns faulty after the last block
that his set tests is never counted. While he is honest he has to stay awake, as `Service`
asks of everybody until the run has healed.

**Nor is there a bound on offenders.** `Quorate` gives instead that no chain decided on another
block where one is finalized (`EngineSole`). -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus Consensus.Model Consensus.Blocks EpbsGoldilocks FGProjection.RunCuts TodayEpbs
  Goldilocks Finality

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  (r : (epbsSystem ep V).Run)

/-- **Those who are faulty decide nothing alone**, at the moment when a block comes into use. -/
def NoneAlone : Prop :=
  FaultyFail (runTrace r.2 Fintype.card_pos) (honestAt r.2) r.2.horizon

/-- **What a healthy run needs of its quorums.** Until time `till` the honest are enough. -/
structure Quorate (till : Time := r.2.horizon) : Prop where
  faulty : FaultyFail (runTrace r.2 Fintype.card_pos) (honestAt r.2) r.2.horizon
  pass : HonestPass (runTrace r.2 Fintype.card_pos) (honestAt r.2) till
  /-- The certificates in any two stores that honest nodes had agree. -/
  agree : ∀ {y z i j}, HonestCut r y i → HonestCut r z j →
    (Reads.atCut r y i).node.fg.CertsAgreeWith (Reads.atCut r z j).node.fg
  entry : SameEntry (runTrace r.2 Fintype.card_pos) (honestAt r.2) r.2.horizon

/-- Who is honest at the end of step `T`. -/
def honestBy (T : Nat) : Set V := {v | r.2.point.HonestAt v (time r T)}

variable {r} in
/-- **The votes of `S` are enough for the next block after `X`**, by the engine's rule. Both ways to
go on after a block, with its payload and without, have the chain of the block, so the same rule. -/
def tested (X : Spot r) (S : Set V) : Prop := Reading.tested X.block S

/-- **The quorum rule of the engine**, read off its chains: enough voted for a block, if some chain
counted these votes as a quorum (`Record.byChain`). -/
abbrev counts [Ordered r] : Spot r → Set V → Prop := (record r).byChain tested

/-- **A healthy run with leaders, whatever its quorum rule**: as `LedRun`, without a word on how
many are faulty. Everybody honest is awake until time `till`, which is not before the heal point.
Later nodes may sleep (`Service`). -/
structure ServiceRun (X : ℕ+) (gst : Time) (s₀ : Nat) (till : Time) : Prop where
  timeout : ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout
  service : Service (epbsAdvert ep) r.2 (lookAhead r) gst till
  led : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .available X
    (readyFrom (epbsAdvert ep) r.2 gst) (healFrom (epbsAdvert ep) r.2 .available X gst)
  reached : healFrom (epbsAdvert ep) r.2 .available X gst ≤ till
  ready : readyFrom (epbsAdvert ep) r.2 gst ≤ time r (4 * s₀)
  first : time r (4 * s₀) < readyFrom (epbsAdvert ep) r.2 gst + 4 * r.1.ΔAC

/-- **A run of the engine is a run on paper for the rule of its chains**, and its payload committees
follow the rules of `Combined/TodayEpbsMembers`.

Somebody has to be honest to the end. A node that turns faulty stands still here, with the blocks
that it had. But the blocks of the run are those that an honest node held. If nobody is honest at
any time, these are none, not even genesis, and then the statement is false. In every certified
situation somebody is honest. -/
def EngineBacked : Prop := ∀ c W η : Time, Faithful r → (honest r).Nonempty → NoneAlone r →
  4 * r.1.ΔAC ≤ W → (η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) → ∃ _ : Ordered r,
    let R := run r c W η
    let Φ := fun v t => (knows r v t).limits (record r)
    let G := TodayEpbsQuick.protocol slot Slots.Name.root ep.k ep.c (committee r c W η) Φ R (mail r)
      (quick r)
    TodayEpbsQuick.BackedRuns ep.k ep.c (committee r c W η) slot Slots.Name.root R (mail r)
        (record r) justified (knows r) (counts r) (quick r) ∧
      Reports slot Slots.Name.root Φ R (mail r)
          (TodayEpbsQuick.memberLocks ep.k ep.c (committee r c W η) Φ G.ballot R (quick r))
          (members r c W η) ∧
        ∀ s, (params r).committeeSize = (committee r c W η s).ncard

/-- **Finality does not rule itself out.** This takes the place of few offenders. -/
def EngineSole : Prop := ∀ till, Faithful r → Quorate r till → ∀ _ : Ordered r,
  (record r).Sole justified (counts r)

end Consensus.Layers.Slots.EpbsRun
end
