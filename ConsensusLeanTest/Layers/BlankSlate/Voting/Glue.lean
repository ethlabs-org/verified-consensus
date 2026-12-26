module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Derive
public import ConsensusLeanTest.Layers.BlankSlate.Carry.Glue

@[expose] public section

/-! # What is left to show for a protocol of the voting family, and that it is enough

Three obligations that are stated for a whole protocol, because they are about how its parts work
together (`Lasting`, `Written`, `Followed`). With the laws of the parts they give the claims. -/

namespace Consensus.Slate.Voting

open Consensus.Slate.Carry

variable {V B : Type} [PartialOrder B] [OrderBot B]

namespace Protocol

variable (P : Protocol V B)

/-- **Locks last**: a lock written after `span` good slots is voted for by all ever after
(`RecoveryLaws`). Needed only for recovery after a bad start. -/
def Lasting : Prop := ∀ r, P.Follows r → RecoveryLaws P.span (P.sys r)

/-- **Locks are written on what was voted for**: a lock written while all votes extend `C` is on
one chain with `C`, also in an outage (`OutageLaws.written`). -/
def Written : Prop := ∀ r, P.Follows r → P.calm r → ∀ m e s C,
  (P.sys r).Outage P.span P.hold m e → s + 1 ≤ m → ∀ j,
    (∀ i, s < i → i ≤ max j (s + 1) → (P.sys r).AllVoteFor i C) →
      ∀ u X, (P.sys r).wrote u j X → OneChain C X

/-- **A lock of the kind is not given up** while all voters vote for its block
(`OutageLaws.kept`). Nothing to show for a kind that never gives up. -/
def Stays (K₀ : LockKind V B) : Prop := ∀ r, P.Follows r → P.calm r → ∀ v m C s, m + 2 ≤ s →
  s ≤ m + P.hold → (∀ t, m < t → t < s → (P.sys r).AllVoteFor t C) → K₀.binds r v m s C

/-- **An honest proposer is followed** (`LeadLaws`). -/
def Followed : Prop := ∀ r, P.Follows r → LeadLaws (P.sys r)

/-- The laws of the three parts. -/
structure Parts : Prop where
  counting : CountLaws P.counting
  proposing : ProposeLaws P.proposing
  kinds : ∀ K ∈ P.kinds, KindLaws K ∧ K.life ≤ P.life

end Protocol

variable {P : Protocol V B}

theorem Protocol.safeFromStart (hP : P.Parts) : P.SafeFromStart := fun _ h =>
  safeAt (stepLaws hP.counting hP.proposing h) (lockLaws hP.kinds h) fun h0 => absurd rfl h0

theorem Protocol.liveFromStart (hP : P.Parts) (hf : P.Followed) : P.LiveFromStart := fun r h =>
  liveAt (stepLaws hP.counting hP.proposing h) (lockLaws hP.kinds h) (fun h0 => absurd rfl h0)
    (hf r h)

theorem Protocol.safe (hP : P.Parts) (hl : P.Lasting) : P.Safe := fun r h _ =>
  safeAt (stepLaws hP.counting hP.proposing h) (lockLaws hP.kinds h) fun _ => hl r h

theorem Protocol.live (hP : P.Parts) (hl : P.Lasting) (hf : P.Followed) : P.Live := fun r h _ =>
  liveAt (stepLaws hP.counting hP.proposing h) (lockLaws hP.kinds h) (fun _ => hl r h) (hf r h)

theorem Protocol.survives (hP : P.Parts) {K₀ : LockKind V B} (hK₀ : K₀ ∈ P.kinds)
    (hc₀ : K₀.Complete P.span) (hh : K₀.life = P.hold) (hw : P.Written)
    (hb : P.Stays K₀ := by exact fun _ _ _ _ _ _ _ _ _ _ => True.intro) : P.Survives :=
  fun r h hcalm => Carry.survives (stepLaws hP.counting hP.proposing h) (lockLaws hP.kinds h)
    (outageLaws hP.proposing h hK₀ hc₀ hh (hb r h hcalm) (hw r h hcalm))

end Consensus.Slate.Voting

end
