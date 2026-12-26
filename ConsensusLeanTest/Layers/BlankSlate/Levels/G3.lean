module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G1
public import ConsensusLeanTest.Layers.BlankSlate.Finality.Fixed

@[expose] public section

/-! # G3. Goldilocks with finality

Finality is added to G1: a run of the available chain, a record of finality with two thirds of a
fixed set as quorum, and one rule that links them. The text of G1 is not touched and does not
mention finality. -/

namespace Consensus.Slate.G3

open Consensus.Slate.Voting Consensus.Slate.Finality Consensus.Slate.Carry

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The rules**: those of the available chain, those of finality, and the link. -/
structure Follows (k : Nat) (r : Run V B) (f : Record V B) (honest : Set V) : Prop where
  chain : (G1.paper V B k).Follows r
  finality : f.Rules fixed
  /-- **Honest validators vote to leave a height only with blocks they are locked on.** -/
  fromLocks : ∀ b h T, ∀ v ∈ honest, (v, h, T) ∈ f.leaving b → ∃ s, r.locked v s T

/-- **Accountable safety**, on any network and with any number of faults. -/
def Accountable : Prop := ∀ f : Record V B, f.Rules fixed → f.Accountable fixed

/-- **Finality never leaves the confirmed chain**, also through an outage, if more than a third of
the validators are honest. -/
def Agrees (k : Nat) : Prop := ∀ r f honest, Follows V B k r f honest →
  3 * honestᶜ.ncard < 2 * Nat.card V → ∀ m e v s C, ((G1.paper V B k).sys r).Outage k k m e →
    s + k + 1 ≤ m → ((G1.paper V B k).sys r).Confirms v s C →
      ∀ b p, f.final b = some p → OneChain C p.2

end Consensus.Slate.G3

end
