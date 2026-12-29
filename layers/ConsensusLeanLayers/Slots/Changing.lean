module
public import ConsensusLeanLayers.Execution.ModelChanging
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Fresh

@[expose] public section

/-! # A validator set that changes, for both engines: what a healthy run owes

Of the guarantees in `Execution/ModelChanging` two are about requests to change the set: they become
final, and they take effect by a deadline. The second follows from what a healthy run does for
finality, and from the rule that counts votes. So it is stated once, for every protocol whose state
shows a Goldilocks node (`Host`), and each engine owes only `LeadersFinal`.

* **A request becomes final** with the block that carries it. In Goldilocks the leaders' blocks do
  (`Carries`). In ePBS only payloads do, so there it takes a good slot (`ChangingEpbsProof`).
* **It takes effect** after a few rounds of finality, each on the chain of the one before. How many,
  the rule says (`Mechanism.Settles`): with dynasties it is three. A round is a window of leaders:
  the chain gains three heights between the first and the last of them, and so has finalized the
  first when it reaches the third. A second window makes this chain final itself.

What the rule has to ensure is `Mechanism.HandsOver` and `Mechanism.Settles`, both without a run. -/

namespace Consensus.Layers.Slots.Changing

open Consensus Consensus.Model Goldilocks Goldilocks.TableRule

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V}

/-- **Leaders' blocks become final** from the heal point on. `led B` says that `B` is the block of
an honest leader. -/
structure LeadersFinal (K : Advert) (N : Host F (pubOf E)) (rho : Run F E) (i : K.Idx) (gst : Time)
    (led : N.A.Blk → Prop) : Prop where
  /-- Whenever somebody asks, a window of leaders comes within the latency, and all ready nodes have
  finalized the first of its blocks by then. -/
  windows : FinalWindows (delays rho K.params.catchUp) N rho (healFrom K rho .final i gst)
    (K.params.latency .final i) led
  /-- Every leader builds on the leaders before it. -/
  chained : healFrom K rho .final i gst + delays rho (K.params.latency .final i) ≤ rho.horizon →
    Chained N rho (healFrom K rho .final i gst) led

/-- **Leaders carry transactions**: a leader is ready when its slot begins, and puts in its block
all that it has then. So it is in Goldilocks. In ePBS payloads carry them. -/
def Carries (K : Advert) (N : Host F (pubOf E)) (rho : Run F E) (led : N.A.Blk → Prop) : Prop :=
  ∀ B, led B → N.P.slotTime B.slot ≤ rho.horizon → ∃ k : Fin (Fintype.card V),
    rho.point.Ready (delays rho K.params.catchUp) (rho.key k) (N.P.slotTime B.slot) ∧
      Blocks.decodeTxs B.input = mempool rho.inbox (rho.key k) (N.P.slotTime B.slot)

/-- The deadline of a rule that settles in `n` rounds: `n + 1` final latencies. -/
abbrev lag (n : Nat) (K : Advert) (i : K.Idx) : Nat := (n + 1) * K.params.latency .final i

end Consensus.Layers.Slots.Changing
end
