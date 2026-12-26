module
public import ConsensusLeanTest.Layers.Slots.TodayRunRecovery

@[expose] public section

/-! # Transactions get in once today's engine has recovered: the statement

`EngineRecovers` says that a sole honest leader gets its block confirmed. Here is what this gives
users: within `X` slots some block brings all their transactions, and every node confirms it.
`EngineLive` does not say who proposed the block.

The reason is that a leader comes in every `X` slots, and that it is the only one. `LedOn` asks that
every key that the proposer role of the slot selects is honest and ready, and today the role selects
one key. The leader stays honest until the votes of its slot are cast, so no second block of the
slot turns up before. Its block has all transactions that it has. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- **The transaction is on the chain of the block**: the block or one below it holds it. -/
def HoldsTx (b : Name S rho hn) (x : Tx) : Prop :=
  ∃ a B, Below S rho hn a b ∧ Is S rho hn a B ∧ x ∈ decodeTxs B.input

/-- **After recovery transactions get in within a bounded time.** The run is healthy, and leaders
come until its end, as in today's `healthyLive`. Let users give a transaction to some honest node
that is awake, by the start of slot `s`. Then there is a block of one of the next `X` slots that has
all such transactions on its chain, and every node that is awake in slot `s + X` or a later slot
confirms this block when it counts the slot. So a transaction waits for at most `4 X + 10` delays:
4 until the next slot starts, `4 X` for the leader and 6 for the count.

This is about what nodes confirm when they count. What they show to users can be less
(`layers/OUTPUT.md`). -/
def EngineLive (on : Bool := false) : Prop := ∀ (A : ContractAssumptions S)
  (X : (goldilocksAdvert A).Idx) (gst W : Time) (s₀ : Nat), Clean S rho on → 4 * E.ΔAC ≤ W →
    LedRun S rho A X gst s₀ →
    LedOn (shapeLeaders S) (goldilocksAdvert A) rho .available X
      (readyFrom (goldilocksAdvert A) rho gst) rho.horizon →
      ∃ _ : Ordered S rho hn, let r := healthyRun S rho hn A W on
        let o := outcomeOf on r
        ∃ a, InTime S rho A X gst s₀ a on ∧ RecoveredFrom on r a ∧
          ∀ s ≥ a, time E (4 * (s + (X.1 : Nat)) + 6) ≤ rho.horizon →
            ∃ b, s < (text S rho hn).slot b ∧ (text S rho hn).slot b ≤ s + (X.1 : Nat) ∧
              (∀ x, rho.point.SubmittedToSome x (time E (4 * s)) → HoldsTx S rho hn b x) ∧
                ∀ n ≥ s + (X.1 : Nat), time E (4 * n + 6) ≤ rho.horizon →
                  ∀ v ∈ o.awake n, o.confirms v n b

end Consensus.Layers.Slots.TodayRun
end
