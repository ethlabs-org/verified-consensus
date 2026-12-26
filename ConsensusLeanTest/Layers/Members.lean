module
public import ConsensusLeanTest.Layers.Chain.Problem
public import ConsensusLeanTest.Layers.Check.Occurs
public import ConsensusLeanTest.Layers.LongestChain.Proof
public import ConsensusLeanTest.Layers.Paper.Level
public import ConsensusLeanTest.Layers.Simplex.Proof
import ConsensusLeanTest.Layers.Check.All
import ConsensusLeanTest.Layers.Paper.Glue

public section

/-! # The three protocols of the generic layer

`Generic/Correct` says what a protocol can promise. Three protocols of different kinds use it, and
each is a full member of the model:

| | Goldilocks | Simplex | Longest chain |
| --- | --- | --- | --- |
| Kind | slots, votes and locks | rounds with quorums, no slots | a lottery, no votes |
| Ledgers | available and stable | final | available |
| `GoesOn` | yes | | yes |
| `SafeAgain` | yes | | yes |
| `LiveAgain` | yes | yes | yes |
| `Lasts` | yes | yes | yes |
| `NeverBack` | | yes | |
| What a node reads is one chain | proved in the level only | yes | by definition |

**What the table does not show.**
* The time to recover is fixed for Goldilocks and Simplex, and grows with the disturbance for the
  longest chain. But the luck that Goldilocks asks for counts all slots of the run, also those of
  the disturbance (`Chain.Lucky`), and that of the two others only later ones.
* The final ledger of Goldilocks is not here. `Finality/Level` says in its own words that it is
  accountable.
* Of an outage Goldilocks says something only for `k ≥ 2`.
* `Fit` and `CutShort` of `Generic/Correct` are claimed by none of the three. `Execution` uses
  `Fit`.

**They keep the generic layer honest.** What only suits Goldilocks cannot be said there, because the
other two could not claim it. So a change of the generic layer has to work for all three. It may not
pass by a weaker claim of one of them, by a copy of a generic definition for one of them, or by an
exception. The theorems below spell out each promise in the words of `Generic/Correct`, so that such
a change shows up here.

`scripts/boundaries.toml` keeps the generic layer from importing any protocol, and Simplex and the
longest chain from importing Goldilocks or each other. -/

namespace Consensus.Layers.Members

/-! ## Simplex -/

section
open Simplex
variable {V B Tx : Type} [PartialOrder B] [OrderBot B]

theorem simplex [Finite V] :
    (system V B Tx).Serves .final ∧
    (system V B Tx).Always .final (NeverBack Convict) ∧
    (system V B Tx).Always .final OneChain ∧
    (system V B Tx).Promises .final (LiveAgain Healthy Lucky pace) ∧
    (system V B Tx).Promises .final (Lasts .final Outage 1) :=
  ⟨rfl, neverBack, oneChain, live, lasts⟩

/-- **The whole claim, with the situations that occur**, holds for just these types: finitely many
validators, at least two, a transaction, and a tree of blocks with an infinite chain. -/
theorem simplex_claim : Claim V B Tx ↔
    Finite V ∧ Nontrivial V ∧ Nonempty Tx ∧ (∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a) ∧
      ∃ f : Nat → B, Endless f :=
  claim_iff
end

/-! ## The longest chain -/

section
open LongestChain
variable {V B Tx : Type} [PartialOrder B] [OrderBot B] (txs : B → Set Tx) {depth : Nat}

theorem longestChain (hd : 1 ≤ depth) : let S := system V B Tx txs depth
    S.Serves .available ∧
    S.Promises .available (GoesOn (fun r => Sleepy depth r.1 r.2) (Lucky depth) pace) ∧
    S.Promises .available (SafeAgain (fun r => Healthy depth r.1 r.2) (Lucky depth) pace) ∧
    S.Promises .available (LiveAgain (fun r => Healthy depth r.1 r.2) (Lucky depth) pace) ∧
    S.Promises .available (Lasts .available (fun r => Outage depth r.1 r.2) 0) :=
  ⟨rfl, goesOn _ _, safeAgain _ hd, liveAgain _ hd, lasts _ _⟩

/-- **The whole claim, with the situations that occur**, holds for just these types: at least two
nodes, and a tree of blocks, each with finitely many below it, with an infinite chain that has a
transaction in it. -/
theorem longestChain_claim (hd : 1 ≤ depth) : Claim V B Tx txs depth ↔
    Nontrivial V ∧ Tree B ∧ ∃ f : Nat → B, Endless f ∧ ∃ n, (txs (f n)).Nonempty :=
  claim_iff hd
end

/-! ## Goldilocks, on its simplest level -/

section
open Chain
variable {V B Item : Type} [Finite V] [PartialOrder B] [OrderBot B] {k : Nat}

theorem goldilocks (I : Intake V B (Plain.Run V B) Item) :
    let S := Chain.system (fun r : Plain.Run V B => r.Follows (Paper.goldilocks V B k))
      (fun r => r.outcome (Paper.goldilocks V B k)) I
    let o := fun r : Plain.Run V B => r.outcome (Paper.goldilocks V B k)
    S.Serves .available ∧ S.Serves .stable ∧
    S.Promises .available (GoesOn (Sleepy o I) Lucky (pace k)) ∧
    S.Promises .available (SafeAgain (Healthy o I) Lucky (pace k)) ∧
    S.Promises .available (LiveAgain (Healthy o I) Lucky (pace k)) ∧
    S.Promises .stable (Lasts .available (Out o k k) 5) :=
  have h := Paper.problem I (paper_ok (V := V) (B := B) (k := k))
  ⟨h.serves.1, h.serves.2, h.goesOn, h.safeAgain trivial, h.liveAgain trivial, h.lasts⟩

/-- Its situations occur, so these promises are not empty. -/
theorem goldilocks_occurs (hk : 2 ≤ k) : let P := Paper.goldilocks (Fin 5) Occurring.Blk k
    Occurs (fun r : Plain.Run (Fin 5) _ => r.Follows P) (fun r => r.outcome P)
      Occurring.intake k k :=
  Occurring.paper_occurs hk
end

end Consensus.Layers.Members
end
