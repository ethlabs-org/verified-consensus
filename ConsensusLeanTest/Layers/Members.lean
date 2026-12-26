module
public import ConsensusLeanTest.Layers.Chain.Problem
public import ConsensusLeanTest.Layers.Check.Occurs
public import ConsensusLeanTest.Layers.LongestChain.Runs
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
| `SafeAgain` | yes | safe at all times instead | yes |
| `LiveAgain` | yes | yes | yes |
| `Lasts` | yes | yes | yes |
| `NeverBack` | | yes, and nobody honest is convicted | |
| `CutShort` | yes | yes | yes |
| `NoneInvented` | yes | yes | yes |
| `Shown.Sound` | yes | yes | yes |
| `OccursPast`: others fail | yes | yes | yes, if the depth is at least 4 |

Each says in its claim for which paces its situations occur.

**What the table does not show.**
* The time to recover is fixed for Goldilocks and Simplex, and grows with the disturbance for the
  longest chain.
* The final ledger of Goldilocks is not here. `Finality/Level` says in its own words that it is
  accountable.
* Of an outage Goldilocks says something only for `k ≥ 2`.
* The runs that show `Lasts.Occurs` lose no message in the outage for Simplex and the longest chain:
  the definition does not ask for a loss. `LongestChain/OutageRun` has a run with losses.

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

theorem simplex [Finite V] : let S := system V B Tx
    S.Serves .final ∧ S.CutShort ∧ (∀ r, S.Rules r → (S.shown r).Sound) ∧
    S.Always .final (NeverBack Convict) ∧
    (∀ r, S.Rules r → ∀ u i v j, Offenders r u i v j ⊆ r.faulty) ∧
    S.Always .final (fun r f => 3 * r.faulty.ncard < Nat.card V → (S.shown r).Safe f 0) ∧
    S.Promises .final (LiveAgain Healthy Lucky pace) ∧
    S.Promises .final (Lasts .final Outage 1) ∧
    S.Always .final (fun r f => (S.shown r).NoneInvented (Planted r) f) :=
  ⟨rfl, cutShort, fun r _ => sound r, neverBack, fun _ hr => offenders hr, always_safe, live, lasts,
    noneInvented⟩

/-- **The whole claim, with the situations that occur**, for the types that its text names: finitely
many validators, at least four, a transaction, and blocks that form a tree with an infinite chain
from genesis, each block right above the last. -/
theorem simplex_claim [Nonempty Tx] (hV : 4 ≤ Nat.card V)
    (tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a) {f : Nat → B} (hf : Endless f) :
    Claim V B Tx :=
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  claim hV tree hf
end

/-! ## The longest chain -/

section
open LongestChain
variable {V B Tx : Type} [PartialOrder B] [OrderBot B] {depth : Nat}

theorem longestChain (hd : 1 ≤ depth) : let S := system V B Tx depth
    S.Serves .available ∧ S.CutShort ∧ (∀ r, S.Rules r → (S.shown r).Sound) ∧
    S.Promises .available (GoesOn (fun r => Sleepy depth r.1 r.2) (Lucky depth) pace) ∧
    S.Promises .available (SafeAgain (fun r => Healthy depth r.1 r.2) (Lucky depth) pace) ∧
    S.Promises .available (LiveAgain (fun r => Healthy depth r.1 r.2) (Lucky depth) pace) ∧
    S.Promises .available (Lasts .available (fun r => Outage depth r.1 r.2) 0) ∧
    S.Always .available (fun r f => (S.shown r).NoneInvented (Planted r.1 r.2) f) :=
  ⟨rfl, cutShort, fun r _ => sound r, goesOn _, safeAgain hd, liveAgain hd, lasts _,
    noneInvented⟩

/-- **The whole claim, with the situations that occur**, for the types that its text names: at least
two nodes, a transaction, and blocks that form a tree, each with finitely many below it, with an
infinite chain from genesis. -/
theorem longestChain_claim [Nontrivial V] [Nonempty Tx] (ht : Tree B) {f : Nat → B}
    (hf : Endless f) : Claim V B Tx depth :=
  claim ht hf
end

/-- **There are such blocks, and some of them conflict**: a chain with a fork at genesis. So the
claims of both say something about safety. -/
theorem blocks : let f := Occurring.Blk.on
    Simplex.Endless f ∧ LongestChain.Endless f ∧ LongestChain.Tree Occurring.Blk ∧
      ¬ (f 1 ≤ .off ∨ .off ≤ f 1) := by
  have h : Simplex.Endless Occurring.Blk.on := ⟨rfl, fun n =>
    ⟨lt_of_le_not_ge (Nat.le_succ n) (Nat.not_succ_le_self n), fun c h1 h2 => by
      cases c with
      | on m => exact absurd (Nat.lt_of_not_le h1.not_ge) (Nat.not_lt.2 (Nat.le_of_lt_succ
          (Nat.lt_of_not_le h2.not_ge)))
      | off => exact h2.le⟩⟩
  refine ⟨h, h, ⟨fun a b c => Occurring.Blk.tree a b c, fun b => ?_⟩, fun h => h.elim nofun id⟩
  refine ((Set.finite_Iic (match b with | .on n => n | .off => 0)).image Occurring.Blk.on).subset
    fun a (ha : a < b) => ?_
  cases a with
  | on m =>
    refine ⟨m, ?_, rfl⟩
    cases b with | on n => exact le_of_lt ha | off => exact (le_of_lt ha).le
  | off => cases b with | on n => exact (le_of_lt ha).elim | off => exact absurd ha (lt_irrefl _)

/-! ## Goldilocks, on its simplest level -/

section
open Chain
variable {V B Item : Type} [Finite V] [PartialOrder B] [OrderBot B] {k : Nat}

theorem goldilocks (I : Intake V B (Plain.Run V B) Item) :
    let S := Chain.system (fun r : Plain.Run V B => r.Follows (Paper.goldilocks V B k))
      (fun r => r.outcome (Paper.goldilocks V B k)) Plain.Run.leaders I
    let o := fun r : Plain.Run V B => r.outcome (Paper.goldilocks V B k)
    S.Serves .available ∧ S.Serves .stable ∧ S.CutShort ∧
    (∀ r, S.Rules r → (S.shown r).Sound) ∧
    (∀ s, S.Always s fun r f =>
      (S.shown r).NoneInvented (Planted o Plain.Run.leaders I r.1) f) ∧
    S.Promises .available (GoesOn (Sleepy o I) Lucky (pace k)) ∧
    S.Promises .available (SafeAgain (Healthy o I) Lucky (pace k)) ∧
    S.Promises .available (LiveAgain (Healthy o I) Lucky (pace k)) ∧
    S.Promises .stable (Lasts .available (Out o k k) 5) :=
  have h := Paper.problem I (paper_ok (V := V) (B := B) (k := k))
  ⟨h.serves.1, h.serves.2, h.cutShort, h.sound, h.noneInvented, h.goesOn,
    h.safeAgain trivial, h.liveAgain trivial, h.lasts⟩

/-- Its situations occur, so these promises are not empty. -/
theorem goldilocks_occurs (hk : 2 ≤ k) : let P := Paper.goldilocks (Fin 5) Occurring.Blk k
    Occurs (fun r : Plain.Run (Fin 5) _ => r.Follows P) (fun r => r.outcome P) Plain.Run.leaders
      (Occurring.intake Plain.Run.vote) k k :=
  Occurring.paper_occurs hk
end

end Consensus.Layers.Members
end
