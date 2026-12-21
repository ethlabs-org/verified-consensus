module
public import ConsensusLean.Dynamic.Spec.Membership

@[expose] public section

/-! # DRAFT: correctness with validator-set changes

A protocol supplies the chains its nodes hold and one function from a chain to the request
histories that its finality tables apply. The FG quorum rule is defined from that function, so a
protocol cannot report one table and count with another. The problem fixes what a history weighs
(`members`), which chains the fault budget covers (all that honest nodes hold) and when a request
is owed. -/

namespace Consensus.Valset.Draft
noncomputable section
open Classical
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The validator-set part of a protocol, as functions of its states and blocks. -/
structure Mechanism (S : System V) where
  Blk : Type
  /-- The transactions that a block carries for the validator set. -/
  carries : Blk → List Tx
  proposer : S.Run → Blk → V
  key : S.Run → Slot V ≃ V
  /-- Every chain in the node's store. -/
  held : S.Run → V → Nat → Set (List Blk)
  adopted : S.Run → V → Nat → List Blk
  final : S.Run → S.schema.Id → V → Nat → List Blk
  /-- The histories applied by the tables that the child of a chain is tested with. -/
  tables : List Blk → List (List Tx)

variable {S : System V} (M : Mechanism S)

namespace Mechanism

/-- The weights of a request history. -/
def weigh (r : S.Run) (H : List Tx) : Weight V :=
  pull (M.key r) (members (H.map (Entry.request · 0)))

/-- An honest node holds `c` at cut `i`. -/
def Holds (r : S.Run) (v : V) (i : Nat) (c : List M.Blk) : Prop :=
  i ≤ (S.trace r).cuts ∧ (S.pt r).HonestAt v ((S.trace r).cutTime i) ∧ c ∈ M.held r v i

/-- The node tests a child of `c` at cut `i`: that child is new in its store. -/
def Tests (r : S.Run) (v : V) (i : Nat) (c : List M.Blk) : Prop :=
  ∃ b, M.Holds r v i (c ++ [b]) ∧ c ++ [b] ∉ M.held r v (i - 1)

/-- Healthy budget: on every chain an honest node holds, each table has positive weight, less
than `β` of it faulty by the horizon. -/
def Budget (β : ℚ) (r : S.Run) : Prop :=
  ∀ v i c, M.Holds r v i c → ∀ H ∈ M.tables c, 0 < total (M.weigh r H) ∧
    (mass (M.weigh r H) ((S.pt r).faultyAt (S.pt r).horizon) : ℚ) < β * total (M.weigh r H)

/-- Sleepy and outage budget, charged at the test with look-ahead `W`: in one of the tables the
faulty have less than two thirds. A table without weight passes no quorum and satisfies this. -/
def NoFaultyQuorum (W : Time) (r : S.Run) : Prop :=
  ∀ v i c, M.Tests r v i c → ∃ H ∈ M.tables c, total (M.weigh r H) = 0 ∨
    3 * mass (M.weigh r H) ((S.pt r).faultyAt ((S.pt r).lookAhead W ((S.trace r).cutTime i))) <
      2 * total (M.weigh r H)

/-- A request from outside the protocol: submitted to a node, or put on a held chain by a
faulty proposer. -/
def Known (r : S.Run) (x : Tx) : Prop :=
  (∃ v t, x ∈ (S.pt r).submit v t) ∨ ∃ v i c b, M.Holds r v i c ∧ b ∈ c ∧ x ∈ M.carries b ∧
    M.proposer r b ∈ (S.pt r).faultyAt (S.pt r).horizon

/-- The budget of the environment alone: `Budget` for every history of known requests that omits
none submitted `D` before (after `start`), in any order. It reads no table. -/
def OutsideBudget (β : ℚ) (r : S.Run) (start D : Time) : Prop :=
  ∀ t H, 0 ≤ t → t ≤ (S.pt r).horizon → H.Nodup → (∀ x ∈ H, M.Known r x) →
    (∀ x s, (S.pt r).SubmittedToSome x s → max s start + D ≤ t → x ∈ H) →
    0 < total (M.weigh r H) ∧
      (mass (M.weigh r H) ((S.pt r).faultyAt (S.pt r).horizon) : ℚ) < β * total (M.weigh r H)

/-- Two honest final reads agree, or both chains are certified past their fork with one common
table of positive weight, and the two readers' own views convict `α` of it. -/
def Accountable (r : S.Run) (α : ℚ) (g : S.schema.Id) : Prop :=
  ∀ u i v j, i ≤ (S.trace r).cuts → j ≤ (S.trace r).cuts →
    (S.pt r).HonestAt u ((S.trace r).cutTime i) → (S.pt r).HonestAt v ((S.trace r).cutTime j) →
    Compatible ((S.trace r).read g u i) ((S.trace r).read g v j) ∨
    ∃ H k l, H ∈ M.tables ((M.final r g u i).take k) ∧ H ∈ M.tables ((M.final r g v j).take l) ∧
      ¬ (M.final r g u i).take (k + 1) <+: M.final r g v j ∧
      ¬ (M.final r g v j).take (l + 1) <+: M.final r g u i ∧
      0 < total (M.weigh r H) ∧ α * (total (M.weigh r H) : ℚ) ≤
        mass (M.weigh r H) (convicted (S.convicts r) (S.view r u i ∪ S.view r v j))

/-- `x` is applied by every table of every reader ready from `T` on. -/
def AppliedFrom (c : Time) (r : S.Run) (x : Tx) (T : Time) : Prop :=
  ∀ v i, i ≤ (S.trace r).cuts → T ≤ (S.trace r).cutTime i →
    (S.pt r).Ready c v ((S.trace r).cutTime i) →
    M.tables (M.adopted r v i) ≠ [] ∧ ∀ H ∈ M.tables (M.adopted r v i), x ∈ H

end Mechanism

/-- What validator-set changes add to the static property table. The table itself is the static
one, with `Budget` added to its healthy rows, `NoFaultyQuorum` to its sleepy and outage rows, and
`Accountable` in place of the count. `effect` and `settle` are public, in units of `ΔAC`. -/
structure Changes {Prog : Type} (X : Progress S Prog) (K : Contract Prog)
    (effect settle : K.Idx → Nat) : Prop where
  /-- No table applies a request that the protocol made up. -/
  provenance : S.Holds (fun _ => True) fun r => ∀ v i c, M.Holds r v i c →
    ∀ H ∈ M.tables c, ∀ x ∈ H, M.Known r x
  /-- The final read contains every request on its chain. -/
  reads : S.Holds (fun _ => True) fun r => ∀ g v i, i ≤ (S.trace r).cuts →
    ∀ b ∈ M.final r g v i, ∀ x ∈ M.carries b, x ∈ (S.trace r).read g v i
  /-- **Every request on an honest final read takes effect by its deadline.** -/
  effective : ∀ g, S.schema.output .final = some g → ∀ i gst, S.Holds
    (fun r => S.Healthy X.toExternal K gst r ∧ M.Budget K.params.β r ∧
      S.prog X K .final i (S.ready K gst r) (S.pt r).horizon r)
    fun r => ∀ u k x, k ≤ (S.trace r).cuts → (S.pt r).HonestAt u ((S.trace r).cutTime k) →
      (∃ b ∈ M.final r g u k, x ∈ M.carries b) →
      (Request.decode (Fintype.card V) x).isSome →
      M.AppliedFrom (S.cDur K r) r x (max ((S.trace r).cutTime k) (S.heal K .final i gst r) +
        (effect i : Time) * (S.pt r).env.ΔAC + S.cDur K r)
  /-- **The protocol cannot break its own budget**: if the outside world respects it, every
  table on every held chain does. -/
  robust : ∀ i gst, S.Holds
    (fun r => S.Healthy X.toExternal K gst r ∧
      S.prog X K .final i (S.ready K gst r) (S.pt r).horizon r ∧
      M.OutsideBudget K.params.β r (S.heal K .final i gst r)
        ((settle i : Time) * (S.pt r).env.ΔAC + S.cDur K r))
    fun r => M.Budget K.params.β r

end
end Consensus.Valset.Draft
end
