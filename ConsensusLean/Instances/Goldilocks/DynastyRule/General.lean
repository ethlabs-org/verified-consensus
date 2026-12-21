module
public import ConsensusLean.Spec.Correct
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Statement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State

@[expose] public section

/-! # DRAFT B: one outcome for every way of changing the validator set

A mechanism supplies its tables, block by block. The finality rule is *defined* from them: two
thirds of every table. (At a third of faults no other fraction is live and safe.) The outcome is
stated once for all mechanisms; `dynasty` is one value. Chains, reads and heads are those of the
node, as in `DynastyRule.Statement`, whose limits also apply here. -/

namespace Consensus.Goldilocks.TableRule
noncomputable section
open Model FG DynastyRule

/-- A way of changing the validator set: a state kept along a chain, and the tables that test the
next block of a chain in that state. `step` sees the chain states before and after a block. -/
structure Mechanism where
  State : Type
  start : Nat → State
  step : ∀ {n}, State → ChainState n → ChainState n → State
  tables : State → List Capture

/-- Two thirds of the weight in every table; nobody passes without a table or without weight. -/
def Passes {n : Nat} (Ts : List Capture) (A : Finset (Fin n)) : Prop :=
  Ts ≠ [] ∧ ∀ C ∈ Ts, 0 < total (C.weights n) ∧ 2 * total (C.weights n) ≤ 3 * mass (C.weights n) A

instance {n : Nat} (Ts : List Capture) (A : Finset (Fin n)) : Decidable (Passes Ts A) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem passes_mono {n : Nat} {Ts : List Capture} {A B : Finset (Fin n)} (h : A ⊆ B)
    (hA : Passes Ts A) : Passes Ts B :=
  ⟨hA.1, fun C hC => ⟨(hA.2 C hC).1, (hA.2 C hC).2.trans (Nat.mul_le_mul_left 3
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _))⟩⟩

theorem passes_meet {n : Nat} {Ts : List Capture} {A B : Finset (Fin n)} (hA : Passes Ts A)
    (hB : Passes Ts B) : (A ∩ B).Nonempty := by
  obtain ⟨C, hC⟩ := List.exists_mem_of_ne_nil Ts hA.1
  by_contra h
  have h0 := hA.2 C hC
  have h1 := hB.2 C hC
  have hi : mass (C.weights n) (A ∩ B) = 0 := by
    rw [Finset.not_nonempty_iff_eq_empty.mp h]; rfl
  have hu : mass (C.weights n) (A ∪ B) + mass (C.weights n) (A ∩ B) =
      mass (C.weights n) A + mass (C.weights n) B := Finset.sum_union_inter
  have hle : mass (C.weights n) (A ∪ B) ≤ total (C.weights n) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  omega

namespace Mechanism
variable (M : Mechanism)

/-- The rule of a mechanism in a fixed state. -/
def rule {n : Nat} (s : M.State) : QuorumRule n where
  pass _ A := decide (Passes (M.tables s) A)
  mono h hS := by
    simp only [decide_eq_true_eq] at hS ⊢
    exact passes_mono h hS
  meet hA hB := by
    simp only [decide_eq_true_eq] at hA hB
    exact passes_meet hA hB

/-- The chain state and the mechanism's state along a chain. `none`: a block is refused. -/
def run (gp : FGParams) (c : List (FGBlock gp.n)) : Option (ChainState gp.n × M.State) :=
  c.foldl (fun o B => o.bind fun s =>
    (({ gp with quorum := M.rule s.2 } : FGParams).stateTransition s.1 B).map
      fun σ' => (σ', M.step s.2 s.1 σ')) (some (ChainState.init gp, M.start gp.genesis))

/-- The tables that test the child of a chain: none if the chain is refused. -/
def tablesOf (gp : FGParams) (c : List (FGBlock gp.n)) : List Capture :=
  ((M.run gp c).map fun s => M.tables s.2).getD []

/-- **The finality rule of a mechanism.** -/
def quorum (gp : FGParams) : QuorumRule gp.n where
  pass c A := decide (Passes (M.tablesOf gp c) A)
  mono h hS := by
    simp only [decide_eq_true_eq] at hS ⊢
    exact passes_mono h hS
  meet hA hB := by
    simp only [decide_eq_true_eq] at hA hB
    exact passes_meet hA hB

end Mechanism

/-- Goldilocks dynasties: the previous and the current table. -/
def dynasty : Mechanism := ⟨Tables, .genesis, Tables.rotate, Tables.installed⟩

/-- The child `b` of `c` contains a passing test (see `DynastyRule.PassingTest`). -/
def PassingTest (M : Mechanism) (P : Params) (c : List (FGBlock P.n)) (b : FGBlock P.n) : Prop :=
  ∃ σ s, M.run P.fg c = some (σ, s) ∧
    let μ := b.atts.foldl ChainState.processAtt { σ with s := b.slot }
    ((∃ p ∈ μ.pending, Passes (M.tables s) (μ.fin p.1)) ∨ Passes (M.tables s) μ.target ∨
      Passes (M.tables s) μ.prog)

section Run
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (L : Leaders F) (K : Advert) (M : Mechanism) (D : K.Idx → Nat → Nat)
  (N : Host F (pubOf E)) (rho : Run F E)

/-! ## The regimes and accountability -/

/-- Healthy: in every table of every chain that an honest node tested a block on, or has as its
head, the faulty (counted at the horizon) weigh less than `β`, and somebody has weight. -/
def FaultsBelow : Prop :=
  ∀ v i, HonestCut rho v i → ∀ c,
    (c = headAt N rho v i ∨ ∃ b, Accepted (nodeAt N rho v i) (c ++ [b])) →
    ∀ C ∈ M.tablesOf N.P.fg c, 0 < weightIn rho C Finset.univ ∧
      (weightIn rho C (rho.faultyAt rho.horizon) : ℚ) < K.params.β * weightIn rho C Finset.univ

/-- Sleepy and outage: whenever an honest node accepts a block, the faulty (counted with the
regime's look-ahead) are short of two thirds in one of the tables that test it. A table
without weight passes nobody. -/
def NoFaultyQuorum : Prop :=
  ∀ v i, HonestCut rho v (i + 1) → ∀ c b, Accepted (nodeAt N rho v (i + 1)) (c ++ [b]) →
    ¬ Accepted (nodeAt N rho v i) (c ++ [b]) →
    M.tablesOf N.P.fg c = [] ∨ ∃ C ∈ M.tablesOf N.P.fg c, weightIn rho C Finset.univ = 0 ∨
      3 * weightIn rho C (rho.faultyAt (rho.point.lookAhead (delays rho K.params.ahead)
        (rho.cutTime (i + 1)))) < 2 * weightIn rho C Finset.univ

/-- Two honest final reads agree, or each chain has, past their fork, a block with a passing test
and a table of that test, and the evidence in the two readers' own views convicts `α` of the weight
of both tables. For dynasties the two are one table (a theorem about that mechanism). -/
def WeightAccountable (g : O.Id) : Prop :=
  ∀ u i v j, HonestCut rho u i → HonestCut rho v j →
    Consensus.Compatible (rho.readIdx g u i) (rho.readIdx g v j) ∨
    let c := finalChain (nodeAt N rho u i)
    let d := finalChain (nodeAt N rho v j)
    let X := convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)
    ∃ C C' c₁ b c₂ d₁ e d₂, c = c₁ ++ b :: c₂ ∧ d = d₁ ++ e :: d₂ ∧
      ¬ c₁ ++ [b] <+: d ∧ ¬ d₁ ++ [e] <+: c ∧ PassingTest M N.P c₁ b ∧ PassingTest M N.P d₁ e ∧
      C ∈ M.tablesOf N.P.fg c₁ ∧ C' ∈ M.tablesOf N.P.fg d₁ ∧
      0 < weightIn rho C Finset.univ ∧ 0 < weightIn rho C' Finset.univ ∧
      K.params.α * (weightIn rho C Finset.univ : ℚ) ≤ weightIn rho C X ∧
      K.params.α * (weightIn rho C' Finset.univ : ℚ) ≤ weightIn rho C' X

/-! ## The validator set -/

/-- How many requests of the finalized chain some table of the head does not apply yet. -/
def behind (u : V) (k : Nat) : Nat :=
  (requests (finalChain (nodeAt N rho u k))).length -
    ((M.tablesOf N.P.fg (headAt N rho u k)).map (·.requests.length)).foldr min
      (requests (finalChain (nodeAt N rho u k))).length

/-- The deadline of what `u` has finalized at cut `k`: `D i m` delays, public, for a queue of `m`
requests, and catch-up. -/
def takesEffect (i : K.Idx) (gst : Time) (u : V) (k : Nat) : Time :=
  max (rho.cutTime k) (healFrom K rho .final i gst) + delays rho (D i (behind M N rho u k)) +
    delays rho K.params.catchUp

/-- What is true of a changing validator set on one run. -/
structure SetCorrect : Prop where
  /-- An honest proposer makes up no request: its block carries only what its own inbox gave it from
  time zero to the block's slot.
  The proposer is excused only if its key was already compromised when the block was held; from
  then on the key can sign blocks for past slots. -/
  included : (∀ v i, HonestCut rho v i → ∀ B, (nodeAt N rho v i).fg.blocks B.root = some B →
    B.parent.isSome → ∀ k, k.val = B.proposer.val → rho.point.HonestAt (rho.key k) (rho.cutTime i) →
      ∀ x ∈ Blocks.decodeTxs B.input, ∃ s, 0 ≤ s ∧ s ≤ N.P.slotTime B.slot ∧
        x ∈ rho.inbox (rho.key k) s) ∨
    rho.HashCollision
  /-- The final read contains every request of the finalized chain. -/
  read : ∀ g, O.output .final = some g → (∀ v i, HonestCut rho v i →
    ∀ x ∈ requests (finalChain (nodeAt N rho v i)), x ∈ rho.readIdx g v i) ∨ rho.HashCollision
  /-- Every request submitted to an honest awake node is on the finalized chain of every ready node
  by the final deadline. -/
  requested : ∀ i gst, Healthy L K rho gst → FaultsBelow K M N rho →
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon →
    (∀ x t t', rho.point.SubmittedToSome x t →
      (Valset.Request.decode (Fintype.card V) x).isSome →
      max t (healFrom K rho .final i gst) + E.ΔAC + delays rho (K.params.latency .final i) ≤ t' →
      t' ≤ rho.horizon → ∀ v, rho.point.Ready (delays rho K.params.catchUp) v t' →
        x ∈ requests (finalChain (nodeAt N rho v ((reads rho).endCut t')))) ∨ rho.HashCollision
  /-- **Every request takes effect by its deadline.** Once an honest node has a chain finalized,
  all tables of every ready node's head apply all its requests, in the chain's order and before
  any other, from the deadline on. -/
  effective : ∀ i gst, Healthy L K rho gst → FaultsBelow K M N rho →
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon →
    (∀ u k v j, HonestCut rho u k → j ≤ rho.events.length →
      rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j) →
      takesEffect K M D N rho i gst u k ≤ rho.cutTime j →
      M.tablesOf N.P.fg (headAt N rho v j) ≠ [] ∧ ∀ C ∈ M.tablesOf N.P.fg (headAt N rho v j),
        requests (finalChain (nodeAt N rho u k)) <+: C.requests) ∨ rho.HashCollision

/-- A request of the kind `P` takes effect on this run: the run is healthy and within the weight
bound, `x` has a fresh number and is finalized after the requests `pre`, and at some cut past its
deadline all tables of a ready node apply `pre`, then `x`, and give its owner the weight that these
requests give. -/
def TakesEffect (P : Valset.RequestKind → Prop) : Prop :=
  ∃ i gst u k v j pre x post o, Healthy L K rho gst ∧ FaultsBelow K M N rho ∧
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon ∧ HonestCut rho u k ∧
    requests (finalChain (nodeAt N rho u k)) = pre ++ x :: post ∧
    Valset.Request.decode (Fintype.card V) x = some o ∧ P o.kind ∧
    (∀ y ∈ pre, ∀ p, Valset.Request.decode (Fintype.card V) y = some p →
      (p.owner, p.nonce) ≠ (o.owner, o.nonce)) ∧
    0 < Valset.weightsOf (Fintype.card V) pre o.owner ∧
    j ≤ rho.events.length ∧ rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j) ∧
    takesEffect K M D N rho i gst u k ≤ rho.cutTime j ∧
    M.tablesOf N.P.fg (headAt N rho v j) ≠ [] ∧ ∀ C ∈ M.tablesOf N.P.fg (headAt N rho v j),
      pre ++ [x] <+: C.requests ∧ C.weights (Fintype.card V) o.owner =
        Valset.weightsOf (Fintype.card V) (pre ++ [x]) o.owner

/-- Changed tables are used by time `t`: an honest node holds a block that was tested with tables
whose weights are not those of genesis. -/
def TablesUsed (t : Time) : Prop :=
  ∃ v i c b, HonestCut rho v i ∧ rho.cutTime i ≤ t ∧ Accepted (nodeAt N rho v i) (c ++ [b]) ∧ M.tablesOf N.P.fg c ≠ [] ∧
    ∀ C ∈ M.tablesOf N.P.fg c, C.weights (Fintype.card V) ≠ Valset.genesis (Fintype.card V)

end Run

/-- The regimes of a fixed validator set, with the weight bounds. -/
def weighted {O : OutputSchema} {F : ProtocolFamily O} (L : Leaders F) (K : Advert)
    (M : Mechanism) (N : ∀ pub : Public, 1 ≤ pub.n → Host F pub) : Regimes F where
  healthy {V} _ _ {E} rho g := Healthy L K rho g ∧
    ∀ hn : 1 ≤ Fintype.card V, FaultsBelow K M (N (pubOf E) hn) rho
  sleepy {V} _ _ {E} rho := Sleepy L K rho ∧
    ∀ hn : 1 ≤ Fintype.card V, NoFaultyQuorum K M (N (pubOf E) hn) rho
  outage {V} _ _ {E} rho T b₀ b₁ := Outage L K rho T b₀ b₁ ∧
    ∀ hn : 1 ≤ Fintype.card V, NoFaultyQuorum K M (N (pubOf E) hn) rho

/-- Changes really happen, on clean runs: a fresh positive deposit and a fresh exit take effect, and
the sleepy and outage regimes occur on runs that use changed tables, in the outage before its
stable output is read. -/
structure ChangesOccur {O : OutputSchema} {F : ProtocolFamily O} (L : Leaders F) (K : Advert)
    (M : Mechanism) (D : K.Idx → Nat → Nat) (N : ∀ pub : Public, 1 ≤ pub.n → Host F pub)
    (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V) : Prop where
  deposit : ∃ (E : Env V) (rho : Run F E), rho.ExecutionValid ∧ ¬ rho.HashCollision ∧
    TakesEffect L K M D (N (pubOf E) hn) rho fun k => ∃ a, 0 < a ∧ k = .deposit a
  exit : ∃ (E : Env V) (rho : Run F E), rho.ExecutionValid ∧ ¬ rho.HashCollision ∧
    TakesEffect L K M D (N (pubOf E) hn) rho (· = .exit)
  sleepy : ∃ (E : Env V) (rho : Run F E), rho.ExecutionValid ∧ ¬ rho.HashCollision ∧
    (weighted L K M N).sleepy rho ∧ TablesUsed M (N (pubOf E) hn) rho rho.horizon
  outage : ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Time), rho.ExecutionValid ∧
    ¬ rho.HashCollision ∧ (weighted L K M N).outage rho T b₀ b₁ ∧
      TablesUsed M (N (pubOf E) hn) rho T

/-- **Correct while the validator set changes by `M`**, for a protocol that hosts a Goldilocks node
at `N`: it counts finality with the rule of `M`; every table applies a prefix of its chain's
requests, so nothing is made up, skipped or reordered; every valid run has the property table at the
weighted regimes, with weighted accountability, and a correct validator set; the weighted regimes
occur, and changes do too. `D` is the public deadline. -/
def Correct {O : OutputSchema} {F : ProtocolFamily O} (L : Leaders F) (K : Advert)
    (M : Mechanism) (D : K.Idx → Nat → Nat) (N : ∀ pub : Public, 1 ≤ pub.n → Host F pub) : Prop :=
  K.params.Admissible ∧ (O.output .final).isSome ∧
  (∀ pub hn, (N pub hn).P.n = pub.n ∧ (N pub hn).P.fg.quorum = M.quorum (N pub hn).P.fg) ∧
  (∀ gp c p, M.run gp c = some p → M.tables p.2 ≠ [] ∧ ∀ C ∈ M.tables p.2,
    C.requests <+: requests c) ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V),
    (∀ (E : Env V) (rho : Run F E), rho.ExecutionValid →
      RunTable L K rho ((weighted L K M N).healthy rho) ((weighted L K M N).sleepy rho)
        ((weighted L K M N).outage rho) (WeightAccountable K M (N (pubOf E) hn) rho) ∧
      SetCorrect L K M D (N (pubOf E) hn) rho) ∧
    (K.params.Room (Fintype.card V) →
      Occurs L K (weighted L K M N) V ∧ ChangesOccur L K M D N V hn)

end
end Consensus.Goldilocks.TableRule
end
