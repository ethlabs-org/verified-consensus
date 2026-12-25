module
public import Mathlib.Data.Fintype.Card
public import ConsensusLean.Init

@[expose] public section

/-! # Goldilocks FG: attestations, what the FG sees of a block, and quorum rules

The quorum rule of `Params` (`QuorumRule`) and the two data types that it reads: attestations, and
the FG's view of a block. The chain state and its transition are in `Spec/FG/State`. -/

namespace Consensus.Goldilocks.FG

/-- An attestation `(val_index, h, T, τ, h_f, T_f)`: its height pair names the block
`T` (by root) at height `h`, a timeout when `timeout`; its finality pair is
`fin = some (h_f, T_f)` or empty. -/
structure Att (n : Nat) where
  /-- The signer. -/
  val : Fin n
  /-- The height of the height pair. -/
  h : Nat
  /-- The root that the height pair names. -/
  T : Nat
  /-- Whether the height pair is a timeout. -/
  timeout : Bool
  /-- The finality pair `(h_f, T_f)`, or none. -/
  fin : Option (Nat × Nat)
  deriving DecidableEq

/-- The forms of an attestation (fg.tex): `h ≥ 1`, and a finality pair is below the
height pair. A block's attestations pass the wire checks (composition.tex §Blocks). -/
def Att.WellFormed {n : Nat} (a : Att n) : Prop := 1 ≤ a.h ∧ ∀ p ∈ a.fin.toList, p.1 < a.h

instance {n : Nat} (a : Att n) : Decidable a.WellFormed :=
  inferInstanceAs (Decidable (1 ≤ a.h ∧ ∀ p ∈ a.fin.toList, p.1 < a.h))

/-- What the FG sees of a block: root, slot, proposer, the attestation list (order and repeats are
content) and the input. The FG's own functions read neither the proposer nor the input: they carry
both in the chain for the quorum rule, and the stock rule ignores them. The paper's
`state_transition` proposer assertion is the model's check on arrival (`Run.accepts`; see
`stateTransition` and `docs/decisions.md` §"Goldilocks model choices"). -/
structure FGBlock (n : Nat) where
  /-- The root of the block. -/
  root : Nat
  /-- The slot of the block. -/
  slot : Nat
  /-- The proposer index. -/
  proposer : Fin n
  /-- The attestations that the block carries. -/
  atts : List (Att n)
  /-- The block's input (the encoded transactions). -/
  input : Nat

/-- A quorum rule: `Q.On c A` says whether the signers `A` are a quorum for the tests of the last
block of the chain `c` (oldest block first, genesis excluded; the empty chain is never tested).
Adding signers keeps a quorum, and two quorums for the same chain share a signer. The chain includes
the tested block, so both laws are about one block: they do not relate the quorums of two blocks
with the same parent. -/
structure QuorumRule (n : Nat) where
  /-- Whether the signers are a quorum for the last block of this chain. -/
  pass : List (FGBlock n) → Finset (Fin n) → Bool
  mono : ∀ {c S T}, S ⊆ T → pass c S = true → pass c T = true
  meet : ∀ {c S T}, pass c S = true → pass c T = true → (S ∩ T).Nonempty

/-- The signers `A` are a quorum for the last block of the chain `c`. -/
def QuorumRule.On {n : Nat} (Q : QuorumRule n) (c : List (FGBlock n)) (A : Finset (Fin n)) : Prop :=
  Q.pass c A = true

instance {n : Nat} (Q : QuorumRule n) (c : List (FGBlock n)) : DecidablePred (Q.On c) :=
  fun A => inferInstanceAs (Decidable (Q.pass c A = true))

/-- The stock rule: at least `q = ⌈2n/3⌉` signers, whatever the chain. -/
def QuorumRule.stock (n : Nat) (hn : 1 ≤ n) : QuorumRule n where
  pass _ A := decide ((2 * n + 2) / 3 ≤ A.card)
  mono h hS := by
    simp only [decide_eq_true_eq] at hS ⊢
    exact hS.trans (Finset.card_le_card h)
  meet {_ S T} hS hT := by
    simp only [decide_eq_true_eq] at hS hT
    have h₁ := Finset.card_union_add_card_inter S T
    have h₂ : (S ∪ T).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    exact Finset.card_pos.1 (by omega)

end Consensus.Goldilocks.FG

end
