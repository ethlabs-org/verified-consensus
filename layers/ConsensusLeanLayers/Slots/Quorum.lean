module
public import ConsensusLeanLayers.Finality.Level
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # The quorum rule of an engine, as a set of validators

A quorum rule of today's Goldilocks says which keys are a quorum for the next block of a chain. Here
it is a statement about validators (`quorumOn`), with the laws of the rule. If the rule is the stock
one, it says two thirds of all validators, whatever the chain (`quorumOn_stock`). -/

namespace Consensus.Layers.Slots

open Goldilocks Finality

variable {V B : Type} {gp : FG.FGParams} {key : Fin gp.n → V} {c : List (FG.FGBlock gp.n)}
  {S T : Set V}

/-- **These validators are a quorum** for a block right above chain `c`. -/
def quorumOn (gp : FG.FGParams) (key : Fin gp.n → V) (c : List (FG.FGBlock gp.n)) (S : Set V) :
    Prop := ∃ Q, gp.quorum.On c Q ∧ ∀ i ∈ Q, key i ∈ S

/-- More validators are a quorum too. -/
theorem quorumOn.mono (h : quorumOn gp key c S) (hST : S ⊆ T) : quorumOn gp key c T :=
  let ⟨Q, hQ, hS⟩ := h
  ⟨Q, hQ, fun i hi => hST (hS i hi)⟩

/-- **Two quorums for one chain share a validator.** -/
theorem quorumOn.meet (h : quorumOn gp key c S) (h' : quorumOn gp key c T) : (S ∩ T).Nonempty :=
  let ⟨_, hQ, hS⟩ := h
  let ⟨_, hQ', hT⟩ := h'
  let ⟨i, hi⟩ := gp.quorum.meet hQ hQ'
  ⟨key i, hS i (Finset.mem_inter.1 hi).1, hT i (Finset.mem_inter.1 hi).2⟩

/-- **The stock rule is two thirds of all validators**, if each has one key. -/
theorem quorumOn_stock (hq : gp.quorum = .stock _ gp.hn) (hk : key.Injective)
    (all : gp.n = Nat.card V) {b : B} : quorumOn gp key c S ↔ twoThirds V B b S := by
  classical
  have : Finite V := Nat.finite_of_card_ne_zero (all ▸ Nat.one_le_iff_ne_zero.1 gp.hn)
  have hs : key.Surjective :=
    ((Nat.bijective_iff_injective_and_card key).2 ⟨hk, by rw [Nat.card_fin, all]⟩).2
  unfold quorumOn twoThirds
  rw [hq, ← all]
  constructor
  · rintro ⟨Q, hQ, hS⟩
    have h1 : (2 * gp.n + 2) / 3 ≤ Q.card := of_decide_eq_true hQ
    have h2 : Q.card ≤ S.ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard_of_injOn key hS hk.injOn (Set.toFinite _)
    omega
  · intro h
    refine ⟨Finset.univ.filter fun i => key i ∈ S,
      decide_eq_true (?_ : (2 * gp.n + 2) / 3 ≤ _), by simp⟩
    have : S.ncard ≤ (Finset.univ.filter fun i => key i ∈ S).card := by
      rw [← Set.ncard_coe_finset]
      refine (Set.ncard_le_ncard (t := key '' _) (fun u hu => ?_) (Set.toFinite _)).trans
        (Set.ncard_image_le (Set.toFinite _))
      obtain ⟨i, rfl⟩ := hs u
      exact ⟨i, by simpa using hu, rfl⟩
    omega

end Consensus.Layers.Slots
end
