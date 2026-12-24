module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Share
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition

public section

/-! # Chains that count with their own rule

`chainState_eq`: the stock machine at the dynasty rule computes the state of `run`, so the
certificates of any rule apply to it. Blocks do not carry parent links here; `Unforked` says what
the links give: one root names one block on one chain. -/

namespace Consensus.Goldilocks.DynastyRule
open FG

variable {n : Nat}

/-- On `c` and `d`, a root names one block with one history, and no block has the genesis root. -/
def Unforked (g : Nat) (c d : List (FGBlock n)) : Prop :=
  (∀ B ∈ c ++ d, B.root ≠ g) ∧
  ∀ p B p' B', (p ++ [B] <+: c ∨ p ++ [B] <+: d) → (p' ++ [B'] <+: c ∨ p' ++ [B'] <+: d) →
    B.root = B'.root → p = p' ∧ B = B'

theorem unforked_iff (g : Nat) (c d : List (FGBlock n)) : Unforked g c d ↔
    (∀ B ∈ c ++ d, B.root ≠ g) ∧
    ∀ p B p' B', (p ++ [B] <+: c ∨ p ++ [B] <+: d) → (p' ++ [B'] <+: c ∨ p' ++ [B'] <+: d) →
      B.root = B'.root → p = p' ∧ B = B' := Iff.rfl

theorem Unforked.symm {g : Nat} {c d : List (FGBlock n)} (h : Unforked g c d) : Unforked g d c := by
  rw [unforked_iff] at h ⊢
  exact ⟨fun B hB => h.1 B (by simpa [or_comm] using hB),
    fun p B p' B' hp hp' => h.2 p B p' B' hp.symm hp'.symm⟩

/-- A prefix of one of the chains is unforked with itself. -/
theorem Unforked.left {g : Nat} {c C D : List (FGBlock n)} (h : Unforked g C D) (hc : c <+: C) :
    Unforked g c c := by
  rw [unforked_iff] at h ⊢
  exact ⟨fun B hB => h.1 B (List.mem_append_left _ (hc.subset (by simpa using hB))),
    fun p B p' B' hp hp' => h.2 p B p' B' (Or.inl ((or_self_iff.mp hp).trans hc))
      (Or.inl ((or_self_iff.mp hp').trans hc))⟩

theorem slashable_symm {a b : Att n} (h : slashable a b) : slashable b a := by
  obtain ⟨hv, h₁ | h₂ | h₃⟩ := h
  · exact ⟨hv.symm, Or.inr (Or.inl h₁)⟩
  · exact ⟨hv.symm, Or.inl h₂⟩
  · exact ⟨hv.symm, Or.inr (Or.inr ⟨h₃.1.symm, h₃.2.2.1, h₃.2.1, h₃.2.2.2.symm⟩)⟩

/-- The parameters that count with their own dynasty rule. -/
abbrev counting (gp : FGParams) : FGParams := { gp with quorum := quorum gp }

private theorem transition_congr (gp : FGParams) (Q R : QuorumRule gp.n) (σ : ChainState gp.n)
    (B : FGBlock gp.n) (h : Q.On σ.chain = R.On σ.chain) :
    ({ gp with quorum := Q } : FGParams).stateTransition σ B =
      ({ gp with quorum := R } : FGParams).stateTransition σ B := by
  unfold FGParams.stateTransition
  split
  · exact congrArg some (QuorumStep.heightEvents_test_congr h _ _)
  · rfl

/-- The stock machine at the dynasty rule computes the state of `run`. -/
theorem chainState_eq (gp : FGParams) (c : List (FGBlock gp.n)) :
    (counting gp).chainState c = (run gp c).map (·.1) := by
  induction c using List.reverseRecOn with
  | nil => rw [run_nil]; rfl
  | append_singleton c B ih =>
    unfold FGParams.chainState at ih ⊢
    rw [List.foldl_append, ih, run_append]
    cases h : run gp c with
    | none => rfl
    | some p =>
      simp only [Option.map_some, List.foldl_cons, List.foldl_nil, Option.bind_some,
        Option.map_map]
      refine (transition_congr gp (quorum gp) p.2.rule p.1 B ?_).trans ?_
      · funext A
        rw [run_chain gp h]
        exact propext ((quorum_on gp h A).trans (p.2.rule_on c A).symm)
      · cases ({ gp with quorum := p.2.rule } : FGParams).stateTransition p.1 B <;> rfl

/-- The state in which `B` is counted: its votes are added, its height events have not run. -/
def tally (σ : ChainState n) (B : FGBlock n) : ChainState n :=
  B.atts.foldl ChainState.processAtt { σ with s := B.slot }

theorem tally_eq (σ : ChainState n) (B : FGBlock n) :
    tally σ B = B.atts.foldl ChainState.processAtt { σ with s := B.slot } := by rfl

end Consensus.Goldilocks.DynastyRule
end
