module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Induction

public section

/-! # The honest signer of an old certificate

Prototype. The stock proofs fix one set `H`, the validators honest at the time of the read or at
the horizon, and find a member of `H` in every quorum of a held chain. With a changing validator
set that fails: validators who turned faulty since can be a quorum of an old table
(`later_faults_pass`).

`left_row` asks for less and gives what the proofs use. When the block `B` was accepted, the
validators then faulty did not pass the test of `B`. So every height that a chain has left has a row
on its entry from a signer who was honest when a block of this chain that holds the row was
accepted; that signer released the row while honest. It holds for every quorum rule. -/

namespace Consensus.Goldilocks.FG
variable {gp : FGParams}

/-- Replay of a chain (local copy). -/
def replay (gp : FGParams) (c : List (FGBlock gp.n)) : Option (ChainState gp.n) :=
  c.foldl (fun o B => o.bind fun σ => gp.stateTransition σ B) (some (ChainState.init gp))

/-- `v` signed, in a block of `c`, a row at height `j` for `x`. -/
def Row (c : List (FGBlock gp.n)) (v : Fin gp.n) (j x : Nat) : Prop :=
  ∃ B ∈ c, ∃ a ∈ B.atts, a.val = v ∧ a.h = j ∧ a.T = x

theorem Row.mono {c d : List (FGBlock gp.n)} {v j x} (h : Row c v j x) (hcd : c <+: d) :
    Row d v j x := by
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hcd.subset hB, h⟩

private theorem processAtt_facts {n : Nat} (σ : ChainState n) (a : Att n) :
    (σ.processAtt a).h = σ.h ∧ (σ.processAtt a).Th = σ.Th ∧ (σ.processAtt a).chain = σ.chain ∧
    ∀ v ∈ (σ.processAtt a).prog ∪ (σ.processAtt a).target,
      v ∈ σ.prog ∪ σ.target ∨ (a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th) := by
  unfold ChainState.processAtt
  cases a.fin <;> dsimp only <;> split_ifs <;>
    refine ⟨rfl, rfl, rfl, fun v hv => ?_⟩ <;>
    simp only [Finset.mem_union, Finset.mem_insert] at hv ⊢ <;> grind

private theorem foldl_facts {n : Nat} (as : List (Att n)) : ∀ σ : ChainState n,
    let τ := as.foldl ChainState.processAtt σ
    τ.h = σ.h ∧ τ.Th = σ.Th ∧ τ.chain = σ.chain ∧
    ∀ v ∈ τ.prog ∪ τ.target,
      v ∈ σ.prog ∪ σ.target ∨ ∃ a ∈ as, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th := by
  induction as with
  | nil => exact fun σ => ⟨rfl, rfl, rfl, fun v hv => .inl hv⟩
  | cons a as ih =>
    intro σ
    obtain ⟨h₁, h₂, h₃, h₄⟩ := processAtt_facts σ a
    obtain ⟨k₁, k₂, k₃, k₄⟩ := ih (σ.processAtt a)
    refine ⟨k₁.trans h₁, k₂.trans h₂, k₃.trans h₃, fun v hv => ?_⟩
    rcases k₄ v hv with hv | ⟨b, hb, hv⟩
    · exact (h₄ v hv).imp_right fun h => ⟨a, List.mem_cons_self, h⟩
    · exact .inr ⟨b, List.mem_cons_of_mem _ hb, hv.1, hv.2.1.trans h₁, hv.2.2.trans h₂⟩

private theorem prune_facts {n : Nat} (Q : Finset (Fin n) → Prop) [DecidablePred Q]
    (σ : ChainState n) : let τ := QuorumStep.finalizePrune Q σ
    τ.h = σ.h ∧ τ.Th = σ.Th ∧ τ.chain = σ.chain ∧ τ.prog = σ.prog ∧ τ.target = σ.target := by
  unfold QuorumStep.finalizePrune
  cases QuorumStep.bestFinal Q σ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A block keeps the height, or it leaves it with a quorum among the counted signers. -/
private theorem events_facts {n : Nat} (Q : Finset (Fin n) → Prop) [DecidablePred Q] (δ : Nat)
    (σ : ChainState n) : let τ := QuorumStep.heightEvents Q δ σ
    τ.chain = σ.chain ∧
    ((τ.h = σ.h ∧ τ.Th = σ.Th ∧ τ.prog = σ.prog ∧ τ.target = σ.target) ∨
     (τ.h = σ.h + 1 ∧ τ.prog = ∅ ∧ τ.target = ∅ ∧ ∃ S ⊆ σ.prog ∪ σ.target, Q S)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := prune_facts Q σ
  unfold QuorumStep.heightEvents
  dsimp only
  split_ifs with hj ht
  · exact ⟨h₃, .inr ⟨congrArg (· + 1) h₁, rfl, rfl, σ.target, Finset.subset_union_right,
      h₅ ▸ hj.1⟩⟩
  · exact ⟨h₃, .inr ⟨congrArg (· + 1) h₁, rfl, rfl, σ.prog, Finset.subset_union_left,
      h₄ ▸ ht.1⟩⟩
  · exact ⟨h₃, .inl ⟨h₁, h₂, h₄, h₅⟩⟩

/-- **The honest signer of a crossing.** `Hon c v`: `v` was honest when the last block of `c` was
accepted. If at each acceptance on `C` a passing set had an honest signer, then for every height
`j` that `C` has left there are a prefix of `C` and a signer honest at its acceptance whose row at
`j`, on the entry of `j`, that prefix holds. -/
theorem left_row (Hon : List (FGBlock gp.n) → Fin gp.n → Prop) {C : List (FGBlock gp.n)} :
    ∀ {σ : ChainState gp.n}, replay gp C = some σ →
    (∀ c B S, c ++ [B] <+: C → gp.quorum.On c S → ∃ v ∈ S, Hon (c ++ [B]) v) →
    ∀ j, 1 ≤ j → j < σ.h →
      ∃ c B τ v, c ++ [B] <+: C ∧ replay gp c = some τ ∧ τ.h = j ∧
        Hon (c ++ [B]) v ∧ Row (c ++ [B]) v j τ.Th := by
  suffices inv : ∀ {σ : ChainState gp.n}, replay gp C = some σ →
      (∀ c B S, c ++ [B] <+: C → gp.quorum.On c S → ∃ v ∈ S, Hon (c ++ [B]) v) →
      σ.chain = C ∧ (∀ v ∈ σ.prog ∪ σ.target, Row C v σ.h σ.Th) ∧
      ∀ j, 1 ≤ j → j < σ.h → ∃ c B τ v, c ++ [B] <+: C ∧ replay gp c = some τ ∧ τ.h = j ∧
        Hon (c ++ [B]) v ∧ Row (c ++ [B]) v j τ.Th from fun {_} hC hq => (inv hC hq).2.2
  induction C using List.reverseRecOn with
  | nil =>
    intro σ hσ _
    obtain rfl : ChainState.init gp = σ := Option.some.inj hσ
    exact ⟨rfl, fun v hv => by simp [ChainState.init] at hv,
      fun j h₁ h₂ => absurd h₂ (by simp only [ChainState.init]; omega)⟩
  | append_singleton C B ih =>
    intro σ' hσ' hq
    obtain ⟨σ, hσ, ht⟩ : ∃ σ, replay gp C = some σ ∧ gp.stateTransition σ B = some σ' := by
      simpa [replay, Option.bind_eq_some_iff] using hσ'
    obtain ⟨hc, hrow, hleft⟩ := ih hσ fun c E S h => hq c E S (h.trans (List.prefix_append _ _))
    unfold FGParams.stateTransition at ht
    split_ifs at ht with hv
    obtain rfl := Option.some.inj ht
    obtain ⟨f₁, f₂, f₃, f₄⟩ := foldl_facts B.atts { σ with s := B.slot }
    obtain ⟨e₀, e⟩ := events_facts (gp.quorum.On σ.chain) gp.δt
      { B.atts.foldl ChainState.processAtt { σ with s := B.slot } with
        L := B.root, chain := σ.chain ++ [B] }
    have counted : ∀ v ∈ (B.atts.foldl ChainState.processAtt { σ with s := B.slot }).prog ∪
        (B.atts.foldl ChainState.processAtt { σ with s := B.slot }).target,
        Row (C ++ [B]) v σ.h σ.Th := fun v hv => by
      rcases f₄ v hv with hv | ⟨a, ha, hv⟩
      · exact (hrow v hv).mono (List.prefix_append _ _)
      · exact ⟨B, by simp, a, ha, hv⟩
    have old : ∀ j, 1 ≤ j → j < σ.h → ∃ c E τ v, c ++ [E] <+: C ++ [B] ∧ replay gp c = some τ ∧
        τ.h = j ∧ Hon (c ++ [E]) v ∧ Row (c ++ [E]) v j τ.Th := fun j h₁ h₂ => by
      obtain ⟨c, E, τ, v, h, rest⟩ := hleft j h₁ h₂
      exact ⟨c, E, τ, v, h.trans (List.prefix_append _ _), rest⟩
    refine ⟨e₀.trans (congrArg (· ++ [B]) hc), ?_⟩
    rcases e with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, S, hS, hQ⟩
    · have h₁ := h₁.trans f₁
      refine ⟨fun v hv => ?_, fun j hj hlt => old j hj (h₁ ▸ hlt)⟩
      rw [h₁, h₂.trans f₂]
      exact counted v (by rw [h₃, h₄] at hv; exact hv)
    · have h₁ := h₁.trans (congrArg (· + 1) f₁)
      refine ⟨fun v hv => by simp [h₂, h₃] at hv, fun j hj hlt => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (h₁ ▸ hlt) with hlt | rfl
      · exact old j hj hlt
      · obtain ⟨v, hvS, hvH⟩ := hq C B S (List.prefix_refl _) (hc ▸ hQ)
        exact ⟨C, B, σ, v, List.prefix_refl _, hσ, rfl, hvH, counted v (hS hvS)⟩

/-- **A bound at the read does not reach old certificates.** Validator `0` holds all the weight of
an old table and leaves; validator `1` holds all the weight now. If `0` turns faulty after leaving,
the faulty never pass the current test, and yet they pass the old one. -/
theorem later_faults_pass : ∃ (old now : Fin 2 → Nat) (F : Finset (Fin 2)),
    3 * ∑ v ∈ F, now v < 2 * ∑ v, now v ∧ 2 * ∑ v, old v ≤ 3 * ∑ v ∈ F, old v :=
  ⟨![1, 0], ![0, 1], {0}, by decide, by decide⟩

end Consensus.Goldilocks.FG
end
#print axioms Consensus.Goldilocks.FG.left_row
