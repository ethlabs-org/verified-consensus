module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
public import ConsensusLean.Dynamic.Spec.Membership
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # What a table rule owes the finality gadget

Prototype. `QuorumRule` stays opaque: a protocol only asks it whether a set of signers passes. A
rule whose answer comes from tables says so with `TableRule`. Two properties of the tables then
give everything the proofs need from a changing validator set:

* `Linked`: a finality count and the crossing of the same height on another chain, for different
  blocks, share a table;
* `CrossLinked`: so do two justifications of the same height for different blocks.

Both are asked only of the lowest disagreement of two chains. `Linked` gives accountable safety.
With a fault budget in every table, both together give `CertsAgree` (`final_agree`,
`justified_agree`). `CrossLinked` does not follow from `Linked`. -/

namespace Consensus.Goldilocks.FG
open Valset

/-! ## Certificates on a chain -/

/-- The state in which `B` is counted: its attestations are in, its height events have not run. -/
def FGParams.counting (gp : FGParams) (σ : ChainState gp.n) (B : FGBlock gp.n) : ChainState gp.n :=
  B.atts.foldl ChainState.processAtt { σ with s := B.slot }

/-- The state of a chain; `none` if a block is refused. -/
def FGParams.stateOf (gp : FGParams) (c : List (FGBlock gp.n)) : Option (ChainState gp.n) :=
  c.foldl (fun o B => o.bind fun σ => gp.stateTransition σ B) (some (ChainState.init gp))

/-- The child `B` of the chain `c` finalizes `(j, x)` with the signers `A`. -/
def FGParams.FinalizesBy (gp : FGParams) (c : List (FGBlock gp.n)) (B : FGBlock gp.n) (j x : Nat)
    (A : Finset (Fin gp.n)) : Prop :=
  ∃ σ σ', gp.stateOf c = some σ ∧ gp.stateTransition σ B = some σ' ∧ gp.quorum.On c A ∧
    (j, x) ∈ σ.pending ∧ A = (gp.counting σ B).fin j ∧ σ'.hF = j ∧ σ'.F = x

/-- The child `B` of `c` justifies height `j`, whose entry is `x`, with the signers `A`. -/
def FGParams.JustifiesBy (gp : FGParams) (c : List (FGBlock gp.n)) (B : FGBlock gp.n) (j x : Nat)
    (A : Finset (Fin gp.n)) : Prop :=
  ∃ σ σ', gp.stateOf c = some σ ∧ gp.stateTransition σ B = some σ' ∧ gp.quorum.On c A ∧
    σ.h = j ∧ σ.Th = x ∧ σ'.hj = j ∧ A = (gp.counting σ B).target

/-- The child `B` of `c` leaves height `j`, whose entry is `x`, by justification or timeout. -/
def FGParams.LeavesBy (gp : FGParams) (c : List (FGBlock gp.n)) (B : FGBlock gp.n) (j x : Nat)
    (A : Finset (Fin gp.n)) : Prop :=
  gp.JustifiesBy c B j x A ∨
  ∃ σ σ', gp.stateOf c = some σ ∧ gp.stateTransition σ B = some σ' ∧ gp.quorum.On c A ∧
    σ.h = j ∧ σ.Th = x ∧ σ'.h = j + 1 ∧ σ'.hj ≠ j ∧ A = (gp.counting σ B).prog

/-! ## Tables -/

/-- The signers have two thirds of a table that weighs something. -/
def TwoThirds {n : Nat} (w : Weight (Fin n)) (S : Finset (Fin n)) : Prop :=
  0 < total w ∧ 2 * total w ≤ 3 * mass w S

/-- A quorum rule whose answer comes from tables: a quorum for a child of `c` has two thirds of
every table of `c`. `Table` may carry more than weights, so that an accountability claim can name
the table and not only its weights. -/
structure TableRule {n : Nat} (Q : QuorumRule n) where
  Table : Type
  weights : Table → Weight (Fin n)
  tables : List (FGBlock n) → List Table
  passes : ∀ {c S}, Q.On c S → ∀ w ∈ tables c, TwoThirds (weights w) S

section
variable {gp : FGParams}

/-- On two chains, equal roots mean equal prefixes, and no block has the root of genesis. In a run
this is the absence of a hash collision. -/
structure SameRoots (gp : FGParams) (C D : List (FGBlock gp.n)) : Prop where
  prefixes : ∀ {c B d E}, c ++ [B] <+: C → d ++ [E] <+: D → B.root = E.root → c ++ [B] = d ++ [E]
  left : ∀ B ∈ C, B.root ≠ gp.genesis
  right : ∀ B ∈ D, B.root ≠ gp.genesis

/-- `C` finalizes one block at height `j` and `D` leaves `j` with another. -/
def Clash (gp : FGParams) (C D : List (FGBlock gp.n)) (j : Nat) : Prop :=
  ∃ c B d E x y S T, c ++ [B] <+: C ∧ d ++ [E] <+: D ∧
    gp.FinalizesBy c B j x S ∧ gp.LeavesBy d E j y T ∧ x ≠ y

/-- The chains have no clash, in either direction, below height `j`. -/
def AgreeBelow (gp : FGParams) (C D : List (FGBlock gp.n)) (j : Nat) : Prop :=
  ∀ i < j, ¬ Clash gp C D i ∧ ¬ Clash gp D C i

/-- **Linked.** At the lowest clash of two chains, the finality count and the crossing were tested
against a common table. -/
def TableRule.Linked (R : TableRule gp.quorum) : Prop :=
  ∀ {C D c B d E j x y S T}, SameRoots gp C D → AgreeBelow gp C D j →
    c ++ [B] <+: C → d ++ [E] <+: D → gp.FinalizesBy c B j x S → gp.LeavesBy d E j y T → x ≠ y →
    ∃ w ∈ R.tables c, w ∈ R.tables d

/-- **Cross-linked.** If two chains have no clash below `j` and justify different blocks at `j`,
the two justifications were tested against a common table. -/
def TableRule.CrossLinked (R : TableRule gp.quorum) : Prop :=
  ∀ {C D c B d E j x y S T}, SameRoots gp C D → AgreeBelow gp C D j →
    c ++ [B] <+: C → d ++ [E] <+: D → gp.JustifiesBy c B j x S → gp.JustifiesBy d E j y T → x ≠ y →
    ∃ w ∈ R.tables c, w ∈ R.tables d

/-- Healthy: the faulty `F` weigh less than a third of every table that tested a block of a held
chain, and only they sign two certificates that disagree. -/
structure TableRule.Budget (R : TableRule gp.quorum) (Held : List (FGBlock gp.n) → Prop)
    (F : Finset (Fin gp.n)) : Prop where
  roots : ∀ {C D}, Held C → Held D → SameRoots gp C D
  third : ∀ {C c B}, Held C → c ++ [B] <+: C → ∀ w ∈ R.tables c,
    3 * mass (R.weights w) F < total (R.weights w)
  final : ∀ {C D c B d E j x y S T}, Held C → Held D → c ++ [B] <+: C → d ++ [E] <+: D →
    gp.FinalizesBy c B j x S → gp.LeavesBy d E j y T → x ≠ y → S ∩ T ⊆ F
  justified : ∀ {C D c B d E j x y S T}, Held C → Held D → c ++ [B] <+: C → d ++ [E] <+: D →
    gp.JustifiesBy c B j x S → gp.JustifiesBy d E j y T → x ≠ y → S ∩ T ⊆ F

theorem mass_mono {n : Nat} (w : Weight (Fin n)) {S T : Finset (Fin n)} (h : S ⊆ T) :
    mass w S ≤ mass w T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _

theorem TwoThirds.third {n : Nat} {w : Weight (Fin n)} {S T : Finset (Fin n)}
    (hS : TwoThirds w S) (hT : TwoThirds w T) : total w ≤ 3 * mass w (S ∩ T) := by
  have h₁ : mass w (S ∪ T) + mass w (S ∩ T) = mass w S + mass w T := Finset.sum_union_inter
  have h₂ : mass w (S ∪ T) ≤ total w := mass_mono w (Finset.subset_univ _)
  have := hS.2; have := hT.2; omega

theorem TwoThirds.not_subset {n : Nat} {w : Weight (Fin n)} {S T F : Finset (Fin n)}
    (hS : TwoThirds w S) (hT : TwoThirds w T) (hF : 3 * mass w F < total w) : ¬ S ∩ T ⊆ F := by
  intro h
  have h₁ := hS.third hT
  have h₂ : mass w (S ∩ T) ≤ mass w F := mass_mono w h
  omega

variable {R : TableRule gp.quorum} {Held : List (FGBlock gp.n) → Prop} {F : Finset (Fin gp.n)}

theorem FGParams.LeavesBy.on {c B j x S} (h : gp.LeavesBy c B j x S) : gp.quorum.On c S := by
  rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> exact h

theorem TableRule.Linked.no_clash (link : R.Linked) (hb : R.Budget Held F) (j : Nat) :
    ∀ C D, Held C → Held D → ¬ Clash gp C D j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rintro C D hC hD ⟨c, B, d, E, x, y, S, T, pc, pd, hf, hl, hne⟩
    obtain ⟨w, hwc, hwd⟩ := link (hb.roots hC hD)
      (fun i hi => ⟨ih i hi C D hC hD, ih i hi D C hD hC⟩) pc pd hf hl hne
    have hc : gp.quorum.On c S := by obtain ⟨_, _, _, _, h, _⟩ := hf; exact h
    exact (R.passes hc w hwc).not_subset (R.passes hl.on w hwd) (hb.third hC pc w hwc)
      (hb.final hC hD pc pd hf hl hne)

/-- `CertsAgree`, first half: a finality count and a crossing of one height name one block. -/
theorem TableRule.Linked.final_agree (link : R.Linked) (hb : R.Budget Held F)
    {C D c B d E j x y S T} (hC : Held C) (hD : Held D) (pc : c ++ [B] <+: C) (pd : d ++ [E] <+: D)
    (hf : gp.FinalizesBy c B j x S) (hl : gp.LeavesBy d E j y T) : x = y := by
  by_contra hne
  exact link.no_clash hb j C D hC hD ⟨c, B, d, E, x, y, S, T, pc, pd, hf, hl, hne⟩

/-- `CertsAgree`, second half: two justifications of one height name one block. -/
theorem TableRule.CrossLinked.justified_agree (cross : R.CrossLinked) (link : R.Linked)
    (hb : R.Budget Held F) {C D c B d E j x y S T} (hC : Held C) (hD : Held D)
    (pc : c ++ [B] <+: C) (pd : d ++ [E] <+: D)
    (h₁ : gp.JustifiesBy c B j x S) (h₂ : gp.JustifiesBy d E j y T) : x = y := by
  by_contra hne
  obtain ⟨w, hwc, hwd⟩ := cross (hb.roots hC hD)
    (fun i _ => ⟨link.no_clash hb i C D hC hD, link.no_clash hb i D C hD hC⟩) pc pd h₁ h₂ hne
  exact (R.passes (FGParams.LeavesBy.on (.inl h₁)) w hwc).not_subset
    (R.passes (FGParams.LeavesBy.on (.inl h₂)) w hwd) (hb.third hC pc w hwc)
    (hb.justified hC hD pc pd h₁ h₂ hne)

/-- **Accountability.** Two chains with a clash contain a clash, at that height or below, where at
least a third of one table that tested both sides signed both. -/
theorem TableRule.Linked.accountable (link : R.Linked) (j : Nat) :
    ∀ C D, SameRoots gp C D → SameRoots gp D C → Clash gp C D j →
      ∃ i ≤ j, ∃ C' D', (C' = C ∧ D' = D ∨ C' = D ∧ D' = C) ∧
        ∃ c B d E x y S T, c ++ [B] <+: C' ∧ d ++ [E] <+: D' ∧
          gp.FinalizesBy c B i x S ∧ gp.LeavesBy d E i y T ∧ x ≠ y ∧
          ∃ w ∈ R.tables c, w ∈ R.tables d ∧ 0 < total (R.weights w) ∧
            total (R.weights w) ≤ 3 * mass (R.weights w) (S ∩ T) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro C D hr hr' hcl
    by_cases ha : AgreeBelow gp C D j
    · obtain ⟨c, B, d, E, x, y, S, T, pc, pd, hf, hl, hne⟩ := hcl
      obtain ⟨w, hwc, hwd⟩ := link hr ha pc pd hf hl hne
      have hc : gp.quorum.On c S := by obtain ⟨_, _, _, _, h, _⟩ := hf; exact h
      have h₁ := R.passes hc w hwc
      exact ⟨j, le_rfl, C, D, .inl ⟨rfl, rfl⟩, c, B, d, E, x, y, S, T, pc, pd, hf, hl, hne, w, hwc,
        hwd, h₁.1, h₁.third (R.passes hl.on w hwd)⟩
    · unfold AgreeBelow at ha
      push Not at ha
      obtain ⟨i, hi, h⟩ := ha
      by_cases h₁ : Clash gp C D i
      · obtain ⟨k, hk, rest⟩ := ih i hi C D hr hr' h₁
        exact ⟨k, hk.trans hi.le, rest⟩
      · obtain ⟨k, hk, C', D', hCD, rest⟩ := ih i hi D C hr' hr (h h₁)
        exact ⟨k, hk.trans hi.le, C', D', hCD.symm, rest⟩

/-- The stock rule has one table, so both properties are immediate. -/
def TableRule.stock (n : Nat) (hn : 1 ≤ n) : TableRule (.stock n hn) where
  Table := Unit
  weights _ _ := 1
  tables _ := [()]
  passes {_ S} h _ _ := by
    have h : (2 * n + 2) / 3 ≤ S.card := by simpa [QuorumRule.On, QuorumRule.stock] using h
    have e (A : Finset (Fin n)) : mass (fun _ => 1) A = A.card := by simp [mass]
    change 0 < mass _ _ ∧ 2 * mass _ _ ≤ 3 * mass _ _
    rw [e, e, Finset.card_univ, Fintype.card_fin]
    omega

end

end Consensus.Goldilocks.FG
end
