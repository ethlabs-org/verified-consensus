module
public import ConsensusLeanTest.Layers.BlankSlate.Generic.Behaviour

@[expose] public section

/-! # What can be assumed and what can be claimed

Two lists with fixed meanings. *Regimes* are assumptions about the world of a run: the network is on
time, enough weight is ready, few are faulty. *Forms* are statements about what users read: readers
agree, a read only grows, what was read is kept, what is owed gets in. `Correct` combines them. -/

namespace Consensus.Slate

variable {V L X : Type}

/-! ## Regimes: assumptions about the world -/

namespace World

variable (w : World V X)

/-- **Synchrony from `g`**: whatever is sent at `a` has arrived one delay after `max a g`. -/
def Sync (g : Time) : Prop := w.onTime (fun a => max a g + w.delay) w.horizon

/-- **Synchrony but for `[b₀, b₁)`**: deadlines up to `b₀` are kept, the rest is owed from `b₁`. -/
def SyncBut (b₀ b₁ : Time) : Prop := w.onTime (fun a => a + w.delay) b₀ ∧ w.Sync b₁

/-- **The ready outweigh the rest** inside `K` at `t`, by more than fraction `θ`. Against the ready
count the validators of `K` that are faulty by `t + ahead`, and those that were awake in the last
`back` time units without being ready. A validator that turns faulty by `t + ahead` is not ready. -/
def Outweigh (θ : Frac) (c ahead back : Time) (K : Set V) (t : Time) : Prop :=
  let F := w.faulty (min (t + ahead) w.horizon)
  let R := {v | w.Ready c v t ∧ v ∉ F ∧ v ∈ K}
  let A := {v | v ∈ K ∧ v ∉ R ∧ (v ∈ F ∨ ∃ u, t < u + back ∧ u ≤ t ∧ v ∈ w.awake u)}
  θ.num * (w.mass t R + w.mass t A) < θ.den * w.mass t R

/-- **Few are faulty** inside `K` at `t`: less than fraction `β` of its weight, counting the faults
of the whole run. -/
def FewFaulty (β : Frac) (K : Set V) (t : Time) : Prop :=
  β.den * w.mass t (w.faulty w.horizon ∩ K) < β.num * w.mass t K

/-- Every honest validator is awake from `g` on. -/
def AllAwake (g : Time) : Prop := ∀ v t, g ≤ t → t ≤ w.horizon → w.Honest v t → v ∈ w.awake t

end World

/-! ## Forms: statements about what users read -/

/-- Two reads are on one branch. -/
def Compatible [Preorder L] (a c : L) : Prop := a ≤ c ∨ c ≤ a

namespace Behaviour

variable (b : Behaviour V L X)

/-- A moment of the run, at or after time `t₀`. -/
def At (t₀ : Time) (i : Nat) : Prop := i ≤ b.moments ∧ t₀ ≤ b.time i

variable [Preorder L]

/-- **Readers agree**: no two reads of `g` from `t₀` on, by readers in `R`, conflict. -/
def Agree (R : V → Time → Prop) (g : Output) (t₀ : Time) : Prop :=
  ∀ u v i j, b.At t₀ i → b.At t₀ j → R u (b.time i) → R v (b.time j) →
    Compatible (b.read g u i) (b.read g v j)

/-- **A read only grows**, from `t₀` on, for a reader that is in `R` at both moments. -/
def Grows (R : V → Time → Prop) (g : Output) (t₀ : Time) : Prop :=
  ∀ v i j, b.At t₀ i → i ≤ j → j ≤ b.moments → R v (b.time i) → R v (b.time j) →
    b.read g v i ≤ b.read g v j

/-- Output `g₁` is read as a prefix of output `g₂`, by every honest reader. -/
def Nested (g₁ g₂ : Output) : Prop :=
  ∀ v i, i ≤ b.moments → b.Honest v (b.time i) → b.read g₁ v i ≤ b.read g₂ v i

/-- **What was read is kept**: what a reader in `R` read as `src` at time `T` is a prefix of what
every reader in `R'` reads as `dst` at the times from `t₀` to `t₁`. -/
def Kept (R R' : V → Time → Prop) (src dst : Output) (T t₀ t₁ : Time) : Prop :=
  ∀ v i, i ≤ b.moments → b.time i = T → R v T → ∀ w j, b.At t₀ j → b.time j ≤ t₁ →
    R' w (b.time j) → b.read src v i ≤ b.read dst w j

/-- **What is owed gets in**: an item owed at `t` is in the read of `g` of every reader in `R`, from
`D` after `max t start` on. For users the items are transactions. -/
def Serves {I : Type} (owed : I → Time → Prop) (has : L → I → Prop) (R : V → Time → Prop)
    (g : Output) (start D : Time) : Prop :=
  ∀ x t, owed x t → ∀ v j, b.At (max t start + D) j → R v (b.time j) → has (b.read g v j) x

/-- **Accountable**: two honest reads of `g` are on one branch, or the two readers can together
prove faulty at least fraction `α` of the weight. -/
def Accountable (α : Frac) (g : Output) : Prop :=
  ∀ u v i j, b.At 0 i → b.At 0 j → b.Honest u (b.time i) → b.Honest v (b.time j) →
    Compatible (b.read g u i) (b.read g v j) ∨
      α.num * b.mass (b.time i) Set.univ ≤ α.den * b.mass (b.time i) (b.blamed u i ∪ b.blamed v j)

/-- **Nobody is framed**: whom an honest reader can prove faulty is faulty by then, unless its
signature was forged. -/
def NoFraming : Prop :=
  ∀ u i, b.At 0 i → b.Honest u (b.time i) → ∀ v ∈ b.blamed u i,
    v ∈ b.faulty (b.time i) ∨ b.forged v (b.time i)

end Behaviour

end Consensus.Slate

end
