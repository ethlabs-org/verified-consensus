module
public import ConsensusLean.Instances.Goldilocks.TableRule.Statement
public import ConsensusLean.Instances.Goldilocks.TableRule.Lemmas

public section

/-! # The active set, and when a table stops counting

`tables_after_final`: every table of a chain applies all requests that all tables of a prefix of it
apply. A node accepts only blocks that extend its finalized block. So once all tables of its
finalized chain apply an exit, no table that it uses again leaves the exit out: this, and not a
number of rotations, is what makes a table *superseded*.

`faultsBelow_of_active` is the bound in users' words: if the faulty are always below `β` in the
active tables, and no honest node is the first to accept a block built on a superseded table, then
the premise `FaultsBelow` of the healthy rows holds. -/

namespace Consensus.Goldilocks.TableRule
open Model FG

/-- Along an accepted chain every count is at least some earlier count. -/
private theorem forward_counts {M : Mechanism} (hM : M.Forward) (gp : FGParams)
    (c d : List (FGBlock gp.n)) : ∀ s s', M.run gp c = some s → M.run gp (c ++ d) = some s' →
      ∀ k' ∈ M.applied s'.2, ∃ k ∈ M.applied s.2, k ≤ k' := by
  induction d using List.reverseRecOn with
  | nil =>
    intro s s' h h' k' hk
    rw [List.append_nil, h] at h'
    obtain rfl := Option.some.inj h'
    exact ⟨k', hk, le_rfl⟩
  | append_singleton d B ih =>
    intro s s' h h' k' hk
    rw [← List.append_assoc] at h'
    have h2 := h'
    rw [M.run_append] at h2
    obtain ⟨p, hp, -⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨k₁, hk₁, hle₁⟩ := (hM gp (c ++ d) p hp).2 B s' h' k' hk
    obtain ⟨k, hk, hle⟩ := ih s p h hp k₁ hk₁
    exact ⟨k, hk, hle.trans hle₁⟩

/-- **Tables only move forward.** Every table of an accepted chain starts with a table of each of
its accepted prefixes. -/
theorem tables_after_final {M : Mechanism} (hM : M.Forward) {gp : FGParams}
    {c c' : List (FGBlock gp.n)} (hc : c <+: c') (ha : M.run gp c ≠ none) :
    ∀ H' ∈ M.tables gp c', ∃ H ∈ M.tables gp c, H <+: H' := by
  obtain ⟨d, rfl⟩ := hc
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp ha
  intro H' hH'
  unfold Mechanism.tables at hH' ⊢
  rw [hs]
  cases hs' : M.run gp (c ++ d) with
  | none => rw [hs'] at hH'; simp at hH'
  | some s' =>
    rw [hs'] at hH'
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hH'
    obtain ⟨k, hk, hle⟩ := forward_counts hM gp c d s s' hs hs' k' hk'
    refine ⟨_, List.mem_map.mpr ⟨k, hk, rfl⟩, ?_⟩
    have h1 : requests c <+: requests (c ++ d) := by
      unfold requests txs
      rw [List.flatMap_append, List.filter_append]
      exact List.prefix_append _ _
    have h2 : (requests c).take k <+: requests (c ++ d) := (List.take_prefix _ _).trans h1
    refine List.prefix_of_prefix_length_le h2 (List.take_prefix _ _) ?_
    rw [List.length_take, List.length_take]
    have := h1.length_le
    omega

section Run
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (K : Advert) (M : Mechanism) (N : Host F (pubOf E)) (rho : Run F E)

/-- The table `H` is superseded at cut `i`: an honest node has finalized a block all of whose tables
apply every request of `H` and more. -/
def Superseded (i : Nat) (H : List Tx) : Prop :=
  ∃ u, HonestCut rho u i ∧ tablesOf M N (finalChain (nodeAt N rho u i)) ≠ [] ∧
    ∀ H₀ ∈ tablesOf M N (finalChain (nodeAt N rho u i)), H <+: H₀ ∧ H ≠ H₀

/-- **The active set has less than `β` of faults at every time.** The active tables at a cut are
those of the honest nodes' heads and those that test a block which an honest node is then the first
to accept, without the superseded ones. -/
def ActiveBelow : Prop :=
  ∀ v i c, HonestCut rho v i → (c = headAt N rho v i ∨ ∃ j b, i = j + 1 ∧
      FirstAccepts N rho v j c b) → ∀ H ∈ tablesOf M N c, ¬ Superseded M N rho i H →
    0 < weightIn rho H Finset.univ ∧ (weightIn rho H (rho.faultyAt (rho.cutTime i)) : ℚ) <
      K.params.β * weightIn rho H Finset.univ

/-- No honest node is the first to accept a block built on a superseded table. -/
def NoRevival : Prop :=
  ∀ v i c b, FirstAccepts N rho v i c b → ∀ H ∈ tablesOf M N c, ¬ Superseded M N rho (i + 1) H

variable {K M N rho}

/-- **The bound on the active set gives the premise of the healthy rows.** -/
theorem faultsBelow_of_active (h : ActiveBelow K M N rho) (hN : NoRevival M N rho) :
    FaultsBelow K M N rho := fun v i c b hf H hH =>
  h v (i + 1) c hf.1 (Or.inr ⟨i, b, rfl, hf⟩) H hH (hN v i c b hf H hH)

/-- **A node does not revive what it has itself finalized past**: no table of an accepted chain
that extends its finalized chain is superseded by it. -/
theorem not_superseded_by_final (hM : M.Forward) {u : V} {i : Nat}
    {c : List (FGBlock N.P.n)} (hc : finalChain (nodeAt N rho u i) <+: c)
    (ha : M.run N.P.fg (finalChain (nodeAt N rho u i)) ≠ none) {H : List Tx}
    (hH : H ∈ tablesOf M N c) :
    ¬ ∀ H₀ ∈ tablesOf M N (finalChain (nodeAt N rho u i)), H <+: H₀ ∧ H ≠ H₀ := by
  intro h
  obtain ⟨H₀, h₀, hp⟩ := tables_after_final hM hc ha H hH
  exact (h H₀ h₀).2 ((h H₀ h₀).1.eq_of_length_le hp.length_le)

end Run

end Consensus.Goldilocks.TableRule
end
