module
public import ConsensusLeanTest.Layers.Generic.Step

public section

/-! # Guarantees carry over a step -/

namespace Consensus.Layers

variable {V L L' Item Item' : Type} {d : Shown V L' Item'} {a : Shown V L Item}
  {R' R : V → Int → Prop} {at' : Nat → Nat} {ledger : L → L'} {f' g' : V → Nat → L'}
  {f g : V → Nat → L} {from' t₀ D' D : Int}

/-- Agreement carries over. -/
theorem Reads.agree (h : Reads d a R' R at' ledger f' f from' t₀) (ha : a.AgreeAmong R f t₀) :
    d.AgreeAmong R' f' from' := by
  intro u v i j hi hti hj htj hu hv
  rw [h.read u i hi hti hu, h.read v j hj htj hv]
  exact (ha u v _ _ (h.occurs i hi hti).1 (h.occurs i hi hti).2 (h.occurs j hj htj).1
    (h.occurs j hj htj).2 (h.reader u i hi hti hu) (h.reader v j hj htj hv)).imp
    (h.below _ _) (h.below _ _)

/-- That reads only grow carries over. -/
theorem Reads.grows (h : Reads d a R' R at' ledger f' f from' t₀) (ha : a.GrowsAmong R f t₀) :
    d.GrowsAmong R' f' from' := by
  intro v i j hi hti hij hj htj hu hv
  rw [h.read v i hi hti hu, h.read v j hj htj hv]
  exact h.below _ _ (ha v _ _ (h.occurs i hi hti).1 (h.occurs i hi hti).2 (h.mono i j hij)
    (h.occurs j hj htj).1 (h.occurs j hj htj).2 (h.reader v i hi hti hu) (h.reader v j hj htj hv))

/-- **Safety carries over.** -/
theorem Reads.safe (h : Reads d a d.ready a.ready at' ledger f' f from' t₀) (ha : a.Safe f t₀) :
    d.Safe f' from' :=
  ⟨h.agree ha.agree, h.grows ha.grows, fun v i hi ht hv => h.read v i hi ht hv ▸
    h.proper _ (ha.proper v _ (h.occurs i hi ht).1 (h.occurs i hi ht).2 (h.reader v i hi ht hv))⟩

/-- **Accountability carries over, if the evidence does the way back**: whatever convicts enough
validators in the simple run must convict enough in the detailed one. -/
theorem Reads.accountable {C' C : V → Nat → V → Nat → Prop}
    (h : Reads d a d.honest a.honest at' ledger f' f from' t₀) (h₀ : ∀ i, d.occurs i → from' ≤
      d.time i) (back : ∀ u i v j, C u (at' i) v (at' j) → C' u i v j) (ha : a.Accountable C f) :
    d.Accountable C' f' := by
  intro u v i j hi hj hu hv
  rw [h.read u i hi (h₀ i hi) hu, h.read v j hj (h₀ j hj) hv]
  exact (ha u v _ _ (h.occurs i hi (h₀ i hi)).1 (h.occurs j hj (h₀ j hj)).1
    (h.reader u i hi (h₀ i hi) hu) (h.reader v j hj (h₀ j hj) hv)).imp
    (Or.imp (h.below _ _) (h.below _ _)) (back u i v j)

/-- **Nesting carries over**, if both ledgers are read at the same simple moment. -/
theorem Reads.nested (h : Reads d a d.honest a.honest at' ledger f' f from' t₀)
    (hg : Reads d a d.honest a.honest at' ledger g' g from' t₀)
    (h₀ : ∀ i, d.occurs i → from' ≤ d.time i) (ha : a.Nested f g) : d.Nested f' g' := by
  intro v i hi hv
  rw [h.read v i hi (h₀ i hi) hv, hg.read v i hi (h₀ i hi) hv]
  exact h.below _ _ (ha v _ (h.occurs i hi (h₀ i hi)).1 (h.reader v i hi (h₀ i hi) hv))

/-- **Liveness carries over, with its deadline**, once the deadlines fit. -/
theorem Deadlines.live {well' well : Int → Prop}
    (h : Deadlines d a ledger f' f from' D' t₀ D well' well) (ha : a.Live f t₀ D well) :
    d.Live f' from' D' well' := by
  intro x t t' hx ht hl hw v hv
  obtain ⟨y, u, u', hy, hu, hl', hw', hv', he, hlist⟩ := h.offered x t t' hx ht hl hw v hv
  exact he ▸ hlist _ (ha y u u' hy hu hl' hw' v hv')

/-- **What lasts through an outage carries over**, once the times around it fit. -/
theorem Spans.kept {T' T : Int} (h : Spans d a ledger f' g' f g T' from' T t₀)
    (ha : a.Kept f g T t₀) : d.Kept f' g' T' from' := by
  intro v hv t ht hl u hu
  obtain ⟨hv', h1⟩ := h.source v hv
  obtain ⟨t', ht', hl', hu', h2⟩ := h.target t ht hl u hu
  exact h.trans _ _ _ h1 (h.trans _ _ _ (h.below _ _ (ha v hv' t' ht' hl' u hu')) h2)

variable {DS : System V L' Item'} {AS : System V L Item} {s : Service}
  {G' : DS.Run → (V → Nat → L') → Prop} {G : AS.Run → (V → Nat → L) → Prop}

/-- **A promise carries over a step**, if on each run the ledger comes from a simple one and the
guarantee does too. -/
theorem Step.promises (T : Step DS AS) (h : ∀ f', DS.read s = some f' → ∃ f, AS.read s = some f ∧
    ∀ r, DS.Rules r → ¬ DS.broken r → G (T.run r) (f (T.run r)) → G' r (f' r))
    (hA : AS.Promises s G) : DS.Promises s G' := by
  intro f' hf' r hr
  by_cases hb : DS.broken r
  · exact Or.inl hb
  · obtain ⟨f, hf, hG⟩ := h f' hf'
    obtain ⟨h1, h2⟩ := T.rules r hr hb
    exact Or.inr (hG r hr hb ((hA f hf _ h1).resolve_left h2))

/-- The same for what holds on every run. -/
theorem Step.always (T : Step DS AS) (hT : T.OnEveryRun) (h : ∀ f', DS.read s = some f' →
    ∃ f, AS.read s = some f ∧ ∀ r, DS.Rules r → G (T.run r) (f (T.run r)) → G' r (f' r))
    (hA : AS.Always s G) : DS.Always s G' := fun f' hf' r hr =>
  let ⟨f, hf, hG⟩ := h f' hf'
  hG r hr (hA f hf _ (hT r hr))

end Consensus.Layers
end
