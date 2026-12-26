module
public import ConsensusLeanTest.Layers.Generic.Step

public section

/-! # Guarantees carry over a step -/

namespace Consensus.Layers

variable {V L L' Item Item' : Type} {d : Shown V L' Item'} {a : Shown V L Item}
  {R' R : V → Int → Prop} {at' : Nat → Nat} {ledger : L → L'} {f' g' : V → Nat → L'}
  {f g : V → Nat → L} {from' t' t₀ t D' D : Int}

/-- Agreement carries over. -/
theorem Reads.agree (h : Reads d a R' R at' ledger f' f from' t' t₀ t)
    (ha : a.AgreeAmong R f t₀ t) :
    d.AgreeAmong R' f' from' t' := by
  intro u v i j hi hj hu hv
  rw [h.read u i hi hu, h.read v j hj hv]
  exact (ha u v _ _ (h.within i hi) (h.within j hj) (h.reader u i hi hu) (h.reader v j hj hv)).imp
    (h.below _ _) (h.below _ _)

/-- That reads only grow carries over. -/
theorem Reads.grows (h : Reads d a R' R at' ledger f' f from' t' t₀ t)
    (ha : a.GrowsAmong R f t₀ t) :
    d.GrowsAmong R' f' from' t' := by
  intro v i j hi hij hj hu hv
  rw [h.read v i hi hu, h.read v j hj hv]
  exact h.below _ _ (ha v _ _ (h.within i hi) (h.mono i j hij) (h.within j hj) (h.reader v i hi hu)
    (h.reader v j hj hv))

/-- **Safety carries over.** -/
theorem Reads.safe (h : Reads d a d.ready a.ready at' ledger f' f from' t' t₀ t)
    (ha : a.Safe f t₀ t) : d.Safe f' from' t' :=
  ⟨h.agree ha.agree, h.grows ha.grows, fun v i hi hv => h.read v i hi hv ▸
    h.proper _ (ha.proper v _ (h.within i hi) (h.reader v i hi hv))⟩

/-- **Accountability carries over, if the evidence does the way back**: whatever convicts enough
validators in the simple run must convict enough in the detailed one. -/
theorem Reads.accountable {C' C : V → Nat → V → Nat → Prop} {t : Int → Int}
    (h : ∀ t', Reads d a d.honest a.honest at' ledger f' f from' t' t₀ (t t'))
    (h₀ : ∀ i, d.occurs i → from' ≤ d.time i)
    (back : ∀ u i v j, C u (at' i) v (at' j) → C' u i v j) (ha : a.Accountable C f) :
    d.Accountable C' f' := by
  intro u v i j hi hj hu hv
  have wi : d.Within from' (max (d.time i) (d.time j)) i := ⟨hi, h₀ i hi, by omega⟩
  have wj : d.Within from' (max (d.time i) (d.time j)) j := ⟨hj, h₀ j hj, by omega⟩
  rw [(h _).read u i wi hu, (h _).read v j wj hv]
  exact (ha u v _ _ ((h _).within i wi).1 ((h _).within j wj).1 ((h _).reader u i wi hu)
    ((h _).reader v j wj hv)).imp (Or.imp ((h 0).below _ _) ((h 0).below _ _)) (back u i v j)

/-- **Nesting carries over**, if both ledgers are read at the same simple moment. -/
theorem Reads.nested {t : Int → Int}
    (h : ∀ t', Reads d a d.honest a.honest at' ledger f' f from' t' t₀ (t t'))
    (hg : ∀ t', Reads d a d.honest a.honest at' ledger g' g from' t' t₀ (t t'))
    (h₀ : ∀ i, d.occurs i → from' ≤ d.time i) (ha : a.Nested f g) : d.Nested f' g' := by
  intro v i hi hv
  have wi : d.Within from' (d.time i) i := ⟨hi, h₀ i hi, Int.le_refl _⟩
  rw [(h _).read v i wi hv, (hg _).read v i wi hv]
  exact (h 0).below _ _ (ha v _ ((h _).within i wi).1 ((h _).reader v i wi hv))

/-- **Liveness carries over, with its deadline**, once the deadlines fit. -/
theorem Deadlines.live {well' well : Int → Prop}
    (h : Deadlines d a ledger f' f from' t' D' t₀ t D well' well) (ha : a.Live f t₀ t D well) :
    d.Live f' from' t' D' well' := by
  intro x b c' hx ht hl hw v hv
  obtain ⟨y, u, c, hy, hu, hl', hw', hv', he, hlist⟩ := h.offered x b c' hx ht hl hw v hv
  exact he ▸ hlist _ (ha y u c hy hu hl' hw' v hv')

/-- **What lasts through an outage carries over**, once the times around it fit. -/
theorem Spans.kept {T' T : Int} (h : Spans d a ledger f' g' f g T' from' t' T t₀ t)
    (ha : a.Kept f g T t₀ t) : d.Kept f' g' T' from' t' := by
  intro v hv c' ht hl u hu
  obtain ⟨hv', h1⟩ := h.source v hv
  obtain ⟨c, hc, hl', hu', h2⟩ := h.target c' ht hl u hu
  exact h.trans _ _ _ h1 (h.trans _ _ _ (h.below _ _ (ha v hv' c hc hl' u hu')) h2)

variable {DS : System V L' Item'} {AS : System V L Item} {s : Service}

/-- **A guarantee in a situation carries over a step**, if on each run and until each time the
ledger comes from a simple one, the situation is one of the simple run until some time, and the
guarantee until then carries over. All guarantees in situations have this form (`GoesOn`,
`SafeAgain`, `LiveAgain`, `Lasts`). -/
theorem Step.carries {X' : DS.Run → Int → Prop} {X : AS.Run → Int → Prop}
    {G' : DS.Run → (V → Nat → L') → Int → Prop} {G : AS.Run → (V → Nat → L) → Int → Prop}
    (T : Step DS AS) (h : ∀ f', DS.read s = some f' → ∃ f, AS.read s = some f ∧
      ∀ r t, DS.Rules r → DS.Until X' r t → ∃ u, AS.Until X (T.run r t) u ∧
        (G (T.run r t) (f (T.run r t)) u → G' r (f' r) t))
    (hA : AS.Always s fun r f => ∀ t, AS.Until X r t → G r f t) :
    DS.Always s fun r f => ∀ t, DS.Until X' r t → G' r f t := by
  intro f' hf' r hr t ht
  obtain ⟨f, hf, hG⟩ := h f' hf'
  obtain ⟨u, hu, hG⟩ := hG r t hr ht
  exact hG (hA f hf _ (T.rules r t hr ht.2) u hu)

/-- The same for what holds on every run. -/
theorem Step.always {G' : DS.Run → (V → Nat → L') → Prop} {G : AS.Run → (V → Nat → L) → Prop}
    (T : Step DS AS) (hT : T.OnEveryRun) (h : ∀ f', DS.read s = some f' →
    ∃ f, AS.read s = some f ∧ ∀ r, DS.Rules r → (∀ t, G (T.run r t) (f (T.run r t))) → G' r (f' r))
    (hA : AS.Always s G) : DS.Always s G' := fun f' hf' r hr =>
  let ⟨f, hf, hG⟩ := h f' hf'
  hG r hr fun t => hA f hf _ (hT r t hr)

end Consensus.Layers
end
