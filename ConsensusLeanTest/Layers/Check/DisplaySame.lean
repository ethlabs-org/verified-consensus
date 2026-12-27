module
public import ConsensusLeanTest.Layers.Chain.Output

public section

/-! # Two outputs that readers cannot tell apart

Two outputs are the same if they ask the same nodes, count the same slots, and show the same to
those who are asked. What is claimed of readers then holds for both. -/

namespace Consensus.Layers.Chain.Display

variable {V B T : Type}

/-- **Readers cannot tell `d` and `d'` apart.** -/
structure Same [PartialOrder B] (d d' : Display V B T) : Prop where
  reads : ∀ v t, d.reads v t ↔ d'.reads v t
  slot : ∀ t, d.slot t = d'.slot t
  next : ∀ t, d.next t = d'.next t
  shows : ∀ v t, d'.reads v t → ∀ C, d.Shows v t C ↔ d'.Shows v t C

namespace Same

variable [PartialOrder B] {d d' : Display V B T} (h : Same d d') {o : Outcome V B} {life g : Nat}
include h

theorem safe [Preorder T] {first : Nat} (H : d.Safe o life g first) : d'.Safe o life g first := by
  intro u t C h1 h2 h3 h4
  rw [← h.slot] at h1 h3
  obtain ⟨a, b, c⟩ := H u t C h1 ((h.reads u t).2 h2) h3 ((h.shows u t h2 C).2 h4)
  refine ⟨fun v t' C' i1 i2 i3 i4 => ?_, fun t' i1 i2 i3 => ?_, fun v t' i1 i2 i3 => ?_⟩
  · rw [← h.slot] at i1 i3
    exact a v t' C' i1 ((h.reads v t').2 i2) i3 ((h.shows v t' i2 C').2 i4)
  · rw [← h.slot] at i3
    exact (h.shows u t' i2 C).1 (b t' i1 ((h.reads u t').2 i2) i3)
  · rw [← h.slot] at i1 i3
    rw [← h.next] at i1
    exact (h.shows v t' i2 C).1 (c v t' i1 ((h.reads v t').2 i2) i3)

theorem hasAll (H : d.HasAll o life g) : d'.HasAll o life g := by
  intro s u C h1 h2 v t h3 h4 h5 h6
  rw [← h.slot] at h3 h5 h6
  exact (h.shows v t h4 C).1 (H s u C h1 h2 v t h3 ((h.reads v t).2 h4) h5 h6)

theorem live {progress : Nat → Prop} (H : d.Live o life g progress) :
    d'.Live o life g progress := by
  intro s p Q h1 h2 h3 v t h4 h5 h6
  rw [← h.slot] at h4 h6
  exact (h.shows v t h5 _).1 (H s p Q h1 h2 h3 v t h4 ((h.reads v t).2 h5) h6)

theorem recovered [Preorder T] {a : Nat} (H : d.Recovered o a) : d'.Recovered o a :=
  ⟨h.hasAll H.hasAll, h.live H.live, fun p X hX => h.safe (H.safe p X hX)⟩

end Same

end Consensus.Layers.Chain.Display
end
