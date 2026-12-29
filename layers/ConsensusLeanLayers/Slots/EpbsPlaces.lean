module
public import ConsensusLeanLayers.Slots.EpbsMoments
public import ConsensusLeanLayers.Slots.EpbsSees
import ConsensusLeanLayers.Slots.EpbsProposals
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

public section

/-! # The places that an ePBS node has in a run

`Good.sees` says that the limits by which the level finds a head are those of the node's own frame.
So the rules of `EpbsHeads`, `EpbsVoter` and `EpbsResults` apply at each moment of a run. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Chain Epbs Framed

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- A block that an honest node held is the one that its name names. -/
theorem Is.eq (hc : Faithful r) {a : Name r} {A B : Beacon (Fintype.card V)} (hA : Is a A) (hB : Is a B) : A = B := (sound hc).coherent.1 hA.1 hB.1 (hA.2.trans hB.2.symm)

/-- The slot of a name. -/
theorem slot_eq (hc : Faithful r) {a : Name r} {A : Beacon (Fintype.card V)} (hA : Is a A) : slot a = A.slot := by
  have h : ∃ A, Is a A := ⟨A, hA⟩
  unfold slot
  rw [dite_eq_left h, Is.eq hc h.choose_spec hA]

theorem onPayload_iff (hc : Faithful r) {a : Name r} {A : Beacon (Fintype.card V)} (hA : Is a A) : onPayload a ↔ A.acPayload.parentPayload.isSome :=
  ⟨fun ⟨_, hB, h⟩ => Is.eq hc hB hA ▸ h, fun h => ⟨A, hA, h⟩⟩

theorem open_le [Ordered r] {b : Name r} {X : Spot r} : (⟨b, .open⟩ : Spot r) ≤ X ↔ b ≤ X.block :=
  ⟨fun h => h.elim (fun h => h.1.le) fun h => h.1.le, fun h => h.eq_or_lt.elim (fun h => .inl ⟨h, .inl rfl⟩) fun h => .inr ⟨h, .inl rfl⟩⟩

namespace Good

variable {t : Time} {m : Moment r}

/-- Its store is one of the run. -/
theorem isStore (h : Good t m) : (reading r).IsStore m.fg := ⟨h.fine.reach, h.honest⟩

theorem is (h : Good t m) {A : Beacon (Fintype.card V)} (hA : A ∈ m.fg.tree) : Is (⟨A.root⟩ : Name r) A := ⟨h.honest hA, rfl⟩

/-- **Where the head may stop**, for places. -/
theorem stop_iff [Ordered r] (hc : Faithful r) (h : Good t m) (X : Spot r) : X ∈ (m.known.limits (record r)).stop ↔
    ∃ C ∈ m.fg.toFrame.viableHeads, C.root = X.block.root ∧ (X.payload = .paid → ReadyPayload C m.ac.holds m.ac.sampled id) := by
  let K : Known (Name r) := ⟨{a | ∃ A ∈ m.fg.tree, A.root = a.root}, ⟨m.fg.F.root⟩, (reading r).pairOf m.fg⟩
  have key := h.isStore.stop_iff (sound hc) (K := K) (fun _ => Iff.rfl) rfl X.block
  have hF : m.fg.F ∈ m.fg.tree := (Goldilocks.Store.cache_invariants _ _ _ _ h.fine.reach).1
  have most : ∀ n, (∀ c ∈ m.has, (record r).height c ≤ n) ↔ ∀ c ∈ K.chains, (reading r).record.height c ≤ n := by
    intro n
    constructor
    · rintro h c ⟨A, hA, e⟩; exact h ⟨c, .open⟩ ⟨A, hA, e, nofun⟩
    · rintro h c ⟨A, hA, e, -⟩; exact h c.block ⟨A, hA, e⟩
  have just : (∀ J, m.known.justified = some ((record r).height X, J) → J ≤ X) ↔ ∀ J, K.justified = some ((reading r).record.height X.block, J) → J ≤ X.block := by
    constructor
    · intro h J hJ
      exact open_le.1 (h ⟨J, .open⟩ (congrArg (Option.map onSpot) hJ))
    · intro h J hJ
      obtain ⟨⟨j, a⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hJ
      cases h2
      exact open_le.2 (h a h1)
  have rest : X ∈ (m.known.limits (record r)).stop ↔ X ∈ m.has ∧ X.block ∈ (K.limits (reading r).record).stop := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h1' : X ∈ m.has := h1
      obtain ⟨A, hA, e, -⟩ := id h1'
      exact ⟨h1, ⟨A, hA, e⟩, open_le.1 h2, h3.imp (most _).1 fun h => ⟨(most _).1 h.1, just.1 h.2⟩⟩
    · rintro ⟨h1, -, h2, h3⟩
      exact ⟨h1, open_le.2 h2, h3.imp (most _).2 fun h => ⟨(most _).2 h.1, just.2 h.2⟩⟩
  rw [rest, key]
  constructor
  · rintro ⟨⟨A, hA, e, h1⟩, h2, B, hB, e', h3⟩
    obtain rfl := h.fine.one hA hB (e.trans e'.symm)
    refine ⟨A, ⟨hA, (h.isStore.le_iff (sound hc) hF hA).1 ?_, h3⟩, e, h1⟩
    rw [show (⟨A.root⟩ : Name r) = X.block from Slots.Name.ext e]; exact h2
  · rintro ⟨C, ⟨hC, hFC, hv⟩, e, h1⟩
    refine ⟨⟨C, hC, e, h1⟩, ?_, C, hC, e, hv⟩
    rw [← show (⟨C.root⟩ : Name r) = X.block from Slots.Name.ext e]
    exact (h.isStore.le_iff (sound hc) hF hC).2 hFC

/-- **The limits of a node are those of its frame.** -/
theorem sees [Ordered r] (hc : Faithful r) (h : Good t m) : EpbsRules.Sees Slots.Name.root slot m.ac.holds m.ac.sampled m.fg.toFrame (m.known.limits (record r)) where
  ok := Goldilocks.Store.frame_realization _ _ _ _ h.fine.reach
  tree := Reading.tree (sound hc)
  inj _ _ e := Slots.Name.ext e
  root := rfl
  named C _ := ⟨⟨C.root⟩, rfl⟩
  above c C hC e := by
    obtain rfl : (⟨C.root⟩ : Name r) = c := Slots.Name.ext e
    exact (h.isStore.le_iff (sound hc) (Goldilocks.Store.cache_invariants _ _ _ _ h.fine.reach).1 hC.1).2 hC.2
  below c C hC e a ha hF := by
    obtain rfl : (⟨C.root⟩ : Name r) = c := Slots.Name.ext e
    obtain ⟨A, hA, e, -⟩ := (h.isStore.below_iff (sound hc) hC.1).1 ha
    obtain rfl : (⟨A.root⟩ : Name r) = a := Slots.Name.ext e
    exact ⟨A, ⟨hA, (h.isStore.le_iff (sound hc) (Goldilocks.Store.cache_invariants _ _ _ _ h.fine.reach).1 hA).1 hF⟩, rfl⟩
  slot c C hC e := slot_eq hc ⟨h.honest hC.1, e⟩
  next a c A hA C hC eA eC := by
    obtain rfl : (⟨C.root⟩ : Name r) = c := Slots.Name.ext eC
    rw [eA]
    exact Reading.covBy_iff (sound hc) (h.honest hC.1)
  pays c A hA C hC e hp := by
    rw [onPayload_iff hc ⟨h.honest hC.1, e⟩]
    rcases h.fine.pays A hA.1 C hC.1 hp with e | e <;> simp [e]
  ready A hA C hC := h.fine.ready A hA.1 C hC.1
  stop X := h.stop_iff hc X

end Good

end Consensus.Layers.Slots.EpbsRun
end
