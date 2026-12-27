module
public import ConsensusLeanTest.Layers.Slots.EpbsFinality
public import ConsensusLeanTest.Layers.Slots.EpbsRunObligations
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Slots.EpbsBlocks
import ConsensusLeanTest.Layers.Slots.EpbsPlaces
import ConsensusLeanTest.Layers.Slots.NamesMoves
import ConsensusLeanTest.Layers.Slots.NamesProof

public section

/-! # What blocks of today's ePBS do to finality

`stepped`: a block is one step of today's state transition above its parent (`Slots/NamesMoves`). A
payload changes nothing: it comes in the same slot, with the state and the votes of its block. So
`ChainMoves` gives `Today.Moves` for the run. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Epbs Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run} [Ordered r]

private theorem finite_below (hc : Clean r) (b : Spot r) : ({a | a ≤ b} : Set (Spot r)).Finite := by
  have h1 := Reading.finite_below (sound hc) b.block
  refine ((h1.prod (Set.toFinite ({.open, .paid, .missed} : Set Payload))).image fun x : Name r × Payload => (⟨x.1, x.2⟩ : Spot r)).subset ?_
  rintro ⟨a, p⟩ h
  exact ⟨(a, p), ⟨block_le h, by cases p <;> simp⟩, rfl⟩

/-- The place below a block is a settled payload of its parent. -/
theorem below_block {a : Spot r} {n : Name r} (h : a ⋖ ⟨n, .open⟩) (hc : Clean r) : a.block ⋖ n := by
  have hp : a.payload ≠ .open := fun hp => (from_open' h hp (finite_below hc _)).1 rfl
  rcases (show a ≤ _ from h.1.le) with ⟨-, h1 | h1⟩ | ⟨-, h1 | ⟨d, h1, h2, h3⟩⟩
  · exact absurd h1 hp
  · exact absurd h1 hp
  · exact absurd h1 hp
  rcases h2.eq_or_lt with rfl | h2
  · exact h1
  · exact (h.2 (c := ⟨d, .open⟩) (lt_of_le_of_ne (.inr ⟨h1.1, .inr ⟨d, h1, le_rfl, h3⟩⟩) fun e => h1.1.ne (congrArg Place.block e))
      (lt_of_le_of_ne (open_le.2 h2.le) fun e => h2.ne (congrArg Place.block e))).elim

/-- **Places have the chain states of their blocks**, and a payload changes nothing. -/
theorem stepped (hc : Clean r) (ho : (honest r).Nonempty) :
    Stepped (params r).toParams.fg r.2.key (named r) (fun X => Reading.chain X.block) (fun X => Reading.onChain X.block) (fun X => slot X.block) :=
  have N := Reading.stepped (sound hc) (slot_bot hc ho) fun _ hA _ => slot_eq hc ⟨hA, rfl⟩
  { tree := TodayEpbs.tree N.tree
    finite := finite_below hc
    quorum := N.quorum
    all := N.all
    names := fun _ _ h => congrArg (fun X : Spot r => X.block.root) h
    genesis := rfl
    start := N.start
    state := fun b => N.state b.block
    step := by
      rintro a ⟨n, q⟩ h
      by_cases hq : q = .open
      · subst hq
        exact (N.step _ _ (below_block h hc)).imp_left fun ⟨D, h1, h2, h3⟩ => ⟨D, h1, congrArg (Place.mk · .open) h2, h3⟩
      · obtain rfl := from_open h hq
        exact .inr ⟨rfl, rfl, .inl rfl⟩ }

omit [Ordered r] in
/-- What chains record of finality is read off their states. -/
theorem readsStates : ReadsStates (gp := (params r).toParams.fg) (named r) (fun X => Reading.chain X.block) r.2.key (fun X => Reading.onChain X.block) (record r) justified where
  height _ := rfl
  final b := by
    change Option.map onSpot (if 0 < (Reading.chain b.block).hF then some _ else none) = _
    split <;> rfl
  justified b := by
    change Option.map onSpot (if 0 < (Reading.chain b.block).hj then some _ else none) = _
    split <;> rfl
  leaving b := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩

/-- **Today's state transition moves finality** as the paper level asks. -/
theorem moves (hc : Clean r) (ho : (honest r).Nonempty) : Today.Moves (record r) justified (votes r) :=
  (stepped hc ho).moves readsStates rfl (fun _ => rfl) rfl

end Consensus.Layers.Slots.EpbsRun
end
