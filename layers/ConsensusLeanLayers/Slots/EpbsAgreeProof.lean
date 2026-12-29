module
public import ConsensusLeanLayers.Slots.EpbsAgree
public import ConsensusLeanLayers.Slots.EpbsRunObligations
import ConsensusLeanLayers.Slots.EpbsCorrect
import ConsensusLeanLayers.Slots.EpbsHealthyProof
import ConsensusLeanLayers.Slots.EpbsHealthySlots
import ConsensusLeanLayers.Slots.EpbsPersists
import ConsensusLeanLayers.Slots.EpbsPlaces
import ConsensusLeanLayers.Slots.EpbsSituations
import ConsensusLeanLayers.Slots.EpbsSound
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

public section

/-! # ePBS users agree on blocks and on payloads: the proof

`usersAgree` is for the stock quorum rule. `sleepyAgree` (`EpbsCorrect`), `healed_agree`
(`EpbsHealthyProof`) and `readStays` (`EpbsPersists`) say the same for any rule by which the faulty
decide nothing alone and, in a healthy run, the honest are enough. There it comes from the output of
the paper level: what a node shows is a place, a block with what is decided about its payload, and
the order of places is ancestry (`EpbsLedger`).

`one_payload` says what this means for a payload: if two users agree, it is not so that one reads
that the payload of a block is there, and the other that the chain went on without it. -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

variable (ep V) in
/-- **Users agree on blocks and on payloads.** -/
theorem usersAgree : UsersAgree ep V := fun hq r hv hd => by
  have hc : Clean r := { valid := hv.1, signed := hv.2, digests := hd, quorum := hq }
  have hf := hc.toFaithful
  exact
    { sleepy := fun h =>
        ⟨fun u =>
          have : Nonempty V := ⟨u⟩
          (sleepyAgree hf (noneAlone_of hc (sleepy_good hf h).1) h).compatible u,
        fun u =>
          have : Nonempty V := ⟨u⟩
          (sleepyAgree hf (noneAlone_of hc (sleepy_good hf h).1) h).grows u⟩
      healed := fun _ _ _ hcap ht h hled =>
        ⟨fun u =>
          have : Nonempty V := ⟨u⟩
          (healed_agree hf (quorate hc h) ht hcap (whole (healthy_service h)) id hled).compatible u,
        fun u =>
          have : Nonempty V := ⟨u⟩
          (healed_agree hf (quorate hc h) ht hcap (whole (healthy_service h)) id hled).grows u⟩
      outage := fun _ _ _ h u =>
        have : Nonempty V := ⟨u⟩
        readStays hf (noneAlone_of hc (outage_good hf h).1) h u }

/-- Beyond a node that says what became of the payload of a block come only later blocks. -/
private theorem beyond {n : Nat} {Φ : Frame n}
    (one : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {x z : Node} (hx : x.status ≠ .pending)
    (h : Extends Φ x z) :
    z = x ∨ ∃ B ∈ Φ.tree, ∃ C ∈ Φ.tree, B.root = x.root ∧ C.root = z.root ∧ B.slot < C.slot := by
  induction h with
  | refl => exact .inl rfl
  | @tail z w _ he ih =>
    obtain ⟨A, hA, hz, ⟨hp, hw, -⟩ | ⟨-, D, hD, hw, hAD⟩⟩ := he
    · rcases ih with rfl | ⟨B, hB, C, hC, h1, h2, h3⟩
      · exact absurd hp hx
      · exact .inr ⟨B, hB, C, hC, h1, h2.trans (hz.symm.trans hw.symm), h3⟩
    · rcases ih with rfl | ⟨B, hB, C, hC, h1, h2, h3⟩
      · exact .inr ⟨A, hA, D, hD, hz, hw, hAD.2.1⟩
      · obtain rfl := one hC hA (h2.trans hz.symm)
        exact .inr ⟨B, hB, D, hD, h1, hw, h3.trans hAD.2.1⟩

/-- **Users who agree say the same of a payload.** If the tips `x` and `y` are compatible, then not
one of them builds on block `b` with its payload and the other on `b` without it. -/
theorem one_payload [Nonempty V] (hc : Faithful r) {x y : Node} {b : Nat}
    (h : CompatibleNodes r x y) (hx : RunExtends r ⟨b, .full⟩ x) :
    ¬ RunExtends r ⟨b, .empty⟩ y := by
  rintro ⟨B, hB, hy⟩
  obtain ⟨A, -, hx⟩ := hx
  have one : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    fun _ h1 _ h2 => (sound hc).coherent.1 h1 h2
  let Φ : Frame (Fintype.card V) := ⟨HonestBlocks r, B, ∅⟩
  -- one of the tips is above both
  obtain ⟨z, h1, h2⟩ : ∃ z, Extends Φ ⟨b, .full⟩ z ∧ Extends Φ ⟨b, .empty⟩ z := by
    rcases h with ⟨_, -, h⟩ | ⟨_, -, h⟩
    · exact ⟨y, Relation.ReflTransGen.trans hx h, hy⟩
    · exact ⟨x, hx, Relation.ReflTransGen.trans hy h⟩
  have no : ∀ {s t : Status}, s ≠ .pending → s ≠ t → ¬ Extends Φ ⟨b, s⟩ ⟨b, t⟩ :=
    fun hs hst h => by
      rcases beyond (Φ := Φ) one hs h with e | ⟨C, hC, D, hD, h3, h4, h5⟩
      · exact hst (congrArg Node.status e).symm
      · obtain rfl := one hC hD (h3.trans h4.symm)
        exact lt_irrefl _ h5
  exact (extends_total (Φ := Φ) one h1 h2).elim (no nofun nofun) (no nofun nofun)

end Consensus.Layers.Slots.EpbsRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.EpbsRun.usersAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.EpbsRun.usersAgree

/-- info: 'Consensus.Layers.Slots.EpbsRun.one_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.EpbsRun.one_payload
end
