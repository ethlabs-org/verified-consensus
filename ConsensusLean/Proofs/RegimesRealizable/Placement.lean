module
public import ConsensusLean.Proofs.RegimesRealizable.Selection

public section

/-! # Witness selections around a given fault index

The stock witnesses move the faulty validator to an index of their choice. A witness whose fault
index `z` is given instead (a light slot of a stake table) keeps `z` and chooses the rest around
it: the participation committee `placedCommittee` (a fixed set as it is, a sized set avoiding `z`
whenever the size leaves room), and the selection `placeSel`, in which an honest index `q`
proposes every slot outside a chosen set of bad slots, where `z` proposes. -/

namespace Consensus.Shape

open Blocks
open Consensus.Model (SelSpec pubOf protoOf)

variable {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]

/-- An admissible key set for a specification that avoids index `z` unless the specification
forces it: the fixed set, or the keys `1, …, m` with `0` and `z` exchanged. -/
def placeKeys {N : Nat} (z : Fin N) : SelSpec N → Finset (Fin N)
  | .fixed T => T
  | .sized m => (extremalKeys (.sized m)).map (Equiv.swap ⟨0, z.pos⟩ z).toEmbedding

theorem placeKeys_admits {N : Nat} (z : Fin N) (s : SelSpec N) : s.Admits (placeKeys z s) := by
  cases s with
  | fixed T => rfl
  | sized m =>
    change (Finset.map _ (extremalKeys (.sized m))).card = min m N
    rw [Finset.card_map]
    exact extremalKeys_admits (.sized m)

variable (F : ChainShapeFamily O Info) {V : Type} [Fintype V]

/-- The participation committee around `z`: every key without a participation kind, else the
placed keys of the participation kind's specification. -/
def placedCommittee (E : Env V) (z : Fin (Fintype.card V)) : Finset (Fin (Fintype.card V)) :=
  (F (pubOf E)).skel.participationKind.elim Finset.univ
    fun k => placeKeys z ((F (pubOf E)).skel.kindSel k)

/-- The placed selection: index `z` proposes at the slots with `bad s`, index `q` at every other
slot, the participation kind selects `placedCommittee` at every slot, and every other role is
selected as by `extremalSel`. -/
def placeSel (E : Env V) (bad : Slot → Bool) (z q : Fin (Fintype.card V)) :
    (protoOf (compiled F) E).Role → Finset (Fin (Fintype.card V)) :=
  fun r => match r with
    | .proposer s => if bad s then {z} else {q}
    | .duty _ k => if (F (pubOf E)).skel.participationKind = some k then placedCommittee F E z
        else extremalSel F E r
    | .poll => extremalSel F E r

theorem placeSel_proposer (E : Env V) (bad : Slot → Bool) (z q : Fin (Fintype.card V))
    (s : Slot) :
    placeSel F E bad z q (ShapeRole.proposer s : ShapeRole (F (pubOf E)).skel.Kind) =
      if bad s then {z} else {q} := by rfl

/-- With one proposer per slot, the placed selection is admissible. -/
theorem placeSel_admits (E : Env V) (bad : Slot → Bool) (z q : Fin (Fintype.card V))
    (hF : ∀ s, (F (pubOf E)).skel.proposerSel s = .sized 1) :
    (protoOf (compiled F) E).SelAdmits (placeSel F E bad z q) := by
  intro r
  cases r with
  | proposer s =>
    change SelSpec.Admits ((F (pubOf E)).skel.proposerSel s) (if bad s then {z} else {q})
    rw [hF]
    change (if bad s then {z} else {q} : Finset (Fin (Fintype.card V))).card =
      min 1 (Fintype.card V)
    have := z.pos
    split_ifs <;> rw [Finset.card_singleton] <;> omega
  | poll => exact extremalSel_admits F E .poll
  | duty s k =>
    change ((F (pubOf E)).skel.kindSel k).Admits
      (if (F (pubOf E)).skel.participationKind = some k then placedCommittee F E z
        else extremalSel F E (.duty s k))
    split_ifs with hk
    · unfold placedCommittee
      rw [hk]
      exact placeKeys_admits z _
    · exact extremalSel_admits F E (.duty s k)

/-- Under the placed selection every selected committee is the placed committee. -/
theorem placeSel_selected [DecidableEq V] (E : Env V) (bad : Slot → Bool)
    (z q : Fin (Fintype.card V)) (key : Fin (Fintype.card V) ≃ V) (t : Time) :
    (shapeProgress F V).selected E (key, placeSel F E bad z q) t =
      (placedCommittee F E z).map key.toEmbedding := by
  unfold placedCommittee
  cases hk : (F (pubOf E)).skel.participationKind with
  | none => simp [shapeProgress, Model.sysExternal, protoOf, compiled, compile, hk]
  | some k => simp [shapeProgress, Model.sysExternal, protoOf, compiled, compile, placeSel,
      placedCommittee, hk]

end Consensus.Shape

end
