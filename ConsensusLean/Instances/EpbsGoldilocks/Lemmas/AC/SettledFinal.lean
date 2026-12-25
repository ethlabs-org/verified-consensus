module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledStep
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # What a record on a final node keeps

`KeepsSett L U`: the node grew from `L` to `U`, stays settled, and stays at its tick. The store
refuses a queued item whose parent is held at a slot at least the item's (`onBlock_refused`). -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- What a final node's records keep along the way: `U` grew from `L` and is settled if `L` is. -/
structure KeepsSett (L U : Local ep p) : Prop extends Mono L U where
  sett : Sett L → Sett U
  atTick : U.atTick = L.atTick

theorem KeepsSett.trans {L U W : Local ep p} (h : KeepsSett L U) (h' : KeepsSett U W) :
    KeepsSett L W where
  key := h'.key.trans h.key
  time := h'.time.trans h.time
  released := fun _ hx => h'.released (h.released hx)
  blocks := fun _ hx => h'.blocks (h.blocks hx)
  heads :=
    let ⟨l, hl⟩ := h.heads; let ⟨l', hl'⟩ := h'.heads
    ⟨l' ++ l, by rw [hl', hl, List.append_assoc]⟩
  voted hv := by
    have ht : (params U).slot U.time = (params L).slot L.time := congrArg _ h.time
    exact (h'.voted ((h.voted hv).trans (congrArg _ ht.symm))).trans (congrArg _ ht)
  sett := h'.sett ∘ h.sett
  atTick := h'.atTick.trans h.atTick

/-- The store refuses a block whose parent is held at a slot at least the block's. -/
theorem onBlock_refused {sp : Goldilocks.AC.ACParams}
    {st : Goldilocks.Store sp.toParams (epbsAC sp).Payload}
    (hr : st.Reachable (epbsAC sp).genesisPayload) {ρ : Nat} {P : Beacon sp.n}
    (hP : st.blocks ρ = some P) {B : Beacon sp.n} (hpar : B.parent = some ρ)
    (hs : B.slot ≤ P.slot) (st' : Goldilocks.Store sp.toParams (epbsAC sp).Payload) :
    st.onBlock B ≠ some st' := by
  intro hB
  obtain rfl : P.root = ρ := Goldilocks.Store.Reachable.blocks_root hr hP
  have hT : st'.tree = insert B st.tree := (Goldilocks.Store.tree_grows _ _ _ st hr).1 B st' hB
  have := (Goldilocks.Store.accepted_tree _ _ _ st' (hr.tail (.inl ⟨B, hB⟩))).2.1.2 P
    (hT ▸ Set.mem_insert_of_mem _ hP) B (hT ▸ Set.mem_insert _ _) hpar
  omega

/-- The HEAD view reads the pool, the blocks and the envelopes. -/
theorem headView_eq_of {n : Nat} {A B : State n} (hh : A.heads = B.heads)
    (hb : A.blocks = B.blocks) (he : A.envelopes = B.envelopes) (Φ : Frame n) (s : Nat)
    (c : Goldilocks.AC.ETime) : A.headView Φ s c = B.headView Φ s c := by
  unfold State.headView State.headStamp State.targetStamp
  rw [hh, hb, he]

end Consensus.EpbsGoldilocks.Family

end
