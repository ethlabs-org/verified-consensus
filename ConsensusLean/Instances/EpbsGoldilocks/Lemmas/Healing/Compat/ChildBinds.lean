module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeEffect
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # Every stored block binds a payload status to its stored parent

A node admits a block only if its parent is stored and its header's `parentPayload` is `none` or
the stored parent's bid digest (`Admits`). The FG store adds a block only at a fresh root and never
overwrites one, so this stays true of the stored parent (`Bound`, kept by every node step).
With the store's increasing slots along parents
(`Store.accepted_tree`) and root injectivity of the honest blocks, every honest block with an
honest parent binds FULL or EMPTY to it (`honestChildBinds_of_run`). -/

public section

namespace Consensus.EpbsGoldilocks

namespace Family

open Goldilocks Model Wire

variable {ep : EpbsParams} {p : Public} {hn : 0 < p.n}

/-- Each stored block with a parent root has a stored parent there, and its header binds that
parent's payload or none. -/
def Bound (st : NodeSt ep p hn) : Prop :=
  ∀ C : Beacon p.n, st.fg.blocks C.root = some C → ∀ pr, C.parent = some pr →
    ∃ P, st.fg.blocks pr = some P ∧
      (C.acPayload.parentPayload = none ∨ C.acPayload.parentPayload = some P.acPayload.bid.digest)

private theorem Bound.keep {st st' : NodeSt ep p hn} (h : Bound st)
    (hf : st'.fg.blocks = st.fg.blocks) : Bound st' := by
  unfold Bound; rw [hf]; exact h

private theorem Bound.add {st st' : NodeSt ep p hn} (h : Bound st) {B : Beacon p.n}
    (hB : Admits st B) (hf : st'.fg.blocks = Function.update st.fg.blocks B.root (some B)) :
    Bound st' := by
  have old : ∀ pr P, st.fg.blocks pr = some P → st'.fg.blocks pr = some P := by
    intro pr P hP
    have hne : pr ≠ B.root := fun he => by rw [he, hB.fresh] at hP; cases hP
    rw [hf, Function.update_of_ne hne]; exact hP
  intro C hC pr hpr
  by_cases hr : C.root = B.root
  · rw [hf, hr, Function.update_self] at hC
    obtain rfl := (Option.some.inj hC).symm
    obtain ⟨ρ, P, hρ, hP, hb, -⟩ := hB.parent
    obtain rfl := Option.some.inj (hρ.symm.trans hpr)
    exact ⟨P, old _ P hP, hb⟩
  · rw [hf, Function.update_of_ne hr] at hC
    obtain ⟨P, hP, hb⟩ := h C hC pr hpr
    exact ⟨P, old pr P hP, hb⟩

private theorem Bound.inv (k : Fin p.n) : NodeInv (hn := hn) (ep := ep) k Bound := fun _ _ hs h =>
  hs.blocks.elim h.keep fun ⟨_, hB, hb⟩ => h.add hB hb

private theorem Bound.init (k : Fin p.n) (own : Role → Bool) :
    Bound (hn := hn) (Family.init ep p k own).node := by
  let a := epbsAC (clock ep p (Nat.zero_lt_of_lt k.isLt))
  let G := (clock ep p (Nat.zero_lt_of_lt k.isLt)).toParams.genesisBlock a.genesisPayload
  change ∀ C : Beacon p.n, (if C.root = ep.genesisRoot then some G else none) = some C → _
  intro C hC pr hpr
  split at hC
  · obtain rfl := Option.some.inj hC
    cases hpr
  · cases hC

theorem bound_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    Bound (hn := Nat.zero_lt_of_lt (r.2.ownKey v).isLt) (Reads.atCut r v i).node :=
  (Bound.inv _).stateBefore (fun own => .init _ own) i

end Family

/-- **Named input `HonestChildBinds`, discharged** (stated in Refined.lean): every honest block
whose parent is an honest block binds FULL or EMPTY to it. -/
theorem honestChildBinds_of_run {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) :
    ∀ B ∈ HonestBlocks r, ∀ C ∈ HonestBlocks r, C.parent = some B.root →
      ChildBinds B C .full ∨ ChildBinds B C .empty := by
  have hcoh : Goldilocks.Coherent (FGProjection.RunCuts.HeldBlocks r) :=
    FGProjection.RunCuts.held_coherent r hv hnc fun _ h => h
  intro B hB C hC hp
  obtain ⟨y, i, t, hi, ht0, hle, hy, hCy⟩ := hC
  obtain ⟨P, hP, hb⟩ := Family.bound_atCut r y i C hCy B.root hp
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hPr : P.root = B.root := Goldilocks.Store.Reachable.blocks_root hreach hP
  have hPt : P ∈ (Reads.atCut r y i).node.fg.tree := by
    change (Reads.atCut r y i).node.fg.blocks P.root = some P
    rw [hPr]; exact hP
  obtain rfl : P = B := hcoh.1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, i, hPt⟩)
    (let ⟨y', j, _, _, _, _, _, hB'⟩ := hB; FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y', j, hB'⟩)
    hPr
  have hslot : P.slot < C.slot :=
    (Goldilocks.Store.accepted_tree _ _ _ _ hreach).2.1.2 P hPt C hCy hp
  rcases hb with hb | hb
  · exact Or.inr ⟨hp, hslot, hb⟩
  · exact Or.inl ⟨hp, hslot, hb⟩

end Consensus.EpbsGoldilocks

end
