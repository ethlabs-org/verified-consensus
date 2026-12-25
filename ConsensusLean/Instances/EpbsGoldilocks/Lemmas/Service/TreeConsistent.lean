module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeEffect
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers

public section

/-! # Every stored block binds its stored parent's payload or none

A node stores a block only by accepting it from an item object whose parent is stored and whose
parent payload is none or the stored parent's bid digest (`ingest`); stored blocks are never
replaced. So at every cut every stored block with a parent has that parent stored, and its parent
payload is none or that parent's digest (`TreeConsistent`, `treeConsistent_atCut`). -/

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- A block's parent payload is none or the bid digest of `P`. -/
def ConsistentWith (B P : Beacon p.n) : Prop :=
  B.acPayload.parentPayload = none ∨ B.acPayload.parentPayload = some P.acPayload.bid.digest

theorem consistentWith_iff (B P : Beacon p.n) : ConsistentWith B P ↔
    B.acPayload.parentPayload = none ∨ B.acPayload.parentPayload = some P.acPayload.bid.digest :=
  Iff.rfl

/-- Every stored block with a parent has the parent stored and binds its payload or none. -/
def TreeConsistent (L : Local ep p) : Prop :=
  ∀ ρ X, L.node.fg.blocks ρ = some X → ∀ π, X.parent = some π →
    ∃ P, L.node.fg.blocks π = some P ∧ ConsistentWith X P

theorem treeConsistent_iff (L : Local ep p) : TreeConsistent L ↔
    ∀ ρ X, L.node.fg.blocks ρ = some X → ∀ π, X.parent = some π →
      ∃ P, L.node.fg.blocks π = some P ∧ ConsistentWith X P := Iff.rfl

theorem TreeConsistent.of_blocks {L U : Local ep p} (h : TreeConsistent L)
    (hb : ∀ ρ, U.node.fg.blocks ρ = L.node.fg.blocks ρ) : TreeConsistent U := by
  intro ρ X hX π hπ
  obtain ⟨P, hP, hc⟩ := h ρ X ((hb ρ).symm.trans hX) π hπ
  exact ⟨P, (hb π).trans hP, hc⟩

theorem onBlock_blocks_apply {P : Goldilocks.Params} {ACP : Type}
    {st st' : Goldilocks.Store P ACP} {B : Goldilocks.NodeBlock P ACP}
    (h : st.onBlock B = some st') (ρ : Nat) :
    st'.blocks ρ = if ρ = B.root then some B else st.blocks ρ := by
  obtain ⟨pr, σ', -, -, -, -, -, rfl⟩ := Goldilocks.Store.onBlock_eq_some h
  let ins : Goldilocks.Store P ACP := { st with
    blocks := Function.update st.blocks B.root (some B),
    σ := Function.update st.σ B.root σ' }
  obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq (ins.updateFinality σ') B.fgPayload
  change ((ins.updateFinality σ').addAtts B.fgPayload).blocks ρ = _
  rw [he]
  change (ins.updateFinality σ').blocks ρ = _
  rw [(Goldilocks.Store.updateFinality_spec ins σ').1]
  change Function.update st.blocks B.root (some B) ρ = _
  by_cases hρ : ρ = B.root
  · subst hρ; simp
  · simp [hρ]

/-- Every step of the node keeps `TreeConsistent`: an admitted block's parent is stored, and its
payload is consistent with it. -/
private theorem treeConsistent_inv {hn : 0 < p.n} (k : Fin p.n) : NodeInv (ep := ep) (hn := hn) k
    fun st => ∀ ρ X, st.fg.blocks ρ = some X → ∀ π, X.parent = some π →
      ∃ P, st.fg.blocks π = some P ∧ ConsistentWith X P := by
  intro st st' hs h
  rcases hs.blocks with hb | ⟨B, hB, hb⟩
  · rwa [hb]
  have keep {π P} (hP : st.fg.blocks π = some P) : st'.fg.blocks π = some P := by
    rw [hb, Function.update_of_ne]
    · exact hP
    · rintro rfl
      rw [hB.fresh] at hP
      cases hP
  intro ρ X hX π hπ
  rw [hb] at hX
  by_cases hρ : ρ = B.root
  · subst hρ
    rw [Function.update_self] at hX
    cases hX
    obtain ⟨ρ, P, hp, hP, hc, -⟩ := hB.parent
    cases hp.symm.trans hπ
    exact ⟨P, keep hP, hc⟩
  · rw [Function.update_of_ne hρ] at hX
    obtain ⟨P, hP, hc⟩ := h ρ X hX π hπ
    exact ⟨P, keep hP, hc⟩

section Run

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **At every cut every stored block with a parent has it stored and binds its payload or
none.** -/
theorem treeConsistent_atCut (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    TreeConsistent (Reads.atCut r y k) := by
  refine (treeConsistent_inv _).stateBefore (rho := r.2) (hn := (r.2.ownKey y).pos)
    (fun own ρ' X hX π hπ => ?_) k
  change (if ρ' = ep.genesisRoot then some _ else none) = some X at hX
  split_ifs at hX
  cases hX
  cases hπ

end Run

end Consensus.EpbsGoldilocks.Family

end
