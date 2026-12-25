module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.Common.Block
public import ConsensusLean.Instances.Goldilocks.Spec.Common.Params
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Client
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Sigma
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition

public section

/-! # What a validator signs from its store

The entry and the finality pair in a vote are held and justified in the store of its signer. -/

/-! ## Justifications and finality pairs of a reachable FG store -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- A pending pair of the new state is old or is the new state's justification. -/
private theorem step_pending_just {gp : FG.FGParams} {σ σ' : FG.ChainState gp.n}
    {B : FG.FGBlock gp.n} (h : gp.stateTransition σ B = some σ') :
    ∀ p ∈ σ'.pending, p ∈ σ.pending ∨ p = (σ'.hj, σ'.J) := by
  obtain ⟨-, rfl⟩ := gp.stateTransition_eq_some.1 h
  obtain ⟨f, pr, t, he⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he]
  obtain ⟨F, hF, σ₁, rfl, -, hcase⟩ := FG.QuorumStep.heightEvents_cases
    (gp.quorum.On σ.chain) gp.δt
    { σ with s := B.slot, L := B.root, fin := f, prog := pr, target := t,
             chain := σ.chain ++ [B] }
  rcases hcase with ⟨-, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he'] <;> intro q hq
  · simp only [FG.ChainState.advance] at hq ⊢
    rcases List.mem_append.1 (List.mem_of_mem_drop hq) with hq | hq
    · exact Or.inl (List.mem_filter.1 hq).1
    · exact Or.inr (List.mem_singleton.1 hq)
  · exact Or.inl (List.mem_filter.1 hq).1
  · exact Or.inl (List.mem_filter.1 hq).1

/-- Every pending pair of a held state is the justification of a held state on
its own chain. -/
theorem pending_justified (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    ∀ p ∈ (st.σ W.root).pending, ∃ B ∈ st.tree, st.Anc B W ∧ (st.σ B.root).hj = p.1 ∧
      (st.σ B.root).J = p.2 := by
  have hA := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.2.2 W hW
  clear hW
  induction hA with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, hr.σ_genesis]
    intro p hp
    simp [FG.ChainState.init] at hp
  | @tail Y W' _ hYW ih =>
    obtain ⟨-, -, -, ht⟩ := hr.step_σ hYW.2.1 hYW.2.2
    intro p hp
    rcases step_pending_just ht p hp with hp | rfl
    · obtain ⟨B, hB, hBY, hh, hJ⟩ := ih p hp
      exact ⟨B, hB, hBY.tail hYW, hh, hJ⟩
    · exact ⟨W', hYW.2.1, .refl, rfl, rfl⟩

/-- A finality pair of a held state is its own justification or one of its pending pairs;
in either case it is the justification of a held state. -/
theorem finalityPair_justified (hr : st.Reachable acp₀) {W : NodeBlock P ACP}
    (hW : W ∈ st.tree) {Λ : FG.Record} {p : Nat × Nat}
    (hp : Λ.finalityPair (st.σ W.root) = some p) :
    ∃ B ∈ st.tree, (st.σ B.root).hj = p.1 ∧ (st.σ B.root).J = p.2 := by
  unfold FG.Record.finalityPair at hp
  split_ifs at hp
  · cases hp
    exact ⟨W, hW, rfl, rfl⟩
  · rcases FG.Record.foldl_newest_mem_or_initial hp with h' | h'
    · cases h'
    · obtain ⟨B, hB, _, hh, hJ⟩ := pending_justified hr hW p (List.mem_filter.1 h').1
      exact ⟨B, hB, hh, hJ⟩

end Consensus.ProtocolBlocks

/-! ## What a validator client signs from a store

The entry that a source block names is held (`source_entry`), and the fields of the attestation that
`create_attestation` signs (`createAtt_fields`). -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

/-- The block named by a source's `T_h` is held and is the entry of its own state. -/
theorem source_entry {st : Store P ACP} (hr : st.Reachable acp₀) (src : NodeBlock P ACP) :
    ∃ E ∈ st.tree, E.root = (st.σ src.root).Th ∧ (st.σ E.root).Th = E.root := by
  rcases hs : st.blocks src.root with _ | X
  · have hg : (st.σ src.root).Th = P.genesisRoot := by rw [σ_of_blocks_none hr hs]; rfl
    refine ⟨_, genesis_mem hr, hg.symm, ?_⟩
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, Store.Reachable.σ_genesis hr]; rfl
  · have hXr : X.root = src.root := Goldilocks.Store.Reachable.blocks_root hr hs
    have hX : X ∈ st.tree := by change st.blocks X.root = some X; rw [hXr]; exact hs
    obtain ⟨⟨E, hE, hEr, -, -, hET⟩, -⟩ := Store.entry_state_of_source P ACP acp₀ _ hr X hX
    rw [← hXr]
    exact ⟨E, hE, hEr, hET.trans hEr.symm⟩

end Store

/-- `create_attestation` signs `(h, T_h)` of its input with the record's finality pair and
records it; a timeout only on a recorded timeout or another target at that height. -/
theorem createAtt_fields {n : Nat} {Λ Λ' : FG.Record} {v : Fin n} {σe : FG.ChainState n}
    {a : FG.Att n} (h : Λ.createAtt v σe = some (a, Λ')) :
    a.val = v ∧ a.h = σe.h ∧ a.T = σe.Th ∧ a.fin = Λ.finalityPair σe ∧ Λ' = Λ.recordAtt a ∧
      (a.timeout = true → Λ.timeout σe.h ≠ ∅ ∨ ∃ T', Λ.target σe.h = some T' ∧ T' ≠ σe.Th) := by
  obtain ⟨hv, hrec, hh, hT, hfin, -, hne, -, ht⟩ := FG.Record.createAtt_some h
  refine ⟨hv, hh, hT, hfin, hrec, fun hτ => ?_⟩
  have hn : Λ.target a.h ≠ none := by simpa [hτ] using ht
  obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.1 hn
  exact Or.inr ⟨R, hh ▸ hR, fun e => hne ((e.trans hT.symm) ▸ hR)⟩

end Consensus.ProtocolBlocks

end
