module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

public section

/-! # What a step of an ePBS node can change

A step leaves the stored blocks as they are or adds one admitted block (`NodeStep.blocks`), logs
exactly the block it stores (`NodeStep.log`), and keeps every ready payload ready
(`NodeStep.ready`). An invariant about blocks and payloads follows from these facts alone, so it
does not depend on which kinds of step there are. -/

namespace Consensus.EpbsGoldilocks

open Goldilocks

section Store

variable {P : Goldilocks.Params} {ACP : Type}

private theorem addAtts_blocks (st : Store P ACP) (l : List (FG.Att P.n)) :
    (st.addAtts l).blocks = st.blocks := by
  induction l generalizing st with
  | nil => rfl
  | cons a l ih =>
    refine (ih (st.onAttestation a)).trans ?_
    unfold Store.onAttestation
    split <;> rfl

private theorem updateFinality_blocks (st : Store P ACP) (σ : FG.ChainState P.n) :
    (st.updateFinality σ).blocks = st.blocks := by
  unfold Store.updateFinality
  dsimp only
  split <;> (try split_ifs) <;> split <;> (try split_ifs) <;> rfl

/-- An accepted block is new, has a held parent, and is the only block the store adds. -/
theorem store_onBlock_blocks {st st' : Store P ACP} {B : NodeBlock P ACP}
    (h : st.onBlock B = some st') : st.blocks B.root = none ∧
      st'.blocks = Function.update st.blocks B.root (some B) := by
  unfold Store.onBlock at h
  split at h
  · cases h
  split_ifs at h with hc
  split at h
  · cases h
  cases h
  refine ⟨?_, (addAtts_blocks ..).trans (updateFinality_blocks ..)⟩
  cases hb : st.blocks B.root with
  | none => rfl
  | some _ => exact (hc (Or.inl (by simp [hb]))).elim

/-- Processing attestations keeps the finalized block and the blocks. -/
theorem addAtts_F_blocks (st : Store P ACP) (l : List (FG.Att P.n)) :
    (st.addAtts l).F = st.F ∧ (st.addAtts l).blocks = st.blocks := by
  induction l generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (st.onAttestation a)
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> (unfold Store.onAttestation; split <;> rfl)

/-- `update_finality` keeps the blocks and moves `F` only to a block it holds at `σ.F`. -/
theorem updateFinality_F_blocks (st : Store P ACP) (σ : FG.ChainState P.n) :
    (st.updateFinality σ).blocks = st.blocks ∧
      ((st.updateFinality σ).F = st.F ∨ st.blocks σ.F = some (st.updateFinality σ).F) := by
  unfold Store.updateFinality
  dsimp only
  split <;> (try split_ifs) <;> split <;> (try split_ifs) <;>
    first | exact ⟨rfl, Or.inl rfl⟩ | (refine ⟨rfl, Or.inr ?_⟩; simp_all)

/-- An accepted block keeps blocks keyed by their roots and the finalized block held. -/
theorem onBlock_keyed_F {st st' : Store P ACP} {B : NodeBlock P ACP}
    (h : st.onBlock B = some st') (hk : ∀ ρ X, st.blocks ρ = some X → X.root = ρ)
    (hF : st.F ∈ st.tree) :
    (∀ ρ X, st'.blocks ρ = some X → X.root = ρ) ∧ st'.F ∈ st'.tree := by
  have hnew : st.blocks B.root = none := (store_onBlock_blocks h).1
  have hbl : st'.blocks = Function.update st.blocks B.root (some B) := (store_onBlock_blocks h).2
  have hk' : ∀ ρ X, st'.blocks ρ = some X → X.root = ρ := by
    intro ρ X hX
    rw [hbl] at hX
    by_cases hρ : ρ = B.root
    · subst hρ
      rw [Function.update_self] at hX
      exact (Option.some.inj hX) ▸ rfl
    · rw [Function.update_of_ne hρ] at hX
      exact hk ρ X hX
  refine ⟨hk', ?_⟩
  have hF' : st'.F = st.F ∨ ∃ ρ, st'.blocks ρ = some st'.F := by
    unfold Store.onBlock at h
    split at h
    · cases h
    split_ifs at h
    split at h
    · cases h
    cases h
    rename_i σ' _
    obtain ⟨hF₁, hb₁⟩ := addAtts_F_blocks (Store.updateFinality _ σ') B.fgPayload
    obtain ⟨hb₂, hF₂⟩ := updateFinality_F_blocks
      { st with blocks := Function.update st.blocks B.root (some B),
                σ := Function.update st.σ B.root σ' } σ'
    rcases hF₂ with e | e
    · exact Or.inl (hF₁.trans e)
    · exact Or.inr ⟨_, by rw [hb₁, hb₂, hF₁]; exact e⟩
  change st'.blocks st'.F.root = some st'.F
  rcases hF' with e | ⟨ρ, e⟩
  · have hF0 : st.blocks st.F.root = some st.F := hF
    have hne : st.F.root ≠ B.root := fun hr => by rw [hr, hnew] at hF0; cases hF0
    rw [e, hbl, Function.update_of_ne hne]
    exact hF0
  · rw [hk' ρ _ e]
    exact e

end Store

/-- A node block call leaves the blocks as they are or adds exactly the new block `B`. -/
theorem node_onBlock_blocks {P : Goldilocks.Params} {A : NodeAC P} (self : Fin P.n)
    (st : NodeState A) (t : Time) (B : A.Blk) :
    (Node.onBlock self st t B).1.fg.blocks = st.fg.blocks ∨
      (st.fg.blocks B.root = none ∧ (Node.onBlock self st t B).1.fg.blocks =
        Function.update st.fg.blocks B.root (some B)) := by
  unfold Node.onBlock
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  · rename_i fg hf
    exact Or.inr (store_onBlock_blocks hf)

variable {ep : EpbsParams} {p : Model.Public} {hn : 0 < p.n} {k : Fin p.n}
  {st st' : NodeSt ep p hn}

private theorem call_ready (st : NodeSt ep p hn) (t : Time)
    (c : (epbsAC (clock ep p hn)).Call) (Q : Beacon p.n)
    (h : ReadyPayload Q st.ac.holds st.ac.sampled id) :
    ReadyPayload Q (Node.acCall k st t c).1.ac.holds (Node.acCall k st t c).1.ac.sampled id :=
  have hm := step_payload_mono (sp := clock ep p hn) k st.ac (Node.frame st) t c
  ready_mono hm.1 hm.2 h

private theorem onBlock_ready (st : NodeSt ep p hn) (t : Time) (B Q : Beacon p.n)
    (h : ReadyPayload Q st.ac.holds st.ac.sampled id) :
    ReadyPayload Q (Node.onBlock k st t B).1.ac.holds (Node.onBlock k st t B).1.ac.sampled id := by
  unfold Node.onBlock
  split
  · exact h
  split
  · exact h
  · rename_i fg _
    exact call_ready (k := k) {st with fg := fg} t (.block B) Q h

/-- **A ready payload stays ready.** -/
theorem NodeStep.ready (hs : NodeStep k st st') {Q : Beacon p.n}
    (h : ReadyPayload Q st.ac.holds st.ac.sampled id) :
    ReadyPayload Q st'.ac.holds st'.ac.sampled id := by
  cases hs with
  | call t c => exact call_ready (k := k) st t c Q h
  | block t B => exact onBlock_ready (k := k) {st with ac := {st.ac with
      declarations := Function.update st.ac.declarations B.root (declOf B)}} t B Q h
  | attestation a => exact h
  | receipts r => exact h
  | input x => exact h
  | record r => exact h

/-- **A step stores no block or one admitted block.** -/
theorem NodeStep.blocks (hs : NodeStep k st st') : st'.fg.blocks = st.fg.blocks ∨
    ∃ B, Admits st B ∧ st'.fg.blocks = Function.update st.fg.blocks B.root (some B) := by
  cases hs with
  | block t B hB =>
    rcases node_onBlock_blocks k {st with ac := {st.ac with
      declarations := Function.update st.ac.declarations B.root (declOf B)}} t B with h | ⟨-, h⟩
    exacts [Or.inl h, Or.inr ⟨B, hB, h⟩]
  | attestation a => exact Or.inl (Goldilocks.Store.onAttestation_fields st.fg a).1
  | call | receipts | input | record => exact Or.inl rfl

/-- **A step logs exactly the block that it stores**, up to the payment evidence of the old log, if
the log does not hold the block's root yet. -/
theorem NodeStep.log (hs : NodeStep k st st')
    (hl : ∀ B ∈ st.ac.blocks.map Prod.fst, st.fg.blocks B.root ≠ none) :
    (st'.fg.blocks = st.fg.blocks ∧
      (st'.ac.blocks = st.ac.blocks ∨ st'.ac.blocks = (eraseState st.ac).blocks)) ∨
    ∃ B t, Admits st B ∧ st'.fg.blocks = Function.update st.fg.blocks B.root (some B) ∧
      st'.ac.blocks = (B, t) :: (eraseState st.ac).blocks := by
  classical
  cases hs with
  | call t c hc => exact Or.inl ⟨rfl, Or.inr (AC.step_blocks (clock ep p hn) k st.ac _ t c hc)⟩
  | attestation a =>
    exact Or.inl ⟨(Goldilocks.Store.onAttestation_fields st.fg a).1, Or.inl rfl⟩
  | receipts | input | record => exact Or.inl ⟨rfl, Or.inl rfl⟩
  | block t B hB =>
    unfold Node.onBlock
    split
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    split
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    rename_i fg hf
    refine Or.inr ⟨B, t, hB, (store_onBlock_blocks hf).2, ?_⟩
    refine (AC.step_block_blocks (clock ep p hn) k _ _ t B ?_).trans ?_
    · rintro ⟨C, u, hm, hr⟩
      obtain ⟨⟨D, u'⟩, hD, he⟩ := List.mem_map.mp hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine hl D (List.mem_map_of_mem (f := Prod.fst) hD) ?_
      rw [show D.root = B.root from hr]
      exact hB.fresh
    · exact congrArg (fun C => (C, t) :: (eraseState st.ac).blocks) hB.erased

end Consensus.EpbsGoldilocks

end
