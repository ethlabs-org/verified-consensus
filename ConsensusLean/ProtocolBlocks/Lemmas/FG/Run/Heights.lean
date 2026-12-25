module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace
public import ConsensusLean.Instances.Goldilocks.Spec.Common.Params
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
public import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Service
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition

public section

/-! # Heights along a held chain, and cache acceptance (G1.9 (a))

How the height, the entry and the counted votes move along a chain that an honest node holds, and
when `update_finality` stores a finalized block. -/

/-! ## Goldilocks FG store: heights along a held chain, and cache acceptance (G1.9 (a))

What one block does to the height, the entry and the progress bits (`step_entry`), and how they
move along the ancestry that an honest node holds (`anc_h`, `entry_slot`, `entry_parent`). G1.6–G1.8
use these (`FG/Run/Service`).

G1.9 (a): the justification step does not raise the head height floor for `σ = σ[B]`. -/

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)}
  {tr : FGTrace P ACP}

/-! ## One block of the state transition -/

/-- Counting attestations keeps the progress bits and sets those of the attestations on the entry.
-/
theorem mem_foldl_prog_of {n : Nat} {σ : FG.ChainState n} {atts : List (FG.Att n)}
    {v : Fin n} (h : v ∈ σ.prog ∨ ∃ a ∈ atts, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th) :
    v ∈ (atts.foldl FG.ChainState.processAtt σ).prog := by
  induction atts generalizing σ with
  | nil => exact h.resolve_right (by simp)
  | cons a as ih =>
    obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_processAtt_eq σ [a]
    have hh : (σ.processAtt a).h = σ.h := by simpa using congrArg FG.ChainState.h he
    have hT : (σ.processAtt a).Th = σ.Th := by simpa using congrArg FG.ChainState.Th he
    have key : σ.prog ⊆ (σ.processAtt a).prog ∧
        (a.h = σ.h ∧ a.T = σ.Th → a.val ∈ (σ.processAtt a).prog) := by
      clear * - σ a
      unfold FG.ChainState.processAtt
      rcases hf : a.fin with _ | q <;> dsimp only <;> split_ifs <;> simp_all
    rw [List.foldl_cons]
    refine ih ?_
    rw [hh, hT]
    rcases h with h | ⟨b, hb, hbv, hbh, hbT⟩
    · exact Or.inl (key.1 h)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact Or.inl (hbv ▸ key.2 ⟨hbh, hbT⟩)
      · exact Or.inr ⟨b, hb, hbv, hbh, hbT⟩

/-- One accepted block keeps the height, the entry (and its slot) and the progress bits, adds
the bits of its attestations on the entry, and does not time out; or it enters the next height. -/
theorem step_entry {gp : FG.FGParams} {σ σ' : FG.ChainState gp.n} {B : FG.FGBlock gp.n}
    (h : gp.stateTransition σ B = some σ') :
    (σ'.h = σ.h ∧ σ'.Th = σ.Th ∧ σ'.ThSlot = σ.ThSlot ∧
      (∀ v, (v ∈ σ.prog ∨ ∃ a ∈ B.atts, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th) → v ∈ σ'.prog) ∧
      ¬ (gp.quorum.On σ.chain σ'.prog ∧ σ.ThSlot + gp.δt ≤ B.slot)) ∨
    (σ'.h = σ.h + 1 ∧ σ'.Th = B.root ∧ σ'.ThSlot = B.slot) := by
  obtain ⟨-, rfl⟩ := gp.stateTransition_eq_some.1 h
  have hP := fun v (hv : v ∈ σ.prog ∨ ∃ a ∈ B.atts, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th) =>
    mem_foldl_prog_of (σ := { σ with s := B.slot }) hv
  obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he] at hP ⊢
  dsimp only at hP ⊢
  obtain ⟨F, hF, σ₁, rfl, -, hcase⟩ := FG.QuorumStep.heightEvents_cases
    (gp.quorum.On σ.chain) gp.δt
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t,
             chain := σ.chain ++ [B] }
  rcases hcase with ⟨-, he'⟩ | ⟨-, -, he'⟩ | ⟨-, hto, he'⟩ <;> rw [he']
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl, hP, hto⟩

/-! ## The tree of an honest node -/

/-- Along ancestry the height does not decrease; while it stays, the entry and the progress
bits stay. -/
theorem anc_h (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {A W : NodeBlock P ACP} (h : (tr.store y i).Anc A W) :
    ((tr.store y i).σ A.root).h ≤ ((tr.store y i).σ W.root).h ∧
      (((tr.store y i).σ W.root).h = ((tr.store y i).σ A.root).h →
        ((tr.store y i).σ W.root).Th = ((tr.store y i).σ A.root).Th ∧
        ((tr.store y i).σ A.root).prog ⊆ ((tr.store y i).σ W.root).prog) := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ => ⟨rfl, subset_rfl⟩⟩
  | tail _ hYW ih =>
    have := ih.1
    rcases step_entry (step_σ hr hy hYW.2.1 hYW.2.2) with ⟨hh, hT, -, hp, -⟩ | ⟨hh, -, -⟩
    · refine ⟨by omega, fun he => ?_⟩
      obtain ⟨h1, h2⟩ := ih.2 (by omega)
      exact ⟨hT.trans h1, fun v hv => hp v (Or.inl (h2 hv))⟩
    · exact ⟨by omega, fun _ => by omega⟩

/-- The entry slot of a held state is the slot of its entry ancestor. -/
private theorem entry_slot_anc {st : Store P ACP} (hr : st.Reachable acp₀) {W : NodeBlock P ACP}
    (hW : W ∈ st.tree) : ∃ E ∈ st.tree, st.Anc E W ∧ E.root = (st.σ W.root).Th ∧
      E.slot = (st.σ W.root).ThSlot := by
  obtain ⟨-, hg, hanc⟩ := (accepted_tree _ _ _ _ hr).2
  have hA := hanc W hW
  clear hW
  induction hA with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, hr.σ_genesis]
    exact ⟨_, hg, .refl, rfl, rfl⟩
  | tail _ hYW ih =>
    obtain ⟨-, -, -, ht⟩ := hr.step_σ hYW.2.1 hYW.2.2
    rcases step_entry ht with ⟨-, hT, hs, -⟩ | ⟨-, hT, hs⟩
    · obtain ⟨E, hE, hEY, h1, h2⟩ := ih
      exact ⟨E, hE, hEY.tail hYW, h1.trans hT.symm, h2.trans hs.symm⟩
    · exact ⟨_, hYW.2.1, .refl, hT.symm, hs.symm⟩

/-- A held block at the same height as a descendant is at or after that height's entry slot. -/
theorem entry_slot_le_of_same_height {st : Store P ACP} (hr : st.Reachable acp₀)
    {B W : NodeBlock P ACP} (hB : B ∈ st.tree) (hW : W ∈ st.tree) (hBW : st.Anc B W)
    (hh : (st.σ W.root).h = (st.σ B.root).h) : (st.σ W.root).ThSlot ≤ B.slot := by
  obtain ⟨E, hE, hEB, hEr, -⟩ := entry_slot_anc hr hB
  obtain ⟨E', hE', -, hE'r, hE's⟩ := entry_slot_anc hr hW
  have hcoh := (accepted_tree _ _ _ _ hr).2.1
  have he : E' = E := hcoh.1 hE' hE
    (hE'r.trans ((Healing.Th_eq_of_anc hr hBW hh).trans hEr.symm))
  rw [← hE's, he]
  exact (Anc.slot_le hcoh hEB).1

/-- The entry of a held block's state is a held block at the entry slot. -/
theorem entry_slot (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {W : NodeBlock P ACP} (hW : W ∈ (tr.store y i).tree) :
    ∃ E ∈ (tr.store y i).tree, E.root = ((tr.store y i).σ W.root).Th ∧
      E.slot = ((tr.store y i).σ W.root).ThSlot := by
  obtain ⟨E, hE, -, hEr, hEs⟩ := entry_slot_anc (store_reachable hr hy i) hW
  exact ⟨E, hE, hEr, hEs⟩

/-- An entry block is one height above its parent. -/
theorem entry_parent (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H)
    {i : Nat} {T T' : NodeBlock P ACP} (hT : ((tr.store y i).σ T.root).Th = T.root)
    (hp : ParentIn (tr.store y i).tree T' T) :
    ((tr.store y i).σ T'.root).h < ((tr.store y i).σ T.root).h := by
  have coh : Coherent (tr.store y i).tree := hr.coherent.mono (hr.tree_subset y hy i)
  rcases step_entry (step_σ hr hy hp.2.1 hp.2.2) with ⟨-, hTh, -⟩ | ⟨hh, -⟩
  · obtain ⟨E, hE, h1, hET, -⟩ :=
      (entry_state_of_source P ACP acp₀ _ (store_reachable hr hy i) T' hp.1).1
    have he : E = T := coh.1 hE hp.2.1 (h1.trans (hTh.symm.trans hT))
    rw [he] at hET
    have := (Goldilocks.Anc.slot_le coh hET).1
    have := coh.2 _ hp.1 _ hp.2.1 hp.2.2
    omega
  · omega

/-- An attestation of a held block is valid against its parent's state, so its height is at most the
parent's. -/
theorem row_parent (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {X : NodeBlock P ACP} (hX : X ∈ (tr.store y i).tree) {x : FG.Att P.n}
    (hx : x ∈ X.fgPayload) :
    ∃ X', ParentIn (tr.store y i).tree X' X ∧ x.h ≤ ((tr.store y i).σ X'.root).h := by
  rcases ((accepted_tree P ACP acp₀ _ (store_reachable hr hy i)).2.2.2 X hX).cases_tail with
    rfl | ⟨X', -, hX'⟩
  · exact absurd hx (by simp [Params.genesisBlock])
  · obtain ⟨⟨-, hv⟩, -⟩ := P.fg.stateTransition_eq_some.1 (step_σ hr hy hX'.2.1 hX'.2.2)
    refine ⟨X', hX', ?_⟩
    rcases (hv x hx).2 with ⟨h, -⟩ | ⟨-, -, -, -, h⟩
    · exact h.le
    · exact h.le

/-! ## Cache acceptance -/

/-- `afterJustification` changes only `h_max` (to `max Σ.h_max σ.h`) and, when the justification
step fires, `J` and `h_j` (to `σ.h_j`). -/
private theorem afterJustification_eq (st : Store P ACP) (σ : FG.ChainState P.n) :
    (afterJustification P ACP st σ).blocks = st.blocks ∧
      (afterJustification P ACP st σ).σ = st.σ ∧ (afterJustification P ACP st σ).F = st.F ∧
      (afterJustification P ACP st σ).hmax = max st.hmax σ.h ∧
      ((afterJustification P ACP st σ) = { st with hmax := max st.hmax σ.h } ∨
        (afterJustification P ACP st σ).hj = σ.hj) := by
  unfold afterJustification; dsimp only
  split <;> (try split) <;> first | exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩ |
    exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩

/-- The finalization step of `update_finality` moves `Σ.F` to `X` when its four tests pass on
the state after the justification step. -/
private theorem updateFinality_F (st : Store P ACP) (σ : FG.ChainState P.n)
    (X : NodeBlock P ACP) (hX : st.blocks σ.F = some X) (hFX : st.Anc st.F X) (hne : st.F ≠ X)
    (hJ : (afterJustification P ACP st σ).Anc X (afterJustification P ACP st σ).J)
    (hV : (afterJustification P ACP st σ).HasViableDescendant X) :
    (st.updateFinality σ).F = X := by
  obtain ⟨hb, -, hF, -⟩ := afterJustification_eq st σ
  unfold updateFinality
  extract_lets st₁ st₂
  have h2 : st₂ = afterJustification P ACP st σ := rfl
  have ht : st₂.tree = st.tree := tree_congr hb
  rw [show st₂.blocks σ.F = some X by rw [h2, hb, hX]]
  dsimp only
  rw [ite_eq_left ⟨by rw [Store.Anc, ht, h2, hF]; exact hFX, by rw [h2, hF]; exact hne,
    by rw [h2]; exact hJ, by rw [h2]; exact hV⟩]

variable (P ACP)

/-- **G1.9 (a).** The finalization step reads viability after the justification step: if
`σ.h ≥ Σ.h_max`, `B` itself is viable there (its height is `h_max = σ.h`) and extends `X`;
otherwise `h_max` is unchanged, and a fired justification step sets `h_j := σ.h_j` with
`σ.h_j + 1 ≤ σ.h < h_max`, so a descendant at height `h_max − 1` is viable by the gap and the given
viable descendant stays viable. So the four tests pass and `Σ.F` moves to `X`. -/
theorem cache_acceptance : CacheAcceptance P ACP := by
  intro st B X hB hlt hX hXB hFX hne hJ hV
  obtain ⟨hb, hσ, -, hm, hj⟩ := afterJustification_eq st (st.σ B.root)
  have ht : (afterJustification P ACP st (st.σ B.root)).tree = st.tree := tree_congr hb
  have hV' : (afterJustification P ACP st (st.σ B.root)).HasViableDescendant X := by
    by_cases hle : st.hmax ≤ (st.σ B.root).h
    · rw [Nat.max_eq_right hle] at hm
      refine ⟨B, ht ▸ hB, by rw [Store.Anc, ht]; exact hXB, ?_⟩
      unfold IsViable; left; rw [hσ, hm]
    · rw [Nat.max_eq_left (Nat.le_of_not_le hle)] at hm
      rcases hj with h | h
      · rw [h]; exact hV
      obtain ⟨B', hB', hanc, hv⟩ := hV
      refine ⟨B', ht ▸ hB', by rw [Store.Anc, ht]; exact hanc, ?_⟩
      have hv' : st.hmax ≤ (st.σ B'.root).h ∨ (st.σ B'.root).h + 1 = st.hmax := by
        rcases hv with hv | ⟨hv, -⟩
        · left; change max st.hmax (st.σ B.root).h ≤ (st.σ B'.root).h at hv; omega
        · right; change (st.σ B'.root).h + 1 = max st.hmax (st.σ B.root).h at hv; omega
      unfold IsViable; rw [hσ, hm, h]
      rcases hv' with hv' | hv'
      · exact Or.inl hv'
      · exact Or.inr ⟨hv', Or.inl (by omega)⟩
  rw [updateFinality_F st _ X hX hFX hne hJ hV']
  exact Relation.ReflTransGen.refl

end Consensus.Goldilocks.Store

/-! ## A progress quorum on a held chain ends the height

An attestation for the entry of a height, once on a chain, stays counted while the height lasts. So
a mature block enters the next height if a quorum has such attestations in it or below it
(`cross_of_rows`). -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Consensus.Goldilocks.Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- Attestations on a held chain are not above its height. Those at its current entry have
set their progress bits. -/
theorem rows_prog (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    ∀ X, st.Anc X W → ∀ a ∈ X.fgPayload, a.h ≤ (st.σ W.root).h ∧
      (a.h = (st.σ W.root).h → a.T = (st.σ W.root).Th → a.val ∈ (st.σ W.root).prog) := by
  have hg := (accepted_tree _ _ _ _ hr).2.2.2 W hW
  clear hW
  induction hg with
  | refl =>
    intro X hX a ha
    rcases Relation.ReflTransGen.cases_tail hX with rfl | ⟨Z, -, -, -, hp⟩
    · cases ha
    · cases hp
  | @tail V W _ hpar ih =>
    obtain ⟨hV, hW, hp⟩ := hpar
    obtain ⟨-, -, -, ht⟩ := hr.step_σ hW hp
    intro X hX a ha
    have hX' := anc_parent hV hp hX
    have hle : a.h ≤ (st.σ V.root).h := by
      rcases hX' with rfl | hX'
      · rcases ((P.fg.stateTransition_eq_some.1 ht).1.2 a ha).2 with ⟨h, -⟩ | ⟨_, -, -, -, h⟩
        · exact h.le
        · exact h.le
      · exact (ih X hX' a ha).1
    rcases step_entry ht with ⟨hh, hT, -, hprog, -⟩ | ⟨hh, -, -⟩
    · refine ⟨hh ▸ hle, fun haH haT => hprog _ ?_⟩
      rw [hh] at haH
      rw [hT] at haT
      rcases hX' with rfl | hX'
      · exact Or.inr ⟨a, ha, rfl, haH, haT⟩
      · exact Or.inl ((ih X hX' a ha).2 haH haT)
    · exact ⟨by omega, fun haH => by omega⟩

/-- A mature block with a quorum of progress rows in its payload or on its parent's chain
enters the next height. -/
theorem cross_of_rows (hr : st.Reachable acp₀) {X Pr : NodeBlock P ACP}
    (hX : X ∈ st.tree) (hPr : Pr ∈ st.tree) (hpar : X.parent = some Pr.root)
    (S : Finset (Fin P.n)) (hS : P.fg.quorum.On (st.σ Pr.root).chain S)
    (hrow : ∀ v ∈ S, ∃ a : FG.Att P.n, a.val = v ∧ a.h = (st.σ Pr.root).h ∧
      a.T = (st.σ Pr.root).Th ∧ (a ∈ X.fgPayload ∨ st.OnChain Pr a))
    (hage : (st.σ Pr.root).ThSlot + P.fg.δt ≤ X.slot) :
    (st.σ X.root).h = (st.σ Pr.root).h + 1 := by
  obtain ⟨-, -, -, ht⟩ := hr.step_σ hX hpar
  refine P.fg.cross_of_progress ht (P.fg.quorum.on_mono (fun v hv => ?_) hS) hage
  obtain ⟨a, rfl, hh, hT, ha | ⟨Z, -, hZ, ha⟩⟩ := hrow v hv
  · exact mem_foldl_prog_of (Or.inr ⟨a, ha, rfl, hh, hT⟩)
  · exact mem_foldl_prog_of (Or.inl ((rows_prog hr hPr Z hZ a ha).2 hh hT))

end

end Consensus.ProtocolBlocks

end
