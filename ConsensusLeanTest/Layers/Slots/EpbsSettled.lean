module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable

public section

/-! # The head of an ePBS proposer says what became of the payload

A proposer finds a block of an earlier slot. The walk then settles the payload of this block, since
a block that may be the head can always be extended without its payload. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks

variable {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- **What the frame of a node gives.** -/
structure Extendable (A : State sp.n) (Φ : Frame sp.n) : Prop where
  ok : Goldilocks.FrameOK Φ
  /-- Some block may be the head. -/
  head : ∃ W ∈ Φ.viableHeads, Φ.Anc Φ.F W
  pays : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, C.parent = some B.root → C.acPayload.parentPayload = none ∨ C.acPayload.parentPayload = some B.acPayload.bid.digest
  ready : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ChildBinds B C .full → ReadyPayload B A.holds A.sampled id

/-- With a block that may be extended, one of its two sides may be too. -/
private theorem side (h : Extendable A Φ) {B : Beacon sp.n} (hB : B ∈ Φ.viableTree Φ.tree) :
    AC.domain sp A Φ Φ.tree ⟨B.root, .empty⟩ ∨ AC.domain sp A Φ Φ.tree ⟨B.root, .full⟩ := by
  obtain ⟨hBt, hF, W, hW, hWv, hBW⟩ := id hB
  rcases hBW.cases_head with rfl | ⟨C, ⟨-, hC, hp⟩, hCW⟩
  · exact .inl ⟨B, hB, rfl, .inr ⟨nofun, .inl hWv⟩⟩
  · have hCv : C ∈ Φ.viableTree Φ.tree := ⟨hC, hF.tail ⟨hBt, hC, hp⟩, W, hW, hWv, hCW⟩
    have hs := h.ok.coherent.2 B hBt C hC hp
    rcases h.pays B hBt C hC hp with e | e
    · exact .inl ⟨B, hB, rfl, .inr ⟨nofun, .inr ⟨C, hCv, hp, hs, e⟩⟩⟩
    · exact .inr ⟨B, hB, rfl, .inr ⟨fun _ => h.ready B hBt C hC ⟨hp, hs, e⟩, .inr ⟨C, hCv, hp, hs, e⟩⟩⟩

private theorem held (h : Extendable A Φ) {B : Beacon sp.n} (hB : B ∈ Φ.tree) (hd : AC.domain sp A Φ Φ.tree ⟨B.root, .full⟩) : FullHeld A.holds id B := by
  obtain ⟨C, hC, e, hr | ⟨hr, -⟩⟩ := hd
  · cases hr
  · obtain rfl := h.ok.coherent.1 hC.1 hB e
    obtain ⟨P, h1, h2, -⟩ := hr rfl
    exact ⟨P, h1, h2⟩

private theorem choose_settles (h : Extendable A Φ) {B : Beacon sp.n} (hB : B ∈ Φ.viableTree Φ.tree) {a : Node} {s : Nat} (hs : B.slot < s) {dom : Node → Prop} (hd : ∀ x, dom x ↔ AC.domain sp A Φ Φ.tree x)
    {D L : Declaration sp.n Node} {pc : PtcCount sp.n} : chooseStatus Φ a s B D pc dom A.holds id L ≠ .pending := by
  classical
  have h1 := side h hB
  have h2 := held h hB.1
  rw [← hd, ← hd] at h1
  rw [← hd] at h2
  unfold chooseStatus
  rw [ite_eq_right (not_le.2 hs)]
  split
  · dsimp only
    split
    · split <;> nofun
    · rename_i hn
      rw [ite_eq_left (h1.resolve_right fun hf => hn ⟨hf, h2 hf⟩)]
      nofun
  · unfold ForkChoice.olderStatus
    dsimp only
    split
    · nofun
    · rename_i hn
      by_cases he : dom ⟨B.root, .empty⟩
      · rw [ite_eq_left he]; nofun
      · exact absurd ⟨⟨h1.resolve_left he, .inl he⟩, .inl he⟩ hn

private theorem walk_settles (h : Extendable A Φ) {a : Node} {s : Nat} (hs : ∀ B ∈ Φ.tree, B.slot < s) {dom : Node → Prop} (hd : ∀ x, dom x ↔ AC.domain sp A Φ Φ.tree x)
    {D L : Declaration sp.n Node} {pc : Beacon sp.n → PtcCount sp.n} (fuel : Nat) : ∀ (B : Beacon sp.n) (x : Status), x ≠ .pending ∨ B ∈ Φ.viableTree Φ.tree →
      (headWalk Φ a s D pc L dom A.holds id fuel B x).status ≠ .pending := by
  classical
  have here : ∀ (B : Beacon sp.n) (x : Status), x ≠ .pending ∨ B ∈ Φ.viableTree Φ.tree →
      (if x = .pending then chooseStatus Φ a s B D (pc B) dom A.holds id L else x) ≠ .pending := by
    intro B x hx
    split
    · rename_i e
      have hB := hx.resolve_left fun h => h e
      exact choose_settles h hB (hs B hB.1) hd
    · assumption
  induction fuel with
  | zero => exact fun B x hx => by unfold headWalk; exact here B x hx
  | succ k ih =>
    intro B x hx
    have hh := here B x hx
    unfold headWalk
    dsimp only
    generalize (if x = .pending then chooseStatus Φ a s B D (pc B) dom A.holds id L else x) = y at hh ⊢
    split
    · rename_i hc
      refine ih _ _ (.inr ?_)
      obtain ⟨⟨h1, h2, -⟩, -⟩ := hc.choose_spec
      obtain ⟨C, hC, e, -⟩ := (hd _).1 h2
      exact h.ok.coherent.1 hC.1 h1 e ▸ hC
    · exact hh

/-- **The head of a proposer is no block with an open payload.** -/
theorem proposer_settles (h : Extendable A Φ) (hs : ∀ B ∈ Φ.tree, B.slot < sp.slot t) : (AC.walk sp A Φ t true).2.1.status ≠ .pending := by
  classical
  unfold AC.walk
  dsimp only
  generalize ha : AC.anchor sp (AC.unlock sp A Φ t _ _) Φ t = a
  refine walk_settles h hs (fun x => ?_) _ _ _ (.inr ?_)
  · simp only [true_or, ite_true, and_true]
    exact ⟨fun h => h.elim id fun h => h.2.2.2, .inl⟩
  · -- the walk starts at a block that may be extended
    have key : ∃ B ∈ Φ.viableTree Φ.tree, B.root = a.root := by
      rcases AC.anchor_cases (sp := sp) (A := AC.unlock sp A Φ t (AC.views sp A Φ t true) (sp.slot t - 1)) (Φ := Φ) (t := t) with e | ⟨l, hl, e⟩
      · obtain ⟨W, hW, hFW⟩ := h.head
        exact ⟨Φ.F, ⟨h.ok.rooted.1, .refl, W, h.ok.viableHeads_subset hW, hW, hFW⟩, by rw [← ha]; exact (congrArg Node.root e).symm⟩
      · obtain ⟨l₀, -, -, -, -, -, -, ⟨B, hB, hr, -⟩, -⟩ := AC.mem_live hl
        exact ⟨B, hB, by rw [← ha, hr, e]; rfl⟩
    obtain ⟨B, hB, e⟩ := key
    obtain ⟨h1, h2⟩ := AC.beacon_spec (sp := sp) (Φ := Φ) (x := a) ⟨B, hB.1, e⟩
    rw [h.ok.coherent.1 h1 hB.1 (h2.trans e.symm)]
    exact hB

end Consensus.Layers.Slots.EpbsRun
end
