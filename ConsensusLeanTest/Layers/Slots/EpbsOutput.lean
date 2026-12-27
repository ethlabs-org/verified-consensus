module
public import ConsensusLeanTest.Layers.Slots.EpbsLocks
public import ConsensusLeanTest.Layers.Slots.EpbsMoment
import ConsensusLeanTest.Layers.Slots.EpbsStock
public import ConsensusLeanTest.Layers.Combined.TodayEpbsOutput
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Check.Guide
import ConsensusLeanTest.Layers.Check.Move
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

public section

/-! # What an ePBS node shows, on one state

* `tip_is`: today's node shows the common part of its record and its head, or its root.
* `output_head`: its head is one that the level lets a node compute (`TodayEpbsQuick.HeadFrom`). -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRules

open Consensus EpbsGoldilocks Chain Epbs Framed Relation TodayEpbs

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop}
  {sp : Goldilocks.AC.ACParams} {name slot : B → Nat} {who : V ≃ Fin sp.n} {A : State sp.n}
  {Φ : Frame sp.n} {t : Time} {l : Limits (Place onPayload)} {S : Look V (Place onPayload)}
  {D : Declaration sp.n Node} {place : Node → Place onPayload} {k m : Nat} {X : Place onPayload}

omit [Finite V] in
/-- Below a node of the frame there are only nodes of the frame. -/
theorem in_of_extends {x y : Node} (h : Extends Φ x y) (hy : ∃ C ∈ Φ.tree, C.root = y.root) : ∃ C ∈ Φ.tree, C.root = x.root := by
  rcases h.cases_head with rfl | ⟨_, ⟨C, hC, e, -⟩, -⟩
  · exact hy
  · exact ⟨C, hC, e⟩

omit [Finite V] in
/-- **What is shown is the common part** of the record `E` and the head `H`. If the node does not have the record in its frame, it shows its root. -/
theorem tip_is (h : Sees name slot A.holds A.sampled Φ l) {E H : Place onPayload} (hE : node name E = A.latestConfirmed) (hH : node name H = AC.outputHead sp A Φ t) (hHi : In name Φ H) {R : Place onPayload}
    (hR : R = E ∧ In name Φ E ∨ R = l.root ∧ ¬ In name Φ E) : ∃ T, node name T = AC.refinedTip sp A Φ t ∧ IsGreatest {C | C ≤ R ∧ C ≤ H} T := by
  classical
  have hr := h.root
  have hri := h.root_in
  have hp : ∀ y, (Extends Φ ⟨Φ.F.root, .pending⟩ y ∧ Extends Φ y A.latestConfirmed ∧ Extends Φ y (AC.outputHead sp A Φ t)) → ∃ C ∈ Φ.tree, C.root = y.root := fun y hy => by
    refine in_of_extends hy.2.2 ?_
    rw [← hH]; exact hHi
  unfold AC.refinedTip
  dsimp only
  rcases hR with ⟨rfl, hEi⟩ | ⟨rfl, hEi⟩
  · have hRE := h.root_le hEi
    have hRH := h.root_le hHi
    obtain ⟨T, hT⟩ := greatest (S := {C : Place onPayload | l.root ≤ C ∧ C ≤ R ∧ C ≤ H}) (h.finite.subset fun C hC => h.down hEi hC.2.1 (block_le hC.1)) ⟨l.root, le_rfl, hRE, hRH⟩ fun C hC E hE => tree h.tree _ _ R hC.2.1 hE.2.1
    have hTi : In name Φ T := h.down hEi hT.1.2.1 (block_le hT.1.1)
    refine ⟨T, ?_, hT.1.2, fun C hC => ?_⟩
    · rw [h.deepest_is hp (R := T) ⟨⟨hTi, ?_⟩, ?_⟩]
      · rfl
      · rw [← hr, ← hE, ← hH]
        exact ⟨(h.extends_iff hri hTi).2 hT.1.1, (h.extends_iff hTi hEi).2 hT.1.2.1, (h.extends_iff hTi hHi).2 hT.1.2.2⟩
      · rintro C ⟨hCi, h1, h2, h3⟩
        rw [← hE] at h2
        rw [← hH] at h3
        exact hT.2 ⟨h.root_le hCi, (h.extends_iff hCi hEi).1 h2, (h.extends_iff hCi hHi).1 h3⟩
    · rcases tree h.tree _ _ R hC.1 hRE with h1 | h1
      · exact h1.trans hT.1.1
      · exact hT.2 ⟨h1, hC⟩
  · refine ⟨l.root, ?_, ⟨le_rfl, h.root_le hHi⟩, fun C hC => hC.1⟩
    have none : Confirmation.deepest Φ (fun y => Extends Φ ⟨Φ.F.root, .pending⟩ y ∧ Extends Φ y A.latestConfirmed ∧ Extends Φ y (AC.outputHead sp A Φ t)) = Option.none := by
      rcases hd : Confirmation.deepest Φ (fun y => Extends Φ ⟨Φ.F.root, .pending⟩ y ∧ Extends Φ y A.latestConfirmed ∧ Extends Φ y (AC.outputHead sp A Φ t)) with _ | y
      · rfl
      obtain ⟨h1, h2, -⟩ := (Confirmation.deepest_spec hd).1
      have h3 := h1.trans h2
      rw [← hr, ← hE] at h3
      obtain ⟨Y, hY, hYi, -⟩ := (h.extends_node hri).1 h3
      exact absurd (h.node_inj hY ▸ hYi) hEi
    rw [none]
    exact hr

/-- A walk that starts at a block of the slot stays there, whatever the votes are. -/
theorem walk_slot {C : Beacon sp.n} {s : Nat} (hs : s ≤ C.slot) (a : Node) (H D' : Declaration sp.n Node) (ptc : Beacon sp.n → PtcCount sp.n) (dom : Node → Prop) (signed : Envelope sp.n → Prop) (f : Nat) :
    headWalk Φ a s H ptc D' dom signed id f C .pending = ⟨C.root, .pending⟩ := by
  classical
  have h1 : chooseStatus Φ a s C H (ptc C) dom signed id D' = .pending := ite_eq_left hs
  cases f with
  | zero =>
    unfold headWalk
    simp only [ite_true, h1]
  | succ f =>
    unfold headWalk
    simp only [ite_true, h1]
    exact dite_eq_right fun ⟨E, ⟨_, _, hb, _⟩, _⟩ => hb.2.2.elim

/-- **A head starts where the live locks go.** The level says it in two ways, which differ only for locks that the root has passed. -/
theorem start_fits (h : Sees name slot A.holds A.sampled Φ l) (hv : l.root ∈ l.cross) {Ms : Set (Chain.Lock (Place onPayload))}
    (hX : IsGreatest (insert l.root (Chain.Lock.block '' l.store Ms)) X) : IsGreatest (insert l.root (highestUpTo l.Fits '' (Chain.Lock.block '' Ms))) X := by
  have key : ∀ M : Chain.Lock (Place onPayload), highestUpTo l.Fits M.block = (l.pull M M).block ∨ highestUpTo l.Fits M.block ≤ l.root ∧ (l.pull M M).block ≤ l.root := fun M => by
    by_cases hr : l.root ≤ M.block
    · obtain ⟨Y, hY⟩ := moves_to h hv hr
      refine .inl ((highest_is ⟨⟨hY.1.2, .inl hY.1.1⟩, fun C hC => ?_⟩).trans (pull_stored hY).symm)
      exact hC.2.elim (fun h1 => hY.2 ⟨h1, hC.1⟩) fun h1 => h1.trans hY.1.1.1
    · have low : ∀ C ∈ l.cross, ¬ C ≤ M.block := fun C hC h1 => hr (hC.1.trans h1)
      exact .inr ⟨(highestUpTo_stays (stays := l.Fits) (.inr bot_le) M.block).resolve_left fun h1 => low _ h1 (highestUpTo_le _ _), pull_low M low⟩
  have hR : l.root ≤ X := hX.2 (.inl rfl)
  constructor
  · rcases hX.1 with h1 | ⟨_, ⟨M, hM, rfl⟩, h1⟩
    · exact .inl h1
    · rcases key M with h2 | ⟨-, h2⟩
      · exact .inr ⟨_, ⟨M, hM, rfl⟩, h2.trans h1⟩
      · exact .inl (le_antisymm (h1.symm.trans_le h2) hR)
  · rintro _ (rfl | ⟨_, ⟨M, hM, rfl⟩, rfl⟩)
    · exact hR
    · rcases key M with h2 | ⟨h2, -⟩
      · rw [h2]; exact hX.2 (.inr ⟨_, ⟨M, hM, rfl⟩, rfl⟩)
      · exact h2.trans hR

/-- **The head that users see** is the one that the level lets a node compute, from its live locks and its votes `S`. In slot 0 the engine uses no votes: the walk ends where it starts. -/
theorem output_head (h : Sees name slot A.holds A.sampled Φ l) (hk : sp.slot t = k) (now : ∀ C ∈ Φ.tree, C.slot ≤ k) {live : Set (Place onPayload)}
    (hX : IsGreatest (insert l.root (highestUpTo l.Fits '' live)) X) (hXi : In name Φ X) (eX : node name X = AC.anchor sp A Φ t)
    (hD : D = (if sp.ts k + 2 * sp.Δ ≤ t then A.headView Φ k ⊤ else AC.views sp A Φ t true) ∨ k = 0 ∧ X.payload = .open) (v : SameVotes name who Φ S D place) :
    ∃ H, node name H = AC.outputHead sp A Φ t ∧ In name Φ H ∧ ∃ tie, TodayEpbsQuick.HeadFrom slot name tie l live k S H := by
  classical
  subst hk
  have hF : only (onPayload := onPayload) name l (fun _ => True) = l := only_all _ fun _ => trivial
  have cr : ∀ {c : B} {C : Beacon sp.n} (p : Payload), C.root = name c → (AC.domain sp A Φ Φ.tree ⟨C.root, status p⟩ ↔ (⟨c, p⟩ : Place onPayload) ∈ (only name l fun _ => True).cross) := fun {c C} p e => by
    rw [hF, h.cross_all]
    exact iff_of_eq (congrArg (AC.domain sp A Φ Φ.tree) (by rw [e]; rfl))
  let tie : B → Prop := fun c => ∃ C ∈ Φ.tree, C.root = name c ∧ directMajority C (AC.splitCount sp A Φ (sp.slot t) false C)
  have key : ∀ q : Payload, ∀ {c : B} {C : Beacon sp.n}, C ∈ Φ.tree → C.root = name c → score (fun _ A => A.ncard) (sp.slot t) S (⟨c, q⟩ : Place onPayload) = D.score (Extends Φ ⟨C.root, status q⟩) true := fun q c C hC eC =>
    (v.score_eq h (X := ⟨c, q⟩) ⟨C, hC, eC⟩ (sp.slot t)).trans (by rw [eC]; rfl)
  have w : SameWay name slot A Φ l (fun _ => True) D (sp.slot t) (AC.splitCount sp A Φ (sp.slot t) false) (AC.domain sp A Φ Φ.tree) (TodayEpbsQuick.Pays slot name tie (sp.slot t) S) fun _ => True :=
    { sees := h
      down := fun _ _ _ _ => trivial
      now := now
      opens := fun c C _ e => cr .open e
      missed := fun c C _ e => cr .missed e
      pays := fun c C _ e => (cr .paid e).trans (by simp)
      settles := fun c C hC eC _ _ => by
        have k1 := key .paid hC eC
        have k2 := key .missed hC eC
        have ht : tie c ↔ directMajority C (AC.splitCount sp A Φ (sp.slot t) false C) :=
          ⟨fun ⟨C', hC', e', hp⟩ => h.ok.coherent.1 hC' hC (e'.trans eC.symm) ▸ hp, fun hp => ⟨C, hC, eC, hp⟩⟩
        rw [true_and]
        unfold TodayEpbsQuick.Pays Picks
        dsimp only
        rw [h.slot c C hC eC]
        by_cases hk : C.slot + 1 = sp.slot t
        · rw [ite_eq_left hk]
          simp only [hk, true_implies, ne_eq, not_true, false_implies, and_true]
          change score (fun _ A => A.ncard) (sp.slot t) S (⟨c, .missed⟩ : Place _) < score (fun _ A => A.ncard) (sp.slot t) S (⟨c, .paid⟩ : Place _) ∨
            score (fun _ A => A.ncard) (sp.slot t) S (⟨c, .missed⟩ : Place _) = score (fun _ A => A.ncard) (sp.slot t) S (⟨c, .paid⟩ : Place _) ∧ _ ↔ _
          rw [k1, k2]
          exact or_congr Iff.rfl (and_congr_right fun _ => ht)
        · rw [ite_eq_right hk]
          simp only [hk, false_implies, ne_eq, not_false_iff, true_implies, true_and]
          change (heard S.all).ncard < 2 * score (fun _ A => A.ncard) (sp.slot t) S (⟨c, .paid⟩ : Place _) ∧
            score (fun _ A => A.ncard) (sp.slot t) S (⟨c, .missed⟩ : Place _) ≤ score (fun _ A => A.ncard) (sp.slot t) S (⟨c, .paid⟩ : Place _) ↔ _
          rw [k1, k2, v.heard_card]
          rfl }
  obtain ⟨hB, eB⟩ := AC.beacon_spec sp Φ (x := node name X) hXi
  obtain ⟨Z, hZi, h1, h2, h3⟩ := w.walk v (m := sp.slot t) rfl (strict := False)
    (c := fun E => (settling slot name (sp.slot t) (TodayEpbsQuick.Pays slot name tie (sp.slot t) S) (only name l fun _ => True).cross (only name l fun _ => True).stop (sp.slot t) S).counts E ∨ slot E.block = sp.slot t ∧ E.payload = .open)
    (fun E => or_congr Iff.rfl (and_iff_right not_false).symm) (node name X) (AC.views sp A Φ t false) _ X _ hB eB
      (Set.ncard_le_ncard (fun _ h => h.1) h.ok.finite)
  rw [hF] at h1 h2
  refine ⟨Z, ?_, hZi, tie, X, hX, h1, h2⟩
  refine ((h3.resolve_right fun h => h.1).1.symm.trans ?_)
  rcases hD with rfl | ⟨h0, hp⟩
  · unfold AC.outputHead
    dsimp only
    rw [← eX]
    rfl
  · have e1 : status X.payload = .pending := by rw [hp]; rfl
    have e2 : (node name X).status = .pending := e1
    have hs : sp.slot t ≤ (AC.beacon sp Φ (node name X)).slot := h0.le.trans (Nat.zero_le _)
    unfold AC.outputHead
    dsimp only
    rw [← eX, e1, e2, walk_slot hs, walk_slot hs]

end Consensus.Layers.Slots.EpbsRules
end
