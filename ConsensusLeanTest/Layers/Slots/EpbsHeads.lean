module
public import ConsensusLeanTest.Layers.Combined.TodayEpbsMembers
public import ConsensusLeanTest.Layers.Slots.EpbsMoment
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Check.Guide
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

public section

/-! # Today's ePBS node and the level find the same head

This compares single states of both: a proposer, a voter and a member of the payload committee, when
it looks for its head. What both know is given (`Moment`, `SameMail`). The results:

* `proposer_head`: today's head is the only head of the level.
* `member_head`: today's head is the only one that `Finds` allows. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRules

open Consensus EpbsGoldilocks Chain Epbs Framed Relation TodayEpbs

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop}
  {sp : Goldilocks.AC.ACParams} {name slot : B → Nat} {who : V ≃ Fin sp.n} {A : State sp.n}
  {Φ : Frame sp.n} {t : Time} {l : Limits (Place onPayload)} {S : Look V (Place onPayload)}
  {D : Declaration sp.n Node} {place : Node → Place onPayload} {k m : Nat}
  {locks : Set (Place onPayload)} {X : Place onPayload} {cast : Sample → B × Bool}

omit [Finite V] in
/-- A walk has one end. -/
theorem end_iff {P : Type} [PartialOrder P] {g : Guide P} {start : Set P} {a H : P}
    (ha : IsGreatest start a) (h : ReflTransGen g.Step a H) (h0 : g.children H = ∅) (Y : P) :
    g.IsEnd start Y ↔ Y = H := by
  constructor
  · rintro ⟨a', ha', h1, h2⟩
    obtain rfl := ha.unique ha'
    exact ends_unique h1 h h2 h0 (fun _ _ => rfl) fun _ _ _ => Iff.rfl
  · rintro rfl
    exact ⟨a, ha, h, h0⟩

namespace Moment

variable (M : Moment sp name slot who A Φ t l S D place k m locks X)
include M

/-- The block where today's walk starts. -/
theorem beacon_start : AC.beacon sp Φ (node name X) ∈ Φ.tree ∧
    (AC.beacon sp Φ (node name X)).root = name X.block :=
  AC.beacon_spec sp Φ (x := node name X) M.start_in

/-- A proposer and a member may cross all that is not ruled out. -/
theorem crosses_free {p q : Prop} (hpq : p ∨ q) (a : Node) {c : B} {C : Beacon sp.n}
    (eC : C.root = name c) (s : Payload) : crosses sp A Φ k a p q ⟨C.root, status s⟩ ↔
      (⟨c, s⟩ : Place onPayload) ∈ (only name l (Goes sp A Φ k p q)).cross := by
  rw [← M.frozen_iff, show (⟨C.root, status s⟩ : Node) = node name (⟨c, s⟩ : Place onPayload) by
    rw [eC]; rfl]
  have hu : p ∨ q ∨ Φ.viableTree (region sp A Φ k) = ∅ := hpq.imp_right .inl
  have hS : among sp A Φ k p q = Φ.tree := ite_eq_left hu
  constructor
  · rintro ⟨h | ⟨-, -, -, h⟩, -⟩
    · exact h
    · exact ⟨hS ▸ h, .inl hu⟩
  · exact fun h => ⟨.inl h, hpq.imp_right .inl⟩

theorem goes_free {p q : Prop} (hpq : p ∨ q) :
    only (onPayload := onPayload) name l (Goes sp A Φ k p q) = l :=
  only_all _ fun _ h => absurd (hpq.imp_right .inl) h

/-- The walk of a node that looks among all blocks. -/
theorem same_free {p q : Prop} (hpq : p ∨ q) (a : Node) {ptc : Beacon sp.n → PtcCount sp.n}
    {T : B → Prop} (hT : ∀ c, ∀ C ∈ Φ.tree, C.root = name c → C.slot < k →
      (⟨c, .paid⟩ : Place onPayload) ∈ l.cross → (T c ↔ Picks Φ k D (ptc C) C)) :
    SameWay name slot A Φ l (Goes sp A Φ k p q) D k ptc (crosses sp A Φ k a p q) T fun _ => True
    where
  sees := M.sees
  down _ _ := M.goes_down
  now := M.now
  opens _ _ _ eC := M.crosses_free hpq a eC .open
  missed _ _ _ eC := M.crosses_free hpq a eC .missed
  pays _ _ _ eC := (M.crosses_free hpq a eC .paid).trans (by simp)
  settles c C hC eC h1 h2 := by
    rw [M.goes_free hpq] at h2
    rw [hT c C hC eC h1 h2, true_and]

end Moment

/-- **A proposer has one head here, and it is that of today's node.** -/
theorem proposer_head (M : Moment sp name slot who A Φ t l S D place (m + 1) m locks X)
    (r : Run V (Place onPayload)) (P : Mail V B) {v : V} {cut : PayloadVotes V B}
    (hD : D = AC.views sp A Φ t true) (hS : S.time = 4 * m + 4) (early : ∀ C ∈ Φ.tree, C.slot ≤ m)
    (has : ∀ c, (⟨c, .paid⟩ : Place onPayload) ∈ l.cross → ⟨c, .paid⟩ ∈ r.has v (4 * m + 4))
    (mail : SameMail name who Φ A.ptc m (Goldilocks.AC.freeze sp (m + 1)) cut (P v m 4) cast) :
    ∃ H, node name H = (AC.walk sp A Φ t true).2.1 ∧ ∀ Y,
      (TodayEpbs.guide slot name (ready r P) v l.cross l.stop m S).IsEnd (insert l.root locks) Y ↔
        Y = H := by
  subst hD
  have e : (AC.walk sp A Φ t true).2.1 = headWalk Φ (node name X) (m + 1)
      (AC.views sp A Φ t true) (AC.splitCount sp A Φ (m + 1) true) (AC.views sp A Φ t true)
      (crosses sp A Φ (m + 1) (node name X) (true = true) (false = true)) A.holds id Φ.tree.ncard
        (AC.beacon sp Φ (node name X)) (node name X).status := by
    rw [M.start]
    exact walk_eq true false M.time
  have w := M.same_free (p := true = true) (q := false = true) (.inl rfl) (node name X)
    (ptc := AC.splitCount sp A Φ (m + 1) true) (T := Settles slot name (ready r P) v m S)
    fun c C hC eC h1 h2 => by
      refine Iff.trans (M.settles_iff rfl (fresh := True) hC eC (fun _ => trivial) (fun hm => ?_))
        (by rw [true_and])
      unfold ready
      rw [hS, ite_eq_right (by omega), true_and]
      refine (and_iff_right (has c h2)).trans ?_
      unfold AC.splitCount
      exact (mail.says_proposer hC eC hm _).symm
  obtain ⟨hB, eB⟩ := M.beacon_start
  obtain ⟨Z, -, h1, h2, h3⟩ := w.walk M.votes (m := m) rfl (strict := True)
    (c := (settling slot name (m + 1) (Settles slot name (ready r P) v m S) l.cross l.stop m S).counts)
    (fun E => ⟨.inl, fun h => h.elim id fun h => absurd trivial h.1⟩) (node name X) _ _ X _ hB eB (Set.ncard_le_ncard (fun _ h => h.1) M.sees.ok.finite)
  rw [M.goes_free (.inl rfl)] at h1 h2
  rcases h3 with ⟨h3, -⟩ | ⟨-, -, E, hE, -, h3, -⟩
  · exact ⟨Z, (e.trans h3).symm, fun Y => end_iff M.highest h1 h2 Y⟩
  · have := early E hE
    omega

/-- **A member of the payload committee has one head here, and it is that of today's node.** -/
theorem member_head (r : Run V (Place onPayload)) (P : Mail V B)
    (locksOf : V → Nat → Look V (Place onPayload) → Set (Place onPayload))
    (Ψ : V → Nat → Limits (Place onPayload)) {v : V}
    (M : Moment sp name slot who A Φ t (Ψ v (4 * k + 2)) (r.look v k 2 (4 * k + 2)) D place k k
      (locksOf v k (r.look v k 2 (4 * k + 2))) X)
    (hD : D = A.headView Φ k ⊤)
    (bnd : ∀ c, ∀ C ∈ Φ.tree, C.root = name c → C.slot + 1 = k →
      (boundAt slot r P v k (4 * k + 2) c ↔ AC.fullBound sp A Φ k C))
    (mail : SameMail name who Φ A.ptc (k - 1) (Goldilocks.AC.freeze sp k) (P v (k - 1) 3)
      (P v (k - 1) 6) cast) :
    ∃ H, node name H = (AC.walk sp A Φ t false true).2.1 ∧ ∀ Y,
      Finds slot name Ψ r P locksOf v k Y ↔ Y = H := by
  classical
  subst hD
  have e : (AC.walk sp A Φ t false true).2.1 = headWalk Φ (node name X) k
      (AC.views sp A Φ t false) (AC.splitCount sp A Φ k false) (A.headView Φ k ⊤)
      (crosses sp A Φ k (node name X) (false = true) (true = true)) A.holds id Φ.tree.ncard
        (AC.beacon sp Φ (node name X)) (node name X).status := by
    rw [M.start]
    exact walk_eq false true M.time
  have w := M.same_free (p := false = true) (q := true = true) (.inr rfl) (node name X)
    (ptc := AC.splitCount sp A Φ k false)
    (T := Weighs slot name r P v k (r.look v k 2 (4 * k + 2))) fun c C hC eC h1 h2 => by
      have key : ∀ q : Payload, score (fun _ A => A.ncard) k (r.look v k 2 (4 * k + 2))
          (⟨c, q⟩ : Place onPayload) = (A.headView Φ k ⊤).score (Extends Φ ⟨C.root, status q⟩) true := fun q =>
        (M.votes.score_eq M.sees (X := ⟨c, q⟩) ⟨C, hC, eC⟩ k).trans (by rw [eC]; rfl)
      have k1 := key .paid
      have k2 := key .missed
      unfold Weighs Picks
      dsimp only
      rw [M.sees.slot c C hC eC]
      by_cases hk : C.slot + 1 = k
      · rw [ite_eq_left hk]
        simp only [hk, true_implies, ne_eq, not_true, false_implies, and_true]
        change score (fun _ A => A.ncard) k (r.look v k 2 (4 * k + 2)) (⟨c, .missed⟩ : Place _) <
          score (fun _ A => A.ncard) k (r.look v k 2 (4 * k + 2)) (⟨c, .paid⟩ : Place _) ∨
          score (fun _ A => A.ncard) k (r.look v k 2 (4 * k + 2)) (⟨c, .missed⟩ : Place _) =
          score (fun _ A => A.ncard) k (r.look v k 2 (4 * k + 2)) (⟨c, .paid⟩ : Place _) ∧ _ ↔ _
        rw [k1, k2]
        refine or_congr Iff.rfl (and_congr_right fun _ => ?_)
        rw [show boundAt slot r P v k (r.look v k 2 (4 * k + 2)).time c = AC.fullBound sp A Φ k C from
          propext (bnd c C hC eC hk)]
        unfold AC.splitCount
        exact (mail.says_voter hC eC (by omega) _).symm
      · rw [ite_eq_right hk]
        simp only [hk, false_implies, ne_eq, not_false_iff, true_implies, true_and]
        change (heard (r.look v k 2 (4 * k + 2)).all).ncard <
          2 * score (fun _ A => A.ncard) k (r.look v k 2 (4 * k + 2)) (⟨c, .paid⟩ : Place _) ∧
          score (fun _ A => A.ncard) k (r.look v k 2 (4 * k + 2)) (⟨c, .missed⟩ : Place _) ≤
          score (fun _ A => A.ncard) k (r.look v k 2 (4 * k + 2)) (⟨c, .paid⟩ : Place _) ↔ _
        rw [k1, k2, M.votes.heard_card]
        rfl
  obtain ⟨hB, eB⟩ := M.beacon_start
  obtain ⟨Z, -, h1, h2, h3⟩ := w.walk M.votes (m := k) rfl (strict := False)
    (c := fun E => (settling slot name k (Weighs slot name r P v k (r.look v k 2 (4 * k + 2)))
      (Ψ v (4 * k + 2)).cross (Ψ v (4 * k + 2)).stop k (r.look v k 2 (4 * k + 2))).counts E ∨ slot E.block = k ∧ E.payload = .open)
    (fun E => or_congr Iff.rfl (and_iff_right not_false).symm) (node name X) (AC.views sp A Φ t false) _ X _ hB eB
      (Set.ncard_le_ncard (fun _ h => h.1) M.sees.ok.finite)
  rw [M.goes_free (.inr rfl)] at h1 h2
  rcases h3 with ⟨h3, -⟩ | ⟨h3, -⟩
  · exact ⟨Z, (e.trans h3).symm, fun Y => end_iff M.highest h1 h2 Y⟩
  · exact h3.elim

end Consensus.Layers.Slots.EpbsRules
end
