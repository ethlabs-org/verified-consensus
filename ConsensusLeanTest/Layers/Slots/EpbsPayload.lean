module
public import ConsensusLeanTest.Layers.Slots.EpbsVotes
import ConsensusLean.Lemmas.Blocks.NoRepeats
import Mathlib.Data.Fintype.Card

public section

/-! # The payload committee counts the same for today's ePBS node and in the level

Today's node gives each member of the committee a seat, and asks whether more than half of the taken
seats say that the payload came. The level compares two sides (`Says`). `says_voter` and
`says_proposer` show that this is the same. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRules

open Consensus EpbsGoldilocks Chain Epbs TodayEpbs

variable {V B : Type}

/-- **The same votes of the payload committee** of slot `m`: `now` are all that the node has, and
`cut` those that it got before `t`. `cast` translates what a vote says. A vote with a wrong digest
says something about a block that nobody has. -/
structure SameMail {n : Nat} (name : B → Nat) (who : V ≃ Fin n) (Φ : Frame n) (pool : PtcPool n)
    (m : Nat) (t : Time) (cut now : PayloadVotes V B) (cast : Sample → B × Bool) : Prop where
  inj : cast.Injective
  yes : ∀ c, ∀ C ∈ Φ.tree, C.root = name c →
    cast ⟨C.root, C.acPayload.bid.digest, true⟩ = (c, true)
  now : ∀ x y, (x, y) ∈ now ↔
    ∃ e ∈ pool, e.1.slot = m ∧ e.1.signer = who x ∧ cast e.1.target = y
  cut : ∀ x y, (x, y) ∈ cut ↔
    ∃ e ∈ pool, e.1.slot = m ∧ e.1.signer = who x ∧ cast e.1.target = y ∧ e.2 < t

theorem dups_iff {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    1 < l.eraseDups.length ↔ ∃ a ∈ l, ∃ b ∈ l, a ≠ b := by
  have hn := Consensus.Blocks.nodup_eraseDups l
  constructor
  · intro h
    have h0 : 0 < l.eraseDups.length := by omega
    refine ⟨l.eraseDups[0], List.mem_eraseDups.1 (List.getElem_mem h0), l.eraseDups[1],
      List.mem_eraseDups.1 (List.getElem_mem h), fun e => ?_⟩
    have := (List.Nodup.getElem_inj_iff hn).1 e
    omega
  · rintro ⟨a, ha, b, hb, hne⟩
    by_contra h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_eraseDups.2 ha)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_eraseDups.2 hb)
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact hne rfl

namespace SameMail

variable {n : Nat} {name : B → Nat} {who : V ≃ Fin n} {Φ : Frame n} {pool : PtcPool n}
  {m : Nat} {t : Time} {cut now : PayloadVotes V B} {cast : Sample → B × Bool}
  (h : SameMail name who Φ pool m t cut now cast)
include h

/-- The votes of a member that today's node looks at. -/
private theorem own {x : V} {p : Sample → Prop} {q : Time → Prop} :
    (∃ e ∈ pool.filter fun e => e.1.slot == m && e.1.signer == who x, p e.1.target ∧ q e.2) ↔
      ∃ e ∈ pool, (e.1.slot = m ∧ e.1.signer = who x) ∧ p e.1.target ∧ q e.2 := by
  simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, and_assoc]

private theorem has_vote {x : V} {c : B} {C : Beacon n} (hC : C ∈ Φ.tree) (eC : C.root = name c)
    (β : Prop) : (∃ y, (y = (c, true) ↔ β) ∧ (x, y) ∈ now) ↔
      ∃ e ∈ pool, (e.1.slot = m ∧ e.1.signer = who x) ∧
        (e.1.target = ⟨C.root, C.acPayload.bid.digest, true⟩ ↔ β) := by
  have key : ∀ s, cast s = (c, true) ↔ s = ⟨C.root, C.acPayload.bid.digest, true⟩ := fun s =>
    ⟨fun e => h.inj (e.trans (h.yes c C hC eC).symm), fun e => e ▸ h.yes c C hC eC⟩
  constructor
  · rintro ⟨y, h1, h2⟩
    obtain ⟨e, he, h3, h4, rfl⟩ := (h.now x y).1 h2
    exact ⟨e, he, ⟨h3, h4⟩, (key _).symm.trans h1⟩
  · rintro ⟨e, he, ⟨h3, h4⟩, h5⟩
    exact ⟨_, (key _).trans h5, (h.now x _).2 ⟨e, he, h3, h4, rfl⟩⟩

private theorem twice {x : V} : x ∈ votedTwice now ↔ 1 < ((pool.filter fun e =>
    e.1.slot == m && e.1.signer == who x).map Prod.fst).eraseDups.length := by
  rw [dups_iff]
  constructor
  · rintro ⟨y, z, hy, hz, hne⟩
    obtain ⟨e, he, h1, h2, rfl⟩ := (h.now x y).1 hy
    obtain ⟨g, hg, h3, h4, rfl⟩ := (h.now x z).1 hz
    refine ⟨e.1, List.mem_map.2 ⟨e, ?_, rfl⟩, g.1, List.mem_map.2 ⟨g, ?_, rfl⟩,
      fun h5 => hne (h5 ▸ rfl)⟩ <;> simp [*]
  · rintro ⟨a, ha, b, hb, hne⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at he hg
    refine ⟨_, _, (h.now x _).2 ⟨e, he.1, he.2.1, he.2.2, rfl⟩,
      (h.now x _).2 ⟨g, hg.1, hg.2.1, hg.2.2, rfl⟩, fun h1 => hne ?_⟩
    have h1 := h.inj h1
    obtain ⟨⟨a, b, c⟩, d⟩ := e
    obtain ⟨⟨a', b', c'⟩, d'⟩ := g
    simp_all

private theorem heard_cut {x : V} : x ∈ heard cut ↔
    ∃ e ∈ pool, (e.1.slot = m ∧ e.1.signer = who x) ∧ e.2 < t := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨e, he, h1, h2, -, h3⟩ := (h.cut x y).1 hy
    exact ⟨e, he, ⟨h1, h2⟩, h3⟩
  · rintro ⟨e, he, ⟨h1, h2⟩, h3⟩
    exact ⟨_, (h.cut x _).2 ⟨e, he, h1, h2, rfl, h3⟩⟩

private theorem heard_now {x : V} : x ∈ heard now ↔
    ∃ e ∈ pool, e.1.slot = m ∧ e.1.signer = who x := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨e, he, h1, h2, -⟩ := (h.now x y).1 hy
    exact ⟨e, he, h1, h2⟩
  · rintro ⟨e, he, h1, h2⟩
    exact ⟨_, (h.now x _).2 ⟨e, he, h1, h2, rfl⟩⟩

variable {c : B} {C : Beacon n} (hC : C ∈ Φ.tree) (eC : C.root = name c) (hm : C.slot = m)
include hC eC hm

/-- What the seat of a member says, for a voter: its favoured side first, and then the other. -/
private theorem seat_voter (β : Prop) [Decidable β] (x : V) :
    let F := favoured now {y | y = (c, true) ↔ β}
    let seat := ptcSeat pool C.slot ⟨C.root, C.acPayload.bid.digest, true⟩ (who x) t false (decide β)
    (x ∈ F → seat = some (decide β)) ∧ (x ∉ F → x ∈ heard cut → seat = some (decide ¬ β)) ∧
      (x ∉ F → x ∉ heard cut → seat = none) := by
  classical
  intro F
  subst hm
  have hF : x ∈ F ↔ (∃ e ∈ pool, (e.1.slot = C.slot ∧ e.1.signer = who x) ∧
      (e.1.target = ⟨C.root, C.acPayload.bid.digest, true⟩ ↔ β)) ∨ x ∈ votedTwice now :=
    or_congr (h.has_vote hC eC β) Iff.rfl
  rw [h.twice] at hF
  have hcut : x ∈ heard cut ↔ ((pool.filter fun e => e.1.slot == C.slot && e.1.signer == who x).any
      fun e => e.2 < t) = true := by
    rw [h.heard_cut, List.any_eq_true]
    simp [and_assoc]
  unfold ptcSeat
  dsimp only
  by_cases hβ : β
  · have hF' : x ∈ F ↔ ((pool.filter fun e => e.1.slot == C.slot && e.1.signer == who x).any
        fun e => e.1.target == ⟨C.root, C.acPayload.bid.digest, true⟩) = true ∨
          1 < ((pool.filter fun e => e.1.slot == C.slot && e.1.signer == who x).map
            Prod.fst).eraseDups.length := by
      rw [hF, List.any_eq_true]
      simp [and_assoc, hβ]
    simp only [hβ, decide_true, ite_true, Bool.false_eq_true, ite_false, not_true, decide_false]
    exact ⟨fun h1 => ite_eq_left (hF'.1 h1), fun h1 h2 =>
      (ite_eq_right fun h3 => h1 (hF'.2 h3)).trans (ite_eq_left (hcut.1 h2)), fun h1 h2 =>
      (ite_eq_right fun h3 => h1 (hF'.2 h3)).trans (ite_eq_right fun h3 => h2 (hcut.2 h3))⟩
  · have hF' : x ∈ F ↔ ((pool.filter fun e => e.1.slot == C.slot && e.1.signer == who x).any
        fun e => e.1.target != ⟨C.root, C.acPayload.bid.digest, true⟩) = true ∨
          1 < ((pool.filter fun e => e.1.slot == C.slot && e.1.signer == who x).map
            Prod.fst).eraseDups.length := by
      rw [hF, List.any_eq_true]
      simp [and_assoc, hβ]
    simp only [hβ, decide_false, ite_false, Bool.false_eq_true, not_false_iff, decide_true]
    exact ⟨fun h1 => ite_eq_left (hF'.1 h1), fun h1 h2 =>
      (ite_eq_right fun h3 => h1 (hF'.2 h3)).trans (ite_eq_left (hcut.1 h2)), fun h1 h2 =>
      (ite_eq_right fun h3 => h1 (hF'.2 h3)).trans (ite_eq_right fun h3 => h2 (hcut.2 h3))⟩

/-- **A voter and a member count the same.** `β` says whether they favour the payload. -/
theorem says_voter [Finite V] (β : Prop) [Decidable β] :
    directMajority C (ptcCount pool C.slot ⟨C.root, C.acPayload.bid.digest, true⟩ t false
      (decide β)) ↔ Says β cut now c := by
  classical
  have seat := h.seat_voter hC eC hm β
  dsimp only at seat
  unfold directMajority PtcCount.score ptcCount Says
  dsimp only
  rw [ite_eq_left rfl]
  set F := favoured now {y | y = (c, true) ↔ β}
  have parts : (Finset.univ.filter fun k => (ptcSeat pool C.slot
      ⟨C.root, C.acPayload.bid.digest, true⟩ k t false (decide β)).isSome).card =
        (heard cut \ F).ncard + F.ncard := by
    rw [← Set.ncard_union_eq Set.disjoint_sdiff_left]
    refine (card_eq (who := who) fun x => ?_).symm
    obtain ⟨h1, h2, h3⟩ := seat x
    rw [Finset.mem_filter, Set.sdiff_union_self, Set.mem_union]
    by_cases hF : x ∈ F
    · simp [hF, h1 hF]
    · by_cases hh : x ∈ heard cut
      · simp [hh, h2 hF hh]
      · simp [hh, hF, h3 hF hh]
  rw [parts]
  by_cases hβ : β
  · have yes : (Finset.univ.filter fun k => ptcSeat pool C.slot
        ⟨C.root, C.acPayload.bid.digest, true⟩ k t false (decide β) = some true).card = F.ncard := by
      refine (card_eq (who := who) fun x => ?_).symm
      obtain ⟨h1, h2, h3⟩ := seat x
      rw [Finset.mem_filter]
      by_cases hF : x ∈ F
      · rw [h1 hF]; simp [hF, hβ]
      · by_cases hh : x ∈ heard cut
        · rw [h2 hF hh]; simp [hF, hβ]
        · simp [hF, h3 hF hh]
    rw [yes]
    simp only [hβ, true_implies, not_true, false_implies, and_true]
    omega
  · have yes : (Finset.univ.filter fun k => ptcSeat pool C.slot
        ⟨C.root, C.acPayload.bid.digest, true⟩ k t false (decide β) = some true).card =
          (heard cut \ F).ncard := by
      refine (card_eq (who := who) fun x => ?_).symm
      obtain ⟨h1, h2, h3⟩ := seat x
      rw [Finset.mem_filter, Set.mem_sdiff]
      by_cases hF : x ∈ F
      · rw [h1 hF]; simp [hF, hβ]
      · by_cases hh : x ∈ heard cut
        · rw [h2 hF hh]; simp [hF, hh, hβ]
        · simp [hF, hh, h3 hF hh]
    rw [yes]
    simp only [hβ, false_implies, not_false_iff, true_implies, true_and]
    omega

/-- **A proposer counts the same.** It takes all votes that it has, and leaves out nobody. -/
theorem says_proposer [Finite V] (β : Bool) :
    directMajority C (ptcCount pool C.slot ⟨C.root, C.acPayload.bid.digest, true⟩ t true β) ↔
      Says False now now c := by
  classical
  subst hm
  unfold directMajority PtcCount.score ptcCount Says
  dsimp only
  rw [ite_eq_left rfl]
  set F := favoured now {y | y = (c, true) ↔ False} with hFd
  -- a member is against the payload if it has some other vote
  have hF : ∀ x, x ∈ F ↔ ((pool.filter fun e => e.1.slot == C.slot && e.1.signer == who x).any
      fun e => e.1.target != ⟨C.root, C.acPayload.bid.digest, true⟩) = true := by
    intro x
    have e : x ∈ F ↔ ∃ e ∈ pool, (e.1.slot = C.slot ∧ e.1.signer = who x) ∧
        (e.1.target = ⟨C.root, C.acPayload.bid.digest, true⟩ ↔ False) := by
      refine Iff.trans ⟨fun h1 => h1.elim id ?_, .inl⟩ (h.has_vote hC eC False)
      rintro ⟨y, z, hy, hz, hne⟩
      by_cases h2 : y = (c, true)
      · exact ⟨z, iff_false_intro fun h3 => hne (h2.trans h3.symm), hz⟩
      · exact ⟨y, iff_false_intro h2, hy⟩
    rw [e, List.any_eq_true]
    simp [and_assoc]
  have hH : ∀ x, x ∈ heard now ↔
      (pool.filter fun e => e.1.slot == C.slot && e.1.signer == who x).isEmpty = false := by
    intro x
    rw [h.heard_now, List.isEmpty_eq_false_iff_exists_mem]
    simp
  have sub : F ⊆ heard now := fun x h1 => h1.elim (fun ⟨y, _, h2⟩ => ⟨y, h2⟩)
    fun ⟨y, _, h2, _⟩ => ⟨y, h2⟩
  have seat : ∀ x, ptcSeat pool C.slot ⟨C.root, C.acPayload.bid.digest, true⟩ (who x) t true β =
      if x ∈ heard now then some (decide (x ∉ F)) else none := by
    intro x
    unfold ptcSeat
    dsimp only
    rw [ite_eq_left rfl]
    by_cases h1 : x ∈ heard now
    · rw [ite_eq_left h1, ite_eq_right (by rw [(hH x).1 h1]; exact Bool.false_ne_true)]
      congr 1
      by_cases h2 : x ∈ F
      · simp [h2, (hF x).1 h2]
      · have h3 : ((pool.filter fun e => e.1.slot == C.slot && e.1.signer == who x).any
            fun e => e.1.target != ⟨C.root, C.acPayload.bid.digest, true⟩) = false :=
          Bool.eq_false_iff.2 fun h3 => h2 ((hF x).2 h3)
        have h4 : ((pool.filter fun e => e.1.slot == C.slot && e.1.signer == who x).any
            fun e => e.1.target == ⟨C.root, C.acPayload.bid.digest, true⟩) = true := by
          obtain ⟨e, he⟩ := List.isEmpty_eq_false_iff_exists_mem.1 ((hH x).1 h1)
          refine List.any_eq_true.2 ⟨e, he, ?_⟩
          have := List.any_eq_false.1 h3 e he
          simpa using this
        simp [h2, h3, h4]
    · rw [ite_eq_right h1, ite_eq_left]
      by_contra h2
      exact h1 ((hH x).2 (Bool.eq_false_iff.2 h2))
  have parts : (Finset.univ.filter fun k => (ptcSeat pool C.slot
      ⟨C.root, C.acPayload.bid.digest, true⟩ k t true β).isSome).card = (heard now).ncard := by
    refine (card_eq (who := who) fun x => ?_).symm
    rw [Finset.mem_filter, seat x]
    by_cases h1 : x ∈ heard now <;> simp [h1]
  have yes : (Finset.univ.filter fun k => ptcSeat pool C.slot
      ⟨C.root, C.acPayload.bid.digest, true⟩ k t true β = some true).card =
        (heard now \ F).ncard := by
    refine (card_eq (who := who) fun x => ?_).symm
    rw [Finset.mem_filter, seat x, Set.mem_sdiff]
    by_cases h1 : x ∈ heard now <;> simp [h1]
  rw [parts, yes]
  have := Set.ncard_sdiff_add_ncard_of_subset sub
  simp only [false_implies, not_false_iff, true_implies, true_and]
  omega

end SameMail

end Consensus.Layers.Slots.EpbsRules
end
