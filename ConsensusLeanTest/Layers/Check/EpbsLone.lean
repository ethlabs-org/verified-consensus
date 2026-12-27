module
public import ConsensusLeanTest.Layers.Check.EpbsAlike

public section

/-! # Runs of today's ePBS with a second block of a slot, and with a late one

Not part of the design and not measured. In both runs block 1 belongs to slot 1. See `second` and
`late` for what happens, and `Check/EpbsAlike` for the nodes. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayEpbs.Alike
open Chain Epbs Finality Framed Run Relation TodayEpbs Turns Plan

theorem came_one : Came 1 := by decide
theorem side_one : side 1 = ⟨1, .paid⟩ := Place.ext rfl ((side_paid 1).2 came_one)
theorem side_zero : side 0 = ⟨0, .missed⟩ := rfl
/-- Places of blocks up to `b`. -/
@[expose] def upTo (b t : Nat) : Set Pl := {X ∈ Has t | X.block ≤ b}
theorem upTo_top {b s t : Nat} (h : s = 0 ∨ 4 * s < t) (h2 : s ≤ b) : top s ∈ upTo b t := ⟨has_top h, h2⟩
theorem upTo_missed {b s t : Nat} (h : s = 0 ∨ 4 * s < t) (h2 : s ≤ b) : ⟨s, .missed⟩ ∈ upTo b t := ⟨⟨h, fun h => by cases h⟩, h2⟩

/-! ## A second block -/

@[expose] def pick₂ (s : Nat) : Pl := if s ≤ 1 then top s else ⟨1, .missed⟩
@[expose] def hd₂ (s : Nat) : Pl := if s = 0 then ⟨0, .missed⟩ else ⟨1, .missed⟩
@[expose] def offer (s : Nat) : Proposal N4 Pl := ⟨top (s + 1), side s, full {x | x.1 ∈ half ∧ x.2 = pick₂ s} (4 * s + 4)⟩
/-- **A second block in slot 2.** Block 1 is proposed in slot 1, and its payload comes. In slot 2 all
receive block 2, which is on this payload, and also get another block that they cannot take. So they
go on without the payload. Nothing is proposed from slot 3 on. -/
@[expose] def second : Plan where
  pick := pick₂
  hd := hd₂
  has := upTo 2
  received s := {Q | 1 ≤ s ∧ s ≤ 2 ∧ Q = offer (s - 1)}
  leaders s := {x | s = 1 ∧ x = (0, offer 0)}
  mail := ⟨split, fun _ t => t < 9⟩

theorem pick_high {s} (h : 2 ≤ s) : pick₂ s = ⟨1, .missed⟩ := ite_eq_right (by omega)
theorem hd_high {s} (h : 1 ≤ s) : hd₂ s = ⟨1, .missed⟩ := ite_eq_right (by omega)

/-- No voter goes on with a payload. -/
theorem not_settled (v) {s : Nat} (hs : s ≤ 1) (S : Look N4 Pl) (h5 : s = 1 → S.time = 4 * s + 5) : ¬ Settles id id (ready second.run second.mail) v s S s := by
  rintro ⟨h, -⟩
  have h1 : ready second.run second.mail v s S.time s := h rfl
  unfold ready at h1
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · split at h1
    · rcases h1.1 with ⟨-, Q, h2, h3⟩ | h2
      · have h2 : Q ∈ second.run.received (0 + 1) v := by rw [h2]; rfl
        obtain ⟨-, -, rfl⟩ := h2
        exact absurd ((has_below (t := 5) _ (has_top (s := 1) (by omega)) _ h3).2 rfl).1 (by decide)
      · exact absurd (h2.1.2 rfl).1 (by decide)
    · exact absurd (h1.1.1.2 rfl).1 (by decide)
  · rw [ite_eq_left (h5 rfl)] at h1
    have nb : ¬ bound second.run second.mail v 1 1 := fun h => absurd (show 4 * 1 + 5 < 9 from h.1) (by omega)
    rw [eq_false nb] at h1
    exact not_said (v := v) came_one h1.2

theorem second_fair : second.Fair where
  keeps {v s d d'} h := fair_split.keeps v s d d' h
  mono h _ h1 := ⟨has_mono h h1.1, h1.2⟩
  below b h a hab := ⟨has_below b h.1 a hab, (block_le hab).trans h.2⟩
  sub h := h.1
  missed h := ⟨⟨h.1.1, fun h => by cases h⟩, h.2⟩
  genesis t := upTo_top (s := 0) (Or.inl rfl) (by omega)
  start := rfl
  has_hd {s t} h := by
    change hd₂ s ∈ upTo 2 t
    unfold hd₂
    split
    · exact upTo_missed (Or.inl rfl) (by omega)
    · exact upTo_missed (by omega) (by omega)
  side s := by change (hd₂ s).payload = _; unfold hd₂; split <;> rfl
  settled s := by
    by_cases hs : s ≤ 1
    · refine Or.inr ⟨ite_eq_left hs, ?_, fun v S h => not_settled v hs S fun h1 => ?_⟩
      · obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
        all_goals rfl
      · rcases h with h | ⟨-, x, hx, -⟩
        · exact h
        · omega
    · exact Or.inl ((hd_high (by omega)).trans (pick_high (by omega)).symm)
  fits s := by
    change (pick₂ s).Fits id s
    unfold pick₂
    split
    · exact ⟨le_rfl, by simp⟩
    · exact ⟨by change 1 ≤ s; omega, fun h => absurd (show 1 = s from h) (by omega)⟩
  next s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact Or.inl ⟨offer 0, ⟨le_rfl, by omega, rfl⟩, rfl, rfl⟩
    · refine Or.inr ⟨?_, (pick_high (by omega)).trans (hd_high hs).symm⟩
      rintro Q ⟨h1, h2, rfl⟩
      obtain rfl : s = 1 := by omega
      change side 1 ≠ hd₂ 1
      rw [side_one, hd_high le_rfl]
      exact fun h => by cases congrArg Place.payload h
  offer s Q := by
    rintro ⟨h1, h2, rfl⟩
    have e : (offer (s - 1)).block = top s := congrArg top (by omega : s - 1 + 1 = s)
    exact ⟨h1, side_top _, e, by rw [e]; exact upTo_top (by omega) h2, rfl⟩
  leads s x := by
    rintro ⟨rfl, rfl⟩
    exact ⟨rfl, ⟨le_rfl, by omega, rfl⟩, rfl⟩

theorem loneActs : LoneActs := by
  have h0 : (0 : N4) ∈ half := fair_split.zero
  refine ⟨N4, Nat, inferInstance, inferInstance, inferInstance, onP, com, id, id, second.run, second.mail, record, fun _ => none, second.K, half, runs second_fair, good second_fair,
    1, offer 1, 1, 0, h0, rfl, side_one, ?_, fun h => absurd (show 4 * 1 + 5 < 9 from h) (by omega), ?_, fair_split.voter 0 1 came_one, not_said (v := 0) came_one,
    pick_high le_rfl, ?_⟩
  · exact Set.ext fun _ => ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
  · exact ⟨⟨Or.inr (by change 4 * 1 < 4 * 1 + 3; omega), fun _ => ⟨came_one, by change 4 * 1 + 2 ≤ 4 * 1 + 3; omega⟩⟩, by simp⟩
  · have := confirms second_fair 0 h0 2
    rwa [show second.pick 2 = ⟨1, .missed⟩ from pick_high le_rfl] at this

/-! ## A late block -/

@[expose] def pick₁ (s : Nat) : Pl := if s = 0 then top 0 else ⟨0, .missed⟩
/-- The block on which the members of slot `s` vote. -/
@[expose] def seen (s : Nat) : Nat := if s = 1 then 1 else 0
/-- **A late block in slot 1.** Block 1 comes 2 delays after the start of slot 1, when all have voted
to go on without it. No other block ever comes. -/
@[expose] def late : Plan where
  pick := pick₁
  hd _ := ⟨0, .missed⟩
  has t := {X | X.block = 0 ∧ X.payload ≠ .paid ∨ X.block = 1 ∧ X.payload ≠ .paid ∧ 6 ≤ t}
  received _ := ∅
  leaders _ := ∅
  mail := ⟨fun _ s d => {x | 3 ≤ d ∧ x.1 ∈ half ∧ x.2 = (seen s, false)}, fun _ _ => True⟩

theorem pick_later {s} (h : 1 ≤ s) : pick₁ s = ⟨0, .missed⟩ := ite_eq_right (by omega)

theorem late_pick (s) : late.pick (s + 1) = ⟨0, .missed⟩ := pick_later (s := s + 1) (by omega)

theorem late_fair : late.Fair where
  keeps h _ hx := ⟨hx.1.trans h, hx.2⟩
  mono h _ h1 := h1.imp_right fun h2 => ⟨h2.1, h2.2.1, h2.2.2.trans h⟩
  below := by
    rintro t b h a hab
    have hb := block_le hab
    have h0 : a.payload ≠ .paid := fun h1 => by
      have hH : b ∈ Has (max t 6) := ⟨by rcases h with h | h <;> omega, fun h2 => (h.elim (fun h => h.2 h2) fun h => h.2.1 h2).elim⟩
      have := ((has_below b hH a hab).2 h1).1
      have h2 : a.block = 1 := by unfold Came at this; rcases h with h | h <;> omega
      have h3 : a.block = b.block := by rcases h with h | h <;> omega
      rcases same_block hab h3 with h4 | rfl
      · rw [h1] at h4; cases h4
      · exact h.elim (fun h => h.2 h1) fun h => h.2.1 h1
    rcases h with h | h
    · exact Or.inl ⟨by omega, h0⟩
    · rcases Nat.eq_zero_or_pos a.block with h1 | h1
      · exact Or.inl ⟨h1, h0⟩
      · exact Or.inr ⟨by omega, h0, h.2.2⟩
  sub {t X} h := ⟨by rcases h with h | h <;> omega, fun h1 => (h.elim (fun h => h.2 h1) fun h => h.2.1 h1).elim⟩
  missed h := h.imp (fun h => ⟨h.1, by simp⟩) fun h => ⟨h.1, by simp, h.2.2⟩
  genesis _ := Or.inl ⟨rfl, by decide⟩
  start := rfl
  has_hd _ := Or.inl ⟨rfl, by change Payload.missed ≠ _; decide⟩
  side _ := rfl
  settled s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · refine Or.inr ⟨rfl, rfl, fun v S _ ⟨h, _⟩ => ?_⟩
      have h1 : ready late.run late.mail v 0 S.time 0 := h rfl
      have np : ∀ t, (⟨0, .paid⟩ : Pl) ∉ late.has t := fun t h => h.elim (fun h => h.2 rfl) fun h => h.2.1 rfl
      unfold ready at h1
      split at h1
      · rcases h1.1 with ⟨-, Q, h2, -⟩ | h2
        · exact absurd (h2 ▸ rfl : Q ∈ late.run.received (0 + 1) v) id
        · exact np _ h2
      · exact np _ h1.1
    · exact Or.inl (pick_later hs).symm
  fits s := by
    change (pick₁ s).Fits id s
    unfold pick₁
    split
    · exact ⟨Nat.zero_le _, fun _ => rfl⟩
    · exact ⟨Nat.zero_le _, fun h => absurd (show 0 = s from h) (by omega)⟩
  next s := Or.inr ⟨fun _ h => h.elim, pick_later (s := s + 1) (by omega)⟩
  offer _ _ h := h.elim
  leads _ _ h := h.elim

@[expose] def lateMembers : Members N4 Nat where
  honest _ := half
  others _ := ∅
  tells s _ := (seen s, false)

theorem late_reports : Reports id id (lim record late.K) late.run late.mail (memberLocks 2 2 com (lim record late.K) late.G.ballot late.run) lateMembers where
  awake _ _ h := ⟨h, h⟩
  votes s v _ := by
    refine ⟨if s = 0 then top 1 else ⟨0, .missed⟩, ?_, ?_, ?_⟩
    · refine Plan.finds late_fair fun X h => ?_
      set g := entering id (s + 1) (settling id id (s + 1) (Weighs id id late.run late.mail v (s + 1) (full (late.votes (s + 1)) (4 * (s + 1) + 2))) (lim record late.K v (4 * (s + 1) + 2)).cross (lim record late.K v (4 * (s + 1) + 2)).stop (s + 1) (full (late.votes (s + 1)) (4 * (s + 1) + 2))) with hG
      have hg : g.cross ⊆ late.has (4 * (s + 1) + 2) := fun _ h => cross_in late_fair h
      have here : (⟨0, .missed⟩ : Pl) ∈ g.stop := (stop_eq (p := late) v (4 * (s + 1) + 2)).ge (Or.inl ⟨rfl, by decide⟩)
      rw [show late.pick (s + 1) = ⟨0, .missed⟩ from late_pick s] at h
      -- the only place above is block 1
      have only : ∀ D ∈ g.children ⟨0, .missed⟩, D = top 1 := fun D ⟨h1, h2, _⟩ => by
        have hp : D.payload = .open := by
          by_contra h3; have := (is_open (from_open h1 h3)).2; cases this
        rcases hg h2 with h3 | h3
        · exact absurd (block_le h1.1.le) (by
            have : D = ⟨0, .open⟩ := Place.ext h3.1 hp
            subst this; exact fun _ => absurd h1.1 (open_le.2 le_rfl : (top 0 : Pl) ≤ ⟨0, .missed⟩).not_gt)
        · exact Place.ext h3.1 hp
      have no : ∀ D : Pl, ¬ D ≤ ⟨0, .missed⟩ → ¬ (plain id (lim record late.K v (4 * (s + 1) + 2)).cross (lim record late.K v (4 * (s + 1) + 2)).stop (s + 1) (full (late.votes (s + 1)) (4 * (s + 1) + 2))).counts D := fun D hD =>
        not_counts rfl rfl (by rwa [late_pick])
      split
      · subst_vars
        have there : top 1 ∈ late.has (4 * (0 + 1) + 2) := Or.inr ⟨rfl, by decide, by omega⟩
        have stop1 : top 1 ∈ g.stop := (stop_eq (p := late) v (4 * (0 + 1) + 2)).ge there
        refine ⟨h.tail ⟨⟨?_, ⟨bot_le, _, stop1, le_rfl⟩, fun _ => Or.inr ⟨rfl, rfl⟩⟩, fun D hD hne => absurd (only D hD) hne⟩, ?_⟩
        · refine ⟨side_top 0, fun D h1 h2 => ?_⟩
          have a := block_le h1.le
          have b := block_le h2.le
          change 0 ≤ D.block at a
          change D.block ≤ 1 at b
          rcases Nat.eq_zero_or_pos D.block with e | e
          · exact (same_block h1.le e.symm).elim (fun h => by cases h) fun h => h1.ne h
          · rcases same_block h2.le (show D.block = 1 by omega) with h3 | h3
            · exact h2.ne (Place.ext (show D.block = 1 by omega) h3)
            · exact h2.ne h3
        · refine Set.eq_empty_iff_forall_notMem.2 fun D ⟨h1, h2, h3⟩ => ?_
          have hb : D.block ≤ 1 := by rcases hg h2 with h | h <;> omega
          have h4 := block_le h1.1.le
          change 1 ≤ D.block at h4
          have e : D.block = 1 := by omega
          have hp : D.payload ≠ .open := fun h => h1.1.ne (Place.ext e.symm h.symm)
          exact (h3 stop1).elim (fun h => absurd ((side_counts hp).1 h) (by change ¬ D.block < 0 + 1; omega)) fun h => hp h.2
      · refine ⟨h, Set.eq_empty_iff_forall_notMem.2 fun D hD => ?_⟩
        obtain rfl := only D hD
        rcases hD.2.2 here with h1 | h1
        · exact no _ (side_top 0).not_ge ((open_counts rfl).1 h1)
        · exact absurd (show 1 = s + 1 from h1.1) (by omega)
    · by_cases hs : s = 0
      · subst hs; rfl
      · simp [hs, lateMembers, seen]
    · refine ⟨fun h => (by cases h), fun h => (h.elim (fun h => h.2 rfl) fun h => h.2.1 rfl).elim⟩
  genuine _ _ _ _ _ h := ⟨Or.inl h.2.1, fun _ => h.2.2⟩

theorem lateSeen : LateSeen := by
  have h0 : (0 : N4) ∈ half := fair_split.zero
  refine ⟨N4, Nat, inferInstance, inferInstance, inferInstance, onP, com, id, id, late.run, late.mail, record, fun _ => none, late.K, half, lateMembers, runs late_fair, late_reports, good late_fair,
    1, 1, rfl, ⟨0, h0⟩, fun v _ => ⟨fun h => ?_, side_top 0⟩, ⟨0, h0⟩, fun _ _ => rfl⟩
  rcases h with h | h
  · exact absurd h.1 (by decide)
  · exact absurd h.2.2 (by omega)

end Consensus.Layers.TodayEpbs.Alike
end
