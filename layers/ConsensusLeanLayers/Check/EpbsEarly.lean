module
public import ConsensusLeanLayers.Check.EpbsQuick
public import ConsensusLeanLayers.Check.EpbsRun

public section

/-! # A run of today's ePBS in which users see a payload early

Not part of the design and not measured. The run is that of `Check/EpbsRun` in which all four nodes
are honest: block `s` is proposed in slot `s`, and all vote for it. From slot 1 on each node
confirms this block 2 delays into the slot. Block 2 is on the payload of block 1. So this payload is
confirmed early in slot 2, and no count did it before. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayEpbsQuick.Turns
open Chain Epbs Finality Framed Run Relation TodayEpbs TodayEpbs.Turns Optimistic

abbrev all : Set N4 := Set.univ
noncomputable abbrev run : Run N4 Pl := TodayEpbs.Turns.run all
abbrev voted (s : Nat) : Votes N4 Pl := TodayEpbs.Turns.votes all s
/-- What a node writes 2 delays into slot `s`. -/
@[expose] def write (v : N4) (s : Nat) : Write N4 Pl := ⟨top s, full (voted s) (4 * s + 2), TodayEpbs.lim record K v (4 * s + 2)⟩
@[expose] def quick : Quick N4 Pl := fun v s d => if d = 2 ∧ s ≠ 0 then [write v s] else []
noncomputable abbrev G : Parts N4 Pl := lev id id 2 2 com record K run said quick

theorem quick_early (v s) : quick v s 1 = [] := ite_eq_right (by omega)
theorem quick_mem {v s w} (h : w ∈ quick.all v s) : s ≠ 0 ∧ w ∈ quick v s 2 ∧ w = write v s := by
  unfold Quick.all at h
  rw [quick_early, List.nil_append] at h
  by_cases hs : s = 0
  · rw [show quick v s 2 = [] from ite_eq_right (by omega)] at h; cases h
  · have h' := h
    rw [show quick v s 2 = [write v s] from ite_eq_left ⟨rfl, hs⟩] at h'
    exact ⟨hs, h, List.mem_singleton.1 h'⟩
theorem quick_there (v) {s} (h : s ≠ 0) : write v s ∈ quick.all v s := List.mem_append_right _ (by rw [show quick v s 2 = [write v s] from ite_eq_left ⟨rfl, h⟩]; exact List.mem_singleton_self _)

/-! ## Locks -/

theorem result_eq (v s) : run.result v s = some (top s) := by
  classical
  exact ite_eq_left (Set.mem_univ v)
theorem fixed_low {j X} (h : Fixed quick run j X) : X ≤ top j := by
  rcases h with ⟨v, R, hR, h⟩ | ⟨v, w, hw, h⟩
  · rw [result_eq] at hR; exact h.trans (Option.some.inj hR).ge
  · obtain ⟨-, -, rfl⟩ := quick_mem hw; exact h
theorem holds_low {v s X} (h : X ∈ (wid id id 2 2 com record K run said quick).holds run v s) : X ≤ top s := by
  rcases way_holds_fixed (way := way id id record K run said) (Φ := TodayEpbs.lim record K) (dom := TodayEpbs.domain run) h with ⟨j, hj, h⟩ | h | ⟨h, -⟩
  · exact (fixed_low h).trans (top_mono hj.le)
  · exact fixed_low (Or.inr h)
  · exact absurd (Set.ncard_pos (Set.toFinite _)|>.2 (Set.univ_nonempty (α := N4))) (not_lt.2 (h.trans (le_of_eq (by rw [show run.others (s + 1) = ∅ from rfl, Set.ncard_empty]))))
theorem binds_low (v s S) : ∀ X ∈ G.binds run v s S, X ≤ top s := by
  intro X hX
  rcases way_binds_from (way := way id id record K run said) (Φ := TodayEpbs.lim record K) (dom := TodayEpbs.domain run) hX with ⟨Y, hY, h⟩ | ⟨-, w, hw, -⟩
  · exact h.trans (holds_low hY)
  · rw [quick_early] at hw; cases hw

/-! ## The run follows the rules -/

theorem side_cover (s) : side s ⋖ top (s + 1) := by
  refine ⟨side_top s, fun Z h1 h2 => ?_⟩
  rcases Nat.lt_or_ge s Z.block with h | h
  · have e : Z.block = s + 1 := le_antisymm (block_le h2.le) h
    exact (same_block h2.le e).elim (fun h3 => h2.ne (Place.ext e h3)) fun h3 => h2.ne h3
  · have e : (side s).block = Z.block := le_antisymm (block_le h1.le) h
    exact (same_block h1.le e).elim (side_payload s) fun h3 => h1.ne h3

theorem backed {s} {C : Pl} (h : ThreeQuarters (ncards N4) com s (full (voted s) (4 * s + 2)) C) : C ≤ top s := by
  by_contra hn
  have e : backers (full (voted s) (4 * s + 2)) C = ∅ := Set.eq_empty_of_forall_notMem fun v ⟨X, hX, hC⟩ => hn (hC.trans hX.2.le)
  unfold ThreeQuarters ncards at h
  rw [e, Set.empty_inter, Set.ncard_empty, card4] at h
  omega
theorem backed_top (s) : ThreeQuarters (ncards N4) com s (full (voted s) (4 * s + 2)) (top s) := by
  have e : backers (full (voted s) (4 * s + 2)) (top s) = Set.univ := Set.eq_univ_of_forall fun v => ⟨top s, ⟨Set.mem_univ v, rfl⟩, le_rfl⟩
  unfold ThreeQuarters
  rw [e, Set.univ_inter]
  change 3 * (Set.univ : Set N4).ncard ≤ 4 * (Set.univ : Set N4).ncard
  omega

theorem rule : quick.Rule (Today.locks (ncards N4) com 2 2) (TodayEpbs.lim record K) (fresh 2 2) (ncards N4) com (votes id id (TodayEpbs.lim record K) run said) run where
  members _ := Set.subset_univ _
  direct s v Q hQ := by
    obtain ⟨-, rfl⟩ := hQ
    exact side_cover (s - 1)
  start v d := ite_eq_right (by omega)
  genuine v s w hw := by
    obtain ⟨-, -, rfl⟩ := quick_mem hw
    exact ⟨le_rfl, fun x X hX => ⟨Or.inl hX.1, fun _ => hX.2⟩⟩
  own v s d _ w hw := by
    unfold quick at hw
    split at hw
    · obtain rfl := List.mem_singleton.1 hw; exact le_rfl
    · cases hw
  may v s := by
    intro S
    refine ⟨by rw [quick_early]; trivial, ?_⟩
    rw [show quick v (s + 1) 2 = [write v (s + 1)] from ite_eq_left ⟨rfl, by omega⟩]
    refine ⟨⟨bot_le, backed_top (s + 1), fun M hM => Or.inr ?_⟩, trivial⟩
    have held : ∀ {L : Lock Pl}, L ∈ S.older ∨ L ∈ S.recent → L.block ≤ top (s + 1) := fun hL =>
      (holds_low (v := v) (s := s) (way_stock_holds (way := way id id record K run said) (Φ := TodayEpbs.lim record K) (dom := TodayEpbs.domain run) hL)).trans (top_mono (Nat.le_succ s))
    rcases hM with (hM | hM) | hM <;> obtain ⟨N, hN, h1, -⟩ := store_from hM
    · obtain ⟨N', h2, h3, -⟩ := after_older N hN; exact (h1.trans h3).trans (held (Or.inl h2))
    · obtain ⟨N', h2, h3, -⟩ := after_recent N hN; exact (h1.trans h3).trans (held (Or.inr h2))
    · obtain ⟨w, hw, -⟩ := after_new (stock_new v s) N hN
      rw [quick_early] at hw; cases hw
  must v s _ _ C _ hC _ _ := by
    rw [TodayEpbs.Turns.look_eq v (s + 1) 2 _ (by omega)] at hC
    exact ⟨write v (s + 1), quick_there v (by omega), backed hC⟩
  order s := ⟨fun _ => 0, fun v _ w hw => by rw [quick_early] at hw; cases hw⟩

theorem runs : Runs 2 2 com id id run said record (fun _ => none) K all quick where
  chain := runs_any fair binds_low
  quick := rule
  timed := {
    moments := fun v s d _ w hw => by
      obtain ⟨rfl, hs⟩ : d = 2 ∧ s ≠ 0 := by
        by_contra h; rw [show quick v s d = [] from ite_eq_right h] at hw; cases hw
      rw [show quick v s 2 = [write v s] from ite_eq_left ⟨rfl, hs⟩] at hw
      obtain rfl := List.mem_singleton.1 hw
      refine ⟨K v (4 * s + 2), ⟨⟨has_mono (by omega), le_rfl⟩, has_below, ⟨le_rfl, le_rfl⟩, Or.inl rfl, fun _ h => by cases h⟩, rfl, Set.ext fun x => ⟨fun h => ⟨h, ?_, bot_le⟩, fun h => h.1⟩⟩
      rw [show x.2 = top s from h.2]
      exact has_top (by omega)
    first := fun _ _ _ _ _ _ _ _ _ h => h.elim
    finalizes := fun _ _ _ _ _ _ _ _ h => h.elim }
  fits v s w hw x X hX _ := by
    obtain ⟨-, -, rfl⟩ := quick_mem hw
    rw [show X = top s from hX.2]
    exact ⟨le_rfl, by simp⟩

theorem paidEarly : PaidEarly := by
  have paid : side 1 = ⟨1, .paid⟩ := Place.ext rfl ((side_paid 1).2 (by decide))
  refine ⟨N4, Nat, inferInstance, inferInstance, inferInstance, onP, com, id, id, run, said, record, fun _ => none, K, all, quick, runs, fun s _ => ?_, fun s => ⟨good fair s, fun v w hw u _ => ?_⟩, 1, 1, rfl, fun v => ⟨⟨write v 2, quick_there v (by omega), ?_⟩, fun i hi h => ?_⟩⟩
  · change 2 * (∅ : Set N4).ncard < (Set.univ : Set N4).ncard
    rw [Set.ncard_empty, card4]; omega
  · obtain ⟨-, -, rfl⟩ := quick_mem hw
    exact ⟨backed_of le_rfl, fun x hx _ => by rw [show x.2 = top s from hx.2]; exact has_top (by omega)⟩
  · exact paid ▸ (side_top 1).le
  · obtain ⟨⟨R, hR | ⟨hR, -⟩, h1⟩, -⟩ := h
    · rw [result_eq] at hR
      have h2 : side 1 ≤ top 1 := paid ▸ h1.trans ((Option.some.inj hR).ge.trans (top_mono hi))
      exact side_payload 1 ((same_block h2 rfl).elim id fun h => (is_open h).2)
    · rw [result_eq] at hR; cases hR

end Consensus.Layers.TodayEpbsQuick.Turns
end
