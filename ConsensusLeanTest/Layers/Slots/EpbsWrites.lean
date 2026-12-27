module
public import ConsensusLeanTest.Layers.Slots.EpbsRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The early confirmations of a run of today's ePBS engine

What `EpbsRun.quick` lists: the checks that found a block (`mem_quick`), and where in an event a
check is (`mem_checks`). A check finds something only for a node that takes part, from slot 1 on and
until 2 delays into the slot (`finds_some`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Chain Epbs Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {r : (epbsSystem ep V).Run}

/-- **A check** is made with a message or a block that the node takes, or with its own vote. -/
theorem mem_checks {v : V} {k : Nat} {m : Moment r} : m ∈ checks r v k ↔ ∃ j e ℓ, (eventLog r v k)[j]? = some e ∧ e.cut = .ac ℓ ∧
    (((∃ x, ℓ.call = .message x) ∨ ∃ B, ℓ.call = .block B) ∧ m = { before r v k j with ac := taking e.acPre (evtTime r k) ℓ.call } ∨
      ∃ x ∈ ℓ.emits, ∃ y, x.msg = .head y ∧ m = { before r v k j with ac := AC.receive (params r) x.readPoint (evtTime r k) (.head y) }) := by
  unfold checks
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨j, hj, hm⟩
    rw [List.getElem?_eq_getElem hj] at hm
    dsimp only at hm
    split at hm
    · rename_i ℓ hℓ
      refine ⟨j, _, ℓ, List.getElem?_eq_getElem hj, hℓ, ?_⟩
      rcases List.mem_append.1 hm with hm | hm
      · left
        split at hm
        · rename_i x hx
          rw [List.mem_singleton] at hm
          exact ⟨.inl ⟨x, hx⟩, hm⟩
        · rename_i B hx
          rw [List.mem_singleton] at hm
          exact ⟨.inr ⟨B, hx⟩, hm⟩
        · cases hm
      · right
        obtain ⟨x, hx, hm⟩ := List.mem_filterMap.1 hm
        split at hm
        · rename_i y hy
          cases hm
          exact ⟨x, hx, y, hy, by rw [hy]⟩
        · cases hm
    · cases hm
  · rintro ⟨j, e, ℓ, he, hℓ, h⟩
    refine ⟨j, (List.getElem?_eq_some_iff.1 he).1, ?_⟩
    rw [he]
    dsimp only
    rw [hℓ]
    dsimp only
    refine List.mem_append.2 ?_
    rcases h with ⟨⟨x, hx⟩ | ⟨B, hx⟩, rfl⟩ | ⟨x, hx, y, hy, rfl⟩
    · left; rw [hx]; exact List.mem_singleton.2 rfl
    · left; rw [hx]; exact List.mem_singleton.2 rfl
    · right
      refine List.mem_filterMap.2 ⟨x, hx, ?_⟩
      rw [hy]

/-- **When a check finds something**: the node takes part, and it is before 2 delays into a slot from 1 on. -/
theorem finds_some {t : Time} {m : Moment r} {x : Node} (h : finds t m = some x) :
    AC.joined (params r) m.ac t ∧ 0 < (params r).slot t ∧ t < (params r).ts ((params r).slot t) + 2 * (params r).Δ := by
  classical
  unfold finds Confirmation.optimisticSelect at h
  dsimp only at h
  split_ifs at h with hg
  exact hg

variable [Ordered r]

/-- **What `quick` lists.** -/
theorem mem_quick {v : V} {s d : Nat} {w : Write V (Spot r)} : w ∈ quick r v s d ↔ ∃ k < r.2.events.length, (params r).slot (evtTime r k) = s ∧
    ∃ m ∈ checks r v k, (d = 1 ∧ m.ac.voted ≠ (s : Int) ∨ d = 2 ∧ m.ac.voted = (s : Int)) ∧ ∃ x, finds (evtTime r k) m = some x ∧ w = write m s d x := by
  unfold quick
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_filterMap, decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨hk, hs⟩, m, hm, hw⟩
    split_ifs at hw with hd
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact ⟨k, hk, hs, m, hm, hd, x, hx, rfl⟩
  · rintro ⟨k, hk, hs, m, hm, hd, x, hx, rfl⟩
    refine ⟨k, ⟨hk, hs⟩, m, hm, ?_⟩
    rw [ite_eq_left hd, hx]
    rfl

/-- The same for all early confirmations of a slot. -/
theorem mem_all {v : V} {s : Nat} {w : Write V (Spot r)} (h : w ∈ (quick r).all v s) : ∃ d, (d = 1 ∨ d = 2) ∧ w ∈ quick r v s d :=
  (List.mem_append.1 h).elim (fun h => ⟨1, .inl rfl, h⟩) fun h => ⟨2, .inr rfl, h⟩

/-- **There are none in slot 0.** -/
theorem quick_start (v : V) (d : Nat) : quick r v 0 d = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun w hw => ?_
  obtain ⟨k, -, hs, m, -, -, x, hx, -⟩ := mem_quick.1 hw
  have := (finds_some hx).2.1
  omega

/-- The votes that support something are among all. -/
theorem quick_sub {v : V} {s : Nat} {w : Write V (Spot r)} (h : w ∈ (quick r).all v s) : w.votes.resolved ⊆ w.votes.all := by
  obtain ⟨d, -, h⟩ := mem_all h
  obtain ⟨k, -, -, m, -, -, x, -, rfl⟩ := mem_quick.1 h
  exact fun _ hy => hy.1

end Consensus.Layers.Slots.EpbsRun
end
