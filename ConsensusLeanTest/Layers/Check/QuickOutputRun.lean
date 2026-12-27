module
public import ConsensusLeanTest.Layers.Check.QuickOutput
public import ConsensusLeanTest.Layers.Check.QuickRuns

public section

/-! # A run in which others show a block later

Not part of the design and not measured. It is the first run of `Check/QuickRuns`. Node 0 shows `b`
2 delays into slot 1. The count of slot 1 stops below `b` at all nodes, so node 3 does not show it 2
delays into slot 2. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Optimistic
open Chain Finality Framed

open Runs8 in
theorem othersLater : OthersLater := by
  have off : {v | Runs8.record.Offends v} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun v ⟨_, _, _, _, _, _, h1, _⟩ => h1
  have there := outputThere com rank (run false) Runs8.record _ K Set.univ (quick false) (runs false) (few false) (fun _ => Set.toFinite _) (by rw [off, Set.ncard_empty]; simp)
  choose head hh using there
  have G : Given 2 2 com rank (lim Runs8.record K) (run false).domain (quick false) (run false) := given (runs false) (few false)
  have N := notes (runs false).ruled G
  have D : Shown 2 2 com rank (lim Runs8.record K) (run false).domain (quick false) (run false) head 2 0 0 := shown_start G N fun v t _ => hh v t
  have good : ∀ i, ((quick false).outcome (P false) (run false)).good i := fun i => good' false (Or.inl rfl)
  have st : ∀ s, ((quick false).outcome (P false) (run false)).Settled 2 0 s := fun s => ⟨fun i _ _ => good i, Nat.zero_le s, Or.inl rfl⟩
  refine ⟨N8, Blk, inferInstance, inferInstance, inferInstance, 2, 2, com, rank, run false, Runs8.record, _, K, Set.univ, quick false, head, le_rfl, runs false, few false, fun v t _ => hh v t, good,
    0, 3, 6, 10, .b, by decide, ⟨(rfl : up 0 = true), fun _ => (rfl : up 0 = true)⟩, ⟨(rfl : up 3 = true), fun _ => (rfl : up 3 = true)⟩,
    D.atOnce (st 1) (Nat.zero_le _) ⟨early false, quick_there false, le_rfl⟩ le_rfl ⟨(rfl : up 0 = true), fun _ => (rfl : up 0 = true)⟩ (st _), fun h => ?_⟩
  -- node 3 has no such record
  have none' : ∀ s, ∀ w, w ∉ (quick false).all 3 s := fun s w hw => absurd (quick_all false hw).2.1 (by decide)
  have h1 : Blk.b ≤ orRoot ((run false).has 3 10) Blk.g (((quick false).display (run false) (P false) head).record 3 10) := h.1
  rcases orRoot_cases ((run false).has 3 10) Blk.g (((quick false).display (run false) (P false) head).record 3 10) with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h1
  swap
  · exact absurd h1 (by decide)
  have h1 : Blk.b ≤ (run false).record (P false) 3 2 ((quick false).renews (run false)) := h1
  rcases rec_from G N 3 2 with h2 | ⟨j, hj, ⟨⟨R, hR, h2⟩, -⟩⟩ | ⟨j, -, w, hw, -⟩
  · exact absurd (h1.trans h2.le) (by decide)
  · have key : ∀ q ≤ 1, res false q 3 = some .g := by decide +kernel
    have e : (run false).result 3 j = some .g := (show (run false).result 3 j = res false (min j 3) 3 from rfl).trans (key _ (by omega))
    rcases hR with hR | ⟨hR, -⟩
    · obtain rfl := Option.some.inj (e.symm.trans hR)
      exact absurd (h1.trans h2) (by decide)
    · rw [e] at hR; cases hR
  · exact none' j w hw

end Consensus.Layers.Optimistic
end
