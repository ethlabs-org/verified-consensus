import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Lemmas.Model.Laws

/-! # The ePBS reset height for proofs that use a signer honest when it signed

The old height reads only the nodes honest at the reset cut. A node compromised shortly before that
cut may have held, and signed at, a greater height. The new height counts what every node held by
the cut while it was honest. The proofs are in `Lemmas/Healing/Reset/Shares` on the branch
`work/epbs-reset-height`; this file compares the definitions. -/

namespace Consensus.EpbsGoldilocks.ResetHeightNew

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  (r : (epbsSystem ep V).Run)

/-- The greatest `h_max` that a node had at the end of a time `t`, by the reset cut, at which it was
honest. A node compromised by the reset cut counts with what it held before. -/
noncomputable def resetHeight (g : Time) := sSup {h | ∃ y t, 0 ≤ t ∧ t ≤ resetCut r g ∧
  r.2.point.HonestAt y t ∧
  (Reads.atCut r y (((epbsSystem ep V).trace r).endCut t)).node.fg.hmax = h}

variable {r}

private theorem bdd {g : Time} : BddAbove {h | ∃ y t, 0 ≤ t ∧ t ≤ resetCut r g ∧
    r.2.point.HonestAt y t ∧
    (Reads.atCut r y (((epbsSystem ep V).trace r).endCut t)).node.fg.hmax = h} := by
  refine (((Set.finite_univ (α := V)).prod (Set.finite_Iic r.2.events.length)).image
    fun p => (Reads.atCut r p.1 p.2).node.fg.hmax).bddAbove.mono ?_
  rintro _ ⟨y, t, -, -, -, rfl⟩
  exact ⟨(y, _), ⟨Set.mem_univ _, Nat.findGreatest_le _⟩, rfl⟩

/-- The new height is at least the old one. -/
theorem old_le {g : Time} (h0 : 0 ≤ resetCut r g)
    (hH : ∃ y, r.2.point.HonestAt y (resetCut r g)) :
    EpbsGoldilocks.resetHeight r g ≤ resetHeight r g := by
  refine csSup_le (hH.elim fun y hy => ⟨_, y, hy, rfl⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact le_csSup bdd ⟨y, _, h0, le_rfl, hy, rfl⟩

/-- **The two heights are equal when no node is compromised by the reset cut**, for a cached height
that never decreases (`hmono`, which every ePBS run has: `hmax_mono_atCut`). -/
theorem eq_old {g : Time} (h0 : 0 ≤ resetCut r g)
    (hH : ∃ y, r.2.point.HonestAt y (resetCut r g))
    (hsame : ∀ y t, 0 ≤ t → t ≤ resetCut r g → r.2.point.HonestAt y t →
      r.2.point.HonestAt y (resetCut r g))
    (hmono : ∀ y i j, i ≤ j → (Reads.atCut r y i).node.fg.hmax ≤ (Reads.atCut r y j).node.fg.hmax) :
    resetHeight r g = EpbsGoldilocks.resetHeight r g := by
  refine le_antisymm (csSup_le (hH.elim fun y hy => ⟨_, y, _, h0, le_rfl, hy, rfl⟩) ?_)
    (old_le h0 hH)
  rintro _ ⟨y, t, ht0, ht, hy, rfl⟩
  have hcut : ((epbsSystem ep V).trace r).endCut t ≤
      ((epbsSystem ep V).trace r).endCut (resetCut r g) :=
    Nat.findGreatest_mono_left (fun _ h => h.trans ht) _
  refine (hmono y _ _ hcut).trans (le_csSup ?_ ⟨y, hsame y t ht0 ht hy, rfl⟩)
  refine (Set.finite_range fun v : V => (Reads.atCut r v (((epbsSystem ep V).trace r).endCut
    (resetCut r g))).node.fg.hmax).bddAbove.mono ?_
  rintro _ ⟨v, _, rfl⟩
  exact ⟨v, rfl⟩

end Consensus.EpbsGoldilocks.ResetHeightNew
