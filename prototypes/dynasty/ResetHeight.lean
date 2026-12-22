import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Lemmas.Model.Laws

/-! # The ePBS reset height for proofs that use a signer honest when it signed

The old height reads only the nodes honest at the reset cut. A node compromised shortly before that
cut may have held, and signed at, a greater height. The new height counts what every node held by
the cut while it was honest. -/

namespace Consensus.EpbsGoldilocks.ResetHeightNew

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  (r : (epbsSystem ep V).Run)

/-- The greatest `h_max` that a node had by the reset cut while it was honest (`t` is a time at which
it was honest). A node compromised by the reset cut counts with what it held before. -/
noncomputable def resetHeight (g : Time) := sSup {h | ∃ y i t, i ≤ r.2.events.length ∧ 0 ≤ t ∧
  t ≤ resetCut r g ∧ (∀ k < i, evtTime r k ≤ t) ∧ r.2.point.HonestAt y t ∧
  (Reads.atCut r y i).node.fg.hmax = h}

variable {r}

/-- The new height bounds every honest observation by the reset cut, on every run. -/
theorem hmax_le {g t : Time} {y : V} {i : Nat} (hi : i ≤ r.2.events.length) (h0 : 0 ≤ t)
    (ht : t ≤ resetCut r g) (hk : ∀ k < i, evtTime r k ≤ t) (hy : r.2.point.HonestAt y t) :
    (Reads.atCut r y i).node.fg.hmax ≤ resetHeight r g := by
  refine le_csSup ?_ ⟨y, i, t, hi, h0, ht, hk, hy, rfl⟩
  refine (((Set.finite_univ (α := V)).prod (Set.finite_Iic r.2.events.length)).image
    fun p => (Reads.atCut r p.1 p.2).node.fg.hmax).bddAbove.mono ?_
  rintro _ ⟨y, i, _, hi, -, -, -, -, rfl⟩
  exact ⟨(y, i), ⟨Set.mem_univ _, hi⟩, rfl⟩

/-- The new height is at least the old one. -/
theorem old_le (hv : (epbsSystem ep V).Valid r) {g : Time} (h0 : 0 ≤ resetCut r g)
    (hH : ∃ y, r.2.point.HonestAt y (resetCut r g)) :
    EpbsGoldilocks.resetHeight r g ≤ resetHeight r g := by
  have hle : ((epbsSystem ep V).trace r).endCut (resetCut r g) ≤ r.2.events.length :=
    Nat.findGreatest_le _
  refine csSup_le (hH.elim fun y hy => ⟨_, y, hy, rfl⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine hmax_le hle h0 le_rfl (fun k hk => ?_) hy
  have ht : ((epbsSystem ep V).trace r).cutTime
      (((epbsSystem ep V).trace r).endCut (resetCut r g)) ≤ resetCut r g :=
    Nat.findGreatest_spec (P := fun k => ((epbsSystem ep V).trace r).cutTime k ≤ resetCut r g)
      (Nat.zero_le _) h0
  exact (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    (k + 1) _ (by omega) hle).trans ht

end Consensus.EpbsGoldilocks.ResetHeightNew
