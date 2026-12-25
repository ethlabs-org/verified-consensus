module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Growing.Run
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Settle

public section

/-! # The snapshot height `H_z` as a maximum

`HZ` is an `sSup` of naturals, which is `0` for an unbounded set. A run has finitely many calls by
`c_z`, so finitely many states are held by then: the set is bounded (`bddAbove_HZ_of_run`; from a
cut after `c_z`, `bddAbove_HZ`), so `HZ` bounds every one of its members (`hmax_le_HZ`) and
one of them attains it (`exists_HZ_holder`). What an honest node
holds or signs above `H_z` is therefore after `c_z` (`cutZ_lt_of_hmax`, `cutZ_lt_of_signAt`). -/

namespace Consensus.Goldilocks.Healing.Growing

variable {P : Params} {A : NodeAC P} {tr : RunTrace A} {H : Time → Set (Fin P.n)} {g : Time}

/-- `c_z` is not negative. -/
theorem cutZ_nonneg (P : Params) (g : Time) : 0 ≤ cutZ P g := by
  have := P.slotTime_strictMono.monotone (Nat.zero_le (P.slotOf (AC.gbar g) + 3))
  rwa [P.slotTime_zero] at this

/-- The heights that `HZ` ranges over are bounded, once some cut is after `c_z`. -/
theorem bddAbove_HZ {jZ : Nat} (hZ : FirstCutAfter tr jZ (cutZ P g)) :
    BddAbove {h | ∃ y j t, 0 ≤ t ∧ t ≤ cutZ P g ∧ (∀ k < j, tr.time k ≤ t) ∧ y ∈ H t ∧
      (tr.state y j).fg.hmax = h} := by
  refine (((Set.finite_univ (α := Fin P.n)).prod (Set.finite_Iic jZ)).image
    fun p => (tr.state p.1 p.2).fg.hmax).bddAbove.mono ?_
  rintro _ ⟨y, j, t, -, htZ, hj, -, rfl⟩
  refine ⟨(y, j), ⟨Set.mem_univ _, Set.mem_Iic.2 ?_⟩, rfl⟩
  by_contra hlt
  exact absurd ((hj jZ (not_le.1 hlt)).trans htZ) (not_le.2 hZ.2)

/-- **`H_z` bounds `Σ.h_max` of every node honest by `c_z`**, while it was honest. -/
theorem hmax_le_HZ {jZ : Nat} (hZ : FirstCutAfter tr jZ (cutZ P g)) {y : Fin P.n} {j : Nat}
    {t : Time} (ht : 0 ≤ t) (htZ : t ≤ cutZ P g) (hj : ∀ k < j, tr.time k ≤ t) (hy : y ∈ H t) :
    (tr.state y j).fg.hmax ≤ HZ tr H g :=
  le_csSup (bddAbove_HZ hZ) ⟨y, j, t, ht, htZ, hj, hy, rfl⟩

/-- `hmax_le_HZ` after all events at `c_z`. -/
theorem hmax_le_HZ_at_snapshot {jZ : Nat} (hZ : FirstCutAfter tr jZ (cutZ P g)) {y : Fin P.n}
    (hy : y ∈ H (cutZ P g)) : (tr.state y jZ).fg.hmax ≤ HZ tr H g :=
  hmax_le_HZ hZ (cutZ_nonneg P g) le_rfl hZ.1 hy

/-- `H_z` is attained by a node that was honest at that time. -/
theorem exists_HZ_holder (hH : (H (cutZ P g)).Nonempty) {jZ : Nat}
    (hZ : FirstCutAfter tr jZ (cutZ P g)) :
    ∃ y j t, 0 ≤ t ∧ t ≤ cutZ P g ∧ (∀ k < j, tr.time k ≤ t) ∧ y ∈ H t ∧
      (tr.state y j).fg.hmax = HZ tr H g :=
  Nat.sSup_mem (hH.elim fun y hy => ⟨(tr.state y jZ).fg.hmax, y, jZ, _, cutZ_nonneg P g, le_rfl,
    hZ.1, hy, rfl⟩ : Set.Nonempty {h | ∃ y j t, 0 ≤ t ∧ t ≤ cutZ P g ∧ (∀ k < j, tr.time k ≤ t) ∧
      y ∈ H t ∧ (tr.state y j).fg.hmax = h})
    (bddAbove_HZ hZ)

/-- An honest node whose `Σ.h_max` is above `H_z` is read after `c_z`. -/
theorem cutZ_lt_of_hmax {jZ : Nat} (hZ : FirstCutAfter tr jZ (cutZ P g)) {y : Fin P.n} {j : Nat}
    {t : Time} (ht : 0 ≤ t) (hj : ∀ k < j, tr.time k ≤ t) (hy : y ∈ H t)
    (hh : HZ tr H g + 1 ≤ (tr.state y j).fg.hmax) : cutZ P g < t :=
  lt_of_not_ge fun htZ => absurd (hmax_le_HZ hZ ht htZ hj hy) (by omega)

/-- The heights that `HZ` ranges over are bounded on a run: after its last call by `c_z` a node
keeps its state. -/
theorem bddAbove_HZ_of_run {proposer : Nat → Fin P.n} {dg : Digest (List (FG.Att P.n)) A.Payload}
    {sg : A.Msg → Fin P.n} {ini : Fin P.n → A.State}
    (hrun : Consensus.Goldilocks.Growing.LocalRun proposer dg H sg tr ini) :
    BddAbove {h | ∃ y j t, 0 ≤ t ∧ t ≤ cutZ P g ∧ (∀ k < j, tr.time k ≤ t) ∧ y ∈ H t ∧
      (tr.state y j).fg.hmax = h} := by
  obtain ⟨N, hN⟩ := (hrun.finite (cutZ P g)).bddAbove
  refine (((Set.finite_univ (α := Fin P.n)).prod (Set.finite_Iic (N + 1))).image
    fun p => (tr.state p.1 p.2).fg.hmax).bddAbove.mono ?_
  rintro _ ⟨y, j, t, -, htZ, hj, -, rfl⟩
  refine ⟨(y, min j (N + 1)), ⟨Set.mem_univ _, Set.mem_Iic.2 (min_le_right _ _)⟩, ?_⟩
  have he : tr.state y j = tr.state y (min j (N + 1)) := state_eq_of_noCall (min_le_left _ _) ?_
  · exact congrArg (·.fg.hmax) he.symm
  rintro k hk hkj ⟨c, hc⟩
  have : k ≤ N := hN ⟨by simp [hc.2], (hj k hkj).trans htZ⟩
  omega

/-- **A row above `H_z` that its signer signed while honest is signed after `c_z`**: the signer
holds an entry of the row's height at the signing. -/
theorem cutZ_lt_of_signAt {proposer : Nat → Fin P.n} {dg : Digest (List (FG.Att P.n)) A.Payload}
    {sg : A.Msg → Fin P.n} {ini : Fin P.n → A.State}
    (hrun : Consensus.Goldilocks.Growing.LocalRun proposer dg H sg tr ini) {v : Fin P.n}
    {d : Nat} {att : FG.Att P.n} (hv : v ∈ H (tr.time d)) (hs : tr.SignAt v d att)
    (hh : HZ tr H g + 1 ≤ att.h) : cutZ P g < tr.time d := by
  have hle : ∀ k < d, tr.time k ≤ tr.time d := fun k hk => hrun.time_mono hk.le
  obtain ⟨E, hE, -, hEh⟩ := hrun.signAt_entry hv hs
  have hmax := (Store.cache_invariants _ _ _ _
    (hrun.reachable_at (hrun.time_nonneg d) hle hv)).2.2.2.2.1 E hE
  refine lt_of_not_ge fun hdZ => ?_
  have := le_csSup (bddAbove_HZ_of_run hrun (g := g))
    ⟨v, d, _, hrun.time_nonneg d, hdZ, hle, hv, rfl⟩
  change (tr.state v d).fg.hmax ≤ HZ tr H g at this
  omega

end Consensus.Goldilocks.Healing.Growing

end
