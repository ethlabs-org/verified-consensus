module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.UnanimousNext
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.OldSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.UpdateSlot
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Compatibility with a unanimous proposal through its update deadline -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- Older origins lie below the proposal; only next-slot optimistic writes can be later. -/
theorem high_origin_compatible_before_update_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {u : Nat}
    {P B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ tr.HonestBlocksAt H) (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u)
    (hR : drainTime sp a ≤ sp.ts (u + 1 : Nat)) (hTb : sp.ts u + 6 * sp.Δ ≤ b)
    {x : Fin sp.n} {r m : Nat} (ho : HighOrigin tr H g x r m B)
    (ht : tr.time r ≤ sp.ts u + 6 * sp.Δ) : Compatible (tr.HonestBlocksAt H) B P := by
  have hub : sp.ts u + sp.Δ ≤ b := by linarith [sp.toParams.hΔ]
  have hrb := ht.trans hTb
  by_cases ht' : tr.time r < sp.ts (u + 1 : Nat)
  · exact Or.inl (high_origins_before_next_slot_below_at hp hP hun hgu hR hub ho ht' hrb)
  have hx := hp.run.antitone (le_max_right _ _) ho.1
  obtain ⟨_, D, CV, _, hfl, hBD⟩ := ProposalImpl.highOrigin_raw_head_at hp.run hp.noColl ho
  have hrs : sp.slot (tr.time r) = u + 1 := by
    have hle := AC.slot_mono sp (hp.run.time_nonneg r) ht
    have hge := (AC.ts_le_iff_le_slot sp (hp.run.time_nonneg r) ((u + 1 : Nat) : Int)).1
      (not_lt.mp ht')
    rw [AC.update_slot] at hle
    omega
  refine Compose.Growing.compatible_of_anc_left
    (Compose.Growing.honest_blocks_coherent hp.run hp.noColl) hBD ?_
  rcases id hfl with ⟨ellr, C, hupd, _⟩ | hop
  · have hrt : tr.time r = sp.ts m + 6 * sp.Δ := hupd.2.2.1
    rw [hrt, AC.update_slot] at hrs
    obtain rfl : m = u := by omega
    exact Or.inl (hp.same_slot_source_below_unanimous_at hx (Or.inl ⟨CV, hfl⟩) hrb
      (hp.cutZ_le_ts_of_highOrigin_at ho) hP hun)
  · have hrm : sp.slot (tr.time r) = m := hop.choose_spec.choose_spec.2.1
    obtain rfl : m = u + 1 := hrm.symm.trans hrs
    exact unanimous_next_optimistic_compatible_at hp hP hslot hu hun hgu hR hub hx hop hrb

/-- A finalized cache after the reset is below a bounded origin compatible with the proposal. -/
theorem finalized_compatible_before_update_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ tr.HonestBlocksAt H) (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u)
    (hR : drainTime sp a ≤ sp.ts (u + 1 : Nat)) (hTb : sp.ts u + 6 * sp.Δ ≤ b)
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k)) (ha : a ≤ tr.time k)
    (ht : tr.time k ≤ sp.ts u + 6 * sp.Δ) :
    Compatible (tr.HonestBlocksAt H) (tr.state y k).fg.F P := by
  have hU := Compose.Growing.honest_blocks_coherent hp.run hp.noColl
  rcases ProposalImpl.finalized_below_high_origin_or_covered_at hp hy ha (ht.trans hTb) with
    ⟨x, r, m, B, ho, hrk, _, hFB⟩ | hcov
  · exact Compose.Growing.compatible_of_anc_left hU hFB
      (high_origin_compatible_before_update_at hp hP hslot hu hun hgu hR hTb ho (hrk.trans ht))
  · obtain ⟨hc, C, s, hC, hsk, hFC⟩ := coveredUpTo_iff.1 hcov
    have hsu := hsk.trans (AC.slot_mono sp (hp.run.time_nonneg k) ht)
    rw [AC.update_slot] at hsu
    exact Compose.Growing.compatible_of_anc_left hU hFC
      (healed_member_compatible_before_update_at hp hc hP hslot hu hun hgu hR hTb C s hC hsu)

end Consensus.Goldilocks.Healing.Growing

end
