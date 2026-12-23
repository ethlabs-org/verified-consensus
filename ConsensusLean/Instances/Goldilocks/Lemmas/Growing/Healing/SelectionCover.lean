module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.UnanimousNext
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionMembers
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A unanimous operational proposal compares with the covered family at its update -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
  {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {hold : Time}

/-- Under the source cover, every healed member through the slot of the update deadline is
compatible with the unanimous proposal. Members may be written after that deadline, up to `b`.
Older members are extended by a slot-`u` vote (S2); same-slot members have a supporter voting `P`;
next-slot members have a supporter whose vote extends `P`. -/
theorem healed_member_compatible_before_update_at
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    (hc : HighSourceCover tr H g a b)
    {u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ tr.HonestBlocksAt H) (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u)
    (hR : drainTime sp a ≤ sp.ts (u + 1 : Nat)) (hTb : sp.ts u + 6 * sp.Δ ≤ b) :
    ∀ D j, Compose.Growing.HealedOrigin tr H g (healedLockFloor sp a)
      (healedOriginFloor sp a) D j b → j ≤ u + 1 → Compatible (tr.HonestBlocksAt H) D P := by
  have hΔ := sp.toParams.hΔ
  have hU := Compose.Growing.honestBlocksAt_coherent hp.run hp.noColl
  have hub : sp.ts u + sp.Δ ≤ b := by linarith
  intro D j hD hj
  by_cases hju : j ≤ u
  · exact Or.inl (healed_members_through_slot_below_at hp hc hP hun hgu hR hub D j hD hju)
  have hj' : j = u + 1 := by omega
  obtain ⟨z, q, e, hz, hv, hqb, hs, B, hB, hBr, hDB⟩ :=
    healed_member_supporter_after_drain_at hp hR (by omega) hD
  obtain ⟨B', hB', hBr', hPB'⟩ :=
    reset_unanimous_next_votes_extend_at hp hP hslot hu hun hgu hR hub z q e hz hv hqb (hj' ▸ hs)
  obtain rfl : B' = B := hU.1 hB' hB (hBr'.trans hBr.symm)
  exact AC.anc_total hU hDB hPB'

end Consensus.Goldilocks.Healing.Growing

end
