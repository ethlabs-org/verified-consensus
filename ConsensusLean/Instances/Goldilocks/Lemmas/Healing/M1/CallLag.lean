module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.PreAdvance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.StatementsBundle
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The call-lag premises from public ticks (`λ = 2Δ`)

The premises `hcallZ`, `hcall` and `hsnap` of the frame-window lemmas (`Healing.M1`), produced
from wakefulness on `[ḡ, b]` alone, for any node AC (`Node.LocalRun` from any starts `ini`) and
any slot schedule: the reset cut `c_z = t_{slot(ḡ)+3}` is a slot start, so it is public and
later than `t_{slot(ḡ)+1} > ḡ` (`slotOf_spec`).

* `exists_call_of_public`: an awake honest node ticks at every public time of `[ḡ, b]`, and the
  first cut of the tick is a call at that time.
* `call_before_of_public`: from `c_z` on, a call at a public `q ≥ τ + Δ` meets the relay deadline
  of `τ`: the node's restarts up to `b` are at or before `t_{slot(ḡ)+1} ≤ c_z`.
* `callLag_of_awake` (`hcall`, `λ = 2Δ`): `q = Δ·⌈(τ + Δ)/Δ⌉ < τ + 2Δ ≤ time m`, so the call is
  at a cut `j < m`, also when `time m = τ + 2Δ`. A unit wait is not available: an engine tick
  at a non-public time has no cut.
* `snapshotCall_of_awake` (`hcallZ`): the call at the public `c_z + Δ`, before every cut
  at or after `lo ≥ c_z + Δ + 1`.
* `snapshot_of_awake` (`hsnap`).

Only the NoAdvance premise of the frame-window route stays: it holds for `T ≤ a_z`
and fails after the reset, so this file gives no range after the reset. -/

namespace Consensus.Goldilocks.Healing

open AC (gbar)

variable {P : Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
  {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Set (Fin P.n)} {sg : A.Msg → Fin P.n}
  {tr : RunTrace A} {ini : Fin P.n → A.State}

/-- `ḡ < t_{slot(ḡ)+1} ≤ c_z`: the slot after `ḡ`'s starts after `ḡ`, and not after `c_z`. -/
private theorem gbar_lt_slot_succ_le_cutZ (g : Time) :
    gbar g < P.slotTime (P.slotOf (gbar g) + 1) ∧
      P.slotTime (P.slotOf (gbar g) + 1) ≤ cutZ P g :=
  ⟨((slotOfSpec_iff.mp slotOf_spec) P (gbar g) (le_max_right g 0)).2,
    P.slotTime_strictMono.monotone (by omega)⟩

/-- An honest node awake at a public time `q ∈ [ḡ, b]` has a call at a cut of time `q`. -/
private theorem exists_call_of_public (hrun : Node.LocalRun proposer dg H sg tr ini) {g b : Time}
    (hawake : ∀ y ∈ H, ∀ t, gbar g ≤ t → t ≤ b → tr.awake y t)
    {z : Fin P.n} (hz : z ∈ H) {q : Time} (hq : P.IsPublic q)
    (hgq : gbar g ≤ q) (hqb : q ≤ b) :
    ∃ j, tr.IsCall z j ∧ tr.time j = q := by
  obtain ⟨j, _, fgDue, hne, hcs, -⟩ :=
    hrun.tick_of_awake z hz q ((le_max_right g 0).trans hgq) hq (hawake z hz q hgq hqb)
  obtain ⟨hn, ht, -, -, hl⟩ := hcs 0 (List.length_pos_of_ne_nil hne)
  simp only [Nat.add_zero] at hn ht hl
  exact ⟨j, ⟨_, hn, hl⟩, ht⟩

/-- `c_z + Δ` is public. -/
private theorem cutZ_add_public (g : Time) : P.IsPublic (cutZ P g + P.Δ) :=
  dvd_add (P.slotTime_public _) (dvd_refl _)

/-- **`hsnap`.** With an honest node awake at `c_z + Δ ≤ b`, a cut follows `c_z` by `b`
(from `H.Nonempty`, not the fault bound). -/
theorem snapshot_of_awake (hrun : Node.LocalRun proposer dg H sg tr ini) {g b : Time}
    (hawake : ∀ y ∈ H, ∀ t, gbar g ≤ t → t ≤ b → tr.awake y t) (hH : H.Nonempty)
    (hb : cutZ P g + P.Δ ≤ b) :
    ∃ j, FirstCutAfter tr j (cutZ P g) ∧ tr.time j ≤ b := by
  classical
  obtain ⟨y, hy⟩ := hH
  have hΔ : 0 < P.Δ := P.hΔ
  have hcz := (gbar_lt_slot_succ_le_cutZ (P := P) g)
  obtain ⟨j, -, hjt⟩ := exists_call_of_public hrun hawake hy (cutZ_add_public g)
    (by linarith) hb
  have hj : cutZ P g < tr.time j := by linarith
  have hex : ∃ k, cutZ P g < tr.time k := ⟨j, hj⟩
  exact ⟨Nat.find hex, ⟨fun k hk => not_lt.1 (Nat.find_min hex hk), Nat.find_spec hex⟩,
    (hrun.time_mono (Nat.find_min' hex hj)).trans (hjt ▸ hb)⟩

end Consensus.Goldilocks.Healing

end
