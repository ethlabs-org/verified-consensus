module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.PreAdvance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.StatementsBundle
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The snapshot cut from public ticks

The reset cut `c_z = t_{slot(ḡ)+3}` is a slot start, so `c_z + Δ` is public and after `ḡ`
(`slotOf_spec`). An honest node awake on `[ḡ, b]` ticks at every public time there, so a cut follows
`c_z` by `b` (`snapshot_of_awake`), for any node AC (`Node.LocalRun` from any starts `ini`) and any
slot schedule. -/

namespace Consensus.Goldilocks.Healing

open AC (gbar)

variable {P : Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
  {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Set (Fin P.n)} {sg : A.Msg → Fin P.n}
  {tr : RunTrace A} {ini : Fin P.n → A.State}

/-- **`hsnap`.** With an honest node awake at `c_z + Δ ≤ b`, a cut follows `c_z` by `b`
(from `H.Nonempty`, not the fault bound). -/
theorem snapshot_of_awake (hrun : Node.LocalRun proposer dg H sg tr ini) {g b : Time}
    (hawake : ∀ y ∈ H, ∀ t, gbar g ≤ t → t ≤ b → tr.awake y t) (hH : H.Nonempty)
    (hb : cutZ P g + P.Δ ≤ b) :
    ∃ j, FirstCutAfter tr j (cutZ P g) ∧ tr.time j ≤ b := by
  classical
  obtain ⟨y, hy⟩ := hH
  have hΔ : 0 < P.Δ := P.hΔ
  -- `ḡ < t_{slot(ḡ)+1} ≤ c_z`
  have hcz : gbar g < cutZ P g :=
    ((slotOfSpec_iff.mp slotOf_spec) P (gbar g) (le_max_right g 0)).2.trans_le
      (P.slotTime_strictMono.monotone (by omega))
  have hgz : gbar g ≤ cutZ P g + P.Δ := by linarith
  obtain ⟨j, _, _, hg⟩ := hrun.tick_of_awake y hy _ ((le_max_right g 0).trans hgz)
    (dvd_add (P.slotTime_public _) (dvd_refl _)) (hawake y hy _ hgz hb)
  have hjt := (Compose.group_call hg).2
  have hj : cutZ P g < tr.time j := by linarith
  have hex : ∃ k, cutZ P g < tr.time k := ⟨j, hj⟩
  exact ⟨Nat.find hex, ⟨fun k hk => not_lt.1 (Nat.find_min hex hk), Nat.find_spec hex⟩,
    (hrun.time_mono (Nat.find_min' hex hj)).trans (hjt ▸ hb)⟩

end Consensus.Goldilocks.Healing

end
