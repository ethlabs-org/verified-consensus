module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations

@[expose] public section

/-! # Generic healing leaf contracts

Every contract is an intended theorem type. Old-premise leaves are primary; no definition here
supplies theorem evidence or replaces an existing theorem. Each contract's docstring names the
theorem that proves it.
-/

namespace Consensus.Goldilocks.Generic

open AC (gbar)
open Healing (cutZ)
open Healing.Growing (HZ)

variable {P : Params} (A : NodeAC P) (sg : A.Msg → Fin P.n)
variable {runs : ACRun A sg} {hold : Time}

open Classical in
/-- The merged frame key, restated without importing its proof module. -/
noncomputable def frameKey (st : Store P A.Payload) : Nat :=
  2 * st.hmax + if st.hmax = st.hj + 1 then 1 else 0

open Classical in
/-- Characterise the merged frame key without unfolding its imported definition. -/
theorem frameKey_eq (st : Store P A.Payload) :
    frameKey A st = 2 * st.hmax + if st.hmax = st.hj + 1 then 1 else 0 := by
  rfl

/-- Remaining rise rounds at merged key `v`: `2, 1, 1, 0` on `v = 2hz + j`. A warm proposal is at
least at `h_max − 1`, and at `h_max` when the height below is justified (odd keys). -/
def riseRounds (hz v : Nat) : Nat := 2 - (v + 1 - 2 * hz) / 2

/-- Grid alignment contract, not a chosen alignment witness. Proved by `exists_slot_align_of_grid`
(Lemmas/Generic/HealingLeaves). -/
def exists_slot_align : Prop :=
  (∀ s : Nat, P.slotTime s = (s : Time) * (4 * P.Δ)) →
    ∀ af : Time, 0 ≤ af → ∃ s₀ : Nat,
      af ≤ P.slotTime s₀ ∧ 4 * P.Δ * (s₀ : ℤ) < af + 4 * P.Δ

/-- Leaf 8: deficit at a fixed key. The Prop is parameterized by a healing supplier whose value does
not occur in its body; its proof uses the supplier's `proposal_height`. Proved over any supplier by
`rounds_le_warm_proposal_at_of_healing` (Lemmas/Generic/HealingRounds). -/
def rounds_le_warm_proposal_at (_O : ACHealing A sg runs hold) : Prop :=
  ∀ {cm proposer dg H tr} {g af len : Time} {u M v : Nat} {isTop : Prop} {J B : A.Blk}
    {z : Fin P.n} {kB : Nat},
    runs.Run cm proposer dg H tr → Compose.NoCollRun dg tr →
    FrameWindow tr H af (af + len) M isTop J →
    (∀ y i, y ∈ H (tr.time i) → af ≤ tr.time i → tr.time i ≤ af + len →
      frameKey A (tr.state y i).fg = v) →
    2 * HZ tr H g ≤ v → af ≤ P.slotTime u → P.slotTime u ≤ af + len →
    z ∈ H (P.slotTime u) → z = proposer u → tr.ProposesAt z kB B → B.slot = u →
    CertsAgree tr H (P.slotTime u) → SameEntry tr H (P.slotTime u) →
    HZ tr H g + 1 ≤ ((tr.state z (kB + 1)).fg.σ B.root).h + riseRounds (HZ tr H g) v

/-- Leaf 9: report kind. The Prop is parameterized by a healing supplier whose value does not occur
in its body; its proof uses the supplier's `proposal_height` and `report_in_frame`. Proved over any
supplier by `report_kind_of_warm_at_of_healing` (Lemmas/Generic/HealingRounds). -/
def report_kind_of_warm_at (_O : ACHealing A sg runs hold) : Prop :=
  ∀ {cm proposer dg H tr} {lo hi : Time} {M u : Nat} {isTop : Prop} {J B R : A.Blk}
    {z : Fin P.n} {kB : Nat} {y : Fin P.n} {i : Nat},
    runs.Run cm proposer dg H tr → Compose.NoCollRun dg tr → FrameWindow tr H lo hi M isTop J →
    z ∈ H (P.slotTime u) → z = proposer u → tr.ProposesAt z kB B → B.slot = u →
    lo ≤ P.slotTime u → P.slotTime u ≤ hi →
    CertsAgree tr H (P.slotTime u) → SameEntry tr H (P.slotTime u) →
    y ∈ H (tr.time i) → ReportAt tr y i R → Anc (tr.HonestBlocksAt H) B R →
    lo ≤ tr.time i → tr.time i ≤ hi →
    ((tr.state y i).fg.σ R.root).h = ((tr.state y i).fg.σ B.root).h →
    (tr.state y i).fg.hj < ((tr.state y i).fg.σ B.root).h ∨
      ((tr.state y i).fg.hj = ((tr.state y i).fg.σ B.root).h ∧
        (tr.state y i).fg.Anc (tr.state y i).fg.J R)

/-- Leaf 11: both compared heights are read in the later proposer's store. Proved over any
supplier by `round_of_warm_at_of_healing` (Lemmas/Generic/HealingRounds). -/
def round_of_warm_at (O : ACHealing A sg runs hold) : Prop :=
  ∀ {cm proposer dg H tr} {βK : ℚ} {g ΔF b T : Time} {s₀ u x N M : Nat} {isTop : Prop}
    {J B X : A.Blk} {z : Fin P.n} {kB : Nat} {p : Fin P.n} {kX : Nat},
    βK ≤ 1 / 2 → SlotWindowWithin tr H O.reportDelay s₀ N M isTop J →
    runs.Run cm proposer dg H tr → Premises tr H cm βK proposer dg sg g ΔF b hold →
    (∀ s, shiftDelay P O.reportDelay (P.slotTime (s + 1) + 2 * P.Δ) + ΔF ≤
      P.slotTime (s + P.δt)) →
    gbar g + 4 * P.Δ + 4 * (O.warmup : Time) * P.Δ ≤ P.slotTime s₀ → s₀ ≤ u →
    s₀ + O.warmup ≤ u → O.follow ≤ P.δt →
    u + P.δt ≤ x → x ≤ N → shiftDelay P O.reportDelay (P.slotTime N + 2 * P.Δ) ≤ b → T ≤ b →
    NoAdvance tr H g T → shiftDelay P O.reportDelay (P.slotTime (u + 1) + 2 * P.Δ) < T →
    z ∈ H (P.slotTime u + P.Δ) → z = proposer u → tr.ProposesAt z kB B → B.slot = u →
    p ∈ H (tr.time kX) → p = proposer x → tr.ProposesAt p kX X → X.slot = x →
    B ∈ (tr.state p (kX + 1)).fg.tree ∧ X ∈ (tr.state p (kX + 1)).fg.tree ∧
      ((tr.state p (kX + 1)).fg.σ B.root).h + 1 ≤ ((tr.state p (kX + 1)).fg.σ X.root).h

end Consensus.Goldilocks.Generic

end
