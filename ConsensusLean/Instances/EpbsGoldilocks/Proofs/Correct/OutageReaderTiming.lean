module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The outage reader: event timing below a regular gate

Every event strictly before a regular gate tick at `g = ts(s) + 6Δ` happens by `g`, and its
slot's timeout is by `ts(s + 1) + Δ = ts(s) + 5Δ < g`. So when the gate is no later than the
outage window end `b₁ + (4k + 6)Δ`, every such event and its slot timeout are within the
horizon-clipped window end (`outage_holder_window_of_regular_gate`), the `window` premise of the
in-window holder line. At the first restored label the gate is within the window end
(`outage_restored_gate_le_winEnd`); a later reader gate need not be. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **The first restored gate is within the outage window end.** At the first restored label
`j₁` (the least `s` with `b₁ ≤ ts(s) + Δ`), `ts(j₁) + 6Δ ≤ b₁ + (4k + 6)Δ`: by minimality
`ts(j₁) − 3Δ < b₁` when `j₁ > 0`, and `k ≥ 2`. -/
theorem outage_restored_gate_le_winEnd {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n) :
    let j₁ := ProtocolBlocks.outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁
    4 * r.1.ΔAC * j₁ + 6 * r.1.ΔAC ≤ b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC := by
  intro j₁
  let sp := clock ep (Model.pubOf r.1) hn
  have hΔ := r.1.ΔAC_pos
  have hk2 : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
  obtain ⟨hT, hlag, hstop, hbud⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at hbud
  have hk := ep.two_le_k
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by omega)] at hlag hbud
  have hmin := (ProtocolBlocks.outageRestoredLabel_spec (sp := sp) hT hlag hstop hbud).2
  have hb₁ : 0 ≤ b₁ := by nlinarith
  rcases Nat.eq_zero_or_pos j₁ with h0 | hpos
  · change 4 * r.1.ΔAC * ((j₁ : Nat) : Int) + 6 * r.1.ΔAC ≤ _
    rw [h0]; push_cast; nlinarith
  · have hlt : ¬ b₁ ≤ sp.ts (j₁ - 1 : Nat) + sp.Δ := fun h => by
      have h1 : ProtocolBlocks.outageRestoredLabel sp b₁ ≤ j₁ - 1 := hmin (j₁ - 1) h
      have h2 : j₁ = ProtocolBlocks.outageRestoredLabel sp b₁ := rfl
      omega
    change ¬ b₁ ≤ 4 * r.1.ΔAC * ((j₁ - 1 : Nat) : Int) + r.1.ΔAC at hlt
    push_cast [Nat.cast_sub (show 1 ≤ j₁ by omega)] at hlt
    nlinarith

end Consensus.EpbsGoldilocks.Correct

end
