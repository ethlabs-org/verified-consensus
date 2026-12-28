module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep

/-! # Exact replay of logged AC calls -/

public section

namespace Consensus.EpbsGoldilocks

open Family CallLog Model

/-- A logged AC entry is the step of its own call, on the state and frame it records. -/
private def Replays {sp : Goldilocks.AC.ACParams} (t : Time) (e : LogEntry sp) : Prop :=
  ∀ ℓ, e.cut = .ac ℓ → ∃ self,
    ((epbsAC sp).step self e.acPre ℓ.frame t ℓ.call) = (e.acPost, ℓ.emits)

private theorem replays_acEntry {sp : Goldilocks.AC.ACParams} (g : Origin sp.n) (k : Fin sp.n) (st)
    (t : Time) (c : (epbsAC sp).Call) : Replays t (acEntry g k st t c) := by
  intro ℓ hℓ
  injection hℓ with hℓ
  subst ℓ
  exact ⟨k, rfl⟩

section Engine

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

/-- Replay the actual AC step of a logged entry at its enclosing event's time. -/
theorem eventLog_ac_step (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {e : LogEntry (params (Reads.atCut r y j))} (he : e ∈ eventLog r y j)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ) :
    ∃ self, (epbsAC (params (Reads.atCut r y j))).step self e.acPre ℓ.frame (evtTime r j) ℓ.call =
      (e.acPost, ℓ.emits) := by
  suffices h : Replays (evtTime r j) e from h ℓ hℓ
  rcases eventLog_entry hv y j e he with h | ⟨st, rfl⟩
  · cases h with
    | message g k st t m ht => exact ht ▸ replays_acEntry g k st t _
    | block g k st t B ht => exact ht ▸ replays_acEntry g k st t _
    | tick k st t ht => exact ht ▸ replays_acEntry _ k st t _
    | proposal k st t s ht => exact ht ▸ replays_acEntry _ k st t _
    | toFG k st t ht => exact ht ▸ replays_acEntry _ k st t _
    | _ => exact nofun
  · exact replays_acEntry _ _ st _ _

end Engine

/-- A successful HEAD attempt keeps its read point's tallies in the post-state.
The post-emission optimistic update can prepend another tally but cannot
replace the pre-cast one. -/
theorem tryHead_tallies_append {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {em : AC.Em sp}
    (hem : em ∈ (AC.tryHead sp A Φ t self).2) :
    ∃ qs, (AC.tryHead sp A Φ t self).1.tallies = qs ++ em.readPoint.tallies := by
  classical
  have opt (S : State sp.n) : ∃ qs, (AC.optimistic sp S Φ t).tallies = qs ++ S.tallies := by
    unfold AC.optimistic AC.record
    dsimp only
    split_ifs <;> split <;> (try split_ifs) <;> first | exact ⟨[], rfl⟩ | exact ⟨[_], rfl⟩
  unfold AC.tryHead at hem ⊢
  dsimp only at hem ⊢
  by_cases hg : ¬AC.joined sp A t ∨ A.voted = (sp.slot t : Int) ∨ sp.ts (sp.slot t) + sp.Δ < t
  · simp only [hg, ↓reduceIte] at hem
    cases hem
  simp only [hg, ↓reduceIte] at hem ⊢
  generalize AC.walk sp A Φ t false = w at hem ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hem ⊢
  split_ifs at hem ⊢ <;> first
    | (obtain rfl := List.mem_singleton.mp hem; exact opt _)
    | exact (List.not_mem_nil hem).elim

end Consensus.EpbsGoldilocks

end
