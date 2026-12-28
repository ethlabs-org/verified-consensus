module
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Statement
import ConsensusLean.Lemmas.Model.Mempool
public import ConsensusLean.Lemmas.Model.Canonical.Construction
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Submitted requests are finalized

`requested_of_live` proves `SetCorrect.requested` for every mechanism from `healthyLive` of the
property table, at the final output, where a final read is exactly the finalized chain's
transactions. -/

namespace Consensus.Goldilocks.TableRule
open Model FG

section Run
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {K : Advert} {N : Host F (pubOf E)} {rho : Run F E}

/-- A reader honest at `t` is honest at the last event up to `t`. -/
theorem honestCut_endCut {v : V} {t : Time} (h0 : 0 ≤ t) (h : rho.point.HonestAt v t) :
    HonestCut rho v ((reads rho).endCut t) := by
  have h1 : (reads rho).endCut t ≤ rho.events.length := Nat.findGreatest_le _
  have h2 : rho.cutTime ((reads rho).endCut t) ≤ t :=
    Nat.findGreatest_spec (P := fun j => rho.cutTime j ≤ t) (Nat.zero_le _) h0
  exact ⟨h1, fun hx => h (rho.faultyAt_mono h2 hx)⟩

omit [DecidableEq V] in
private theorem submitted_nonneg {x : Tx} {t : Time} (h : rho.point.SubmittedToSome x t) :
    0 ≤ t := by
  obtain ⟨-, τ, h0, h1, -⟩ := h
  exact h0.trans h1

omit [DecidableEq V] in
/-- With the eager relay, a mempool holds only what was submitted by then. -/
theorem mempool_submitted_by [DecidableEq V] (rho : Run F E)
    (hrel : rho.relay = eagerRelay E rho.faultyAt rho.submit) {u : V} {τ : Time} {x : Tx}
    (hx : x ∈ mempool rho.inbox u τ) : ∃ w t, t ≤ τ ∧ x ∈ rho.submit w t := by
  have early : ∀ {f : V → Time → List Tx} {u : V} {τ : Time}, x ∈ mempool f u τ →
      ∃ t, t ≤ τ ∧ x ∈ f u t := by
    intro f u τ h
    unfold mempool at h
    split at h
    · cases h
    · obtain ⟨s, hs, h⟩ := List.mem_flatMap.1 h
      obtain ⟨m, hm, rfl⟩ : ∃ m ∈ List.range (τ.toNat + 1), s = (m : Time) := by simpa using hs
      have := List.mem_range.1 hm
      exact ⟨m, by dsimp only [Time] at *; omega, h⟩
  obtain ⟨t, ht, hx⟩ := early hx
  rcases List.mem_append.1 hx with h | h
  · exact ⟨u, t, ht, h⟩
  · rw [hrel, eagerRelay_apply] at h
    split at h
    · obtain ⟨w, -, h⟩ := List.mem_flatMap.1 h
      obtain ⟨t', ht', h⟩ := early h
      split at h
      · exact ⟨w, t', ht'.trans ht, h⟩
      · cases h
    · cases h

/-- What `SetCorrect.requested` says at one index and one GST. -/
def Requested (K : Advert) (N : Host F (pubOf E)) (rho : Run F E) (i : K.Idx) (gst : Time) : Prop :=
  ∀ x t t', rho.point.SubmittedToSome x t →
    (Valset.Request.decode (Fintype.card V) x).isSome →
    max t (healFrom K rho .final i gst) + E.ΔAC + delays rho (K.params.latency .final i) ≤ t' →
    t' ≤ rho.horizon → ∀ v, rho.point.Ready (delays rho K.params.catchUp) v t' →
      x ∈ requests (finalChain (nodeAt N rho v ((reads rho).endCut t')))

theorem requested_iff {i : K.Idx} {gst : Time} : Requested K N rho i gst ↔
    ∀ x t t', rho.point.SubmittedToSome x t →
      (Valset.Request.decode (Fintype.card V) x).isSome →
      max t (healFrom K rho .final i gst) + E.ΔAC + delays rho (K.params.latency .final i) ≤ t' →
      t' ≤ rho.horizon → ∀ v, rho.point.Ready (delays rho K.params.catchUp) v t' →
        x ∈ requests (finalChain (nodeAt N rho v ((reads rho).endCut t'))) := Iff.rfl

omit [DecidableEq V] in
private theorem late_nonneg {t h t' : Time} (n : Nat) (h0 : 0 ≤ t)
    (hle : max t h + E.ΔAC + delays rho n ≤ t') : 0 ≤ t' := by
  have h1 := le_max_left t h
  have h2 : 0 ≤ E.ΔAC := E.ΔAC_pos.le
  have h3 : 0 ≤ delays rho n := mul_nonneg (Int.natCast_nonneg n) h2
  linarith

/-- **`requested` from the live row**, where the final read is exact. -/
theorem requested_of_live (hN : N.P.n = Fintype.card V) {g : O.Id} {i : K.Idx} {gst : Time}
    (hE : ExactRead N rho g)
    (row : (reads rho).TxLive (delays rho K.params.catchUp) g (healFrom K rho .final i gst)
      (delays rho (K.params.latency .final i))) : Requested K N rho i gst := by
  intro x t t' hx hd hle hh v hv
  have hcut := honestCut_endCut (late_nonneg _ (submitted_nonneg hx) hle) hv.1
  have h : x ∈ rho.readIdx g v ((reads rho).endCut t') := row x t t' hx hle hh v hv
  rw [hE v _ hcut] at h
  exact List.mem_filter.2 ⟨List.mem_eraseDups.1 h, by rw [hN]; exact hd⟩

end Run
end Consensus.Goldilocks.TableRule
end
