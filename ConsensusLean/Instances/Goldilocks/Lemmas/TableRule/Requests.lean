module
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Statement
import ConsensusLean.Lemmas.Model.Mempool
public import ConsensusLean.Lemmas.Model.Canonical.Construction
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Submitted requests are finalized

`SetCorrect.requested` from a healthy row, for every mechanism:

* `requested_of_live`: where a final read is exactly the finalized chain's transactions
  (Goldilocks), the row is `healthyLive` of the property table, at the final output;
* `requested_of_honestFinal`: for any host, the row is `HonestFinal`. ePBS needs it, because a final
  read there also holds the transactions of payloads, which are no requests. -/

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

/-- **The healthy row that ePBS needs for `requested`**: from the heal point on, whatever the query
time `s`, the finalized chain of a node that is ready a final latency later has a block that a ready
honest proposer made after `s`, with all transactions that it had by then. -/
def HonestFinal (K : Advert) (N : Host F (pubOf E)) (rho : Run F E) (i : K.Idx) (gst : Time) :
    Prop :=
  ∀ s t', healFrom K rho .final i gst ≤ s → s + delays rho (K.params.latency .final i) ≤ t' →
    t' ≤ rho.horizon → ∀ v, rho.point.Ready (delays rho K.params.catchUp) v t' →
      ∃ B ∈ finalChain (nodeAt N rho v ((reads rho).endCut t')), ∃ (k : Fin (Fintype.card V))
        (τ : Time), s < τ ∧ τ ≤ rho.horizon ∧
          rho.point.Ready (delays rho K.params.catchUp) (rho.key k) τ ∧
          Blocks.decodeTxs B.input = mempool rho.inbox (rho.key k) τ

theorem honestFinal_iff {i : K.Idx} {gst : Time} : HonestFinal K N rho i gst ↔
    ∀ s t', healFrom K rho .final i gst ≤ s → s + delays rho (K.params.latency .final i) ≤ t' →
      t' ≤ rho.horizon → ∀ v, rho.point.Ready (delays rho K.params.catchUp) v t' →
        ∃ B ∈ finalChain (nodeAt N rho v ((reads rho).endCut t')), ∃ (k : Fin (Fintype.card V))
          (τ : Time), s < τ ∧ τ ≤ rho.horizon ∧
            rho.point.Ready (delays rho K.params.catchUp) (rho.key k) τ ∧
            Blocks.decodeTxs B.input = mempool rho.inbox (rho.key k) τ := Iff.rfl

/-- **`requested` from `HonestFinal`**, at any host. The request reaches the proposer within one
message delay, so it is in the proposer's block. -/
theorem requested_of_honestFinal (hN : N.P.n = Fintype.card V) (hc : 1 ≤ K.params.catchUp)
    {i : K.Idx} {gst : Time} (hs : rho.log.PSync rho.point gst)
    (row : HonestFinal K N rho i gst) : Requested K N rho i gst := by
  intro x t t' hx hd hle hh v hv
  have hΔ : 0 < E.ΔAC := E.ΔAC_pos
  have hm := le_max_left t (healFrom K rho .final i gst)
  have hm' := le_max_right t (healFrom K rho .final i gst)
  obtain ⟨B, hB, k, τ, hτ, hτh, hr, hin⟩ := row (max t (healFrom K rho .final i gst) + E.ΔAC) t'
    (by linarith) hle hh v hv
  refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨B, hB, ?_⟩, by rw [hN]; exact hd⟩
  rw [hin]
  obtain ⟨u, τ₀, h0, h1, hu, haw, hx⟩ := hx
  have hg : gst ≤ τ - E.ΔAC := by
    have h2 : gst ≤ healFrom K rho .final i gst := (le_max_left gst 0).trans
      (le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) hΔ.le))
    linarith
  have hd : max (τ - E.ΔAC) gst + E.ΔAC - 1 = τ - 1 := by rw [max_eq_left hg]; linarith
  have hcu : E.ΔAC ≤ delays rho K.params.catchUp :=
    le_mul_of_one_le_left hΔ.le (by exact_mod_cast hc)
  have hτ1 : τ - 1 ≤ rho.horizon := by linarith
  have held := hs.txs u x τ₀ h0 hu haw hx (rho.key k) (τ - E.ΔAC) (by linarith)
    (by change _ + E.ΔAC - 1 ≤ _; rw [hd]; exact hτ1)
    (by change _ + E.ΔAC - 1 ≤ _; rw [hd]; exact hτ1)
    (fun hf => hr.1 (rho.faultyAt_mono (by
      change max _ _ + E.ΔAC - 1 ≤ τ
      rw [hd]; linarith) hf))
    (by
      change rho.point.AwakeOnClosed _ _ (_ + E.ΔAC - 1)
      rw [hd]
      exact fun w h2 h3 => hr.2 w (max_le (by linarith) (by linarith)) (by linarith))
  change CommLog.TxHeld rho.log _ x (_ + E.ΔAC - 1) at held
  rw [hd] at held
  exact rho.txHeld_mem_mempool held (by linarith)

end Run
end Consensus.Goldilocks.TableRule
end
