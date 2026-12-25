module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LiveStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain

/-! # Lock expiry within the window

Every lock the AC writes expires at most `k` slots after its own slot: a slow lock at `s + k`, a
fast lock at `fastExpiry ≤ s + k` (`Spec/AC.lean`, `fastExpiry`). Live retargeting and unlock keep
the slot and the expiry. So a lock live at a time of slot `c` has slot at least `c - k`
(`lockExpiry_atCut`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- Every stored lock expires at most `k` slots after its slot. -/
def ExpiryOk (k : Nat) (A : State sp.n) : Prop := ∀ l ∈ A.locks, l.expiry ≤ l.slot + k

theorem fastExpiry_le (s : Nat) : fastExpiry sp A Φ t s ≤ s + sp.k := by
  unfold fastExpiry
  exact min_le_left _ _

theorem live_expiryOk (hA : ExpiryOk sp.k A) {l : Lock} (hl : l ∈ live sp A Φ t) :
    l.expiry ≤ l.slot + sp.k := by
  obtain ⟨l₀, h₀, -, -, hs, -, he, -, -⟩ := mem_live hl
  rw [hs, he]; exact hA l₀ h₀

theorem unlock_expiryOk (hA : ExpiryOk sp.k A) (V : Declaration sp.n Node) (batch : Nat) :
    ExpiryOk sp.k (unlock sp A Φ t V batch) := by
  intro l hl
  obtain ⟨l₀, h₀, hs, -, he, -, -⟩ := unlock_locks hl
  rw [hs, he]; exact live_expiryOk hA h₀

/-- **Every AC call keeps the expiry bound.** -/
theorem step_expiryOk {A : State sp.n} {Φ : Frame sp.n} {t : Time} (hA : ExpiryOk sp.k A)
    (self : Fin sp.n) (call : (epbsAC sp).Call) :
    ExpiryOk sp.k ((epbsAC sp).step self A Φ t call).1 := by
  refine step_locks_ind (Q := fun L => ∀ l ∈ L, l.expiry ≤ l.slot + sp.k)
    (fun _ V b hU => unlock_expiryOk hU V b) (fun U hU => ?_) (fun _ hU l hl => ?_) hA self call
  · rw [optimistic_locks_eq]
    split
    · exact hU
    · exact List.forall_mem_cons.mpr ⟨fastExpiry_le _, fun _ => live_expiryOk hU⟩
  · rcases regular_locks_sources hl with h | h | ⟨hs, h, -⟩
    exacts [hU l h, live_expiryOk hU h, hs ▸ h]

end AC

namespace Family

open Model

variable {ep : EpbsParams} {p : Public}

private theorem acCall_expiryOk {hn : 0 < p.n} (k : Fin p.n) (st : NodeSt ep p hn) (t c)
    (h : AC.ExpiryOk (clock ep p hn).k st.ac) :
    AC.ExpiryOk (clock ep p hn).k (Goldilocks.Node.acCall k st t c).1.ac :=
  AC.step_expiryOk (sp := clock ep p hn) h k c

/-- Every step of the node keeps the expiry bound. -/
private theorem expiryOk_node {hn : 0 < p.n} (k : Fin p.n) :
    NodeInv (ep := ep) (hn := hn) k fun st =>
      AC.ExpiryOk (sp := clock ep p hn) (clock ep p hn).k st.ac := by
  intro st st' hs h
  cases hs with
  | call t c => exact acCall_expiryOk k st t c h
  | block t B hB =>
    unfold Goldilocks.Node.onBlock
    split; · exact h
    split; · exact h
    exact acCall_expiryOk k _ t _ h
  | _ => exact h

/-- **A lock of a node at a cut expires at most `k` slots after its slot.** -/
theorem lockExpiry_atCut {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    (v : V) (i : Nat) :
    ∀ l ∈ (Reads.atCut r v i).node.ac.locks, l.expiry ≤ l.slot + (params (Reads.atCut r v i)).k :=
  (expiryOk_node _).stateBefore (rho := r.2) (hn := Nat.zero_lt_of_lt (r.2.ownKey v).isLt)
    (fun _ => List.forall_mem_nil _) i

end Family

end Consensus.EpbsGoldilocks

end
