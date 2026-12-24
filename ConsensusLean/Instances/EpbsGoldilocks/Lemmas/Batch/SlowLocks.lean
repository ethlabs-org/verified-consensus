module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # No slow lock of a recent slot before its regular read

A slow lock (`fast = false`) is written only by the `z` path of `AC.regular`, at the tick at
`ts(σ + 1) + 2Δ` of its slot `σ`. So before `ts(lo + 1) + 2Δ` every slow lock has slot below `lo`.
Obligation O1 of G4(b) reads the anchor at the regular read of slot `s`; this file removes the
slow locks of slots `s` and later from it, and the fast ones are counted (`Compat`). -/

public section

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- Every slow lock has slot below `lo`. -/
def SlowBelow (lo : Nat) (A : State sp.n) : Prop := ∀ l ∈ A.locks, l.fast = false → l.slot < lo

theorem slowBelow_iff {lo : Nat} {A : State sp.n} :
    SlowBelow lo A ↔ ∀ l ∈ A.locks, l.fast = false → l.slot < lo := Iff.rfl

variable {A : State sp.n} {t : Time} {lo : Nat}

/-- **An AC call before `ts(lo + 1) + 2Δ` writes no slow lock of slot at least `lo`.** -/
private theorem slowBelow_step {Ψ : Frame sp.n} (h : SlowBelow lo A)
    (ht : t < sp.ts (lo + 1 : Nat) + 2 * sp.Δ) (self : Fin sp.n)
    (c : (epbsAC sp).Call) : SlowBelow lo ((epbsAC sp).step self A Ψ t c).1 := by
  by_cases hc : c = .restart
  · subst hc; exact h
  have hpath := callWrite_step (t := t) A Ψ self c hc
  generalize ((epbsAC sp).step self A Ψ t c).1 = A' at hpath ⊢
  induction hpath with
  | refl => exact h
  | @tail B C _ hBC ih =>
    have live {l : Lock} (hl : l ∈ live sp B (eraseFrame Ψ) t) (hf : l.fast = false) :
        l.slot < lo := by
      obtain ⟨l₀, h₀, -, -, hs, hff, -⟩ := mem_live hl
      rw [hs]; exact ih l₀ h₀ (hff ▸ hf)
    intro l hl hf
    cases hBC with
    | ptc _ _ _ hlk => exact ih l (hlk ▸ hl) hf
    | walk _ _ _ _ _ _ hlk =>
      obtain ⟨l₀, h₀, hs, hff, -⟩ := unlock_locks (hlk ▸ hl)
      rw [hs]; exact live h₀ (hff ▸ hf)
    | other _ _ _ hlk =>
      rcases hlk l hl with h | h | ⟨-, h⟩ | ⟨hs, hts⟩
      · exact ih l h hf
      · exact live h hf
      · rw [h] at hf; cases hf
      · have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
        have hlt : sp.ts (sp.slot t : Nat) < sp.ts (lo + 1 : Nat) := by linarith
        unfold Goldilocks.AC.ACParams.ts at hlt
        have := Int.lt_of_mul_lt_mul_left hlt (by linarith)
        push_cast at this
        omega

/-- A node AC call before `ts(lo + 1) + 2Δ` keeps the bound. -/
private theorem slowBelow_acCall {nd : Goldilocks.NodeState (epbsAC sp)} (h : SlowBelow lo nd.ac)
    (ht : t < sp.ts (lo + 1 : Nat) + 2 * sp.Δ) (self : Fin sp.n) (c : (epbsAC sp).Call) :
    SlowBelow lo (Goldilocks.Node.acCall self nd t c).1.ac :=
  slowBelow_step h ht self c

/-- A node block call before `ts(lo + 1) + 2Δ` keeps the bound. -/
private theorem slowBelow_onBlock {nd : Goldilocks.NodeState (epbsAC sp)}
    (h : SlowBelow lo nd.ac) (ht : t < sp.ts (lo + 1 : Nat) + 2 * sp.Δ) (self : Fin sp.n)
    (B : Beacon sp.n) : SlowBelow lo (Goldilocks.Node.onBlock self nd t B).1.ac := by
  unfold Goldilocks.Node.onBlock
  split
  · exact h
  split
  · exact h
  · rename_i fg' _
    exact slowBelow_acCall (nd := { nd with fg := fg' }) h ht self _

end AC

namespace Family

open Goldilocks Model Wire

variable {ep : EpbsParams} {p : Public}

/-- **The slow-lock bound lifts while the clock stays before `ts(lo + 1) + 2Δ`.** -/
private theorem slowBelow_lift (ok : Object p.n → Prop) (lo : Nat) :
    NodeLiftOn (ep := ep) (p := p) ok
      (fun t => t < 4 * p.ΔAC * (lo + 1 : Nat) + 2 * p.ΔAC)
      (fun L => AC.SlowBelow (sp := params L) lo L.node.ac) := by
  refine ⟨fun _ _ => nofun, fun L U _ _ hq _ hn => ?_,
    fun L U _ _ hq _ _ ⟨tal, dec, rcp, inp, blk, ha⟩ => ?_,
    fun L m _ _ hq hG _ => AC.slowBelow_acCall hq hG L.key (.message m),
    fun L B _ _ hq hG _ => AC.slowBelow_onBlock hq hG L.key B,
    fun _ _ _ _ hq _ => hq, fun L t _ _ hq hG => AC.slowBelow_acCall hq hG L.key .tick,
    fun _ _ _ _ _ hq => hq⟩
  · rw [hn]; exact hq
  · rw [ha]; exact hq

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The slow-lock bound at a cut.** When every tick and delivery of node `v` before cut `i`
is before `ts(lo + 1) + 2Δ`, every slow lock of `v` at the cut has slot below `lo`. -/
theorem slowBelow_atCut (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    {i : Nat} (hi : i ≤ r.2.events.length) (lo : Nat)
    (hT : ∀ j < i, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (lo + 1 : Nat) + 2 * r.1.ΔAC) :
    AC.SlowBelow (sp := params (Reads.atCut r v i)) lo (Reads.atCut r v i).node.ac := by
  refine (nodeLiftOn_atCut r (slowBelow_lift _ lo) v i fun j hj e he hn hp => ?_).1
  have hG := hT j hj e he hn hp
  refine ⟨hG, lt_of_le_of_lt ?_ hG⟩
  have hjl : j < r.2.events.length := lt_of_lt_of_le hj hi
  have hcut : r.2.cutTime (j + 1) = e.time := by simp only [Run.cutTime, he]
  have hle : r.2.cutTime j ≤ e.time := hcut ▸
    ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono j (j + 1) (by omega) hjl
  exact (key_time_queuedHeads r hv v hjl.le).2.2.1.trans hle

end Family

end Consensus.EpbsGoldilocks

end
