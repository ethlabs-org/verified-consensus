module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.OldLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # Locks of older slots through node events

The event lift of `AC.OldStep` (Batch/OldLocks) inside the window
`[ts(lo+1), ts(lo+1) + 2Δ)` of slot `lo + 1`. Relative to a fixed earlier node state `P0`, every
lock of a slot below `lo` is a lock of `P0` moved down in the store; and once the voting guard
passes `lo + 1` (the node's walk in slot `lo + 1`), every such lock is below an admissible unlock
destination against the views of a voter tally appended since `P0`. -/

public section

namespace Consensus.EpbsGoldilocks

namespace Family

open Goldilocks Model Wire

variable {ep : EpbsParams} {p : Public}

/-- **Older locks since `P0`.** -/
def OldLift (lo : Nat) (P0 L : Local ep p) : Prop :=
  ∃ qs, L.node.ac.tallies = qs ++ P0.node.ac.tallies ∧
    (∀ l ∈ L.node.ac.locks, l.slot < lo →
      ∃ l₀ ∈ P0.node.ac.locks, l₀.slot = l.slot ∧ LocalExtends L l.target l₀.target) ∧
    (P0.node.ac.voted < ((lo + 1 : Nat) : Int) → ((lo + 1 : Nat) : Int) ≤ L.node.ac.voted →
      ∃ q ∈ qs, q.kind = .voter ∧ lo ≤ q.slot ∧ (∀ l ∈ L.node.ac.locks, l.slot < lo →
        ∃ x, LocalExtends L l.target x ∧ AC.UnlockOk q.frame q.heads x) ∧
        ∃ st : Goldilocks.Store (params L).toParams (Header p.n),
          st.Reachable (epbsAC (params L)).genesisPayload ∧ BoundTree st.tree ∧
          q.frame = eraseFrame st.toFrame ∧ st.tree ⊆ L.node.fg.tree)

theorem oldLift_iff {lo : Nat} {P0 L : Local ep p} : OldLift lo P0 L ↔
    ∃ qs, L.node.ac.tallies = qs ++ P0.node.ac.tallies ∧
      (∀ l ∈ L.node.ac.locks, l.slot < lo →
        ∃ l₀ ∈ P0.node.ac.locks, l₀.slot = l.slot ∧ LocalExtends L l.target l₀.target) ∧
      (P0.node.ac.voted < ((lo + 1 : Nat) : Int) → ((lo + 1 : Nat) : Int) ≤ L.node.ac.voted →
        ∃ q ∈ qs, q.kind = .voter ∧ lo ≤ q.slot ∧ (∀ l ∈ L.node.ac.locks, l.slot < lo →
          ∃ x, LocalExtends L l.target x ∧ AC.UnlockOk q.frame q.heads x) ∧
          ∃ st : Goldilocks.Store (params L).toParams (Header p.n),
            st.Reachable (epbsAC (params L)).genesisPayload ∧ BoundTree st.tree ∧
            q.frame = eraseFrame st.toFrame ∧ st.tree ⊆ L.node.fg.tree) := Iff.rfl

theorem oldLift_refl (lo : Nat) (P0 : Local ep p) : OldLift lo P0 P0 :=
  ⟨[], rfl, fun l hl _ => ⟨l, hl, rfl, LocalExtends.refl _⟩,
    fun h₁ h₂ => absurd (lt_of_lt_of_le h₁ h₂) (lt_irrefl _)⟩

/-- `OldLift` composes when the store only grows. -/
private theorem OldLift.trans {lo : Nat} {P0 L U : Local ep p} (h₁ : OldLift lo P0 L)
    (h₂ : OldLift lo L U) (hT : L.node.fg.tree ⊆ U.node.fg.tree) : OldLift lo P0 U := by
  obtain ⟨qs, hqs, hmv, hun⟩ := h₁
  obtain ⟨qs', hqs', hmv', hun'⟩ := h₂
  refine ⟨qs' ++ qs, by rw [hqs', hqs, List.append_assoc], fun l hl hs => ?_, fun hP hU => ?_⟩
  · obtain ⟨l', hl', hs', hx'⟩ := hmv' l hl hs
    obtain ⟨l₀, h₀, hs₀, hx₀⟩ := hmv l' hl' (hs' ▸ hs)
    exact ⟨l₀, h₀, hs₀.trans hs', hx'.trans (hx₀.mono hT)⟩
  by_cases hL : ((lo + 1 : Nat) : Int) ≤ L.node.ac.voted
  · obtain ⟨q, hq, hk, hlq, hall, st, hr, hb, hf, hsub⟩ := hun hP hL
    refine ⟨q, List.mem_append_right _ hq, hk, hlq, fun l hl hs => ?_, st, hr, hb, hf,
      hsub.trans hT⟩
    obtain ⟨l', hl', hs', hx'⟩ := hmv' l hl hs
    obtain ⟨x, hx, hok⟩ := hall l' hl' (hs' ▸ hs)
    exact ⟨x, hx'.trans (hx.mono hT), hok⟩
  · obtain ⟨q, hq, h⟩ := hun' (lt_of_not_ge hL) hU
    exact ⟨q, List.mem_append_left _ hq, h⟩

/-- A change that keeps the locks and the guard and only prepends tallies. -/
private theorem oldLift_keep {lo : Nat} {L U : Local ep p} (hl : U.node.ac.locks = L.node.ac.locks)
    (hv : U.node.ac.voted = L.node.ac.voted) {qs : List (Tally (params L).n)}
    (ht : U.node.ac.tallies = qs ++ L.node.ac.tallies) : OldLift lo L U :=
  ⟨qs, ht, fun l h _ => ⟨l, hl ▸ h, rfl, LocalExtends.refl _⟩,
    fun h₁ h₂ => absurd (h₁.trans_le (hv ▸ h₂)) (lt_irrefl _)⟩

/-- A time of the window has slot `lo + 1` and is before its support cutoff. -/
private theorem window_slot (L : Local ep p) {lo : Nat} {t : Time}
    (h₁ : 4 * p.ΔAC * (lo + 1 : Nat) ≤ t) (h₂ : t < 4 * p.ΔAC * (lo + 1 : Nat) + 2 * p.ΔAC) :
    (params L).slot t = lo + 1 ∧
      t < (params L).ts ((params L).slot t) + 2 * (params L).Δ := by
  have hΔ : 0 < p.ΔAC := p.ΔAC_pos
  have h0 : 0 ≤ t := le_trans (by positivity) h₁
  have hlo : ((lo + 1 : Nat) : Int) ≤ (params L).slot t :=
    (ProtocolBlocks.ts_le_iff_le_slot (params L) h0 _).mp h₁
  have hhi : (params L).slot t ≤ lo + 1 :=
    slot_le_of_lt L (c := lo + 1) (by push_cast at h₂ ⊢; linarith)
  have hs : (params L).slot t = lo + 1 := by omega
  refine ⟨hs, ?_⟩
  rw [hs]
  exact h₂

/-- An AC call in the window is an `OldLift`. -/
private theorem oldLift_acCall {lo : Nat} {L U : Local ep p} (hn : AC.NodeChain L.node) {t : Time}
    (h₁ : 4 * p.ΔAC * (lo + 1 : Nat) ≤ t) (h₂ : t < 4 * p.ΔAC * (lo + 1 : Nat) + 2 * p.ΔAC)
    (c : (epbsAC (params L)).Call) (hc : c ≠ .restart)
    (hU : U.node = (Goldilocks.Node.acCall L.key L.node t c).1) : OldLift lo L U := by
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp hn
  obtain ⟨hsl, hcut⟩ := window_slot L h₁ h₂
  have hlo : lo ≤ (params L).slot t := by omega
  obtain ⟨qs, hqs, hmv, hun, hrise⟩ := AC.oldStep_iff.mp (AC.oldStep_step (lo := lo)
    (Ψ := Goldilocks.Node.frame L.node) (AC.erase_anchored hb) L.node.ac L.key c hc hlo hcut)
  have hfg : U.node.fg = L.node.fg := by rw [hU]; rfl
  have hac : U.node.ac = ((epbsAC (params L)).step L.key L.node.ac
    (Goldilocks.Node.frame L.node) t c).1 := by rw [hU]; rfl
  rw [← hac] at hqs hmv hun hrise
  have hloc {x y : Node} (hx : Extends (eraseFrame (Goldilocks.Node.frame L.node)) x y) :
      LocalExtends U x y := localExtends_iff.mpr
    (extends_of_erase (Ψ := Goldilocks.Node.frame L.node)
      (Φ := ⟨U.node.fg.tree, U.node.fg.F, ∅⟩) (fun X hX => by rw [hfg]; exact hX.1) hx)
  refine ⟨qs, hqs, fun l hl hs => ?_, fun hP hU => ?_⟩
  · obtain ⟨l₀, h₀, hs₀, hx₀⟩ := hmv l hl hs
    exact ⟨l₀, h₀, hs₀, hloc hx₀⟩
  · obtain ⟨q, hq, hk, hqs₀⟩ := hrise _ hP hU
    have hlq : lo ≤ q.slot := by omega
    obtain ⟨hf, hok⟩ := hun q hq hk
    refine ⟨q, hq, hk, hlq, fun l hl hs => ?_, L.node.fg, hr, hb, hf, hfg ▸ subset_rfl⟩
    obtain ⟨x, hx, hok⟩ := hok hlq l hl hs
    exact ⟨x, hloc hx, hf ▸ hok⟩

/-- **`OldLift` lifts through node events in the window of slot `lo + 1`.** -/
theorem oldLift_step (lo : Nat) (P0 : Local ep p) (ok : Object p.n → Prop) :
    NodeStepOn (ep := ep) ok
      (fun t => 4 * p.ΔAC * (lo + 1 : Nat) ≤ t ∧ t < 4 * p.ΔAC * (lo + 1 : Nat) + 2 * p.ΔAC)
      (OldLift lo P0) := by
  refine ⟨fun L U _ _ hq _ hn => ?_, fun L U _ _ hq _ hf ⟨tal, dec, rcp, inp, blk, ha⟩ => ?_,
    fun L m hn _ hq hG _ => ?_, fun L B hn _ hq hG hbind => ?_, fun L a hn _ hq _ => ?_,
    fun L t hn _ hq hG => ?_⟩
  · exact hq.trans (oldLift_keep (qs := []) (by rw [hn]) (by rw [hn]) (by rw [hn]; rfl))
      (by rw [hn])
  · exact hq.trans (oldLift_keep (by rw [ha]) (by rw [ha]) (by rw [ha])) (by rw [hf])
  · exact hq.trans (oldLift_acCall hn hG.1 hG.2 (.message m) nofun rfl) (fun _ h => h)
  · show OldLift lo P0 {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1}
    unfold Goldilocks.Node.onBlock
    split
    · exact hq
    split
    · exact hq
    · rename_i fg' hfg
      have hT : fg'.tree = insert B L.node.fg.tree :=
        (Goldilocks.Store.tree_grows _ _ _ L.node.fg (AC.nodeChain_iff.mp hn).1).1 B fg' hfg
      have hL : OldLift lo P0 {L with node := {L.node with fg := fg'}} :=
        hq.trans (oldLift_keep (qs := []) rfl rfl rfl) (hT.symm ▸ Set.subset_insert _ _)
      exact hL.trans (oldLift_acCall (AC.nodeChain_fgBlock hn hfg hbind) hG.1 hG.2 (.block B)
        nofun rfl) (fun _ h => h)
  · exact hq.trans (oldLift_keep (qs := []) rfl rfl rfl) ((Goldilocks.Store.tree_grows _ _ _
      L.node.fg (AC.nodeChain_iff.mp hn).1).2 a).ge
  · exact hq.trans (oldLift_acCall hn hG.1 hG.2 .tick nofun rfl) (fun _ h => h)

end Family

end Consensus.EpbsGoldilocks

end
