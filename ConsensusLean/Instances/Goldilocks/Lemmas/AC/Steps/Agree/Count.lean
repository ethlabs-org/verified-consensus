module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Writer
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks AC: an honest voter counts every vote an honest proposal declares

For an honest proposer `p` of slot `s + 1` proposing at `t_{s+1}` and an honest voter `y`
casting its slot-`(s+1)` vote at the deadline, under `Sync[t_s, t_{s+1}]`: every vote of `p`'s
slot-`s` pool
(the declared head votes of the proposal) should be counted at the vote's read point
(`ShouldCountDeclaredVote`: `y` holds it, or two distinct votes of its validator). This is the
exact-or-pair condition at the cast that the merged view needs to reproduce the proposal's view.

The proposer admitted each such vote at a time in `[t_s, t_{s+1}]` and forwarded it, so
`Sync` delivers it to `y` strictly before the deadline vote, and admission leaves it, or a pair
of its validator, in `y`'s pool (`sync_forward`); pools only grow up to the read point.
Early casts instead select a current-slot head by construction and need not count every
declared vote.

`count_declared_of_sync`, and the service-window form
`count_declared_of_window_before`. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}

/-- The state before a cast's call holds no slot-`σ` vote that the read point lacks. -/
private theorem state_pool_sub_readPoint {ini}
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n} (hy : y ∈ H) {j : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP} (hc : CastAt tr y j ℓ e) (σ : Nat) :
    (tr.state y j).pool σ ⊆ e.readPoint.pool σ := by
  intro x hx
  rw [(voteBranchAt_input hr hy (voteBranchAt_of_castAt hr hy hc)).1, votePoint_pool]
  cases ℓ.call with
  | message m => exact (optimistic_pool_eq _ _ _).symm ▸ (grows_admitVote _ _ _).mem hx
  | block B => exact (optimistic_pool_eq _ _ _).symm ▸ hx
  | _ => exact hx

/-- The core: the deadline case from the delivery of the
proposer's forwarded admissions, given by `hdeliver` for the admissions inside `[t_s, t_{s+1}]`. -/
private theorem count_declared_core {ini}
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {s : Nat} {p y : Fin sp.n} {i j : Nat}
    {ℓy : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP} (hp : p ∈ H) (hy : y ∈ H)
    (hti : tr.time i = sp.ts (s + 1 : Nat)) (hc : CastAt tr y j ℓy e) (hes : e.msg.slot = s + 1)
    (hdeadline : tr.time j = sp.ts (s + 1 : Nat) + sp.Δ)
    (hdeliver : ∀ k v, tr.SendOrAdmit p k v → sp.ts s ≤ tr.time k →
      tr.time k ≤ sp.ts (s + 1 : Nat) → (∀ k' ≤ j, tr.RestartAt y k' → tr.time k' ≤ tr.time k) →
      tr.time k + sp.Δ ≤ tr.time j → (∀ t, tr.time k ≤ t → t < tr.time k + sp.Δ →
        (sp.slot t : Int) - 1 ≤ v.slot ∧ v.slot ≤ sp.slot t) →
      v ∈ (tr.state y j).pool v.slot ∨ v.val ∈ equivocators {w | w ∈ (tr.state y j).pool v.slot}) :
    ∀ v ∈ (tr.state p i).pool s, ShouldCountDeclaredVote sp e.readPoint v := by
  intro v hv
  have hts : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  obtain ⟨-, hsl, hjoin, -⟩ := castAt_spec hr hy hc
  obtain rfl : v.slot = s := state_pool_slot sp hr hini hp i s v hv
  -- the vote at `t_{s+1} + Δ`: the proposer's admission reached the voter
  obtain ⟨k, hki, hsend, -, hslk⟩ := pool_origin_sent hr hini hp i v hv
  have htk : tr.time k ≤ sp.ts (v.slot + 1 : Nat) := (hr.time_mono hki.le).trans hti.le
  have hsk : sp.ts v.slot ≤ tr.time k :=
    (ts_le_iff_le_slot sp (hr.time_nonneg k) v.slot).2 (by exact_mod_cast hslk)
  have hrsy : ∀ k' ≤ j, tr.RestartAt y k' → tr.time k' ≤ tr.time k := by
    intro k' hk' hr'
    have h := ((joined_awake sp) FGP H U tr hr y hy j ℓy hc.1 (by
      unfold joined at hjoin ⊢
      rwa [restartTime_of_castAt hr hy hc])).2 k' hk' hr'
    rw [← hsl, hes, Nat.cast_succ, add_sub_cancel_right] at h
    exact h.trans hsk
  refine backed_mono (P := {w | w ∈ (tr.state y j).pool v.slot})
    (Q := {w | w ∈ e.readPoint.poolAt v.slot}) (fun w hw => ?_)
    (hdeliver k v hsend hsk htk hrsy (by linarith) (slot_window_of_forward (hr.time_nonneg k) hsk
      le_rfl (by linarith only [htk, hts, sp.toParams.hΔ])))
  simpa using state_pool_sub_readPoint hr hy hc _ hw

set_option linter.unusedVariables false in
/-- **Every vote an honest proposal declares is counted at an honest slot-`(s+1)` vote** under
`Sync[t_s, t_{s+1}]`. -/
theorem count_declared_of_sync {ini} (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y))
    {s : Nat} {p y : Fin sp.n} {i j : Nat}
    {ℓp ℓy : ACLabel (goldilocksAC sp FGP)} {pay : Payload sp.n} {e : Em sp FGP}
    (hp : p ∈ H) (hy : y ∈ H)
    (hprop : ProposalAt tr p i ℓp pay) (hti : tr.time i = sp.ts (s + 1 : Nat))
    (hc : CastAt tr y j ℓy e) (hes : e.msg.slot = s + 1)
    (hP : ∃ P ∈ ℓy.frame.tree, P.slot = s + 1 ∧ P.acPayload = pay)
    (hdeadline : tr.time j = sp.ts (s + 1 : Nat) + sp.Δ)
    (hsync : SyncAC (goldilocksAC sp FGP) H U (sp.ts s) (sp.ts (s + 1 : Nat)) tr) :
    ∀ v ∈ (tr.state p i).pool s, ShouldCountDeclaredVote sp e.readPoint v := by
  exact count_declared_core hr hini hp hy hti hc hes hdeadline
    fun k v hsend hsk hkb hrs hdl hslot =>
      sync_forward hr hsync hp hsend hsk hkb hy hc.1 hrs hdl hslot

set_option linter.unusedVariables false in
/-- **Every vote an honest proposal declares is counted at an honest slot-`(s+1)` vote** under
the source service window `[a, b]` with `a ≤ t_s` and the vote at or before `b` (with the unlock
given). -/
theorem count_declared_of_window_before {ini}
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {s : Nat} {p y : Fin sp.n} {i j : Nat}
    {ℓp ℓy : ACLabel (goldilocksAC sp FGP)} {pay : Payload sp.n} {e : Em sp FGP}
    (hp : p ∈ H) (hy : y ∈ H)
    (hprop : ProposalAt tr p i ℓp pay) (hti : tr.time i = sp.ts (s + 1 : Nat))
    (hc : CastAt tr y j ℓy e) (hes : e.msg.slot = s + 1)
    (hP : ∃ P ∈ ℓy.frame.tree, P.slot = s + 1 ∧ P.acPayload = pay)
    (hdeadline : tr.time j = sp.ts (s + 1 : Nat) + sp.Δ)
    {a b : Time} (hsync : ServiceWindowBefore H U a b tr) (ha : a ≤ sp.ts s)
    (hjb : tr.time j ≤ b) :
    ∀ v ∈ (tr.state p i).pool s, ShouldCountDeclaredVote sp e.readPoint v := by
  exact count_declared_core hr hini hp hy hti hc hes hdeadline
    fun k v hsend hsk _ hrs hdl hslot => sync_window_before_forward hr hsync hp hsend
      (ha.trans hsk) (hdl.trans hjb) hy hc.1 hrs hdl hslot

end Consensus.Goldilocks.AC

end
