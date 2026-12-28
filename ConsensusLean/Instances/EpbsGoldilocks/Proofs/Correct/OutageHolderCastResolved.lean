module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # A ready holder's cast is resolved at a post-recovery read

The post-stop counterpart of `next_head_resolved`: a reader ready at
`u ∈ [t_m + 6Δ, t_m + 10Δ)`, with the stop `b₁` by `t_{m+1} − 3Δ`, holds every honest slot-`(m+1)`
HEAD above its finalized root, resolved in its slot-`(m+1)` ⊤ view at the read cut. The relay
deadlines are those of `PostStopService b₁`; every send involved is by `t_{m+1} + Δ`, so the
deadline from `max τ b₁` is the reader's update tick `t_m + 6Δ`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A ready holder's slot-`(m+1)` cast is resolved at a post-recovery read** (the post-stop
`next_head_resolved`, at the read's end cut). The reader is ready at `u` with its slot-`m` update
tick before `u` and `u < t_{m+1} + 6Δ`; the stop is by `t_m + Δ`. A seat of slot `m + 1` ready at
its HEAD duty and honest through the update casts a ballot; when every such cast is above a node
`a` that the read frame holds above its finalized root, the ballot is in the read's slot-`(m+1)`
⊤ support. -/
theorem holder_cast_resolved_at_read (hclean : CleanRun r) {b₁ : Time}
    (post : PostStopService r b₁) {y : V} {m : Nat} {u : Time}
    (hb : b₁ ≤ 4 * r.1.ΔAC * m + r.1.ΔAC) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u ≤ updateTime r m + 4 * r.1.ΔAC) {a : Node}
    (hFa : Extends (Goldilocks.Node.frame
        (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).node)
      ⟨(Goldilocks.Node.frame
        (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).node).F.root, .pending⟩ a)
    {k' : Fin (Fintype.card V)} (hseat : k' ∈ r.2.sel (.c1 (m + 1)))
    (hrd : r.2.point.Ready (5 * r.1.ΔAC) (r.2.key k')
      (4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + r.1.ΔAC))
    (hhd : r.2.point.HonestAt (r.2.key k') (updateTime r m))
    (carry : ∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i → v.signer = k' →
      v.slot = m + 1 → RunExtends r a v.target) :
    let L := Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)
    ∃ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i ∧ v.signer = k' ∧
      v.slot = m + 1 ∧
      v ∈ (L.node.ac.headView (Goldilocks.Node.frame L.node) (m + 1) ⊤).support := by
  intro L
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  set K := ((epbsSystem ep V).trace r).endCut u with hKdef
  have hKl : K ≤ r.2.events.length :=
    Nat.findGreatest_le (P := fun n => r.2.cutTime n ≤ u) r.2.events.length
  have hKu : r.2.cutTime K ≤ u := cutTime_endCut_le hv hy.1
  obtain ⟨g, hk, hjoin⟩ := update_tick hv hy hdu hud
  have hgl : g < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have hgK : g < K := by
    refine Nat.lt_of_succ_le (Nat.le_findGreatest (m := g + 1) hgl ?_)
    change r.2.cutTime (g + 1) ≤ u
    simp only [Model.Run.cutTime, hk]
    exact hdu
  have hcutK : HonestCut r y K := ⟨hKl, fun hf => hy.2.2.1 (r.2.faultyAt_mono hKu hf)⟩
  have hcutg : HonestCut r y g := by
    refine ⟨hgl.le, fun hf => hy.2.2.1 (r.2.faultyAt_mono ?_ hf)⟩
    have h1 := hl.cutTime_mono g (g + 1) (Nat.le_succ g) hgl
    have h2 : r.2.cutTime (g + 1) = updateTime r m := by
      simp only [Model.Run.cutTime, hk]; rfl
    exact h1.trans (h2.le.trans hdu)
  -- the cast
  have hth : 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + r.1.ΔAC ≤ r.2.horizon := by
    refine le_trans ?_ (hdu.trans hy.2.1); unfold updateTime; push_cast; linarith
  obtain ⟨v, i, hE, hsg, hvm⟩ :=
    ready_seat_casts r hv hseat (le_add_of_nonneg_right zero_le_one) hrd hth
  have hva := carry v i hE hsg hvm
  have hFK : RunExtends r ⟨(Reads.atCut r y K).node.fg.F.root, .pending⟩ a :=
    runExtends_of_honestCut hv hcutK hFa
  have hFg : RunExtends r ⟨(Reads.atCut r y g).node.fg.F.root, .pending⟩ a :=
    (finalized_pending_runExtends hv hclean.2 hgK.le hcutK).trans hFK
  exact ⟨v, i, hE, hsg, hvm, (next_head_resolved hclean (post.toService _)
    (hb.trans (by linarith)) hk hy hdu hud hjoin hgK.le hKl hKu hFg hFK hE hvm (hsg ▸ hhd) hva).1⟩

end Consensus.EpbsGoldilocks

end
