module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Heights
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Steps

public section

namespace Consensus.Goldilocks.Generic

open Classical in
/-- **The seed height.** A seed above the snapshot floor raises a mature later proposal `X`, whose
parent `Pr` extends it, another height, when the validators honest at `d` pass the test of `Pr`'s
chain. Their reports by `c` either expose an already higher parent or supply target-only rows for
the proposal. No predecessor finality field is needed. -/
theorem seed_height_of_reports {P : Params} {A : NodeAC P}
    {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time} (G : HeldStoreGeometry b tr H)
    {c d : Time} (hcb : c ≤ b)
    {p : Fin P.n} {k : Nat} {t : Time} {Q Pr : A.Blk} {h : Nat}
    (ht : 0 ≤ t) (htb : t ≤ b) (hk : ∀ q < k, tr.time q ≤ t) (hp : p ∈ H t)
    (hQ : Q ∈ (tr.state p k).fg.tree)
    (hQPr : (tr.state p k).fg.Anc Q Pr)
    (hhigh : h + 1 ≤ ((tr.state p k).fg.σ Q.root).h)
    {X : FG.FGBlock P.n} {s' : FG.ChainState P.n}
    (hstep : P.fg.stateTransition ((tr.state p k).fg.σ Pr.root) X = some s')
    (hpass : P.quorum.On (((tr.state p k).fg.σ Pr.root).chain ++ [X])
      (Finset.univ.filter (· ∈ H d)))
    (hcover :
      (∀ z ∈ H d, ∃ r R, ReportAt tr z r R ∧ tr.time r ≤ c ∧
        z ∈ H (tr.time r) ∧ R ∈ (tr.state z r).fg.tree ∧
        Anc (tr.HonestBlocksAt H) Q R) ∨
      ∃ z r R, ReportAt tr z r R ∧ tr.time r ≤ c ∧ z ∈ H (tr.time r) ∧
        R ∈ (tr.state z r).fg.tree ∧ Anc (tr.HonestBlocksAt H) Q R ∧
        ((tr.state z r).fg.σ Q.root).h < ((tr.state z r).fg.σ R.root).h)
    (htime : ∀ r, 0 ≤ tr.time r)
    (hmono : ∀ r, ∀ q < r, tr.time q ≤ tr.time r)
    (hcross : ∀ z r R, ReportAt tr z r R → tr.time r ≤ c → z ∈ H (tr.time r) →
      R ∈ (tr.state z r).fg.tree → Anc (tr.HonestBlocksAt H) Q R →
      ((tr.state z r).fg.σ Q.root).h < ((tr.state z r).fg.σ R.root).h →
      ((tr.state p k).fg.σ Q.root).h < ((tr.state p k).fg.σ Pr.root).h)
    (hrows : ∀ T ∈ (tr.state p k).fg.tree,
      T.root = ((tr.state p k).fg.σ Q.root).Th → (tr.state p k).fg.Anc T Q →
      ((tr.state p k).fg.σ T.root).h = ((tr.state p k).fg.σ Q.root).h →
      ((tr.state p k).fg.σ T.root).Th = T.root →
      ((tr.state p k).fg.σ Pr.root).h = ((tr.state p k).fg.σ Q.root).h →
      ∀ z ∈ H d, ∀ r R, ReportAt tr z r R → tr.time r ≤ c → z ∈ H (tr.time r) →
      R ∈ (tr.state z r).fg.tree → Anc (tr.HonestBlocksAt H) T R →
      ((tr.state z r).fg.σ R.root).h = ((tr.state p k).fg.σ T.root).h →
      z ∈ ((tr.state p k).fg.σ Pr.root).prog ∨ ∃ a ∈ X.atts,
        a.val = z ∧ a.h = ((tr.state p k).fg.σ Pr.root).h ∧ a.T = ((tr.state p k).fg.σ Pr.root).Th)
    (hage : ((tr.state p k).fg.σ Pr.root).h = ((tr.state p k).fg.σ Q.root).h →
      ((tr.state p k).fg.σ Pr.root).ThSlot + P.fg.δt ≤ X.slot) :
    h + 2 ≤ s'.h := by
  classical
  have hle := (G.height p k t ht htb hk hp Q Pr hQPr).1
  apply Nat.le_trans (m := ((tr.state p k).fg.σ Q.root).h + 1) (by omega)
  by_cases heq : ((tr.state p k).fg.σ Pr.root).h = ((tr.state p k).fg.σ Q.root).h
  · refine heq ▸ (P.fg.cross_of_progress hstep
      (P.fg.quorum.on_mono (fun z hz => Store.mem_foldl_prog_of ?_) hpass) (hage heq)).ge
    replace hz : z ∈ H d :=
      ((Finset.mem_filter (p := fun y => y ∈ H d) (s := Finset.univ)).1 hz).2
    have reportHeight z r R (hrb : tr.time r ≤ c) (hzr : z ∈ H (tr.time r))
        (hR : R ∈ (tr.state z r).fg.tree) (hQR : Anc (tr.HonestBlocksAt H) Q R) :
        ((tr.state p k).fg.σ Q.root).h ≤ ((tr.state z r).fg.σ R.root).h := by
      have ha := G.lift_anc z r (tr.time r) (htime r) (hrb.trans hcb) (hmono r) hzr Q R hQR hR
      have hQr : Q ∈ (tr.state z r).fg.tree := by
        by_cases he : Q = R
        · exact he ▸ hR
        · exact (Anc.mem ha he).1
      have shared := G.shared_state p k t z r (tr.time r) ht htb hk hp
        (htime r) (hrb.trans hcb) (hmono r) hzr Q hQ hQr
      rw [congrArg FG.ChainState.h shared]
      exact (G.height z r (tr.time r) (htime r) (hrb.trans hcb) (hmono r) hzr Q R ha).1
    have noCross z r R (hr : ReportAt tr z r R) (hrb : tr.time r ≤ c)
        (hzr : z ∈ H (tr.time r)) (hR : R ∈ (tr.state z r).fg.tree)
        (hQR : Anc (tr.HonestBlocksAt H) Q R)
        (hlt : ((tr.state z r).fg.σ Q.root).h < ((tr.state z r).fg.σ R.root).h) : False := by
      have := hcross z r R hr hrb hzr hR hQR hlt
      omega
    rcases hcover with hall | ⟨z, r, R, hr, hrb, hzr, hR, hQR, hlt⟩
    · obtain ⟨r, R, hr, hrb, hzr, hR, hQR⟩ := hall z hz
      obtain ⟨⟨T, hT, hTr, hTQ, hTh, hTe⟩, _⟩ := G.entry p k t ht htb hk hp Q hQ
      have hsub : (tr.state p k).fg.tree ⊆ tr.HonestBlocksAt H :=
        fun W hW => ⟨p, k, t, ht, hk, hp, hW⟩
      have hTR : Anc (tr.HonestBlocksAt H) T R :=
        (hTQ.mono hsub).trans hQR
      apply hrows T hT hTr hTQ hTh (hTe.trans hTr.symm) heq z hz r R hr hrb hzr hR hTR
      have ha := G.lift_anc z r (tr.time r) (htime r) (hrb.trans hcb) (hmono r) hzr Q R hQR hR
      have hQr : Q ∈ (tr.state z r).fg.tree := by
        by_cases he : Q = R
        · exact he ▸ hR
        · exact (Anc.mem ha he).1
      have shared := G.shared_state p k t z r (tr.time r) ht htb hk hp
        (htime r) (hrb.trans hcb) (hmono r) hzr Q hQ hQr
      have lower := reportHeight z r R hrb hzr hR hQR
      have upper : ((tr.state z r).fg.σ R.root).h ≤ ((tr.state p k).fg.σ Q.root).h := by
        by_contra hn
        apply noCross z r R hr hrb hzr hR hQR
        rw [← congrArg FG.ChainState.h shared]
        omega
      omega
    · exact (noCross z r R hr hrb hzr hR hQR hlt).elim
  · rcases (Store.step_fields hstep).1 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

end Consensus.Goldilocks.Generic
end
