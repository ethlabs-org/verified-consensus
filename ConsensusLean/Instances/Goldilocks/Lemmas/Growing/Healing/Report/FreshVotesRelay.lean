module
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesLocal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Warm-frame relay from a historical honest acceptance

The sender's acceptance is retained at its own cut; service remains owed after compromise.
Only the receiver's execution is retained through the receiving call.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}
variable {hold : Time}

/-- Membership in an honest call frame comes from genesis or an earlier honest acceptance. -/
theorem frame_block_acceptance_at {ini}
    (rc : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {x : Fin sp.n} {q : Nat}
    (hx : x ∈ H (tr.time q)) {ell : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt x q ell) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB : B ∈ ell.frame.tree) :
    B = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∨
      ∃ k < q, x ∈ H (tr.time k) ∧ tr.AcceptAt x k B := by
  have hd := rc.time_nonneg q
  have ht : B ∈ ((tr.upTo (tr.time q)).state x q).fg.tree := by
    rw [RunTrace.upTo_state_of_le rc.time_mono le_rfl]
    rw [(rc.cutLaw x q _ (Compose.projAC_callAt.mp hc) hx).1] at hB
    exact hB.1
  rcases Compose.tree_cases (rc.upTo hd).toLocalRun hx ht with hg | ⟨k, hk, ha⟩
  · exact Or.inl hg
  · exact Or.inr ⟨k, hk, rc.antitone (rc.time_mono hk.le) hx,
      ((RunTrace.upTo_acceptAt _).mp ha).2⟩

/-- The AC relay preserves the post-GST deadline after sender compromise. -/
theorem accepted_relay_before_at
    (rc : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {g ΔF b : Time}
    (hsvc : ResetService tr H g ΔF b hold) (hnr : NoRestartAfter tr H (gbar g))
    {x y : Fin sp.n} {i j : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hx : x ∈ H (tr.time i)) (ha : tr.projAC.AcceptAt x i B)
    (hgi : gbar g ≤ tr.time i) (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y j ell)
    (hij : tr.time i + sp.Δ ≤ tr.time j)
    (hFB : Anc (tr.HonestBlocksAt H) ell.frame.F B) :
    ∃ k ≤ j, tr.projAC.AcceptAt y k B ∧ tr.time k < tr.time i + sp.Δ := by
  have hbound : ∀ k ≤ j, tr.projAC.deadline y k (tr.time i) ≤ tr.time i + sp.Δ := by
    intro k hkj
    have h := Compose.ac_deadline_le_of_restarts (T := tr.projAC) (c := k)
      (fun r hrk hrs => hnr y r (rc.antitone (rc.time_mono (hrk.trans hkj)) hy)
        (Compose.projAC_restartAt.mp hrs)) (tr.time i)
    change _ ≤ max (tr.time i) (gbar g) + sp.Δ at h
    rwa [max_eq_left hgi] at h
  obtain ⟨k, hkj, hak, hkt⟩ := (hsvc.toAC.syncACAt rc le_rfl).2 x i B hx ha
    ((AC.le_gbar g).trans hgi) le_rfl y j ell hy hc ((hbound j le_rfl).trans hij) hFB
  exact ⟨k, hkj, hak, hkt.trans_le (hbound k hkj)⟩

/-- A historical frame block relays into a later frame through honest acceptance. -/
theorem frame_relay_before_at {ini}
    (rc : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time}
    (hsvc : ResetService tr H g ΔF b hold)
    (hcatch : CatchRun tr H g (2 * sp.Δ))
    {x y : Fin sp.n} {q j : Nat} (hx : x ∈ H (tr.time q)) (hy : y ∈ H (tr.time j))
    (hnr : ∀ r ≤ j, tr.RestartAt y r → tr.time r ≤ gbar g)
    {ellx elly : ACLabel (goldilocksNode sp)}
    (hcx : tr.projAC.CallAt x q ellx) (hcy : tr.projAC.CallAt y j elly)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ ellx.frame.tree)
    (hg : gbar g + 2 * sp.Δ ≤ tr.time j)
    (hq : tr.time q + sp.Δ ≤ tr.time j)
    (hF : Anc (tr.HonestBlocksAt H) elly.frame.F B) : B ∈ elly.frame.tree := by
  have hU := Compose.Growing.honestBlocksAt_coherent rc hnc
  have hΔ := sp.toParams.hΔ
  rcases Compose.Growing.frame_anc_accepted_at rc hnc hx hcx hB .refl with hgB | ⟨k, hkq, ha⟩
  · obtain ⟨hΦ, hsub⟩ := Compose.Growing.frameIn_at rc hnc hy hcy
    have hBF := (Compose.Growing.honestAt_genesis_anc rc (hsub hΦ.rooted.1)).2
    rw [← Compose.Growing.honestAt_eq_genesis rc hU
      ((Compose.Growing.frameIn_at rc hnc hx hcx).2 hB) hgB] at hBF
    exact Anc.antisymm hU hF hBF ▸ hΦ.rooted.1
  have hxk := rc.antitone (rc.time_mono hkq) hx
  have hkj : tr.time k + sp.Δ ≤ tr.time j := by linarith [rc.time_mono hkq]
  obtain ⟨a, haj, ha'⟩ : ∃ a ≤ j, tr.projAC.AcceptAt y a B := by
    by_cases hnew : gbar g ≤ tr.time k
    · have hdl : tr.projAC.deadline y j (tr.time k) ≤ max (tr.time k) (gbar g) + sp.Δ :=
        Compose.ac_deadline_le_of_restarts
          (fun r hr hrs => hnr r hr (Compose.projAC_restartAt.mp hrs)) _
      rw [max_eq_left hnew] at hdl
      obtain ⟨a, haj, ha', -⟩ := (hsvc.toAC.syncACAt rc le_rfl).2 x k B hxk ha
        ((AC.le_gbar g).trans hnew) le_rfl y j elly hy hcy (hdl.trans hkj) hF
      exact ⟨a, haj, ha'⟩
    · obtain ⟨a, haj, ha', -⟩ := Consensus.Goldilocks.Growing.LocalRun.acCatchAt rc.toLocalRun
        hcatch hxk ha (not_le.mp hnew) hy hcy hg hF
      exact ⟨a, haj, ha'⟩
  exact Compose.Growing.mem_tree_of_acceptAt_at rc hnc hy ha' haj hcy hF

end Consensus.Goldilocks.Healing.Growing

end
