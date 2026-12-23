module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Adopt
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Batch
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Later
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload)
open ProtocolBlocks

section
variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {law : OnBlockLaw sp.toParams (Payload sp.n)} {labels : RunTrace.EventLabels (goldilocksNode sp)}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State} {ΔF a κ b : Time}
  {y : Fin sp.n} {i s : Nat} {ℓ : ACLabel (goldilocksNode sp)}

/-- The view that the confirmation of slot `s` counts. -/
noncomputable def updateView (A : AC.ACState sp.n) (Φ : AC.Frm sp.n (List (FG.Att sp.n)))
    (s : Nat) : AC.View sp.n :=
  ⟨{v | v ∈ A.pool s}, {v | v ∈ A.pool s ∧
    AC.resolutionTime A Φ v < AC.ETime.of (sp.ts s + 2 * sp.Δ)}⟩

/-- **The confirmation is at or above every block of the frame that all honest votes of the slot
extend**, when these votes are above the reader's finalized block. -/
theorem ServedUpdate.confirms_above
    (U : ServedUpdate law labels proposer dg H tr ini ΔF a κ b y i s ℓ)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hcount : (K.committee s ∩ (H (tr.time i))ᶜ).ncard < (VotersAt tr H s (tr.time i)).ncard)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hPt : P ∈ ℓ.frame.tree)
    (hext : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) :
    ∃ D, AC.getConfirmation sp (tr.projAC.state y i) ℓ.frame s = some D ∧ ℓ.frame.Anc P D := by
  obtain ⟨hΦ, hHB⟩ := frameIn_at U.run U.acRun U.honest U.at_.1
  have hU := U.local_run.coherent
  have hFP := hΦ.rooted.2 P hPt
  let V := updateView (sp := sp) (tr.projAC.state y i) ℓ.frame s
  have hsub : V.support ⊆ V.votes := fun _ h => h.1
  have hslot := state_pool_slot_at U.run U.acRun U.honest s
  -- every honest voter counts for `P`
  have hsupp : VotersAt tr H s (tr.time i) ⊆ AC.supporters ℓ.frame V s P := by
    intro x hx
    obtain ⟨hxd, j, e, hv, hes⟩ := votersAt_iff.mp hx
    obtain ⟨Hd, hHd, hHdr, hPH⟩ := hext x j e hv hes
    obtain ⟨hQ, hpool, hres⟩ := U.vote_arrives hv hxd hes hHd hHdr.symm ((hFP.mono hHB).trans hPH)
    obtain ⟨hx, ℓx, hc, he⟩ := hVoteAt_iff.1 hv
    refine ⟨?_, e.msg, ⟨hpool, hres⟩, (castAt_spec_at U.run U.acRun hx ⟨hc, he⟩).1,
      by exact_mod_cast hes, Hd, hQ, hHdr, Frame.anc_tree_of_anc_U hU hΦ hHB hPt hPH hQ⟩
    rintro ⟨v, hv1, w, hw1, hne, hvx, hwx⟩
    obtain ⟨j1, -, e1, he1, rfl⟩ := pool_vote_at U.run U.acRun U.honest hv1 (hvx ▸ hxd)
    obtain ⟨j2, -, e2, he2, rfl⟩ := pool_vote_at U.run U.acRun U.honest hw1 (hwx ▸ hxd)
    rw [hvx] at he1
    rw [hwx] at he2
    exact hne (congrArg (·.msg) (one_vote_per_slot_at U.run U.acRun he1 he2
      ((hslot _ hv1).trans (hslot _ hw1).symm)).2)
  -- all other voters are faulty seats
  have hvot : AC.voters V.votes ⊆
      VotersAt tr H s (tr.time i) ∪ (K.committee s ∩ (H (tr.time i))ᶜ) := by
    rintro w ⟨v, hv, rfl⟩
    by_cases hw : v.val ∈ H (tr.time i)
    · obtain ⟨j, -, e, he, rfl⟩ := pool_vote_at U.run U.acRun U.honest hv hw
      exact Or.inl (votersAt_iff.mpr ⟨hw, j, e, he, hslot _ hv⟩)
    · exact Or.inr ⟨hKB.hP.1 _ y U.honest i (fun k hk => U.run.time_mono hk.le) s v hv, hw⟩
  have h1 := (Set.ncard_le_ncard hvot (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have h2 := Set.ncard_le_ncard hsupp (Set.toFinite _)
  let S := {B | B ∈ ℓ.frame.tree ∧ ℓ.frame.Anc ℓ.frame.F B ∧
    (AC.voters V.votes).ncard < 2 * (AC.supporters ℓ.frame V s B).ncard}
  have hS : S ⊆ ℓ.frame.tree := fun _ h => h.1
  have hP : P ∈ S := ⟨hPt, hFP, by omega⟩
  obtain ⟨D, hD⟩ := AC.exists_deepest hΦ hS ⟨P, hP⟩
  exact ⟨D, hD, AC.anc_deepest hΦ hS (fun B hB C hC =>
    AC.majority_chain sp _ ℓ.frame V s B C hΦ hsub hB.1 hC.1 hB.2.2 hC.2.2) hD P hP⟩

end

/-- Selected execution supplies the cut-local confirmation certificate from finite
service and committee bounds: above `Σ.F`, a block extended by every honest vote
of the update's slot is extended by the update's confirmation. -/
theorem update_confirms_extended_from
    {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State} {ΔF a κ b : Time}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (_hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {i s : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time i))
    (hu : AC.UpdateAt tr.projAC y i s ℓ) (hb : tr.time i ≤ b) (hσ₀ : σ₀ ≤ s)
    (ha : a ≤ sp.ts s) (hκ : a + κ ≤ sp.ts s + 2 * sp.Δ)
    (hFP : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F P)
    (hext : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) :
    ∃ D, AC.getConfirmation sp (tr.state y i).ac ℓ.frame s = some D ∧
      Anc (tr.HonestBlocksAt H) P D := by
  have hΔ := sp.toParams.hΔ
  have ht : tr.time i = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have U : ServedUpdate law labels proposer dg H tr ini ΔF a κ b y i s ℓ :=
    ⟨run, acRun, hsync, hy, hu, by linarith, ha, hκ⟩
  have hcount := faults_lt_voters run calendar acRun hKB hBK hσ₀
    (show sp.ts s + sp.Δ ≤ tr.time i by linarith) hb (by linarith)
  have hFr := frame_of_projAC_at run hy hu.1
  obtain ⟨hΦ, hHB⟩ := frameIn_at run acRun hy hu.1
  -- the frame holds `P`, since it holds the target of an honest vote above it
  have hPt : P ∈ ℓ.frame.tree := by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt hcount).ne'
    obtain ⟨hxd, j, e, hv, hes⟩ := votersAt_iff.mp hx
    obtain ⟨Hd, hHd, hHdr, hPH⟩ := hext _ j e hv hes
    have hQ := (U.vote_arrives hv hxd hes hHd hHdr.symm (by rw [hFr]; exact hFP.trans hPH)).1
    have pre : ∀ k < i, tr.time k ≤ tr.time i := fun k hk => run.time_mono hk.le
    rw [hFr] at hQ ⊢
    have hPfg : P ∈ (tr.state y i).fg.tree := by
      by_cases heq : P = Hd
      · exact heq ▸ hQ.1
      · exact (Goldilocks.Anc.mem (store.lift_anc y i _ (run.time_nonneg i) hb pre hy P Hd hPH hQ.1)
          heq).1
    exact ⟨hPfg, store.lift_anc y i _ (run.time_nonneg i) hb pre hy _ _ hFP hPfg⟩
  obtain ⟨D, hD, hPD⟩ := U.confirms_above hKB hcount hPt hext
  exact ⟨D, projAC_state_at run hy ▸ hD, hPD.mono hHB⟩

/-- Selected execution supplies the cut-local adoption certificate from finite
service and committee bounds. The majority and record proof remains in `Adopt`. -/
theorem update_adopts_extended_from
    {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State} {ΔF a κ b : Time}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {i s : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time i))
    (hu : AC.UpdateAt tr.projAC y i s ℓ) (hb : tr.time i ≤ b) (hσ₀ : σ₀ ≤ s)
    (ha : a ≤ sp.ts s) (hκ : a + κ ≤ sp.ts s + 2 * sp.Δ)
    (hFc : Compatible (tr.HonestBlocksAt H) P (tr.state y i).fg.F)
    (hext : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    (hnv : ∀ C, AC.getConfirmation sp (tr.state y i).ac ℓ.frame s = some C →
      ¬ AC.conflictsWithLock sp (tr.state y i).ac.locks ℓ.frame (tr.time i) C) :
    Anc (tr.HonestBlocksAt H) P (tr.state y (i + 1)).fg.F ∨
      ∃ E ∈ ℓ.frame.tree, E.root = (tr.state y (i + 1)).ac.latestConfirmed ∧
        Anc (tr.HonestBlocksAt H) P E := by
  rcases hFc with hPF | hFP
  · exact Or.inl (hPF.trans (store.F_mono y (i + 1) _ (run.time_nonneg i) hb
      (fun k hk => run.time_mono (by omega)) hy i (Nat.le_succ i)))
  obtain ⟨D, hC, hPD⟩ := update_confirms_extended_from run calendar acRun hU store hsync hKB
    hBK hy hu hb hσ₀ ha hκ hFP hext
  exact Or.inr (update_adopts_confirmation_at run hy hu hC (hnv D hC) hPD)

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
