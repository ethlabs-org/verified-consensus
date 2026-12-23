module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents

public section

/-! # Goldilocks under `Sleepy`: what an origin's writer did with its counted votes

Over an AC trace: an honest node's frames are closed under its acceptances (`frame_anc_accepted`),
and the writer of a result (`result_writer`) or of an optimistic selection
(`optimistic_writer_votes`) of label `s` admitted each counted vote (so forwarded it) and accepted
its head (so relayed it) before `t_s + 2Δ`. The transports to the next voters (`AC.CarryAt`) read
these facts. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote)

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {T : AC.GTrace sp FGP}

/-- **Frames are closed under acceptance**: every ancestor (inside `U`) of a block of an honest
node's frame at a call is genesis or was accepted by the node at that call or an earlier one. -/
theorem frame_anc_accepted
    {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    {y : Fin sp.n} (hy : y ∈ H) :
    ∀ i (ℓ : ACLabel (AC.goldilocksAC sp FGP)), T.CallAt y i ℓ → ∀ B ∈ ℓ.frame.tree, ∀ X,
      Anc U X B → X.root = sp.genesisRoot ∨ ∃ k ≤ i, T.AcceptAt y k X := by
  intro i ℓ hc B hB X hX
  have hU := hr.coherent
  obtain ⟨G, hGU, hGr, hGp⟩ := AC.genesis_mem_of_call sp hr hy i ℓ hc
  induction hX using Relation.ReflTransGen.head_induction_on with
  | refl => exact AC.frame_accepted hr hy i hc B hB
  | @head X Y hXY _ ih =>
    rcases ih with hg | ⟨k, hk, ℓk, hck, hb⟩
    · obtain rfl := hU.1 hXY.2.1 hGU (hg.trans hGr.symm)
      exact absurd (hXY.2.2.symm.trans hGp) (Option.some_ne_none _)
    -- the parent `X` of the accepted `Y` is in the node's frame before the acceptance
    have parent : ∀ {Φ : AC.Frm sp.n FGP}, Φ.tree ⊆ U →
        (AC.goldilocksAC sp FGP).CallOK U Φ (T.time k) ℓk.call ℓk.frame → X ∈ Φ.tree := by
      intro Φ hΦU hok
      rw [hb] at hok
      obtain ⟨P, hP, hPr⟩ := hok.2.1.parent_mem
      obtain rfl := hU.1 hXY.1 (hΦU hP) (Option.some.inj (hXY.2.2.symm.trans hPr))
      exact hP
    rcases hr.frameLaw y hy k ℓk hck with
      ⟨-, Φ₀, ⟨htree, hroot, -⟩, hin, hok⟩ | ⟨j, ℓ', hj, hc', -, hok⟩
    · have h := parent hin.2 hok
      rw [htree, Set.mem_singleton_iff] at h
      exact Or.inl (h ▸ hroot)
    · exact (AC.frame_accepted hr hy j hc' X
        (parent (AC.frameIn_of_callAt hr hy hc').2 hok)).imp_right
        fun ⟨k', hk', h⟩ => ⟨k', hk'.trans (hj.le.trans hk), h⟩

/-- **What a result's writer did with its counted votes**: each was admitted (or sent) by the
writer at a time in `[t_s, t_s + 2Δ)` (its stamp, below the resolution time), and its head extends
the result and is genesis or was accepted by the writer before `t_s + 2Δ` (the head's stamp). -/
theorem result_writer {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {X : Fin sp.n} (hX : X ∈ H) {i₀ s : Nat} {C : AC.Blk sp.n FGP} {CV : Set (Vote sp.n)}
    (hR : AC.ResultAt T X i₀ s C CV) :
    ∀ v ∈ CV, v.slot = s ∧
      (∃ k, T.SendOrAdmit X k v ∧ sp.ts s ≤ T.time k ∧ T.time k < sp.ts s + 2 * sp.Δ) ∧
      ∃ Hv ∈ U, Hv.root = v.head ∧ Anc U C Hv ∧
        (Hv.root = sp.genesisRoot ∨ ∃ k, T.AcceptAt X k Hv ∧ T.time k < sp.ts s + 2 * sp.Δ) := by
  obtain ⟨ℓX, ⟨hcX, htick, -, -⟩, -, rfl⟩ := hR
  have hΦXU := (AC.frameIn_of_callAt hr hX hcX).2
  rintro v ⟨hvp, -, hvres, R, hR, hRr, hCR⟩
  have hvs : v.slot = s := AC.state_pool_slot sp hr hini hX i₀ s v hvp
  -- the stamps of the vote and of its head are before `t_s + 2Δ`
  obtain ⟨hvst, hbst⟩ : (T.state X i₀).voteStamp v < AC.ETime.of (sp.ts s + 2 * sp.Δ) ∧
      (T.state X i₀).blockStamp v.head < AC.ETime.of (sp.ts s + 2 * sp.Δ) :=
    (AC.resolutionTime_elim hvres).2.2
  refine ⟨hvs, ?_, R, hΦXU hR, hRr, hCR.mono hΦXU, ?_⟩
  · obtain ⟨k, -, hsend, hst, hsl⟩ := AC.pool_origin_sent hr hini hX i₀ v (hvs ▸ hvp)
    rw [hst, AC.etime_of_lt_of] at hvst
    exact ⟨k, hsend, (AC.ts_le_iff_le_slot sp (hr.time_nonneg k) s).2 (by omega), hvst⟩
  · refine (frame_anc_accepted hr hX i₀ ℓX hcX R hR R .refl).imp_right
      fun ⟨k, hk, hacc⟩ => ⟨k, hacc, ?_⟩
    have hki : k < i₀ := by
      refine lt_of_le_of_ne hk ?_
      rintro rfl
      obtain ⟨ℓ', hc', hcall⟩ := hacc
      rw [Option.some.inj (hc'.2.symm.trans hcX.2), htick] at hcall
      cases hcall
    exact AC.etime_of_lt_of.1 ((blockStamp_ge_of_accept hr hX hacc
      (AC.accept_ne_genesis sp hr hX hacc) i₀ hki).trans_lt (hRr ▸ hbst))

/-- **What an optimistic selection's writer did with its counted votes**: each was admitted (or
sent) by the writer at a time in `[t_s, t_s + 2Δ)` (at or before the selection), and its head
extends the selection and is genesis or was accepted by the writer before `t_s + 2Δ` (it is in
the writer's frame at the selection). -/
theorem optimistic_writer_votes {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {x : Fin sp.n} (hx : x ∈ H) {i₀ s : Nat} {C : AC.Blk sp.n FGP} {CV : Set (Vote sp.n)}
    (hO : AC.OptimisticLockAt T x i₀ s C CV) :
    ∀ v ∈ CV, v.slot = s ∧
      (∃ k, T.SendOrAdmit x k v ∧ sp.ts s ≤ T.time k ∧ T.time k < sp.ts s + 2 * sp.Δ) ∧
      ∃ Hv ∈ U, Hv.root = v.head ∧ Anc U C Hv ∧
        (Hv.root = sp.genesisRoot ∨ ∃ k, T.AcceptAt x k Hv ∧ T.time k < sp.ts s + 2 * sp.Δ) := by
  obtain ⟨ℓx, A, hp, hsl, hsel, rfl⟩ := hO
  have hc := hp.1
  have hti := AC.optimisticSelect_time_lt hsel
  rw [hsl] at hti
  have hΦU := (AC.frameIn_of_callAt hr hx hc).2
  rintro v ⟨hvA, R, hR, hRr, hCR⟩
  have hv1 := AC.optimisticPoint_pool_post hr hx hp s hvA
  have hvs : v.slot = s := AC.state_pool_slot sp hr hini hx (i₀ + 1) s v hv1
  obtain ⟨k, hk, hsend, -, hsl'⟩ := AC.pool_origin_sent hr hini hx (i₀ + 1) v (hvs ▸ hv1)
  exact ⟨hvs, ⟨k, hsend, (AC.ts_le_iff_le_slot sp (hr.time_nonneg k) s).2 (by omega),
      (hr.time_mono (Nat.le_of_lt_succ hk)).trans_lt hti⟩, R, hΦU hR, hRr, hCR.mono hΦU,
    (frame_anc_accepted hr hx i₀ ℓx hc R hR R .refl).imp_right
      fun ⟨k, hk, hacc⟩ => ⟨k, hacc, (hr.time_mono hk).trans_lt hti⟩⟩

end Consensus.Goldilocks.Compose

end
