module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Optimistic
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Counting

public section

/-! # Optimistic prefix dominance with independently honest writer and reader

The writer pool is retained only at its write. Equivocation is charged at the
receiving cast; historical writers need not remain honest there.
-/

namespace Consensus.Goldilocks.AC.Growing

variable {FGP : Type} {sp : ACParams}
  {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {proposer : Nat → Fin sp.n}

/-- Counted optimistic votes dominate each child towards the historical anchor, so with an explicit
anchor order the head walk reaches it, without a prior-vote induction. The counted and merged voters
are members of the slot-`s` committee (P, T), fewer than half of whose members are faulty at the
receiving cast. -/
theorem optimistic_prefix_of_carry_at {ini : Fin sp.n → ACState sp.n}
    (hrun : ACRun proposer tr H U ini) (K : CommitteeDict sp.n) (hPK : CommitteePAt K tr H)
    (hTK : CommitteeTAt K tr H) (hsize : ∀ σ, (K.committee σ).ncard = sp.committeeSize)
    {s : Nat} {x y : Fin sp.n} {i₀ i : Nat} {B D : Blk sp.n FGP} {CV : Set (Vote sp.n)}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hx : x ∈ H (tr.time i₀)) (hopt : OptimisticLockAt tr x i₀ s D CV) (hBD : Anc U B D)
    (hf : 2 * (K.committee s ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hy : y ∈ H (tr.time i)) (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hcarry : CarryAt tr U y i e s CV)
    (hB : B ∈ ℓ.frame.viableTree (voteDomain sp e.readPoint ℓ.frame (s + 1)))
    (haB : ℓ.frame.Anc (getAnchor sp e.readPoint ℓ.frame (tr.time i)) B) :
    ℓ.frame.Anc B (getHead sp e.readPoint ℓ.frame (tr.time i)
      (ℓ.frame.viableTree (voteDomain sp e.readPoint ℓ.frame (s + 1)))
      (mergedVoteView sp e.readPoint ℓ.frame (s + 1)) s) := by
  have hr := hrun.localRun
  have hry := hrun.upTo (hr.time_nonneg i)
  have hrx := hrun.upTo (hr.time_nonneg i₀)
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hΦ := (frameIn_of_callAt hry.localRun hy hc'.1).1
  have hT : ℓ.frame.viableTree (voteDomain sp e.readPoint ℓ.frame (s + 1)) ⊆ ℓ.frame.tree :=
    fun _ h => voteDomain_subset_tree (Frame.viableTree_subset h)
  have hBt := hT hB
  -- the counted voters outside the equivocators are more than the other voters
  obtain ⟨ℓx, A, hpt, hslx, hsel, rfl⟩ := hopt
  have hpt' := (upTo_optimisticPoint hr.time_mono).mpr ⟨le_rfl, hpt⟩
  have hΦxU := (frameIn_of_callAt hrx.localRun hx hpt'.1).2
  let SX := optimisticVoters sp A ℓx.frame s D
  let V := mergedVoteView sp e.readPoint ℓ.frame (s + 1)
  have hSXK : SX ⊆ K.committee s := by
    rintro w ⟨v, hv, rfl, -⟩
    exact hPK.2 x i₀ ℓx A hx hpt s v hv
  have hfreeze : sp.ts s + 3 * sp.Δ ≤ tr.time i := by
    have hsv : e.msg.slot = sp.slot (tr.time i) := (castAt_spec hry.localRun hy hc').2.1
    have ht := (ts_le_iff_le_slot sp (hr.time_nonneg i) (s + 1 : Nat)).mpr
      (by rw [← hsv, hs])
    linarith [ts_succ (sp := sp) s, sp.toParams.hΔ]
  have hcover : SX ⊆ supporters ℓ.frame V s B ∪ equivocators V.votes := by
    rintro w ⟨v, hv, rfl, R, hR, hRr, hDR⟩
    exact carried_cover hry hy hc' hs hBt (carryAt_upTo (d := tr.time i) le_rfl hfreeze hcarry)
      ⟨hv, R, hR, hRr, hDR⟩
      (optimisticPoint_pool_slot hrx.localRun hrx.vstart hx hpt' hv)
      ⟨R, hΦxU hR, hRr, (frame_slot_le sp hrx.localRun hx hpt'.1 R hR).trans hslx.le,
        hBD.trans (Anc.mono hΦxU hDR)⟩
  have hVK : voters V.votes ⊆ K.committee s := by
    rintro w ⟨v, hv, rfl⟩
    have hK := hTK y i ℓ e hy hc s v hv
    rwa [merged_vote_slot hry.localRun hry.vstart hy hc' v hv] at hK
  have hE : equivocators V.votes ⊆ K.committee s ∩ (H (tr.time i))ᶜ := fun w hw => by
    refine ⟨?_, fun hwH => honest_not_equivocator hry hy hc' hwH hw⟩
    obtain ⟨a, ha, -, -, -, rfl, -⟩ := hw
    exact hVK ⟨a, ha, rfl⟩
  have hcount := ProtocolBlocks.AC.cover_count (K.committee s) (hsize s) hSXK hVK hE
    (by simpa only [hslx] using optimisticSelect_pass hsel) (by rwa [hsize s])
  have hdomA := voteDomain_anc hry.localRun hry.vstart hy hc'
  rw [hs] at hdomA
  rw [getHead_eq_ghost]
  refine anc_ghost_of_best hΦ.coherent hT (hΦ.finite.subset hT) hBt _ haB
    (Set.ncard_le_ncard (fun _ h => hT h.1) hΦ.finite) ?_
  intro X haX hXB hne
  obtain rfl | ⟨C, eC, hCB⟩ := Relation.ReflTransGen.cases_head_iff.1 hXB
  · exact (hne rfl).elim
  obtain ⟨Y, hY, hvY, hBY⟩ := Frame.viableTree_witness hB
  have hCv : C ∈ ℓ.frame.viableTree (voteDomain sp e.readPoint ℓ.frame (s + 1)) :=
    Frame.mem_viableTree_iff.mpr ⟨hdomA Y hY C (hCB.trans hBY),
      ((finalized_anc_getAnchor hΦ e.readPoint (tr.time i)).trans haX).tail eC,
      Y, hY, hvY, hCB.trans hBY⟩
  exact ⟨C, isBest_of_cover hΦ merged_support_subset (fun _ h => voteDomain_subset_tree h.1) hcover
    (AC.cover_sdiff_lt hcount) hCv eC.2.2 hCB, hCB⟩

end Consensus.Goldilocks.AC.Growing

end
