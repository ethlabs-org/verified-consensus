module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Next
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Nodes
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Optimistic
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Counting

public section

/-! # Optimistic transfer charged at the consuming vote

The writer may be compromised before the vote. Its historical pool is read at the writer's
cut, but the shared validator is chosen outside the faulty set at the consuming vote.
-/

namespace Consensus.Goldilocks.AC.Growing

variable {FGP : Type} {sp : ACParams}
  {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {proposer : Nat → Fin sp.n}

theorem optimistic_transfer_stored
    {ini} (hrun : ACRun proposer tr H U ini) (K : CommitteeDict sp.n)
    (hP : ∀ t, CommitteeP K (tr.upTo t) (H t)) (hT : ∀ t, CommitteeT K (tr.upTo t) (H t))
    (hsize : ∀ σ, (K.committee σ).ncard = sp.committeeSize) {s : Nat}
    {x y : Fin sp.n} {i₀ i : Nat} {B D : Blk sp.n FGP} {CV : Set (Vote sp.n)}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hx : x ∈ H (tr.time i₀)) (hopt : OptimisticLockAt tr x i₀ s D CV) (hBD : Anc U B D)
    (hf : 2 * (K.committee s ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hf1 : 2 * (K.committee (s + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hy : y ∈ H (tr.time i)) (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hcarry : CarryAt tr U y i e s CV) (hviab : ViableAtVote ℓ e (s + 1) B)
    (hearlier : EarlierVotesExtendAt tr H U i (s + 1) B) : VoteExtends U e.msg B := by
  have hr := hrun.localRun
  have hU := hr.coherent
  have htime := hr.time_mono
  have hry := hrun.upTo (hr.time_nonneg i)
  have hrx := hrun.upTo (hr.time_nonneg i₀)
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  obtain ⟨ℓx, A, hpt, hslx, hsel, rfl⟩ := hopt
  have hpt' := (upTo_optimisticPoint htime).mpr ⟨le_rfl, hpt⟩
  obtain ⟨_, hsv, _, hhead⟩ := castAt_spec hry.localRun hy hc'
  obtain ⟨hΦ, hΦU⟩ := frameIn_of_call hry.localRun hy hc'.1
  obtain ⟨_, hΦxU⟩ := frameIn_of_call hrx.localRun hx hpt'.1
  rw [hs, show ((s + 1 : Nat) : Int) - 1 = s by push_cast; ring] at hhead
  have hdomA := voteDomain_anc hry.localRun hry.vstart hy hc'
  rw [hs] at hdomA
  have hBt : B ∈ ℓ.frame.tree := hviab.elim (·.1.1) (mem_of_anc · hΦ.rooted.1)
  set SX := optimisticVoters sp A ℓx.frame s D
  have h34 : 3 * sp.committeeSize ≤ 4 * SX.ncard := by
    have := optimisticSelect_pass hsel
    rwa [hslx] at this
  have hSX : SX ⊆ K.committee s := by
    rintro u ⟨v, hv, rfl, -⟩
    exact (hP (tr.time i₀)).2 x hx i₀ ℓx A hpt' s v hv
  have hf2 : 2 * (K.committee s ∩ (H (tr.time i))ᶜ).ncard < (K.committee s).ncard :=
    (hsize s).symm ▸ hf
  have hsi : sp.ts s + 4 * sp.Δ ≤ tr.time i := by
    rw [← ts_succ]
    exact (ts_le_iff_le_slot sp (hr.time_nonneg i) _).mpr (by exact_mod_cast (hs ▸ hsv).le)
  have hΔ := sp.toParams.hΔ
  have hxi : tr.time i₀ ≤ tr.time i := by
    have : tr.time i₀ < sp.ts s + 2 * sp.Δ := hslx ▸ optimisticSelect_time_lt hsel
    linarith
  have hcarry' := carryAt_upTo (d := tr.time i) le_rfl (by linarith) hcarry
  set V := mergedVoteView sp e.readPoint ℓ.frame (s + 1)
  have hcover : SX ⊆ supporters ℓ.frame V s B ∪ equivocators V.votes := by
    rintro w ⟨v, hv, rfl, R, hR, hRr, hDR⟩
    exact carried_cover hry hy hc' hs hBt hcarry'
      ⟨hv, R, hR, hRr, hDR⟩
      (optimisticPoint_pool_slot hrx.localRun hrx.vstart hx hpt' hv) ⟨R, hΦxU hR, hRr,
        (frame_slot_le sp hrx.localRun hx hpt'.1 R hR).trans hslx.le,
        hBD.trans (Anc.mono hΦxU hDR)⟩
  have hW : voters V.votes ⊆ K.committee s := by
    rintro u ⟨v, hv, rfl⟩
    have hK := (hT (tr.time i)) y hy i ℓ e hc' s v hv
    rwa [merged_vote_slot hry.localRun hry.vstart hy hc' v hv] at hK
  have hE : equivocators V.votes ⊆ K.committee s ∩ (H (tr.time i))ᶜ := by
    intro w hw
    refine ⟨?_, fun hwH => honest_not_equivocator hry hy hc' hwH hw⟩
    obtain ⟨a, ha, -, -, -, rfl, -⟩ := hw
    exact hW ⟨a, ha, rfl⟩
  have h3 : (equivocators V.votes).ncard + (voters V.votes \ SX).ncard < SX.ncard :=
    ProtocolBlocks.AC.cover_count (K.committee s) (hsize s) hSX hW hE h34 hf2
  have hdom := voteDomain_subset_tree (sp := sp) (A := e.readPoint) (Φ := ℓ.frame) (s := s + 1)
  refine ⟨_, hΦU (getHead_mem hΦ (fun _ hB => hdom hB.1) _ _ _ _), hhead.symm, Anc.mono hΦU
    (anc_getHead hU hΦ hΦU e.readPoint (tr.time i) V (s : Int) hdom hdomA hviab.voteDomain
      (locks_compatible hry K (hP (tr.time i)) hy hc' hs hBt (S := SX) (fun w hw => ?_) (by omega)
        hf1 (fun x hx j hji e' hv hvs => ?_) ?_)
      fun _ _ hCx hp hCxB => isBest_of_cover hΦ merged_support_subset (fun _ hB => hdom hB.1)
        hcover (AC.cover_sdiff_lt h3) hCx hp hCxB)⟩
  · rcases hcover hw with ⟨_, x, hx, hxv, hxs, hxa⟩ | h
    · exact Or.inr ⟨x, hx, hxv, by exact_mod_cast hxs, hxa⟩
    · exact Or.inl h
  · obtain ⟨hjt, hv⟩ := upTo_voteAt.mp hv
    exact hearlier x j hji (hr.antitone hjt hx) e' hv hvs
  -- a quorum for `D'` at the reader's pool shares an honest validator with the quorum for `D`
  rintro Φ' A' D' _ hΦ'U _ h34' hpool ⟨k, -, hsub⟩
  have hO' : optimisticVoters sp A' Φ' s D' ⊆ K.committee s := by
    rintro u ⟨v, hv, rfl, -⟩
    exact (hP (tr.time i)).1 y hy (k + 1) s v (hsub hv)
  obtain ⟨w, ⟨⟨v₁, hv₁, rfl, R₁, hR₁, hR₁r, hBR₁⟩, v₂, hv₂, hv₂w, R₂, hR₂, hR₂r, hDR₂⟩, hwH⟩ :=
    ProtocolBlocks.AC.quorums_meet (K.committee s) (hsize s) hSX hO' h34 h34' hf2
  have hwH : v₁.val ∈ H (tr.time i) := not_not.mp hwH
  obtain ⟨hs₁, j₁, -, e₁, hvote₁, rfl⟩ := optimisticPoint_pool_vote hrx hx hpt' hv₁
    (hr.antitone hxi hwH)
  obtain ⟨hs₂, j₂, -, e₂, hvote₂, rfl⟩ := hpool v₂ hv₂ (hv₂w ▸ hwH)
  obtain ⟨ht₁, hvote₁⟩ := upTo_voteAt.mp hvote₁
  obtain ⟨_, rfl⟩ := AC.one_vote_per_slot sp FGP _ U _ hry.localRun _ hwH j₁ j₂ e₁ e₂
    (upTo_voteAt.mpr ⟨ht₁.trans hxi, hvote₁⟩) (hv₂w ▸ hvote₂) (hs₁.trans hs₂.symm)
  obtain rfl : R₂ = R₁ := hU.1 (hΦ'U hR₂) (hΦxU hR₁) (hR₂r.trans hR₁r.symm)
  exact anc_total hU (hDR₂.mono hΦ'U) (hBD.trans (hBR₁.mono hΦxU))

theorem optimistic_transfer (sp : ACParams) :
    OptimisticTransfer sp := by
  intro FGP H U tr proposer hrun K hP hT hsize s x y i₀ i B CV ℓ e hx hopt hf hf1 hy hc hs
    hcarry hv he
  exact optimistic_transfer_stored hrun K (hP.upTo hrun.localRun.time_mono hrun.localRun.antitone)
    (hT.upTo hrun.localRun.antitone) hsize hx hopt .refl hf hf1 hy hc hs hcarry hv he

end Consensus.Goldilocks.AC.Growing

end
