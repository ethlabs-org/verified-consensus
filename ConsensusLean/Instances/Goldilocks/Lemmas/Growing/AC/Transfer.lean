module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ConfirmationScore
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Optimistic
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Writer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Nodes
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.CountedSupporters
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Counting

public section

/-! # Result transfer across a compromise

The writer and voter are honest at their own cuts. The writer-pool premise connects their
views without requiring either node to remain honest at the other's cut.
-/

namespace Consensus.Goldilocks.AC.Growing

variable {FGP : Type} {sp : ACParams}
  {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {proposer : Nat → Fin sp.n}

/-- A viable block compatible with the live locks of an honest slot-`(s+1)` vote is extended by the
vote when a majority of the merged voters support it. -/
private theorem voteExtends_of_majority {J : Set (Fin sp.n)} {T : GTrace sp FGP} {ini}
    (hrun : AC.ACRun proposer T J U ini) {s : Nat} {y : Fin sp.n} {i : Nat} {B : Blk sp.n FGP}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hy : y ∈ J) (hc : CastAt T y i ℓ e) (hs : e.msg.slot = s + 1)
    (hviab : ViableAtVote ℓ e (s + 1) B)
    (hlocks : ∀ L ∈ liveLockBlocks sp e.readPoint.locks ℓ.frame (T.time i), Compatible U L B)
    {S W : Set (Fin sp.n)}
    (hS : S ⊆ supporters ℓ.frame (mergedVoteView sp e.readPoint ℓ.frame (s + 1)) s B)
    (hW : voters (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes ⊆ W)
    (hWS : W.ncard < 2 * S.ncard) : VoteExtends U e.msg B := by
  have hr := hrun.localRun
  obtain ⟨_, _, _, hhead⟩ := castAt_spec hr hy hc
  obtain ⟨hΦ, hΦU⟩ := frameIn_of_call hr hy hc.1
  have hdomA := voteDomain_anc hr hrun.vstart hy hc
  rw [hs, show ((s + 1 : Nat) : Int) - 1 = s by push_cast; ring] at hhead
  rw [hs] at hdomA
  have hdom := voteDomain_subset_tree (sp := sp) (A := e.readPoint) (Φ := ℓ.frame) (s := s + 1)
  have hcore := anc_getHead hr.coherent hΦ hΦU e.readPoint (T.time i)
    (mergedVoteView sp e.readPoint ℓ.frame (s + 1)) (s : Int) hdom hdomA hviab.voteDomain hlocks
    fun _ _ hCx hp hCxB => isBest_of_majority hΦ merged_support_subset (fun _ hB => hdom hB.1) hS hW
      hWS hCx hp hCxB
  exact ⟨_, hΦU (getHead_mem hΦ (fun _ hB => hdom hB.1) _ _ _ _), hhead.symm, hcore.mono hΦU⟩

/-- A result transfers any viable ancestor compatible with the reader's live locks. It needs no
cross-time honesty or fault count: each node obeys its own cut. -/
theorem result_transfer_anc {ini} (hrun : ACRun proposer tr H U ini)
    {s : Nat} {X y : Fin sp.n} {i₀ i : Nat} {C D : Blk sp.n FGP} {CV : Set (Vote sp.n)}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hX : X ∈ H (tr.time i₀)) (hres : ResultAt tr X i₀ s C CV) (hDC : Anc U D C)
    (hy : y ∈ H (tr.time i)) (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hcarry : CarryAt tr U y i e s CV) (hviab : ViableAtVote ℓ e (s + 1) D)
    (hlocks : ∀ L ∈ liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i), Compatible U L D)
    (hd : ∀ v ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes, v.slot = s →
      v ∈ (tr.state X i₀).pool s ∨ v.val ∈ equivocators {w | w ∈ (tr.state X i₀).pool s}) :
    VoteExtends U e.msg D := by
  have hry := hrun.upTo (hrun.localRun.time_nonneg i)
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hmaj := result_majority hres
  obtain ⟨ℓX, hupd, _, rfl⟩ := hres
  exact voteExtends_of_majority hry hy hc' hs hviab hlocks
    (carried_counted_supporters hrun hX hy hupd.1 hc hs hDC hcarry hviab hd)
    (merged_voters_subset hry.localRun hrun.vstart hy hc' hd) hmaj

/-- Result transfer: `result_transfer_anc` for the result itself. -/
theorem result_transfer {ini} (hrun : ACRun proposer tr H U ini)
    {s : Nat} {X y : Fin sp.n} {i₀ i : Nat} {C : Blk sp.n FGP} {CV : Set (Vote sp.n)}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hX : X ∈ H (tr.time i₀)) (hres : ResultAt tr X i₀ s C CV)
    (hy : y ∈ H (tr.time i)) (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hcarry : CarryAt tr U y i e s CV) (hviab : ViableAtVote ℓ e (s + 1) C)
    (hlocks : ∀ L ∈ liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i), Compatible U L C)
    (hd : ∀ v ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes, v.slot = s →
      v ∈ (tr.state X i₀).pool s ∨ v.val ∈ equivocators {w | w ∈ (tr.state X i₀).pool s}) :
    VoteExtends U e.msg C :=
  result_transfer_anc hrun hX hres .refl hy hc hs hcarry hviab hlocks hd

/-- Transfer also holds for an ancestor of the block stored by the fast lock. -/
theorem first_transfer_stored
    {ini} (hrun : ACRun proposer tr H U ini) (K : CommitteeDict sp.n)
    (hP : ∀ t, CommitteeP K (tr.upTo t) (H t)) (hT : ∀ t, CommitteeT K (tr.upTo t) (H t))
    (hsize : ∀ σ, (K.committee σ).ncard = sp.committeeSize) {s : Nat}
    {x y : Fin sp.n} {i₀ i : Nat} {B D : Blk sp.n FGP} {CV : Set (Vote sp.n)}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hx : x ∈ H (tr.time i₀)) (hfl : FastLockAt tr x i₀ s D CV) (hBD : Anc U B D)
    (hy : y ∈ H (tr.time i)) (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hsync : SyncACAt (goldilocksAC sp FGP) H U (sp.ts s) (tr.time i) tr)
    (hcarry : CarryAt tr U y i e s CV)
    (hfault : FaultBoundK K s tr (H (tr.time i)) (tr.time i))
    (hf1 : 2 * (K.committee (s + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hviab : ViableAtVote ℓ e (s + 1) B)
    (hearlier : EarlierVotesExtendAt tr H U i (s + 1) B) : VoteExtends U e.msg B := by
  have hr := hrun.localRun
  have hU := hr.coherent
  have hry := hrun.upTo (hr.time_nonneg i)
  have hrx := hrun.upTo (hr.time_nonneg i₀)
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  -- CS at the slot-`s` committee gives CS2 there
  have hf2 := ProtocolBlocks.AC.cs2_of_cs (K.committee s) (H := H (tr.time i))
    (J := {y | y ∈ H (tr.time i) ∧ tr.awake y (tr.time i) ∧ JoinedAt tr y (tr.time i)})
    (fun _ h => h.1) hfault
  have hf : 2 * (K.committee s ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize := hsize s ▸ hf2
  rcases hfl with ⟨ℓX, C, hupd, hconf, hfs, rfl⟩ | hopt
  swap
  · exact optimistic_transfer_stored hrun K hP hT hsize hx hopt hBD hf hf1 hy hc hs hcarry hviab
      hearlier
  have hupd' := (upTo_updateAt hr.time_mono).mpr ⟨le_rfl, hupd⟩
  have hΦ := (frameIn_of_call hry.localRun hy hc'.1).1
  have hΦxU := (frameIn_of_call hrx.localRun hx hupd'.1).2
  have hBt : B ∈ ℓ.frame.tree := hviab.elim (·.1.1) (mem_of_anc · hΦ.rooted.1)
  obtain ⟨⟨_, _, hBC⟩, _, hfast⟩ := (deepest_mem hfs).1
  set P := tr.state x i₀
  set SX := {w | ∃ v ∈ fastCounted sp P ℓX.frame s D, v.val = w}
  have hd := writer_merged hrun hx hupd hy hc hs hsync
  have hsupp := carried_counted_supporters hrun hx hy hupd.1 hc hs hBD hcarry hviab hd
  have hhalf : sp.committeeSize ≤ 2 * SX.ncard := hfast.half_fastCounted
  have hSX : SX ⊆ K.committee s := by
    rintro w ⟨v, ⟨hv, -⟩, rfl⟩
    refine (hP (tr.time i₀)).1 x hx i₀ s v ?_
    rw [Trace.upTo_state tr x fun _ hk => hr.time_mono hk.le]
    exact hv
  have hmaj : (voters {v | v ∈ P.pool s}).ncard < 2 * SX.ncard := by
    refine lt_of_lt_of_le (result_majority (C := C) ⟨ℓX, hupd, hconf, rfl⟩)
      (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard ?_))
    rintro w ⟨v, ⟨hv, hneq, hres, R, hR, hRr, hCR⟩, hval⟩
    exact ⟨v, ⟨hv, hneq, hres, R, hR, hRr, hBC.trans hCR⟩, hval⟩
  refine voteExtends_of_majority hry hy hc' hs hviab
    (locks_compatible hry K (hP (tr.time i)) hy hc' hs hBt (S := SX) (fun w hw => ?_) hhalf hf1
      (fun x hx j hji e' hv hvs => ?_) ?_)
    hsupp (merged_voters_subset hry.localRun hrun.vstart hy hc' hd) hmaj
  · obtain ⟨_, x, hx, hxv, hxs, hxa⟩ := hsupp hw
    exact Or.inr ⟨x, hx, hxv, by exact_mod_cast hxs, hxa⟩
  · obtain ⟨hjt, hv⟩ := upTo_voteAt.mp hv
    exact hearlier x j hji (hr.antitone hjt hx) e' hv hvs
  -- a quorum for `D'` at the reader's pool meets the counted votes of `D`
  rintro Φ' A' D' _ hΦ'U _ h34' _ ⟨k, hk, hsub⟩
  have hO' : optimisticVoters sp A' Φ' s D' ⊆ K.committee s := by
    rintro u ⟨v, hv, rfl, -⟩
    exact (hP (tr.time i)).1 y hy (k + 1) s v (hsub hv)
  obtain ⟨w, ⟨v₁, ⟨hv₁, hneq, _, R₁, hR₁, hR₁r, hBR₁⟩, rfl⟩,
    v₂, hv₂, hv₂w, R₂, hR₂, hR₂r, hDR₂⟩ :=
    ProtocolBlocks.AC.inter_nonempty_of_half_quorum (K.committee s) (hsize s) hSX hO' hf2 hhalf h34'
  have hv₂p := hsub hv₂
  rw [Trace.upTo_state tr y fun j hj => hr.time_mono ((Nat.le_of_lt_succ hj).trans hk)] at hv₂p
  obtain rfl : v₂ = v₁ := by
    rcases writer_pool hrun hx hupd hy hc hs hsync hk v₂ hv₂p with h | h
    · by_contra hne
      exact hneq ⟨v₂, h, v₁, hv₁, hne, hv₂w, rfl⟩
    · exact absurd (hv₂w ▸ h) hneq
  obtain rfl : R₂ = R₁ := hU.1 (hΦ'U hR₂) (hΦxU hR₁) (hR₂r.trans hR₁r.symm)
  exact anc_total hU (hDR₂.mono hΦ'U) (hBD.trans (hBR₁.mono hΦxU))

theorem first_transfer (sp : ACParams) : FirstTransfer sp := by
  intro FGP H U tr proposer hrun K hP hT hsize s x y i₀ i B CV ℓ e hx hfl hy hc hs hsync
    hcarry hf hf1 hv he
  exact first_transfer_stored hrun K (hP.upTo hrun.localRun.time_mono hrun.localRun.antitone)
    (hT.upTo hrun.localRun.antitone) hsize hx hfl .refl hy hc hs hsync hcarry hf hf1 hv he

end Consensus.Goldilocks.AC.Growing

end
