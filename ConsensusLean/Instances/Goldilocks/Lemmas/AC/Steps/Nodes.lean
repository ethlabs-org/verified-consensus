module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.CommitteeRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Core
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Unlock
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Writer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ConfirmationScore
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Optimistic
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Counting

public section

/-! # Goldilocks AC: the step lemmas (A1.1–A1.5, A1.8, A1.9)

The per-vote transfer lemmas over AC traces. -/

namespace Consensus.Goldilocks.AC

variable (sp : ACParams)

section Stock

/-- The A1.3 transfer after delivery: synchronization is used to obtain CarryAt,
not by the local transfer itself. -/
theorem next_transfer_of_carry
    {FGP : Type} {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {proposer : Nat → Fin sp.n}
    {ini} (hrun : ACRun proposer tr H U ini) (K : CommitteeDict sp.n)
    (hP : CommitteeP K tr H)
    (hT : CommitteeT K tr H) (hsize : ∀ σ, (K.committee σ).ncard = sp.committeeSize)
    {m : Nat} {y : Fin sp.n} {i : Nat}
    {B : Blk sp.n FGP} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hy : y ∈ H) (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = m + 1)
    (hall : ∀ x ∈ H, ∀ j e', VoteAt tr x j e' → e'.msg.slot = m → VoteExtends U e'.msg B)
    (hhalf : sp.committeeSize ≤
      2 * {x | x ∈ H ∧ ∃ j e', VoteAt tr x j e' ∧ e'.msg.slot = m}.ncard)
    (hcarry : CarryAt tr U y i e m
      {v | ∃ x ∈ H, ∃ j e', VoteAt tr x j e' ∧ e'.msg = v ∧ v.slot = m})
    (hfault : FaultBoundK K m tr H (tr.time i))
    (hf1 : 2 * (K.committee (m + 1) ∩ Hᶜ).ncard < sp.committeeSize)
    (hviab : ViableAtVote ℓ e (m + 1) B)
    (hearlier : EarlierVotesExtend tr H U i (m + 1) B) : VoteExtends U e.msg B := by
  have hr := hrun.localRun
  have hU := hr.coherent
  obtain ⟨-, -, -, hhead⟩ := castAt_spec hr hy hc
  obtain ⟨hΦ, hΦU⟩ := frameIn_of_callAt hr hy hc.1
  have hσ : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by push_cast; ring
  rw [hs, hσ] at hhead
  have hdomA := voteDomain_anc hr hrun.vstart hy hc
  rw [hs] at hdomA
  have hBt : B ∈ ℓ.frame.tree := by
    rcases hviab with h | h
    · exact h.1.1
    · exact mem_of_anc h hΦ.rooted.1
  -- the honest voters of slot `m` are supporters of `B` at `y`
  set SX : Set (Fin sp.n) := {x | x ∈ H ∧ ∃ j e', VoteAt tr x j e' ∧ e'.msg.slot = m}
  have hsupp : SX ⊆ supporters ℓ.frame (mergedVoteView sp e.readPoint ℓ.frame (m + 1)) m B := by
    rintro w ⟨hw, j, e', hv, hvs⟩
    obtain ⟨ℓw, hcw⟩ := id hv
    obtain ⟨Hd, hHd, hHdr, hHds⟩ := honest_head hrun hw hv
    obtain ⟨Hd', hHd', hHd'r, hBHd⟩ := hall w hw j e' hv hvs
    obtain rfl : Hd' = Hd := hU.1 hHd' hHd (hHd'r.trans hHdr.symm)
    have h := carried_cover hrun hy hc hs hBt hcarry ⟨w, hw, j, e', hv, rfl, hvs⟩ hvs
      ⟨Hd', hHd, hHdr, hvs ▸ hHds, hBHd⟩
    rw [(castAt_spec hr hw hcw).1] at h
    exact h.resolve_right (honest_not_equivocator hrun hy hc hw)
  -- counting: the voters at `y` are honest slot-`m` voters or faulty members of the slot-`m`
  -- committee, and `f < |SX|`
  obtain ⟨hf2, h3⟩ := ProtocolBlocks.AC.next_transfer_counts (K.committee m) (H := H)
    (J := {y | y ∈ H ∧ tr.awake y (tr.time i) ∧ JoinedAt tr y (tr.time i)}) (hsize m)
    (fun _ h => h.1) hfault hhalf
  have hfm : 2 * (K.committee m ∩ Hᶜ).ncard < sp.committeeSize := hsize m ▸ hf2
  have hvoters : voters (mergedVoteView sp e.readPoint ℓ.frame (m + 1)).votes ⊆
      SX ∪ (K.committee m ∩ Hᶜ) := by
    rintro w ⟨v, hv, rfl⟩
    by_cases hw : v.val ∈ H
    · obtain ⟨j, -, e', hv', he'⟩ := honest_merged_vote hrun hy hc hv hw
      exact Or.inl ⟨hw, j, e', hv', by
        rw [he']; exact merged_vote_slot hr hrun.vstart hy hc v hv⟩
    · have hK := hT y hy i ℓ e hc m v hv
      rw [merged_vote_slot hr hrun.vstart hy hc v hv] at hK
      exact Or.inr ⟨hK, hw⟩
  have hcore := anc_getHead hU hΦ hΦU e.readPoint (tr.time i)
    (mergedVoteView sp e.readPoint ℓ.frame (m + 1)) (m : Int) (fun B hB => voteDomain_subset_tree
        hB) hdomA hviab.voteDomain
    (locks_compatible hrun K hP hy hc hs hBt (S := SX)
      (fun w hw => by
        obtain ⟨-, x, hx, hxv, hxs, hxa⟩ := hsupp hw
        exact Or.inr ⟨x, hx, hxv, by exact_mod_cast hxs, hxa⟩)
      hhalf hf1 hearlier fun Φ' A D _ hΦ'U _ h34 hpool hsub =>
        origin_compatible hU hΦ'U K h34 (fun u ⟨v, hv, hvu, _⟩ => by
            obtain ⟨k, -, hk⟩ := hsub
            exact hvu ▸ hP.1 y hy (k + 1) m v (hk hv)) hfm fun v hv hvH => by
          obtain ⟨hvs, j, -, e', hvote, rfl⟩ := hpool v hv hvH
          exact hall _ hvH j e' hvote hvs)
    fun X' Cx hCx hp hCxC =>
      isBest_of_majority hΦ merged_support_subset (fun B hB =>
          voteDomain_subset_tree hB.1)
        hsupp hvoters h3 hCx hp hCxC
  exact ⟨_, hΦU (getHead_mem hΦ (fun _ hB => voteDomain_subset_tree hB.1) _ _ _ _), hhead.symm,
    Anc.mono hΦU hcore⟩

end Stock

end Consensus.Goldilocks.AC

end
