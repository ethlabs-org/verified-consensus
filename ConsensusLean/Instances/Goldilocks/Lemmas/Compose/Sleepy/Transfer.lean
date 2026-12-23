module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint

public section

/-! # Goldilocks under `Sleepy`: the later-batch walk

`vote_extends_of_counted_batch`, over an AC trace: when a selected honest slot-`s` batch extends a
block `B`, is carried at the read point and outnumbers half of a set covering all merged voters,
and every live lock is viable and compatible with `B`, the successor vote extends `B`
(`AC.isBest_of_majority`, `AC.anc_getHead`). -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote Payload)

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {tr : AC.GTrace sp FGP} {proposer : Nat → Fin sp.n}

/-- The later-batch walk for a selected honest slot-`s` batch: its votes extend `B`, are
carried at the read point, and outnumber half of a set covering all merged voters.
Viability and compatibility of all live locks then make the successor vote extend `B`. -/
theorem vote_extends_of_counted_batch {ini} (hrun : AC.ACRun proposer tr H U ini)
    {s : Nat} {y : Fin sp.n} (hy : y ∈ H)
    {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)} {e : AC.Em sp FGP}
    (hc : AC.CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1) {B : AC.Blk sp.n FGP}
    (hviab : AC.ViableAtVote ℓ e (s + 1) B)
    {SX W : Set (Fin sp.n)} (hSXH : SX ⊆ H)
    (hSXv : ∀ x ∈ SX, ∃ j e', AC.VoteAt tr x j e' ∧ e'.msg.slot = s)
    (hall : ∀ x ∈ SX, ∀ j e', AC.VoteAt tr x j e' → e'.msg.slot = s → AC.VoteExtends U e'.msg B)
    (hW : AC.voters (AC.mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes ⊆ W)
    (hcount : W.ncard < 2 * SX.ncard)
    (hcarry : AC.CarryAt tr U y i e s
      {v | ∃ x ∈ SX, ∃ j e', AC.VoteAt tr x j e' ∧ e'.msg = v ∧ v.slot = s})
    (hlocks : ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i), Compatible U L B) :
    AC.VoteExtends U e.msg B := by
  have hr := hrun.localRun
  have hU := hr.coherent
  obtain ⟨-, -, -, hhead⟩ := AC.castAt_spec hr hy hc
  obtain ⟨hΦ, hΦU⟩ := AC.frameIn_of_callAt hr hy hc.1
  have hσ : ((s + 1 : Nat) : Int) - 1 = (s : Int) := by push_cast; ring
  rw [hs, hσ] at hhead
  have hdomA := AC.voteDomain_anc hr hrun.vstart hy hc
  rw [hs] at hdomA
  have hBt : B ∈ ℓ.frame.tree := hviab.elim (·.1.1) (AC.mem_of_anc · hΦ.rooted.1)
  -- The selected honest batch supplies supporters of `B` at `y`.
  have hsupp : SX ⊆
      AC.supporters ℓ.frame (AC.mergedVoteView sp e.readPoint ℓ.frame (s + 1)) s B := by
    intro w hwSX
    have hw := hSXH hwSX
    obtain ⟨j, e', hv, hvs⟩ := hSXv w hwSX
    obtain rfl : e'.msg.val = w := (AC.vote_signer_slot hr hw hv).1
    obtain ⟨Hd, hHd, hHdr, hHds⟩ := AC.honest_head hrun hw hv
    obtain ⟨Hd', hHd', hHd'r, hBHd⟩ := hall _ hwSX j e' hv hvs
    obtain rfl := hU.1 hHd hHd' (hHdr.trans hHd'r.symm)
    exact (AC.carried_cover hrun hy hc hs hBt hcarry (v := e'.msg)
      ⟨_, hwSX, j, e', hv, rfl, hvs⟩ hvs ⟨Hd, hHd, hHdr, hvs ▸ hHds, hBHd⟩).resolve_right
      (AC.honest_not_equivocator hrun hy hc hw)
  have hcore := AC.anc_getHead hU hΦ hΦU e.readPoint (tr.time i)
    (AC.mergedVoteView sp e.readPoint ℓ.frame (s + 1)) (s : Int)
    (fun B hB => AC.voteDomain_subset_tree hB) hdomA hviab.voteDomain hlocks
    fun X' Cx hCx hp hCxC => AC.isBest_of_majority hΦ AC.merged_support_subset
      (fun B hB => AC.voteDomain_subset_tree hB.1) hsupp hW hcount hCx hp hCxC
  exact ⟨_, hΦU (AC.getHead_mem hΦ (fun _ h => AC.voteDomain_subset_tree h.1) _ _ _ _), hhead.symm,
    hcore.mono hΦU⟩

end Consensus.Goldilocks.Compose

end
