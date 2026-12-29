module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ConsumeCrossing
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress

public section

/-! # Goldilocks Healing: an honest proposal justifies its parent's entry

The chain step `FGParams.justify_of_target_chain` (`FG/Chain/Progress`) at trace level.

* `justify_step'` (one held block): a block `X` on the parent `Pr`, and a set `S` of weight `≥ q`
  of validators, each with a target attestation (no timeout) for `Pr`'s entry `(h, T_h)` in `X`'s
  payload or on `Pr`'s chain, and with the finality pair `(h_j, J)` when `Pr`'s state has its
  previous height justified (not finalized there): `X`'s state justifies `(h, T_h)`, and at a
  height whose previous height is justified it finalizes `h_j`. An attestation on the chain has
  its bits in `σ[Pr]` (`Store.rows_counted`); one in the payload sets them in the counting
  (`Store.foldl_bits`). -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload gbar)

section AnyAC

variable {P : Params} {A : NodeAC P} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {H : Set (Fin P.n)} {sg : A.Msg → Fin P.n} {tr : RunTrace A} {proposer : Nat → Fin P.n}
  {ini : Fin P.n → A.State}

/-- **The attestations of an honest proposal**, for any AC from starts `ini` at which it meets the
requirements: for an honest proposal `X` at the cut `kX` on the held parent `Pr`, the FG
projection is a local run, the store after the cut holds `X` and `Pr` with the same states, and
every attestation that the proposer processed before `kX` and that names `Pr`'s entry is in `X`'s
payload or on `Pr`'s chain. -/
theorem proposal_rows_placed_from (h : Node.LocalRun proposer dg H sg tr ini)
    (hq : ∀ y ∈ H, ({ A with initial := ini y } : NodeAC P).Requirements)
    (hroot : (P.genesisBlock A.genesisPayload).RootOk dg)
    (hnc : Compose.NoCollRun dg tr) {p : Fin P.n} (hp : p ∈ H) {kX : Nat}
    {X Pr : A.Blk} (hX : tr.ProposesAt p kX X) (hpar : X.parent = some Pr.root)
    (hPr : Pr ∈ (tr.state p kX).fg.tree) :
    FGLocalRun A.genesisPayload H (tr.HonestBlocks H) tr.projFG ∧
      X ∈ (tr.projFG.store p (kX + 1)).tree ∧ Pr ∈ (tr.projFG.store p (kX + 1)).tree ∧
      (tr.post kX).fg.σ X.root = (tr.projFG.store p (kX + 1)).σ X.root ∧
      (tr.state p kX).fg.σ Pr.root = (tr.projFG.store p (kX + 1)).σ Pr.root ∧
      ∀ att, (∃ k' < kX, tr.ProcessAttAt p k' att) →
        att.h = ((tr.state p kX).fg.σ Pr.root).h → att.T = ((tr.state p kX).fg.σ Pr.root).Th →
        att ∈ X.fgPayload ∨ (tr.projFG.store p (kX + 1)).OnChain Pr att := by
  classical
  have hU := Compose.honest_blocks_coherent h hnc
  obtain ⟨hacc, hXt, hpost⟩ := accept_of_proposesAt_from h hroot hnc hp (hq p hp) hX
  have hst : tr.projFG.store p (kX + 1) = (tr.state p (kX + 1)).fg := by
    change (tr.projFG.state p (kX + 1)).1 = _
    rw [Compose.projFG_state h hp]
  have hmono := Compose.tree_mono h hp (Nat.le_succ kX)
  have hPrU : Pr ∈ tr.HonestBlocks H := ⟨p, hp, kX, hPr⟩
  have hXU : X ∈ tr.HonestBlocks H := ⟨p, hp, kX + 1, hXt⟩
  -- `X` is `propose_block`'s block on `d.head`, with the pool before the tick
  rcases Compose.blockCall_cases h hp hacc with hg |
    ⟨j, x, fgDue, -, -, -, d, pay, -, hB, -, -, -, hfgj⟩
  · exact absurd (by simpa using (hg.2.1 0 (List.length_pos_iff.2 hg.1)).2.2.2.1) hX.1.2
  have hpay : X.fgPayload = (tr.state p kX).fg.proposalAttestations d.head := by
    rw [hfgj, hB]; rfl
  have hdroot : d.head.root = Pr.root := by
    have : X.parent = some d.head.root := by rw [hB]; rfl
    exact Option.some.inj (this.symm.trans hpar)
  -- `σ[Pr]` before the proposal cut
  have hσPr : (tr.state p kX).fg.σ Pr.root = (tr.state p (kX + 1)).fg.σ Pr.root := by
    obtain ⟨_, _, _, _, _, _, _, hsf, _⟩ :=
      Goldilocks.Store.onBlock_fields (h.cutLaw p hp kX _ hacc).2.1
    have hne : Pr.root ≠ X.root := fun he => by
      obtain rfl : Pr = X := hU.1 hPrU hXU he
      exact lt_irrefl _ (hU.2 _ hPrU _ hPrU hpar)
    rw [tr.state_succ_of_call hacc, hsf, Function.update_of_ne hne]
  refine ⟨Compose.fg_projection_from hq hroot h hnc, by rw [hst]; exact hXt,
    by rw [hst]; exact hmono hPr, by rw [hpost, hst], by rw [hst, hσPr],
    fun att ⟨k', hk', hproc⟩ hah haT => ?_⟩
  have hpool := processed_att_retained h hp hproc hk'
  rw [hst]
  by_cases hon : (tr.state p kX).fg.OnChain d.head att
  · right
    obtain ⟨Z, hZ, hZd, haZ⟩ := hon
    have hdt := mem_of_anc_right hZd hZ
    obtain rfl : d.head = Pr := hU.1 ⟨p, hp, kX, hdt⟩ hPrU hdroot
    exact ⟨Z, hmono hZ, hZd.mono hmono, haZ⟩
  · left
    rw [hpay]
    refine List.mem_filter.2 ⟨hpool, decide_eq_true ⟨Or.inl ⟨?_, ?_⟩, hon⟩⟩
    · rw [hdroot, hah]
    · rw [hdroot, haT]

end AnyAC

end Consensus.Goldilocks.Healing

end
