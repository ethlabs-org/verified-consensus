module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Accountable.Results
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.RecordsCore
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.FinalityPair
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.CutSteps
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Records

public section

/-! # Goldilocks Healing, HR.4: the high records (R4)

An honest client record changes only when the node signs
(`record_attestation`, the only writer; the record is durable over restarts): its target and
timeout entries at `h` name the height pair of an attestation it signed at `h`, its lock entry at
`h` the finality pair `(h, ·)` of one (`client_record_origin_from`). The finality pair names an
entry on the chain of the source's entry (`signed_fin_pair_entry_of_run`, `chain_pairs_entry`).
Two entries at one height below a single block are equal (`self_entries_eq`). -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Vote Payload gbar)

/-- Two self-entries at the same height below one held carrier are the same block. -/
theorem self_entries_eq {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {X J Y : NodeBlock P ACP}
    (hX : X ∈ st.tree) (hJ : J ∈ st.tree) (hXY : st.Anc X Y) (hJY : st.Anc J Y)
    (hh : (st.σ X.root).h = (st.σ J.root).h)
    (hXT : (st.σ X.root).Th = X.root) (hJT : (st.σ J.root).Th = J.root) : X = J := by
  exact Consensus.ProtocolBlocks.self_entries_eq hr hX hJ hXY hJY hh hXT hJT

/-- **The justification and the pending pairs of a held block name entries of its chain**
(G0.2 (h)): the justification at `h_j ≥ 1`, and each pending pair `(j, T)`, is the root of an
ancestor whose state has height `j` and itself as entry. -/
theorem chain_pairs_entry {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    (1 ≤ (st.σ W.root).hj → ∃ Z ∈ st.tree, st.Anc Z W ∧ Z.root = (st.σ W.root).J ∧
      (st.σ Z.root).h = (st.σ W.root).hj ∧ (st.σ Z.root).Th = Z.root) ∧
    ∀ p ∈ (st.σ W.root).pending, ∃ Z ∈ st.tree, st.Anc Z W ∧ Z.root = p.2 ∧
      (st.σ Z.root).h = p.1 ∧ (st.σ Z.root).Th = Z.root := by
  exact Consensus.ProtocolBlocks.chain_pairs_entry hr hW

variable {sp : ACParams}
  {tr : GoldilocksTrace sp} {K : AC.CommitteeDict sp.n} {H : Set (Fin sp.n)}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {g ΔF a : Time}
  {proposer : Nat → Fin sp.n}

/-- An honest record changes only when the node signs, by recording the signed attestation. -/
theorem record_step_of_run {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    (tr.state y (i + 1)).record = (tr.state y i).record ∨
      ∃ att, tr.SignAt y i att ∧
        (tr.state y (i + 1)).record = (tr.state y i).record.recordAtt att :=
  record_step_from hrun.toLocalRun hy i

/-- **The finality pair of an honest attestation names an entry of its source's chain** (G0.2
(h)): the finality pair `(h, r)` that `fg_attest` signs (the justification of the entry state at an
entry whose previous height is justified, or one of its pending pairs) names the entry at height `h`
of an ancestor-or-self `J` of the source's entry `E` (whose root is the signed `T`). -/
theorem signed_fin_pair_entry_of_run [sp.toParams.fg.StockRule] {ini}
    (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H)
    {k : Nat} {att : FG.Att sp.n} (hs : tr.SignAt y k att) {h r : Nat}
    (hfin : att.fin = some (h, r)) :
    ∃ J ∈ (tr.state y k).fg.tree, ∃ E ∈ (tr.state y k).fg.tree, E.root = att.T ∧
      (tr.state y k).fg.Anc J E ∧ J.root = r ∧ ((tr.state y k).fg.σ J.root).h = h ∧
      ((tr.state y k).fg.σ J.root).Th = J.root := by
  obtain ⟨src, hc⟩ := hs
  have hcl := (hrun.cutLaw y hy k _ hc).1
  have hr := Compose.fg_reachable hrun.toLocalRun hy k
  change (tr.state y k).record.createAtt y ((tr.state y k).fg.σ
    ((tr.state y k).fg.σ src.root).Th) = some (att, _) at hcl
  obtain ⟨-, -, -, hT, hfp, -⟩ := FG.Record.createAtt_some hcl
  rw [hfin] at hfp
  rcases hs' : (tr.state y k).fg.blocks src.root with _ | X
  · have hg : ((tr.state y k).fg.σ src.root).Th = sp.genesisRoot := by
      rw [Store.σ_of_blocks_none hr hs']; rfl
    rw [hg, Store.σ_genesis hr] at hfp
    simp [FG.Record.finalityPair, FG.ChainState.previousHeightJustified, FG.ChainState.init] at hfp
  have hXr : X.root = src.root := Goldilocks.Store.Reachable.blocks_root hr hs'
  have hX : X ∈ (tr.state y k).fg.tree := by
    change (tr.state y k).fg.blocks X.root = some X; rw [hXr]; exact hs'
  obtain ⟨⟨E, hE, hEr, -, -, hET⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hr X hX
  rw [← hXr, ← hEr] at hfp hT
  replace hET : ((tr.state y k).fg.σ E.root).Th = E.root := hET.trans hEr.symm
  obtain ⟨hJ, hpend⟩ := chain_pairs_entry hr hE
  unfold FG.Record.finalityPair at hfp
  split_ifs at hfp with hb
  · simp only [Option.some.injEq, Prod.mk.injEq] at hfp
    obtain ⟨rfl, rfl⟩ := hfp
    obtain ⟨Z, hZ, hZE, hZr, hZh, hZT⟩ := hJ hb.1
    exact ⟨Z, hZ, E, hE, hET.symm.trans hT.symm, hZE, hZr, hZh, hZT⟩
  · rcases FG.Record.foldl_newest_mem_or_initial hfp.symm with h' | h'
    · cases h'
    · obtain ⟨Z, hZ, hZE, hZr, hZh, hZT⟩ := hpend _ (List.mem_filter.1 h').1
      exact ⟨Z, hZ, E, hE, hET.symm.trans hT.symm, hZE, hZr, hZh, hZT⟩

end Consensus.Goldilocks.Healing

end
