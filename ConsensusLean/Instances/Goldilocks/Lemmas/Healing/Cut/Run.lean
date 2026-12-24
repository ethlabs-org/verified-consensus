module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.CutBase
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

public section

/-! # Goldilocks Healing, HR.1: the FG states of the honest nodes of a run

Over a run (`Node.LocalRun`), the FG state of an honest node changes only at its accepted blocks
and processed attestations (`fg_step`; it is a reachable FG state, `Compose.fg_reachable`), its
`Σ.h_max` only grows (`hmax_mono`), its blocks other than genesis were accepted at earlier cuts
(`Compose.tree_cases`) and its pool holds attestations processed at earlier cuts
(`pool_processed`). -/

namespace Consensus.Goldilocks.Healing

open Node

variable {P : Params} {A : NodeAC P} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {proposer : Nat → Fin P.n} {H : Set (Fin P.n)} {sg : A.Msg → Fin P.n}
  {tr : RunTrace A} {ini : Fin P.n → A.State} {y : Fin P.n}

/-! ## The FG state of an honest node -/

/-- An honest signed attestation targets an entry held by its signer, at any AC start. -/
theorem signAt_entry_from (h : LocalRun proposer dg H sg tr ini) (hy : y ∈ H) {k : Nat}
    {att : FG.Att P.n} (hs : tr.SignAt y k att) :
    ∃ E ∈ (tr.state y k).fg.tree, E.root = att.T ∧ ((tr.state y k).fg.σ E.root).h = att.h := by
  obtain ⟨src, hc⟩ := hs
  exact ProtocolBlocks.exists_entry_of_createAtt (Compose.fg_reachable h hy k)
    (h.cutLaw y hy k _ hc).1

/-- One cut of an honest node: its FG state stays, accepts a block, or processes an
attestation. -/
theorem fg_step (h : LocalRun proposer dg H sg tr ini) (hy : y ∈ H) (m : Nat) :
    (tr.state y (m + 1)).fg = (tr.state y m).fg ∨
      (∃ B, tr.AcceptAt y m B ∧ (tr.state y m).fg.onBlock B = some (tr.state y (m + 1)).fg) ∨
      ∃ a, tr.AttCallAt y m a ∧
        (tr.state y (m + 1)).fg = (tr.state y m).fg.onAttestation a := by
  by_cases hc : tr.IsCall y m
  · obtain ⟨c, hc⟩ := hc
    rw [Trace.state_succ_of_call _ hc]
    have hs := h.cutLaw y hy m c hc
    rcases c with ⟨⟨B, _ | _⟩ | a | ⟨C, _ | a⟩⟩ | ℓ
    · exact Or.inl (by rw [hs.2])
    · exact Or.inr (Or.inl ⟨B, hc, hs.2.1⟩)
    · exact Or.inr (Or.inr ⟨a, hc, hs.1⟩)
    · exact Or.inl (by rw [hs.2])
    · exact Or.inl hs.2.1
    · exact Or.inl hs.2.2.1
  · rw [Trace.state_succ_of_not _ fun c hc' => hc ⟨c, hc'⟩]
    exact Or.inl rfl

/-- `Σ.h_max` of an honest node only grows. -/
theorem hmax_mono (h : LocalRun proposer dg H sg tr ini) (hy : y ∈ H) :
    Monotone fun m => (tr.state y m).fg.hmax := by
  refine monotone_nat_of_le_succ fun m => ?_
  rcases fg_step h hy m with he | ⟨B, -, hB⟩ | ⟨a, -, he⟩
  · rw [he]
  · obtain ⟨pr, σ', -, -, -, -, -, he⟩ := Store.onBlock_eq_some hB
    rw [he, (Store.addAtts_eq _ _).choose_spec, (Store.updateFinality_spec _ _).2.2.2.1]
    exact le_max_left _ _
  · obtain ⟨atts, ha⟩ := (tr.state y m).fg.onAttestation_eq a
    rw [he, ha]

/-- A block that an honest node accepts at cut `k` is in its FG state after the cut. -/
theorem accept_mem_from (h : LocalRun proposer dg H sg tr ini) (hy : y ∈ H) {k : Nat}
    {B : A.Blk} (hA : tr.AcceptAt y k B) : B ∈ (tr.state y (k + 1)).fg.tree := by
  rw [tr.state_succ_of_call hA, (Store.tree_grows _ _ _ _
    (Compose.fg_reachable h hy k)).1 B _ (h.cutLaw y hy k _ hA).2.1]
  exact Set.mem_insert _ _

/-- Ancestry inside the honest blocks below a block of an honest tree is ancestry in that tree
(honest trees are parent-closed down to genesis), at any start. -/
theorem store_anc_of_honest_anc_from (h : LocalRun proposer dg H sg tr ini)
    (hnc : Compose.NoCollRun dg tr) (hy : y ∈ H) {k : Nat} {B C : A.Blk}
    (hBC : Anc (tr.HonestBlocks H) B C) (hC : C ∈ (tr.state y k).fg.tree) :
    (tr.state y k).fg.Anc B C :=
  Consensus.ProtocolBlocks.anc_of_anc_universe (Compose.fg_reachable h hy k)
    (Compose.honest_blocks_coherent h hnc) (fun _ hX => ⟨y, hy, k, hX⟩) hBC hC

/-- An attestation in the pool of an honest node was processed by it at an earlier cut. -/
theorem pool_processed (h : LocalRun proposer dg H sg tr ini) (hy : y ∈ H)
    {m : Nat} {a : FG.Att P.n}
    (ha : a ∈ (tr.state y m).fg.atts) : ∃ k < m, tr.ProcessAttAt y k a := by
  induction m with
  | zero =>
    change a ∈ (tr.init y).fg.atts at ha
    rw [h.init y hy] at ha
    cases ha
  | succ m ih =>
    have lift : a ∈ (tr.state y m).fg.atts → ∃ k < m + 1, tr.ProcessAttAt y k a := fun ha =>
      let ⟨k, hk, hp⟩ := ih ha
      ⟨k, by omega, hp⟩
    rcases fg_step h hy m with he | ⟨B, hA, hB⟩ | ⟨b, hb, he⟩
    · exact lift (he ▸ ha)
    · obtain ⟨_, _, -, -, -, -, -, -, hatts⟩ := Store.onBlock_fields hB
      exact (hatts a ha).elim lift fun ha => ⟨m, by omega, Or.inr ⟨B, hA, ha⟩⟩
    · rcases (Store.onAttestation_fields _ b).2.2 a (he ▸ ha) with ha | rfl
      · exact lift ha
      · exact ⟨m, by omega, Or.inl hb⟩

end Consensus.Goldilocks.Healing

end
