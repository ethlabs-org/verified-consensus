module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Service
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldSafety
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Settle
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Ready
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Geo
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick

public section

/-! # Goldilocks Healing: settled-phase geometry (H.3 (c3))

The pieces of the settled-phase geometry that remain; the geometry itself, its aligned readers
and its relay to the proposer are removed with HS.4 and HR.3 (retired, owner decision):

* **`JMax`**: `Σ.h_j` is at least the justified height of every held state whose `J` is a held
  block extending `Σ.F`, an FG store invariant (`jMax_of_reachable`).
* **The voter block tree**: a block stamped before the freeze was held by the voter at an earlier
  call (`stamp_origin`, `readPoint_blockStamp_eq`).
* **The proposal**: the walk starts at an anchor in the viable tree (`getAnchor_viable`), and the
  proposal's parent is a viable head (`proposal_head_viable`); an `ac_proposal` cut is the second
  cut of a tick (`proposal_call_tick`). -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload gbar)

/-! ## Stores -/

section Stores

variable {P : Params} {ACP : Type} {acp₀ : ACP}

/-- **The justification cache is maximal**: `Σ.h_j` is at least the justified height of every
held state whose justification is a held block extending `Σ.F` (`update_finality` takes the
lex-greatest such justification, and `Σ.F` only moves up). -/
def JMax (st : Store P ACP) : Prop :=
  ∀ B ∈ st.tree, ∀ X ∈ st.tree, X.root = (st.σ B.root).J → st.Anc st.F X →
    (st.σ B.root).hj ≤ st.hj

theorem jMax_iff (st : Store P ACP) : JMax st ↔ ∀ B ∈ st.tree, ∀ X ∈ st.tree,
    X.root = (st.σ B.root).J → st.Anc st.F X → (st.σ B.root).hj ≤ st.hj := by
  rfl

/-- **`JMax` holds at every reachable FG state.** -/
theorem jMax_of_reachable {st : Store P ACP} (hr : st.Reachable acp₀) : JMax st :=
  (Consensus.ProtocolBlocks.jMax_iff st).1 (Consensus.ProtocolBlocks.jMax_of_reachable hr)

end Stores

/-! ## The AC side: stamps, early votes, the proposal's parent -/

section ACFacts

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {tr : AC.GTrace sp FGP}

/-- **Where a block stamp comes from**: after an honest call, the stamp of a block of its frame is
genesis's, or the time of an earlier call of the node whose frame holds the block (the call that
accepted it, or a restart's replay). -/
theorem stamp_origin {ini} (h : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n}
    (hy : y ∈ H) :
    ∀ i (ℓ : ACLabel (AC.goldilocksAC sp FGP)), tr.CallAt y i ℓ → ∀ X ∈ ℓ.frame.tree,
      X.root = sp.genesisRoot ∨ ∃ k ≤ i, ∃ ℓk : ACLabel (AC.goldilocksAC sp FGP),
        tr.CallAt y k ℓk ∧ X ∈ ℓk.frame.tree ∧
          (tr.post i).blockStamp X.root = AC.ETime.of (tr.time k) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro ℓ hc X hX
    have hexec := h.exec i ℓ hc.2 (hc.1 ▸ hy)
    rw [hc.1] at hexec
    obtain ⟨Φ, hok, hpre⟩ : ∃ Φ, (AC.goldilocksAC sp FGP).CallOK U Φ (tr.time i) ℓ.call
        ℓ.frame ∧ ∀ X ∈ Φ.tree, X.root = sp.genesisRoot ∨ ∃ k ≤ i,
          ∃ ℓk : ACLabel (AC.goldilocksAC sp FGP), tr.CallAt y k ℓk ∧ X ∈ ℓk.frame.tree ∧
            (tr.state y i).blockStamp X.root = AC.ETime.of (tr.time k) := by
      rcases h.frameLaw y hy i ℓ hc with ⟨-, Φ₀, ⟨htree, hroot, -, -, -⟩, -, hok⟩ |
        ⟨j, ℓ', hj, hc', hnb, hok⟩
      · refine ⟨Φ₀, hok, fun X hX => Or.inl ?_⟩
        rw [htree, Set.mem_singleton_iff] at hX
        rw [hX, hroot]
      · refine ⟨ℓ'.frame, hok, fun X hX => ?_⟩
        rw [tr.state_of_lastCall hc' hj hnb]
        exact (ih j hj ℓ' hc' X hX).imp_right fun ⟨k, hk, ℓk, h1, h2, h3⟩ =>
          ⟨k, hk.trans hj.le, ℓk, h1, h2, h3⟩
    obtain ⟨hblk, hrst, hoth⟩ := AC.step_blockStamp_eq y (tr.state y i) hok.1.1
      (h.time_nonneg i) ℓ.call
    rw [hexec] at hblk hrst hoth
    generalize hcall : ℓ.call = c at hok hblk hrst hoth
    cases c with
    | block B =>
      rw [hblk B rfl, Function.update_apply]
      obtain ⟨hin, hs, -, -⟩ := hok
      split_ifs with hXB
      · exact Or.inr ⟨i, le_rfl, ℓ, hc, hX, rfl⟩
      · rw [hs.tree_eq] at hX
        exact hpre X (hX.1.resolve_left fun h => hXB (h ▸ rfl))
    | restart =>
      rw [hrst rfl X hX]
      split_ifs with hg
      · exact Or.inl hg
      · exact Or.inr ⟨i, le_rfl, ℓ, hc, hX, rfl⟩
    | message m => rw [hoth (fun _ => by simp) (by simp)]; exact hpre X (hok.2.1 ▸ hX)
    | _ => rw [hoth (fun _ => by simp) (by simp)]; exact hpre X (hok.2 ▸ hX)

/-- The anchor of a walk is in the viable tree of the whole frame tree when `fc_root` is: it is
`fc_root` or the deepest live lock block, a candidate at least as deep as `fc_root`. -/
theorem getAnchor_viable {Φ : AC.Frm sp.n FGP} (hΦ : FrameOK Φ) (A : AC.ACState sp.n) (t : Time)
    (hfc : Φ.F ∈ Φ.viableTree Φ.tree) : AC.getAnchor sp A Φ t ∈ Φ.viableTree Φ.tree :=
  AC.getAnchor_viable hΦ ⟨_, hfc⟩ A t

/-- **The parent of an honest proposal is a viable head** of the proposer's frame when `fc_root`
has a viable head above it (requirement 1: the walk starts at the anchor, in the viable tree), for
starts up to the vote permission. -/
theorem proposal_head_viable {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {y : Fin sp.n} (hy : y ∈ H) {k : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)}
    (hc : tr.CallAt y k ℓ) (hcall : ℓ.call = .proposal) {σ : Nat}
    (hk : tr.time k = sp.toParams.slotTime σ) {d : DutyHead sp.n FGP (Payload sp.n)}
    {pay : Payload sp.n} (hp : (AC.acProposal sp (tr.state y k) ℓ.frame (tr.time k)).2 =
      some (d, pay)) (hfc : ℓ.frame.F ∈ ℓ.frame.viableTree ℓ.frame.tree) :
    d.head ∈ ℓ.frame.viableHeads := by
  obtain ⟨Φp, tp, hreach, htp, hok⟩ := Compose.pre_reachable hr hy hc
  have hΦ : FrameOK ℓ.frame := hok.1.1
  have hΦp : ℓ.frame = Φp := by
    have := hok.2
    rwa [hcall] at this
  have hOK := ((AC.interface_requirements_from sp FGP (hini y)).1 y U hr.coherent _ _ _
    (ACInterface.reachableAtFrom_iff.1 hreach)).1 σ (hk ▸ htp) d pay
    (by rw [← hk, ← hΦp]; exact hp)
  rw [← hΦp] at hOK
  refine hOK.2 ?_
  obtain ⟨rfl, -⟩ := AC.acProposal_data hp
  exact getAnchor_viable hΦ _ _ hfc

end ACFacts

/-! ## The run: the proposal call of a tick -/

section RunCuts

variable {P : Params} {A : NodeAC P} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {H : Set (Fin P.n)} {sg : A.Msg → Fin P.n} {tr : RunTrace A} {proposer : Nat → Fin P.n}

/-- **An `ac_proposal` cut is the second cut of a tick** (C0.4): no other handler makes one, and
in a tick it follows `ac_on_tick` at once. -/
theorem proposal_call_tick {ini} (h : Node.LocalRun proposer dg H sg tr ini)
    {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel A} (hc : tr.CallAt y i (.ac ℓ)) (hp : ℓ.call = .proposal) :
    ∃ j, i = j + 1 ∧ tr.TickAt proposer dg y j (tr.time i) := by
  obtain ⟨j, e, q, hg, rfl, hq⟩ := Compose.call_in_group h hy hc
  obtain ⟨x, fgDue, rfl⟩ := Compose.exec_ac_proposal y (tr.state y j) (tr.time (j + q)) e
    (List.mem_of_getElem? hq) hp
  have hq1 := (Compose.onTick_ac_index y (tr.state y j) (tr.time (j + q)) x fgDue hq).1 hp
  exact ⟨j, by omega, x, fgDue, hg⟩

end RunCuts

end Consensus.Goldilocks.Healing

end
