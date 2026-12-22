module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocksEff
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotPending
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotDrained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportFollow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastProposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts

/-! # `NextSlotFastCarry` without the supported-target disjunction

`nextSlotFastCarry_of_frameDomain` (`Compat/ProposerCover`) asks, besides each previous-slot lock's
target line (`hlock`), that every supported target of every slot-`s` tally be above or below the
proposer's finalized block (`hF`). That premise quantifies over faulty support and is not needed:
the lock writer's optimistic supporters refine the lock's target, so when the target's honest
blocks are above the finalized block theirs are too (`prevSlotLock_comparable`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- **An honest supporter of an optimistic writer's quorum**, honest at the horizon and seated
in the slot's committee (`optimisticSupporter_emitted` with both facts kept): three quarters of
the committee support the confirmed node and fewer than half of the seats are faulty. -/
private theorem honest_optimistic_supporter (hv : (epbsSystem ep V).Valid r) {s : Nat}
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {v₁ : V} {j₁ : Nat} {q : Tally (Fintype.card V)} {x' : Node}
    (hk : q.kind = .optimistic) (hqs : q.slot = s) (hj₁ : j₁ < r.2.events.length)
    (hp : ReadPooled r v₁ j₁ q) (hc : Compat.Confirms (Family.params (Reads.atCut r v₁ j₁)) q x') :
    ∃ a ∈ optimisticSupporters q x', ∃ ja, EmittedAt r a ja ∧ a.slot = s ∧
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon ∧ a.signer ∈ r.2.sel (.c1 s) := by
  set seats := r.2.sel (.c1 s)
  set F := seats.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon
  set S := (optimisticSupporters q x').image Ballot.signer
  obtain ⟨hQq, hQs⟩ := optimistic_quorum hk hc
  have hSseats : S ⊆ seats := by
    intro k hk'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
    have := hp.seated hv b (Finset.mem_union_right _ (hQs b hb).1)
    rw [hqs] at this
    exact this
  have hQ' : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card := hQq
  obtain ⟨k, hkS, hkF⟩ : ∃ k ∈ S, k ∉ F := by
    by_contra hall
    push Not at hall
    have := Finset.card_le_card (show S ⊆ F from hall)
    omega
  have hkh : r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    by_contra h
    exact hkF (Finset.mem_filter.mpr ⟨hSseats hkS, h⟩)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hkS
  obtain ⟨hasl, u, hu⟩ := readPooled_iff.mp hp a (Finset.mem_union_right _ (hQs a ha).1)
  have hτ : r.2.cutTime (j₁ + 1) ≤ r.2.horizon := by
    have hv' : r.2.ExecutionValid := hv
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hj₁]
    exact (hv'.in_horizon _ (List.getElem_mem hj₁)).2
  obtain ⟨ja, -, he⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hj₁) hu
    (fun hf => hkh (r.2.point.faultyAt_mono hτ hf))
  exact ⟨a, ha, ja, he, hasl.trans hqs, hkh, hSseats hkS⟩

/-- A node refining-below another, read at an honest block of its root, gives an honest block of
the other's root above it. -/
private theorem honest_anc_of_runExtends (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r)
    {x y : Node} (hxr : X.root = x.root) (h : RunExtends r x y) :
    ∃ Y ∈ HonestBlocks r, Y.root = y.root ∧ Goldilocks.Anc (HonestBlocks r) X Y := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp h
  have hxe : x = ⟨X.root, x.status⟩ := by
    cases x; simp only [Node.mk.injEq, and_true]; exact hxr.symm
  rw [hxe] at hE
  exact anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hX hE

open Classical in
/-- **The lock writer's honest supporter** for a slot-`s` lock held at an honest cut before
`ts(s + 1)`: its writing read is optimistic, and an honest seated supporter `a` of slot `s`
extends the lock's target (`honest_optimistic_supporter`). -/
private theorem prevSlotLock_supporter (hv : (epbsSystem ep V).Valid r) {s : Nat}
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {w : V} {n : Nat} (hn : n ≤ r.2.events.length) (hwn : r.2.point.HonestAt w (r.2.cutTime n))
    (hnt : r.2.cutTime n < slotStart r (s + 1)) {l : Lock}
    (hl : l ∈ (Reads.atCut r w n).node.ac.locks) (hls : l.slot = s) :
    ∃ a ja, EmittedAt r a ja ∧ a.slot = s ∧ r.2.point.HonestAt (r.2.key a.signer) r.2.horizon ∧
      a.signer ∈ r.2.sel (.c1 s) ∧ RunExtends r l.target a.target := by
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  obtain ⟨v₁, j₁, q, x', hWr, -⟩ := lock_writer_atCut hv hn hwn hl
  obtain ⟨hjn, hj₁, hh₁, hq, hqs, hp, hc, hxx'⟩ := writtenBy_iff.mp hWr
  have hk : q.kind = .optimistic := writtenBy_optimistic_of_early hv hWr (by
    have := hmono (j₁ + 1) n (by omega) hn
    change r.2.cutTime (j₁ + 1) ≤ r.2.cutTime n at this
    have hQs : slotStart r (s + 1) = 4 * r.1.ΔAC * (l.slot + 1 : Nat) := by rw [hls]; rfl
    have hΔ := r.1.ΔAC_pos
    linarith)
  obtain ⟨a, ha, ja, hae, has, hah, hseat⟩ :=
    honest_optimistic_supporter hv hHalf hk (hqs.trans hls) hj₁ hp hc
  exact ⟨a, ja, hae, has, hah, hseat, runExtends_trans hxx'
    (runExtends_of_tally hv hj₁ hh₁ hq (mem_optimisticSupporters.mp ha).2.1)⟩

/-- **Named input (`hFB`, node form): the proposer's finalized block is comparable with the
previous slot's honest HEAD targets.** At the proposal `Q` (event `i`), the node
`⟨F, PENDING⟩` of the finalized block `F` of the proposer's store at the cut before the event is
below or above every horizon-honest HEAD target of slot `Q.slot − 1`. Implied by
`ProposerFloorPrev` (`proposerNodeFloorPrev_of_floor`). -/
def ProposerNodeFloorPrev (r : (epbsSystem ep V).Run) (i : Nat) (Q : Beacon (Fintype.card V)) :
    Prop :=
  ∀ a j, EmittedAt r a j → a.slot + 1 = Q.slot →
    r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
    RunExtends r ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ a.target ∨
      RunExtends r a.target ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩

theorem proposerNodeFloorPrev_iff {i : Nat} {Q : Beacon (Fintype.card V)} :
    ProposerNodeFloorPrev r i Q ↔ ∀ a j, EmittedAt r a j → a.slot + 1 = Q.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      RunExtends r ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ a.target ∨
        RunExtends r a.target ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ :=
  Iff.rfl

/-- The finalized block of an honest proposer's store at the cut before its proposal is an honest
block. -/
private theorem proposerF_honest (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot) :
    (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F ∈ HonestBlocks r := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  obtain ⟨pp, e, he, -⟩ := proposal_call_logged hQ.1 hpos
  have hpp := (List.getElem?_eq_some_iff.mp he).1
  have hil : i < r.2.events.length := (isCall_of_log_index hpp).1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  have hyc : r.2.point.HonestAt (r.2.key Q.proposer) (r.2.cutTime i) := fun hf =>
    hyi (r.2.point.faultyAt_mono (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key Q.proposer) i)).1
  exact store_subset_honestBlocks hv hil.le hyc (Goldilocks.Store.cache_invariants _ _ _ _ hR).1

open Classical in
/-- **A previous-slot lock's target is comparable with the proposer's finalized block, from the
node floor**: an honest seated supporter's target `a` extends the lock's target
(`prevSlotLock_supporter`) and is comparable with `⟨F, PENDING⟩` (`ProposerNodeFloorPrev`). If
`⟨F, PENDING⟩` is below `a`, the lock's target and `⟨F, PENDING⟩` are comparable as two nodes
below `a`; if `a` is below `⟨F, PENDING⟩`, so is the lock's target. -/
theorem prevSlotLock_F_of_nodeFloor (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i s : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hs : Q.slot = s + 1)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    (hFB : ProposerNodeFloorPrev r i Q)
    {w : V} {n : Nat} (hn : n ≤ r.2.events.length) (hwn : r.2.point.HonestAt w (r.2.cutTime n))
    (hnt : r.2.cutTime n < slotStart r Q.slot) {l : Lock}
    (hl : l ∈ (Reads.atCut r w n).node.ac.locks) (hls : l.slot = s) :
    (∀ D ∈ HonestBlocks r, D.root = l.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F D) ∨
      RunExtends r l.target ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ := by
  obtain ⟨a, ja, hae, has, hah, -, hla⟩ := prevSlotLock_supporter hv hHalf hn hwn (hs ▸ hnt) hl hls
  rcases proposerNodeFloorPrev_iff.mp hFB a ja hae (by omega) hah with hFa | haF
  · have hFH := proposerF_honest hv hQ (by omega)
    rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hFa hla) with hFl | hlF
    · left
      intro D' hD' hD'r
      obtain ⟨D'', hD'', hD''r, hFD'⟩ := honest_anc_of_runExtends hv hnc hFH rfl hFl
      obtain rfl : D'' = D' := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held hD'')
        (honestBlocks_subset_held hD') (hD''r.trans hD'r.symm)
      exact hFD'
    · exact Or.inr hlF
  · exact Or.inr (runExtends_trans hla haF)

/-- **The proposer-frame line of a previous-slot fast lock, over its effective target**
(`WindowLockLine` with the status clause asked of `effTarget r l`): every block `R` of the target's
root held above the proposer's finalized block is in the viable tree of the proposer's erased read
frame, and for a FULL or EMPTY effective target it is a viable head or has a viable-tree child
binding that status. A presented EMPTY target that no honest exact-target ballot chose is
effectively PENDING, so only the first clause is asked of it. -/
def WindowLockLineEff (r : (epbsSystem ep V).Run) (i : Nat) (Q : Beacon (Fintype.card V)) :
    Prop :=
  ∀ (w : V) (n : Nat) (l : Lock), n ≤ r.2.events.length →
    r.2.point.HonestAt w (r.2.cutTime n) → r.2.cutTime n < slotStart r Q.slot →
    l ∈ (Reads.atCut r w n).node.ac.locks → l.fast = true → l.slot + 1 = Q.slot →
    ∀ R ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.fg.tree, R.root = l.target.root →
      (Reads.atCut r (r.2.key Q.proposer) i).node.fg.Anc
        (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F R →
      let Φ := eraseFrame (Goldilocks.Node.frame
        (proposalRead ep r i (r.2.key Q.proposer) (4 * r.1.ΔAC * Q.slot)).node)
      eraseBlock R ∈ Φ.viableTree Φ.tree ∧ ((effTarget r l).status ≠ .pending →
        eraseBlock R ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree,
          ChildBinds (eraseBlock R) C (effTarget r l).status)

theorem windowLockLineEff_iff {i : Nat} {Q : Beacon (Fintype.card V)} :
    WindowLockLineEff r i Q ↔ ∀ (w : V) (n : Nat) (l : Lock), n ≤ r.2.events.length →
      r.2.point.HonestAt w (r.2.cutTime n) → r.2.cutTime n < slotStart r Q.slot →
      l ∈ (Reads.atCut r w n).node.ac.locks → l.fast = true → l.slot + 1 = Q.slot →
      ∀ R ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.fg.tree, R.root = l.target.root →
        (Reads.atCut r (r.2.key Q.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F R →
        let Φ := eraseFrame (Goldilocks.Node.frame
          (proposalRead ep r i (r.2.key Q.proposer) (4 * r.1.ΔAC * Q.slot)).node)
        eraseBlock R ∈ Φ.viableTree Φ.tree ∧ ((effTarget r l).status ≠ .pending →
          eraseBlock R ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree,
            ChildBinds (eraseBlock R) C (effTarget r l).status) :=
  Iff.rfl

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **`NextSlotFastCarryEff` at a warm proposal from the node floor**: as
`nextSlotFastCarryEff_of_window_warm`, with the proposer's floor in node form
(`ProposerNodeFloorPrev`, through `prevSlotLock_F_of_nodeFloor`). -/
theorem nextSlotFastCarryEff_of_window_warm_nodeFloor {g b : Time} {s₀ N : Nat}
    (hh : RunHealthy r g) (hnet : NetService r g b)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hmargin : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N)
    (hFB : ProposerNodeFloorPrev r i Q) (hLine : WindowLockLineEff r i Q) :
    NextSlotFastCarryEff r Q := by
  have hv := hh.clean.1
  have hnc := hh.clean.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have hHl := hh.healthy
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  set s := Q.slot - 1 with hsdef
  have hs : Q.slot = s + 1 := by omega
  have hpos : 0 < Q.slot := by omega
  have hsm {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hgs : g ≤ 4 * r.1.ΔAC * s := by
    have h1 := hsm (show s₀ ≤ s by omega)
    change slotStart r s₀ ≤ 4 * r.1.ΔAC * s at h1
    linarith only [h1, hg, le_max_left g 0, hΔ]
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hz : evtTime r i ≤ b := by
    rw [hit]; have := hsm (show Q.slot ≤ N by omega); linarith only [this, hNb, hΔ]
  have hFk := committeeHonestHalf_of_healthy_gst hv hHl hgs
  have hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats := by
    have hstart : 4 * r.1.ΔAC * s ≤ r.2.horizon := by
      have h2 : (4 * r.1.ΔAC * Q.slot : Time) ≤ r.2.horizon :=
        (hv.in_horizon _ (List.mem_of_getElem? hQ.1.1)).2
      have h3 := hsm (show s ≤ Q.slot by omega)
      change 4 * r.1.ΔAC * (s : Time) ≤ 4 * r.1.ΔAC * Q.slot at h3
      linarith only [h2, h3]
    exact committeeHonestHalf_iff.mp hFk s le_rfl hstart
  have hgw : g ≤ slotStart r (Q.slot - 1) := hgs
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  have hQH := honestProposal_mem_honestBlocks hv hnc hQ hpos
  have hrs := restarts_le_of_healthy hv hHl hgs (r.2.key Q.proposer) i
  have hσF := committeeHonestHalf_of_healthy_gst hv hHl hgs
  rw [nextSlotFastCarryEff_iff]
  intro w n hn hwn hnt l hl hlf hls
  have hFl := prevSlotLock_F_of_nodeFloor hv hnc hQ hs hHalf hFB hn hwn hnt hl (by omega)
  obtain ⟨a, ja, hae, has, -, -, hla⟩ :=
    prevSlotLock_supporter hv hHalf hn hwn (hs ▸ hnt) hl (by omega)
  have hLn := windowLockLineEff_iff.mp hLine w n l hn hwn hnt hl hlf hls
  rcases effTarget_cases (r := r) (l := l) with he | ⟨he, -⟩
  · rw [he]
    refine prevSlotLock_comparable hv hnc hnet hQ.1 hs hyi (proposal_isCall hQ.1 hpos) hz hrs hgs
      (honestEmitsOnce_of_run hv) hHalf hQH hn hwn hnt hl hlf hσF le_rfl (by omega) hFl ?_
    rintro ⟨R, hR, hRr, hFR⟩
    obtain ⟨hbV, hTop⟩ := hLn R hR hRr hFR
    rw [he] at hTop
    exact proposerDomain_of_viable hv hnc (relayed_of_valid hh.clean.1).1
      (relayed_of_valid hh.clean.1).2 hnet hHl hQ.1 hpos hyi
      (proposal_isCall hQ.1 hpos) hz hgw hae (by omega) hla hbV hRr.symm hTop
  · have htl := effTarget_runExtends_of_held hv hn hwn hl
    rw [he] at htl ⊢
    refine prevSlotLock_comparable_pending hv hnc hnet hQ.1 hs hyi (proposal_isCall hQ.1 hpos) hz
      hrs hgs (honestEmitsOnce_of_run hv) hHalf hQH hn hwn hnt hl hlf hσF le_rfl (by omega) hFl ?_
    rintro ⟨R, hR, hRr, hFR⟩
    obtain ⟨hbV, -⟩ := hLn R hR hRr hFR
    exact proposerDomain_of_viable hv hnc (relayed_of_valid hh.clean.1).1
      (relayed_of_valid hh.clean.1).2 hnet hHl hQ.1 hpos hyi
      (proposal_isCall hQ.1 hpos) hz hgw hae (by omega) (runExtends_trans htl hla) hbV hRr.symm
      (fun h => (h rfl).elim)

end Consensus.EpbsGoldilocks

end
