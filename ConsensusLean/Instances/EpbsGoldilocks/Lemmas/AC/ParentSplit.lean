module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Entry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput

/-! # The immediate parent split at an A1.1 cast

The proposer's walk at its read state ends at the proposal's parent `B` with the status chosen
there, because no lock refines a node of `B`'s slot before the slot starts. A voter that agrees on
the HEAD scores, both status children and the PTC pools at `B`'s slot, and is FULL-bound exactly
when the proposal binds FULL, chooses the same status at `B`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

section Run

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
variable (r : (epbsSystem ep V).Run)

/-- **The proposer's read state replays its recorded tally, and its walk names the proposal's
parent and binding.** -/
theorem proposed_read_walk {s i : Nat}
    {C : Beacon (Fintype.card V)} (hCs : C.slot = s + 1) (hC : Proposed ep r i C)
    {qp : Tally (Fintype.card V)}
    (hpq : qp ∈ Reads.talliesAt r (r.2.key C.proposer) i) (hpk : qp.kind = .proposer) :
    let t : Time := 4 * r.1.ΔAC * (s + 1 : Nat)
    let L := proposalRead ep r i (r.2.key C.proposer) t
    let sp := Family.params L
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    let w := AC.walk sp A Φ t true
    w.1.tallies = qp :: A.tallies ∧ qp.frame = Φ ∧ qp.time = t ∧ qp.emittedHead = none ∧
      C.parent = some w.2.2.head.root ∧
      C.acPayload.parentPayload = (if w.2.1.status = .full then
        some w.2.2.head.acPayload.bid.digest else none) := by
  intro t L sp A Φ w
  have hpos : 0 < C.slot := by omega
  have hread := proposed_walk_read hC hpos
  rw [hCs] at hread
  obtain ⟨-, q, hq, hw, hk, huniq, hpar, hpay, -, -⟩ := hread
  obtain rfl := huniq qp hpq hpk
  have he := (List.cons.inj hw).1
  have hdom := proposer_tally_domain sp A Φ t hw
  refine ⟨hw, hdom.1, ?_, ?_, hpar, hpay⟩
  · rw [← he]
  · rw [← he]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The recorded proposer tally replays the proposer's read state** (the `WalkInput` conjunct
of A1.1). -/
theorem proposed_read_walkInput {s i : Nat} {C : Beacon (Fintype.card V)}
    (hCs : C.slot = s + 1) (hC : Proposed ep r i C) {qp : Tally (Fintype.card V)}
    (hpq : qp ∈ Reads.talliesAt r (r.2.key C.proposer) i) (hpk : qp.kind = .proposer) :
    WalkInput (Family.params (Reads.atCut r (r.2.key C.proposer) i)) qp true
      (eraseState (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac) := by
  obtain ⟨hw, hfr, htm, hno, -, -⟩ := proposed_read_walk r hCs hC hpq hpk
  have hq' : {qp with emittedHead := none} = qp := by cases qp; simp_all
  unfold WalkInput
  refine Eq.trans ?_ (congrArg (fun x : Tally (Fintype.card V) => x :: _) hq'.symm)
  rw [hfr, htm]
  exact hw

/-- A block of an AC store at a cut whose slot is positive is the beacon of a proposer-signed
item the node has seen, an object delivered to it or released by it before the next event. -/
private theorem held_block_item (v : V) (e : Nat)
    {E : Beacon (Fintype.card V)} {u : Time}
    (hE : (E, u) ∈ (Reads.atCut r v e).node.ac.blocks) (hs : 0 < E.slot) :
    ∃ o i, o.msg = .item i ∧ o.auth = .signed E.proposer (.proposer E.slot) ∧
      E = i.beacon ep.genesisRoot (r.2.hash i) E.proposer ∧
      FGProjection.RunCuts.Src r.2 v e o := by
  obtain ⟨-, -, -, hB⟩ := (Family.seenFrom_iff _ _ _).mp (Family.seenFrom_atCut r v e)
  have hng : E.parent.isSome = true ∨ E.root ≠ ep.genesisRoot := by
    by_contra hc
    push Not at hc
    obtain ⟨hp, hr⟩ := hc
    obtain ⟨hreach, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v e)
    obtain ⟨X, hX, hXE⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v e)).2.1 E u hE
    obtain ⟨-, ⟨hinj, -⟩, hg, -⟩ := Store.accepted_tree _ _ _ _ hreach
    have hXr : X.root = ep.genesisRoot := by
      rw [← hr, ← hXE]; rfl
    have hXg := hinj hX hg (hXr.trans rfl)
    have : E.slot = 0 := by rw [← hXE, hXg]; rfl
    omega
  obtain ⟨o, ho, i, hm, ha, hEi⟩ := hB (E, u) hE hng
  have hheld := FGProjection.RunCuts.held_stateBefore r.2 e v
  exact ⟨o, i, hm, ha, hEi, ((FGProjection.Calls.held_iff.mp hheld).1 o ho).self⟩

/-- The selected signer of a proposer role is unique. -/
private theorem proposer_sel_unique (hv : (epbsSystem ep V).Valid r) {s : Nat}
    {k k' : Fin (Fintype.card V)} (hk : k ∈ r.2.sel (.proposer s))
    (hk' : k' ∈ r.2.sel (.proposer s)) : k = k' := by
  have h := hv.selValid (.proposer s)
  change (r.2.sel (.proposer s)).card = min 1 (Fintype.card V) at h
  exact Finset.card_le_one.mp (h ▸ min_le_left _ _) k hk k' hk'

/-- A proposer-signed item a node's tick releases is signed by a selected key. -/
private theorem released_item_selected {v : V} {o : Wire.Object (Fintype.card V)} {t : Time}
    (hr : r.2.releases v o t) {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it)
    {k : Fin (Fintype.card V)} {s : Nat} (ha : o.auth = .signed k (Role.proposer s)) :
    k ∈ r.2.sel (.proposer s) := by
  obtain ⟨-, -, i, he, ho⟩ := released_proposer_item_tick hr hm ha
  simp only [Model.Run.releasesAt, he] at ho
  exact r.2.tick_selected _ _ _ ho ha

/-- A positive-slot block held at a cut is the honest proposal of that slot, already released. -/
theorem held_eq_proposal (hv : (epbsSystem ep V).Valid r) {i e : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) {v : V}
    {E : Beacon (Fintype.card V)} {u : Time}
    (hE : (E, u) ∈ (Reads.atCut r v e).node.ac.blocks) (hEs : E.slot = C.slot)
    (hpos : 0 < C.slot)
    (hhon : ∀ j < e, ∀ O τ, r.2.events[j]? = some (.deliver v O τ) →
      r.2.key C.proposer ∉ r.2.faultyAt τ) : E = C ∧ i < e := by
  obtain ⟨htick, oC, hoC, it, hmC, haC, hCit⟩ := hC
  have hrC : r.2.releases (r.2.key C.proposer) oC (4 * r.1.ΔAC * C.slot) := ⟨i, Or.inl htick, hoC⟩
  have hselC := released_item_selected r hrC hmC haC
  obtain ⟨o, it', hm, ha, hEi, hsrc⟩ := held_block_item r v e hE (hEs.symm ▸ hpos)
  rw [hEs] at ha
  obtain ⟨k, hk, t, hs, ho, hkey⟩ : ∃ k < e, ∃ t,
      r.2.SendsAt (r.2.key C.proposer) k t ∧ o ∈ r.2.releasesAt k ∧ E.proposer = C.proposer := by
    rcases (FGProjection.RunCuts.src_iff r.2).mp hsrc with
      ⟨j, hj, O, τ, he, hpart⟩ | ⟨j, hj, τ, hsend, hrel⟩
    · have hsel := hv.credentials.2 j v O τ he o hpart _ _ ha
        (fun b hb => by have := hm.symm.trans hb; cases this)
      have hkey := proposer_sel_unique r hv hsel hselC
      rw [hkey] at ha
      obtain ⟨k, hk, t, hs, ho⟩ := FGProjection.RunCuts.signed_part_released r.2 hv
        (Or.inr he) hpart ha (hhon j hj O τ he)
      exact ⟨k, hk.trans_lt hj, t, hs, ho, hkey⟩
    · have hsel := released_item_selected r ⟨j, hsend, hrel⟩ hm ha
      have hkey := proposer_sel_unique r hv hsel hselC
      rw [hkey] at ha
      have hv' := FGProjection.RunCuts.releasesAt_signed r.2 hsend hrel ha
      exact ⟨j, hj, τ, hv' ▸ hsend, hrel, hkey⟩
  rw [hkey] at ha
  have hoo := released_proposer_item_unique hv.nodup ⟨k, hs, ho⟩ hrC hm hmC ha haC
  obtain ⟨_, rfl, he⟩ := released_proposer_item_tick_at hs ho hm ha
  have hki := (hv.nodup.getElem?_inj (List.getElem?_eq_some_iff.mp he).1).mp (he.trans htick.symm)
  refine ⟨?_, hki ▸ hk⟩
  subst hoo
  have hii : it' = it := by rw [hm] at hmC; cases hmC; rfl
  subst hii
  rw [hEi, hCit, hkey]

/-- **No second proposal of the slot at a cast.** Every block of slot `s + 1` in the frame of
a voter's cast is, up to erased payment evidence, the honest proposal `C` of that slot. -/
theorem slot_succ_tree_unique (hv : (epbsSystem ep V).Valid r) {s i j : Nat}
    {C : Beacon (Fintype.card V)} {y : V} (hCs : C.slot = s + 1) (hC : Proposed ep r i C)
    {qy : Tally (Fintype.card V)} (hyq : qy ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : qy.emittedHead = some h)
    (hp : r.2.point.HonestAt (r.2.key C.proposer) qy.time) :
    ∀ D ∈ qy.frame.tree, D.slot = s + 1 → eraseBlock D = C := by
  intro D hD hDs
  obtain ⟨ev, hev, hevt⟩ := cast_event r hv hyq hh
  have hhon : ∀ j' < j + 1, ∀ O τ, r.2.events[j']? = some (Model.Event.deliver y O τ) →
      r.2.key C.proposer ∉ r.2.faultyAt τ := by
    intro j' hj' O τ hO hf
    have hle := FGProjection.RunCuts.evTime_mono r.2 hv (Nat.le_of_lt_succ hj')
    rw [FGProjection.RunCuts.evTime_of hO, FGProjection.RunCuts.evTime_of hev, hevt] at hle
    exact hp (r.2.faultyAt_mono hle hf)
  have hCe : eraseBlock C = C := by
    obtain ⟨-, -, -, it, -, -, hCit⟩ := hC
    rw [hCit]; rfl
  obtain ⟨u, hu | hu⟩ := cast_frame_blocks r hv hyq hh D hD
  · rw [(held_eq_proposal r hv hC hu (hDs.trans hCs.symm) (by omega) hhon).1, hCe]
  · exact (held_eq_proposal r hv hC hu (hDs.trans hCs.symm) (by omega) hhon).1

end Run

end Consensus.EpbsGoldilocks

end
