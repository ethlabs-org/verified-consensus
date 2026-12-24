module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PayloadReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ServiceStamps
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.FullParentReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DomainLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.OlderHeadRun

/-! # The proposer's walk domain on the line below an earlier confirmation, in a Sleepy run

`olderEvent_domain_sleepy`: at a ready proposal `C` of slot `s + 1`, every node of the proposer's
read frame below a node `x` of the frame is in the proposer's walk domain, if `x` is above the
start, compatible with every node confirmed from it on, and at or below an honest HEAD of a slot at
most `s`.

* `x`'s block has a viable head above it, and for a refined `x` a child of its status has
  (`SleepyFrom.viable_atCut`, `SleepyFrom.resolved_viable_from`).
* A FULL edge strictly below `x` has a FULL child in the store (`proposalRead_childReady`); a
  FULL `x` itself has its payload ready at the proposal: an honest supporter of `x` sampled it by
  its cast, its envelope reaches the proposer before `ts(s) + 2Δ` under AC service, and the
  proposer, awake through its catch-up window, samples it before the proposal
  (`SleepyProposal.sample_ready`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

open Family in
set_option backward.isDefEq.respectTransparency false in
/-- **A payload sampled by `T₀` is ready at a held proposal of slot `s + 1`**, for `T₀` from `t_s`
to `t_s + 3Δ`: the relayed envelope's first receipt at the proposer is before `T₀ + Δ`
(`envelope_held_before_of_service`), and the receipt deadline of the sample service does the rest,
since the proposer is awake from `t_s` on. -/
theorem SleepyProposal.sample_ready {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : SleepyProposal r s₀ i C) (hs : C.slot = s + 1) {avail : PayloadId → Time → Prop}
    (hS : SampleService r avail) {T₀ : Time} (hgT : s₀.gst ≤ T₀) (hsT : 4 * r.1.ΔAC * s ≤ T₀)
    (hT : T₀ ≤ 4 * r.1.ΔAC * s + 3 * r.1.ΔAC)
    {b : Beacon (Fintype.card V)} (hb : PayloadSample r avail b T₀) :
    ReadyPayload b (proposerRead r i C).node.ac.holds (proposerRead r i C).node.ac.sampled id := by
  have hv := hC.run.clean.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have R := hC.reader hs
  have hs0 : (0 : Time) ≤ 4 * r.1.ΔAC * s := by positivity
  have hti : evtTime r i = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    rw [proposed_time hC.proposed, hs]; push_cast; ring
  have hTH : T₀ + r.1.ΔAC ≤ r.2.horizon := by linarith [hC.ready.2.1]
  obtain ⟨P, x, j, u, hP, hsnd, hx, hjT, hav, hu⟩ := payloadSample_iff.mp hb
  have hd := (deadline_le (τ := max (evtTime r j) s₀.gst) (δ := r.1.ΔAC) R.restarts).trans
    (add_le_add_left (max_le (max_le hjT hgT) hsT) _)
  obtain ⟨u', hu'T, hu'⟩ := envelope_held_before_of_service hv hC.service hx hsnd R.honest R.call
    hd hTH (by linarith)
  let Lf := (Reads.atCut r (r.2.key C.proposer) r.2.events.length).node.ac.envelopes
  let Fs := Lf.toFinset.filter (fun q : Envelope (Fintype.card V) × Time => q.1 = P)
  obtain ⟨⟨P', e₀⟩, hq, hmin⟩ := Fs.exists_min_image Prod.snd ⟨(P, u'), Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (envelope_mono r.2 hv _ R.lt_length.le le_rfl hu'), rfl⟩⟩
  obtain ⟨hqL, rfl : P' = P⟩ := Finset.mem_filter.mp hq
  have hfirst : ∀ τ, (P', τ) ∈ Lf → e₀ ≤ τ := fun τ hτ =>
    hmin (P', τ) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτ, rfl⟩)
  have he₀ := (hfirst u' (envelope_mono r.2 hv _ R.lt_length.le le_rfl hu')).trans_lt hu'T
  have hdd : (if e₀ < max T₀ (4 * r.1.ΔAC * s) + r.1.ΔAC then max T₀ (4 * r.1.ΔAC * s) + r.1.ΔAC
      else e₀ + r.1.ΔAC) = T₀ + r.1.ΔAC := by rw [max_eq_left hsT, ite_eq_left he₀]
  obtain ⟨c, hc, -, hct, hcP, rc, -, hsam⟩ := hS.2 b P' e₀ T₀ (r.2.key C.proposer)
    (4 * r.1.ΔAC * s) hP (hS.1 _ u T₀ hav hu (le_trans (by linarith) hTH)) hs0
    (List.mem_toFinset.mp hqL) hfirst (by rw [hdd]; exact hTH)
    (honestAt_of_le (by rw [hdd]; linarith) R.honest) (fun τ hlo hhi =>
      hC.ready.2.2.2 τ
        ((max_le hs0 (show evtTime r i - 19 * r.1.ΔAC - 1 ≤ 4 * r.1.ΔAC * s by linarith)).trans
          hlo)
        (hhi.trans (by rw [hdd]; linarith)))
  rw [hdd] at hct
  have hci : c ≤ i := by
    by_contra hn
    have := cutTime_le hv (show i + 1 ≤ c by omega) hc
    change evtTime r i ≤ _ at this
    linarith
  refine proposalRead_readyPayload hC.proposed (by omega)
    (readyPayload_persist hv hci R.lt_length.le ⟨P', ⟨e₀, hcP⟩, hP, rc, ?_⟩)
  obtain ⟨-, h1, h2, h3⟩ := hP
  rwa [show (⟨P'.slot, P'.root, P'.payload⟩ : PayloadId) = payloadId b by
    simp only [payloadId, h1, h2, ← h3, id]]

set_option backward.isDefEq.respectTransparency false in
/-- **The proposer's walk domain contains the line below a node `x` of its frame**, if `x` is above
the start, compatible with every node confirmed from the start on, and at or below an honest HEAD of
an earlier slot. -/
theorem olderEvent_domain_sleepy {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : SleepyProposal r s₀ i C) (hs : C.slot = s + 1) {x : Node}
    (hP : ∀ c, EventFrom r s₀ i c → CompatibleNodes r c x) (hsx : RunExtends r s₀.node x)
    {c : HeadVote (Fintype.card V)} {jc : Nat} (hec : EmittedAt r c jc) (hcs : c.slot ≤ s)
    (hxc : RunExtends r x c.target)
    (hxΦ : ∃ B ∈ (proposerFrame r i C).tree, B.root = x.root) :
    ∀ w, Extends (proposerFrame r i C) w x →
      AC.domain (Family.params (proposerRead r i C)) (eraseState (proposerRead r i C).node.ac)
        (proposerFrame r i C) (proposerFrame r i C).tree w := by
  have hrun := hC.run
  have hv := hrun.clean.1
  have hΔ := r.1.ΔAC_pos
  have hcut := (hC.reader hs).cut
  set L := proposerRead r i C with hLdef
  set S := (Reads.atCut r (r.2.key C.proposer) i).node.fg with hSdef
  have hΦ : eraseFrame (Goldilocks.Node.frame L.node) = eraseFrame S.toFrame :=
    proposerFrame_eq hs
  have hRS := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key C.proposer) i)).1
  change ∀ w, Extends (eraseFrame (Goldilocks.Node.frame L.node)) w x → AC.domain _ _
    (eraseFrame (Goldilocks.Node.frame L.node)) (eraseFrame (Goldilocks.Node.frame L.node)).tree w
  change ∃ B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree, _ at hxΦ
  -- `x`'s block `X`, above the finalized block
  obtain ⟨Xe, hXe, hXer⟩ := hxΦ
  rw [hΦ] at hXe
  obtain ⟨X, ⟨hXS, hFX⟩, rfl⟩ := hXe
  have hXr : X.root = x.root := (eraseBlock_root X).symm.trans hXer
  have hXv := hrun.viable_atCut hcut (B := X) ⟨hXS, hFX⟩ hXr hP hsx
  -- the erased proposal frame
  have hCs : (4 * r.1.ΔAC * C.slot : Time) = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) := by rw [hs]
  obtain ⟨-, hchain⟩ := Family.lockSlot_proposalRead r hv hCs hC.proposed.1
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hchain
  have hRooted : ∀ B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree,
      (eraseFrame (Goldilocks.Node.frame L.node)).Anc
        (eraseFrame (Goldilocks.Node.frame L.node)).F B := by
    rintro _ ⟨D, ⟨hD, hFD⟩, rfl⟩
    exact anc_erase (Φ := L.node.fg.toFrame) (Goldilocks.Anc.restrict .refl hFD)
  have hbx : eraseBlock X ∈ (eraseFrame (Goldilocks.Node.frame L.node)).viableTree
      (eraseFrame (Goldilocks.Node.frame L.node)).tree := by
    rw [hΦ]; exact viableTree_erase' hXv
  have hReady : ∀ B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree,
      Extends (eraseFrame (Goldilocks.Node.frame L.node)) ⟨B.root, .full⟩ x →
      ReadyPayload B (eraseState L.node.ac).holds (eraseState L.node.ac).sampled id := by
    intro B hB hpath
    rcases Relation.ReflTransGen.cases_head hpath with heq | ⟨_, ⟨D, hD, hDr, e1 | ⟨-, E, hE, -,
        hbind⟩⟩, -⟩
    · -- `x = ⟨B, FULL⟩`: sampled by the proposer from the supporter's sample
      have hB' := hB
      rw [hΦ] at hB'
      obtain ⟨B₀, ⟨hB₀, -⟩, rfl⟩ := hB'
      have hBH := (store_honest_erased hv hcut hB₀).1
      have hs' : c.slot ≤ s := hcs
      have hct := (emittedAt_time hv hec).2.trans
        (add_le_add_left (slotStart_le (E := r.1) hs') r.1.ΔAC)
      obtain ⟨Q, hQ, hQc, hhon⟩ := emittedAt_iff.mp hec
      exact hC.sample_ready hs (relayed_of_valid hv).1 (hC.reader hs).gst_le (by linarith)
        (by linarith) (payloadSample_of_emittedFull_honestCut hv hrun.clean.2
          (relayed_of_valid hv).2 hec (honestAt_of_le (head_cast_sends hv hQ hQc).2.1.le hhon) hBH
          (heq ▸ hxc) hct)
    · cases e1.1
    · have hDB : D = B := AC.erase_injOn hr hD hB hDr
      subst hDB
      have h := proposalRead_childReady (r := r) hC.proposed hs (B := D) (C := E)
        (by rw [← hCs]; exact hD) (by rw [← hCs]; exact hE) hbind
      rw [← hCs] at h
      exact h
  -- the top: a viable tip, or a viable child of `x`'s status
  have hTop : x.status ≠ .pending →
      eraseBlock X ∈ (eraseFrame (Goldilocks.Node.frame L.node)).viableHeads ∨
      ∃ D ∈ (eraseFrame (Goldilocks.Node.frame L.node)).viableTree
        (eraseFrame (Goldilocks.Node.frame L.node)).tree, ChildBinds (eraseBlock X) D x.status := by
    intro hpend
    rw [hΦ]
    exact (hrun.resolved_viable_from hcut hRS (fun _ h => h) (certRows_atCut hrun.1 hrun.fail hcut)
      hXS hFX hXr hpend hP hsx).imp (fun h => ⟨X, h, rfl⟩)
      fun ⟨D, hD, hb⟩ => ⟨eraseBlock D, viableTree_erase' hD, hb⟩
  exact AC.domain_on_line_tree (AC.erase_injOn hr) hRooted hbx
    ((eraseBlock_root X).trans hXr).symm hReady hTop

end Consensus.EpbsGoldilocks

end
