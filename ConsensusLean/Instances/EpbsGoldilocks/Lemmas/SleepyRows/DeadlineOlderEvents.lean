module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ProposerCoverSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.OlderEventCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ProposerLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.OlderEventDomainSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalFinalized
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read

/-! # Earlier events are compatible with a held Sleepy proposal

Every node confirmed from the start on before a slot's deadline casts is compatible with the slot's
ready, held proposal `C` (slot `s + 1`), when the slot's earlier casts target it. The block of the
start comes first (`start_le_heldProposal`); a node below it is then below `C`. For any other node
`x` of label at most `s`, confirmed before `ts(s + 1)`:

* `olderEvent_cover_of_sleepy`: `x`'s block is an old block of the proposer's read frame, and a
  cover of the proposer's slot-`s` view outnumbers the rest (the ready honest seats for a label
  below `s`, the optimistic supporters for label `s`);
* `olderEvent_domain_sleepy`: every node of the proposer's frame below `x` is in its walk domain;

`proposerStatusCover_of_sleepy` then puts `⟨C, PENDING⟩` above `x`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- **A node below a held proposal's view is below the proposal**, if it is above the start,
compatible with every node confirmed from it on, and covered in the proposer's slot-`s` view: the
proposer's walk covers it. -/
private theorem le_proposal_of_cover (hrun : SleepyFrom r s₀)
    (hsvc : ACService r s₀.gst r.2.horizon)
    {i s : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hσ : s₀.slot ≤ s) (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i + r.1.ΔAC)) {x : Node}
    (hP : ∀ c, EventFrom r s₀ i c → CompatibleNodes r c x) (hsx : RunExtends r s₀.node x)
    {c : HeadVote (Fintype.card V)} {jc : Nat} (hc : EmittedAt r c jc) (hcs : c.slot ≤ s)
    (hxc : RunExtends r x c.target)
    (hcov : ¬ RunExtends r x ⟨(Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node).F.root, .pending⟩ →
      (∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = x.root ∧ B.slot < C.slot ∧
        (x.status ≠ .pending → B.slot + 1 < C.slot)) ∧
      let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
      let sp := Family.params L
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      let W := AC.views sp (eraseState L.node.ac) Φ (4 * r.1.ΔAC * C.slot) true
      ∃ S : Finset (Fin sp.n), (∀ k ∈ S, k ∈ W.participants ∧
          (1 < (W.held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
            (∃ a ∈ W.held, a.signer = k ∧ a ∈ W.support ∧ Extends Φ x a.target) ∨
            (r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * C.slot) ∧
              ∀ a ∈ W.held, a.signer = k → RunExtends r x a.target))) ∧
        (W.participants.filter fun k => k ∉ S ∨
          1 < (W.held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card) :
    RunExtends r x ⟨C.root, .pending⟩ := by
  have hv := hrun.clean.1
  have hnc := hrun.clean.2
  have hpos := proposed_slot_pos hC
  have hhold' := hhold
  rw [proposed_time hC] at hhold'
  have hHP : HonestProposal r i C := ⟨hC, hhold'⟩
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hC.1).1
  have hPcut : HonestCut r (r.2.key C.proposer) (i + 1) := ⟨hil, hready.2.2.1⟩
  have hcutI := honestCut_of_le hv (Nat.le_succ i) hPcut
  have hCH := honestBlocks_of_cut hv hPcut (proposal_held_after hv hnc hHP hpos)
  by_cases hxF : RunExtends r x ⟨(Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * C.slot)).node).F.root, .pending⟩
  · have hFroot : (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node).F.root =
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root := by
      have h := proposalRead_fg_eq_atCut r (r.2.key C.proposer) i s
      rw [← hs] at h
      exact congrArg (fun st => st.F.root) h
    rw [hFroot] at hxF
    exact hxF.trans (finalized_runExtends_proposal hv hnc hC hpos hCH hcutI)
  obtain ⟨hxΦ, hcov⟩ := hcov hxF
  have hxΦ' := let ⟨B, hB, hBr, _⟩ := hxΦ; Exists.intro B (And.intro hB hBr)
  exact runExtends_of_proposerStatusCover hv hnc hC hpos hCH hcutI
    (proposerStatusCover_of_sleepy hrun hsvc hC hs hσ hready hhold hxΦ hcov
      (proposerLocks_comparable_of_sleepy hrun hC (by omega) hready hP hxΦ')
      (olderEvent_domain_sleepy hrun hsvc hC hs hσ hready hP hsx hc hcs hxc hxΦ'))

/-- **A held proposal after the start extends the block of the start.** -/
theorem start_le_heldProposal (hrun : SleepyFrom r s₀)
    (hsvc : ACService r s₀.gst r.2.horizon)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hslot : s₀.slot < C.slot)
    (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i + r.1.ΔAC)) :
    RunExtends r s₀.node ⟨C.root, .pending⟩ := by
  obtain ⟨s, hs⟩ : ∃ s, C.slot = s + 1 := ⟨C.slot - 1, by omega⟩
  have hσ : s₀.slot ≤ s := by omega
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hC.1).1
  have hP : ∀ c, EventFrom r s₀ i c → CompatibleNodes r c s₀.node := fun c hc =>
    hrun.compatible hsvc (k := i + 1) ⟨hil, hready.2.2.1⟩ hc (.start (n := i))
  have hth : 4 * r.1.ΔAC * (s : Int) + r.1.ΔAC ≤ r.2.horizon := by
    have h := hready.2.1
    rw [proposed_time hC, hs] at h
    push_cast at h
    linarith [r.1.ΔAC_pos]
  obtain ⟨c, jc, hc, hcs⟩ := vote_exists hrun (r.2.key C.proposer) hσ hth
  have hbc := hrun.start_le_vote hsvc hc (hσ.trans hcs.ge)
  have hself : RunExtends r s₀.node s₀.node := let ⟨F, hF, _⟩ := hbc; ⟨F, hF, .refl⟩
  exact le_proposal_of_cover hrun hsvc hC hs hσ hready hhold hP hself hc hcs.le hbc
    (start_cover_of_sleepy hrun hsvc hC hs hσ hready hP hc hcs)

/-- **Every node confirmed before a deadline cast of a held proposal's slot is compatible with it**,
when the earlier honest casts of the slot target `⟨C, PENDING⟩`: labels below `C`'s slot through the
proposer's walk (`le_proposal_of_cover`), labels of `C`'s slot through their supporters. -/
theorem deadline_events_compatible (hrun : SleepyFrom r s₀)
    (hsvc : ACService r s₀.gst r.2.horizon)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hslot : s₀.slot < C.slot)
    (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i + r.1.ΔAC))
    {j : Nat} (hjl : j < r.2.events.length) (hj : evtTime r j ≤ 4 * r.1.ΔAC * C.slot + r.1.ΔAC)
    (hc : ∀ a ja, EmittedAt r a ja → a.slot = C.slot → ja < j →
      a.target = ⟨C.root, .pending⟩) :
    ∀ x, EventFrom r s₀ j x → CompatibleNodes r x ⟨C.root, .pending⟩ := by
  have hv := hrun.clean.1
  have hΔ := r.1.ΔAC_pos
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨s, hs⟩ : ∃ s, C.slot = s + 1 := ⟨C.slot - 1, by omega⟩
  have hσ : s₀.slot ≤ s := by omega
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hC.1).1
  have hPcut : HonestCut r (r.2.key C.proposer) (i + 1) := ⟨hil, hready.2.2.1⟩
  have hsC := start_le_heldProposal hrun hsvc hC hslot hready hhold
  intro x hx
  rcases eventFrom_iff.mp hx with rfl | ⟨w, k, p, t, hk, hw, hσt, hz⟩
  · exact Or.inl hsC
  have hkj : evtTime r k ≤ 4 * r.1.ΔAC * C.slot + r.1.ΔAC := (evtTime_mono hv hk.le hjl).trans hj
  have hlab := event_label_le hv hz
  have hCs : (C.slot : Time) = (s : Time) + 1 := by rw [hs, Nat.cast_succ]
  have hkH := hlaws.cutTime_le_horizon (k + 1) hz.event_lt_length
  obtain ⟨-, n', -, c, -, hcE, hn', hcs, hzc⟩ := hz.sleepy_supporter_index hrun hsvc hσt hw hkH
  rcases Nat.lt_or_ge s t with hst | hts
  · -- a label of `C`'s slot: an earlier honest HEAD of the slot supports it
    have htC : t = C.slot := by
      by_contra hne
      have : ((C.slot + 1 : Nat) : Time) ≤ t := Nat.cast_le.mpr (by omega)
      push_cast at this
      nlinarith
    exact Or.inl (hc c n' hcE (hcs.trans htC) (by omega) ▸ hzc)
  -- an older label: the confirmation is before the proposal
  have hkC : evtTime r k ≤ 4 * r.1.ΔAC * C.slot := by
    have hts' : (t : Time) ≤ s := Nat.cast_le.mpr hts
    rcases (slottedConfirmation_time hv hz).2 with h2 | h2
    · rw [hCs]; nlinarith
    · have ht1 : t + 1 ≤ s := by
        by_contra hne
        have : (s : Time) ≤ t := Nat.cast_le.mpr (by omega)
        rw [h2, hCs] at hkj
        push_cast at hkj
        nlinarith
      have : ((t + 1 : Nat) : Time) ≤ s := Nat.cast_le.mpr ht1
      rw [h2, hCs]
      nlinarith
  rcases hrun.compatible hsvc hPcut hx (.start (n := j)) with hxs | hsx
  · exact Or.inl (hxs.trans hsC)
  have hP : ∀ z, EventFrom r s₀ i z → CompatibleNodes r z x :=
    fun z hz => hrun.compatible hsvc hPcut hz hx
  exact Or.inl (le_proposal_of_cover hrun hsvc hC hs hσ hready hhold hP hsx hcE (hcs ▸ hts) hzc
    (olderEvent_cover_of_sleepy hrun hsvc hC hs hready hw hσt hz hts hkC hP))

end Consensus.EpbsGoldilocks

end
