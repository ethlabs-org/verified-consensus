module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Regimes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Service
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Record
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.OutageGateSlot

import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Outage under growing faults: the read majority (L3)

* `read_majority_of_extending_at` (L3): at a read by a node honest at the read time `d` (every
  earlier cut at a time `≤ d`), the latest view's voters are fewer than twice the supporters of
  `B` when the extending majority charged at `d` holds and every extending vote of a validator
  honest at `d` is delivered.

The count classifies a validator at the read time. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- The latest restored gate before an explicit strict read. -/
structure OutageReaderGate (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (b₁ : Time) (y : Fin sp.n) (j : Nat) (t : Time) where
  slot : Nat
  restored : b₁ ≤ sp.ts slot + sp.Δ
  gate_le : sp.ts slot + 6 * sp.Δ ≤ t
  lt_next : t < sp.ts slot + 10 * sp.Δ
  cut : Nat
  label : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))
  update : AC.UpdateAt tr.projAC y cut slot label
  cut_lt : cut < j
  restarts : ∀ k, tr.projAC.RestartAt y k → tr.time k ≤ t → tr.time k ≤ sp.ts slot
  read : Consensus.Goldilocks.Generic.ReadPointAt tr j t ∧ t < tr.time j
  view : (AC.latestView sp (tr.state y j).ac (Node.frame (tr.state y j)) t).2 =
    ((slot + 1 : Nat) : Int)

/-- **Lemma G at a read**: a vote of the pool of a node honest at a read time `d` (every cut
before `i` at a time `≤ d`) whose validator is honest at `d` was cast by it while honest. -/
private theorem pool_vote_read
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {w : Fin sp.n} {i : Nat} {d : Time} (hd : 0 ≤ d) (hw : w ∈ H d)
    (hi : ∀ k < i, tr.time k ≤ d) {σ : Nat} {v : Vote sp.n}
    (hv : v ∈ (tr.projAC.state w i).pool σ) (hvH : v.val ∈ H d) :
    v.slot = σ ∧ ∃ j < i, ∃ e, HVoteAt tr H v.val j e ∧ e.msg = v := by
  have hr := acRun_upTo hrun hnc hd
  have hst : (tr.projAC.upTo d).state w i = tr.projAC.state w i := Trace.upTo_state _ w hi
  have hv' : v ∈ ((tr.projAC.upTo d).state w i).pool σ := by rw [hst]; exact hv
  obtain ⟨j, hj, e, hve, hev⟩ := hr.honest.pool_vote w hw i σ v hv' hvH
  obtain ⟨hjd, hve⟩ := AC.upTo_voteAt.mp hve
  exact ⟨AC.state_pool_slot sp hr.localRun hr.vstart hw i σ v hv', j, hj, e,
    hVoteAt_iff.2 ⟨hrun.antitone hjd hvH, hve⟩, hev⟩

/-- **L3** under growing faults: at a read by a node honest at the read time `d` (every cut
before `i` at a time `≤ d`), when the extending casters of the latest view's label `s` outnumber
its opponents in the label's committee, both charged at `d`, and every extending vote of a
validator honest at `d` is delivered, the latest view's voters are fewer than twice the
supporters of `B`. -/
theorem read_majority_of_extending_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hP : AC.CommitteePAt K tr.projAC H)
    {w : Fin sp.n} {i : Nat} {d : Time} (hd : 0 ≤ d) (hw : w ∈ H d)
    (hi : ∀ k < i, tr.time k ≤ d) {t : Time} {B : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hs : (AC.latestView sp (tr.state w i).ac (Node.frame (tr.state w i)) t).2 = s)
    (hmaj : ExtendingMajorityAt tr H K B s d) (hBt : B ∈ (Node.frame (tr.state w i)).tree)
    (hdeliv : ∀ x k e, HVoteAt tr H x k e → x ∈ H d → e.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B →
      e.msg ∈ (tr.state w i).ac.pool s ∧
      ∃ Hd ∈ (Node.frame (tr.state w i)).tree, Hd.root = e.msg.head ∧
        (tr.state w i).ac.blockStamp Hd.root < ⊤) :
    (AC.voters (AC.latestView sp (tr.state w i).ac (Node.frame (tr.state w i)) t).1.votes).ncard <
      2 * (AC.supporters (Node.frame (tr.state w i))
        (AC.latestView sp (tr.state w i).ac (Node.frame (tr.state w i)) t).1
        (AC.latestView sp (tr.state w i).ac (Node.frame (tr.state w i)) t).2 B).ncard := by
  have hU := honestBlocksAt_coherent hrun hnc
  have hstT : (tr.upTo d).state w i = tr.state w i := Trace.upTo_state tr w hi
  have hst : tr.projAC.state w i = (tr.state w i).ac := by
    have h := projAC_state (hrun.upTo hd).toLocalRun hw i
    rwa [RunTrace.upTo_projAC, hstT, Trace.upTo_state tr.projAC w hi] at h
  have hΦ : FrameOK (Node.frame (tr.state w i)) := frameOK_at hrun hd hw hi
  have hΦU : (Node.frame (tr.state w i)).tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => tree_held_at hd hw hi hX.1
  set A := (tr.state w i).ac
  set Φ := Node.frame (tr.state w i)
  set LV := AC.latestView sp A Φ t
  have hL : ((s : Nat) : Int) = LV.2 := hs.symm
  -- the latest view's votes are slot-`s` pool votes
  have hpool : ∀ u ∈ LV.1.votes, u ∈ (tr.projAC.state w i).pool s := by
    intro u hu
    rw [hst]
    exact ((latestView_mem hL u).1.1 hu).1
  have hsupp : ExtendingCastersAt tr H B s d ⊆ AC.supporters Φ LV.1 LV.2 B := by
    intro x hxE
    obtain ⟨hx, k, e, hv, hes, Hd, hHdU, hHdr, hBHd⟩ := extendingCastersAt_iff.1 hxE
    obtain ⟨hvp, Hd', hHd't, hHd'r, hbst⟩ := hdeliv x k e hv hx hes ⟨Hd, hHdU, hHdr, hBHd⟩
    obtain rfl : Hd' = Hd := hU.1 (hΦU hHd't) hHdU (hHd'r.trans hHdr.symm)
    obtain ⟨hxk, ℓv, hcv, hev⟩ := hVoteAt_iff.1 hv
    obtain ⟨Hd₂, hHd₂, hHd₂r, hHd₂s⟩ :=
      AC.honest_head (acRun_upTo hrun hnc (hrun.time_nonneg k)) hxk
        (AC.upTo_voteAt.mpr ⟨le_rfl, ℓv, hcv, hev⟩)
    obtain rfl : Hd' = Hd₂ :=
      hU.1 hHdU (upTo_subset hrun (hrun.time_nonneg k) hHd₂) (hHdr.trans hHd₂r.symm)
    have hvotes : e.msg ∈ LV.1.votes := by
      have hvp' : e.msg ∈ ((tr.upTo d).projAC.state w i).pool s := by
        rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC w hi, hst]; exact hvp
      have h := mem_latest_votes (hrun.upTo hd) (hnc.upTo d) hw (by rw [hstT]; exact hL) hvp'
      rwa [hstT] at h
    have hvst : A.voteStamp e.msg < ⊤ := ((latestView_mem hL e.msg).1.1 hvotes).2
    have hres : AC.resolutionTime A Φ e.msg < ⊤ := by
      exact (AC.resolutionTime_lt_iff hΦ).mpr
        ⟨⟨Hd', hHd't, hHdr, hHd₂s⟩, hvst, hHdr ▸ hbst⟩
    have hval := (castAt_spec_at hrun hnc hxk ⟨hcv, hev⟩).1
    refine ⟨?_, e.msg, (latestView_mem hL e.msg).2.2 ⟨(latestView_mem hL e.msg).1.1 hvotes, hres⟩,
      hval, by rw [← hL, hes], Hd', hHd't, hHdr,
      ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hBt hBHd hHd't⟩
    rintro ⟨a, ha, b, hb, hab, hav, hbv⟩
    exact honest_pool_not_equivocator_at hrun hnc hd hw hi s hx
      ⟨a, hpool a ha, b, hpool b hb, hab, hav, hbv⟩
  have hvot : AC.voters LV.1.votes ⊆
      ExtendingCastersAt tr H B s d ∪ (K.committee s ∩ OpponentsAt tr H B s d) := by
    rintro u ⟨v, hv, rfl⟩
    have hvK : v.val ∈ K.committee s := hP.1 d w hw i hi s v (hpool _ hv)
    by_cases hu : v.val ∈ H d
    · obtain ⟨hes, j, -, e, he, rfl⟩ := pool_vote_read hrun hnc hd hw hi (hpool _ hv) hu
      by_cases hext : AC.VoteExtends (tr.HonestBlocksAt H) e.msg B
      · exact Or.inl (extendingCastersAt_iff.2 ⟨hu, j, e, he, hes, hext⟩)
      · exact Or.inr ⟨hvK, opponentsAt_iff.2 (Or.inr ⟨hu, j, e, he, hes, hext⟩)⟩
    · exact Or.inr ⟨hvK, opponentsAt_iff.2 (Or.inl hu)⟩
  exact majority_of_voter_cover hvot hsupp (extendingMajorityAt_iff.1 hmaj)

end Consensus.Goldilocks.Compose.Growing

end
