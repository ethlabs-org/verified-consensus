module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.AcceptTime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults

/-! # A sleepy run starts at genesis

`RunSleepy.fromGenesis`: every sleepy run is one from the start of the chain, so a theorem about
`SleepyFrom` is one about every sleepy run. Before slot 1 an honest node holds only the genesis
block, and a store that justifies nothing above height 0 finalizes genesis. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- Nothing but genesis is an ancestor of genesis in a store. -/
private theorem anc_genesis {sp : Goldilocks.AC.ACParams} {acp₀ : Header sp.n}
    {st : Goldilocks.Store sp.toParams (Header sp.n)}
    {B : Beacon sp.n} (h : st.Anc B (sp.toParams.genesisBlock acp₀)) :
    B = sp.toParams.genesisBlock acp₀ := by
  rcases h.cases_tail with h | ⟨P, -, -, -, hp⟩
  · exact h.symm
  · cases hp

/-- The genesis start holds of every run without a hash collision. -/
theorem startsAt_genesis (clean : CleanRun r) : StartsAt r (.genesis ep) := by
  have hv := clean.1
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have refl {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
      (hBr : B.root = ep.genesisRoot) :
      RunExtends r ⟨B.root, .pending⟩ (Start.genesis ep).node := by
    rw [hBr]
    exact ⟨B, hB, .refl⟩
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro a j ha _
    obtain ⟨q, hq, hqa, hh⟩ := emittedAt_iff.mp ha
    obtain ⟨B, hB, -⟩ := emitted_target_held hv hq hqa
    have hcut : HonestCut r (r.2.key a.signer) (j + 1) := by
      refine ⟨emittedAt_lt_length hv ha, ?_⟩
      change r.2.point.HonestAt _ (evtTime r j)
      rwa [(head_cast_sends hv hq hqa).2.1]
    exact genesis_le_of_emitted_target hv ha ⟨B, honestBlocks_of_cut hv hcut hB, .refl⟩
  · intro _ _ _ l _ hl
    exact absurd hl (Nat.not_lt_zero _)
  · intro y j a hs hy _ ht
    obtain ⟨t, o, hsend, ho, hm⟩ := signAt_released hs
    obtain ⟨pre, post, hds, he, haw, _, _, _, _, E, hE, hEr, _⟩ := attest_source_lock r hsend ho hm
    have hj := (List.getElem?_eq_some_iff.mp he).1
    have hcut : HonestCut r y (j + 1) := ⟨hj, hy⟩
    have hE' := tickPre_store_sub hv he haw hds hE
    have hEH := honestBlocks_of_cut hv hcut hE'
    rw [← hEr]
    refine refl hEH ?_
    rcases held_atCut_source (r := r) y (j + 1) hE' with hg | ⟨k, hk, hacc⟩
    · rw [hg]; rfl
    · have h1 := slotStart_le_of_accept hv hacc
      have h2 := evtTime_mono hv (Nat.lt_succ_iff.mp hk) hj
      have hs0 : E.slot = 0 := by
        by_contra h0
        have h3 := slotStart_le (E := r.1) (Nat.one_le_iff_ne_zero.mpr h0)
        push_cast at h3 ht
        linarith
      have hacct := Goldilocks.Store.accepted_tree _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).1
      rcases (hacct.2.2.2 E hE').cases_tail with h | ⟨P, -, hP⟩
      · rw [h]; rfl
      · have := hacct.2.1.2 P hP.1 E hP.2.1 hP.2.2
        omega
  · intro hn st hst hj
    obtain ⟨hr, y, n, t, hn', h0, _, hk, hy, hsub⟩ := honestStore_iff.mp hst
    obtain ⟨hF, hJ, hFJ, ⟨K, hK, hKJ, hKj⟩, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hr
    obtain ⟨E, hE, hEr, -, hcase⟩ := Goldilocks.Store.J_entry_hj _ _ hr hK
    obtain rfl : E = st.J :=
      (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1 hE hJ (hEr.trans hKJ)
    have hg := (hcase.resolve_right fun h => by
      have := (Goldilocks.Store.entry_input hr st.J.root).1
      change st.hj ≤ 0 at hj
      omega).1
    rw [hg] at hFJ
    have hFg := anc_genesis hFJ
    refine refl ⟨y, n, t, hn', h0, hk, hy, hsub hF⟩ ?_
    rw [hFg]; rfl
  · intro y j _ X _ _
    exact (Goldilocks.Store.entry_input
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1 X.root).1

/-- **A sleepy run is one from genesis.** -/
theorem RunSleepy.fromGenesis (h : RunSleepy r) : SleepyFrom r (.genesis ep) where
  clean := h.clean
  fail := h.fail
  start := startsAt_genesis h.clean
  population := fun t h0 ht => h.sleepy.2.1 t (by simpa using h0) ht
  committee := fun t h0 ht => h.sleepy.2.2 t (by simpa using h0) ht

end Consensus.EpbsGoldilocks

end
