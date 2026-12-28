module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Regime
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFullRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp

/-! # G4(b): the optimistic FULL read

`Batch.OptimisticFull` on every valid excuse-free run. The read is the window read of the
slot-`(s + 1)` batch (`window_read_of_batch`, `s = b.slot`) for the candidate `⟨b, FULL⟩`, with
`b`'s payload readiness as the state fact (`payload_ready_at_read`, from `PromptEnvelope`). The
reader's locks before `ts(s + 1)` are comparable with `⟨b, FULL⟩`: each is carried to an honest
ballot of slot `s + 1` (`lock_carried_of_drained`), whose target extends `⟨b, FULL⟩`
(`exists_promptBallot`). The line facts at the window's reads (honest targets on `b`'s line,
`b`'s height above the reset height, `b` above the finalized block) come from the same ballots
(`rootsComparable_of_ballots`, `hHigh_of_drained_ext`, `finalized_anc_candidate`). The window
read's locks and confirmation put `b` on the reader's confirmed chain with status FULL
(`onChain_of_window`). -/

public section

namespace Consensus.EpbsGoldilocks.Batch

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The optimistic FULL read** (`Batch.OptimisticFull`) on every valid excuse-free run. -/
theorem optimisticFull [ep.Stock] : OptimisticFull (V := V) ep := by
  classical
  intro r hv hnc i b hP _
  dsimp only
  intro hPR hB hRD hprop v hRR hAJ
  have : Nonempty V := ⟨v⟩
  have hΔ := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := by linarith
  obtain ⟨g, aR, hWindow, -⟩ := hRD
  have hD := drainedFrom_of_window hv hnc hWindow
  set rh := resetHeight r g
  have hs0 := proposed_slot_pos hP
  have hb := honestBlocks_of_proposal_held hv ⟨hP, hprop⟩
    (proposal_held_after hv hnc ⟨hP, hprop⟩ hs0)
  have hinj := honestBlocks_rootInj hv hnc
  have hcoh := heldBlocks_coherent hv hnc
  have ht0 : (0 : Time) ≤ 4 * r.1.ΔAC * b.slot := by positivity
  have hT4 : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) = 4 * r.1.ΔAC * b.slot + 4 * r.1.ΔAC := by
    push_cast; ring
  have hT6 : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC =
      4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC := by
    push_cast; ring
  have hRR' : ReadyRead ep r v (4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC) := by
    rw [hT6]; exact hRR
  have hAJ' : AwakeJoined ep r v (4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int))
      (4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC) := by
    rw [hT6, hT4]; exact hAJ
  have hH : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC ≤ r.2.horizon := hRR'.2.1
  have hz : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + r.1.ΔAC ≤
      4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC := by
    rw [hT4]; linarith
  obtain ⟨hfb, hPH⟩ := hB
  -- an honest ballot of slot `s + 1` above `⟨b, FULL⟩`
  obtain ⟨c₀, j₀, hc₀, hc₀s, hc₀h, hc₀x⟩ := exists_promptBallot hv (by decide : 1 ≤ 4) hfb hPH hH
  have hc₀z : r.2.cutTime (j₀ + 1) ≤ 4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC :=
    (emittedAt_time hv hc₀).2.trans (by rw [hc₀s]; exact hz)
  -- the reader's locks at the last cut before the slot
  let m := ((epbsSystem ep V).trace r).endCut (4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) - 1)
  have hm : m ≤ r.2.events.length := Nat.findGreatest_le _
  have hmC : r.2.cutTime m < slotStart r (b.slot + 1) := by
    by_cases hm0 : m = 0
    · rw [hm0]
      exact Int.mul_pos h4 (by exact_mod_cast Nat.succ_pos b.slot)
    · have ht : r.2.cutTime m ≤ 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) - 1 :=
        Nat.findGreatest_of_ne_zero rfl hm0
      exact ht.trans_lt (sub_lt_self _ (by decide))
  have hvm : r.2.point.HonestAt v (r.2.cutTime m) := readAt_honest hRR' (by linarith)
  have hcmp : ∀ l ∈ (Reads.atCut r v m).node.ac.locks, b.slot + 1 - ep.k ≤ l.slot →
      NodesComparable r ⟨b.root, .full⟩ l.target := fun l hl hk =>
    nodesComparable_of_common hv hnc hc₀x
      (lock_carried_of_drained hv hnc hD hz hm hvm hmC hl hk hc₀ hc₀s hc₀h)
  -- the line facts
  have hF := committeeHonestHalf_of_healthy_gst hv hD.healthy (g_le_floor g _ h4)
  have hK := jointCarryStep_of_rowSources hv hnc (g := g) (rh := rh)
    (fun _ _ _ hD _ => castRowSources_of_drained hv hnc hD)
  have hA := attSourcedByLock_of_drained hv hnc hD
  have hcutU : ∀ u, u < 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC →
      r.2.cutTime (((epbsSystem ep V).trace r).endCut u) ≤ 4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC ∧
      r.2.cutTime (((epbsSystem ep V).trace r).endCut u) < slotStart r (b.slot + 1 + 1) := by
    intro u hu
    have hle : r.2.cutTime (((epbsSystem ep V).trace r).endCut u) ≤ max u 0 := by
      by_cases h : ((epbsSystem ep V).trace r).endCut u = 0
      · rw [h]; exact le_max_right _ _
      · exact (Nat.findGreatest_of_ne_zero rfl h).trans (le_max_left _ _)
    have hs2 : slotStart r (b.slot + 1 + 1) = 4 * r.1.ΔAC * b.slot + 8 * r.1.ΔAC := by
      unfold slotStart; push_cast; ring
    rw [hs2]
    exact ⟨hle.trans (max_le (by linarith) (by linarith)),
      hle.trans_lt (max_lt (by linarith) (by linarith))⟩
  have hlines : ∀ u, u < 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC →
      ∀ l n, n ≤ ((epbsSystem ep V).trace r).endCut u →
        HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) rh l n →
        RootsComparable r l.target.root b.root := fun u hu =>
    rootsComparable_of_ballots hv hnc hD hc₀ hc₀s hc₀z
      (ballotAbove_of_runExtends_honest hv hnc hb hc₀x)
      (fun d e hd hdH hds _ => ballotAbove_of_runExtends_honest hv hnc hb
        (promptBallot_runExtends hv hPH hH hd hds hdH))
      (Nat.findGreatest_le _) (hcutU u hu).1 (hcutU u hu).2
  have hTL : ∀ u, u < 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC →
      HonestTargetsOnLineBefore r (resetCut r g) rh b (((epbsSystem ep V).trace r).endCut u) :=
    fun u hu => honestTargetsOnLineBefore_of_lines hcoh hA (hlines u hu)
  have hh : ∀ k, b ∈ (Reads.atCut r v k).node.fg.tree →
      rh + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h := fun _ hbk =>
    hHigh_of_drained_ext hv hnc hD hK hc₀ hc₀z hc₀s.ge hb hc₀x le_rfl hbk
  have hHon : ∀ u, u < 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC →
      (localAt ep r v u).node.fg.tree ⊆ HonestBlocks r := fun u hu =>
    store_subset_honestBlocks hv (Nat.findGreatest_le _) (readAt_honest hRR' hu.le)
  have hFb : ∀ u, u < 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC →
      b ∈ (localAt ep r v u).node.fg.tree →
      (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F b := fun u hu hbk =>
    finalized_anc_candidate hv hnc hD hA (Nat.findGreatest_le _) (readAt_honest hRR' hu.le) hbk
      (hh _ hbk) (Nat.findGreatest_le _) (readAt_honest hRR' hu.le) (hlines u hu) hbk
      (readAt_store_slot hv hu)
  -- a held block above `⟨b, FULL⟩` puts `b` in the store, below it
  have above : ∀ u, u < 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC →
      ∀ a : HeadVote (Fintype.card V), RunExtends r ⟨b.root, .full⟩ a.target →
      ∀ B ∈ (localAt ep r v u).node.fg.tree, B.root = a.target.root →
      b ∈ (localAt ep r v u).node.fg.tree ∧ (localAt ep r v u).node.fg.Anc b B := by
    intro u hu a ha B hB hBr
    obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ :=
      ballotAbove_iff.mp (ballotAbove_of_runExtends_honest hv hnc hb ha)
    obtain rfl : R = b := hinj hR hb hRr
    obtain rfl : T = B := hinj hT (hHon u hu hB) (hTr.trans hBr.symm)
    have hbB := store_anc_of_held_anc hcoh (hRT.mono honestBlocks_subset_held) hB
    refine ⟨?_, hbB⟩
    rcases Relation.ReflTransGen.cases_head hbB with rfl | ⟨_, hp, _⟩
    · exact hB
    · exact hp.1
  -- the payload is ready in the window
  have hgt : g ≤ 4 * r.1.ΔAC * b.slot := by
    simpa using gst_le_prevSlot_of_drained hD
  obtain ⟨kc, hkc, hkct⟩ := ReadyRead.exists_call_at hv hRR
  have hcD := twelve_le_cDur (r := r)
  have hready : ∀ u, 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) ≤ u →
      ReadyPayload b (localAt ep r v u).node.ac.holds (localAt ep r v u).node.ac.sampled id := by
    intro u hu
    have hmax : max (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) =
        4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC := max_self _
    have hhon : ∀ τ, τ ≤ 4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC → r.2.point.HonestAt v τ :=
      fun τ hτ hf => hRR.2.2.1 (r.2.point.faultyAt_mono hτ hf)
    refine payload_ready_at_read hv hD.reset.net hPR (by linarith) (y := v) (k := kc)
      (hkct ▸ hRR.2.2.1) hkc hkct.le ?_ (by rw [hkct]; linarith)
      (w := 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) (by linarith) (by rw [hmax]; linarith)
      (by rw [hmax]; exact hhon _ (by linarith)) ?_ (by rw [hmax]; rw [hT4] at hu; linarith)
    · intro j hj hrst
      have hjk : evtTime r j ≤ evtTime r kc := evtTime_mono hv hj hkc.1
      have hre := hD.reset.restart v j (hhon _ (hjk.trans hkct.le)) hrst
        (hjk.trans hkct.le)
      have hg0 : max g 0 ≤ 4 * r.1.ΔAC * b.slot := max_le hgt ht0
      linarith
    · rw [hmax]
      intro d hd₀ hd₁
      refine hRR.2.2.2 d (max_le (by linarith) ?_) (by linarith)
      linarith
  -- the window read
  set Hn := (r.2.sel (.c1 (b.slot + 1))).filter
    (fun k => r.2.point.HonestAt (r.2.key k)
      (4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC)) with hHn
  have hFault := honestSeats_fault hfb hH
  have hHne : Hn.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [← hHn, he, Finset.sdiff_empty] at hFault
    omega
  have heldAt : ∀ u, u < 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC →
      (∀ k ∈ Hn, ∃ a : HeadVote (Fintype.card V), a.signer = k ∧
        RunExtends r ⟨b.root, .full⟩ a.target ∧
        a ∈ ((localAt ep r v u).node.ac.headView
          (Goldilocks.Node.frame (localAt ep r v u).node) (b.slot + 1) ⊤).support) →
      b ∈ (localAt ep r v u).node.fg.tree := by
    intro u hu hvotes
    obtain ⟨k₁, hk₁⟩ := hHne
    obtain ⟨a, -, ha, hsup⟩ := hvotes k₁ hk₁
    obtain ⟨X, ⟨hX, -⟩, hXr⟩ := root_of_support hsup
    exact (above u hu a ha X hX hXr).1
  obtain ⟨u, hu₀, hu₁, hvotes, hl, hlat, hlock⟩ := window_read_of_batch hv hinj v
    ⟨b.root, .full⟩ (Nat.succ_pos b.slot) Hn (fun A => ReadyPayload b A.holds A.sampled id)
    (fun _ _ _ hg h => readyPayload_grows b hg h) (Finset.filter_subset _ _) hFault
    (sel_c1_card hv _) (fun k hk => (Finset.mem_filter.mp hk).2) hHne hPH hAJ'
    (P := fun a => RunExtends r ⟨b.root, .full⟩ a.target) le_rfl (by linarith) le_rfl
    (window_arrivals_extend hv hPH hRR' Hn (Finset.filter_subset _ _)
      fun k hk => (Finset.mem_filter.mp hk).2)
    (fun l hl _ hk => hcmp l hl hk)
    (fun l hl _ he => hcmp l hl (by
      have := Family.lockExpiry_atCut r v m l hl
      change l.expiry ≤ l.slot + ep.k at this
      omega))
    (fun u _ h₁ a ha B hB hBr => by
      obtain ⟨hbk, hbB⟩ := above u h₁ a ha B hB hBr
      exact (hFb u h₁ hbk).trans hbB)
    (fun u h₀ h₁ hvotes => by
      have hbk := heldAt u h₁ hvotes
      refine ⟨hHon u h₁, Or.inr fun X hX hXr => ?_, ⟨b, hbk, rfl, hFb u h₁ hbk⟩, hready u h₀,
        fun L st hst hT hx A' hR => full_domain_of_line hv hD
          ⟨Nat.findGreatest_le _, readAt_honest hRR' h₁.le⟩ (hTL u h₁) hbk (hh _ hbk)
          (readAt_store_slot hv h₁) L st hst hT hx A' hR⟩
      obtain rfl : X = b := hinj (hHon u h₁ hX) hb hXr
      omega)
  have hbk := heldAt u hu₁ hvotes
  have hDomU := full_domain_frame_of_line hv hD
    ⟨Nat.findGreatest_le _, readAt_honest hRR' hu₁.le⟩ (hTL u hu₁) hbk
    (hh _ hbk) (readAt_store_slot hv hu₁) (localAt ep r v u) (localAt ep r v u).node.fg
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v _)).1 subset_rfl
    ⟨b, hbk, rfl, hFb u hu₁ hbk⟩ (localAt ep r v u).node.ac (hready u hu₀)
  obtain ⟨observed, hobs, hon⟩ := onChain_of_window hbk (hFb u hu₁ hbk) hl hlat hlock
    (readAt_slot hv hRR' hAJ' hu₀ hu₁) hDomU
  obtain rfl : observed = .full := (hobs.resolve_left (by decide)).symm
  exact ⟨u, by rw [← hT4]; exact hu₀, by rw [← hT6]; exact hu₁,
    readAt_honestRead hRR' hAJ' hu₀ hu₁, hon⟩

end Consensus.EpbsGoldilocks.Batch

end
