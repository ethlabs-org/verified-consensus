module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastViableRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FinalizedTwo
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastReadyFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastAnchorNode
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastLocksLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFullRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # Honest casts two slots after a FULL candidate are above it

`nextCast_above_full`: in a run drained at `σ = b.slot + 1` with the slot-`σ` prompt heads above
`⟨b, FULL⟩` and `b`'s envelope promptly released, an honest HEAD cast of slot `σ + 1` names a
node at or above `⟨b, FULL⟩`, given the claim for the earlier slot-`(σ + 1)` casts, through
`castBallot_above_full_of_viable`. Its inputs are derived: the seat votes from the honest view
majority of the slot-`σ` views (`honestViewMajorityH_of_drained`, targets above `⟨b, FULL⟩` by
`promptBallot_runExtends`), the walk anchor from the pre-cast locks (`castLocks_comparable_gen`,
`castAnchor_comparable_node`), the finalized block below `b` (`finalized_anc_candidate_run_two`,
`finalized_anc_candidate_before_two`, with the high joint locks on `b`'s line by
`rootsComparable_high_next`), `b` stored before the freeze (`line_stored_before_cast_freeze`),
the readiness (`castReady_of_early_cut`, `castReadyTop_of_early_cut` with
`payload_ready_of_envelope`), and the viability witness of every store the cast can have read
(`castStore_viableWitnessFull`). `nextSlotBallot_above_full` is the induction over the events;
the ballots of slot after `b` before a cast extend `⟨b, FULL⟩` by the induction itself. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks Goldilocks.AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An honest cast two slots after a FULL candidate is above it.** -/
theorem nextCast_above_full (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {b : Beacon (Fintype.card V)}
    (hD : DrainedFrom r g rh aR (b.slot + 1) z)
    (hz : 4 * r.1.ΔAC * ((b.slot + 2 : Nat) : Int) + r.1.ΔAC ≤ z)
    (hfb : HeadFaultBound ep r (b.slot + 1) 3 r.2.horizon)
    {requireArrival : Bool}
    (hPH : PromptHeads ep r (b.slot + 1) ⟨b.root, .full⟩ requireArrival)
    (hbH : b ∈ HonestBlocks r) (hPR : PromptEnvelope ep r b)
    {v : V} {j : Nat} (hjl : j < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) (has : a.slot = b.slot + 2)
    (IH : ∀ c jc, jc < j → EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.signer ∈ r.2.sel (.c1 c.slot) → c.slot = b.slot + 2 →
      RunExtends r ⟨b.root, .full⟩ c.target) :
    RunExtends r ⟨b.root, .full⟩ a.target := by
  classical
  have : Nonempty V := ⟨v⟩
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := by linarith
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hF := committeeHonestHalf_of_healthy_gst hv hD.healthy (g_le_floor g _ h4)
  have hK := jointCarryStep_of_rowSources hv hnc (g := g) (rh := rh)
    (fun _ _ _ hD _ => castRowSources_of_drained hv hnc hD)
  have hA := attSourcedByLock_high hv hnc
    (highSourceFloor_of hv hnc hD hF)
  have hgt : g ≤ 4 * r.1.ΔAC * b.slot := by simpa using gst_le_prevSlot_of_drained hD
  have ht0 : (0 : Time) ≤ 4 * r.1.ΔAC * b.slot := by positivity
  have hzH : z ≤ r.2.horizon := hD.le_horizon
  have hts1 : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) = 4 * r.1.ΔAC * b.slot + 4 * r.1.ΔAC := by
    push_cast; ring
  have hts2 : 4 * r.1.ΔAC * ((b.slot + 2 : Nat) : Int) = 4 * r.1.ΔAC * b.slot + 8 * r.1.ΔAC := by
    push_cast; ring
  have hH : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC ≤ r.2.horizon := by linarith
  have hFs := committeeHonestHalf_of_healthy_gst hv hD.healthy (σ := b.slot + 1) (by linarith)
  -- the cast's times
  obtain ⟨hsend, hct, hjlo, hjhi⟩ := head_cast_sends hv hq ha
  rw [has] at hjlo hjhi
  obtain ⟨e₁, he₁, het₁⟩ := cast_event r hv hq ha
  have hcutT : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, he₁] using het₁
  have hcut1 : r.2.cutTime (j + 1) = evtTime r j := hcutT.trans hct.symm
  have hjz : evtTime r j ≤ z := by linarith
  have hvE : r.2.point.HonestAt v (evtTime r j) := hcut1 ▸ hvh
  have hvj : r.2.point.HonestAt v (r.2.cutTime j) := fun hf =>
    hvh (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hjl) hf)
  have hjz' : r.2.cutTime j ≤ z := (cutTime_le hv (Nat.le_succ j) hjl).trans (hcut1 ▸ hjz)
  -- a seed ballot of slot `σ` above `⟨b, FULL⟩`, its voter holding `b` high
  obtain ⟨c₀, j₀, hc₀, hc₀s, hc₀h, hc₀x⟩ := exists_promptBallot hv (by decide : 1 ≤ 3) hfb hPH hH
  have hc₀z : r.2.cutTime (j₀ + 1) ≤ 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + r.1.ΔAC := by
    have := (emittedAt_time hv hc₀).2
    rw [hc₀s] at this
    exact this
  have hc₀z' : r.2.cutTime (j₀ + 1) ≤ z := hc₀z.trans (by linarith)
  obtain ⟨q₀, hq₀, he₀, hh₀⟩ := emittedAt_iff.mp hc₀
  obtain ⟨T₀, hT₀, hT₀r⟩ := emitted_target_held hv hq₀ he₀
  have hx₀ : r.2.point.HonestAt (r.2.key c₀.signer) (r.2.cutTime (j₀ + 1)) := by
    obtain ⟨e₀, hev₀, het₀⟩ := cast_event r hv hq₀ he₀
    have : r.2.cutTime (j₀ + 1) = q₀.time := by simpa only [Model.Run.cutTime, hev₀] using het₀
    exact this ▸ hh₀
  have hj₀l : j₀ + 1 ≤ r.2.events.length := emittedAt_lt_length hv hc₀
  have hsub₀ := store_subset_honestBlocks hv hj₀l hx₀
  have hb₀ : b ∈ (Reads.atCut r (r.2.key c₀.signer) (j₀ + 1)).node.fg.tree := by
    obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ :=
      ballotAbove_iff.mp (ballotAbove_of_runExtends_honest hv hnc hbH hc₀x)
    rw [hinj hR hbH hRr, hinj hT (hsub₀ hT₀) (hTr.trans hT₀r.symm)] at hRT
    have hbT := store_anc_of_held_anc hcoh (hRT.mono honestBlocks_subset_held) hT₀
    rcases Relation.ReflTransGen.cases_head hbT with h | ⟨_, hp, _⟩
    · exact h ▸ hT₀
    · exact hp.1
  have hbh := hHigh_of_drained_ext hv hnc hD hF hK hc₀ hc₀z' hc₀s.ge hbH hc₀x le_rfl hb₀
  -- horizon-honest seated ballots of slot `σ` and `σ + 1` before the cast are above `⟨b, FULL⟩`
  have hBal : ∀ c jc, jc < j → EmittedAt r c jc →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → c.signer ∈ r.2.sel (.c1 c.slot) →
      b.slot + 1 ≤ c.slot → RunExtends r ⟨b.root, .full⟩ c.target := by
    intro c jc hjc hc hch hcs hlo
    have hsl : c.slot ≤ b.slot + 2 := emittedAt_slot_le hv hc
      ((evtTime_mono hv hjc.le hjl).trans_lt (by push_cast at hjhi ⊢; linarith))
    rcases (by omega : c.slot = b.slot + 1 ∨ c.slot = b.slot + 2) with h | h
    · exact promptBallot_runExtends hv hPH hH hc h hch
    · exact IH c jc hjc hc hch hcs h
  -- the high joint locks before the cast are on `b`'s line
  have hlines : ∀ l n, n ≤ j → HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) rh l n →
      RootsComparable r l.target.root b.root := by
    intro l n hn hl
    refine rootsComparable_high_next hv hnc hD hbH hF hK
      ⟨c₀, j₀, hc₀, hc₀z', hc₀s.ge, ballotAbove_of_runExtends_honest hv hnc hbH hc₀x⟩ hl
      (hn.trans hjl.le) ((cutTime_le hv hn hjl.le).trans hjz')
      fun c jc hc hcH hjc hcs T hT hTr => ?_
    obtain ⟨R, hR, hRr, T', hT', hT'r, hRT⟩ := ballotAbove_iff.mp
      (ballotAbove_of_runExtends_honest hv hnc hbH
        (hBal c jc (by omega) hc hcH (emittedAt_seated hv hc) hcs))
    rw [hinj hR hbH hRr, hinj hT' hT (hT'r.trans hTr.symm)] at hRT
    exact Or.inr hRT
  -- the voter's stores hold no block past the cast's slot, and the finalized block is below `b`
  have hslot1 : ∀ B ∈ (Reads.atCut r v (j + 1)).node.fg.tree, B.slot ≤ b.slot + 2 :=
    fun B hB => has ▸ castCut_slot_le hv hq ha B hB
  have hslotj : ∀ B ∈ (Reads.atCut r v j).node.fg.tree, B.slot ≤ b.slot + 2 :=
    fun B hB => hslot1 B (Family.fg_blocks_mono hv v (Nat.le_succ j) hB)
  have hFbj := finalized_anc_candidate_run_two hv hnc hD hA hj₀l hx₀ hb₀ hbh hjl.le hvj hlines
    hslotj
  have ha1 : a.slot - 1 = b.slot + 1 := by omega
  obtain ⟨k, hkj, hbk, hkt⟩ := line_stored_before_cast_freeze hv hD.reset.net hvE hjz hq ha
    (by rw [ha1]; linarith) (show b.slot + 1 < a.slot by omega)
    ⟨_, _, hj₀l, hx₀, hb₀, hc₀z⟩ hFbj
  have hbj : b ∈ (Reads.atCut r v j).node.fg.tree := Family.fg_blocks_mono hv v hkj hbk
  have hbj1 : b ∈ (Reads.atCut r v (j + 1)).node.fg.tree :=
    Family.fg_blocks_mono hv v (Nat.le_succ j) hbj
  have hbF := finalized_anc_candidate_before_two hv hnc hD hA hj₀l hx₀ hb₀ hbh hjl hvh hlines
    hbj1 hslot1
  have hsubH := store_subset_honestBlocks hv hjl hvh
  -- the cast store
  obtain ⟨st₀, hr₀, -, hf₀, hlo₀, hhi₀, hFF₀, hanc₀, -⟩ := Family.castStore_in_cut hq ha
  have hb₀st : st₀.Anc st₀.F b := hanc₀ _ (Goldilocks.Store.cache_invariants _ _ _ st₀ hr₀).1 _
    (hlo₀ hbj) (hFF₀.trans hbF)
  have hbFst : ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
      (Header (Fintype.card V)),
      q.frame = eraseFrame st.toFrame → (Reads.atCut r v j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree → st.Anc st.F b := by
    intro st hf hlo hhi
    have hbq : eraseBlock b ∈ q.frame.tree := by rw [hf₀]; exact ⟨b, ⟨hlo₀ hbj, hb₀st⟩, rfl⟩
    rw [hf] at hbq
    obtain ⟨X, ⟨hX, hFX⟩, hXe⟩ := hbq
    have hinjS := (Goldilocks.Store.accepted_tree _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1).2.1.1
    obtain rfl : X = b := hinjS (hhi hX) (hhi (hlo hbj)) (root_of_erase hXe)
    exact hFX
  -- `b`'s payload is ready at the voter before `ts(b.slot) + 3Δ`
  obtain ⟨-, hjl', e, he, -⟩ := hsend
  have hhonE : ∀ τ, τ ≤ evtTime r j → r.2.point.HonestAt v τ :=
    fun τ hτ hf => hvE (r.2.point.faultyAt_mono hτ hf)
  have hmax : max (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) =
      4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC := max_self _
  obtain ⟨m, hml, -, hmt, hR⟩ := payload_ready_of_envelope hv hD.reset.net hPR
    (by linarith) hvE ⟨hjl', List.ne_nil_of_mem he⟩ hjz
    (fun j' hj' hrst => by
      have hjk : evtTime r j' ≤ evtTime r j := evtTime_mono hv hj' hjl
      have hre := hD.reset.restart v j' (hhonE _ hjk) hrst (hjk.trans hjz)
      have hg0 : max g 0 ≤ 4 * r.1.ΔAC * b.slot := max_le hgt ht0
      linarith)
    (by push_cast at hjlo; linarith) (w := 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) (by linarith)
    (by rw [hmax]; linarith) (by rw [hmax]; exact hhonE _ (by push_cast at hjlo; linarith))
    (by
      rw [hmax]
      intro d hd₀ hd₁
      exact hD.healthy.awake v d (max_le (by linarith) (by linarith)) (le_trans (by linarith) hzH)
        (hhonE _ (by push_cast at hjlo; linarith)))
  rw [hmax] at hmt
  have hmj : m ≤ j := by
    by_contra hmj
    have := cutTime_le hv (show j + 1 ≤ m by omega) hml
    rw [hcut1] at this
    push_cast at hjlo
    linarith
  have hmt' : r.2.cutTime m < 4 * r.1.ΔAC * ((a.slot - 1 : Nat) : Int) + 3 * r.1.ΔAC := by
    rw [ha1]; linarith
  -- the cast's slot and the views' slot
  obtain ⟨-, hkind, hslot, -⟩ := walkInput_of_head_cast r hv hq ha
  obtain ⟨-, -, -, -, W, hVT, -⟩ := Family.voter_event hv v hq hkind
  obtain ⟨-, hqs, -⟩ := AC.voterTally_iff.mp hVT
  have hst : (Family.params (Reads.atCut r v j)).slot q.time = b.slot + 2 := by
    rw [← has]; exact hslot.symm
  have hqb : q.slot = b.slot + 1 := by rw [hqs, hst]; rfl
  -- the honest view majority of the slot-`σ` views, above `⟨b, FULL⟩`
  obtain ⟨H, hHP, hcP, hcC, hHv⟩ := honestViewMajorityH_iff.mp
    (honestViewMajorityH_of_drained hv hnc hD) v j q (b.slot + 1) hjl hvh hq hkind hqb
    (by omega) (by simpa using hgt) (by linarith)
    (fun c jc hc hcs hch B hB hBr => by
      obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp
        (ballotAbove_of_runExtends_honest hv hnc hbH (promptBallot_runExtends hv hPH hH hc hcs hch))
      rw [hinj hR hbH hRr, hinj hT hB (hTr.trans hBr.symm)] at hRT
      exact (Goldilocks.Anc.mono hsubH hbF).trans hRT)
    (fun c jc hc hcs hch B hB hBr => by
      obtain ⟨T, hT, hTr, hTs⟩ := emitted_target_slot_le hv hc
      have hcH : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (jc + 1)) := fun hf =>
        hch (r.2.point.faultyAt_mono (by
          have := (emittedAt_time hv hc).2
          rw [hcs] at this
          linarith) hf)
      have hTH := store_subset_honestBlocks hv (emittedAt_lt_length hv hc) hcH hT
      obtain rfl : B = T := hinj hB hTH (hBr.trans hTr.symm)
      exact ⟨hTs, fun h => emitted_target_pending hv hc hT hTr h⟩)
  have hsubst : st₀.tree ⊆ HonestBlocks r := hhi₀.trans hsubH
  have hbst : ∃ X ∈ st₀.toFrame.tree, X.root = (⟨b.root, .full⟩ : Node).root :=
    ⟨b, ⟨hlo₀ hbj, hb₀st⟩, rfl⟩
  have hVotes : ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
      Extends q.frame ⟨b.root, .full⟩ c.target ∧ ∀ c' ∈ q.heads.held, c'.signer = k → c' = c := by
    intro k hk
    obtain ⟨hks, hkh, c, hc, hck, hcs, hcsup, huniq, ⟨X, hX, hXr⟩, jc, -, hcE⟩ := hHv k hk
    refine ⟨c, hc, hck, hcsup, ?_, huniq⟩
    rw [hf₀] at hX ⊢
    obtain ⟨X₀, hX₀, rfl⟩ := hX
    exact runExtends_to_frame hv hnc hr₀ hsubst hbst ⟨X₀, hX₀, hXr⟩
      (promptBallot_runExtends hv hPH hH hcE hcs (hck ▸ hkh))
  have hsd := Finset.card_sdiff_add_card_eq_card hHP
  have hcs : (Family.params (Reads.atCut r v j)).committeeSize ≤ 2 * H.card := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 (b.slot + 1))
    change (r.2.sel (.c1 (b.slot + 1))).card = min ep.headSeats (Fintype.card V) at h
    change min (Fintype.card V) ep.headSeats ≤ 2 * H.card
    rw [min_comm, ← h]
    exact hcC.le
  -- the walk anchor, from the pre-cast locks
  obtain ⟨A, hOwn, -, -, -, -, -, -, hWI, -, -, -, -, -, -, -, -, -, -, hlocks, -⟩ :=
    walkInput_of_head_cast_locks_own hv hq ha hvh
  have hRun : ∀ l ∈ A.locks, (Family.params (Reads.atCut r v j)).slot q.time - 1 ≤ l.slot →
      (∃ B ∈ q.frame.tree, B.root = l.target.root) →
      NodesComparable r ⟨b.root, .full⟩ l.target := by
    intro l hl hls _
    rw [hst] at hls
    refine castLocks_comparable_gen hv hnc hFs hjl hvh hq ha (lo := b.slot + 1) has
      (emitted_signer_key hv hq ha)
      (fun c jc hjc hc hch hcs hlo =>
        nodesComparable_iff.mpr (Or.inl (hBal c jc hjc hc hch hcs hlo)))
      (fun q' hq' hk hlo => ?_) hlocks hOwn l hl (by omega)
    have hq'l := optimistic_slot_le_cast hv hq ha hq' hk
    rw [hst] at hq'l
    refine (committeeHonestHalf_iff.mp hFs) q'.slot hlo ?_
    have hle : ((q'.slot : Nat) : Int) ≤ ((b.slot + 2 : Nat) : Int) := by exact_mod_cast hq'l
    have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
    linarith
  have hAnchor := castAnchor_comparable_node hv hnc hjl hvh hq ha (P := ⟨b.root, .full⟩) rfl hbj
    hbF hWI H hcs (fun k hk => by
      obtain ⟨c, hc, hck, hcsup, hext, -⟩ := hVotes k hk
      exact ⟨c, hcsup, hc, hck, hext⟩) hRun
  have hHigh1 := hHigh_of_drained_ext hv hnc hD hF hK hc₀ hc₀z' hc₀s.ge hbH hc₀x le_rfl hbj1
  exact castBallot_above_full_of_viable hv hjl hvh hq ha hbj hbF (by rw [hst]; omega)
    (fun st hr hbt _ hhi _ hσ hbst => by
      rw [hst]
      exact castStore_viableWitnessFull hv hnc hD hF hbH ⟨hjl, hvh⟩
        (fun d jd hjd hd hdH hds => hBal d jd hjd hd hdH (emittedAt_seated hv hd) hds) hlines
        hHigh1 hslot1 hr hbt hhi (hσ b hbst) hbst)
    (fun st hf hlo hhi A' l1 l2 l3 l4 hWI' =>
      ⟨castReady_of_early_cut hv hq ha (by omega) hkj hbk hkt hbj hbFst st hf hlo hhi A' l1 l2 l3
        l4 hWI',
       castReadyTop_of_early_cut hv hq ha (by omega) hkj hbk hkt hmj hmt' hR st hf hlo hhi A' l1 l2
        l3 l4 hWI'⟩)
    q.heads.participants H hHP (by omega) subset_rfl hVotes hAnchor

/-- **Seated, horizon-honest ballots of slots `σ` and `σ + 1` are above a FULL candidate**
(`σ = b.slot + 1`): slot `σ` by `promptBallot_runExtends`, slot `σ + 1` by
`nextCast_above_full` with the claim for the earlier events (strong induction on the event
index); the FG input of each cast is derived inside the induction from the earlier ballots. -/
theorem nextSlotBallot_above_full (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {b : Beacon (Fintype.card V)}
    (hD : DrainedFrom r g rh aR (b.slot + 1) z)
    (hz : 4 * r.1.ΔAC * ((b.slot + 2 : Nat) : Int) + r.1.ΔAC ≤ z)
    (hfb : HeadFaultBound ep r (b.slot + 1) 3 r.2.horizon)
    {requireArrival : Bool}
    (hPH : PromptHeads ep r (b.slot + 1) ⟨b.root, .full⟩ requireArrival)
    (hbH : b ∈ HonestBlocks r) (hPR : PromptEnvelope ep r b) :
    ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → b.slot + 1 ≤ a.slot → a.slot ≤ b.slot + 2 →
      RunExtends r ⟨b.root, .full⟩ a.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hH : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC ≤ r.2.horizon := by
    have := hD.le_horizon
    push_cast at hz ⊢
    linarith
  intro a j
  induction j using Nat.strong_induction_on generalizing a with
  | _ j ih =>
  intro ha hah hseat hlo hhi
  rcases (by omega : a.slot = b.slot + 1 ∨ a.slot = b.slot + 2) with has | has
  · exact promptBallot_runExtends hv hPH hH ha has hah
  obtain ⟨q, hq, hem, hqh⟩ := emittedAt_iff.mp ha
  obtain ⟨e, he, het⟩ := cast_event r hv hq hem
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcutT : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, he] using het
  have hvh : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := hcutT ▸ hqh
  exact nextCast_above_full hv hnc hD hz hfb hPH hbH hPR hjl hvh hq hem has
    (fun c jc hjc hc hch hcs hcsl => ih jc hjc c hc hch hcs (by omega) (by omega))

end Consensus.EpbsGoldilocks

end
