module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFullRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.FinalitySlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The regular FULL read: run-side pieces

Pieces of G4(b) conjunct 4 (`RegularFull`), whose read is the reader's regular tick at
`ts(b.slot + 2) + 2Δ` over the slot-`(b.slot + 1)` batch for `⟨b, FULL⟩`:
* `drainedAt_mono`: a run drained at a slot is drained at every later slot (same read bound);
* `finalized_anc_candidate_two`: the finalized-tip step of `finalized_anc_candidate` for stores of
  blocks of slot at most `b.slot + 2` (a finalized block other than genesis is two slots below a
  block of its store, `store_F_slot`);
* `regularView_batch_node`: the batch votes in a reader's regular view (`regularView_batch`) for
  any candidate node `x` and batch slot, the honest votes extending `x` rather than naming it
  (`promptBallot_runExtends`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A run drained at a slot is drained at every later slot**, with the same read bound. -/
theorem drainedAt_mono {g aR z : Time} {u u' : Nat} (hD : DrainedAt ep r g aR u z)
    (hu : u ≤ u') : DrainedAt ep r g aR u' z := by
  have hΔ := r.1.ΔAC_pos
  refine ⟨hD.1, hD.2.1.trans ?_, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1.trans hu, hD.2.2.2.2.2⟩
  have : (4 * r.1.ΔAC * u : Time) ≤ 4 * r.1.ΔAC * u' :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by linarith)
  linarith

/-- **The finalized tip of an honest cut store, two slots after the candidate, is below it.** As
`finalized_anc_candidate` (NextSlotLine.lean), for a store of blocks of slot at most
`b.slot + 2`: the finalized tip is comparable with `b` (`voterFinalized_comparable`), and strictly
above `b` it would be two slots below a block of the store (`store_F_slot`), of slot above
`b.slot + 2`. -/
theorem finalized_anc_candidate_two (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop}
    (hA : AttSourcedByLock r Q (resetHeight r g)) {b : Beacon (Fintype.card V)} {x : V}
    {i : Nat} (hi : i ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime i))
    (hbx : b ∈ (Reads.atCut r x i).node.fg.tree)
    (hbh : resetHeight r g < ((Reads.atCut r x i).node.fg.σ b.root).h) {y : V} {j : Nat}
    (hj : j ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime j))
    (hlines : ∀ l n, n ≤ j → Q l n → RootsComparable r l.target.root b.root)
    (hbj : b ∈ (Reads.atCut r y j).node.fg.tree)
    (hslot : ∀ B ∈ (Reads.atCut r y j).node.fg.tree, B.slot ≤ b.slot + 2) :
    (Reads.atCut r y j).node.fg.Anc (Reads.atCut r y j).node.fg.F b := by
  have hcoh := heldBlocks_coherent hv hnc
  obtain ⟨hR, hBd, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)
  have hFm := (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
  rcases voterFinalized_comparable hv hnc hD hA hi hx hbx hbh hj hy hlines with h | h
  · have hbF := store_anc_of_held_anc hcoh (h.mono honestBlocks_subset_held) hFm
    rcases AC.slot_lt_of_store_anc hBd hbF with rfl | hlt
    · exact .refl
    rcases store_F_slot hR with hg | ⟨W, hW, hFW⟩
    · have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hR
      have hFg := hacc.2.1.1 hFm hacc.2.2.1 hg
      rw [hFg] at hlt
      exact absurd hlt (by simp [Goldilocks.Params.genesisBlock])
    · have := hslot W hW
      omega
  · exact store_anc_of_held_anc hcoh (h.mono honestBlocks_subset_held) hbj

open Classical in
/-- **The batch votes in a reader's regular view, for any candidate node.** `regularView_batch`
(RegularVotes.lean) for the Healthy batch premise (denominator 3) for a node `x` at slot `σ`: with
GST at or before `ts(σ)` and the freeze `ts(σ) + 3Δ` within the service horizon, at an honest
reader's regular tally `q₂` of slot `σ` whose finalized block after the event is below every
honest block named by a horizon-honest ballot of slot `σ` (`hFB`), the seats of slot `σ` and
their horizon-honest part `H` satisfy the batch-vote conjuncts of `onChain_of_regular_above`,
each seat of `H` holding exactly one ballot, early-supported, whose target extends `x`
(`promptBallot_runExtends`). -/
theorem regularView_batch_node (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {x : Node} {σ : Nat}
    {full : Option (Beacon (Fintype.card V))} (hB : HealthyBatch ep r σ 3 x full)
    (hH : 4 * r.1.ΔAC * σ + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hg : g ≤ 4 * r.1.ΔAC * σ) (hdz : 4 * r.1.ΔAC * σ + 3 * r.1.ΔAC ≤ z)
    {v : V} {i₂ : Nat} {q₂ : Tally (Fintype.card V)} (hq₂ : q₂ ∈ Reads.talliesAt r v i₂)
    (hk₂ : q₂.kind = .regular) (hs₂ : q₂.slot = σ)
    (hh₂ : r.2.point.HonestAt v (r.2.cutTime (i₂ + 1)))
    (hFB : ∀ a j, EmittedAt r a j → a.slot = σ →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → ∀ B ∈ HonestBlocks r,
      B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (i₂ + 1)).node.fg.F B) :
    let seats := r.2.sel (.c1 σ)
    let H := seats.filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
    H ⊆ seats ∧ seats.card = min (Fintype.card V) ep.headSeats ∧
      3 * (seats \ H).card < seats.card ∧ q₂.heads.participants ⊆ seats ∧
      ∀ k ∈ H, ∃ a ∈ q₂.heads.held, a.signer = k ∧ a ∈ q₂.heads.support ∧
        RunExtends r x a.target ∧ ∀ a' ∈ q₂.heads.held, a'.signer = k → a' = a := by
  intro seats H
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  -- the reader's regular tally reads its pool
  obtain ⟨hl₂, -, -, -, A₂, hR, -, hA₂U, -, -⟩ := Family.regular_event hv v hq₂ hk₂
  obtain ⟨-, -, -, -, hheld, -⟩ := AC.regTally_iff.mp hR
  have hpool : ∀ a ∈ q₂.heads.held, ∃ u, (a, u) ∈ (Reads.atCut r v (i₂ + 1)).node.ac.heads :=
    fun a ha => by
      obtain ⟨u, hu, -⟩ := hheld a ha
      exact ⟨u, hA₂U _ hu⟩
  have hcard : seats.card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 σ)
    change seats.card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  refine ⟨Finset.filter_subset _ _, hcard, ?_, ?_, ?_⟩
  · -- the faulty seats are fewer than a third
    have hF := hB.2.1
    change 3 * ((seats.map r.2.key.toEmbedding) ∩ r.2.point.faultyAt r.2.horizon).card <
      (seats.map r.2.key.toEmbedding).card at hF
    have hsd : seats \ H = seats.filter fun k => r.2.key k ∈ r.2.point.faultyAt r.2.horizon := by
      ext k
      simp only [H, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨hk, hn⟩
        exact ⟨hk, by by_contra hf; exact hn ⟨hk, hf⟩⟩
      · rintro ⟨hk, hf⟩
        exact ⟨hk, fun h => h.2 hf⟩
    have hm : (seats.map r.2.key.toEmbedding) ∩ r.2.point.faultyAt r.2.horizon =
        (seats.filter fun k => r.2.key k ∈ r.2.point.faultyAt r.2.horizon).map
          r.2.key.toEmbedding := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hf⟩; exact ⟨k, ⟨hk, hf⟩, rfl⟩
      · rintro ⟨k, ⟨hk, hf⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hf⟩
    rw [hm, Finset.card_map, Finset.card_map] at hF
    rw [hsd]
    exact hF
  · -- participants are seated
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨u, hu⟩ := hpool a ha
    obtain ⟨-, -, hs⟩ := hheld a ha
    have := (Compat.seated_iff.mp (Compat.seated_atCut hv v (i₂ + 1))).2 _ hu
    change a.signer ∈ r.2.sel (.c1 a.slot) at this
    rwa [hs, hs₂] at this
  · intro k hk
    obtain ⟨hks, hkh⟩ := Finset.mem_filter.mp hk
    -- the seat's prompt HEAD
    have honT : r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * σ + 2 * r.1.ΔAC) :=
      fun hf => hkh (r.2.point.faultyAt_mono hH hf)
    obtain ⟨i, u, o, a, -, hu, -, -, -, -, hka, has, q, hq, -, hem, hqu, -, -⟩ :=
      hB.2.2 k hks honT
    have haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := hka ▸ hkh
    have huH : u ≤ r.2.horizon := by linarith
    have hax : r.2.point.HonestAt (r.2.key a.signer) q.time := by
      rw [hka, hqu]; exact fun hf => hkh (r.2.point.faultyAt_mono huH hf)
    have haE : EmittedAt r a i := emittedAt_iff.mpr ⟨q, hka ▸ hq, hem, hax⟩
    have hext := promptBallot_runExtends hv hB.2.2 hH haE has haH
    -- the shape of the target's block
    obtain ⟨T, hT, hTr, hTs⟩ := emitted_target_slot_le hv haE
    have hTH : T ∈ HonestBlocks r := by
      obtain ⟨q', hq', he', hh'⟩ := emittedAt_iff.mp haE
      obtain ⟨e0, he0, het⟩ := cast_event r hv hq' he'
      have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
      have hct : r.2.cutTime (i + 1) = q'.time := by
        simp only [Model.Run.cutTime, he0]; exact het
      exact store_subset_honestBlocks hv hil (hct ▸ hh') hT
    have hShape : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending) := by
      intro B hB' hBr
      obtain rfl : B = T := hinj hB' hTH (hBr.trans hTr.symm)
      exact ⟨hTs, fun he => emitted_target_pending hv haE hT hTr he⟩
    have huniq : ∀ a' ∈ q₂.heads.held, a'.signer = k → a'.slot = a.slot → a' = a := by
      intro a' ha' hs' hsl'
      obtain ⟨u', hu'⟩ := hpool a' ha'
      have hcH : r.2.cutTime (i₂ + 1) ≤ r.2.horizon := by
        obtain ⟨e, he⟩ : ∃ e, r.2.events[i₂]? = some e :=
          ⟨_, List.getElem?_eq_getElem hl₂⟩
        have hc : r.2.cutTime (i₂ + 1) = e.time := by simp only [Model.Run.cutTime, he]
        rw [hc]
        exact ((show r.2.ExecutionValid from hv).in_horizon e (List.mem_of_getElem? he)).2
      have hk' : r.2.point.HonestAt (r.2.key a'.signer) (r.2.cutTime (i₂ + 1)) := by
        rw [hs']
        exact fun hf => hkh (r.2.point.faultyAt_mono hcH hf)
      obtain ⟨j', -, hE'⟩ := pool_ballot_emitted hv hl₂ hu' hk'
      exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a' a j' i hE' haE
        (hs'.trans hka.symm) hsl'
    rcases regular_read_supports_honest_cast hv hnc hD.2.2.2.1.1 (hka ▸ hq) hem hax has hg hq₂ hk₂
      hs₂ hh₂ hdz (hFB a i haE has haH) hShape with
      ⟨hah, has2⟩ | ⟨a₁, h₁, a₂, h₂, h12, h1, -, hs1, -, hsl1, -⟩
    · refine ⟨a, hah, hka, has2, hext, fun a' ha' hs' => huniq a' ha' hs' ?_⟩
      obtain ⟨-, -, hsl'⟩ := hheld a' ha'
      rw [hsl', hs₂, has]
    · exact absurd (huniq a₁ h₁ (hs1.trans hka) hsl1) h1

end Consensus.EpbsGoldilocks

end
