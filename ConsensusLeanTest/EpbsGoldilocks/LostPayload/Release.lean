module
public import ConsensusLeanTest.EpbsGoldilocks.LostPayload.Bid
public import ConsensusLeanTest.EpbsGoldilocks.LostPayload.Event
public import ConsensusLeanTest.EpbsGoldilocks.LostPayload.Sample
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.QuietRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Trace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadHeadReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadFrameProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A late payload: the release

`SlotOne.released`: at the end of its waiting time the builder of the block of slot 1 holds the
block and the votes of all four validators, so it has released the envelope.
`SlotOne.envelope_late`: it needs the vote of a validator that is neither the proposer nor itself,
which comes `2d` after the start of the slot at the earliest. So the proposer holds the envelope
`3d` after it at the earliest (`SlotOne.hold_late`). -/

namespace Consensus.EpbsGoldilocks.LostPayload
open Model

variable {Δ d : Time} {hΔ : 0 < Δ}

/-- What a node has seen is in its view. -/
theorem view_of_seen {w : Fin 4} {i : Nat} {o : Wire.Object 4}
    (h : o ∈ (Reads.atCut (R hΔ d) w i).seen) : o ∈ (run hΔ d).ViewIdx w i := by
  rcases (FGProjection.RunCuts.src_iff (run hΔ d)).1 ((FGProjection.Calls.held_iff.mp
    (FGProjection.RunCuts.held_stateBefore (run hΔ d) i w)).1 _ h).self with
    ⟨j, hj, O, τ, he, ho⟩ | ⟨j, hj, τ, hs, ho⟩
  · exact (run hΔ d).mem_viewIdx_iff.2 ⟨j, O, hj, Or.inr ⟨τ, he⟩, ho⟩
  · exact (run hΔ d).mem_viewIdx_iff.2 ⟨j, o, hj, Or.inl ⟨τ, hs, ho⟩, Obj.Contains.refl o⟩

theorem own_key (w : Fin 4) (i : Nat) : (Reads.atCut (R hΔ d) w i).key = w :=
  (FGProjection.RunCuts.key_stateBefore (run hΔ d) four_pos i w).trans own

theorem roles (v : Fin 4) : (R hΔ d).2.ownKey v ∈ (R hΔ d).2.sel .builder ∧
    (R hΔ d).2.ownKey v ∈ (R hΔ d).2.sel .localDuty ∧ (R hΔ d).2.ownKey v ∈ (R hΔ d).2.sel .fg := by
  change (run hΔ d).ownKey v ∈ (run hΔ d).sel _ ∧ (run hΔ d).ownKey v ∈ (run hΔ d).sel _ ∧
    (run hΔ d).ownKey v ∈ (run hΔ d).sel _
  rw [run_sel]
  exact ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩

/-- **Every validator votes in slot 1.** -/
theorem casts (hd : 0 ≤ d) (v : Fin 4) :
    ∃ (a : HeadVote 4) (j : Nat), EmittedAt (R hΔ d) a j ∧ a.signer = v ∧ a.slot = 1 :=
  ready_seat_casts (r := R hΔ d) (valid hd) (m := 1) (k' := v)
    (by change _ ∈ (run hΔ d).sel _; rw [run_sel]; exact Finset.mem_univ _) (ready _ _ _)
    (by change 4 * Δ * ((1 : Nat) : Time) + Δ ≤ (run hΔ d).horizon
        rw [run_horizon]; push_cast; linarith)

/-- A bid that validator `0` holds and that another validator signed, that validator recorded as
offered. -/
theorem offered (hd : 0 ≤ d) {i : Nat} {b : Bid 4}
    (hb : b ∈ (Reads.atCut (R hΔ d) 0 i).node.ac.offers) (h0 : b.builder ≠ 0) :
    ∃ j < i, (b, b.digest) ∈ (Reads.atCut (R hΔ d) b.builder (j + 1)).offered := by
  have hv : (epbsSystem (par Δ) (Fin 4)).Valid (R hΔ d) := valid hd
  have hs := ((Family.offersOk_iff _).1 (Family.offersOk_atCut (R hΔ d) 0 i)).2 b hb
  have hsrc := ((FGProjection.Calls.held_iff.mp
    (FGProjection.RunCuts.held_stateBefore (run hΔ d) i 0)).1 _ hs).self
  obtain ⟨k, hk, t, hse, ho⟩ : ∃ k < i, ∃ t, (run hΔ d).SendsAt b.builder k t ∧
      Wire.acObj b.builder (.bid b) ∈ (run hΔ d).releasesAt k := by
    have hkey : (run hΔ d).key b.builder = b.builder := by rw [run_key]; rfl
    rcases (FGProjection.RunCuts.src_iff (run hΔ d)).mp hsrc with
      ⟨j, hj, O, τ, he, hpart⟩ | ⟨j, hj, τ, hsend, hrel⟩
    · obtain ⟨k, hk, t, h1, h2⟩ := FGProjection.RunCuts.signed_part_released (run hΔ d) (valid hd)
        (Or.inr he) hpart (k := b.builder) rfl (honest _ _)
      exact ⟨k, hk.trans_lt hj, t, hkey ▸ h1, h2⟩
    · exact absurd (release_signer (u := b.builder) ⟨j, hsend, hrel⟩ (congrArg some hkey)) h0
  exact ⟨k, hk, ((throughout (r := R hΔ d) hv roles (fun k v t => no_restart hd k v t)
    b.builder).2.1 k t hse _ ho).2 b rfl⟩

/-- **A HEAD vote of another validator in a pool was cast `d` earlier.** -/
theorem pooled_vote (hd : 0 ≤ d) {w : Fin 4} {i : Nat} {T : Time}
    (hT : ∀ k < i, ∀ o t, (run hΔ d).events[k]? = some (.deliver w o t) → t ≤ T)
    {a : HeadVote 4} {u : Time} (ha : (a, u) ∈ (Reads.atCut (R hΔ d) w i).node.ac.heads)
    (hw : a.signer ≠ w) : ∃ j, EmittedAt (R hΔ d) a j ∧ evtTime (R hΔ d) j + d ≤ T := by
  have hv : (epbsSystem (par Δ) (Fin 4)).Valid (R hΔ d) := valid hd
  obtain ⟨x, hx, hm, hauth⟩ := (head_pool_backed_atCut (r := R hΔ d) w i ha).resolve_right
    fun h => hw (h.trans (own_key w i))
  have hs : (run hΔ d).signerOf x = some a.signer := by
    obtain ⟨a', m, cs⟩ := x
    change a' = _ at hauth
    subst hauth
    change some ((run hΔ d).key _) = _
    rw [run_key]; rfl
  obtain ⟨t, ht, k, hk, hxk⟩ := seen_other hd hT (view_of_seen hx) hs hw
  obtain ⟨j, hj, he⟩ := emittedAt_of_release (r := R hΔ d) hv (a := a) (j := k) (τ := t)
    (by change (run hΔ d).SendsAt ((run hΔ d).key a.signer) k t; rw [run_key]; exact hk) hxk hm
  obtain ⟨e, he', -, het⟩ := hk.exists_event
  have hkl := (List.getElem?_eq_some_iff.1 he').1
  have := evtTime_mono hv hj hkl
  rw [evt he', het] at this
  exact ⟨j, he, by linarith⟩

/-- A held block of slot 1 is the proposal. -/
theorem slot_one (hd : 0 ≤ d) {i k : Nat} {B D : Beacon 4} (hB : HonestProposal (R hΔ d) i B)
    (hBs : B.slot = 1) {w : Fin 4} (hk : k ≤ (run hΔ d).events.length)
    (hD : D ∈ (Reads.atCut (R hΔ d) w k).node.fg.tree) (hs : D.slot = 1) : D = B ∧ i < k := by
  have hv : (epbsSystem (par Δ) (Fin 4)).Valid (R hΔ d) := valid hd
  obtain ⟨t, ht⟩ := (blockCorrespondence_iff.1 (blockCorrespondence_atCut (R hΔ d) w k)).1 D hD
  have he := (store_honest_erased hv (v := w) ⟨hk, honest _ _⟩ hD).2
  replace ht : (D, t) ∈ (Reads.atCut (R hΔ d) w k).node.ac.blocks :=
    (congrArg (fun X : Beacon 4 => (X, t)) he) ▸ ht
  exact held_eq_proposal (R hΔ d) hv hB.1 ht (hs.trans hBs.symm) (by omega)
    fun _ _ _ τ _ => honest _ τ

/-- **While the clock is in slot 1, a held block of slot 1 is in the frame.** -/
theorem in_frame (hd : 0 ≤ d) {i k : Nat} {B : Beacon 4} (hB : HonestProposal (R hΔ d) i B)
    (hBs : B.slot = 1) {w : Fin 4} (hBk : B ∈ (Reads.atCut (R hΔ d) w k).node.fg.tree)
    (hk : k ≤ (run hΔ d).events.length) (ht : (Reads.atCut (R hΔ d) w k).time < 8 * Δ) :
    B ∈ (Goldilocks.Node.frame (Reads.atCut (R hΔ d) w k).node).tree := by
  have hv : (epbsSystem (par Δ) (Fin 4)).Valid (R hΔ d) := valid hd
  obtain ⟨hreach, hbound, -⟩ := AC.nodeChain_iff.1 (Family.nodeChain_atCut (R hΔ d) w k)
  obtain ⟨-, -, -, hF⟩ := blockCorrespondence_iff.1 (blockCorrespondence_atCut (R hΔ d) w k)
  obtain ⟨-, -, -, hgen⟩ := Goldilocks.Store.accepted_tree _ _ _ _ hreach
  refine ⟨hBk, ?_⟩
  have hsl := frame_block_slot_le_clock hv (y := w) hk ⟨hF, .refl⟩
  have h0 := (Family.key_time_queuedHeads (R hΔ d) hv w hk).2.1
  have h2 : (1 : Time) ≤ Δ := hΔ
  have h2 : (1 : Time) ≤ Δ := hΔ
  have h1 : (Family.params (Reads.atCut (R hΔ d) w k)).slot
      (Reads.atCut (R hΔ d) w k).time ≤ 1 := by
    refine (ProtocolBlocks.slot_mono _ h0 (Int.le_sub_one_of_lt ht)).trans
      (ProtocolBlocks.slot_of_mem _ 1 ?_ ?_).le
    · change 4 * Δ * ((1 : Nat) : Int) ≤ 8 * Δ - 1; push_cast; linarith
    · change 8 * Δ - 1 < 4 * Δ * ((2 : Nat) : Int); push_cast; linarith
  change (Reads.atCut (R hΔ d) w k).node.fg.Anc (Reads.atCut (R hΔ d) w k).node.fg.F B
  rcases Nat.lt_or_ge (Reads.atCut (R hΔ d) w k).node.fg.F.slot 1 with hs | hs
  · rcases AC.slot_lt_of_store_anc hbound (hgen _ hF) with h | h
    · rw [← h]; exact hgen B hBk
    · omega
  · rw [(slot_one hd hB hBs hk hF (le_antisymm (hsl.trans h1) hs)).1]
    exact .refl

theorem lookup_isSome {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : (a, b) ∈ l) : (l.lookup a).isSome := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.lookup_cons]
    split
    · rfl
    · rename_i hx
      rcases List.mem_cons.1 h with rfl | h
      · simp at hx
      · exact ih h

open Classical in
/-- **A quiet builder that may release a block has released.** -/
theorem must_release {ep : EpbsParams} {p : Public} {L : Family.Local ep p}
    (hq : Family.QuietRelease L) {B : Beacon p.n} {t : Time} {s : Nat}
    (hs : (Family.params L).slot L.time = s) (hB : (B, t) ∈ L.node.ac.blocks) (hBs : B.slot = s)
    (hpar : B.parent.isSome) (hb : B.acPayload.bid.builder = L.key) (hp : B.proposer ≠ L.key)
    (ho : (L.offered.lookup B.acPayload.bid).isSome) (he : ep.eager L.key.val = false)
    (ht : L.time ≤ (Family.params L).ts s + p.ΔAC + min p.ΔAC (ep.builderDelay : Time))
    (hc : releaseCount (Family.params L).committeeSize ≤
      (((L.node.ac.headView (Goldilocks.Node.frame L.node) s ⊤).support.filter
        (fun v => v.target.root = B.root)).image Ballot.signer).card) :
    ∃ b ∈ L.released, b.slot = s := by
  by_contra hno
  rw [Family.quietRelease_iff] at hq
  unfold Family.release at hq
  dsimp only at hq
  rw [hs] at hq
  have hany : L.released.any (·.slot == s) = false := by
    rw [List.any_eq_false]
    exact fun b hb h => hno ⟨b, hb, eq_of_beq h⟩
  rw [hany, ite_eq_right Bool.false_ne_true] at hq
  split at hq
  · rename_i hf
    refine List.find?_eq_none.1 hf B (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hB, rfl⟩, ?_⟩) ?_
    · rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨beq_iff_eq.2 hb, beq_iff_eq.2 hBs⟩, hpar⟩
    · refine decide_eq_true ?_
      rw [ite_eq_right hp]
      refine ⟨ho, ?_⟩
      rw [ite_eq_right (by rw [he]; exact Bool.false_ne_true)]
      exact ⟨ht, by convert hc⟩
  · have := congrArg List.length hq
    simp at this

/-- The facts on slot 1 that the timing uses: the block, and that every HEAD vote is for it. -/
structure SlotOne (hΔ : 0 < Δ) (d : Time) (i : Nat) (B : Beacon 4) : Prop where
  proposal : HonestProposal (R hΔ d) i B
  proposer : B.proposer = 0
  slot : B.slot = 1
  parent : B.parent.isSome
  votes : ∀ a k, EmittedAt (R hΔ d) a k → a.slot = 1 → a.target = ⟨B.root, .pending⟩

theorem slotOne (hd : 0 ≤ d) (hdΔ : d < Δ) (h1 : 1 < Δ) : ∃ i B, SlotOne hΔ d i B := by
  obtain ⟨i, B, hB, hp, hs⟩ := proposes (hΔ := hΔ) hd Nat.one_pos (by decide)
  obtain ⟨j, C, hC, -, hCs⟩ := proposes (hΔ := hΔ) hd Nat.two_pos (by decide)
  have hpar : B.parent.isSome := by
    obtain ⟨⟨-, o, -, it, -, -, he⟩, -⟩ := hB
    rw [he]; rfl
  exact ⟨i, B, hB, hp, hs, hpar, (chain hd hdΔ h1 hB hs hC hCs).1⟩

variable {i : Nat} {B : Beacon 4}

/-- **Another validator than the proposer holds the block at the earliest `d` after the slot
starts.** -/
theorem SlotOne.held_late (h : SlotOne hΔ d i B) (hd : 0 ≤ d) {w : Fin 4} (hw : w ≠ 0) {k : Nat}
    {T : Time} (hT : ∀ k' < k, ∀ o t, (run hΔ d).events[k']? = some (.deliver w o t) → t ≤ T)
    (hk : k ≤ (run hΔ d).events.length)
    (hB : B ∈ (Reads.atCut (R hΔ d) w k).node.fg.tree) : 4 * Δ + d ≤ T := by
  have hv : (epbsSystem (par Δ) (Fin 4)).Valid (R hΔ d) := valid hd
  obtain ⟨t, ht⟩ := (blockCorrespondence_iff.1 (blockCorrespondence_atCut (R hΔ d) w k)).1 B hB
  have he := (store_honest_erased hv (v := w) ⟨hk, honest _ _⟩ hB).2
  replace ht : (B, t) ∈ (Reads.atCut (R hΔ d) w k).node.ac.blocks :=
    (congrArg (fun X : Beacon 4 => (X, t)) he) ▸ ht
  obtain ⟨-, -, -, hbl⟩ := (Family.seenFrom_iff _ _ _).1 (Family.seenFrom_atCut (R hΔ d) w k)
  obtain ⟨o, ho, it, hm, ha, -⟩ := hbl _ ht (Or.inl h.parent)
  rw [h.proposer, h.slot] at ha
  have hs : (run hΔ d).signerOf o = some 0 := by
    obtain ⟨a', m, cs⟩ := o
    change a' = _ at ha
    subst ha
    change some ((run hΔ d).key _) = _
    rw [run_key]; rfl
  obtain ⟨t', ht', k', hk', hok⟩ := seen_other hd hT (view_of_seen ho) hs hw.symm
  obtain ⟨-, h2, -⟩ := released_proposer_item_tick_at (r := R hΔ d) hk' hok hm ha
  have h3 : t' = 4 * Δ := h2.trans (by change 4 * Δ * ((1 : Nat) : Time) = _; push_cast; ring)
  rwa [h3] at ht'

/-- **A voter of slot 1 holds the block after its vote**, and a vote of another validator than the
proposer comes `d` after the slot starts. -/
theorem SlotOne.voter (h : SlotOne hΔ d i B) (hd : 0 ≤ d)
    {a : HeadVote 4} {j : Nat} (ha : EmittedAt (R hΔ d) a j) (hs : a.slot = 1) :
    B ∈ (Reads.atCut (R hΔ d) a.signer (j + 1)).node.fg.tree ∧ j < (run hΔ d).events.length ∧
      evtTime (R hΔ d) j ≤ 5 * Δ ∧ (a.signer ≠ 0 → 4 * Δ + d ≤ evtTime (R hΔ d) j) := by
  have hv : (epbsSystem (par Δ) (Fin 4)).Valid (R hΔ d) := valid hd
  have hj := emittedAt_lt_length hv ha
  have htgt := h.votes a j ha hs
  obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.1 ha
  have hkey : (R hΔ d).2.key a.signer = a.signer := by
    change (run hΔ d).key _ = _; rw [run_key]; rfl
  rw [hkey] at hq
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
  obtain ⟨-, -, -, hhi⟩ := head_cast_sends hv hq hqa
  have hTH := store_honest_erased hv (v := a.signer) ⟨hj, honest _ _⟩ hT
  have hTB : T = B := honestBlocks_root_inj (cleanRun hd) (hTH.2 ▸ hTH.1)
    (honestProposal_mem_honestBlocks hv clean h.proposal (by rw [h.slot]; exact Nat.one_pos))
    (hTr.trans (congrArg Node.root htgt))
  rw [hTB] at hT
  refine ⟨hT, hj, hhi.trans ?_, fun h0 => ?_⟩
  · rw [hs]; change 4 * Δ * ((1 : Nat) : Time) + Δ ≤ _; push_cast; linarith
  · exact h.held_late hd h0 (fun k hk o t he => deliver_le hd (Nat.succ_le_of_lt hj) k hk _ o t he)
      hj hT

/-- **At the end of its waiting time the builder has released an envelope for slot 1.** -/
theorem SlotOne.released (h : SlotOne hΔ d i B) (hd : 0 ≤ d) (hdΔ : d < Δ) (h1 : 1 < Δ) :
    ∃ j P, evtTime (R hΔ d) j ≤ 6 * Δ ∧
      (run hΔ d).SendsAt B.acPayload.bid.builder j (evtTime (R hΔ d) j) ∧ P.slot = 1 ∧
      (.mk (.signed B.acPayload.bid.builder .builder) (.data (.ac (.envelope P))) [] :
        Wire.Object 4) ∈ (run hΔ d).releasesAt j ∧
      EnvOK (Reads.atCut (R hΔ d) B.acPayload.bid.builder (j + 1)) P := by
  classical
  have hv : (epbsSystem (par Δ) (Fin 4)).Valid (R hΔ d) := valid hd
  obtain ⟨hu0, hbs, hoff⟩ := external hd hdΔ h1 h.proposal h.proposer h.slot
  obtain ⟨jo, hjo, hoff⟩ := offered hd hoff hu0
  generalize hu : B.acPayload.bid.builder = u at *
  obtain ⟨hgood, hsent, hgrows, hrel⟩ :=
    throughout (r := R hΔ d) hv roles (fun k v t => no_restart hd k v t) u
  have hread : ReadyRead (par Δ) (R hΔ d) u (6 * Δ) := readyRead (by linarith) (by linarith) u
  have hut : updateTime (R hΔ d) 0 = 6 * Δ := by
    change 4 * Δ * ((0 : Nat) : Time) + 6 * Δ = _; push_cast; ring
  obtain ⟨g, hg, hjoin⟩ : ∃ g, (run hΔ d).events[g]? = some (.tick u (updateTime (R hΔ d) 0)) ∧
      AC.joined (Family.params (Reads.atCut (R hΔ d) u g))
        (eraseState (Reads.atCut (R hΔ d) u g).node.ac) (updateTime (R hΔ d) 0) :=
    update_tick hv hread hut.le (by rw [hut]; change 6 * Δ ≤ 6 * Δ + 4 * Δ; linarith)
  have hgl := (List.getElem?_eq_some_iff.1 hg).1
  have htg : evtTime (R hΔ d) g = 6 * Δ := (evt hg).trans hut
  have htime : (Reads.atCut (R hΔ d) u (g + 1)).time = 6 * Δ :=
    (Family.atCut_time_of_sends hv (Or.inl hg)).trans hut
  -- the block is held
  have hBg : B ∈ (Reads.atCut (R hΔ d) u (g + 1)).node.fg.tree := by
    obtain ⟨a, j, ha, has, hs⟩ := casts (hΔ := hΔ) hd u
    obtain ⟨hB, hjl, hj5, -⟩ := h.voter hd ha hs
    rw [has] at hB
    have hjg : j < g := lt_of_evt hd hjl (by rw [htg]; linarith)
    exact held_atCut_mono u (by omega) hB
  have hframe := in_frame hd h.proposal h.slot hBg hgl (by rw [htime]; linarith)
  obtain ⟨tB, htB⟩ := (blockCorrespondence_iff.1
    (blockCorrespondence_atCut (R hΔ d) u (g + 1))).1 B hBg
  have he := (store_honest_erased hv (v := u) ⟨hgl, honest _ _⟩ hBg).2
  replace htB : (B, tB) ∈ (Reads.atCut (R hΔ d) u (g + 1)).node.ac.blocks :=
    (congrArg (fun X : Beacon 4 => (X, tB)) he) ▸ htB
  -- so are the four votes
  have svc : ACService (R hΔ d) 0 (R hΔ d).2.horizon := service hd hdΔ h1
  have hvotes : ∀ v : Fin 4, ∃ a t, (a, t) ∈ (Reads.atCut (R hΔ d) u (g + 1)).node.ac.heads ∧
      a.signer = v ∧ a.slot = 1 ∧ a.target = ⟨B.root, .pending⟩ := by
    intro v
    obtain ⟨a, j, ha, has, hs⟩ := casts (hΔ := hΔ) hd v
    obtain ⟨t, -, ht⟩ := next_head_pooled (cleanRun hd) svc (γ := 0) (m := 0) (u := 6 * Δ)
      (by change 0 ≤ 4 * Δ * ((0 : Nat) : Time) + 5 * Δ; push_cast; linarith) hg hread hut.le
      (by rw [hut]; change 6 * Δ ≤ 6 * Δ + 4 * Δ; linarith) hjoin ha hs (honest _ _)
    exact ⟨a, t, (hgrows g (g + 1) (Nat.le_succ g)).heads ht, has, hs, h.votes a j ha hs⟩
  have hslot : (Family.params (Reads.atCut (R hΔ d) u (g + 1))).slot
      (Reads.atCut (R hΔ d) u (g + 1)).time = 1 := by
    rw [htime]
    refine ProtocolBlocks.slot_of_mem _ 1 ?_ ?_
    · change 4 * Δ * ((1 : Nat) : Int) ≤ 6 * Δ; push_cast; linarith
    · change 6 * Δ < 4 * Δ * ((2 : Nat) : Int); push_cast; linarith
  obtain ⟨b, hb, hbs'⟩ := must_release
    (Family.cutOK_iff.1 (Family.cutOK_atCut (R hΔ d) hv u (g + 1))).2.1 hslot htB h.slot
    h.parent (hu.trans (own_key u _).symm)
    (by rw [own_key, h.proposer]; exact hu0.symm) (by
      have hig : i < g := lt_of_evt hd (List.getElem?_eq_some_iff.1 h.proposal.1.1).1 (by
        rw [htg, proposed_time h.proposal.1, h.slot]
        change 4 * Δ * ((1 : Nat) : Time) < _; push_cast; linarith)
      exact lookup_isSome ((hgrows (jo + 1) (g + 1) (by omega)).offered hoff)) rfl
    (by
      rw [htime]
      change 6 * Δ ≤ 4 * Δ * ((1 : Nat) : Time) + Δ + min Δ ((Δ.toNat : Nat) : Time)
      rw [Int.toNat_of_nonneg hΔ.le, min_self]; push_cast; linarith)
    (by
      have hall : (((Reads.atCut (R hΔ d) u (g + 1)).node.ac.headView
          (Goldilocks.Node.frame (Reads.atCut (R hΔ d) u (g + 1)).node) 1 ⊤).support.filter
            (fun v => v.target.root = B.root)).image Ballot.signer = Finset.univ := by
        refine Finset.eq_univ_of_forall fun v => ?_
        obtain ⟨a, t, ha, has, hs, htgt⟩ := hvotes v
        refine Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨?_, by rw [htgt]⟩, has⟩
        refine support_top (c := max t tB + 1) (honest_votes_in_early_view hs
          ⟨t, Int.lt_add_one_of_le (le_max_left _ _), ha⟩
          ⟨B, hframe, by rw [htgt], by rw [h.slot, hs], fun _ => by rw [htgt]⟩
          ⟨B, tB, htB, by rw [htgt], Int.lt_add_one_of_le (le_max_right _ _)⟩
          (fun hf => by rw [htgt] at hf; cases hf))
      erw [hall]
      change releaseCount (min (Fintype.card (Fin 4)) 4) ≤ (Finset.univ : Finset (Fin 4)).card
      decide)
  obtain ⟨j, hj, t, hs, o, ho, P, hm, hP, hcar⟩ := hrel (g + 1) b hb
  obtain ⟨-, hauth, hok⟩ := (hsent j t hs o ho).1 P hm
  obtain ⟨e, he', -, het⟩ := hs.exists_event
  have htj : evtTime (R hΔ d) j = t := (evt he').trans het
  refine ⟨j, P, (evtTime_mono hv (Nat.le_of_lt_succ hj) hgl).trans htg.le, htj ▸ hs,
    hP.trans hbs', ?_, hok⟩
  rw [own_key] at hauth
  obtain ⟨a, m, cs⟩ := o
  cases hauth
  cases hm
  cases hcar
  exact ho

/-- **An envelope for the block binds it, and it leaves the builder only `2d` after the slot
starts**: the builder needs the vote of a validator that is neither the proposer nor itself, and
that vote waits for the block. -/
theorem SlotOne.envelope_late (h : SlotOne hΔ d i B) (hd : 0 ≤ d) (hdΔ : d < Δ) (h1 : 1 < Δ)
    {y : Fin 4} {j : Nat} {P : Envelope 4} (hj : j < (run hΔ d).events.length)
    (hP : EnvOK (Reads.atCut (R hΔ d) y (j + 1)) P) (hroot : P.root = B.root) :
    P.Binds B id ∧ y = B.acPayload.bid.builder ∧ 4 * Δ + 2 * d ≤ evtTime (R hΔ d) j := by
  have hv : (epbsSystem (par Δ) (Fin 4)).Valid (R hΔ d) := valid hd
  obtain ⟨hu0, hbs, -⟩ := external hd hdΔ h1 h.proposal h.proposer h.slot
  obtain ⟨hsig, B', t, hB', hsl, hr, hbu, hc⟩ := hP
  obtain ⟨D, hD, hDe⟩ := (blockCorrespondence_iff.1
    (blockCorrespondence_atCut (R hΔ d) y (j + 1))).2.1 B' t hB'
  have hDH := store_honest_erased hv (v := y) ⟨hj, honest _ _⟩ hD
  have hBB : B' = B := honestBlocks_root_inj (cleanRun hd) (hDe ▸ hDH.1)
    (honestProposal_mem_honestBlocks hv clean h.proposal (by rw [h.slot]; exact Nat.one_pos))
    (hr.trans hroot)
  subst hBB
  rw [own_key] at hsig hbu hc
  obtain ⟨hoff, hcount⟩ := hc (by rw [h.proposer, ← hbu]; exact hu0.symm) rfl
  have hdig := ((throughout (r := R hΔ d) hv roles (fun k v t => no_restart hd k v t)
    y).1 (j + 1)).digests _ hoff
  refine ⟨⟨hsig.trans hbu.symm, hsl.symm, hroot, hdig⟩, hbu.symm, ?_⟩
  -- a voter other than the proposer and the builder
  obtain ⟨v, hv', hvn⟩ : ∃ v ∈ voters (Reads.atCut (R hΔ d) y (j + 1)).node.ac P.slot P.root,
      v ∉ ({0, y} : Finset (Fin 4)) := by
    refine Finset.exists_mem_notMem_of_card_lt_card ((Finset.card_le_two).trans_lt ?_)
    exact lt_of_lt_of_le (by decide : 2 < releaseCount (min (Fintype.card (Fin 4)) 4)) hcount
  simp only [voters, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hv'
  obtain ⟨⟨a, w⟩, ⟨ha, has, -⟩, rfl⟩ := hv'
  have hv0 : a.signer ≠ (0 : Fin 4) := fun e => hvn (by rw [e]; exact Finset.mem_insert_self _ _)
  have hvy : a.signer ≠ y := fun e =>
    hvn (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨j', hj', hle⟩ := pooled_vote hd
    (fun k hk o t he => deliver_le hd (Nat.succ_le_of_lt hj) k hk _ o t he) ha hvy
  have := (h.voter hd hj' (has.trans (hsl.symm.trans h.slot))).2.2.2 hv0
  change evtTime (R hΔ d) j' + d ≤ evtTime (R hΔ d) j at hle
  linarith

/-- **The proposer holds no envelope for the block before `4Δ + 3d`.** -/
theorem SlotOne.hold_late (h : SlotOne hΔ d i B) (hd : 0 ≤ d) (hdΔ : d < Δ) (h1 : 1 < Δ)
    {k : Nat} {T : Time}
    (hT : ∀ k' < k, ∀ o t, (run hΔ d).events[k']? = some (.deliver 0 o t) → t ≤ T)
    {P : Envelope 4} (hP : (Reads.atCut (R hΔ d) 0 k).node.ac.holds P)
    (hroot : P.root = B.root) : 4 * Δ + 3 * d ≤ T := by
  have hv : (epbsSystem (par Δ) (Fin 4)).Valid (R hΔ d) := valid hd
  obtain ⟨hu0, -, -⟩ := external hd hdΔ h1 h.proposal h.proposer h.slot
  obtain ⟨-, -, henv, -⟩ := (Family.seenFrom_iff _ _ _).1 (Family.seenFrom_atCut (R hΔ d) 0 k)
  obtain ⟨o, ho, hm, ha⟩ := henv P hP
  replace ha : o.auth = .signed P.signer .builder := ha
  have hs : (run hΔ d).signerOf o = some P.signer := by
    obtain ⟨a', m, cs⟩ := o
    change a' = _ at ha
    subst ha
    change some ((run hΔ d).key _) = _
    rw [run_key]; rfl
  have late : ∀ y j t, (run hΔ d).SendsAt y j t → o ∈ (run hΔ d).releasesAt j →
      y = B.acPayload.bid.builder ∧ 4 * Δ + 2 * d ≤ t := by
    intro y j t hse hor
    obtain ⟨e, he, -, het⟩ := hse.exists_event
    have hok := ((throughout (r := R hΔ d) hv roles (fun k v t => no_restart hd k v t)
      y).2.1 j t hse o hor).1 P hm
    obtain ⟨-, hy, hle⟩ := h.envelope_late hd hdΔ h1 (List.getElem?_eq_some_iff.1 he).1 hok.2.2
      hroot
    exact ⟨hy, hle.trans ((evt he).trans het).le⟩
  by_cases h0 : P.signer = 0
  · obtain ⟨j, t, hse, hor⟩ : ∃ j t, (run hΔ d).SendsAt 0 j t ∧ o ∈ (run hΔ d).releasesAt j := by
      have hkey : (run hΔ d).key P.signer = 0 := by rw [run_key, h0]; rfl
      rcases (FGProjection.RunCuts.src_iff (run hΔ d)).1 ((FGProjection.Calls.held_iff.mp
        (FGProjection.RunCuts.held_stateBefore (run hΔ d) k 0)).1 _ ho).self with
        ⟨j, -, O, τ, he, hpart⟩ | ⟨j, -, τ, hsend, hrel⟩
      · obtain ⟨k', -, t, h1, h2⟩ := FGProjection.RunCuts.signed_part_released (run hΔ d)
          (valid hd) (Or.inr he) hpart ha (honest _ _)
        exact ⟨k', t, hkey ▸ h1, h2⟩
      · exact ⟨j, τ, hsend, hrel⟩
    exact absurd (late 0 j t hse hor).1.symm hu0
  · obtain ⟨t, ht, j, hse, hor⟩ := seen_other hd hT (view_of_seen ho) hs h0
    have := (late _ j t hse hor).2
    linarith

end Consensus.EpbsGoldilocks.LostPayload
end
