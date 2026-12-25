module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.HonestBallots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net

/-! # The read facts of an optimistic beacon read

At the reads `u ∈ [t, t + 2Δ)` of slot `s` (`t = 4ΔAC·s`), for a reader ready at `t + 2Δ` and
awake over the window:

* `honestBlocks_rootInj`: roots are injective on the honest blocks (no excuse).
* `readAt_honest`: the reader is honest at the cut of every time up to `t + 2Δ`.
* `readAt_honestRead`, `readAt_slot`, `readAt_store_slot`: the read is honest, the reader's clock
  is in slot `s` (it ticks at `t`), and its store holds no block of a later slot.
* `window_arrivals`: under `PromptHeads` for `⟨b, PENDING⟩`, the prompt vote of each seat honest at
  `t + 2Δ` arrives in the reader's full view in the window, and names `b`'s root (its view root
  has no later slot than the vote, and descends from `b` in the honest tree). -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Roots are injective on the honest blocks** of an excuse-free run. -/
theorem honestBlocks_rootInj (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) :
    Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
  (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held

/-- The cut ending time `τ` is not later than `max τ 0`. -/
private theorem cutTime_endCut_le_max (τ : Time) :
    r.2.cutTime (((epbsSystem ep V).trace r).endCut τ) ≤ max τ 0 := by
  by_cases h : ((epbsSystem ep V).trace r).endCut τ = 0
  · rw [h]; exact le_max_right _ _
  · exact (Nat.findGreatest_of_ne_zero rfl h).trans (le_max_left _ _)

/-- Events before the cut that ends time `u` are at most `u`. -/
theorem evtTime_le_of_lt_endCut' (hv : (epbsSystem ep V).Valid r) {u : Time} {j : Nat}
    (h : j < ((epbsSystem ep V).trace r).endCut u) : evtTime r j ≤ u := by
  have hk : ((epbsSystem ep V).trace r).endCut u ≤ r.2.events.length := Nat.findGreatest_le _
  have hne : ((epbsSystem ep V).trace r).endCut u ≠ 0 := by omega
  have hle : r.2.cutTime (((epbsSystem ep V).trace r).endCut u) ≤ u :=
    Nat.findGreatest_of_ne_zero rfl hne
  obtain ⟨k, hk'⟩ : ∃ k, ((epbsSystem ep V).trace r).endCut u = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [hk'] at h hk hle
  exact (evtTime_mono hv (Nat.le_of_lt_succ h) (by omega)).trans hle

/-- **A reader ready at `t₁` is honest at the cut of every time up to `t₁`.** -/
theorem readAt_honest {v : V} {t₁ : Time} (hRR : ReadyRead ep r v t₁) {τ : Time} (hτ : τ ≤ t₁) :
    r.2.point.HonestAt v (r.2.cutTime (((epbsSystem ep V).trace r).endCut τ)) :=
  fun hf => hRR.2.2.1 (r.2.point.faultyAt_mono
    ((cutTime_endCut_le_max τ).trans (max_le hτ hRR.1)) hf)

/-- One event keeps the node's clock in `[lo, hi]` when the event's time is there; a tick or
restart sets the clock, a delivery's receive duty too, after a processing that keeps it. -/
theorem time_succ {v : V} {i : Nat} {lo hi : Time}
    (hT : ∀ e, r.2.events[i]? = some e → e.node = v → lo ≤ e.time ∧ e.time ≤ hi)
    (hQ : (lo ≤ (Reads.atCut r v i).time ∧ (Reads.atCut r v i).time ≤ hi) ∨
      ∃ t, r.2.events[i]? = some (.tick v t)) :
    lo ≤ (Reads.atCut r v (i + 1)).time ∧ (Reads.atCut r v (i + 1)).time ≤ hi := by
  have hind (ht : lo ≤ evtTime r i ∧ evtTime r i ≤ hi) :=
    LogDutyInv.eventInd (ρ := r.2) (y := v) (nd₀ := r.2.stateBefore i v) (Ok := AnyObj)
      (D := DutyAt (evtTime r i)) (I := fun L _ => lo ≤ L.time ∧ L.time ≤ hi)
      { pending := fun _ _ _ => trivial
        inbox := fun _ _ _ _ _ => trivial
        step := fun s h => by cases s <;> exact h
        own := fun s _ h => by cases s <;> exact h
        start := fun t hd _ => by rw [hd t (.inr rfl)]; exact ht
        drain := fun h => h }
      ((CallLog.digestsOk_iff _ _).mpr fun _ _ _ => trivial)
  have tick {t} (he : r.2.events[i]? = some (.tick v t)) :
      let L := (CallLog.tickLog r.2 (r.2.stateBefore i v) v t).1.1.st
      lo ≤ L.time ∧ L.time ≤ hi := by
    obtain rfl : evtTime r i = t := evtTime_of_getElem he
    have ht := hT _ he rfl
    by_cases hw : r.1.awake v (evtTime r i) = true
    · exact (hind ht).tick hw (fun _ hd => duties_at (.inl hd)) ht
    · rw [CallLog.tickLog_of_asleep hw]
      exact ht
  rcases hQ with hQ | ⟨t, he⟩
  · refine CallLog.next_cut_cases (I := fun L _ => lo ≤ L.time ∧ L.time ≤ hi) hQ (fun _ => tick)
      (fun o t he => ?_) fun t he => hT _ he rfl
    obtain rfl : evtTime r i = t := evtTime_of_getElem he
    refine (hind (hT _ he rfl)).deliver (fun _ hd => duties_at (.inr hd)) ?_
    have h : (Family.process (Reads.atCut r v i) o (Model.digests r.2.hash o)).time =
        (Reads.atCut r v i).time := (time_inv _).process rfl fun _ _ => trivial
    exact h.symm ▸ hQ
  · unfold Reads.atCut
    rw [r.2.stateBefore_succ he, Run.step, Function.update_self, ← CallLog.tickLog_state]
    exact tick he

/-- **The reader's clock at a read of the window is in `[t, u]`**: it ticks at `t` (honest and
awake), and every later event before the read is in `[t, u]`. -/
private theorem readAt_time (hv : (epbsSystem ep V).Valid r) {v : V} {t₁ t u : Time}
    (hRR : ReadyRead ep r v t₁) (ht0 : 0 ≤ t) (hawake : r.1.awake v t = true)
    (hu₀ : t ≤ u) (hu₁ : u ≤ t₁) :
    t ≤ (localAt ep r v u).time ∧ (localAt ep r v u).time ≤ u := by
  have hhon : v ∉ r.2.faultyAt t := fun hf => hRR.2.2.1 (r.2.point.faultyAt_mono
    (hu₀.trans hu₁) hf)
  obtain ⟨kt, hkt⟩ := List.mem_iff_getElem?.mp
    (hv.tick_total v t ht0 ((hu₀.trans hu₁).trans hRR.2.1) hhon hawake)
  have hktl : kt < r.2.events.length := (List.getElem?_eq_some_iff.mp hkt).1
  have hkte : evtTime r kt = t := evtTime_of_getElem hkt
  have hkk : kt < ((epbsSystem ep V).trace r).endCut u := event_lt_endCut hktl (hkte ▸ hu₀)
  have hbase : t ≤ (Reads.atCut r v (kt + 1)).time ∧ (Reads.atCut r v (kt + 1)).time ≤ u :=
    time_succ (fun e he _ => by
      rw [hkt] at he; cases he; exact ⟨le_rfl, hu₀⟩) (Or.inr ⟨t, hkt⟩)
  have key : ∀ i, kt + 1 ≤ i → i ≤ ((epbsSystem ep V).trace r).endCut u →
      t ≤ (Reads.atCut r v i).time ∧ (Reads.atCut r v i).time ≤ u := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => hbase
    | succ j hj ih =>
      intro hju
      refine time_succ (fun e he _ => ?_) (Or.inl (ih (by omega)))
      have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
      rw [← evtTime_of_getElem he]
      exact ⟨hkte ▸ evtTime_mono hv (by omega) hjl,
        evtTime_le_of_lt_endCut' hv (by omega)⟩
  exact key _ (Nat.succ_le_of_lt hkk) le_rfl

/-- **A read of the window is honest.** -/
theorem readAt_honestRead {v : V} {s : Nat}
    (hRR : ReadyRead ep r v (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))
    (hAJ : Batch.AwakeJoined ep r v (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))
    {u : Time} (hu₀ : 4 * r.1.ΔAC * s ≤ u) (hu₁ : u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    HonestRead r v u := by
  have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * s :=
    mul_nonneg (mul_nonneg (by decide) r.1.ΔAC_pos.le) (by positivity)
  refine ⟨h0.trans hu₀, hu₁.le.trans hRR.2.1,
    fun hf => hRR.2.2.1 (r.2.point.faultyAt_mono hu₁.le hf), fun d hd₀ hd₁ => ?_⟩
  obtain rfl : d = u := le_antisymm hd₁ hd₀
  exact (hAJ d hu₀ hu₁.le).1

/-- **At a read of the window, the reader's clock is in slot `s`.** -/
theorem readAt_slot (hv : (epbsSystem ep V).Valid r) {v : V} {s : Nat}
    (hRR : ReadyRead ep r v (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))
    (hAJ : Batch.AwakeJoined ep r v (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))
    {u : Time} (hu₀ : 4 * r.1.ΔAC * s ≤ u) (hu₁ : u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    (Family.params (localAt ep r v u)).slot (localAt ep r v u).time = s := by
  have hΔ := r.1.ΔAC_pos
  have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * s :=
    mul_nonneg (mul_nonneg (by decide) hΔ.le) (by positivity)
  obtain ⟨hlo, hhi⟩ := readAt_time hv hRR h0 (hAJ _ le_rfl (by linarith)).1 hu₀ hu₁.le
  refine Consensus.ProtocolBlocks.slot_of_mem _ s hlo ?_
  change (localAt ep r v u).time < 4 * r.1.ΔAC * ((s + 1 : Nat) : Int)
  push_cast
  linarith

/-- **At a read of the window, the reader's store holds no block of a later slot than `s`.** -/
theorem readAt_store_slot (hv : (epbsSystem ep V).Valid r) {v : V} {s : Nat} {u : Time}
    (hu₁ : u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    ∀ Y ∈ (localAt ep r v u).node.fg.tree, Y.slot ≤ s := by
  have hΔ := r.1.ΔAC_pos
  have hb := Family.lockSlot_atCut r hv v
    (i := ((epbsSystem ep V).trace r).endCut u) (Nat.findGreatest_le _) s fun j hj e he _ _ => by
    have := evtTime_le_of_lt_endCut' (u := u) hv hj
    rw [evtTime_of_getElem he] at this
    push_cast
    linarith
  exact (AC.lockSlot_iff.mp hb).1

/-- **The prompt votes arrive in the window and name `b`'s root.** Under `PromptHeads` for
`⟨b, PENDING⟩`, the prompt vote of each seat of `Hn` (honest at `t + 2Δ`) is in the full view of a
reader ready at `t + 2Δ` at some time of `[t, t + 2Δ)`, and targets `b`'s root. -/
theorem window_arrivals (hv : (epbsSystem ep V).Valid r)
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    {b : Beacon (Fintype.card V)} (hb : b ∈ HonestBlocks r)
    (hPH : PromptHeads ep r b.slot ⟨b.root, .pending⟩)
    {v : V} (hRR : ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
    (Hn : Finset (Fin (Fintype.card V))) (hHs : Hn ⊆ r.2.sel (.c1 b.slot))
    (hHn : ∀ k ∈ Hn, r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC)) :
    ∀ k ∈ Hn, ∃ a : HeadVote (Fintype.card V), a.signer = k ∧ a.target.root = b.root ∧
      ∃ z, 4 * r.1.ΔAC * b.slot ≤ z ∧ z < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ∧
        a ∈ ((localAt ep r v z).node.ac.headView
          (Goldilocks.Node.frame (localAt ep r v z).node) b.slot ⊤).support := by
  classical
  intro k hk
  have hΔ := r.1.ΔAC_pos
  obtain ⟨i, u', o, a, -, hu', hsend, -, -, -, hka, has, q, hq, -, -, -, hext, harr⟩ :=
    hPH k (hHs hk) (hHn k hk)
  obtain ⟨z, hz₀, hz₁, hsup⟩ := harr rfl v hRR
  refine ⟨a, hka, ?_, z, hz₀, hz₁, hsup⟩
  -- the view's root of the vote
  obtain ⟨⟨B, ⟨hB, -⟩, hBr, hBs, -⟩, -⟩ :=
    AC.headStamp_lt_iff.mp (mem_headView_top_support.mp hsup).2
  have hBH : B ∈ HonestBlocks r :=
    store_subset_honestBlocks hv (Nat.findGreatest_le _) (readAt_honest hRR hz₁.le) hB
  -- the prompt vote descends from `b` in the honest tree
  obtain ⟨htime, hi⟩ := sendsAt_time hsend
  change r.2.cutTime (i + 1) = u' at htime
  have hvi : r.2.point.HonestAt (r.2.key k) (r.2.cutTime (i + 1)) :=
    fun hf => hHn k hk (r.2.point.faultyAt_mono (by rw [htime]; linarith) hf)
  obtain ⟨B', -, hE⟩ := runExtends_of_tally hv hi hvi hq hext
  exact root_eq_of_extends_slot (Φ := ⟨HonestBlocks r, B', ∅⟩) hinj hb hE hBH hBr
    (hBs.trans has.le)

end Consensus.EpbsGoldilocks

end
