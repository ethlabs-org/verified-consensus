module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Regime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotFullCoverProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The reads of a run that hands over

A ready read after the update of the opening's slot is a read from the opening on (`ReadFrom`):

* the reader took the update of a slot from the opening's on, so its read covers the opening
  (`start_le_read_of_window`), also if it slept before and is ready again;
* its record is a confirmation of the opening's slot or a later one: a confirmation of an earlier
  slot names no block at or above the opening (`slot_le_of_confirmed_above`).

So the ledgers that ready readers see from the heal point through the horizon agree and only extend
(`handover_readySafe`), before and after the hand-over. -/

public section

namespace Consensus.EpbsGoldilocks

open Model Goldilocks FGProjection.RunCuts Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

section Reads

variable {r : (epbsSystem ep V).Run}

/-- **A confirmation at or above an honest block is of the block's slot or a later one**, if the slot
before the block's has a sleepy committee and a synchronous network. An optimistic selection, and a
regular one of an older slot, are made before the block's slot starts, when no store holds the block.
A regular selection of the slot before the block's is below an honest vote of that slot, whose
target is no newer than the vote. -/
theorem slot_le_of_confirmed_above (clean : CleanRun r) {g : Time}
    (svc : ACService r g r.2.horizon) {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    (hg : g + 4 * r.1.ΔAC ≤ slotStart r B.slot)
    (committee : CommitteeSleepyFrom r (slotStart r B.slot - 4 * r.1.ΔAC))
    {y : V} {j p m : Nat} {x : Node} (hy : r.2.point.HonestAt y (evtTime r j))
    (hx : SlottedConfirmation r y j p m x) (hBx : RunExtends r ⟨B.root, .pending⟩ x) :
    B.slot ≤ m := by
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    honestBlocks_root_inj clean
  by_contra! hm
  -- a block at or above `B` is of `B`'s slot or a later one
  have above {T : Beacon (Fintype.card V)} (hT : T ∈ HonestBlocks r) {z : Node}
      (hTz : T.root = z.root) (h : RunExtends r ⟨B.root, .pending⟩ z) : B.slot ≤ T.slot := by
    obtain ⟨C, -, hext⟩ := h
    obtain ⟨D, hD, hDr, hBD⟩ := slot_le_of_extends (Φ := ⟨HonestBlocks r, C, ∅⟩) hinj hext hB rfl
    obtain rfl : D = T := hinj hD hT (hDr.trans hTz.symm)
    exact hBD
  have hjl := hx.event_lt_length
  have hcut : HonestCut r y (j + 1) := ⟨hjl, hy⟩
  have hs : slotStart r (m + 1) ≤ slotStart r B.slot := slotStart_le (Nat.succ_le_of_lt hm)
  change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) ≤ 4 * r.1.ΔAC * B.slot at hs
  -- the selection is made after the start of `B`'s slot
  have hlate : 4 * r.1.ΔAC * (B.slot : Int) ≤ evtTime r j := by
    by_contra! hlt
    obtain ⟨X, hX, -, hXr⟩ := slotted_root_in_store hv hx
    have hXc := (fgBeforeCall_tree_bounds (r := r) y j p).2 hX
    have h1 := above (honestBlocks_of_cut hv hcut hXc) hXr hBx
    have h2 := h1.trans (store_slot_le hv y hjl le_rfl hXc)
    have h0 : 0 ≤ evtTime r j := evtTime_nonneg hv j
    have h3 := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y (j + 1))) h0
      (B.slot : Int)).mpr (by exact_mod_cast h2)
    exact absurd h3 (not_le.mpr hlt)
  obtain ⟨e, he, ℓ, hℓ, hcase⟩ := slottedConfirmation_iff.mp hx
  have htime := (slottedConfirmation_time hv hx).2
  -- so it is the regular selection of the slot before
  have hreg : evtTime r j = 4 * r.1.ΔAC * (m + 1 : Nat) + 2 * r.1.ΔAC := by
    refine htime.resolve_left fun h => ?_
    push_cast at hs
    linarith
  have hBm : B.slot = m + 1 := by
    by_contra hne
    have h := slotStart_le (E := r.1) (show m + 2 ≤ B.slot by omega)
    push_cast at h hreg
    linarith
  have hst : slotStart r B.slot - 4 * r.1.ΔAC = 4 * r.1.ΔAC * m := by
    rw [hBm]; simp only [slotStart]; push_cast; ring
  rw [hst] at committee
  have hgm : g ≤ 4 * r.1.ΔAC * m := by linarith
  have hH := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    (j + 1) hjl
  rcases hcase with ⟨q, hq, hk, hqs, hsel⟩ | ⟨hms, U, hU, hsel⟩
  · subst hqs
    obtain ⟨w, i, k, a, -, ha, -, has, hxa⟩ :=
      regular_selection_supporter_emitted hv svc (σ := q.slot) hgm (fun s hs' => by
        intro t d K hd hne
        have h := slotStart_le (E := r.1) hs'
        have := (committee_budget_from committee s (by linarith) (by
          change 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ _ at hd; linarith) hne).1
        rw [min_eq_left (show 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ r.2.horizon from hd)] at this
        exact this) he hℓ le_rfl ((tallyDelta_eq e).symm ▸ hq) hk hsel
        hy hH
    obtain ⟨T, hT, hTr, hTs⟩ := emitted_target_slot_le hv ha
    have hacut : HonestCut r (r.2.key a.signer) (i + 1) := by
      obtain ⟨Q, hQ, hQa, hh⟩ := emittedAt_iff.mp ha
      exact ⟨emittedAt_lt_length hv ha, by
        change r.2.point.HonestAt _ (evtTime r i)
        rwa [(head_cast_sends hv hQ hQa).2.1]⟩
    have := above (honestBlocks_of_cut hv hacut hT) hTr (hBx.trans hxa)
    omega
  · -- an optimistic selection is made in its own slot
    have h := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j))
      (evtTime_nonneg hv j) ((m + 1 : Nat) : Int)).mp (by
        change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) ≤ evtTime r j
        rw [hreg]; linarith)
    rw [← hms] at h
    omega

/-- **A ready read after the update of the start's slot is a read from the start on**, if the start
is an honest block and confirmations at or above it are of its slot or later. -/
theorem SleepyFrom.readFrom {s : Start} (sleepy : SleepyFrom r s)
    (svc : ACService r s.gst r.2.horizon) (h0 : 0 < s.slot)
    (hrec : ∀ y j p m x, r.2.point.HonestAt y (evtTime r j) → SlottedConfirmation r y j p m x →
      RunExtends r s.node x → s.slot ≤ m)
    {y : V} {i : Nat} (hy : ReadyCut r y i)
    (ht : 4 * r.1.ΔAC * s.slot + 6 * r.1.ΔAC < r.2.cutTime i) : ReadFrom r s y i := by
  have hv := sleepy.clean.1
  have hΔ := r.1.ΔAC_pos
  have h1 : (1 : Int) ≤ s.slot := by exact_mod_cast h0
  obtain ⟨m, g, hg, hgi, hread, hmu, hud, hjoin, hlo, hhi, -⟩ :=
    readWindow_of_readyCut hv hy (by nlinarith)
  have hσ : s.slot ≤ m := by
    by_contra! h
    have h2 := slotStart_le (E := r.1) (Nat.succ_le_of_lt h)
    unfold updateTime at hud
    push_cast at h2
    linarith
  have habove := start_le_read_of_window sleepy svc hσ hread hmu hud hg hjoin hgi hy.1 le_rfl
    ⟨hlo, hhi⟩
  exact ⟨hy, .inr ht, habove, fun j p m hj hx hxr =>
    hrec y j p m _ (honestCut_of_le hv (Nat.succ_le_of_lt hj) ⟨hy.1, hy.2.1⟩).2 hx
      (habove.trans hxr)⟩

end Reads

variable {E : Env V} {rho : Model.Run (epbsFamily ep) E}

/-- **Every ready read from the heal point on is a read from the opening on**, in a run that hands
over: before and after the hand-over, and also if the reader slept and is ready again. -/
theorem exists_start_reads [ep.Stock] (reset : AnyRule.ResetHealBudgetSupply ep V)
    (ht : 3 * ep.fgSlots ≤ ep.timeout) (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
    {g T : Time} (h : Handover (epbsLeaders ep) (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon)
    {cap : Capability} (hcap : cap ≠ .final) {X : ℕ+}
    (hheal : healFrom (epbsAdvert ep) rho cap X g ≤ T)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X (readyFrom (epbsAdvert ep) rho g)
      (healFrom (epbsAdvert ep) rho cap X g)) :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    ∃ s : Start, SleepyFrom r s ∧ ACService r s.gst r.2.horizon ∧
      slotStart r s.slot + 6 * r.1.ΔAC < healFrom (epbsAdvert ep) rho cap X g ∧
      ∀ y i, ReadyCut r y i → healFrom (epbsAdvert ep) rho cap X g ≤ r.2.cutTime i →
        ReadFrom r s y i := by
  intro r
  have hclean : CleanRun r := ⟨hv, hc⟩
  obtain ⟨i, B, s, hB, hs, hn, hg, hcom, hheal', hsl, hsvc⟩ :=
    exists_start reset ht hv hc h hT hcap hheal hled
  have hpos := proposed_slot_pos hB.1
  have hBH := honestProposal_mem_honestBlocks (r := r) hclean.1 hclean.2 hB hpos
  have hlt : slotStart r s.slot + 6 * r.1.ΔAC < healFrom (epbsAdvert ep) rho cap X g := by
    rw [hs]; linarith
  refine ⟨s, hsl, hsvc, hlt, fun y k hy hk => hsl.readFrom hsvc (hs ▸ hpos) ?_ hy (hlt.trans_le hk)⟩
  intro w j p m x hw hx hsx
  rw [hs]
  exact slot_le_of_confirmed_above hclean hsvc hBH hg hcom hw hx (hn ▸ hsx)

/-- **Continued safety of a run that hands over within its horizon** (the field `continuedSafe` of
`ContinuedRun`): the ledgers that ready readers see from the heal point through the horizon agree
and only extend. -/
theorem handover_readySafe [ep.Stock] (reset : AnyRule.ResetHealBudgetSupply ep V)
    (ht : 3 * ep.fgSlots ≤ ep.timeout) (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
    {g T : Time} (h : Handover (epbsLeaders ep) (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon)
    {cap : Capability} (hcap : cap ≠ .final) {out : epbsSchema.Id}
    (hout : epbsSchema.output cap = some out) {X : ℕ+}
    (hheal : healFrom (epbsAdvert ep) rho cap X g ≤ T)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X (readyFrom (epbsAdvert ep) rho g)
      (healFrom (epbsAdvert ep) rho cap X g)) :
    (reads rho).ReadySafe (delays rho (epbsAdvert ep).params.catchUp) out
      (healFrom (epbsAdvert ep) rho cap X g) := by
  let r : (epbsSystem ep V).Run := ⟨E, rho⟩
  obtain ⟨s, sleepy, svc, -, hread⟩ := exists_start_reads reset ht hv hc h hT hcap hheal hled
  obtain rfl : out = .confirmed := by
    cases cap <;> first | exact absurd rfl hcap | exact (Option.some.inj hout).symm
  have pre {u w : V} {i k : Nat} (hi : ReadFrom r s u i) (hk : ReadFrom r s w k)
      (he : RunExtends r (confirmedReadAtCut r u i) (confirmedReadAtCut r w k)) :
      Family.out (Reads.atCut r u i) .confirmed <+: Family.out (Reads.atCut r w k) .confirmed :=
    confirmed_prefix_of_runExtends sleepy.clean hi.honest hk.honest he
  refine ⟨fun u w i k hi hk hu hw => ?_, fun u i k hi hik hk hu hu' => ?_⟩
  · have h1 := hread u i ⟨hi.1, hu⟩ hi.2
    have h2 := hread w k ⟨hk.1, hw⟩ hk.2
    exact (ReadFrom.compatible sleepy svc h1 h2).imp (pre h1 h2) (pre h2 h1)
  · have h1 := hread u i ⟨hi.1, hu⟩ hi.2
    exact pre h1 (hread u k ⟨hk.1, hu'⟩ hk.2)
      (read_extension_of_sleepy sleepy svc u i k hik h1 ⟨hk.1, hu'⟩)

end Consensus.EpbsGoldilocks

end
