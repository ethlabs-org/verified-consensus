module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportFollow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastAnchorNode
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderOld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderWindowNode
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.RestartBound
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticCastCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers

/-! # The node read after a regular close -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Family Model

variable {ep : EpbsParams}

private theorem headView_input {n : Nat} (A : State n) (Φ : Frame n) (s : Nat)
    (u : Goldilocks.AC.ETime) (input : _) :
    ({A with input := input} : State n).headView Φ s u = A.headView Φ s u := by
  unfold State.headView State.headStamp State.targetStamp
  rfl

private theorem regular_input_fields {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (s : Nat) (input : _) :
    let R := AC.regular sp {A with input := input} Φ t s
    let R₀ := AC.regular sp A Φ t s
    (R.locks, R.latestConfirmed) = (R₀.locks, R₀.latestConfirmed) := by
  classical
  have hl : AC.live sp {A with input := input} Φ t = AC.live sp A Φ t := by
    unfold AC.live AC.domain State.holds State.sampled
    rfl
  have hv (x : Consensus.EpbsGoldilocks.Node) :
      AC.veto sp {A with input := input} Φ t x = AC.veto sp A Φ t x := by
    unfold AC.veto AC.anchor
    rw [hl]
  have hf : AC.fastExpiry sp {A with input := input} Φ t s = AC.fastExpiry sp A Φ t s := by
    unfold AC.fastExpiry
    rw [hl]
  simp only [AC.regular, headView_input, hv, hl, hf]
  split
  · rfl
  · simp only [AC.record]
    split <;> (try split) <;> rfl

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

set_option linter.unusedVariables false in
/-- At the next-slot midpoint, the reader still has the regular tick's locks and
record at the end of the timestamp. Headers agree across the pre-tick and read
frames, and pre-tick children of retained parents remain in the read frame.
The tick records the exact regular declaration before any delivery. -/
theorem regularClose_read (hv : (epbsSystem ep V).Valid r) {g : Time} {s jT : Nat} {v : V}
    (hH : HealthyFor r g)
    (hgs : max g 0 ≤ slotStart r s)
    (hjT : r.2.events[jT]? = some (.tick v (slotStart r (s + 1) + 2 * r.1.ΔAC)))
    (hvT : r.2.point.HonestAt v (slotStart r (s + 1) + 2 * r.1.ΔAC)) :
    let T := slotStart r (s + 1) + 2 * r.1.ΔAC
    let P := Reads.atCut r v jT
    let L := localAt ep r v T
    let A := eraseState P.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame P.node)
    let Ψ := Goldilocks.Node.frame L.node
    let sp := params L
    L.time = T ∧ sp.slot T = s + 1 ∧
      L.node.ac.locks = (AC.regular sp A Φ T s).locks ∧
      L.node.ac.latestConfirmed = (AC.regular sp A Φ T s).latestConfirmed ∧
      (∀ C ∈ Φ.tree, ∀ D ∈ Ψ.tree, C.root = D.root → C = D) ∧
      (∀ C ∈ Ψ.tree, ∀ D ∈ Φ.tree, D.parent = some C.root → D ∈ Ψ.tree) ∧
      ∃ q ∈ Reads.talliesAt r v jT, q.kind = .regular ∧ q.slot = s ∧ q.frame = Φ ∧
        q.heads = {A.headView Φ s ⊤ with support := (A.headView Φ s
          (Goldilocks.AC.ETime.of ((params P).ts s + 2 * (params P).Δ))).support} := by
  intro T P L A Φ Ψ sp
  have hv' : r.2.ExecutionValid := hv
  have hT : T = slotStart r s + 6 * r.1.ΔAC := by
    simp only [T, slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith only []
  have phase (j : Nat) : (params (Reads.atCut r v j)).slot T = s + 1 ∧
      T = (params (Reads.atCut r v j)).ts ((params (Reads.atCut r v j)).slot T) +
        2 * (params (Reads.atCut r v j)).Δ := hT ▸ batch_regularPhase v j s
  obtain ⟨hslot, hmid⟩ := phase jT
  have hw := hv'.tick_awake v T (List.mem_of_getElem? hjT)
  have hjoin : AC.joined sp A T := by
    unfold AC.joined
    rw [hslot]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact (restartTime_le_gst hv hH v jT).trans (WithBot.coe_le_coe.mpr hgs)
  have hsel : r.2.ownKey v ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv'.selValid .localDuty]
    exact Finset.mem_univ _
  -- the tick writes the regular update, and nothing after it changes the locks or the record
  let U := (protoOf (epbsFamily ep) r.1).clock P T (mempool r.2.inbox v T)
  have hcut : Reads.atCut r v (jT + 1) = (r.2.tick (r.2.stateBefore jT v) v T).1.st := by
    unfold Reads.atCut
    rw [r.2.stateBefore_succ hjT]
    simp only [Run.step, Function.update_self]
    rfl
  have htick := tick_regularPhase_read_fields v (r.2.stateBefore jT v) T hw hsel hmid
  rw [← hcut] at htick
  obtain ⟨ht₁, hl₁, hr₁⟩ := htick
  obtain ⟨ht₂, hl₂, hr₂⟩ := regularPhase_read_fields_to_endCut hv hjT ht₁ (phase (jT + 1)).2
  have hreg := AC.tick_regular_read_fields (A := eraseState U.node.ac) (Φ := Φ) U.key hjoin hslot
    hmid
  have hin := Prod.ext_iff.mp (regular_input_fields A Φ T s U.node.ac.input)
  have hsub : Φ.tree ⊆ L.node.fg.tree := by
    rintro C ⟨B, hB, rfl⟩
    obtain ⟨⟨D,u⟩, hdu, hDB⟩ := List.mem_map.mp (Family.frame_header_retained r v jT B hB)
    change D = B at hDB
    have hErase : eraseBlock B = B := hDB ▸ blocks_erased hv v jT (D,u) hdu
    rw [hErase]
    exact held_atCut_mono v (event_lt_endCut (List.getElem?_eq_some_iff.mp hjT).1
      (evtTime_of_getElem hjT).le).le hB.1
  have hroot := (Goldilocks.Store.accepted_tree _ _ _ L.node.fg
    (reachable_atCut v (((epbsSystem ep V).trace r).endCut T))).2.1.1
  exact ⟨ht₂, hslot, hl₂.trans (hl₁.trans (hreg.1.trans hin.1)),
    hr₂.trans (hr₁.trans (hreg.2.trans hin.2)), fun _ hC _ hD h => hroot (hsub hC) hD.1 h,
    fun _ hC _ hD hp => ⟨hsub hD, hC.2.tail ⟨hC.1, hsub hD, hp⟩⟩, _,
    regularTally_mem_talliesAt hv hjT hjoin hslot hmid, rfl, rfl, rfl, rfl⟩

/-- Before the closing tick `j` of slot `s + 1`, a healthy reader ticks at the slot's HEAD
deadline. -/
private theorem deadline_tick {g : Time} (hh : RunHealthy r g) {s : Nat}
    (hg : max g 0 ≤ slotStart r s) {y : V} {j : Nat}
    (hj : r.2.events[j]? = some (.tick y (slotStart r (s + 1) + 2 * r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (evtTime r j)) :
    ∃ d < j, r.2.events[d]? = some (.tick y (slotStart r (s + 1) + r.1.ΔAC)) ∧
      r.2.point.HonestAt y (r.2.cutTime (d + 1)) := by
  have hv := hh.clean.1
  have hΔ := r.1.ΔAC_pos
  have hjt : evtTime r j = slotStart r (s + 1) + 2 * r.1.ΔAC := evtTime_of_getElem hj
  let t := slotStart r (s + 1) + r.1.ΔAC
  have htj : t < evtTime r j := by rw [hjt]; dsimp only [t]; linarith only [hΔ]
  have hth := htj.le.trans (evtTime_bounds hv (List.getElem?_eq_some_iff.mp hj).1).2
  have hgt : max g 0 ≤ t := by
    simp only [t, slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hg ⊢
    linarith only [hg, hΔ]
  have hyt : r.2.point.HonestAt y t := fun h => hy (r.2.point.faultyAt_mono htj.le h)
  obtain ⟨d, hd⟩ := List.mem_iff_getElem?.mp
    (hv.tick_total y t ((le_max_right g 0).trans hgt) hth hyt (hh.healthy.awake y t hgt hth hyt))
  have hdt : r.2.cutTime (d + 1) = t := evtTime_of_getElem hd
  refine ⟨d, ?_, hd, hdt.symm ▸ hyt⟩
  by_contra! h
  exact htj.not_ge (hdt ▸ evtTime_mono hv h (List.getElem?_eq_some_iff.mp hd).1)

/-- A reader honest at event `j` is honest at an earlier event `k`, and its floor after `k` is
below its floor after `j`. -/
private theorem floor_before (hv : (epbsSystem ep V).Valid r) {y : V} {j k : Nat} (hk : k ≤ j)
    (hjl : j < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r j))
    {B : Beacon (Fintype.card V)}
    (hpost : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F B) :
    r.2.point.HonestAt y (r.2.cutTime (k + 1)) ∧
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (k + 1)).node.fg.F B :=
  ⟨fun h => hy (r.2.point.faultyAt_mono (cutTime_le hv (Nat.succ_le_succ hk) hjl) h),
    ((Family.F_anc_le hv y (Nat.succ_le_succ hk)).mono (store_subset_honestBlocks hv hjl hy)).trans
      hpost⟩

/-- If the close's post-event floor has not crossed the anchor, neither has the
floor of any earlier voter tally of this reader. The actual deadline unlock then
makes every stored close lock comparable with the pending anchor. -/
theorem final_anchor_reader_locks {g a z : Time} {B : Beacon (Fintype.card V)}
    (hh : RunHealthy r g) (hD : DrainedFrom r g rh a B.slot z) (hB : B ∈ HonestBlocks r)
    (hs : 0 < B.slot) (hg : g ≤ slotStart r (B.slot - 1)) (hg₀ : max g 0 ≤ slotStart r B.slot)
    (hf : slotStart r B.slot + 3 * r.1.ΔAC ≤ z) (hF : CommitteeHonestHalf r B.slot)
    (hcasts : ∀ c k, EmittedAt r c k → c.slot = B.slot → c.target = ⟨B.root, .pending⟩)
    (hNext : ∀ c k, EmittedAt r c k → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.signer ∈ r.2.sel (.c1 c.slot) → B.slot ≤ c.slot → c.slot ≤ B.slot + 1 →
      RunExtends r ⟨B.root, .pending⟩ c.target)
    {y : V} {j : Nat}
    (hj : r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (evtTime r j))
    (hpost : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F B) :
    ∀ l ∈ (Reads.atCut r y j).node.ac.locks, NodesComparable r ⟨B.root, .pending⟩ l.target := by
  have hv := hh.clean.1
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨d, hdj, hd, hyd⟩ := deadline_tick hh hg₀ hj hy
  refine readerLocks_at_tick_node hv hh.clean.2 hh.healthy hB rfl hF hg₀ hd hj
    ((show evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC from evtTime_of_getElem hj) ▸ hy)
    hNext ?_
  intro q k hk hq hkind hslot st _ _ hframe hsub
  obtain ⟨hky, hfloor⟩ := floor_before hv (by omega : k ≤ j) hjl hy hpost
  obtain ⟨hb, hFb, H, hH, hvote⟩ := unlock_of_view hv hh.clean.2 hD hB hs hg hf
    (fun c m hc _ _ hcs => congrArg Node.root (hcasts c m hc hcs))
    (fun c m hc hcs _ => congrArg Node.status (hcasts c m hc hcs))
    (by omega) hky hq hkind hslot hfloor (by omega) hyd hframe hsub
  exact ⟨hb, hFb, H, hH, fun k hk => (hvote k hk).imp fun c ⟨h1, h2, h3, he⟩ =>
    ⟨h1, h2, h3, he.symm ▸ .refl⟩⟩

/-- At the logged final-anchor close, either report on the fixed pending line
or exhibit an earlier signed report strictly above the anchor's height. -/
theorem finalAnchorReportCover_of_drained (g a z : Time) :
    FinalAnchorReportCover r g rh a z := by
  refine (finalAnchorReportCover_iff r g a z).mpr ?_
  intro i B hh hP hs hgen hB hD hw hlogged y j q e ℓ _ htime hjz hy he _ hc hcall
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have htick := (toFG_call_tick he hc hcall).1
  rw [htime] at htick
  have hstep : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hjt : evtTime r j = slotStart r B.slot + 6 * r.1.ΔAC := by
    rw [htime, hstep]; ring
  have hminus : slotStart r (B.slot - 1) = slotStart r B.slot - 4 * r.1.ΔAC := by
    have hcast : ((B.slot - 1 : Nat) : Int) = (B.slot : Int) - 1 := by omega
    simp only [slotStart, hcast, mul_sub, mul_one]
  have hg : g ≤ slotStart r (B.slot - 1) := by
    linarith only [hminus, hw, le_max_left g 0]
  have hg₀ : max g 0 ≤ slotStart r B.slot := by linarith only [hw, hΔ]
  have hf : slotStart r B.slot + 3 * r.1.ΔAC ≤ z := by linarith only [hjt, hjz, hΔ]
  have h5 : slotStart r B.slot + 5 * r.1.ΔAC ≤ z := by linarith only [hjt, hjz, hΔ]
  have hcasts : ∀ c k, EmittedAt r c k → c.slot = B.slot → c.target = ⟨B.root, .pending⟩ :=
    fun _ _ hc hs => final_anchor_casts_of_logged_casts hv
      (by linarith only [hf, hΔ] : slotStart r B.slot + r.1.ΔAC ≤ z) hlogged hc hs
  let _ : Nonempty V := ⟨y⟩
  have hF := committeeHonestHalf_of_healthy_gst hv hh.healthy
    (g_le_floor g _ (by linarith only [hΔ]))
  have hFs := committeeHonestHalf_of_healthy_gst hv hh.healthy (σ := B.slot)
    ((le_max_left g 0).trans hg₀)
  have hK := jointCarryStep_of_rowSources hv hnc (g := g) (rh := rh)
    (fun _ _ _ hdr _ => castRowSources_of_drained hv hnc hdr)
  obtain ⟨c, k, hk, hcs, hct, hkt, hvoted⟩ := final_anchor_seed_cast hh hD hB hs hg hg₀ hf hcasts
  have hkz : evtTime r k ≤ z := by linarith only [hkt, hf, hΔ]
  have hcr := congrArg Node.root hct
  have hNext := nextSlotBallot_above_of_pending_casts hv hnc hD hF hK
    (fun c k hc _ _ hcs => hcasts c k hc hcs) hB hs hg hf hk hkz hcs.ge hcs hcr h5 hvoted hFs
  have hkept : LineKeptByHonest r B (evtTime r j) := by
    refine lineKeptByHonest_iff.mpr fun c k hc hcH hkt' hcs' T hT hTr => ?_
    have hbefore : evtTime r k < 4 * r.1.ΔAC * (B.slot + 1 + 1 : Nat) := by
      change evtTime r k ≤ evtTime r j at hkt'
      rw [show 4 * r.1.ΔAC * ((B.slot + 1 + 1 : Nat) : Time) =
          slotStart r B.slot + 8 * r.1.ΔAC by
        simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]; ring]
      linarith only [hkt', hjt, hΔ]
    have hsl := emittedAt_slot_le hv hc hbefore
    exact Or.inr (honest_anc_of_runExtends hv hnc
      (hNext c k hc hcH (emittedAt_seated hv hc) hcs' hsl) hB rfl hT hTr)
  obtain ⟨ha, p, hp, hheld, hseed⟩ := final_anchor_seed_at_proposal hh hD hB hF hK hP hk hcs hcr hkz
  have hi : evtTime r i = slotStart r B.slot := evtTime_of_getElem hP.1.1
  have hpi : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) :=
    fun h => hP.2 (r.2.point.faultyAt_mono (by rw [hi]; linarith only [hΔ]) h)
  have hdelay : max (evtTime r i) (max g 0) + r.1.ΔAC ≤ evtTime r j := by
    rw [hi, max_eq_left hg₀, hjt]; linarith only [hΔ]
  rcases final_anchor_report_of_drained hh hD hB hF hK hvoted hkept hs hg hg₀ hf hgen
    hp hpi hheld hseed (Or.inl ha) htick hy hjz hdelay he hc hcall hcasts
    (fun hpost l hl _ _ => final_anchor_reader_locks hh hD hB hs hg hg₀ hf hFs hcasts hNext
      htick hy hpost l hl) with hreport | ⟨x, k, p, Φ, E, C, hk, h⟩
  · exact Or.inl hreport
  · exact Or.inr ⟨x, k, p, Φ, E, C, Or.inl hk, h⟩

/-- The times around a slot `s` of the window: it is served after GST, a slot lasts `4Δ`, and the
next slot starts by the last one. -/
private theorem window_slot_times {g b : Time} {s₀ s N : Nat}
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    (hs : s₀ ≤ s) (hsN : s + 1 ≤ N) :
    0 < s ∧ max g 0 ≤ slotStart r s ∧ g ≤ slotStart r (s - 1) ∧
      slotStart r s + 3 * r.1.ΔAC ≤ b ∧ slotStart r s₀ ≤ slotStart r s ∧
      slotStart r (s + 1) = slotStart r s + 4 * r.1.ΔAC ∧
      slotStart r (s + 1) ≤ slotStart r N := by
  have hΔ := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hstep (u : Nat) : slotStart r (u + 1) = slotStart r u + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hpos : 0 < s := by
    by_contra! h
    have h0 : slotStart r s = 0 := by simp [Nat.le_zero.mp h, slotStart]
    linarith only [hg, hmono hs, h0, le_max_right g 0, hΔ]
  have hprev := hstep (s - 1)
  rw [Nat.sub_add_cancel hpos] at hprev
  exact ⟨hpos, by linarith only [hg, hmono hs, hΔ],
    by linarith only [hg, hmono hs, hprev, le_max_left g 0],
    by linarith only [hmono hsN, hNb, hstep s, hΔ], hmono hs, hstep s, hmono hsN⟩

/-- In the frame window the floor after a next-slot cast stays below the
proposal, and the cast's actual call frame has the proposal as a viable head
already held by the voter before its freeze. -/
private theorem next_cast_window_line {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g) (hnet : NetService r g b)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    (hBN : B.slot + 1 ≤ N) {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (has : a.slot = B.slot + 1) (hy : r.2.point.HonestAt v (evtTime r j)) :
    Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B ∧
      (∃ k ≤ j, B ∈ (Reads.atCut r v k).node.fg.tree ∧
        r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
          ((Family.params (Reads.atCut r v j)).slot q.time)) ∧
      eraseBlock B ∈ q.frame.tree ∧ eraseBlock B ∈ q.frame.viableHeads := by
  have hv := hh.clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨-, hGST, -, -, hmono, hstep, hN⟩ := window_slot_times hg hNb hs hBN
  obtain ⟨hsend, -, hjlo, hjhi⟩ := head_cast_sends hv hq ha
  have hjl := hsend.2.1
  rw [has, ← slotStart] at hjlo hjhi
  have hjlo' : slotStart r s₀ ≤ evtTime r j := by linarith only [hmono, hstep, hjlo, hΔ]
  have hjhi' : evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC :=
    by linarith only [hN, hjhi, hΔ]
  obtain ⟨p, e, hit, he, hc, hp, hpred, hstrict⟩ := own_proposal_height_index_of_healthy hh hB
  have hx : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := by
    refine fun hf => hB.2 (r.2.point.faultyAt_mono ?_ hf)
    rw [hit]; linarith only [hΔ]
  have hil := (isCall_of_log_index (r := r)
    (show p < (eventLog r (r.2.key B.proposer) i).length by omega)).1
  have hB' : B ∈ (fgBeforeCall r (r.2.key B.proposer) i (p + 1)).tree := by
    obtain ⟨_, _, _, _, _, _, hblocks, _, _⟩ :=
      Goldilocks.Store.onBlock_fields (fgBeforeCall_of_accepted_block he hc)
    change (fgBeforeCall r (r.2.key B.proposer) i (p + 1)).blocks B.root = some B
    rw [hblocks, Function.update_self]
    rfl
  have hilo : slotStart r s₀ ≤ evtTime r i := hit ▸ hmono
  have hihi : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC :=
    by rw [hit]; linarith only [hN, hstep, hΔ]
  obtain ⟨hmax, htop, -⟩ := hW _ i p (by omega) hx hilo hihi
  have hpost := closePostFloor_of_frameWindow hh hnet hW hp hx hB' (by omega)
    (fun ht => by have := htop.mpr ht; omega) (by omega)
    ⟨hjl, List.ne_nil_of_mem hsend.2.2.choose_spec.1⟩ hy
    (by linarith only [hmono, hstep, hjlo, hΔ]) hjhi' (hjhi'.trans hNb)
    (by linarith only [hg, hΔ])
  have hpre := ((Family.F_anc_le hv v (Nat.le_succ j)).mono
    (store_subset_honestBlocks hv hjl hy)).trans hpost
  have hseed : ∃ x k, k ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime k) ∧
      B ∈ (Reads.atCut r x k).node.fg.tree ∧ r.2.cutTime k ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC := by
    refine ⟨_, i + 1, by omega, hx, (fgBeforeCall_tree_bounds (r := r) _ i (p + 1)).2 hB', ?_⟩
    change evtTime r i ≤ _
    rw [hit]; exact le_add_of_nonneg_right hΔ.le
  have hprev : a.slot - 1 = B.slot := by omega
  obtain ⟨k, hkj, hkB, hkt⟩ := line_stored_before_cast_freeze hv hnet hy (hjhi'.trans hNb)
    hq ha (hprev.symm ▸ (le_max_left g 0).trans hGST) (show B.slot < a.slot by omega) hseed hpre
  obtain ⟨-, hfreeze, -⟩ := cast_times hv hq ha (by omega)
  obtain ⟨m, _, _, hm, -, -, hf⟩ := cast_call_store hv hq ha
  have hd : max (evtTime r i) (max g 0) + r.1.ΔAC ≤ evtTime r j := by
    rw [hit, max_eq_left hGST]; linarith only [hjlo, hstep, hΔ]
  have hV := rooted_viable_at_close_of_signed_admission hW hh he hc hp hx
    (List.getElem?_eq_some_iff.mp hm).1 hy hilo hihi hjlo' hjhi' hpred hstrict hnet
    (hjhi'.trans hNb) hd
  exact ⟨hpost, ⟨k, hkj, hkB, hfreeze.symm ▸ hkt⟩,
    hf.symm ▸ ⟨⟨B, ⟨hV.1, hV.2.1⟩, rfl⟩, ⟨B, hV, rfl⟩⟩⟩

/-- **The proposal's majority.** A voter view of `B`'s slot whose floor is below `B` counts, for
`B`'s PENDING node, a strict majority of the slot's HEAD committee, each seat with one ballot. -/
private theorem voter_majority_of_unanimity {g b : Time} (hh : RunHealthy r g)
    (hnet : NetService r g b) (hb : b ≤ r.2.horizon) {B : Beacon (Fintype.card V)}
    (hB : B ∈ HonestBlocks r) (hpos : 0 < B.slot) (hg : g ≤ slotStart r (B.slot - 1))
    (hGST : max g 0 ≤ slotStart r B.slot) (hservice : slotStart r B.slot + 3 * r.1.ΔAC ≤ b)
    (hcasts : HeadsTargetProposal r B) {v : V} {k : Nat} (hk : k < r.2.events.length)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v k) (hkind : q.kind = .voter)
    (hslot : q.slot = B.slot) (hy : r.2.point.HonestAt v (r.2.cutTime (k + 1)))
    (hfloor : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (k + 1)).node.fg.F B) :
    ∃ H ⊆ r.2.sel (.c1 B.slot), (r.2.sel (.c1 B.slot)).card < 2 * H.card ∧
      ∀ n ∈ H, ∃ c ∈ q.heads.held, c.signer = n ∧ c ∈ q.heads.support ∧
        c.target = ⟨B.root, .pending⟩ ∧ (∀ d ∈ q.heads.held, d.signer = n → d = c) ∧
        ∃ X ∈ q.frame.tree, X.root = B.root := by
  have hv := hh.clean.1
  have hg₀ := (le_max_left g 0).trans hGST
  have target {c m} (hc : EmittedAt r c m) (hcs : c.slot = B.slot) :=
    headsTargetProposal_iff.mp hcasts c m hc hcs
  obtain ⟨H, -, -, hcard, hH⟩ := voterView_majority_of_supports hv hh.healthy hk hq hkind hslot hpos
    hg₀ (honest_seat_casts hv hb hh.healthy.awake B.slot hpos hg hservice) fun c m hc hcs hcH => by
      have heq : ∀ C ∈ HonestBlocks r, C.root = c.target.root → C = B := fun C hC hCr =>
        (honestBlocks_coherent hh.clean).1 hC hB (hCr.trans (congrArg Node.root (target hc hcs)))
      exact voter_view_supports_honest_cast hv hh.clean.2 hnet hc hcH hpos hcs hg₀ hq hkind hslot hy
        hservice (fun C hC hCr => heq C hC hCr ▸ hfloor) fun C hC hCr => (heq C hC hCr).symm ▸
          ⟨hcs.ge, fun _ => congrArg Node.status (target hc hcs)⟩
  refine ⟨H, fun n hn => (hH n hn).1, hcard, fun n hn => ?_⟩
  obtain ⟨-, -, c, hheld, hcn, hcs, hsup, huniq, ⟨X, hX, hXr⟩, m, -, hc⟩ := hH n hn
  exact ⟨c, hheld, hcn, hsup, target hc hcs, huniq, X, hX,
    hXr.trans (congrArg Node.root (target hc hcs))⟩

/-- Slot unanimity propagates through the next slot's honest casts in the frame window.
The recorded cast frame supplies the viable witness, and the earlier casts supply the
comparable pre-walk locks. No drained reset is assumed. -/
theorem nextBallotsAbove_of_frameWindow {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    (hBN : B.slot + 1 ≤ N) (hcasts : HeadsTargetProposal r B) :
    ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 (B.slot + 1)) → a.slot = B.slot + 1 →
      RunExtends r ⟨B.root, .pending⟩ a.target := by
  have hv := hh.clean.1
  have hnc := hh.clean.2
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hpos, hGST, hg', hservice, -, hstep, hN⟩ := window_slot_times hg hNb hs hBN
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hpos
  have hF := committeeHonestHalf_of_healthy_gst hv hh.healthy (σ := B.slot)
    ((le_max_left g 0).trans hGST)
  intro a j
  induction j using Nat.strong_induction_on generalizing a with
  | _ j ih =>
  intro ha _ _ has
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  have hjl := emittedAt_lt_length hv ha
  have hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) :=
    (head_cast_sends hv hq hqa).2.1 ▸ hqh
  obtain ⟨hpost, ⟨k, hkj, hkB, hkf⟩, hBt, hV⟩ := next_cast_window_line hh hnet hW hg hNb
    hB hs hBN hq hqa has hy
  have hBj := Family.fg_blocks_mono hv _ hkj hkB
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key a.signer) (j + 1))).1
  have hcoh := heldBlocks_coherent hv hnc
  have hsub := store_subset_honestBlocks hv (show j + 1 ≤ r.2.events.length by omega) hy
  have hBpost := Family.fg_blocks_mono hv _ (Nat.le_succ j) hBj
  have hFpost := ProtocolBlocks.anc_of_anc_universe hreach (hcoh.mono honestBlocks_subset_held)
    hsub hpost hBpost
  obtain ⟨A, hOwn, hKeep, hkind, hslot, hdl, hJoin, hRoot, hWI, hHeads, hPtc, hBlocks,
    hKeyed, hEmit, hReceipts, hEnv, hObs, hDecl, -, hLocks, -⟩ :=
    walkInput_of_head_cast_locks_own hv hq hqa hy
  have hA : CastState r (r.2.key a.signer) j q a A := castState_iff.mpr
    ⟨hKeep, hkind, hslot, hdl, hJoin, hRoot, hWI, hHeads, hPtc, hBlocks,
      hKeyed, hEmit, hReceipts, hEnv, hObs, hDecl⟩
  let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
  have hview : AC.views sp A q.frame q.time false = q.heads := by
    have := congrArg (fun l : List (Tally _) => l.head?.map Tally.heads) hWI
    simpa [AC.walk] using this
  have hqslot : q.slot = B.slot := by
    obtain ⟨-, -, -, -, W, hVT, -⟩ := Family.voter_event hv _ hq hkind
    rw [(AC.voterTally_iff.mp hVT).2.1, ← hslot, has, Nat.add_sub_cancel]
  have hK : q.heads.participants ⊆ r.2.sel (.c1 B.slot) := by
    have := views_participants_seated hv hA
    rwa [hview, has, Nat.add_sub_cancel] at this
  obtain ⟨H, hHK, hlarge, hVotes⟩ := voter_majority_of_unanimity hh hnet hb hBH hpos hg' hGST
    hservice hcasts hjl hq hkind hqslot hy hpost
  have hEarlier : NextLineBefore r B j := nextLineBefore_iff.mpr <| by
    intro c jc hjc hc hcH hcs hlo hhi
    rcases (by omega : c.slot = B.slot ∨ c.slot = B.slot + 1) with h | h
    · rw [headsTargetProposal_iff.mp hcasts c jc hc h]
      exact ⟨B, hBH, .refl⟩
    · exact ih jc hjc c hc hcH (h ▸ hcs) h
  have hRun : ∀ l ∈ A.locks, sp.slot q.time - 1 ≤ l.slot →
      (∃ X ∈ q.frame.tree, X.root = l.target.root) →
      NodesComparable r ⟨B.root, .pending⟩ l.target := by
    intro l hl hls _
    have hls' : B.slot ≤ l.slot := by simpa only [sp, ← hslot, has, Nat.add_sub_cancel] using hls
    refine castLocks_comparable hv hnc hF hjl hy hq hqa has rfl hEarlier ?_ hLocks hOwn l hl hls'
    intro q' hq' hk hlo
    have hle : q'.slot ≤ B.slot + 1 := by
      have := optimistic_slot_le_cast hv hq hqa hq' hk
      omega
    exact (committeeHonestHalf_iff.mp hF) q'.slot hlo (by
      change slotStart r q'.slot ≤ r.2.horizon
      have : slotStart r q'.slot ≤ slotStart r (B.slot + 1) :=
        mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) (by linarith only [hΔ])
      linarith only [this, hN, hNb, hb, hΔ])
  have hAnchor := castAnchor_comparable_node hv hnc hjl hy hq hqa (P := ⟨B.root, .pending⟩)
    rfl hBj hFpost hWI H ((Compat.headCommittee_card hv B.slot).symm.trans_le hlarge.le)
    (fun n hn => by
      obtain ⟨c, hhc, hcn, hsup, hct, -⟩ := hVotes n hn
      exact ⟨c, hsup, hhc, hcn, hct ▸ .refl⟩) hRun
  obtain ⟨aq, dq, hqd⟩ : ∃ aq dq, q.walkDomain = some (aq, dq) := by
    have hw := congrArg (fun l : List (Tally _) => l.head?.bind Tally.walkDomain) hWI
    unfold AC.walk at hw
    simp only [List.head?_cons, Option.bind_some] at hw
    exact ⟨_, _, hw.symm⟩
  have hext := nextSlot_cast_above hv hq hqa hqd hkj hkB hkf hBt rfl
    (show B.slot + 1 = a.slot from has.symm) (by omega) (Or.symm (hAnchor aq dq hqd))
    H (r.2.sel (.c1 B.slot)) hHK hK hlarge
    (fun n hn => by
      obtain ⟨c, hc, hcn, hsup, hct, huniq, -⟩ := hVotes n hn
      exact ⟨c, hc, hcn, hsup, hct ▸ .refl, huniq⟩) hBt hV .refl
  exact nextSlot_cast_above_run hv hjl hy hq hqa ⟨eraseBlock B, hBt, rfl⟩ hext

/-- In a warm frame window, slot unanimity gives the deadline unlock quorum without a drained
reset: the close's floor bound applies to each earlier tally, and service puts the honest
seats' actual casts in that tally's view. The same window propagates the line to the next slot. -/
theorem closeStoredLocks_of_window_casts {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    (hBN : B.slot + 1 ≤ N) (hcasts : HeadsTargetProposal r B) : CloseStoredLocks r B := by
  have hv := hh.clean.1
  have hnc := hh.clean.2
  obtain ⟨hpos, hGST, hg', hservice, -⟩ := window_slot_times hg hNb hs hBN
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hpos
  have hF := committeeHonestHalf_of_healthy_gst hv hh.healthy (σ := B.slot)
    ((le_max_left g 0).trans hGST)
  have hph : ProposalAcceptHeight r B :=
    proposalAcceptHeight_iff.mpr ⟨i, own_proposal_height_index_of_healthy hh hB⟩
  have hNext := nextBallotsAbove_of_frameWindow hh hnet hb hW hg hNb hB hs hBN hcasts
  have hline : ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → B.slot ≤ a.slot → a.slot ≤ B.slot + 1 →
      RunExtends r ⟨B.root, .pending⟩ a.target := by
    intro a j ha hH hseat hlo hhi
    rcases (by omega : a.slot = B.slot ∨ B.slot + 1 = a.slot) with h | h
    · rw [headsTargetProposal_iff.mp hcasts a j ha h]
      exact ⟨B, hBH, .refl⟩
    · exact hNext a j ha hH (h ▸ hseat) h.symm
  refine closeStoredLocks_iff.mpr fun y j hj hy => ?_
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hjt := evtTime_of_getElem hj
  have hlen := List.length_pos_iff.mpr (Family.tick_isCall hv hj).2
  have hV := closeViable_at_of_proposalHeight hh hnet hW hg hNb hB hs hBN hph hj hy hlen
  have hmem : B ∈ (Reads.atCut r y j).node.fg.toFrame.tree := by
    simpa only [fgBeforeCall, List.take_zero, List.foldl_nil] using
      (show B ∈ (fgBeforeCall r y j 0).toFrame.tree from ⟨hV.1, hV.2.1⟩)
  have hpost := closePostFloor_of_proposalHeight hh hnet hW hg hNb hB hs hBN hph hj hy
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  obtain ⟨d, hdj, hd, hyd⟩ := deadline_tick hh hGST hj hyj
  refine close_stored_locks_of_nodesComparable hh.clean hjl hyj hmem fun l hl _ _ => ?_
  refine readerLocks_at_tick_node hv hnc hh.healthy hBH rfl hF hGST hd hj hy hline ?_ l hl
  intro q k hk hq hkind hslot st _ _ hframe hsub
  obtain ⟨hky, hfloor⟩ := floor_before hv (by omega : k ≤ j) hjl hyj hpost
  obtain ⟨H, -, hlarge, hvotes⟩ := voter_majority_of_unanimity hh hnet hb hBH hpos hg' hGST hservice
    hcasts (by omega) hq hkind hslot hky hfloor
  obtain ⟨n, hn⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  obtain ⟨_, _, _, _, _, _, X, hX, hXr⟩ := hvotes n hn
  rw [hframe] at hX
  obtain ⟨C, ⟨hC, hFC⟩, hCe⟩ := hX
  have hCr : C.root = B.root := (congrArg Goldilocks.Block.root hCe).trans hXr
  obtain rfl : C = B := (honestBlocks_coherent hh.clean).1
    (store_subset_honestBlocks hv (by omega) hyd (hsub hC)) hBH hCr
  exact ⟨hC, hFC, H, (Compat.headCommittee_card hv C.slot).symm.trans_le hlarge.le, fun n hn =>
    (hvotes n hn).imp fun c ⟨hheld, hcn, hsup, hct, _⟩ => ⟨hsup, hheld, hcn, hct ▸ .refl⟩⟩

/-- Main's healing report input, from warm slot unanimity and the later fast-lock carry.
The next-slot ancestry needed at the close is derived here, not a supplier premise. -/
theorem acHealing_report_follow
    (heads : ∀ (r : (epbsSystem ep V).Run) g b, RunHealthy r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
        HeadsTargetProposal r B)
    (carry : ∀ (r : (epbsSystem ep V).Run) g b s₀ N M top J,
      WindowFastCarry r g b s₀ N M top J) :
    ∀ (r : (epbsSystem ep V).Run) g b, RunHealthy r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
        Goldilocks.Anc (HonestBlocks r) B R ∧
        ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
        ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
          e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
        slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
        ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
          Goldilocks.Anc (HonestBlocks r) R D := by
  intro r g b hh hnet hcatch hb s₀ N M top J hW hg hNb
  have hcasts := heads r g b hh hnet hcatch hb s₀ N M top J hW hg hNb
  exact reportFollow_of_heads_locks hh hnet hcatch hb hW hg hNb hcasts
    (fun i B hB hwarm hBN => closeStoredLocks_of_window_casts hh hnet hb hW hg hNb
      hB (by omega) hBN (hcasts i B hB hwarm hBN)) (carry r g b s₀ N M top J)

end Consensus.EpbsGoldilocks

end
