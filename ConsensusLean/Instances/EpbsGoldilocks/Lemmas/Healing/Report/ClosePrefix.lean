module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.RegularClose
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.RestartBound
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep

/-! # The regular update at the first call of an awake tick event -/

public section

namespace Consensus.EpbsGoldilocks.CallLog

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The local state of `y` at the start of its tick at `t` at event `j`. -/
private noncomputable abbrev clocked (r : (epbsSystem ep V).Run) (y : V) (j : Nat) (t : Time) :
    Local ep (Model.pubOf r.1) :=
  (Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j y).st t
    (Model.mempool r.2.inbox y t)

private theorem localDuty_selected (hv : r.2.ExecutionValid) (y : V) :
    r.2.ownKey y ∈ r.2.sel .localDuty := by
  rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
  exact Finset.mem_univ _

/-- The close of slot `s` is the regular phase of slot `s + 1`. -/
private theorem close_phase (y : V) (j s : Nat) :
    let sp := params (Reads.atCut r y j)
    let t := slotStart r (s + 1) + 2 * r.1.ΔAC
    sp.slot t = s + 1 ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ := by
  have h := batch_regularPhase (r := r) y j s
  rwa [show slotStart r s + 6 * r.1.ΔAC = slotStart r (s + 1) + 2 * r.1.ΔAC from by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith only []] at h

omit [DecidableEq V] in
private theorem runDutiesLog_tick {E : Env V} (ρ : Model.Run (epbsFamily ep) E) (y : V)
    (nd : EngineNode ep E) (t : Time) (ds : List Duty) (hsel : ρ.ownKey y ∈ ρ.sel .localDuty) :
    ∃ rest, (runDutiesLog ρ y nd (.tick t :: ds)).2 =
      acEntry (.duty (.tick t)) nd.st.key nd.st.node t .tick :: rest := by
  rw [runDutiesLog_cons]
  simp only [dutyStepLog, ite_eq_left (show ρ.ownKey y ∈
    ρ.sel ((Model.protoOf (epbsFamily ep) E).role (.tick t)) from hsel)]
  exact ⟨_, rfl⟩

/-- The first call of an awake tick event is the AC tick, before any release or later duty. -/
private theorem eventLog_tick_head (hv : r.2.ExecutionValid) {y : V} {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick y t)) :
    let L := clocked r y j t
    (eventLog r y j)[0]? = some (acEntry (.duty (.tick t)) L.key L.node t .tick) := by
  intro L
  simp only [eventLog, he, tickLog, hv.tick_awake y t (List.mem_of_getElem? he), ↓reduceIte]
  obtain ⟨_, h⟩ := runDutiesLog_tick r.2 y ⟨L, (r.2.stateBefore j y).seen⟩ t
    ((Model.protoOf (epbsFamily ep) r.1).duties t).tail (localDuty_selected hv y)
  exact (congrArg (fun l => (l ++ _)[0]?) h).trans rfl

/-- A state restarted by GST is joined at the close. -/
private theorem close_joined {g : Time} {s : Nat} (hg : max g 0 ≤ slotStart r s) (y : V) (j : Nat)
    {A : State (Fintype.card V)} (h : A.restartTime ≤ ((max g 0 : Time) : WithBot Time)) :
    AC.joined (params (Reads.atCut r y j)) A (slotStart r (s + 1) + 2 * r.1.ΔAC) := by
  unfold AC.joined
  rw [(close_phase y j s).1, show ((s + 1 : Nat) : Int) - 1 = s by omega]
  exact h.trans (WithBot.coe_le_coe.mpr hg)

/-- The first call at the healthy closing tick performs the joined regular
update for the previous slot in the reader's pre-event frame. -/
theorem eventLog_healthy_regular_close {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g : Time} {s j : Nat} {y : V}
    (hh : RunHealthy r g) (hg : max g 0 ≤ slotStart r s)
    (he : r.2.events[j]? = some (.tick y (slotStart r (s + 1) + 2 * r.1.ΔAC))) :
    let t := slotStart r (s + 1) + 2 * r.1.ΔAC
    let L := (Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j y).st t
      (Model.mempool r.2.inbox y t)
    let A := eraseState L.node.ac
    let Φ := eraseFrame L.node.fg.toFrame
    let D := {A.headView Φ s ⊤ with support :=
      (A.headView Φ s (Goldilocks.AC.ETime.of ((params L).ts s + 2 * (params L).Δ))).support}
    (params L).slot t = s + 1 ∧
    (⟨.regular, Φ, t, s, D, none, none, none⟩ : Tally _) ∈ Reads.talliesAt r y j ∧
    ∃ e, (eventLog r y j)[0]? = some e ∧
      e.acPre = L.node.ac ∧
      e.acPost.locks = (AC.regular (params L) (eraseState L.node.ac)
        (eraseFrame L.node.fg.toFrame) t s).locks := by
  have hv := hh.clean.1
  obtain ⟨hs, ht⟩ := close_phase (r := r) y j s
  have hj := close_joined hg y j (restartTime_le_gst hv hh.healthy y j)
  exact ⟨hs, regularTally_mem_talliesAt hv he hj hs ht, _, eventLog_tick_head hv he, rfl,
    AC.tick_regular_locks _ hj hs ht⟩

open Goldilocks.AC Compat in
/-- If the healthy casts name the same candidate and resolve above the reader's
floor, the exact regular tick installs its still-unexpired fast lock. -/
theorem healthy_close_fast_lock {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g z : Time} {s j : Nat} {y : V} {b : Node}
    (hh : RunHealthy r g) (hn : NetService r g z) (hz : z ≤ r.2.horizon)
    (hs : 1 ≤ s) (hg : g ≤ slotStart r (s - 1)) (hgs : max g 0 ≤ slotStart r s)
    (hf : slotStart r s + 3 * r.1.ΔAC ≤ z)
    (he : r.2.events[j]? = some (.tick y (slotStart r (s + 1) + 2 * r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (evtTime r j))
    (hcasts : ∀ a i, EmittedAt r a i → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.target = b)
    (hfloor : ∀ B ∈ HonestBlocks r, B.root = b.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F B ∧
      B.slot ≤ s ∧ (B.slot = s → b.status = .pending)) :
    let t := slotStart r (s + 1) + 2 * r.1.ΔAC
    let L := (Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j y).st t
      (Model.mempool r.2.inbox y t)
    let sp := params L
    let Φ := eraseFrame L.node.fg.toFrame
    let A := eraseState L.node.ac
    Φ.tree.Finite → Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree →
    Confirmation.Candidate Φ s b → b.root ≠ sp.genesisRoot →
    (Extends Φ b (AC.anchor sp A Φ t) ∨ Extends Φ (AC.anchor sp A Φ t) b) →
    ∃ e expiry, (eventLog r y j)[0]? = some e ∧
      (⟨b, s, true, expiry⟩ : Lock) ∈ e.acPost.locks ∧ sp.slot t ≤ expiry ∧ sp.slot t ≤ s + 2 := by
  classical
  intro t L sp Φ A hfin hkey hc hgen hanchor
  obtain ⟨hslot, hq, e, hlog, -, hpost⟩ := eventLog_healthy_regular_close hh hgs he
  let seats := r.2.sel (.c1 s)
  let H := seats.filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  have hcard : seats.card = sp.committeeSize := headCommittee_card hh.clean.1 s
  have hp : seats.Nonempty := Finset.card_pos.mp (by
    rw [hcard]
    exact lt_min (Fintype.card_pos_iff.mpr ⟨y⟩) ep.headSeats_pos)
  have hΔ := r.1.ΔAC_pos
  have hhf := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hh.healthy (s := s)
    (show max g 0 ≤ slotStart r s + r.1.ΔAC by linarith only [hgs, hΔ])
    (show slotStart r s + r.1.ΔAC ≤ r.2.horizon by linarith only [hz, hf, hΔ])) hp
  have hdiff : seats \ H = seats.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon :=
    (Finset.filter_not _ _).symm
  have hpart : (A.headView Φ s ⊤).participants ⊆ seats := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨-, -, -, -, _, hR, -, hAU, -, -⟩ := regular_event hh.clean.1 y hq rfl
    obtain ⟨u, hu, hslot'⟩ := (AC.regTally_iff.mp hR).2.2.2.2.1 a ha
    change a.slot = s at hslot'
    have hseat := (seated_iff.mp (seated_atCut hh.clean.1 y (j + 1))).2 _ (hAU _ hu)
    rw [hslot'] at hseat
    exact hseat
  have hlock := AC.regular_fast_lock_of_unanimous (t := t) hfin hkey hc hgen seats H
    (Finset.filter_subset _ _) hcard (hdiff.symm ▸ hhf) hpart (fun k hk => by
      obtain ⟨hks, hkh⟩ := Finset.mem_filter.mp hk
      obtain ⟨a, ha, hak, hsu, hu, i, hei, has⟩ :=
        healthy_regular_support_of_seat hh hn hz hs hg hf hq rfl rfl hy hks hkh
          (fun a i hai hak has B hB hr => by
            have ht := hcasts a i hai has (hak.symm ▸ hkh)
            simpa only [ht, has] using hfloor B hB (hr.trans (congrArg Node.root ht)))
      exact ⟨a, ha, hak, hsu, hcasts a i hei has (hak.symm ▸ hkh), hu⟩) hanchor
  have hle : sp.slot t ≤ s + 2 := by rw [hslot]; omega
  exact ⟨e, _, hlog, hpost.symm ▸ hlock, AC.slot_le_fastExpiry hle, hle⟩

private theorem close_mod (s : Nat) :
    (slotStart r (s + 1) + 2 * r.1.ΔAC) % (4 * r.1.ΔAC) = 2 * r.1.ΔAC := by
  have hΔ := r.1.ΔAC_pos
  rw [slotStart, Int.mul_add_emod_self_left]
  exact Int.emod_eq_of_lt (by linarith only [hΔ]) (by linarith only [hΔ])

omit [DecidableEq V] in
/-- The duties of a closing tick before `attest`. -/
private theorem close_duties {E : Env V} {t : Time} (hmid : t % (4 * E.ΔAC) = 2 * E.ΔAC)
    {pre : List Duty}
    (hds : (Model.protoOf (epbsFamily ep) E).duties t = pre ++ [.attest, .retry]) :
    ∃ n, pre = [.tick t, .offer n, .receive t, .release] := by
  have hne : 2 * E.ΔAC ≠ 0 := mul_ne_zero (by decide) (ne_of_gt E.ΔAC_pos)
  refine ⟨(t / (4 * E.ΔAC)).toNat + 1, List.append_cancel_right (hds.symm.trans ?_)⟩
  change [Duty.tick t] ++ (if t > 0 ∧ t % (4 * E.ΔAC) = 0 then [_] else []) ++
    (if t % (4 * E.ΔAC) = 2 * E.ΔAC then [_] else []) ++ _ = _
  simp only [hmid, hne, and_false, ite_false, ite_true]
  rfl

/-- The locks of the closing tick's first call are still in place at `attest`. -/
private theorem locks_before_attest (hv : r.2.ExecutionValid) (y : V) {j : Nat} {t : Time}
    (ht : let sp := params (Reads.atCut r y j); t = sp.ts (sp.slot t) + 2 * sp.Δ) (n : Nat) :
    (tickPre r y j t [.tick t, .offer n, .receive t, .release]).1.st.node.ac.locks =
      (act (clocked r y j t) (.tick t)).1.node.ac.locks := by
  let Q := fun M : Local ep (Model.pubOf r.1) => M.time = t ∧
    M.node.ac.locks = (act (clocked r y j t) (.tick t)).1.node.ac.locks
  have phase {M : Local ep (Model.pubOf r.1)} (h : Q M) :
      M.time = (params M).ts ((params M).slot M.time) + 2 * (params M).Δ := by rw [h.1]; exact ht
  have hrec (M : Local ep (Model.pubOf r.1)) o ds (h : Q M) : Q (recordOwn M o ds) :=
    ⟨(congrArg Prod.snd (recordOwn_key_time M o ds)).trans h.1,
      (recordOwn_regularPhase_read_fields M o ds (phase h)).1.trans h.2⟩
  suffices h : Q (tickPre r y j t [.tick t, .offer n, .receive t, .release]).1.st from h.2
  rw [tickPre_eq]
  rw (config := {transparency := .default}) [r.2.runDuties_cons]
  refine r.2.runDuties_invariant Q y _ _ (fun M (d : Duty) hd h => ?_)
    (fun M o ds _ => hrec M o ds) ?_
  · have hd : d = .offer n ∨ d = .receive t ∨ d = .release := by
      simpa using show d ∈ ([.offer n, .receive t, .release] : List Duty) from hd
    have hl := fun hd => (act_regularPhase_read_fields M d (phase h) hd).1.trans h.2
    refine ⟨(congrArg Prod.snd (act_key_time M d)).trans ?_, hl ?_⟩ <;>
      rcases hd with rfl | rfl | rfl
    exacts [h.1, rfl, h.1, .inr (.inr (.inr (.inr ⟨n, rfl⟩))), .inr (.inl (by rw [h.1])),
      .inr (.inr (.inl rfl))]
  · rw (config := {transparency := .default}) [r.2.dutyStep_msgs, ite_eq_left (show r.2.ownKey y ∈
      r.2.sel ((Model.protoOf (epbsFamily ep) r.1).role (.tick t)) from localDuty_selected hv y)]
    exact Model.releaseAll_invariant (P := Model.protoOf (epbsFamily ep) r.1) Q _ _ _ _
      (fun M o ds _ => hrec M o ds) ⟨rfl, rfl⟩

set_option linter.unusedVariables false in
/-- At the supplied close tick, the given `.toFG` call uses the regular-close locks, and its own
pre-call state is joined and chained: the report's pre-state is the node's before `attest`. -/
theorem regular_close_at_attest_index {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {s j q : Nat} {y : V}
    {e : LogEntry (params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y j)))}
    {g : Time} (hh : RunHealthy r g) (hg : max g 0 ≤ slotStart r s)
    (hz : slotStart r (s + 1) + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hy : r.2.point.HonestAt y (slotStart r (s + 1) + 2 * r.1.ΔAC))
    (htick : r.2.events[j]? = some (.tick y (slotStart r (s + 1) + 2 * r.1.ΔAC)))
    (he : (eventLog r y j)[q]? = some e) (hc : e.cut = .ac ℓ)
    (ht : ℓ.call = .toFG) :
    ∃ e₀, (eventLog r y j)[0]? = some e₀ ∧
      e.acPre.locks = e₀.acPost.locks ∧ ℓ.frame = (fgBeforeCall r y j q).toFrame ∧
      AC.joined (params (Reads.atCut r y j)) (eraseState e.acPre) (evtTime r j) ∧
      AC.LockChain (eraseFrame ℓ.frame) e.acPre := by
  let t := slotStart r (s + 1) + 2 * r.1.ΔAC
  have hv := hh.clean.1
  obtain ⟨t', (pre : List Duty), hev, hw, hds, -, hpre⟩ := toFG_call_acPre_tickPre he hc ht
  cases htick.symm.trans hev
  have hpre : e.acPre = (tickPre r y j t pre).1.st.node.ac := by rw [tickPre_eq]; exact hpre
  have hr : (tickPre r y j t pre).1.st.node.ac.restartTime ≤ ((max g 0 : Time) : WithBot Time) := by
    rw [tickPre_eq]
    exact r.2.runDuties_invariant (fun L : Local ep (Model.pubOf r.1) =>
      L.node.ac.restartTime ≤ ((max g 0 : Time) : WithBot Time)) y pre _
      (fun L d _ h => (act_restartTime L d).trans_le h)
      (fun L o ds _ h => (recordOwn_restartTime L o ds).trans_le h)
      (restartTime_le_gst hv hh.healthy y j)
  have hf := acCall_frame_eq_replay he hc
  refine ⟨_, eventLog_tick_head hv htick, ?_, hf, ?_, hf ▸ (entry_lockChain hv y j q e he).2⟩
  · obtain ⟨n, rfl⟩ := close_duties (close_mod s) hds
    rw [hpre]
    exact locks_before_attest hv y (close_phase y j s).2 n
  · rw [hpre, evtTime_of_getElem htick]
    exact close_joined hg y j hr

/-- A tick at a public time logs a `.toFG` call. -/
private theorem exists_toFG_call (hv : r.2.ExecutionValid) {y : V} {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick y t)) (hpub : r.1.ΔAC ∣ t) :
    ∃ e ∈ eventLog r y j, ∃ ℓ, e.origin = .duty .attest ∧ e.cut = .ac ℓ ∧ ℓ.call = .toFG := by
  have hw := hv.tick_awake y t (List.mem_of_getElem? he)
  obtain ⟨(pre : List Duty), hds, -⟩ := FGProjection.Calls.duties_split (E := r.1) (ep := ep)
    (Fintype.card_pos_iff.mpr ⟨y⟩) t
  let start : EngineNode ep r.1 := ⟨clocked r y j t, (r.2.stateBefore j y).seen⟩
  let mid := (runDutiesLog r.2 y start pre).1.1
  have hmid : mid.st.time = t := by
    obtain ⟨-, -, h⟩ := nodeStepOn_tickPre r ((nodeLift_true _).on fun _ => True).toStep y he hw
      trivial hds trivial
    rw [tickPre_eq] at h
    exact (congrArg (fun x => x.1.st.time) (runDutiesLog_state r.2 y start pre)).trans h
  have hp : (params mid.st).toParams.IsPublic mid.st.time := by
    rw [hmid]
    exact hpub
  let e := acEntry (.duty .attest) mid.st.key mid.st.node mid.st.time .toFG
  have hact : e ∈ (actLog mid.st .attest).2 := by
    classical
    unfold actLog
    rw [ite_eq_right (not_not_intro hp)]
    dsimp only
    split <;> try split
    all_goals exact List.mem_cons_self
  have hsel : r.2.ownKey y ∈ r.2.sel ((Model.protoOf (epbsFamily ep) r.1).role .attest) := by
    change r.2.ownKey y ∈ r.2.sel .fg
    rw [show r.2.sel .fg = Finset.univ from hv.selValid .fg]
    exact Finset.mem_univ _
  have hduty : e ∈ (dutyStepLog r.2 y mid .attest).2 := by
    simp only [dutyStepLog, hsel, ↓reduceIte]
    exact List.mem_append_left _ hact
  refine ⟨e, ?_, _, rfl, rfl, rfl⟩
  simp only [eventLog, he, tickLog, hw, ↓reduceIte]
  refine List.mem_append_left _ ?_
  rw [hds]
  exact mem_foldLog_middle _ _ _ _ _ hduty

/-- Full participation supplies the actual `.toFG` cut at the next-slot midpoint
for each honest reader. -/
theorem exists_healthy_close_attest {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {g : Time} {s : Nat} {y : V}
    (hh : RunHealthy r g) (hg : max g 0 ≤ slotStart r s)
    (hz : slotStart r (s + 1) + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hy : r.2.point.HonestAt y (slotStart r (s + 1) + 2 * r.1.ΔAC)) :
    ∃ (j q : Nat) (e₀ e : LogEntry (params (Reads.atCut r y j)))
      (ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y j)))),
      r.2.events[j]? = some (.tick y (slotStart r (s + 1) + 2 * r.1.ΔAC)) ∧
      (eventLog r y j)[0]? = some e₀ ∧ (eventLog r y j)[q]? = some e ∧
      e.origin = .duty .attest ∧ e.cut = .ac ℓ ∧ ℓ.call = .toFG ∧
      e.acPre.locks = e₀.acPost.locks ∧ ℓ.frame = (fgBeforeCall r y j q).toFrame ∧
      AC.joined (params (Reads.atCut r y j)) (eraseState e.acPre) (evtTime r j) ∧
      AC.LockChain (eraseFrame ℓ.frame) e.acPre := by
  have hgt : max g 0 ≤ slotStart r (s + 1) + 2 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hg ⊢
    linarith only [hg, r.1.ΔAC_pos]
  obtain ⟨j, he⟩ := List.mem_iff_getElem?.mp
    (hh.clean.1.tick_total y _ ((le_max_right g 0).trans hgt) hz hy
      (hh.healthy.awake y _ hgt hz hy))
  obtain ⟨e, hmem, ℓ, ho, hc, ht⟩ := exists_toFG_call hh.clean.1 he
    (dvd_add (dvd_mul_of_dvd_left (dvd_mul_left r.1.ΔAC 4) _) (dvd_mul_left r.1.ΔAC 2))
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨e₀, h₀, h⟩ := regular_close_at_attest_index hh hg hz hy he hq hc ht
  exact ⟨j, q, e₀, e, ℓ, he, h₀, hq, ho, hc, ht, h⟩

end Consensus.EpbsGoldilocks.CallLog
