module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.AfterReset
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSources
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadCast
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ArmedLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarryPrior
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PreBaseTip
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadHeadReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The raw frame of a cut: finite, roots injective, holding its root. -/
private theorem raw_frame (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    Φ.tree.Finite ∧ Set.InjOn (fun C => C.root) Φ.tree ∧ Φ.F ∈ Φ.tree := by
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hr
  exact ⟨hacc.1.subset fun _ h => h.1, fun _ hC _ hD he => hacc.2.1.1 hC.1 hD.1 he,
    (Goldilocks.Store.cache_invariants _ _ _ _ hr).1, .refl⟩

private theorem confirmed_read_below_floor_of_genesis_record {y : V} {j : Nat}
    (hgen : (Reads.atCut r y j).node.ac.latestConfirmed = ⟨ep.genesisRoot, .pending⟩) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y j).node)
      (confirmedReadAtCut r y j) ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ := by
  obtain ⟨hfx, hx | hx⟩ := confirmedReadAtCut_record_or_floor r y j
  · rw [hx]
    exact .refl
  -- the path to genesis starts at genesis, which has no parent
  have hstore := Goldilocks.Store.accepted_tree _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  obtain ⟨G, hG, hGr⟩ :=
    root_of_extends ⟨_, (raw_frame r y j).2.2, rfl⟩ (hfx.trans hx)
  have heq := hstore.2.1.1 hG.1 hstore.2.2.1 (hGr.trans (congrArg Node.root hgen))
  rcases hG.2.cases_tail with h | ⟨P, _, hPG⟩
  · rwa [show (⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ : Node) =
      (Reads.atCut r y j).node.ac.latestConfirmed by
        rw [← show G = (Reads.atCut r y j).node.fg.F from h, hGr, hgen]]
  · rw [heq] at hPG
    cases hPG.2.2

/-- At an honest read, the finalized floor or a specific earlier confirmation
event covers the exposed node. An unwritten genesis record is already below the
floor; it is not a confirmation event. -/
theorem confirmed_read_below_floor_or_event (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} (hj : HonestCut r y j) :
    let x := confirmedReadAtCut r y j
    let f : Node := ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩
    RunExtends r x f ∨ ∃ c, EventWithin r j c ∧ RunExtends r x c := by
  intro x f
  obtain ⟨_, hx | hx⟩ := confirmedReadAtCut_record_or_floor r y j
  · exact Or.inl (runExtends_of_honestCut hv hj (by
      change Extends _ (confirmedReadAtCut r y j) f
      rw [hx]; exact .refl))
  rcases confirmed_record_eventWithin hv le_rfl hj with hgen | hwrite
  · exact Or.inl (runExtends_of_honestCut hv hj (confirmed_read_below_floor_of_genesis_record hgen))
  · exact Or.inr ⟨_, hwrite, runExtends_of_honestCut hv hj hx⟩

/-- Every exposed read other than the floor is below the result of an honest,
slot-indexed confirmation that wrote its record strictly before the read cut. -/
theorem confirmed_read_writer (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hj : HonestCut r y j)
    (hne : confirmedReadAtCut r y j ≠ ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩) :
    ∃ a < j, ∃ p m, r.2.point.HonestAt y (evtTime r a) ∧
      ConfirmedEventAt r y a p (Reads.atCut r y j).node.ac.latestConfirmed m ∧
      RunExtends r (confirmedReadAtCut r y j) (Reads.atCut r y j).node.ac.latestConfirmed := by
  obtain ⟨hF, h | hrec⟩ := confirmedReadAtCut_record_or_floor r y j
  · exact (hne h).elim
  rcases Compat.latestConfirmed_writer r hv y j with hgen | ⟨a, ha, p, e, he, ℓ, hc, hw⟩
  · obtain ⟨finite, root, -⟩ := raw_frame r y j
    exact (hne (extends_antisymm finite root
      (confirmed_read_below_floor_of_genesis_record hgen) hF)).elim
  obtain ⟨m, hm⟩ := confirmedEventAt_of_recordWrite he hc hw
  exact ⟨a, ha, p, m, (honestCut_of_le hv ha hj).2, hm, runExtends_of_honestCut hv hj hrec⟩

open Family Goldilocks in
/-- In the score window of `s`, a local confirmation is either from an older slot or
an optimistic selection no more than one batch behind the later cut's slot. At the
right boundary only the reader's own events are required to precede the next update. -/
theorem healed_writer_in_score_window (hv : (epbsSystem ep V).Valid r)
    {y : V} {e p k s m : Nat} {q : Node} (hek : e < k)
    (write : ConfirmedEventAt r y e p q m)
    (hcut : r.2.cutTime k ≤ 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)
    (h0 : 0 ≤ r.2.cutTime k)
    (before : ∀ i < k, ∀ ev, r.2.events[i]? = some ev → ev.node = y →
      ev.time < 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC) :
    m < s ∨
      (let sp := params (Reads.atCut r y e)
      let t := evtTime r e
      (params (Reads.atCut r y k)).slot (r.2.cutTime k) ≤ m + 1 ∧
        ∃ (en : LogEntry sp) (ℓ : ACLabel (epbsAC sp)), ∃ U,
          (eventLog r y e)[p]? = some en ∧ en.cut = .ac ℓ ∧
          sp.slot t = m ∧ OptimisticInput en ℓ t U ∧
          Confirmation.optimisticSelect sp (eraseFrame ℓ.frame) t (AC.joined sp U t)
            (AC.veto sp U (eraseFrame ℓ.frame) t)
            (U.headView (eraseFrame ℓ.frame) (sp.slot t) ⊤) = some q) := by
  by_cases hm : m < s
  · exact Or.inl hm
  obtain ⟨en, hen, ℓ, hc, casesWrite⟩ := confirmedEventAt_iff.mp write
  have hms : (s : Int) ≤ m := by exact_mod_cast not_lt.mp hm
  have hΔms := mul_nonneg (le_of_lt r.1.ΔAC_pos) (sub_nonneg.mpr hms)
  refine Or.inr ⟨?_, ?_⟩
  · by_contra! h
    have ht := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y k)) h0
      ((m + 2 : Nat) : Int)).mpr (by omega)
    change 4 * r.1.ΔAC * ((m + 2 : Nat) : Int) ≤ _ at ht
    push_cast at ht hcut
    nlinarith only [ht, hcut, r.1.ΔAC_pos, hΔms]
  · rcases casesWrite with hr | ⟨hslot, U, hU, hsel⟩
    · obtain ⟨ev, hev, hnode⟩ := eventLog_node hen
      have hbefore := before e hek ev hev hnode
      rw [← evtTime_of_getElem hev] at hbefore
      obtain ⟨w, hw, hkind, hslot, _⟩ := hr
      have hw' : w ∈ Reads.talliesAt r y e :=
        (mem_talliesAt_iff hv).mpr ⟨p, en, hen, by rwa [tallyDelta_eq]⟩
      have ht := ((tallyRead_timing hv (List.getElem?_eq_some_iff.mp hev).1 hw').1 hkind).1
      rw [hslot] at ht
      push_cast at hbefore
      nlinarith only [ht, hbefore, hΔms]
    · exact ⟨en, ℓ, U, hen, hc, hslot, hU, hsel⟩

/-- A prefix is covered at the read cut if it is already finalized or the raw
head extends it in the current frame. The first case also allows pruning. -/
def HealedHeadCovers (r : (epbsSystem ep V).Run) (y : V) (k : Nat) (x : Node) : Prop :=
  let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
  RunExtends r x ⟨Φ.F.root, .pending⟩ ∨ Extends Φ x (headReadAtCut r y k)

theorem healedHeadCovers_iff {y : V} {k : Nat} {x : Node} : HealedHeadCovers r y k x ↔
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    RunExtends r x ⟨Φ.F.root, .pending⟩ ∨ Extends Φ x (headReadAtCut r y k) := Iff.rfl

open Family Goldilocks in
open Classical in
/-- Carry a stored lock above `x` across a reader's event interval, or stop when the finalized
floor covers `x`. The witness keeps its slot, fast flag and expiry, not necessarily its target.
The one-call retention premise is local to the erased AC frame and is needed only in events
whose post-event floor does not cover `x`. -/
theorem floor_or_stored_lock_of_retention (clean : CleanRun r) {y : V} {i k : Nat}
    (hik : i ≤ k) (hk : HonestCut r y k) {x : Node} {seed : Lock}
    (hseed : seed ∈ (Reads.atCut r y i).node.ac.locks) (hx : RunExtends r x seed.target)
    (calls : ∀ j, i ≤ j → j < k →
      ¬ RunExtends r x ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩ →
      ∀ (p : Nat) (e : LogEntry (params (Reads.atCut r y j))), (eventLog r y j)[p]? = some e →
      ∀ ℓ : ACLabel (epbsAC (params (Reads.atCut r y j))), e.cut = .ac ℓ →
      ∀ z, {seed with target := z} ∈ e.acPre.locks → RunExtends r x z →
        ∃ w, {seed with target := w} ∈ e.acPost.locks ∧ Extends (eraseFrame ℓ.frame) x w) :
    RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ ∨
      ∃ z, {seed with target := z} ∈ (Reads.atCut r y k).node.ac.locks ∧ RunExtends r x z := by
  let retained (ls : List Lock) := ∃ z, {seed with target := z} ∈ ls ∧ RunExtends r x z
  have carry (j : Nat) (hij : i ≤ j) (hjk : j ≤ k) :
      RunExtends r x ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
        retained (Reads.atCut r y j).node.ac.locks := by
    induction j, hij using Nat.le_induction with
    | base => exact Or.inr ⟨seed.target, hseed, hx⟩
    | succ j hij ih =>
      have hj := honestCut_of_le clean.1 hjk hk
      rcases ih (Nat.le_of_succ_le hjk) with hF | h0
      · exact Or.inl (runExtends_trans hF
          (finalized_pending_runExtends clean.1 clean.2 (Nat.le_succ j) hj))
      by_cases hF : RunExtends r x ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩
      · exact Or.inl hF
      refine Or.inr (eventLog_locks_forward (P := fun _ => retained) h0 ?_).1
      intro p e he hpre
      have hm := List.mem_of_getElem? he
      cases hc : e.cut with
      | fg f => rw [eventLog_fg_locks hm hc]; exact hpre
      | ac ℓ =>
        obtain ⟨z, hz, hxz⟩ := hpre
        obtain ⟨w, hw, hxw⟩ := calls j hij (by omega) hF p e he ℓ hc z hz hxz
        rw [acCall_frame_eq_replay he hc] at hxw
        have hr := reachable_fgBeforeCall (r := r) y j p
        let st := fgBeforeCall r y j p
        have hsub : st.tree ⊆ HonestBlocks r := fun _ h =>
          store_subset_honestBlocks clean.1 hj.1 hj.2 ((fgBeforeCall_tree_bounds y j p).2 h)
        have hFr := (Store.cache_invariants _ _ _ _ hr).1
        exact ⟨w, hw, st.F, hsub hFr, extends_of_erase (Ψ := st.toFrame) (fun _ h => hsub h.1) hxw⟩
  exact carry k hik le_rfl

open Family Goldilocks in
/-- An unexpired stored lock anchors a prefix in the read domain. The store invariant
and the prefix's domain put the lock target in the current frame. No quorum in the
read view is required. -/
theorem healedAnchor_of_stored_lock (clean : CleanRun r) {y : V} {k : Nat}
    (hk : HonestCut r y k) {x : Node} {l : Lock}
    (hl : l ∈ (Reads.atCut r y k).node.ac.locks) (hx : RunExtends r x l.target)
    (hexp : (params (Reads.atCut r y k)).slot (Reads.atCut r y k).time ≤ l.expiry)
    (hdom : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      AC.domain (params L) L.node.ac Φ Φ.tree x) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    Extends Φ x (AC.anchor (params L) L.node.ac Φ L.time) := by
  let L := Reads.atCut r y k
  have hchain := AC.nodeChain_iff.mp (nodeChain_atCut r y k)
  have hsub : L.node.fg.tree ⊆ HonestBlocks r := store_subset_honestBlocks clean.1 hk.1 hk.2
  have ⟨X, hX, hXr, _⟩ := hdom
  obtain ⟨Z, hZ, hZr⟩ := hchain.2.2.1 _ hl
  have hZΦ : Z ∈ L.node.fg.toFrame.tree := ⟨hZ, hX.1.2.trans (store_anc_of_honest_anc
    (honestBlocks_coherent clean) hsub (honest_anc_of_runExtends clean.1 clean.2 hx
      (hsub hX.1.1) hXr (hsub hZ) hZr) hZ)⟩
  exact readAnchor_extends_of_stored_lock ⟨hdom, hl, hexp, ⟨Z, hZΦ, hZr⟩,
    extends_of_erase subset_rfl (runExtends_to_frame clean.1 clean.2 (L := L) hchain.1 hsub
      ⟨X, hX.1, hXr⟩ ⟨Z, hZΦ, hZr⟩ hx)⟩

open Family Goldilocks in
/-- Replay through the first batch after the writer's slot requires no ballot opposition
evidence. Each call only needs a domain point between the carried prefix and the lock;
the read uses the carried prefix itself to reach its anchor. -/
theorem healedAnchor_of_recent_lock (clean : CleanRun r) {y : V} {i k : Nat}
    (hik : i ≤ k) (hk : HonestCut r y k) {x : Node} {seed : Lock}
    (hseed : seed ∈ (Reads.atCut r y i).node.ac.locks)
    (hx : RunExtends r x seed.target)
    (expiry : (params (Reads.atCut r y k)).slot (r.2.cutTime k) ≤ seed.expiry)
    (batch : (params (Reads.atCut r y k)).slot (r.2.cutTime k) ≤ seed.slot + 1)
    (calls : ∀ j, i ≤ j → j < k →
      ¬ RunExtends r x ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩ →
      ∀ (p : Nat) (e : LogEntry (params (Reads.atCut r y j))), (eventLog r y j)[p]? = some e →
      ∀ ℓ : ACLabel (epbsAC (params (Reads.atCut r y j))), e.cut = .ac ℓ →
      ∀ z, { seed with target := z } ∈ e.acPre.locks → RunExtends r x z →
        let E := eraseFrame ℓ.frame
        let sp := params (Reads.atCut r y j)
        ∃ a, Extends E x a ∧ Extends E a z ∧ AC.domain sp e.acPre E E.tree a)
    (live : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      ∀ z, { seed with target := z } ∈ L.node.ac.locks → RunExtends r x z →
        AC.domain (params L) L.node.ac Φ Φ.tree x) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    RunExtends r x ⟨Φ.F.root, .pending⟩ ∨
      Extends Φ x (AC.anchor (params L) L.node.ac Φ L.time) := by
  have retained := floor_or_stored_lock_of_retention clean hik hk hseed hx
  suffices h : _ by
    rcases retained h with hF | ⟨z, hz, hxz⟩
    · exact Or.inl hF
    exact Or.inr (healedAnchor_of_stored_lock clean hk hz hxz
      ((params_slot_mono (Reads.atCut r y k)
        (key_time_queuedHeads r clean.1 y hk.1).2.2.1).trans expiry) (live z hz hxz))
  intro j hij hjk hnf p e he ℓ hc z hz hxz
  obtain ⟨a, hxa, haz, hd⟩ := calls j hij hjk hnf p e he ℓ hc z hz hxz
  have hFrame := acCall_frame_eq_replay he hc
  have hfloor : Extends (eraseFrame ℓ.frame) ⟨(eraseFrame ℓ.frame).F.root, .pending⟩ a := by
    have hbound := (AC.nodeChain_iff.mp (nodeChain_atCut r y (j + 1))).2.1
    have hmono := (fgBeforeCall_tree_bounds (r := r) y j p).2
    obtain ⟨C, hC, hCr, _⟩ := hd
    rw [hFrame] at hC ⊢
    exact AC.erase_anchored (boundTree_iff.mpr fun C hC P hP =>
      boundTree_iff.mp hbound C (hmono hC) P (hmono hP)) a ⟨C, hC.1, hCr⟩
  have hσ := params_slot_mono (Reads.atCut r y j) (cutTime_le clean.1 (Nat.succ_le_of_lt hjk) hk.1)
  have hb : (params (Reads.atCut r y j)).slot (evtTime r j) ≤ seed.slot + 1 := hσ.trans batch
  obtain ⟨self, hstep⟩ := eventLog_ac_step r clean.1 (List.mem_of_getElem? he) hc
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hf := congrArg eraseFrame hFrame.symm
  have h := AC.step_keeps_armed_lock (pre := e.acPre) (t := evtTime r j) self ℓ.call
    (hf ▸ AC.erase_finite hr) (hf ▸ AC.erase_injOn hr) (hf ▸ AC.erase_F_mem hr) hfloor hd hz
    (hσ.trans expiry) haz (fun _ _ h => by
      change seed.slot < (params (Reads.atCut r y j)).slot (evtTime r j) - 1 at h
      omega)
  rw [hstep] at h
  obtain ⟨w, haw, hw⟩ := h
  exact ⟨w, hw, hxa.trans haw⟩

/-- Compare the earlier tip with a reader lock by following it back to a member
of the healed family (`healedTip_covered`).
Only locks written at or before the confirmation base need a separate carrier. -/
theorem readTip_comparable_of_lock_origin (clean : CleanRun r) {g aR b d z : Time}
    {u : Nat}
    (drained : DrainedFrom r g rh aR u z) (status : EffStatusCarried r (ResetSources r g rh z) z)
    (carry : CarriedOn r g rh z b z (fun _ _ => True))
    (same : SameSlotConfirmationsComparable r b z (fun _ _ => True))
    (pre : PreBaseTipCovered r g rh b z d (fun _ _ => True))
    {y : V} {j k : Nat} (hjk : j ≤ k) (hj : ReadyCut r y j) (hk : HonestCut r y k)
    (hd : d < r.2.cutTime j) (hkz : r.2.cutTime k ≤ z)
    {l : Lock} {i p : Nat} {w : Node} (hik : i < k)
    (write : ConfirmedEventAt r y i p w l.slot) (hlw : RunExtends r l.target w)
    (old : evtTime r i ≤ b → ∃ q, HealedQ r g rh b z (fun _ _ => True) q ∧
      RunExtends r l.target q) :
    CompatibleNodes r (confirmedReadAtCut r y j) l.target := by
  have : Nonempty V := ⟨y⟩
  have hcarrier : ∃ q, HealedQ r g rh b z (fun _ _ => True) q ∧ RunExtends r l.target q := by
    by_cases hb : b < evtTime r i
    · exact ⟨w, healedQ_iff.mpr (Or.inr (confRecord_iff.mpr ⟨y, i, p, l.slot, write, hb,
        (cutTime_le clean.1 (Nat.succ_le_of_lt hik) hk.1).trans hkz,
        (honestCut_of_le clean.1 hik hk).2, trivial⟩)), hlw⟩
    · exact old (le_of_not_gt hb)
  obtain ⟨q, hq, hxq⟩ := healedTip_covered clean.1 clean.2 drained
    (fun _ _ _ _ _ _ _ _ _ => trivial) pre hj hd ((cutTime_le clean.1 hjk hk.1).trans hkz)
  obtain ⟨q', hq', hlq'⟩ := hcarrier
  apply nodesComparable_iff.mp
  rcases healedQ_compatible clean.1 clean.2 drained status carry same hq hq' with hqq' | hq'q
  · exact nodesComparable_of_common clean.1 clean.2 (runExtends_trans hxq hqq') hlq'
  · exact nodesComparable_of_common clean.1 clean.2 hxq (runExtends_trans hlq' hq'q)

/-- Opening protection supplies a healed carrier for the opening itself, even when its
batch-end floor already covers the opening. The carrier, not the opening, is in `HealedQ`. -/
theorem opening_carrier_of_batch_protection (clean : CleanRun r) {g aR z : Time}
    {B : Beacon (Fintype.card V)} (drained : DrainedFrom r g rh aR B.slot z)
    (hB : B ∈ HonestBlocks r) {y : V} (hdz : slotStart r B.slot + 6 * r.1.ΔAC ≤ z)
    (ready : ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC)) :
    let d := slotStart r B.slot + 6 * r.1.ΔAC
    ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut d) ⟨B.root, .pending⟩ →
    ∃ q, HealedQ r g rh (slotStart r B.slot - 1) z (fun _ _ => True) q ∧
      RunExtends r ⟨B.root, .pending⟩ q := by
  intro d hprotect
  have : Nonempty V := ⟨y⟩
  obtain ⟨hcut, ht⟩ := honestCut_endCut_of_readyRead ready
  have hz := ht.trans hdz
  rcases protectedPrefixAt_iff.mp hprotect with hfloor | ⟨-, hrecord, -⟩
  · obtain ⟨l, n, hl, hpath⟩ := effSourceOf_iff.mp
      (floor_refinedSource clean.1 clean.2 drained hcut.1 hcut.2 hz)
    exact ⟨effTarget r l, healedQ_iff.mpr (Or.inl (effSourceOf_iff.mpr
      ⟨l, n, hl, (by obtain ⟨F, hF, _⟩ := hpath; exact ⟨F, hF, .refl⟩)⟩)),
      runExtends_trans hfloor hpath⟩
  · have hrun := runExtends_of_honestCut clean.1 hcut hrecord
    exact ⟨_, preRecordCovered_iff.mp (preRecordCovered_of_drained clean.1 clean.2 drained hB)
      y _ hcut hz (fun _ hi => (cutTime_le clean.1 (Nat.succ_le_of_lt hi) hcut.1).trans ht)
      hrun, hrun⟩

/-- A lock traced to before the opening cannot be above the opening: the writer's
held target would then require the opening's slot to have started already. -/
theorem prebase_lock_below_opening (clean : CleanRun r) {B : Beacon (Fintype.card V)}
    (hB : B ∈ HonestBlocks r) {y : V} {i : Nat} (hi : i < r.2.events.length)
    (hon : r.2.point.HonestAt y (evtTime r i)) (early : evtTime r i < slotStart r B.slot)
    {l L : Lock} (hL : L ∈ (Reads.atCut r y (i + 1)).node.ac.locks)
    (origin : RunExtends r l.target L.target)
    (cmp : CompatibleNodes r ⟨B.root, .pending⟩ l.target) :
    RunExtends r l.target ⟨B.root, .pending⟩ := by
  refine cmp.resolve_left fun h => early.not_ge ?_
  obtain ⟨C, hC, hCr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (i + 1))).2.2.1 L hL
  have hBC := ((honest_anc_of_runExtends clean.1 clean.2 (runExtends_trans h origin) hB rfl
    (store_subset_honestBlocks clean.1 (Nat.succ_le_of_lt hi) hon hC) hCr).slot_le
      (honestBlocks_coherent clean)).1
  exact (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y (i + 1)))
    (evtTime_bounds clean.1 hi).1 (B.slot : Int)).mpr
    (by exact_mod_cast hBC.trans (store_slot_le clean.1 y hi le_rfl hC))

/-- A prefix of the raw head need not lie below the anchor. Comparability of
the intervening writes preserves the record independently of that head path. -/
theorem node_forward_of_comparable_writes (hclean : CleanRun r) {y : V} {j k : Nat} {x : Node}
    (hjk : j ≤ k) (hk : HonestCut r y k)
    (seed : RunExtends r x (Reads.atCut r y j).node.ac.latestConfirmed ∨
      RunExtends r x ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (hcmp : ∀ i, j ≤ i → i < k → ∀ p a, ConfirmedEvent r y i p a → NodesComparable r x a)
    (head : HealedHeadCovers r y k x) : RunExtends r x (confirmedReadAtCut r y k) := by
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  let F : Node := ⟨Φ.F.root, .pending⟩
  obtain ⟨finite, root, hF⟩ := raw_frame r y k
  have floor (h : RunExtends r x F) : RunExtends r x (confirmedReadAtCut r y k) :=
    source_extends_confirmed_of_honestCut hclean.1 hk (Or.inl h)
  rcases healedHeadCovers_iff.mp head with h | hhead
  · exact floor h
  rcases recordOrF_mono_of_compat hclean.1 hclean.2 hjk hk seed hcmp with hrec | hfin
  · have hb := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).2.1
    have hFh : Extends Φ F (headReadAtCut r y k) :=
      (anchored_of_bound (Φ := Φ) (fun C hC => Goldilocks.Anc.restrict .refl hC.2)
        (boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hb C hC.1 P hP.1)
        (AC.anchor_root hF)).trans (outputHead_extends_anchor hF)
    rcases recordCover_frame hclean.1 hclean.2 hk (Or.inr hrec)
        (nodesComparable_of_common hclean.1 hclean.2 (runExtends_of_honestCut hclean.1 hk hhead)
          (runExtends_of_honestCut hclean.1 hk hFh))
        (record_held_atCut hclean.1 y k) with h | ⟨hxF, hxrec⟩
    · exact floor h
    classical
    let good := fun n => Extends Φ F n ∧ Extends Φ n L.node.ac.latestConfirmed ∧
      Extends Φ n (headReadAtCut r y k)
    have hx : good x := ⟨hxF, hxrec, hhead⟩
    obtain ⟨m, hm⟩ := Confirmation.deepest_exists finite hx
      (fun _ h => root_of_extends ⟨Φ.F, hF, rfl⟩ h.1)
    have heq : confirmedReadAtCut r y k = m := by
      change (Confirmation.deepest Φ good).getD F = m
      rw [hm]; rfl
    rw [heq]
    exact runExtends_of_honestCut hclean.1 hk (Confirmation.extends_deepest finite root hm hx
      (extends_total root hhead (Confirmation.deepest_spec hm).1.2.2))
  · exact floor hfin

/-- Forward transport seeded by the earlier confirmed read's record or floor. -/
theorem confirmed_forward_of_comparable_writes (hclean : CleanRun r) {y : V} {j k : Nat}
    (hjk : j ≤ k) (hk : HonestCut r y k)
    (hcmp : ∀ i, j ≤ i → i < k → ∀ p x, ConfirmedEvent r y i p x →
      NodesComparable r (confirmedReadAtCut r y j) x)
    (head : HealedHeadCovers r y k (confirmedReadAtCut r y j)) :
    RunExtends r (confirmedReadAtCut r y j) (confirmedReadAtCut r y k) := by
  have hj := honestCut_of_le hclean.1 hjk hk
  refine node_forward_of_comparable_writes hclean hjk hk ?_ hcmp head
  rcases (confirmedReadAtCut_record_or_floor r y j).2 with h | h
  · exact Or.inr (runExtends_of_honestCut hclean.1 hj (h ▸ .refl))
  · exact Or.inl (runExtends_of_honestCut hclean.1 hj h)

/-- A drain at `u` gives `max g 0 + 10Δ < ts u` (the drained slot is `2k + 8` past the GST's). -/
theorem gst_margin_of_drained {g aR z : Time} {u : Nat} (hD : DrainedFrom r g rh aR u z) :
    max g 0 + 10 * r.1.ΔAC < slotStart r u := by
  have hΔ := r.1.ΔAC_pos
  have hgk := gstSlot_add_le_of_drained hD
  have hk := ep.two_le_k
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  have hlt := Int.lt_ediv_add_one_mul_self (max g 0) hL
  have hq := Int.toNat_of_nonneg (Int.ediv_nonneg (le_max_right g 0) hL.le)
  have hslot : (((max g 0 / (4 * r.1.ΔAC)).toNat : Nat) : Time) + 2 * ep.k + 8 ≤ u := by
    exact_mod_cast hgk
  have hkt : (2 : Time) ≤ ep.k := by exact_mod_cast hk
  rw [hq] at hslot
  change max g 0 + 10 * r.1.ΔAC < 4 * r.1.ΔAC * (u : Time)
  linarith [mul_le_mul_of_nonneg_left
    (show max g 0 / (4 * r.1.ΔAC) + 4 ≤ (u : Time) by linarith) hL.le]

/-- The three conclusions of `HealthyReadPoint.healed`, using `ts(B.slot) − 1` as the base of
the confirmation family (after `max g 0 + 10Δ` by the drain), so that every record above the
opening is a post-base confirmation output; a record written at or before the base uses the
pre-base input. The same raw-head coverage condition serves both forward reads and
the opening prefix; opening confirmation transport is supplied separately. -/
theorem healed_read_of_healedQ (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedFrom r g rh aR B.slot z) :
    let d := slotStart r B.slot + 6 * r.1.ΔAC
    PreBaseTipCovered r g rh (slotStart r B.slot - 1) z d (fun _ _ => True) →
    ((∀ y j k, j ≤ k → d < r.2.cutTime j → r.2.cutTime k ≤ z →
      ReadyCut r y j → ReadyCut r y k →
      confirmedReadAtCut r y j ≠ ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ →
      HealedHeadCovers r y k (confirmedReadAtCut r y j)) ∧
      (∀ y t, d ≤ t → t ≤ z → ReadyRead ep r y t →
        HealedHeadCovers r y (((epbsSystem ep V).trace r).endCut t) ⟨B.root, .pending⟩)) →
    (∀ y t, d ≤ t → t ≤ z → ReadyRead ep r y t →
      HealedHeadCovers r y (((epbsSystem ep V).trace r).endCut t) ⟨B.root, .pending⟩ →
      RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y t)) →
    (∀ y w j k, evtTime r i + 6 * r.1.ΔAC < r.2.cutTime j →
      evtTime r i + 6 * r.1.ΔAC < r.2.cutTime k → r.2.cutTime j ≤ z → r.2.cutTime k ≤ z →
      ReadyCut r y j → ReadyCut r w k →
      CompatibleNodes r (confirmedReadAtCut r y j) (confirmedReadAtCut r w k)) ∧
    (∀ y j k, j ≤ k → evtTime r i + 6 * r.1.ΔAC < r.2.cutTime j → r.2.cutTime k ≤ z →
      ReadyCut r y j → ReadyCut r y k →
      RunExtends r (confirmedReadAtCut r y j) (confirmedReadAtCut r y k)) ∧
    ∀ y t, evtTime r i + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
      RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y t) := by
  intro d pre head opening
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  have htime := proposed_evtTime hB.1
  have hslotMargin : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot := by
    simpa only [htime] using margin
  have hb : max g 0 + 10 * r.1.ΔAC ≤ slotStart r B.slot - 1 :=
    Int.le_sub_one_of_lt (gst_margin_of_drained hD)
  have hbu : 4 * r.1.ΔAC * B.slot ≤ slotStart r B.slot - 1 + 1 := by
    rw [sub_add_cancel]; rfl
  have hbd : slotStart r B.slot - 1 ≤ d := by
    dsimp only [d]
    linarith only [r.1.ΔAC_pos]
  have hdz : d ≤ z := by simpa only [htime] using deadline
  have hmargin : g + 6 * r.1.ΔAC ≤ slotStart r B.slot - 1 := by
    linarith only [le_max_left g 0, r.1.ΔAC_pos, hb]
  refine ⟨?_, ?_, ?_⟩
  · intro y w j k hj hk hjz hkz hy hw
    rw [htime] at hj hk
    exact healedReads_compatible_drained hclean.1 hclean.2 hD hb hbu hbd hdz pre
      hy hw hj hk hjz hkz
  · intro y j k hjk hj hkz hy hk
    rw [htime] at hj
    have hon : HonestCut r y k := ⟨hk.1, hk.2.1⟩
    by_cases hf : confirmedReadAtCut r y j = ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩
    · apply source_extends_confirmed_of_honestCut hclean.1 hon
      rw [hf]
      exact Or.inl (finalized_pending_runExtends hclean.1 hclean.2 hjk hon)
    have carried := carriedOn_confLock_drained hclean.1 hclean.2 hD hb hbu
    have same := sameSlotConfirmationsComparable_of_drained hclean.1 hclean.2 hD hmargin
      (fun _ _ => True)
    exact confirmed_forward_of_comparable_writes hclean hjk hon
      (confirmedEvents_comparable_of_healedQ hclean.1 hclean.2 hD
        (effStatusCarried_of_drained hclean.1 hclean.2 hD)
        (confirmationCarried_iff.mpr (carried.mono hbd le_rfl)) (carried.mono le_rfl hdz) same
        (fun _ _ _ _ _ _ _ _ _ => trivial) pre hbd hjk hy hk hj hkz)
      (head.1 y j k hjk hj hkz hy hk hf)
  · intro y t ht hz hy
    have hdt : d ≤ t := by simpa only [htime] using ht
    exact opening y t hdt hz hy (head.2 y t hdt hz hy)

end Consensus.EpbsGoldilocks

end
