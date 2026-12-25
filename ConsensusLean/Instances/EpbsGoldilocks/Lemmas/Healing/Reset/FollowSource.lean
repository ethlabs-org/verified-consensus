module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.AfterReset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowDescendant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.MergedSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # The source lock of a report

A report returns the deepest domain node below some live fast lock of its reporter (`toFG`,
`Spec/AC.lean`). Its raw source therefore lies below a held block named by a live fast lock whose
slot is at most two before the report's slot: the lock whose carry makes later proposals extend the
report. -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks

/-- **The source lock of a report.** The raw source `R` of a logged report lies below a block
of the report's frame named by a live fast lock of the reporter's pre-call AC state, of slot
at least the report's slot minus two. -/
theorem report_source_lock {y : V} {j p : Nat} {Φ : Frame (Fintype.card V)}
    {E : Beacon (Fintype.card V)} (hrep : ReportEntry r y j p Φ E)
    {R : Beacon (Fintype.card V)} (hR : R ∈ Φ.tree) (hRE : eraseBlock R = E) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ e, (eventLog r y j)[p]? = some e ∧
      ∃ l ∈ AC.live sp (eraseState e.acPre) (eraseFrame Φ) (evtTime r j), l.fast ∧
        sp.slot (evtTime r j) ≤ l.slot + 2 ∧
        ∃ L ∈ Φ.tree, L.root = l.target.root ∧ Φ.Anc R L := by
  intro sp
  obtain ⟨e, he, ℓ, hc, hcall, rfl, hsrc⟩ := hrep
  refine ⟨e, he, ?_⟩
  have hfr := report_frame_eq_replay he hc hcall
  have hreach := reachable_fgBeforeCall (r := r) y j p
  have hinjΦ : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) ℓ.frame.tree := by
    rw [hfr]
    exact (Store.accepted_tree _ _ _ _ hreach).2.1.1.mono fun _ h => h.1
  have hinjΨ : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (eraseFrame ℓ.frame).tree :=
    hfr ▸ AC.erase_injOn hreach
  dsimp only [epbsAC] at hsrc
  split at hsrc
  swap
  · cases hsrc
  obtain ⟨m, hm, hmE⟩ := Option.map_eq_some_iff.mp hsrc
  obtain ⟨⟨X, hX, hXr, -⟩, l, hl, hlf, hls, hml⟩ := (Confirmation.deepest_spec hm).1
  have hbs := AC.beacon_spec (sp := sp) (Φ := eraseFrame ℓ.frame) ⟨X, hX.1, hXr⟩
  have hRm : (eraseBlock R).root = m.root := by
    rw [hRE, ← hmE]; exact hbs.2
  have hmR : m = ⟨(eraseBlock R).root, m.status⟩ := by rw [hRm]
  rw [hmR] at hml
  obtain ⟨C, hC, hCr, hRC⟩ := anc_of_extends hinjΨ ⟨R, hR, rfl⟩ hml
  obtain ⟨L, hL, hLC, hRL⟩ := anc_of_anc_erase hinjΦ hR hRC
  exact ⟨l, hl, hlf, hls, L, hL, (congrArg Block.root hLC).trans hCr, hRL⟩

/-- Moving a live lock in the current domain preserves its slot and fast bit and puts its
beacon below the stored lock's beacon. This transfer needs no agreement on the payload status
used by a later walk. -/
private theorem liveLock_below_stored {y : V} {j p : Nat} {t : Time}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {l : Lock} (hl : l ∈ AC.live (Family.params (Reads.atCut r y j)) (eraseState e.acPre)
      (eraseFrame (fgBeforeCall r y j p).toFrame) t)
    {L : Beacon (Fintype.card V)} (hL : L ∈ (fgBeforeCall r y j p).toFrame.tree)
    (hLr : L.root = l.target.root) :
    ∃ m ∈ e.acPre.locks, m.slot = l.slot ∧ m.fast = l.fast ∧
      ∃ P ∈ (fgBeforeCall r y j p).toFrame.tree, P.root = m.target.root ∧
        (fgBeforeCall r y j p).toFrame.Anc L P := by
  obtain ⟨m, hm, _, _, hslot, hfast, _, _, hbelow⟩ := AC.mem_live hl
  have hr := reachable_fgBeforeCall (r := r) y j p
  have htarget : l.target = ⟨(eraseBlock L).root, l.target.status⟩ := by
    rw [show (eraseBlock L).root = _ from hLr]
  rw [htarget] at hbelow
  obtain ⟨C, _, hCr, hLC⟩ := anc_of_extends (AC.erase_injOn hr) ⟨L, hL, rfl⟩ hbelow
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root)
      (fgBeforeCall r y j p).toFrame.tree :=
    (Store.accepted_tree _ _ _ _ hr).2.1.1.mono fun _ h => h.1
  obtain ⟨P, hP, hPC, hLP⟩ := anc_of_anc_erase hinj hL hLC
  exact ⟨m, hm, hslot.symm, hfast.symm, P, hP, (congrArg Block.root hPC).trans hCr, hLP⟩

/-- A report reads a joint lock at its attest duty, not necessarily a lock already present
at the pre-event cut. The report's block is below the stored target even when `live` clips it. -/
theorem report_jointLock (hv : (epbsSystem ep V).Valid r)
    {y : V} {j p : Nat} {Φ : Frame (Fintype.card V)} {E R : Beacon (Fintype.card V)}
    (hrep : ReportEntry r y j p Φ E) (hy : r.2.point.HonestAt y (evtTime r j))
    (hR : R ∈ Φ.tree) (hRE : eraseBlock R = E) :
    ∃ l, JointLock r ((Family.params (Reads.atCut r y j)).slot (evtTime r j) - 2) l (j + 1) ∧
      ∃ L ∈ (fgBeforeCall r y j p).tree, L.root = l.target.root ∧
        Anc (HonestBlocks r) R L := by
  obtain ⟨e, he, l', hl', hf', hs, L', hL', hLr', hRL'⟩ := report_source_lock hrep hR hRE
  obtain ⟨e₀, he₀, ℓ, hc, hcall, rfl, -⟩ := id hrep
  obtain rfl : e₀ = e := Option.some.inj (he₀.symm.trans he)
  have hframe := report_frame_eq_replay he hc hcall
  have hj := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  rw [hframe] at hl' hL' hRL'
  obtain ⟨l, hl, hsl, hfl, L, hL, hLr, hLL⟩ := liveLock_below_stored hl' hL' hLr'
  obtain ⟨t, pre, e', hev, hw, hds, _, he', hepre⟩ := report_acPre_tickPre hrep
  obtain rfl : e' = e₀ := Option.some.inj (he'.symm.trans he)
  have ht : evtTime r j = t := evtTime_of_getElem hev
  refine ⟨l, jointLock_iff.mpr (Or.inr
    ⟨y, j, t, pre, [.retry], rfl, hev, hw, hds, ht ▸ hy, ?_, hfl.trans hf', by omega⟩),
    L, hL.1, hLr, Anc.mono (fun X hX => fgBeforeCall_honestBlocks hv hj hy hX.1) (hRL'.trans hLL)⟩
  have hpre : e'.acPre = (Family.tickPre r y j t pre).1.st.node.ac := by
    erw [Family.tickPre_eq r y j t pre]
    exact hepre
  exact hpre ▸ hl

/-- **The fast-lock carry in a frame window** (named input; stock
`RegularTransfer.lean:244`, `regular_later_heads_at`, second clause). In a warm frame window,
every honest proposal at least two slots after an honest cut holding a live fast lock of slot
at least that cut's slot minus two extends the held block that the lock names. The offset is
from the cut's slot, which is at least the lock's slot, so this is weaker than stock's
`l.slot + 2` for a lock first held in the slot after its own (a regular fast lock). To be
supplied from the joint carry in its pre-reset form. -/
def WindowFastCarry (r : (epbsSystem ep V).Run) (g b : Time) (s₀ N M : Nat) (top : Prop)
    (J : Beacon (Fintype.card V)) : Prop :=
  RunHealthy r g → NetService r g b → CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon →
  FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
  max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
  ∀ y j p e, r.2.point.HonestAt y (evtTime r j) → (eventLog r y j)[p]? = some e →
  slotStart r (s₀ + 2 * ep.k) ≤ evtTime r j → evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC →
  ∀ l ∈ AC.live (Family.params (Reads.atCut r y j)) (eraseState e.acPre)
    (eraseFrame (fgBeforeCall r y j p).toFrame) (evtTime r j), l.fast →
  (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.slot + 2 →
  ∀ L ∈ HonestBlocks r, L.root = l.target.root →
  ∀ w k q e' ℓ, r.2.point.HonestAt w (evtTime r k) →
  (eventLog r w k)[q]? = some e' → e'.cut = .ac ℓ → ℓ.call = .proposal →
  ℓ.frame = (fgBeforeCall r w k q).toFrame →
  ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
    e'.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
  slotStart r ((Family.params (Reads.atCut r y j)).slot (evtTime r j) + 2) ≤ evtTime r k →
  evtTime r k ≤ slotStart r N →
  ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
    Goldilocks.Anc (HonestBlocks r) L D

/-- A fast lock in any honest logged pre-state has a same-slot writing tally, including when
the write occurred in an earlier call of the enclosing event. -/
theorem entry_fastLock_writer (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    (hy : r.2.point.HonestAt y (evtTime r j))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {l : Lock} (hl : l ∈ e.acPre.locks) (hf : l.fast = true) :
    ∃ v k q x, WrittenBy r l (j + 1) v k q x ∧ FastWriter r l v k q := by
  have hj := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  let Good (ls : List Lock) := ∀ l ∈ ls, l.fast = true →
    ∃ v k q x, WrittenBy r l (j + 1) v k q x ∧ FastWriter r l v k q
  have down {a b : Lock} (hs : a.slot = b.slot) (hf' : a.fast = b.fast)
      (hx : RunExtends r a.target b.target) :
      (∃ v k q x, WrittenBy r b (j + 1) v k q x ∧ FastWriter r b v k q) →
        ∃ v k q x, WrittenBy r a (j + 1) v k q x ∧ FastWriter r a v k q := by
    rintro ⟨v, k, q, x, hw, hfast⟩
    obtain ⟨hk, hkl, hvh, hq, hqs, hp, hc, hbx⟩ := writtenBy_iff.mp hw
    refine ⟨v, k, q, x, writtenBy_iff.mpr ⟨hk, hkl, hvh, hq, hqs.trans hs.symm, hp, hc,
      runExtends_trans hx hbx⟩, fastWriter_iff.mpr fun hkind hfa => ?_⟩
    obtain ⟨f, x', hbf, hfx, hc', hh, hB, hn⟩ := fastWriter_iff.mp hfast hkind (hf'.symm ▸ hfa)
    exact ⟨f, x', runExtends_trans hx hbf, hfx, hc', hh, hB, hn⟩
  have h0 : Good (Reads.atCut r y j).node.ac.locks := by
    intro a ha _
    have hcut : r.2.point.HonestAt y (r.2.cutTime j) :=
      fun hbad => hy (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hj) hbad)
    obtain ⟨v, k, q, x, hw, _, hfast⟩ := lock_writer_atCut_fast hv hj.le hcut ha
    obtain ⟨hk, hkl, hvh, hq, hs, hp, hc, hx⟩ := writtenBy_iff.mp hw
    exact ⟨v, k, q, x, writtenBy_iff.mpr ⟨hk.trans (Nat.lt_succ_self j), hkl, hvh, hq,
      hs, hp, hc, hx⟩, hfast⟩
  have hstep (i : Nat) (en : LogEntry (Family.params (Reads.atCut r y j)))
      (hi : (eventLog r y j)[i]? = some en) (ih : Good en.acPre.locks) : Good en.acPost.locks := by
    have hmem := List.mem_of_getElem? hi
    cases hc : en.cut with
    | fg f => rw [eventLog_fg_locks hmem hc]; exact ih
    | ac ℓ =>
      obtain ⟨self, hr⟩ := eventLog_ac_step r hv hmem hc
      by_cases hres : ℓ.call = .restart
      · rw [hres] at hr
        rw [← congrArg (fun z => z.1.locks) hr]
        exact ih
      have hfr := acCall_frame_eq_replay hi hc
      let st := fgBeforeCall r y j i
      have hb : BoundTree st.tree := by
        have hN := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
        have hsub := (fgBeforeCall_tree_bounds (r := r) y j i).2
        exact boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hN C (hsub hC) P (hsub hP)
      have lift {a b : Node} (hx : Extends (eraseFrame ℓ.frame) a b) : RunExtends r a b := by
        have hsub := fgBeforeCall_honestBlocks hv hj hy (p := i)
        have hF := (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y j i)).1
        exact ⟨st.F, hsub hF, extends_of_erase (Ψ := st.toFrame) (fun _ h => hsub h.1)
          (hfr ▸ hx)⟩
      have hwrite := Compat.writeStep_step (t := evtTime r j) (AC.erase_anchored hb)
        (congrArg eraseFrame hfr.symm) en.acPre self ℓ.call hres
      rw [hr] at hwrite
      obtain ⟨_, qs, hqs, hw⟩ := Compat.writeStep_iff.mp hwrite
      intro a ha hfa
      rcases hw a ha with ⟨b, hb', hfb, hsb, hx, -⟩ | ⟨q, hq, hqf, hqa, _, hw', hfast, hpool⟩
      · exact down hsb.symm hfb.symm (lift (hfr.symm ▸ hx)) (ih b hb' (hfb.trans hfa))
      · have hq' : q ∈ Reads.talliesAt r y j := (mem_talliesAt_iff hv).mpr ⟨i, en, hi, by
          rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left]
          exact hq⟩
        obtain ⟨x, hx, hcx⟩ := Compat.writes_iff.mp hw'
        have hpooled : ReadPooled r y j q := readPooled_iff.mpr fun c hc => by
          obtain ⟨hs, u, hu⟩ := hpool c hc
          exact ⟨hs, u, entry_heads_cut hv y hmem _ hu⟩
        have hEq : q.frame = eraseFrame ℓ.frame := hqf.trans (congrArg eraseFrame hfr.symm)
        refine ⟨y, j, q, x, writtenBy_iff.mpr ⟨Nat.lt_succ_self j, hj, hy, hq', hqa, hpooled, hcx,
          lift (hEq ▸ hx)⟩, fastWriter_iff.mpr fun hk hf => ?_⟩
        obtain ⟨f, x', hf', hfx, hcx', hsc, hB, hne⟩ := Compat.fastWrites_iff.mp (hfast hk hf)
        exact ⟨f, x', lift (hEq ▸ hf'), hfx, hcx', hsc, hB, hne⟩
  exact (eventLog_locks_forward (P := fun _ => Good) h0 hstep).2 p e he l hl hf

open Classical in
/-- The writer of a fast lock gives a horizon-honest counted ballot of its slot, emitted no
later than the writing event. For a regular writer it is counted at the fast threshold, not
necessarily at the read's confirmation. -/
theorem fastWriter_countedBallot (hv : (epbsSystem ep V).Valid r)
    {l : Lock} {n k : Nat} {v : V} {q : Tally (Fintype.card V)} {x : Node}
    (hw : WrittenBy r l n v k q x) (hfast : FastWriter r l v k q) (hf : l.fast = true)
    (hhalf : 2 * ((r.2.sel (.c1 l.slot)).filter
        (fun i => ¬ r.2.point.HonestAt (r.2.key i) r.2.horizon)).card <
      min (Fintype.card V) ep.headSeats) :
    ∃ a i, i ≤ k ∧ EmittedAt r a i ∧ a.slot = l.slot ∧ RunExtends r l.target a.target ∧
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := by
  obtain ⟨_, hkl, hvh, hq, hqs, hp, hc, hx⟩ := writtenBy_iff.mp hw
  have hτ := (evtTime_bounds hv hkl).2
  have hhalf' := hqs.symm ▸ hhalf
  rcases Compat.confirms_iff.mp hc with ⟨hreg, _⟩ | ⟨hopt, _⟩
  · obtain ⟨f, _, hlf, _, _, hsc, _, _⟩ := fastWriter_iff.mp hfast hreg hf
    obtain ⟨S, hSc, _, hS⟩ := Compat.exists_score_set (D := q.heads) (P := Extends q.frame f)
    have hseat : S ⊆ r.2.sel (.c1 q.slot) := by
      intro i hi
      obtain ⟨a, ha, rfl, _, _, _⟩ := hS i hi
      exact hp.seated hv _ (Finset.mem_union_left _ ha)
    have hhalf'' : 2 * ((r.2.sel (.c1 q.slot)) ∩ (r.2.sel (.c1 q.slot)).filter
        (fun i => ¬ r.2.point.HonestAt (r.2.key i) r.2.horizon)).card <
        min (Fintype.card V) ep.headSeats := by
      rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    obtain ⟨i, hi, hbad⟩ := Compat.half_quorum_honest hseat (hSc ▸ hsc) hhalf''
    have hhon : r.2.point.HonestAt (r.2.key i) r.2.horizon :=
      fun hn => hbad (Finset.mem_filter.mpr ⟨hseat hi, fun hh => hh hn⟩)
    obtain ⟨a, ha, rfl, _, hfa, _⟩ := hS i hi
    obtain ⟨hs, _, hpool⟩ := readPooled_iff.mp hp a (Finset.mem_union_left _ ha)
    obtain ⟨i, hik, he⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hkl) hpool
      (fun hn => hhon (r.2.point.faultyAt_mono hτ hn))
    exact ⟨a, i, Nat.le_of_lt_succ hik, he, hs.trans hqs,
      runExtends_trans hlf (runExtends_of_tally hv hkl hvh hq hfa), hhon⟩
  · obtain ⟨hcard, hsup⟩ := optimistic_quorum hopt hc
    obtain ⟨a, i, hik, he, hs, hxa, _, hhon⟩ :=
      optimistic_supporter_emitted hv hkl hvh hq hopt hτ hhalf' hcard hsup
    exact ⟨a, i, hik, he, hs.trans hqs, runExtends_trans hx hxa, hhon⟩

/-- A written lock's slot starts no later than its writer's event. -/
theorem slotStart_le_of_writtenBy (hv : (epbsSystem ep V).Valid r) {l : Lock} {n k : Nat}
    {v : V} {q : Tally (Fintype.card V)} {x : Node} (hw : WrittenBy r l n v k q x) :
    slotStart r l.slot ≤ evtTime r k := by
  obtain ⟨-, hkl, -, hq, hqs, -, hc, -⟩ := writtenBy_iff.mp hw
  have hqt : q.time = evtTime r k :=
    (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) v k hkl q hq).1
  rw [← hqs]
  rcases Compat.confirms_iff.mp hc with ⟨hr, _⟩ | ⟨ho, _⟩
  · obtain ⟨_, _, _, -, A, hA, _⟩ := Family.regular_event hv v hq hr
    have hclock : q.time = 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC :=
      (AC.regTally_iff.mp hA).1
    unfold slotStart
    push_cast at hclock
    linarith only [hclock, hqt, r.1.ΔAC_pos]
  · have hqs' := (AC.optTally_iff.mp (Family.optimistic_event hv v hq ho)).1
    exact ((ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r v k))
      (hqt ▸ (evtTime_bounds hv hkl).1) q.slot).mpr (by rw [hqs'])).trans hqt.le

private def CastViableLine {n : Nat} (Φ : Frame n) (x : Node) : Prop :=
  ∃ W ∈ Φ.tree, W ∈ Φ.viableHeads ∧
    (W.root = x.root ∨ Extends Φ x ⟨W.root, .pending⟩)

private theorem castViableLine_of_resolved_domain {sp : Goldilocks.AC.ACParams}
    {A : State sp.n} {Φ : Frame sp.n} (hBound : BoundTree Φ.tree)
    {S : Set (Beacon sp.n)} (hS : S ⊆ Φ.tree) {x : Node} (hx : x.status ≠ .pending)
    (hd : AC.domain sp A Φ S x) : CastViableLine Φ x := by
  obtain ⟨B, hB, hBr, hp | ⟨_, hV | ⟨C, hC, hbind⟩⟩⟩ := hd
  · simp [hx] at hp
  · exact ⟨B, hS hB.1, hV, Or.inl hBr⟩
  · obtain ⟨hCS, -, W, hWS, hWV, hCW⟩ := hC
    have hstep : RefinedEdge Φ x ⟨C.root, .pending⟩ :=
      ⟨B, hS hB.1, hBr, Or.inr ⟨rfl, C, hS hCS, rfl, hbind⟩⟩
    exact ⟨W, hS hWS, hWV, Or.inr <|
      (Relation.ReflTransGen.single hstep).trans (extends_pending_of_anc_bound hBound hCW)⟩

open Classical in
/-- A chosen FULL or EMPTY status is in the walk's domain. -/
private theorem chooseStatus_resolved_domain {n : Nat} {Φ : Frame n} {a : Node} {s : Nat}
    {B : Beacon n} {H V : Declaration n Node} {P : PtcCount n} {d : Node → Prop}
    {held : Envelope n → Prop} {st : Status}
    (h : chooseStatus Φ a s B H P d held id V = st) (hst : st ≠ .pending) : d ⟨B.root, st⟩ := by
  cases st with
  | pending => exact absurd rfl hst
  | full => exact chooseStatus_full_mem_domain h
  | empty =>
    by_contra hn
    simp [chooseStatus, ForkChoice.olderStatus, hn] at h
    split_ifs at h

open Classical in
/-- The walk tip is at the floor or on a viable beacon line. If it is FULL, its
viable witness is at its own beacon or on its FULL side, from the anchor or the chosen status. -/
private theorem voter_tip_viable {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (hroot : Set.InjOn (fun B => B.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) (hBound : BoundTree Φ.tree) :
    let H := (AC.walk sp A Φ t false).2.1
    (∃ B, B.root = H.root ∧ (B = Φ.F ∨ B ∈ Φ.viableTree Φ.tree)) ∧
      (H.status ≠ .pending → CastViableLine Φ H) := by
  let a := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t false)) Φ t
  have hStart : (AC.beacon sp Φ a = Φ.F ∨ AC.beacon sp Φ a ∈ Φ.viableTree Φ.tree) ∧
      (a.status ≠ .pending → CastViableLine Φ ⟨(AC.beacon sp Φ a).root, a.status⟩) := by
    rcases AC.anchor_cases (sp := sp) (A := AC.unlock sp A Φ t (AC.views sp A Φ t false))
      (Φ := Φ) (t := t) with he | ⟨l, hl, he⟩
    · change a = ⟨Φ.F.root, .pending⟩ at he
      rw [he]
      exact ⟨Or.inl (beacon_of_root sp hroot hF rfl), by simp⟩
    · obtain ⟨_, _, _, _, _, _, _, hdom, -⟩ := AC.mem_live hl
      have hdom' := hdom
      obtain ⟨B, hB, hr, -⟩ := hdom'
      change l.target = a at he
      rw [← he, beacon_of_root sp hroot hB.1 hr]
      refine ⟨Or.inr hB, fun hf => ?_⟩
      have h := castViableLine_of_resolved_domain hBound Set.Subset.rfl hf hdom
      have hl : l.target = ⟨B.root, l.target.status⟩ := by rw [hr]
      rwa [hl] at h
  have walk (dom : Node → Prop)
      (hdom : ∀ x, dom x → ∃ S ⊆ Φ.tree, AC.domain sp A Φ S x) (fuel : Nat) (B : Beacon sp.n)
      (st : Status) (hB : B = Φ.F ∨ B ∈ Φ.viableTree Φ.tree)
      (hf : st ≠ .pending → CastViableLine Φ ⟨B.root, st⟩) :
      let H := headWalk Φ a (sp.slot t) (AC.views sp A Φ t false)
        (AC.splitCount sp A Φ (sp.slot t) false) (AC.views sp A Φ t false)
        dom A.holds id fuel B st
      (∃ C, C.root = H.root ∧ (C = Φ.F ∨ C ∈ Φ.viableTree Φ.tree)) ∧
        (H.status ≠ .pending → CastViableLine Φ H) := by
    have here (B : Beacon sp.n) (st : Status) (hf : st ≠ .pending → CastViableLine Φ ⟨B.root, st⟩)
        (c : Status) (e : (if st = .pending then chooseStatus Φ a (sp.slot t) B
        (AC.views sp A Φ t false) (AC.splitCount sp A Φ (sp.slot t) false B) dom A.holds id
        (AC.views sp A Φ t false) else st) = c) (hc : c ≠ .pending) :
        CastViableLine Φ ⟨B.root, c⟩ := by
      split at e
      · obtain ⟨S, hS, hd⟩ := hdom _ (chooseStatus_resolved_domain e hc)
        exact castViableLine_of_resolved_domain hBound hS hc hd
      · subst e; exact hf hc
    induction fuel generalizing B st with
    | zero =>
      rw [headWalk]
      exact ⟨⟨B, rfl, hB⟩, fun h => here B st hf _ rfl h⟩
    | succ k ih =>
      rw [headWalk]
      dsimp only
      generalize hc : (if st = .pending then
        chooseStatus Φ a (sp.slot t) B (AC.views sp A Φ t false)
        (AC.splitCount sp A Φ (sp.slot t) false B) dom A.holds id (AC.views sp A Φ t false)
        else st) = chosen
      split
      · rename_i h
        obtain ⟨S, hS, X, hX, hXr, -⟩ := hdom _ h.choose_spec.1.2.1
        have hEq : X = h.choose := hroot (hS hX.1) h.choose_spec.1.1 hXr
        exact ih _ .pending (Or.inr (hEq ▸ viableTree_mono hS hX)) (fun h => (h rfl).elim)
      · exact ⟨⟨B, rfl, hB⟩, fun h => here B st hf _ hc h⟩
  unfold AC.walk
  dsimp only [Bool.false_eq_true, ite_false]
  refine walk _ (fun _ hx => ?_) _ _ _ hStart.1 hStart.2
  rcases hx.1 with ⟨hd, -⟩ | ⟨-, -, -, hd⟩
  · refine ⟨_, ?_, hd⟩
    split
    · exact Set.Subset.rfl
    · exact fun _ h => h.1
  · exact ⟨_, Set.Subset.rfl, hd⟩

open Classical in
/-- An emitted HEAD targets the walk tip, a node between the frame's root and the tip (a deadline
retreat), or the frame's root. -/
private theorem emitted_target_cases {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {em : AC.Em sp}
    (hem : em ∈ (AC.tryHead sp A Φ t self).2) {a : HeadVote sp.n} (ha : em.msg = .head a) :
    let H := (AC.walk sp A Φ t false).2.1
    a.target = H ∨ a.target = ⟨Φ.F.root, .pending⟩ ∨
      Extends Φ ⟨Φ.F.root, .pending⟩ a.target ∧ Extends Φ a.target H := by
  unfold AC.tryHead at hem
  dsimp only at hem ⊢
  split at hem
  · cases hem
  generalize AC.walk sp A Φ t false = w at hem ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hem ⊢
  split at hem
  · cases hem
  split at hem
  · cases hem
  rw [List.mem_singleton] at hem
  subst em
  cases ha
  split
  · exact Or.inl rfl
  · cases hdeep : Confirmation.deepest Φ _ with
    | none => exact Or.inr (Or.inl rfl)
    | some x =>
      obtain ⟨hFx, hxH, _⟩ := (Confirmation.deepest_spec hdeep).1
      exact Or.inr (Or.inr ⟨hFx, hxH⟩)

/-- An emitted target is at the floor or on a viable beacon line, also after a deadline retreat,
and a FULL or EMPTY target is on a viable line with its status. -/
private theorem emitted_target_viable {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hcoh : Coherent Φ.tree)
    (hF : Φ.F ∈ Φ.tree) (hBound : BoundTree Φ.tree) {self : Fin sp.n} {em : AC.Em sp}
    (hem : em ∈ (AC.tryHead sp A Φ t self).2) {a : HeadVote sp.n} (ha : em.msg = .head a) :
    (∃ B ∈ Φ.tree, B.root = a.target.root ∧ (B = Φ.F ∨ B ∈ Φ.viableTree Φ.tree)) ∧
      (a.target.status ≠ .pending → CastViableLine Φ a.target) := by
  have hroot := hcoh.1
  obtain ⟨⟨W, hWr, hW⟩, hline⟩ := voter_tip_viable A Φ t hroot hF hBound
  have hWT : W ∈ Φ.tree := hW.elim (fun h => h ▸ hF) fun h => h.1
  rcases emitted_target_cases hem ha with he | he | ⟨hFx, hxH⟩
  · rw [he]
    exact ⟨⟨W, hWT, hWr, hW⟩, hline⟩
  · rw [he]
    exact ⟨⟨Φ.F, hF, rfl, Or.inl rfl⟩, fun h => (h rfl).elim⟩
  generalize a.target = x at hFx hxH ⊢
  obtain ⟨B, hB, hBr, hFB⟩ := anc_of_extends hroot hF hFx
  have hxH' := hxH
  rw [show x = ⟨B.root, x.status⟩ by rw [hBr]] at hxH'
  obtain ⟨D, hD, hDr, hBW⟩ := anc_of_extends hroot hB hxH'
  obtain rfl : D = W := hroot hD hWT (hDr.trans hWr.symm)
  refine ⟨⟨B, hB, hBr, ?_⟩, fun hx => ?_⟩
  · rcases hW with rfl | ⟨_, _, V, hV, hVv, hWV⟩
    · exact Or.inl (hBW.antisymm hcoh hFB)
    · exact Or.inr ⟨hB, hFB, V, hV, hVv, hBW.trans hWV⟩
  by_cases hr : (AC.walk sp A Φ t false).2.1.root = B.root
  · rcases root_or_slot_lt hroot hxH hB hBr with ⟨-, hp | heq⟩ | ⟨E, hE, hEr, hlt⟩
    · exact absurd hp hx
    · rw [heq]; exact hline (heq ▸ hx)
    · obtain rfl := hroot hE hB (hEr.trans hr)
      exact (lt_irrefl _ hlt).elim
  rcases hW with rfl | ⟨_, _, V, hV, hVv, hWV⟩
  · exact (hr (hWr.symm.trans (congrArg Block.root (hFB.antisymm hcoh hBW)))).elim
  obtain ⟨st, C, hC, hbind, hs, hCH⟩ := extends_child hroot hB hxH' hr
  obtain ⟨D', hD', hDr', hCD⟩ := anc_of_extends hroot hC hCH
  obtain rfl : D' = D := hroot hD' hWT (hDr'.trans hWr.symm)
  have hstep : RefinedEdge Φ x ⟨C.root, .pending⟩ :=
    ⟨B, hB, hBr, Or.inr ⟨rfl, C, hC, rfl, hs.resolve_left hx ▸ hbind⟩⟩
  exact ⟨V, hV, hVv, Or.inr <| (Relation.ReflTransGen.single hstep).trans
    (extends_pending_of_anc_bound hBound (hCD.trans hWV))⟩

/-- **The target of an honest HEAD in its cast store**: it is at the floor or on a viable beacon
line of the store before some call of the cast's event, and a FULL or EMPTY target has a viable
witness at its own root or on its status line. This only classifies the emitting store; it does
not assert delivery of the witness to a later reader. -/
private theorem emitted_cast_witness (hh : CleanRun r) {i : Nat}
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a i) :
    ∃ p < (eventLog r (r.2.key a.signer) i).length,
      let st := fgBeforeCall r (r.2.key a.signer) i p
      (∀ Q ∈ HonestBlocks r, Q.root = a.target.root →
        Q = st.F ∨ ∃ W ∈ st.tree, st.IsViable W ∧ Anc (HonestBlocks r) Q W) ∧
      (a.target.status ≠ .pending → ∃ W ∈ st.tree, st.IsViable W ∧
        (W.root = a.target.root ∨ RunExtends r a.target ⟨W.root, .pending⟩)) := by
  have hv := hh.1
  have hi := emittedAt_lt_length hv ha
  obtain ⟨q, hq, hqa, hHon⟩ := emittedAt_iff.mp ha
  obtain ⟨ht, hKeep⟩ := tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ i hi q hq
  have hHon' : r.2.point.HonestAt (r.2.key a.signer) (evtTime r i) := by
    change r.2.point.HonestAt _ (r.2.cutTime (i + 1))
    exact ht ▸ hHon
  obtain ⟨p, _, _, hp, _, _, hfr⟩ := cast_call_store hv hq hqa
  have hr := reachable_fgBeforeCall (r := r) (r.2.key a.signer) i p
  have hsub : (fgBeforeCall r (r.2.key a.signer) i p).tree ⊆ HonestBlocks r :=
    fgBeforeCall_honestBlocks hv hi hHon'
  have hcoh := honestBlocks_coherent hh
  have hfrcoh : Coherent q.frame.tree := by
    rw [hfr]
    refine ⟨AC.erase_injOn hr, ?_⟩
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hpar
    exact hcoh.2 X (hsub hX.1) Y (hsub hY.1) hpar
  have hBound := boundTree_iff.mp (boundTree_erase
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key a.signer) (i + 1))).2.1)
  obtain ⟨A, _, _, _, _, _, _, _, _, _, _, ⟨self, em, hem, hm⟩, _⟩ :=
    walkInput_of_head_cast r hv hq hqa
  obtain ⟨⟨B, hB, hBr, hvB⟩, hLine⟩ := emitted_target_viable hfrcoh
    (cast_frame_F_mem r hv hq hqa)
    (boundTree_iff.mpr fun B hB C hC => hBound B (hKeep hB) C (hKeep hC)) hem hm
  refine ⟨p, (List.getElem?_eq_some_iff.mp hp).1, fun Q hQ hQr => ?_, fun hst => ?_⟩
  · rw [hfr] at hB hvB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    obtain rfl : B₀ = Q := hcoh.1 (hsub hB₀.1) hQ (hBr.trans hQr.symm)
    rcases hvB with h | ⟨_, _, W, _, ⟨X, hX, rfl⟩, hQW⟩
    · exact Or.inl (hcoh.1 hQ (hsub (Store.cache_invariants _ _ _ _ hr).1) (root_of_erase h))
    · have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root)
          (fgBeforeCall r (r.2.key a.signer) i p).toFrame.tree := hcoh.1.mono fun _ h => hsub h.1
      obtain ⟨Y, hY, hYX, hQY⟩ := anc_of_anc_erase hinj hB₀ hQW
      obtain rfl : Y = X := hcoh.1 (hsub hY.1) (hsub hX.1) (root_of_erase hYX)
      exact Or.inr ⟨Y, hX.1, hX.2.2, hQY.mono (fun _ h => hsub h.1)⟩
  · obtain ⟨W, _, hWV, hW⟩ := hLine hst
    rw [hfr] at hWV
    obtain ⟨X, ⟨hX, -, hXV⟩, rfl⟩ := hWV
    exact ⟨X, hX, hXV, hW.imp id (runExtends_of_tally hv hi hHon' hq)⟩

set_option linter.unusedVariables false in
/-- **An emitted FULL or EMPTY vote has a viable witness at its own root or on its status line**
(under the present guard, which keeps a presented EMPTY in the walk's domain). -/
theorem emitted_resolved_cast_witness (hh : CleanRun r) {i : Nat}
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a i) (hst : a.target.status ≠ .pending)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) i)
    (hqa : q.emittedHead = some a) :
    ∃ p < (eventLog r (r.2.key a.signer) i).length,
      ∃ W ∈ (fgBeforeCall r (r.2.key a.signer) i p).tree,
        (fgBeforeCall r (r.2.key a.signer) i p).IsViable W ∧
        (W.root = a.target.root ∨ RunExtends r a.target ⟨W.root, .pending⟩) :=
  let ⟨p, hp, _, h⟩ := emitted_cast_witness hh ha
  ⟨p, hp, h hst⟩

/-- A non-genesis witness in a logged store has an honest acceptance no later than
that event, including acceptance at an earlier call of the same event. -/
theorem callStore_accept_source (hv : (epbsSystem ep V).Valid r) {y : V} {i p : Nat}
    (hp : p < (eventLog r y i).length) (hy : r.2.point.HonestAt y (evtTime r i))
    {W : Beacon (Fintype.card V)} (hW : W ∈ (fgBeforeCall r y i p).tree) :
    W = (Family.params (Reads.atCut r y (i + 1))).toParams.genesisBlock
      (epbsAC (Family.params (Reads.atCut r y (i + 1)))).genesisPayload ∨
    ∃ k, r.2.point.HonestAt y (evtTime r k) ∧ AcceptAt r y k W ∧ evtTime r k ≤ evtTime r i := by
  have hi := (isCall_of_log_index hp).1
  rcases held_atCut_source y (i + 1) ((fgBeforeCall_tree_bounds y i p).2 hW) with hG |
    ⟨k, hk, ha⟩
  · exact Or.inl hG
  · have hki := evtTime_mono hv (Nat.le_of_lt_succ hk) hi
    exact Or.inr ⟨k, fun hf => hy (r.2.point.faultyAt_mono hki hf), ha, hki⟩

/-- Even a HEAD that fell back to the cast floor has a viable descendant in
its replayed store: any witness of the maximum height lies above that floor. -/
theorem emitted_target_viable_descendant {lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hwindow : FrameWindow r lo hi M top J)
    (hclean : CleanRun r) {i : Nat} {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a i)
    (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r i))
    (hl : lo ≤ evtTime r i) (hh : evtTime r i ≤ hi)
    (hagree : HeldCertsAgree r)
    {Q : Beacon (Fintype.card V)} (hQ : Q ∈ HonestBlocks r) (hQr : Q.root = a.target.root) :
    ∃ p, p < (eventLog r (r.2.key a.signer) i).length ∧
      let st := fgBeforeCall r (r.2.key a.signer) i p
      ∃ W ∈ st.tree, st.IsViable W ∧ Anc (HonestBlocks r) Q W := by
  obtain ⟨p, hp, hcase⟩ := emitted_cast_witness hclean ha
  refine ⟨p, hp, ?_⟩
  rcases hcase.1 Q hQ hQr with hfloor | hviable
  · let st := fgBeforeCall r (r.2.key a.signer) i p
    have hr := reachable_fgBeforeCall (r := r) (r.2.key a.signer) i p
    obtain ⟨_, _, _, _, _, ⟨W, hW, hWh⟩, _⟩ := Store.cache_invariants _ _ _ st hr
    have hv : st.IsViable W := Store.isViable_of_hmax_le hWh.ge
    have hFW := floor_anc_of_frameWindow hwindow hclean hp hp hy hy hl hh hl hh hW hv hagree
    exact ⟨W, hW, hv, hfloor ▸ hFW⟩
  · exact hviable

/-- In the warm part of a frame window a recent stored fast lock has an honest counted HEAD, cast
inside the window, with a viable descendant in its cast store above the lock's beacon. The cast's
slot is no later than the source call's slot, so a two-slot gap from the source also serves the
cast. -/
private theorem windowFastLock_viable_descendant {g hi : Time} {s₀ M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g) (hg : g ≤ slotStart r s₀)
    (hwindow : FrameWindow r (slotStart r s₀) hi M top J)
    {y : V} {j p : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    (hjw : slotStart r (s₀ + 2 * ep.k) ≤ evtTime r j) (hjhi : evtTime r j ≤ hi)
    {l : Lock} (hl : l ∈ e.acPre.locks) (hf : l.fast = true)
    (hs : (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.slot + 2)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root) :
    ∃ (a : HeadVote (Fintype.card V)) (i q : Nat) (W : Beacon (Fintype.card V)),
      EmittedAt r a i ∧ s₀ ≤ a.slot ∧
      a.slot ≤ (Family.params (Reads.atCut r y j)).slot (evtTime r j) ∧
      r.2.point.HonestAt (r.2.key a.signer) (evtTime r i) ∧
      q < (eventLog r (r.2.key a.signer) i).length ∧
      W ∈ (fgBeforeCall r (r.2.key a.signer) i q).tree ∧
      (fgBeforeCall r (r.2.key a.signer) i q).IsViable W ∧ Anc (HonestBlocks r) P W := by
  let _ : Nonempty V := ⟨y⟩
  have hv := hh.clean.1
  have hj := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hjH := evtTime_bounds hv hj
  have hts := ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j)) hjH.1
  have hsw : s₀ + 2 * ep.k ≤ (Family.params (Reads.atCut r y j)).slot (evtTime r j) := by
    exact_mod_cast (hts (s₀ + 2 * ep.k : Nat)).mp hjw
  have hk := ep.two_le_k
  obtain ⟨v, k, q, x, hw, hfast⟩ := entry_fastLock_writer hv hy he hl hf
  have hkj := (writtenBy_iff.mp hw).1
  have hslot := (slotStart_le_of_writtenBy hv hw).trans (evtTime_mono hv (by omega) hj)
  obtain ⟨a, i, hik, ha, has, hla, hah⟩ := fastWriter_countedBallot hv hw hfast hf
    (committeeHonestHalf_iff.mp (committeeHonestHalf_of_healthy_gst hv hh.healthy hg)
      l.slot (by omega) (hslot.trans hjH.2))
  have hij := evtTime_mono hv (show i ≤ j by omega) hj
  have hat := (emittedAt_time hv ha).1
  have hia : r.2.point.HonestAt (r.2.key a.signer) (evtTime r i) := fun hf =>
    hah (r.2.point.faultyAt_mono (evtTime_bounds hv (emittedAt_lt_length hv ha)).2 hf)
  obtain ⟨Q, hQ, hQr, hPQ⟩ := anc_of_runExtends hv hh.clean.2 hP hPr hla
  have hmono : slotStart r s₀ ≤ slotStart r a.slot :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega)) (by linarith only [r.1.ΔAC_pos])
  obtain ⟨q, hq, W, hW, hWV, hQW⟩ := emitted_target_viable_descendant hwindow hh.clean ha hia
    (hmono.trans hat) (hij.trans hjhi) hh.healthy.certsAgree hQ hQr
  exact ⟨a, i, q, W, ha, by omega, by exact_mod_cast (hts a.slot).mp (hat.trans hij), hia, hq, hW,
    hWV, hPQ.trans hQW⟩

/-- At the later call, either the floor already covers the fast lock's beacon, or the store holds a
descendant carrying the window's line-height bound: the counted HEAD's viable witness is relayed
from its own acceptance, not from the lock writer, and genesis needs no relay. -/
private theorem windowFastLock_floor_or_held_descendant {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g) (hnet : NetService r g b)
    (hwindow : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {y : V} {j p : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    (hjw : slotStart r (s₀ + 2 * ep.k) ≤ evtTime r j)
    (hjhi : evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC)
    {l : Lock} (hl : l ∈ e.acPre.locks) (hf : l.fast = true)
    (hs : (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.slot + 2)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root)
    {w : V} {k q : Nat} (hq : q < (eventLog r w k).length) (hw : r.2.point.HonestAt w (evtTime r k))
    (hk : slotStart r ((Family.params (Reads.atCut r y j)).slot (evtTime r j) + 2) ≤ evtTime r k)
    (hkN : evtTime r k ≤ slotStart r N) :
    Anc (HonestBlocks r) P (fgBeforeCall r w k q).F ∨
      ∃ D ∈ (fgBeforeCall r w k q).tree, Anc (HonestBlocks r) P D ∧
        LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J D := by
  have hg₀ : g ≤ slotStart r s₀ := by linarith only [hg, le_max_left g 0, r.1.ΔAC_pos]
  obtain ⟨a, i, p', W, ha, haw, has, hah, hp', hW, hV, hPW⟩ :=
    windowFastLock_viable_descendant hh hg₀ hwindow hy he hjw hjhi hl hf hs hP hPr
  have hka : slotStart r (a.slot + 2) ≤ evtTime r k := (mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr (by omega)) (by linarith only [r.1.ΔAC_pos])).trans hk
  rcases callStore_accept_source hh.clean.1 hp' hah hW with rfl | ⟨j, hj, hacc, hj'i⟩
  · have hr := reachable_fgBeforeCall (r := r) w k q
    exact Or.inl (hPW.trans (((Store.accepted_tree _ _ _ _ hr).2.2.2 _
      (Store.cache_invariants _ _ _ _ hr).1).mono
        (fgBeforeCall_honestBlocks hh.clean.1 (isCall_of_log_index hq).1 hw)))
  exact Or.inr (held_lineHeight_descendant_of_window hh hnet hwindow hg hNb ha haw hp' hW hV hPW
    ⟨_, j, hj, Or.inl hacc, hj'i⟩ hq hw hka hkN)

/-- The viable-prefix case of the warm fast-lock carry. These are the inputs
in the actual, unfrozen proposer view. A seed proposal on a different line
does not supply the directional votes. -/
def WindowProposerCover {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (P : Beacon sp.n) (seats honest : Finset (Fin sp.n)) : Prop :=
  P.slot < sp.slot t ∧ honest ⊆ seats ∧ 2 * (seats \ honest).card < seats.card ∧
  sp.committeeSize ≤ 2 * honest.card ∧ (AC.views sp A Φ t true).participants ⊆ seats ∧
  (∀ k ∈ honest, ∃ a ∈ (AC.views sp A Φ t true).held,
    a.signer = k ∧ a ∈ (AC.views sp A Φ t true).support ∧
    Extends Φ ⟨P.root, .pending⟩ a.target ∧
    ∀ c ∈ (AC.views sp A Φ t true).held, c.signer = k → c = a) ∧
  (∀ l ∈ AC.live sp A Φ t, sp.slot t - 1 ≤ l.slot →
    Extends Φ ⟨P.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨P.root, .pending⟩)

theorem windowProposerCover_iff {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {t : Time} {P : Beacon sp.n} {seats honest : Finset (Fin sp.n)} :
    WindowProposerCover (sp := sp) A Φ t P seats honest ↔
      P.slot < sp.slot t ∧ honest ⊆ seats ∧ 2 * (seats \ honest).card < seats.card ∧
      sp.committeeSize ≤ 2 * honest.card ∧ (AC.views sp A Φ t true).participants ⊆ seats ∧
      (∀ k ∈ honest, ∃ a ∈ (AC.views sp A Φ t true).held,
        a.signer = k ∧ a ∈ (AC.views sp A Φ t true).support ∧
        Extends Φ ⟨P.root, .pending⟩ a.target ∧
        ∀ c ∈ (AC.views sp A Φ t true).held, c.signer = k → c = a) ∧
      (∀ l ∈ AC.live sp A Φ t, sp.slot t - 1 ≤ l.slot →
        Extends Φ ⟨P.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨P.root, .pending⟩) := by rfl

/-- A prefix in the logged proposal frame is from a strictly earlier slot. -/
theorem proposal_prefix_slot_lt (hv : (epbsSystem ep V).Valid r)
    {w : V} {k q : Nat} {e : LogEntry (Family.params (Reads.atCut r w k))}
    (he : (eventLog r w k)[q]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r w k)))}
    (hc : e.cut = .ac ℓ) (hcall : ℓ.call = .proposal) {s : Nat}
    (hs : (Family.params (Reads.atCut r w k)).slot (evtTime r k) = s + 1)
    {P : Beacon (Fintype.card V)} (hP : P ∈ ℓ.frame.tree) :
    (eraseBlock P).slot < (Family.params (Reads.atCut r w k)).slot (evtTime r k) := by
  obtain ⟨hev, ht0, htm, -, hfr⟩ := proposal_call_read he hc hcall
  have ht : evtTime r k = 4 * r.1.ΔAC * (s + 1 : Nat) := by
    have h := ProtocolBlocks.slot_eq (Family.params (Reads.atCut r w k)) ht0.le
    rw [hs] at h
    change ((s + 1 : Nat) : Int) = evtTime r k / (4 * r.1.ΔAC) at h
    rw [h]
    exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero htm)).symm
  have hLS := (Family.lockSlot_proposalRead r hv ht hev).1
  have hPs := (AC.lockSlot_iff.mp hLS).1 P (hfr ▸ hP).1
  change P.slot < (Family.params (Reads.atCut r w k)).slot (evtTime r k)
  omega

/-- A proposer cover of a viable beacon `P` puts the walk above it, and the successful proposal
returns the raw parent on that walked line. It suffices that the walk passed `P`'s PENDING node: its
final payload status and any further descent are immaterial. Every FULL ancestor of that node is
ready in the logged pre-state (`armed_call_ready`). -/
private theorem proposal_head_of_viable_prefix (hv : (epbsSystem ep V).Valid r)
    {w : V} {k q : Nat} (hw : r.2.point.HonestAt w (evtTime r k))
    {e : LogEntry (Family.params (Reads.atCut r w k))} (he : (eventLog r w k)[q]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r w k)))}
    (hc : e.cut = .ac ℓ) (hfr : ℓ.frame = (fgBeforeCall r w k q).toFrame)
    {P : Beacon (Fintype.card V)} (hP : P ∈ ℓ.frame.viableTree ℓ.frame.tree) {d h}
    (hd : ((epbsAC (Family.params (Reads.atCut r w k))).proposal
      e.acPre ℓ.frame (evtTime r k)).2 = some (d, h))
    {seats honest : Finset (Fin (Fintype.card V))}
    (hcover : WindowProposerCover (sp := Family.params (Reads.atCut r w k)) (eraseState e.acPre)
      (eraseFrame ℓ.frame) (evtTime r k) (eraseBlock P) seats honest) :
    ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
      Anc (HonestBlocks r) P D := by
  classical
  let sp := Family.params (Reads.atCut r w k)
  let Φ := eraseFrame ℓ.frame
  let A := eraseState e.acPre
  let t := evtTime r k
  have hr := reachable_fgBeforeCall (r := r) w k q
  have hΦ : Φ = eraseFrame (fgBeforeCall r w k q).toFrame := congrArg eraseFrame hfr
  have hTree : Φ.tree.Finite := hΦ.symm ▸ AC.erase_finite hr
  have hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree := hΦ.symm ▸ AC.erase_injOn hr
  have hF : Φ.F ∈ Φ.tree := hΦ.symm ▸ AC.erase_F_mem hr
  have hb : BoundTree (fgBeforeCall r w k q).tree := by
    have hN := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w (k + 1))).2.1
    have hsub := (fgBeforeCall_tree_bounds (r := r) w k q).2
    exact boundTree_iff.mpr fun C hC B hB => boundTree_iff.mp hN C (hsub hC) B (hsub hB)
  have hfloor (x : Node) (hx : ∃ X ∈ Φ.tree, X.root = x.root) :
      Extends Φ ⟨Φ.F.root, .pending⟩ x := by
    rw [hΦ] at hx ⊢
    exact AC.erase_anchored hb x hx
  obtain ⟨hPm, hFP, B, hB, hBV, hPB⟩ := hP
  have hPv : eraseBlock P ∈ Φ.viableTree Φ.tree :=
    ⟨⟨P, hPm, rfl⟩, anc_erase hFP, eraseBlock B, ⟨B, hB, rfl⟩, ⟨B, hBV, rfl⟩, anc_erase hPB⟩
  obtain ⟨hslot, hsub, hmaj, hcommittee, hpart, hvotes, hlocks⟩ := hcover
  have hfull := armed_call_ready hv he hc (a := ⟨(eraseBlock P).root, .pending⟩)
    (by dsimp only; intro h; cases h)
  have hAnchor := proposer_anchor_of_directional_votes (sp := sp) (A := A) (t := t) hRoot
    (hfloor _ ⟨eraseBlock P, hPv.1, rfl⟩) honest hcommittee
    (fun s hs => by
      obtain ⟨a, ha, has, hsup, hPa, _⟩ := hvotes s hs
      exact ⟨a, hsup, ha, has, hPa⟩) hlocks
  have hpath := (proposer_walk_extends_sampled_viable_carrier (sp := sp) (A := A) (t := t)
    hTree hRoot hF hPv hslot hfloor hfull seats honest hsub hmaj hpart hvotes hAnchor).2
  obtain ⟨hmem, hxroot⟩ := AC.beacon_spec (sp := sp) (walk_root_mem (sp := sp) A Φ t hF true)
  change Extends Φ ⟨P.root, .pending⟩
    ⟨(AC.beacon sp Φ (AC.walk sp A Φ t true).2.1).root, (AC.walk sp A Φ t true).2.1.status⟩ at hpath
  obtain ⟨E, hE, hEx, hPE⟩ := anc_of_extends hRoot (B := eraseBlock P) ⟨P, hPm, rfl⟩ hpath
  have hhead : d.head = AC.beacon sp Φ (AC.walk sp A Φ t true).2.1 := by
    change (AC.proposal sp A Φ t).2 = _ at hd
    unfold AC.proposal at hd
    split at hd
    · simp at hd
    · exact (congrArg (fun u => u.1.head) (Option.some.inj hd)).symm
  have hsubH : ℓ.frame.tree ⊆ HonestBlocks r := fun C hC => fgBeforeCall_honestBlocks hv
    (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1 hw (hfr ▸ hC).1
  have hraw : Set.InjOn (fun B : Beacon sp.n => B.root) ℓ.frame.tree := by
    rw [hfr]
    exact (Store.accepted_tree _ _ _ _ hr).2.1.1.mono fun _ h => h.1
  obtain ⟨D, hD, hDE, hPD⟩ := anc_of_anc_erase hraw hPm hPE
  exact ⟨D, hD, hDE.trans ((hRoot hmem hE hEx.symm).symm.trans hhead.symm), hsubH hD,
    hPD.mono hsubH⟩

/-- Run-level supplier still needed for the non-finalized case. Its source is
an arbitrary warm stored fast lock, not necessarily below a unanimous honest proposal. -/
def WindowProposerCoverSupply (r : (epbsSystem ep V).Run) (g b : Time) (s₀ N M : Nat)
    (top : Prop) (J : Beacon (Fintype.card V)) : Prop :=
  RunHealthy r g → NetService r g b → CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon →
  FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
  max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
  ∀ y j (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
  r.2.point.HonestAt y (evtTime r j) → (eventLog r y j)[p]? = some e →
  slotStart r (s₀ + 2 * ep.k) ≤ evtTime r j → evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC →
  ∀ (l : Lock), l ∈ e.acPre.locks → l.fast →
  (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.slot + 2 →
  ∀ P ∈ HonestBlocks r, P.root = l.target.root →
  ∀ w k q e' ℓ, r.2.point.HonestAt w (evtTime r k) →
  (eventLog r w k)[q]? = some e' → e'.cut = .ac ℓ → ℓ.call = .proposal →
  ℓ.frame = (fgBeforeCall r w k q).toFrame →
  ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
    e'.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
  slotStart r ((Family.params (Reads.atCut r y j)).slot (evtTime r j) + 2) ≤ evtTime r k →
  evtTime r k ≤ slotStart r N → ¬ Anc (HonestBlocks r) P ℓ.frame.F →
  P ∈ ℓ.frame.viableTree ℓ.frame.tree →
  ∃ seats honest, WindowProposerCover (sp := Family.params (Reads.atCut r w k))
    (eraseState e'.acPre) (eraseFrame ℓ.frame) (evtTime r k) (eraseBlock P) seats honest

theorem windowProposerCoverSupply_iff {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} : WindowProposerCoverSupply r g b s₀ N M top J ↔
  RunHealthy r g → NetService r g b → CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon →
  FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
  max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
  ∀ y j (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
  r.2.point.HonestAt y (evtTime r j) → (eventLog r y j)[p]? = some e →
  slotStart r (s₀ + 2 * ep.k) ≤ evtTime r j → evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC →
  ∀ (l : Lock), l ∈ e.acPre.locks → l.fast →
  (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.slot + 2 →
  ∀ P ∈ HonestBlocks r, P.root = l.target.root →
  ∀ w k q e' ℓ, r.2.point.HonestAt w (evtTime r k) →
  (eventLog r w k)[q]? = some e' → e'.cut = .ac ℓ → ℓ.call = .proposal →
  ℓ.frame = (fgBeforeCall r w k q).toFrame →
  ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
    e'.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
  slotStart r ((Family.params (Reads.atCut r y j)).slot (evtTime r j) + 2) ≤ evtTime r k →
  evtTime r k ≤ slotStart r N → ¬ Anc (HonestBlocks r) P ℓ.frame.F →
  P ∈ ℓ.frame.viableTree ℓ.frame.tree →
  ∃ seats honest, WindowProposerCover (sp := Family.params (Reads.atCut r w k))
    (eraseState e'.acPre) (eraseFrame ℓ.frame) (evtTime r k) (eraseBlock P) seats honest := by rfl

/-- The window carry follows from proposer's directional cover in its actual logged frame. It
suffices to carry the stored fast locks at the logged pre-state: the live read can shorten a lock's
beacon line, but cannot move it to a different branch. If the later floor does not cover the lock's
beacon, a timely viable descendant puts the beacon in the proposer's viable tree; the walk need not
choose that descendant. Neither the delivery nor the floor case needs the cover. -/
theorem windowFastCarry_of_proposerCover {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (cover : WindowProposerCoverSupply r g b s₀ N M top J) :
    WindowFastCarry r g b s₀ N M top J := by
  intro hh hn hc hb hW hg hNb y j p e hy he hjw hjhi l₀ hl₀ hf₀ hs₀ L hL hLr
    w k q e' ℓ hw he' hcut hcall hfr d h hd hk hkN
  have hv := hh.1.1
  have hcoh := honestBlocks_coherent hh.1
  have hj := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  -- the stored lock above the live one
  obtain ⟨_, ⟨L', hL', rfl⟩, hL'r⟩ := AC.live_root hl₀
  obtain rfl : L' = L := hcoh.1 (fgBeforeCall_honestBlocks hv hj hy hL'.1) hL (hL'r.trans hLr.symm)
  obtain ⟨l, hl, hls, hlf, P, hP, hPr, hLP⟩ := liveLock_below_stored hl₀ hL' hLr
  have hsub : (fgBeforeCall r y j p).toFrame.tree ⊆ HonestBlocks r := fun _ h =>
    fgBeforeCall_honestBlocks hv hj hy h.1
  have hf := hlf.trans hf₀
  have hs := hls.symm ▸ hs₀
  suffices ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
      Anc (HonestBlocks r) P D from
    let ⟨D, hD, hDe, hDH, hPD⟩ := this
    ⟨D, hD, hDe, hDH, (hLP.mono hsub).trans hPD⟩
  have hq := (List.getElem?_eq_some_iff.mp he').1
  by_cases hfloor : Anc (HonestBlocks r) P ℓ.frame.F
  · exact proposal_head_of_report_below_floor hv hw he' hcut hfr hfloor hd
  have hfloor' : ¬ Anc (HonestBlocks r) P (fgBeforeCall r w k q).F := fun h =>
    hfloor (hfr.symm ▸ h)
  obtain ⟨D, hD, hPD, hline⟩ := (windowFastLock_floor_or_held_descendant hh hn hW hg hNb hy he hjw
    hjhi hl hf hs (hsub hP) hPr hq hw hk hkN).resolve_left hfloor'
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [r.1.ΔAC_pos])
  have hsj : s₀ ≤ (Family.params (Reads.atCut r y j)).slot (evtTime r j) := by
    exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j))
      (evtTime_bounds hv hj).1 s₀).mp ((hmono (show s₀ ≤ s₀ + 2 * ep.k by omega)).trans hjw)
  obtain ⟨_, hFD, hFD', hDom⟩ := fgAtCall_of_frameWindow hW hh.1 hline hh.healthy.certsAgree hq hw
    ((hmono (by omega)).trans hk) (by linarith only [hkN, r.1.ΔAC_pos]) hD
  have hr := reachable_fgBeforeCall (r := r) w k q
  have hsubw := fgBeforeCall_honestBlocks hv (p := q) (isCall_of_log_index hq).1 hw
  have hFP := (hPD.total hcoh hFD).resolve_left hfloor'
  have hPD' := ProtocolBlocks.anc_of_anc_universe hr hcoh hsubw hPD hD
  have hPw := anc_mem_left hPD' hD
  have hFP' := ProtocolBlocks.anc_of_anc_universe hr hcoh hsubw hFP hPw
  have hviable : P ∈ ℓ.frame.viableTree ℓ.frame.tree := by
    rw [hfr]
    exact hDom (fgBeforeCall r w k q).toFrame.tree ⟨hD, hFD'⟩ P ⟨hPw, hFP'⟩ hFP' hPD'
  obtain ⟨seats, honest, hcover⟩ := windowProposerCoverSupply_iff.mp cover
    hh hn hc hb hW hg hNb y j p e hy he hjw hjhi l hl hf hs
    P (hsub hP) hPr w k q e' ℓ hw he' hcut hcall hfr d h hd hk hkN hfloor hviable
  exact proposal_head_of_viable_prefix hv hw he' hcut hfr hviable hd hcover

/-- **Later proposals above a report**, from the frame-window fast-lock carry: the raw source `R` of
a report at the close of a warm slot `s` lies below the block named by its own source lock
(`report_source_lock`), of slot at least the report's slot minus two, and the carry puts every later
honest proposal above that block. -/
theorem followAboveFinality_of_carry {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (carry : WindowFastCarry r g b s₀ N M top J)
    (hrun : RunHealthy r g) (hnet : NetService r g b) (hcatch : CatchRun r g (2 * r.1.ΔAC))
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {s : Nat} (hwarm : s₀ + 2 * ep.k ≤ s) (hsN : s + 1 ≤ N)
    {y : V} {j p : Nat} {Φ : Frame (Fintype.card V)} {E R : Beacon (Fintype.card V)}
    (hy : r.2.point.HonestAt y (evtTime r j))
    (hjt : evtTime r j = slotStart r (s + 1) + 2 * r.1.ΔAC)
    (hrep : ReportEntry r y j p Φ E) (hR : R ∈ Φ.tree) (hRE : eraseBlock R = E)
    {w : V} {k q : Nat} {e : LogEntry (Family.params (Reads.atCut r w k))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r w k)))}
    (hw : r.2.point.HonestAt w (evtTime r k)) (he : (eventLog r w k)[q]? = some e)
    (hc : e.cut = .ac ℓ) (hcall : ℓ.call = .proposal) {d h}
    (hd : ((epbsAC (Family.params (Reads.atCut r w k))).proposal
      e.acPre ℓ.frame (evtTime r k)).2 = some (d, h))
    (hk : slotStart r (s + 3) ≤ evtTime r k) (hkN : evtTime r k ≤ slotStart r N) :
    ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
      Anc (HonestBlocks r) R D := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨e', he', l, hl, hlf, hls, L, hL, hLr, hRL⟩ := report_source_lock hrep hR hRE
  obtain ⟨e₀, he₀, ℓ₀, hc₀, hcall₀, rfl, -⟩ := hrep
  obtain rfl : e' = e₀ := Option.some.inj (he'.symm.trans he₀)
  have hfr := report_frame_eq_replay he₀ hc₀ hcall₀
  have hsub : ℓ₀.frame.tree ⊆ HonestBlocks r := fun X hX => fgBeforeCall_honestBlocks hrun.1.1
    (isCall_of_log_index (List.getElem?_eq_some_iff.mp he₀).1).1 hy (hfr ▸ hX).1
  have hslot : (Family.params (Reads.atCut r y j)).slot (evtTime r j) = s + 1 := by
    refine ProtocolBlocks.slot_of_mem _ (s + 1) ?_ ?_
    · change slotStart r (s + 1) ≤ evtTime r j
      linarith only [hjt, hΔ]
    · change evtTime r j < 4 * r.1.ΔAC * ((s + 1 + 1 : Nat) : Int)
      rw [hjt]; unfold slotStart; push_cast; linarith only [hΔ]
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  obtain ⟨D, hD, hDd, hDH, hLD⟩ := carry hrun hnet hcatch hb hW hg hNb y j p e' hy he'
    (by linarith only [hjt, hmono (show s₀ + 2 * ep.k ≤ s + 1 by omega), hΔ])
    (by linarith only [hjt, hmono hsN]) l (hfr ▸ hl) hlf hls L (hsub hL) hLr w k q e ℓ hw he hc
    hcall (acCall_frame_eq_replay he hc) d h hd (hslot ▸ hk) hkN
  exact ⟨D, hD, hDd, hDH, (hRL.mono hsub).trans hLD⟩

end Consensus.EpbsGoldilocks

end
