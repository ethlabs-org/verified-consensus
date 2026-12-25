module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposalReadLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FinalWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HonestCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.AfterReset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SelectionTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.CutBase
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.State
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.ChainRows
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

-- Keep the final-window assembly beside the native reader relay it invokes.

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

private theorem slotStart_mono (r : (epbsSystem ep V).Run) : Monotone (slotStart r) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h)
    (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)

/-- The frame of a cut is finite and its blocks have distinct roots. -/
private theorem frame_finite_injOn (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    Φ.tree.Finite ∧ Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) Φ.tree := by
  classical
  have held := Family.frame_header_retained r y k
  have unique := (Family.retained_headers r y k).2
  exact ⟨(Finset.finite_toSet ((Reads.atCut r y k).node.ac.blocks.map Prod.fst).toFinset).subset
      fun C hC => List.mem_toFinset.mpr (held C hC),
    fun C hC D hD he => unique C (held C hC) D (held D hD) he⟩

/-- A run path between two nodes rooted in the frame of an honest cut is a path of that frame. -/
private theorem erased_of_run (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {j : Nat} (hon : HonestCut r y j) {x w : Node}
    (hx : ∃ B ∈ (Goldilocks.Node.frame (Reads.atCut r y j).node).tree, B.root = x.root)
    (hw : ∃ C ∈ (Goldilocks.Node.frame (Reads.atCut r y j).node).tree, C.root = w.root)
    (path : RunExtends r x w) :
    Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y j).node)) x w :=
  runExtends_to_frame hv hnc (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
    (store_subset_honestBlocks hv hon.1 hon.2) hx hw path

/-- A path from a block in the frame of an honest cut is a path of each later frame that still
holds the block. -/
private theorem frame_path_later (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {j k : Nat} (hjk : j ≤ k)
    (hj : HonestCut r y j) (hk : HonestCut r y k) {B : Beacon (Fintype.card V)} {i : Status}
    {w : Node} (hB : B ∈ (Goldilocks.Node.frame (Reads.atCut r y j).node).tree)
    (hBk : B ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree)
    (h : Extends (Goldilocks.Node.frame (Reads.atCut r y j).node) ⟨B.root, i⟩ w) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) ⟨B.root, i⟩ w := by
  obtain ⟨D, hD, hDr, hBD⟩ := anc_of_extends (frame_finite_injOn r y j).2 hB h
  have hDk : D ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree :=
    ⟨store_tree_mono_le hjk hk.1 hD.1,
      hBk.2.trans (hBD.mono fun _ h => store_tree_mono_le hjk hk.1 h.1)⟩
  exact extends_of_erase (fun _ h => h) (erased_of_run hv hnc hk ⟨B, hBk, rfl⟩ ⟨D, hDk, hDr⟩
    (runExtends_of_honestCut hv hj h))

/-- A prefix is protected either by a finalized floor that covers it in the run
(even after pruning), or by the record and live anchor in the current frame.
Keep the status of the protected node, including when it comes from an earlier read. -/
def ProtectedPrefixAt (r : (epbsSystem ep V).Run) (y : V) (k : Nat) (x : Node) : Prop :=
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  let floor : Node := ⟨Φ.F.root, .pending⟩
  RunExtends r x floor ∨
    (Extends Φ floor x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
      Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time))

theorem protectedPrefixAt_iff {y : V} {k : Nat} {x : Node} : ProtectedPrefixAt r y k x ↔
    RunExtends r x ⟨(Goldilocks.Node.frame (Reads.atCut r y k).node).F.root, .pending⟩ ∨
      (Extends (Goldilocks.Node.frame (Reads.atCut r y k).node)
          ⟨(Goldilocks.Node.frame (Reads.atCut r y k).node).F.root, .pending⟩ x ∧
        Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x
          (Reads.atCut r y k).node.ac.latestConfirmed ∧
        Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x
          (AC.anchor (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
            (Goldilocks.Node.frame (Reads.atCut r y k).node) (Reads.atCut r y k).time)) :=
  Iff.rfl

/-- The exact read is either the finalized floor or a node below the current
record. Even when the record is absent from the frame, the read extends the floor. -/
theorem confirmedReadAtCut_record_or_floor (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let floor : Node := ⟨Φ.F.root, .pending⟩
    let tip := confirmedReadAtCut r y k
    Extends Φ floor tip ∧ (tip = floor ∨ Extends Φ tip L.node.ac.latestConfirmed) := by
  classical
  dsimp only [confirmedReadAtCut, AC.refinedTip, Confirmation.deepest]
  split
  · rename_i hgood
    exact ⟨hgood.choose_spec.1.1, Or.inr hgood.choose_spec.1.2.1⟩
  · exact ⟨.refl, Or.inl rfl⟩

open Family in
/-- Read protection implies ancestry of the exact refined output. The floor
arm uses run ancestry because the protected node need not still be local. -/
theorem ProtectedPrefixAt.runExtends_read_of_honest (hv : (epbsSystem ep V).Valid r)
    {y : V} {k : Nat} {x : Node} (hon : HonestCut r y k) (p : ProtectedPrefixAt r y k x) :
    RunExtends r x (confirmedReadAtCut r y k) := by
  rcases p with floor | ⟨hFx, hRec, hAnchor⟩
  · exact runExtends_trans floor
      (runExtends_of_honestCut hv hon (confirmedReadAtCut_record_or_floor r y k).1)
  · obtain ⟨finite, root⟩ := frame_finite_injOn r y k
    exact runExtends_of_honestCut hv hon (extends_refinedTip_of_record_and_anchor finite root
      ⟨(blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2, .refl⟩
      hFx hRec hAnchor)

/-- A stored unexpired lock protects each domain prefix below its target.
The native lock chain makes its live target comparable with the other live locks. -/
private theorem anchor_extends_of_lock {y : V} {k : Nat} {x : Node} {l : Lock}
    (h : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      let sp := Family.params L
      AC.domain sp L.node.ac Φ Φ.tree x ∧ l ∈ L.node.ac.locks ∧ sp.slot L.time ≤ l.expiry ∧
      Extends Φ x l.target ∧ (∃ B ∈ Φ.tree, B.root = l.target.root)) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time) := by
  classical
  intro L Φ
  obtain ⟨hdom, hmem, hexp, hxl, hr⟩ := h
  obtain ⟨hfinite, hroot⟩ := frame_finite_injOn r y k
  have chain : AC.LockChain Φ L.node.ac := by
    refine (AC.lockChain_iff (sp := Family.params L)).mpr
      ((AC.locksComparable_iff (sp := Family.params L)).mpr fun l₁ h₁ l₂ h₂ r₁ r₂ => ?_)
    have hc := (AC.locksComparable_iff (sp := Family.params L)).mp
      ((AC.lockChain_iff (sp := Family.params L)).mp (Family.frame_wellFormed_atCut r y k).2.2.2.2)
    have erased {z : Node} : (∃ B ∈ Φ.tree, B.root = z.root) →
        ∃ B ∈ (eraseFrame Φ).tree, B.root = z.root :=
      fun ⟨B, hB, hBr⟩ => ⟨eraseBlock B, ⟨B, hB, rfl⟩, hBr⟩
    exact (hc l₁ h₁ l₂ h₂ (erased r₁) (erased r₂)).imp
      (extends_of_erase fun _ h => h) (extends_of_erase fun _ h => h)
  obtain ⟨a, ha, _, _, _, hxa⟩ := AC.exists_live hfinite hroot hmem hexp hr hdom hxl
  exact hxa.trans (AC.live_le_anchor hfinite hroot (AC.live_comparable_of_chain hroot chain) ha)

/-- When the floor has not covered the prefix, a stored unexpired lock over it
supplies the anchor part of protection. -/
theorem protectedPrefixAt_of_lock {y : V} {k : Nat} {x : Node} {l : Lock}
    (h : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      let sp := Family.params L
      Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
      AC.domain sp L.node.ac Φ Φ.tree x ∧ l ∈ L.node.ac.locks ∧ sp.slot L.time ≤ l.expiry ∧
      Extends Φ x l.target ∧ (∃ B ∈ Φ.tree, B.root = l.target.root)) :
    ProtectedPrefixAt r y k x :=
  Or.inr ⟨h.1, h.2.1, anchor_extends_of_lock (l := l) h.2.2⟩

private theorem emittedAt_target_of_unanimous (hv : (epbsSystem ep V).Valid r)
    {z : Time} {s j : Nat} {x : Node} {a : HeadVote (Fintype.card V)}
    (he : EmittedAt r a j) (hslot : a.slot = s) (ht : evtTime r j ≤ z)
    (unanimous : ∀ v i e ℓ em b, r.2.point.HonestAt v (evtTime r i) →
      e ∈ eventLog r v i → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head b →
      b.slot = s → evtTime r i ≤ z → b.target = x) : a.target = x := by
  obtain ⟨q, hq, hhead, hhon⟩ := emittedAt_iff.mp he
  obtain ⟨⟨e, he', ℓ, hcut, em, hem, hmsg⟩, -⟩ := Family.mem_talliesAt hv hq hhead
  obtain ⟨ev, hev, hqtime⟩ := cast_event r hv hq hhead
  have hclock : evtTime r j = q.time := by simpa [evtTime, Model.Run.cutTime, hev] using hqtime
  exact unanimous _ _ _ _ _ _ (hclock.symm ▸ hhon) he' hcut hem hmsg hslot ht

/-- Turn unanimity of the actual honest casts into one opening ballot per honest seat. -/
theorem openingCasts_of_unanimous (hv : (epbsSystem ep V).Valid r)
    {g z : Time} {B : Beacon (Fintype.card V)}
    (healthy : HealthyFor r g)
    (hzH : z ≤ r.2.horizon) (hs : 1 ≤ B.slot) (hg : g ≤ slotStart r (B.slot - 1))
    (hz : slotStart r B.slot + 3 * r.1.ΔAC ≤ z)
    (unanimous : ∀ x j e ℓ em a, r.2.point.HonestAt x (evtTime r j) →
      e ∈ eventLog r x j → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head a →
      a.slot = B.slot → evtTime r j ≤ z → a.target = ⟨B.root, .pending⟩) :
    ∀ k ∈ r.2.sel (.c1 B.slot), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ j, EmittedAt r ⟨k, B.slot, ⟨B.root, .pending⟩⟩ j := by
  intro k hk hh
  obtain ⟨a, j, he, hkey, hslot⟩ := honest_seat_casts hv hzH healthy.awake B.slot hs hg hz k hk hh
  have htime := (emittedAt_time hv he).2
  rw [hslot] at htime
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  change 4 * r.1.ΔAC * (B.slot : Time) + 3 * r.1.ΔAC ≤ z at hz
  have hsent : r.2.cutTime (j + 1) ≤ z := by linarith only [htime, hz, hΔ]
  have htarget := emittedAt_target_of_unanimous hv he hslot hsent unanimous
  have ha : a = ⟨k, B.slot, ⟨B.root, .pending⟩⟩ := by cases a; simp_all
  exact ⟨j, ha ▸ he⟩

open Family Classical in
/-- The actual regular tally counts a strict majority of all seats for `x` when every honest
cast of the slot is for it and the reader's floor is still below its block. -/
private theorem openingTally_supporters (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (healthy : HealthyFor r g) {y : V} {i s : Nat} {q : Tally (Fintype.card V)}
    {B : Beacon (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .regular) (hs : q.slot = s)
    (hy : r.2.point.HonestAt y (r.2.cutTime (i + 1)))
    (hg : g ≤ 4 * r.1.ΔAC * s) (hz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z)
    (hFB : ∀ D ∈ HonestBlocks r, D.root = B.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (i + 1)).node.fg.F D)
    (hshape : ∀ D ∈ HonestBlocks r, D.root = B.root → D.slot = s)
    (casts : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s)
    (target : ∀ a j, EmittedAt r a j → a.slot = s → a.target = ⟨B.root, .pending⟩) :
    q.heads.participants ⊆ r.2.sel (.c1 s) ∧ ∃ H ⊆ q.heads.participants,
      (r.2.sel (.c1 s)).card < 2 * H.card ∧ ∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧
        a ∈ q.heads.support ∧ a.target = ⟨B.root, .pending⟩ ∧
        ∀ b ∈ q.heads.held, b.signer = k → b = a := by
  obtain ⟨hi, -, -, -, A, hreg, -, hpool, -, -⟩ := regular_event hv y hq hk
  have pooled : ∀ b ∈ q.heads.held, b.slot = s ∧
      ∃ w, (b, w) ∈ (Reads.atCut r y (i + 1)).node.ac.heads := fun b hb =>
    let ⟨u, hu, hbs⟩ := (AC.regTally_iff.mp hreg).2.2.2.2.1 b hb
    ⟨hbs.trans hs, u, hpool _ hu⟩
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hbs, u, hu⟩ := pooled b hb
    exact hbs ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv y (i + 1))).2 _ hu
  have time := (tallyRead_timing hv hi hq).1 hk |>.1
  change r.2.cutTime (i + 1) = _ at time
  obtain ⟨H, sub, -, half, seat⟩ := honest_seats_majority hv healthy hi hg
    (by rw [time, hs]; linarith only [r.1.ΔAC_pos])
    (fun b hb => ⟨(pooled b hb).1, .inl (pooled b hb).2⟩)
    casts (P := fun a => a.target = ⟨B.root, .pending⟩) fun a j he has _ => by
      have ht := target a j he has
      obtain ⟨p, hp, hem, hph⟩ := emittedAt_iff.mp he
      rcases regular_read_supports_honest_cast hv hnc hnet hp hem hph has hg hq hk hs hy hz
        (by rw [ht]; exact hFB)
        (by rw [ht]; exact fun D hD hr => ⟨((hshape D hD hr).trans has.symm).le, fun _ => rfl⟩)
        with ⟨hh, hsup⟩ | ⟨b, hb, c, hc, hne, -, -, hbk, hck, -⟩
      exacts [.inl ⟨hh, hsup, ht⟩, .inr ⟨b, hb, c, hc, hne, hbk, hck⟩]
  exact ⟨H, sub, half, fun k hk =>
    let ⟨_, _, a, ha, hak, _, hsup, uniq, ht, _⟩ := seat k hk
    ⟨a, ha, hak, hsup, ht, uniq⟩⟩

/-- More than half of the seats, whose only held vote is an early resolved vote for the candidate
`b`, confirm `b`. The regular call then records `b` and locks it, unless the anchor conflicts. -/
private theorem regular_confirms_of_majority {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {s : Nat} {t : Time} {b : Node} (finite : Φ.tree.Finite)
    (root : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (candidate : Confirmation.Candidate Φ s b) (hgen : b.root ≠ sp.genesisRoot)
    {seats H : Finset (Fin sp.n)} (sub : H ⊆ (A.headView Φ s ⊤).participants)
    (size : seats.card = sp.committeeSize) (majority : seats.card < 2 * H.card)
    (part : (A.headView Φ s ⊤).participants ⊆ seats)
    (support : ∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
      a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support ∧
      a.target = b ∧ ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a) :
    Confirmation.getConfirmation Φ s {A.headView Φ s ⊤ with support :=
      (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support} = some b ∧
    ((Extends Φ b (AC.anchor sp A Φ t) ∨ Extends Φ (AC.anchor sp A Φ t) b) →
      Extends Φ b (AC.regular sp A Φ t s).latestConfirmed ∧
        (⟨b, s, true, AC.fastExpiry sp A Φ t s⟩ : Lock) ∈ (AC.regular sp A Φ t s).locks) := by
  classical
  let D : Declaration sp.n Node := {A.headView Φ s ⊤ with
    support := (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support}
  have hseats : D.participants.card ≤ seats.card := Finset.card_le_card part
  have hscore : H.card ≤ D.score (Extends Φ b) :=
    (AC.score_bounds (D := D) seats H part support).1 (.refl : Extends Φ b b)
  have roots : ∀ {p : Node → Prop}, (∀ x, p x → Confirmation.Candidate Φ s x) →
      ∀ x, p x → ∃ B ∈ Φ.tree, B.root = x.root := by
    intro p hp x hx
    obtain ⟨B, hB, -, hr, -⟩ := hp x hx
    exact ⟨B, hB, hr⟩
  let p := fun x => Confirmation.Candidate Φ s x ∧ D.participants.card < 2 * D.score (Extends Φ x)
  have hp : p b := ⟨candidate, by omega⟩
  have hc : Confirmation.getConfirmation Φ s D = some b := by
    apply Confirmation.deepest_eq_of_top finite root hp _ (roots fun _ h => h.1)
    intro x hx
    by_contra hn
    have hscore' : D.score (Extends Φ x) ≤ (D.participants \ H).card :=
      (AC.score_bounds D.participants H (Finset.Subset.refl _) support).2 hn
    have hcard := Finset.card_sdiff_of_subset (show H ⊆ D.participants from sub)
    have h := hx.2
    omega
  refine ⟨hc, fun anchor => ?_⟩
  have veto : ¬ AC.veto sp A Φ t b := fun h => anchor.elim h.1 h.2
  unfold AC.regular
  dsimp only
  rw [hc]
  dsimp only
  simp only [veto, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · unfold AC.record
    split
    · assumption
    · exact .refl
  · apply List.mem_append_left
    apply List.mem_append_left
    rw [Confirmation.deepest_eq_of_top finite root
      ⟨⟨candidate, fun h => hgen (congrArg Node.root h), .refl, veto⟩, by
      rw [← size]; change seats.card ≤ 2 * D.score (Extends Φ b); omega⟩
      (fun x hx => hx.1.2.2.1) (roots fun _ hx => hx.1.1)]
    exact List.mem_singleton_self _

theorem batch_root_of_support {n s : Nat} {A : State n} {Φ : Frame n}
    {a : HeadVote n} {cut : Goldilocks.AC.ETime} (ha : a ∈ (A.headView Φ s cut).support) :
    ∃ B ∈ Φ.tree, B.root = a.target.root := by
  classical
  unfold State.headView Pool.read at ha
  have ht := (Finset.mem_filter.mp ha).2
  unfold State.headStamp at ht
  split at ht
  · rename_i h
    obtain ⟨B, hB, hr, _, _⟩ := h
    exact ⟨B, hB, hr⟩
  · exact (not_top_lt ht).elim

/-- A recorded confirmation before the regular batch of slot `s` is of an earlier slot, of slot `s`,
or an optimistic one of slot `s + 1`, strictly before the batch. Its slot is the one of the call,
not that of the confirmed node. -/
private theorem batch_origin_age (hv : (epbsSystem ep V).Valid r)
    {v : V} {i j s : Nat} (hij : i < j) (hj : j < r.2.events.length)
    (ht : evtTime r j = slotStart r s + 6 * r.1.ΔAC) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v i) (kind : q.kind = .regular ∨ q.kind = .optimistic) :
    q.slot < s ∨ q.slot = s ∨
      (q.slot = s + 1 ∧ q.kind = .optimistic ∧ evtTime r i < evtTime r j) := by
  have time := evtTime_mono hv hij.le hj
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hreg, hopt⟩ := tallyRead_timing hv (hij.trans hj) hq
  rw [ht, slotStart] at time ⊢
  rcases kind with hk | hk
  · have h := (hreg hk).1
    exact (Int.ofNat_le.mp (le_of_mul_le_mul_left
      (show 4 * r.1.ΔAC * (q.slot : Int) ≤ 4 * r.1.ΔAC * s by linarith only [h, time])
      (by linarith only [hΔ]))).lt_or_eq.imp_right .inl
  · obtain ⟨lo, hi⟩ := hopt hk
    have hle : q.slot < s + 2 := Int.ofNat_lt.mp (lt_of_mul_lt_mul_left
      (show 4 * r.1.ΔAC * (q.slot : Int) < 4 * r.1.ΔAC * ((s + 2 : Nat) : Int) by
        push_cast; linarith only [lo, time, hΔ]) (by linarith only [hΔ]))
    by_cases h : q.slot = s + 1
    · refine .inr (.inr ⟨h, hk, ?_⟩)
      rw [h] at hi
      push_cast at hi
      linarith only [hi]
    · omega

/-- The slot comes from the particular successful call, not from the beacon's
proposal slot or the age of a subsequently retained lock. -/
def ConfirmationAtSlot (r : (epbsSystem ep V).Run) (v : V) (i p m : Nat) (w : Node) : Prop :=
  ∃ e, (eventLog r v i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
    ((∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
      q.kind = .regular ∧ q.slot = m ∧
        Confirmation.getConfirmation q.frame q.slot q.heads = some w) ∨
      let sp := Family.params (Reads.atCut r v i)
      let t := evtTime r i
      let Φ := eraseFrame ℓ.frame
      sp.slot t = m ∧ ∃ U, OptimisticInput e ℓ t U ∧ Confirmation.optimisticSelect sp Φ t
        (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some w)

/-- **Opening-comparison inputs for an indexed lock origin, in consumer form.** `older`: an older
origin confirmation `w` is comparable with the opening, given an honest opening cast; `heads`: at an
optimistic origin of slot `s + 1`, every honest slot-`s + 1` cast before the batch extends the
opening. `BatchOriginRules.toHeads` derives them from `BatchOriginRules`. -/
structure BatchOriginRulesHeads (r : (epbsSystem ep V).Run)
    (g z : Time) (j s : Nat) (x w : Node) : Prop where
  older : ∀ v i p m, i < j → r.2.point.HonestAt v (evtTime r i) →
    ConfirmationAtSlot r v i p m w → m < s →
    ∀ k a, EmittedAt r a k → a.slot = s → evtTime r k ≤ z → a.target = x →
    CompatibleNodes r x w
  heads : ∀ v (i p : Nat), i < j → r.2.point.HonestAt v (evtTime r i) →
      ∀ (e : LogEntry (Family.params (Reads.atCut r v i))), (eventLog r v i)[p]? = some e →
      ∀ ℓ, e.cut = .ac ℓ →
      let sp := Family.params (Reads.atCut r v i)
      let t := evtTime r i
      let Φ := eraseFrame ℓ.frame
      let m := sp.slot t
      ∀ U, OptimisticInput e ℓ t U → Confirmation.optimisticSelect sp Φ t
        (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ m ⊤) = some w →
        m = s + 1 → ∀ k a, EmittedAt r a k → a.slot = m → evtTime r k < evtTime r j →
          RunExtends r x a.target

private theorem BatchOriginRulesHeads.comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {j s : Nat} {x w : Node}
    {q₀ : Tally (Fintype.card V)} (read : RegularRead r y j q₀ s x)
    (ht : evtTime r j = slotStart r s + 6 * r.1.ΔAC) (hw : EventWithin r j w)
    {g z : Time} (net : NetService r g z) (hg : g ≤ slotStart r s)
    (freeze : slotStart r s + 3 * r.1.ΔAC ≤ z) (hz : evtTime r j ≤ z)
    (fault : ∀ m, s ≤ m → m ≤ s + 1 → SeatHonestMajority r m)
    (unanimous : ∀ v i e ℓ em a, r.2.point.HonestAt v (evtTime r i) →
      e ∈ eventLog r v i → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head a →
      a.slot = s → evtTime r i ≤ z → a.target = x)
    {k₀ : Nat} {a₀ : HeadVote (Fintype.card V)} (cast : EmittedAt r a₀ k₀)
    (castSlot : a₀.slot = s) (castTime : evtTime r k₀ ≤ z) (castTarget : a₀.target = x)
    (rules : BatchOriginRulesHeads r g z j s x w) : CompatibleNodes r x w := by
  have hj := (regularRead_iff.mp read).1
  obtain ⟨v, i, p, hij, honest, e, he, ℓ, hℓ, h⟩ := hw
  have older (m : Nat) (origin : ConfirmationAtSlot r v i p m w) (age : m < s) :=
    rules.older v i p m hij honest origin age k₀ a₀ cast castSlot castTime castTarget
  rcases h with h | h
  · obtain ⟨q, hq, kind, select⟩ := h
    have hRead := (mem_talliesAt_iff hv).mpr ⟨p, e, he, by rwa [tallyDelta_eq]⟩
    rcases batch_origin_age hv hij hj ht hRead (.inl kind) with old | same | ⟨-, opt, -⟩
    · exact older q.slot ⟨e, he, ℓ, hℓ, Or.inl ⟨q, hq, kind, rfl, select⟩⟩ old
    · have other : RegularRead r v i q s w := regularRead_iff.mpr
        ⟨hij.trans hj, honest, hRead, kind, same, same ▸ select⟩
      exact nodesComparable_iff.mp (regularReads_comparable_of_relayed hv hnc
        (regularRelayed_of_netService hv net) read other hg freeze)
    · rw [kind] at opt; cases opt
  · obtain ⟨U, input, select⟩ := h
    let sp := Family.params (Reads.atCut r v i)
    let t := evtTime r i
    let m := sp.slot t
    let Φ := eraseFrame ℓ.frame
    let q : Tally sp.n := ⟨.optimistic, Φ, t, m, U.headView Φ m ⊤, none, none, none⟩
    have hq : q ∈ Reads.talliesAt r v i := (mem_talliesAt_iff hv).mpr
      ⟨p, e, he, by rw [tallyDelta_eq]; exact selection_tally_at_call hv he hℓ input select⟩
    have supporter (lo : s ≤ m) (hi : m ≤ s + 1) :
        ∃ a k, k ≤ i ∧ EmittedAt r a k ∧ a.slot = m ∧ RunExtends r w a.target := by
      obtain ⟨count, support⟩ := optimistic_quorum (L := Reads.atCut r v i) (q := q) rfl
        (Compat.confirms_iff.mpr (.inr ⟨rfl, _, _, select⟩))
      obtain ⟨a, k, hki, emitted, slot, below, -⟩ := optimistic_supporter_emitted hv (hij.trans hj)
        honest hq rfl (evtTime_bounds hv (hij.trans hj)).2 (by
          rw [← headSeats_card hv]
          exact seatHonestMajority_iff.mp (fault m lo hi) (headSeats_nonempty hv v m)) count support
      exact ⟨a, k, hki, emitted, slot, below⟩
    rcases batch_origin_age hv hij hj ht hq (.inr rfl) with h | h | ⟨h, -, before⟩
    · exact older m ⟨e, he, ℓ, hℓ, Or.inr ⟨rfl, U, input, select⟩⟩ h
    · obtain ⟨a, k, hki, emitted, slot, below⟩ :=
        supporter h.ge (h.le.trans (Nat.le_succ s))
      have target := emittedAt_target_of_unanimous hv emitted (slot.trans h)
        ((evtTime_mono hv (hki.trans hij.le) hj).trans hz) unanimous
      exact Or.inr (target ▸ below)
    · obtain ⟨a, k, hki, emitted, slot, below⟩ :=
        supporter ((Nat.le_succ s).trans h.ge) h.le
      exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc
        (rules.heads v i p hij honest e he ℓ hℓ U input select h k a emitted slot
          ((evtTime_mono hv hki (hij.trans hj)).trans_lt before)) below)

/-- Compare the opening with the actual regular-call anchor by following a live lock back
to the stored lock and then to its indexed confirmation. The floor needs no origin. -/
private theorem batchAnchor_comparable_of_origins (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {j : Nat} {t : Time} {x : Node}
    (hon : HonestCut r y j) (floor : RunExtends r ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ x)
    {A : State (Fintype.card V)} (origins : ∀ l ∈ A.locks,
      (Family.params (Reads.atCut r y j)).slot t ≤ l.expiry → CompatibleNodes r x l.target) :
    let L := Reads.atCut r y j
    CompatibleNodes r x (AC.anchor (Family.params L) A
      (eraseFrame (Goldilocks.Node.frame L.node)) t) := by
  intro L
  rcases AC.anchor_cases (sp := Family.params L) (A := A)
      (Φ := eraseFrame (Goldilocks.Node.frame L.node)) (t := t) with ha | ⟨l, hl, ha⟩
  · rw [ha]; exact Or.inr floor
  rw [← ha]
  obtain ⟨l₀, h₀, hexp, _, _, _, _, _, hbelow⟩ := AC.mem_live hl
  have hr := runExtends_of_honestCut hv hon (extends_of_erase (fun _ h => h) hbelow)
  rcases origins l₀ h₀ hexp with hxl | hlx
  · exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc hxl hr)
  · exact Or.inr (runExtends_trans hr hlx)

/-- Initialize protection from the regular batch of an opening, with each live lock either given
an origin with the rules in consumer form (`BatchOriginRulesHeads`) or directly comparable with the
opening (only the lock's target matters to the anchor). The votes and old locks are checked in the
logged frame; the fresh lock is made live in the read frame. An already advanced floor requires
neither local witness. -/
theorem protectedPrefixAt_batch_targets {g : Time} {y : V} {i : Nat} {B : Beacon (Fintype.card V)}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    (healthy : HealthyFor r g)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot)
    (ready : ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC))
    {z : Time}
    (input : let s := B.slot
      let x : Node := ⟨B.root, .pending⟩
      let t := slotStart r s + 6 * r.1.ΔAC
      let k := ((epbsSystem ep V).trace r).endCut t
      let L := Reads.atCut r y k
      let Ψ := Goldilocks.Node.frame L.node
      RunExtends r x ⟨Ψ.F.root, .pending⟩ ∨
      (∀ j e ℓ, r.2.events[j]? = some (.tick y t) →
        e.acPre = {(Reads.atCut r y j).node.ac with
          input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} →
        ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node →
        evtTime r j = t → (eventLog r y j)[0]? = some e →
        e.cut = .ac ℓ → ℓ.call = .tick →
        (∀ l ∈ (Reads.atCut r y j).node.ac.locks,
          (Family.params (Reads.atCut r y j)).slot t ≤ l.expiry →
          (∃ w, EventWithin r j w ∧ RunExtends r l.target w ∧
            BatchOriginRulesHeads r g z j s x w) ∨ CompatibleNodes r x l.target) ∧
        (B ∈ Ψ.tree ∧ ∀ C ∈ L.node.fg.tree, Ψ.Anc Ψ.F C → Ψ.Anc C B →
          C ∈ Ψ.viableTree L.node.fg.tree)))
    (net : NetService r g z) (deadline : slotStart r B.slot + 6 * r.1.ΔAC ≤ z)
    (hzH : z ≤ r.2.horizon) (proposed : Proposed ep r i B) (opening : B ∈ HonestBlocks r)
    (unanimous : ∀ x j e ℓ em a, r.2.point.HonestAt x (evtTime r j) →
      e ∈ eventLog r x j → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head a →
      a.slot = B.slot → evtTime r j ≤ z → a.target = ⟨B.root, .pending⟩) :
    ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut
      (slotStart r B.slot + 6 * r.1.ΔAC)) ⟨B.root, .pending⟩ := by
  let s := B.slot
  let t := slotStart r s + 6 * r.1.ΔAC
  let k := ((epbsSystem ep V).trace r).endCut t
  let L := Reads.atCut r y k
  rcases input with floor | evidence
  · exact Or.inl floor
  obtain ⟨j, e, ℓ, hj, he, _, hc, htick, hev, hpre, hframe, ht, fields⟩ :=
    batch_regularCall_at_endCut hv ready
  let sp := Family.params (Reads.atCut r y j)
  have hjk : j < k := event_lt_endCut (List.getElem?_eq_some_iff.mp hev).1 hj.le
  have hk : k ≤ r.2.events.length := Nat.findGreatest_le _
  have hon := (ready.readyCut_endCut hv).2.2.1
  let Δ := r.1.ΔAC
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hg' : max g 0 ≤ slotStart r s := by linarith only [hg, hΔ]
  have joined := batch_joined_of_healthy (j := j) hv healthy hg' (y := y)
  obtain ⟨origins, hB, lineViable⟩ := evidence j e ℓ hev hpre hframe hj he hc htick
  let Ψ := Goldilocks.Node.frame L.node
  have viable : B ∈ Ψ.viableTree Ψ.tree := by
    obtain ⟨_, hFB, W, _, hW, hBW⟩ :=
      lineViable B hB.1 (Goldilocks.Anc.restrict .refl hB.2) .refl
    exact ⟨hB, hFB, W, ⟨hW.1, hW.2.1⟩, hW, hBW⟩
  have endFloor := viable.2.1.mono fun _ h => store_subset_honestBlocks hv hk hon h.1
  have hFB := ((Family.F_anc_le hv y (show j + 1 ≤ k by omega)).mono
    (store_subset_honestBlocks hv hk hon)).trans endFloor
  have hgz : g ≤ slotStart r s := (le_max_left g 0).trans hg'
  have hfz : slotStart r s + 3 * Δ ≤ z := by linarith only [deadline, hΔ]
  have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr fun h => by
    change max g 0 + 4 * Δ ≤ slotStart r s at hg
    rw [h] at hg
    simp only [slotStart, Nat.cast_zero, mul_zero] at hg
    linarith only [hg, hΔ, le_max_right g (0 : Time)]
  have hprev : g ≤ slotStart r (s - 1) := by
    change g ≤ 4 * Δ * ((s - 1 : Nat) : Time)
    rw [Nat.cast_sub hs, Nat.cast_one]
    change max g 0 + 4 * Δ ≤ 4 * Δ * (s : Time) at hg
    linarith only [hg, le_max_left g (0 : Time)]
  have target a j (he : EmittedAt r a j) (has : a.slot = s) : a.target = ⟨B.root, .pending⟩ := by
    refine emittedAt_target_of_unanimous hv he has ?_ unanimous
    have time := (emittedAt_time hv he).2
    rw [has] at time
    exact time.trans (by change slotStart r s + Δ ≤ z; linarith only [hfz, hΔ])
  have casts := honest_seat_casts hv hzH healthy.awake s hs hprev hfz
  have hkH : r.2.cutTime (j + 1) = t := hj
  have seats m (hlo : s ≤ m) (hhi : m ≤ s + 1) : SeatHonestMajority r m := by
    have lo : slotStart r s ≤ 4 * Δ * m := slotStart_mono r hlo
    have hi : 4 * Δ * m ≤ 4 * Δ * ((s + 1 : Nat) : Time) := slotStart_mono r hhi
    have hT : 4 * Δ * (s : Time) + 6 * Δ ≤ r.2.horizon := ready.2.1
    push_cast at hi
    exact seatHonestMajority_of_healthy healthy (by linarith only [hg', lo, hΔ])
      (by linarith only [hi, hT, hΔ])
  obtain ⟨hslot, hphase⟩ := batch_regularPhase (r := r) y j s
  have tally := regularTally_mem_talliesAt hv hev joined hslot hphase
  have sameOpening D (hD : D ∈ HonestBlocks r) (hr : D.root = B.root) : D = B :=
    (heldBlocks_coherent hv hnc).1
      (honestBlocks_subset_held hD) (honestBlocks_subset_held opening) hr
  obtain ⟨participants, H, subset, half, supporters⟩ := openingTally_supporters
    (s := s) hv hnc net healthy tally rfl rfl (hkH ▸ ready.2.2.1) hgz hfz
      (fun D hD hr => (sameOpening D hD hr).symm ▸ hFB)
      (fun D hD hr => congrArg (fun C => C.slot) (sameOpening D hD hr)) casts target
  obtain ⟨m, hm⟩ : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, _, _, hsup, har, _⟩ := supporters m hm
  have size : (r.2.sel (.c1 s)).card = sp.committeeSize := headSeats_card hv s
  obtain ⟨D, ⟨C, hC, rfl⟩, hr⟩ := batch_root_of_support hsup
  rw [har] at hr
  have hCeq := (heldBlocks_coherent hv hnc).1
    (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, j, hC.1⟩)
    (honestBlocks_subset_held opening) hr
  subst C
  have : Nonempty V := ⟨y⟩
  obtain ⟨k₀, hk₀, honest₀⟩ := exists_honest_seat hv
    (committeeHonestHalf_of_healthy_gst hv healthy hgz) le_rfl
    (by change slotStart r s ≤ _; linarith only [hfz, hzH, hΔ]) (Fintype.card_pos_iff.mpr this)
  obtain ⟨c₀, c, emitted, -, castSlot⟩ := casts k₀ hk₀ honest₀
  have sent : evtTime r c ≤ z := by
    have time := (emittedAt_time hv emitted).2
    rw [castSlot] at time
    exact time.trans (by change slotStart r s + Δ ≤ z; linarith only [hfz, hΔ])
  let Φ := eraseFrame (Goldilocks.Node.frame (Reads.atCut r y j).node)
  have candidate : Confirmation.Candidate Φ s ⟨B.root, .pending⟩ :=
    ⟨eraseBlock B, ⟨B, hC, rfl⟩, anc_erase (Goldilocks.Anc.restrict .refl hC.2), rfl, Or.inl rfl⟩
  have hgen : B.root ≠ sp.genesisRoot := by
    obtain ⟨o, _, item, _, _, hp⟩ := proposed.2
    rw [hp]
    change Wire.taggedRoot ep.genesisRoot (r.2.hash item) ≠ ep.genesisRoot
    unfold Wire.taggedRoot
    split <;> omega
  have held : ∃ C ∈ Ψ.tree, C.root = B.root := ⟨B, viable.1, rfl⟩
  have above : Extends Ψ ⟨Ψ.F.root, .pending⟩ ⟨B.root, .pending⟩ := by
    have hb := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).2.1
    apply anchored_of_bound _ _ held
    · intro C hC
      exact Goldilocks.Anc.restrict .refl hC.2
    · exact boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hb C hC.1 P hP.1
  have joinedPre : AC.joined sp (eraseState e.acPre) t := by
    rw [hpre]
    exact joined
  obtain ⟨locks, record⟩ := fields joinedPre
  obtain ⟨finite, root, floorMem, anchored, _⟩ := Family.frame_wellFormed_atCut r y j
  rw [hframe] at locks record
  have hjhon : HonestCut r y j := ⟨hjk.le.trans hk, fun hf => ready.2.2.1
    (r.2.point.faultyAt_mono ((cutTime_le hv (Nat.le_succ j) (hjk.trans_le hk)).trans hj.le) hf)⟩
  have selected := regular_confirms_of_majority (A := eraseState e.acPre) (sp := sp)
    (t := t) finite root candidate hgen (by rw [hpre]; exact subset) size half
      (by rw [hpre]; exact participants) (by rw [hpre]; exact supporters)
  have ⟨_, read⟩ : ∃ q, RegularRead r y j q s ⟨B.root, .pending⟩ := by
    refine ⟨_, regularRead_iff.mpr
      ⟨(List.getElem?_eq_some_iff.mp hev).1, hkH ▸ ready.2.2.1, tally, rfl, rfl, ?_⟩⟩
    have result := selected.1
    rw [hpre] at result
    exact result
  have preFloor := anchored ⟨B.root, .pending⟩ ⟨eraseBlock B, ⟨B, hC, rfl⟩, rfl⟩
  have anchor := batchAnchor_comparable_of_origins (t := t) hv hnc hjhon
    (runExtends_of_honestCut hv hjhon (extends_of_erase (fun _ h => h) preFloor))
    (A := eraseState e.acPre) (fun l hl hexp => by
      rcases origins l (by rw [hpre] at hl; exact hl) hexp with ⟨w, hw, hLw, rules⟩ | hcmp
      · have hcmp := BatchOriginRulesHeads.comparable hv hnc read hj hw net hgz hfz
          (hj.trans_le deadline) seats unanimous emitted castSlot sent (target _ _ emitted castSlot)
          rules
        rcases hcmp with hxw | hwx
        · exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc hxw hLw)
        · exact Or.inr (runExtends_trans hLw hwx)
      · exact hcmp)
  obtain ⟨_, ⟨D, hD, rfl⟩, hDr⟩ :=
    AC.anchor_root (A := eraseState e.acPre) (t := t) floorMem
  have hcomp := anchor.imp (erased_of_run hv hnc hjhon ⟨B, hC, rfl⟩ ⟨D, hD, hDr⟩)
    (erased_of_run hv hnc hjhon ⟨D, hD, hDr⟩ ⟨B, hC, rfl⟩)
  obtain ⟨written, lock⟩ := selected.2 hcomp
  have hr := frame_path_later hv hnc hjk.le hjhon ⟨hk, hon⟩ hC viable.1
    (extends_of_erase (fun _ h => h) written)
  have hslot := (batch_regularPhase (r := r) y k s).1
  have hexp := AC.slot_le_fastExpiry (sp := sp) (A := eraseState e.acPre)
    (Φ := eraseFrame (Goldilocks.Node.frame (Reads.atCut r y j).node)) (t := t) (s := s) (by
      rw [(batch_regularPhase (r := r) y j s).1]; omega)
  refine protectedPrefixAt_of_lock ⟨above, record.symm ▸ hr, ⟨B, viable, rfl, Or.inl rfl⟩,
    locks.symm ▸ lock, ?_, .refl, held⟩
  change (Family.params L).slot L.time ≤ _
  rw [ht, hslot]
  exact (batch_regularPhase (r := r) y j s).1 ▸ hexp

open Model in
/-- The strict post-deadline read condition orders cuts even in a batch of
equal-time events at the deadline. -/
theorem batch_endCut_le_of_later {d : Time} {j : Nat}
    (hv : (epbsSystem ep V).Valid r) (later : d < r.2.cutTime j) :
    ((epbsSystem ep V).trace r).endCut d ≤ j := by
  let k := ((epbsSystem ep V).trace r).endCut d
  change k ≤ j
  by_contra! order
  have hk : k ≤ r.2.events.length := Nat.findGreatest_le _
  have timed : r.2.cutTime k ≤ d := by
    have pos : 0 < k := (Nat.zero_le j).trans_lt order
    obtain ⟨i, _, hi, ht⟩ := Nat.findGreatest_pos.mp
      (show 0 < Nat.findGreatest (fun i => r.2.cutTime i ≤ d) r.2.events.length from pos)
    exact Nat.findGreatest_spec (P := fun i => r.2.cutTime i ≤ d) hi ht
  have mono := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  exact (not_le_of_gt later) ((mono j k order.le hk).trans timed)

/-- Full participation makes an honest later reader ready at an earlier represented
deadline, provided the earlier catch-up window is itself after GST. -/
theorem readyRead_earlier_of_healthy {g d t : Time} {y : V}
    (healthy : HealthyFor r g)
    (hd : 0 ≤ d) (hdt : d ≤ t) (ready : ReadyRead ep r y t)
    (catchStart : max g 0 ≤ max 0 (d - (epbsSystem ep V).cDur (epbsContract ep) r - 1)) :
    ReadyRead ep r y d := by
  refine ⟨hd, hdt.trans ready.2.1, ?_, ?_⟩
  · exact fun hf => ready.2.2.1 (r.2.point.faultyAt_mono hdt hf)
  · intro u hu hud
    exact healthy.awake y u (catchStart.trans hu) (hud.trans (hdt.trans ready.2.1))
      (fun hf => ready.2.2.1 (r.2.point.faultyAt_mono (hud.trans hdt) hf))

/-- A drained slot leaves enough time after the reset snapshot for the full
catch-up window at its regular confirmation deadline. -/
theorem batch_catchStart_of_drain {g a : Time} {s : Nat} (ha : resetCut r g ≤ a)
    (hs : drainTime ep r a ≤ s) :
    max g 0 ≤ max 0 (slotStart r s + 6 * r.1.ΔAC -
      (epbsSystem ep V).cDur (epbsContract ep) r - 1) := by
  let Δ := r.1.ΔAC
  let L : Time := 4 * Δ
  let G := max g 0
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hL : 0 < L := Int.mul_pos (by decide) hΔ
  have hG : 0 ≤ G := le_max_right g 0
  have hq : 0 ≤ G / L := Int.ediv_nonneg hG hL.le
  have hsnap : L * (G / L + 3) ≤ a := by
    change L * (((G / L).toNat + 3 : Nat) : Time) ≤ a at ha
    push_cast at ha
    rwa [Int.toNat_of_nonneg hq] at ha
  have hdiv : G / L + 3 ≤ a / L := by
    apply (Int.le_ediv_iff_mul_le hL).2
    rwa [mul_comm]
  have hcast : G / L + 3 + 9 ≤ (s : Time) := by
    have hk : (2 : Time) ≤ (ep.k : Time) := by exact_mod_cast ep.two_le_k
    change (a / L).toNat + 2 * ep.k + 5 ≤ s at hs
    have hs' : ((a / L).toNat : Time) + 2 * (ep.k : Time) + 5 ≤ (s : Time) := by
      exact_mod_cast hs
    have hnon : 0 ≤ a / L := le_trans (by linarith only [hq]) hdiv
    rw [Int.toNat_of_nonneg hnon] at hs'
    linarith only [hk, hdiv, hs']
  have hm := mul_le_mul_of_nonneg_left hcast hL.le
  have hmod := Int.emod_lt_of_pos G hL
  have hrem := Int.emod_add_mul_ediv G L
  apply le_max_of_le_right
  change G ≤ L * (s : Time) + 6 * Δ - 19 * Δ - 1
  rw [mul_add, mul_add] at hm
  change G % L < 4 * Δ at hmod
  change G % L + L * (G / L) = G at hrem
  change L * (G / L) + (4 * Δ) * 3 + (4 * Δ) * 9 ≤ L * (s : Time) at hm
  have hΔ1 : (1 : Time) ≤ Δ := hΔ
  linarith only [hm, hmod, hrem, hΔ1]

/-- Put the later query's reader at the opening's actual regular deadline. -/
theorem readyRead_batch_of_drained {g a z t : Time} {s : Nat} {y : V}
    (drained : DrainedFrom r g rh a s z)
    (hdt : slotStart r s + 6 * r.1.ΔAC ≤ t) (ready : ReadyRead ep r y t) :
    ReadyRead ep r y (slotStart r s + 6 * r.1.ΔAC) := by
  have hslot : 0 ≤ slotStart r s :=
    mul_nonneg (mul_nonneg (by decide) r.1.ΔAC_pos.le) (Int.natCast_nonneg s)
  have hd := add_nonneg hslot (mul_nonneg (by decide) r.1.ΔAC_pos.le : (0 : Time) ≤ 6 * r.1.ΔAC)
  exact readyRead_earlier_of_healthy drained.healthy hd hdt ready
    (batch_catchStart_of_drain (drained.bound.cut_lt_reset drained.reset.isReset).le drained.drain)

/-- End-of-time cuts preserve the order of query times, including equal deadlines. -/
theorem read_endCut_le {d t : Time} (h : d ≤ t) :
    ((epbsSystem ep V).trace r).endCut d ≤ ((epbsSystem ep V).trace r).endCut t := by
  unfold Trace.endCut
  exact Nat.findGreatest_mono_left (fun _ hs => hs.trans h) _

/-- The proposer of an honest proposal is honest at the cut before it. -/
theorem HonestProposal.cut_honest (hv : (epbsSystem ep V).Valid r) {j : Nat}
    {D : Beacon (Fintype.card V)} (h : HonestProposal r j D) :
    HonestCut r (r.2.key D.proposer) j := by
  have hj := (List.getElem?_eq_some_iff.mp h.1.1).1
  exact ⟨hj.le, fun hf => h.2 (r.2.point.faultyAt_mono ((cutTime_le hv (Nat.le_succ j) hj).trans
    ((proposed_evtTime h.1).le.trans (le_add_of_nonneg_right r.1.ΔAC_pos.le))) hf)⟩

/-- At gap two the later proposal reads the pre-event FG store. Its predecessor
committee has an honest majority, and its honest seats have already cast by `z`.
This does not say which line those casts follow. -/
theorem final_gap_two_predecessor {g a z : Time} {u j : Nat}
    {C D : Beacon (Fintype.card V)} (healthy : RunHealthy r g) (drained : DrainedFrom r g rh a u z)
    (hu : u ≤ C.slot) (gap : D.slot = C.slot + 2) (hz : slotStart r D.slot ≤ z) :
    let s := C.slot + 1
    let y := r.2.key D.proposer
    (proposalRead ep r j y (slotStart r D.slot)).node.fg = (Reads.atCut r y j).node.fg ∧
      CommitteeHonestHalf r s ∧
      ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
        ∃ b i, EmittedAt r b i ∧ b.signer = k ∧ b.slot = s := by
  intro s y
  have : Nonempty V := ⟨y⟩
  have hΔ := r.1.ΔAC_pos
  have hg : g ≤ slotStart r C.slot := (gst_le_of_drained drained).trans
    (slotStart_mono r ((Nat.sub_le _ _).trans hu))
  have hdeadline : slotStart r s + 3 * r.1.ΔAC ≤ z := by
    have hstart : slotStart r D.slot = slotStart r s + 4 * r.1.ΔAC := by
      have hslot : D.slot = s + 1 := gap
      rw [hslot, slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one, slotStart]
    linarith only [hz, hstart, hΔ]
  refine ⟨?_, committeeHonestHalf_of_healthy_gst healthy.clean.1 healthy.healthy
    (hg.trans (slotStart_mono r (Nat.le_succ _))), ?_⟩
  · rw [gap]
    exact proposalRead_fg_eq_atCut r y j s
  · exact honest_seat_casts healthy.clean.1 drained.le_horizon healthy.healthy.awake s
      (Nat.succ_pos _) (by simpa only [slotStart, s, Nat.add_sub_cancel] using hg) hdeadline

open Goldilocks Family FGProjection.RunCuts in
/-- A high carrier with a directional predecessor cast needs only the lines of the
high FG sources before the proposal. The same lines compare its finalized floor
and give viability above that floor, without a cast of the new proposal. -/
theorem final_seed_viable_or_below_floor_of_lines {g a z : Time} {u j p s : Nat}
    (healthy : RunHealthy r g) (drained : DrainedFrom r g rh a u z)
    {C D : Beacon (Fintype.card V)} (held : C ∈ HonestBlocks r)
    (high : HighAt r rh C.root) (proposed : HonestProposal r j D)
    (hs : D.slot = s + 1) (hg : g ≤ slotStart r s) (hz : slotStart r D.slot ≤ z)
    {b : HeadVote (Fintype.card V)} {i : Nat} (cast : EmittedAt r b i) (hsb : b.slot = s)
    (direction : RunExtends r ⟨C.root, .pending⟩ b.target)
    (lines : ∀ l n, n ≤ j →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) rh l n →
      RootsComparable r l.target.root C.root)
    {e : LogEntry (params (Reads.atCut r (r.2.key D.proposer) j))}
    (he : (eventLog r (r.2.key D.proposer) j)[p]? = some e) :
    let y := r.2.key D.proposer
    let Φ := Node.frame (proposalRead ep r j y (slotStart r D.slot)).node
    Anc (HonestBlocks r) C (fgBeforeCall r y j p).F ∨ C ∈ Φ.viableTree Φ.tree := by
  intro y Φ
  have : Nonempty V := ⟨y⟩
  obtain ⟨hv, hnc⟩ := healthy.clean
  have half := committeeHonestHalf_of_healthy_gst hv healthy.healthy
    (g_le_floor g (4 * r.1.ΔAC) (Int.mul_pos (by decide) r.1.ΔAC_pos))
  have sources := attSourcedByLock_high hv hnc
    (highSourceFloor_of hv hnc drained half)
  have coh := heldBlocks_coherent hv hnc
  obtain ⟨x, k, hk, hx, X, hX, hXr, hXh⟩ := highAt_iff.mp high
  have hXC : X = C := coh.1 (mem_heldBlocks.mpr ⟨x, k, hX⟩) (honestBlocks_subset_held held) hXr
  subst X
  have hy := proposed.cut_honest hv
  have hfg : (proposalRead ep r j y (slotStart r D.slot)).node.fg = (Reads.atCut r y j).node.fg :=
    proposalRead_fg_of_pos r y j (proposed_slot_pos proposed.1)
  have floor := voterFinalized_comparable hv hnc drained sources hk hx hX hXh hy.1 hy.2 lines
  rcases opening_seed_viable_of_predecessor_cast ⟨hv, hnc⟩ drained held hX hXh proposed hs hg hz
      (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1) cast hsb direction hfg floor
      (fun hC hF hH => fg_line_viable_step hv drained held j hy.1
        (honestTargetsOnLineBefore_of_lines coh sources lines) y hy.2 C hC hF .refl hH) with h | h
  · exact Or.inl (seed_below_accepting_floor hv proposed he h)
  · exact Or.inr h

open Goldilocks Family in
/-- A recent proposer lock has the predecessor label. Its honest optimistic
supporter gives a common descendant with the earlier anchor by next-slot carry. -/
theorem final_recent_lock_comparable_of_next_ballots {j s : Nat}
    (clean : CleanRun r) {C D : Beacon (Fintype.card V)} (proposed : HonestProposal r j D)
    (hs : D.slot = s + 1) (half : CommitteeHonestHalf r s)
    (next : ∀ b i, EmittedAt r b i → r.2.point.HonestAt (r.2.key b.signer) r.2.horizon →
      b.signer ∈ r.2.sel (.c1 s) → b.slot = s → RunExtends r ⟨C.root, .pending⟩ b.target) :
    let t := slotStart r D.slot
    let y := r.2.key D.proposer
    let L := proposalRead ep r j y t
    let Φ := eraseFrame (Node.frame L.node)
    let A := eraseState L.node.ac
    C ∈ (Node.frame L.node).tree → ∀ l ∈ AC.live (params L) A Φ t, s ≤ l.slot →
      Extends Φ ⟨C.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨C.root, .pending⟩ := by
  intro t y L Φ A held
  have hv := clean.1
  have ht : t = slotStart r (s + 1) := congrArg (slotStart r) hs
  have he : r.2.events[j]? = some (.tick y t) := proposed.1.1
  have hj := (List.getElem?_eq_some_iff.mp he).1
  have htime : evtTime r j = t := proposed_evtTime proposed.1
  have hy := proposed.cut_honest hv
  have hfg : L.node.fg = (Reads.atCut r y j).node.fg :=
    proposalRead_fg_of_pos r y j (proposed_slot_pos proposed.1)
  have hsub : L.node.fg.tree ⊆ HonestBlocks r := hfg ▸ store_subset_honestBlocks hv hy.1 hy.2
  have hreach : L.node.fg.Reachable (epbsAC (params L)).genesisPayload := by
    rw [hfg]
    exact (AC.nodeChain_iff.mp (nodeChain_atCut r y j)).1
  have hslot : (params L).slot t = s + 1 := ht ▸ slot_slotStart L s
  have hpred : (params L).slot t - 1 = s := by omega
  have hlocks : A.locks = (Reads.atCut r y j).node.ac.locks := locks_proposalRead r hv ht he
  have bound := (AC.lockSlot_iff.mp (lockSlot_proposalRead r hv ht he).1).2
  have recent := live_lock_comparable_of_counted_seed clean hreach hsub held (t := t)
  rw [hpred] at recent
  apply recent
  intro m hm hRecent
  have label : m.slot = s := Nat.le_antisymm (bound m hm).1 hRecent
  obtain ⟨v, i, q, x, hw, _⟩ := lock_writer_atCut hv hy.1 hy.2 (hlocks ▸ hm)
  obtain ⟨hi, hil, hvh, hq, hqs, _, hconf, hmx⟩ := writtenBy_iff.mp hw
  have hit : evtTime r i ≤ t := htime ▸ evtTime_mono hv hi.le hj
  have hst : t = 4 * r.1.ΔAC * q.slot + 4 * r.1.ΔAC := by
    rw [ht, hqs, label, slotStart]
    push_cast
    ring
  have kind : q.kind = .optimistic := by
    rcases Compat.confirms_iff.mp hconf with ⟨hk, _⟩ | ⟨hk, _⟩
    · have hclock := ((tallyRead_timing hv hil hq).1 hk).1
      linarith only [hclock, hit, hst, r.1.ΔAC_pos]
    · exact hk
  obtain ⟨count, support⟩ := optimistic_quorum kind hconf
  have htz : t ≤ r.2.horizon := htime ▸ (evtTime_bounds hv hj).2
  have hhalf := committeeHonestHalf_iff.mp half q.slot (by omega)
    (by linarith only [hst, htz, r.1.ΔAC_pos])
  obtain ⟨b, i', _, hb, hbs, hxb, _, honest⟩ := optimistic_supporter_emitted hv hil hvh hq kind
    (evtTime_bounds hv hil).2 hhalf count support
  have bs := hbs.trans (hqs.trans label)
  exact ⟨b, runExtends_trans hmx hxb, next b i' hb honest (bs ▸ emittedAt_seated hv hb) bs⟩

end Consensus.EpbsGoldilocks
end
