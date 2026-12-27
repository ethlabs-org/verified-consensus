module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastLockOrigin
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowWarmCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The cast anchor of a written source in a warm window

For the written locks of the warm floor `s₀`, an honest HEAD cast above a lock records a walk
anchor comparable with the lock (`walkAnchor_comparable_of_writtenAnyHeld`): with its target when
the earlier ballots extend the target, and with its PENDING projection when they only have the
lock's beacon below them (`pendingAnchor_of_writtenAnyHeld`, for `ConfAnchorPendingNode`). Both are
the comparison with a node `x` at the target's root, at or below the target. Labels below the
cast's batch are clipped by the unlock's half cover: after the first successor by the preceding
committee's honest votes; at the first successor by the frozen writer's cover when fast, and
through the held source's saved rows when slow. Labels at or above the batch come from earlier
ballots of the cast slot or from older honest writers, all on the same cast state. A slow written
lock that is not held carries only its confirming regular read, not the saved rows of the slots
before its own, so slow sources are asked to be held. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A held lock**: in an honest node's AC state at a cut. A held slow lock carries the saved
regular rows of its window (`slowLock_window_atCut`). -/
def HeldLock (r : (epbsSystem ep V).Run) (l : Lock) (n : Nat) : Prop :=
  ∃ v, n ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime n) ∧
    l ∈ (Reads.atCut r v n).node.ac.locks

theorem heldLock_iff {l : Lock} {n : Nat} : HeldLock r l n ↔
    ∃ v, n ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime n) ∧
      l ∈ (Reads.atCut r v n).node.ac.locks := Iff.rfl

/-- **The written locks with saved-row provenance for slow sources**: written locks of floor `σ`
held by `z` whose slow members are held locks. Every slow written lock the window callers build
comes from a held lock (`lock_writer_atCut_fast`). -/
abbrev WrittenAnyHeld (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time) : Lock → Nat → Prop :=
  fun l n => WrittenAny r σ z l n ∧ (l.fast = false → HeldLock r l n)

/-- A label of the walk input with a writer in the slot before the cast is comparable with a node
`x` at or below the source's target: through the writer's earlier counted ballot, which extends `x`
(`hcarry`), or through the same-slot written lock. Regular writers cannot have this recent a
label. -/
private theorem retained_of_olderWriter {g z : Time} {σ n j : Nat}
    (hh : RunHealthy r g) (hn : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hσ1 : 1 ≤ σ) (hgσ : g ≤ slotStart r (σ - 1))
    (hgσ' : g ≤ slotStart r σ) {l old : Lock} (hl : WrittenAny r σ z l n) {x : Node}
    (hxl : RunExtends r x l.target) {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j)
    (hjz : evtTime r j ≤ z) (hla : l.slot < a.slot) (hold : old.slot + 1 = a.slot)
    {i : Nat} {p : Tally (Fintype.card V)} {y : Node}
    (hw : WrittenBy r old (j + 1) (r.2.key a.signer) i p y)
    (hgap : p.kind = .regular → old.slot + 2 ≤ a.slot)
    (hfast : p.kind = .optimistic → old.fast = true)
    (hcarry : ∀ c k, k < j → EmittedAt r c k → l.slot < c.slot → RunExtends r x c.target) :
    NodesComparable r x old.target := by
  have hv := hh.clean.1
  have hnc := hh.clean.2
  have hσl := hl.2.1
  have hw' : WrittenAny r σ z old (j + 1) :=
    ⟨⟨_, i, p, y, hw, hfast, fastWriter_iff.mpr fun hp => by have := hgap hp; omega⟩,
      by omega, emittedAt_lt_length hv ha, hjz⟩
  rcases Nat.lt_or_eq_of_le (show l.slot ≤ old.slot by omega) with hs | hs
  · obtain ⟨-, b, k, -, hb, hbs, hExt, -, -⟩ :=
      writtenAny_counted hv hnc hn hzH hh.healthy hσ1 hgσ hw'
    have hkj : k < j := by
      by_contra! h
      exact (emittedAt_time_lt hv hb ha (by omega)).not_ge
        (cutTime_le hv (by omega) (emittedAt_lt_length hv hb))
    exact nodesComparable_of_common hv hnc (hcarry b k hkj hb (by omega)) hExt
  · have hsz : slotStart r l.slot + 3 * r.1.ΔAC ≤ z := by
      have ht := (emittedAt_time hv ha).1
      rw [show (a.slot : Int) = (l.slot : Int) + 1 by omega] at ht
      change _ ≤ evtTime r j at ht
      unfold slotStart
      linarith only [ht, hjz, r.1.ΔAC_pos]
    rcases nodesComparable_iff.mp
        (writtenAny_sameSlot_nodes hv hnc hn hzH (hh.healthy.committeeHalf hv (r.2.key a.signer)
        hgσ') hgσ' l n old (j + 1) hl hw' hs hsz) with h | h
    · exact nodesComparable_iff.mpr (Or.inl (runExtends_trans hxl h))
    · exact nodesComparable_of_common hv hnc hxl h

open Classical in
/-- **The first-successor clip of a held slow lock.** At an honest cast of the next slot, every
older label of the unlock compares with a node `x` at or below the lock's target. It comes from a
live caster lock. Its origin is an earlier cast-slot ballot, which extends `x` (`hcarry`), or a
lock held at the cast's cut, which `heldSlow_comparable_with_prefloor_castLock` compares with the
source through its saved rows; a lock written in the cast's own event is not older than its
slot. -/
private theorem firstClip_heldSlow {g z : Time} {s₀ : Nat} (hh : RunHealthy r g)
    (hn : NetService r g z) (hg : g ≤ slotStart r s₀) {l : Lock} {n : Nat}
    (hHeld : HeldLock r l n) (hf : l.fast = false) (hwarm : s₀ + ep.k ≤ l.slot)
    {x : Node} (hxl : RunExtends r x l.target)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (has : a.slot = l.slot + 1)
    (hcarry : ∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → RunExtends r x b.target)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hHon : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    (hOrigins : CastLockOrigins r (r.2.key a.signer) j a A)
    (hF : Extends q.frame ⟨q.frame.F.root, .pending⟩ x) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    ∀ old ∈ (AC.unlock sp A q.frame q.time (AC.views sp A q.frame q.time false)
        (sp.slot q.time - 1)).locks, old.slot < sp.slot q.time - 1 →
      Extends q.frame old.target x ∨ Extends q.frame x old.target := by
  intro sp old hold hOld
  obtain ⟨v, hnL, hvL, hl⟩ := hHeld
  have hv := hh.clean.1
  have hnc := hh.clean.2
  have hj := emittedAt_lt_length hv ha
  obtain ⟨-, -, hslot, -, -, hRoot, -⟩ := castState_iff.mp hA
  have hxr := root_of_extends ⟨q.frame.F, cast_frame_F_mem r hv hq hqa, rfl⟩ hF
  -- the unlocked label comes from a live caster lock older than the source
  obtain ⟨l₀, hl₀, hs0, -, -, -, hmove⟩ := AC.unlock_locks hold
  obtain ⟨l₁, hl₁, hexp1, hr1, hs1, -, -, -, hpath1⟩ := AC.mem_live hl₀
  have hlt1 : l₁.slot < l.slot := by
    change old.slot < sp.slot q.time - 1 at hOld
    rw [← hslot] at hOld
    omega
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hHon
  have hc1 : NodesComparable r x l₁.target := by
    rcases castLockOrigins_iff.mp hOrigins l₁ hl₁ with ⟨b, i, hi, hb, hbs, hExt⟩ |
      ⟨-, i, p, y, hw, -, -, ⟨L0, hL0, hsL, -, hexpL, hloc⟩ | rfl⟩
    · exact nodesComparable_of_common hv hnc (hcarry b i hi hb (by omega)) hExt
    · have hLive : a.slot ≤ L0.expiry := by rw [hexpL, hslot]; exact hexp1
      have h1L : RunExtends r l₁.target L0.target := runExtends_of_local hsub
        (hsub (Goldilocks.Store.cache_invariants _ _ _ _ (AC.nodeChain_iff.mp
          (Family.nodeChain_atCut r (r.2.key a.signer) (j + 1))).1).1) hloc
      rcases nodesComparable_iff.mp (heldSlow_comparable_with_prefloor_castLock hh hn hg hnL hvL hl
        hf hwarm ha hjz (by omega) hL0 (by omega) hLive) with h | h
      · exact nodesComparable_of_common hv hnc (runExtends_trans hxl h) h1L
      · exact nodesComparable_of_common hv hnc hxl (runExtends_trans h1L h)
    · -- a lock written in the cast's own event has the cast's slot
      exfalso
      obtain ⟨-, -, -, hp, hps, -, hc, -⟩ := writtenBy_iff.mp hw
      have hat := (emittedAt_time hv ha).1
      have hpt := (tally_frame_retained r.2 hv _ i p hp).1
      have hΔ := r.1.ΔAC_pos
      have hm := mul_le_mul_of_nonneg_left (show (p.slot : Int) + 2 ≤ a.slot by omega)
        (show 0 ≤ 4 * r.1.ΔAC by positivity)
      rcases Compat.confirms_iff.mp hc with ⟨hr, -⟩ | ⟨ho, -⟩
      · obtain ⟨-, -, -, -, C, hC, -⟩ := Family.regular_event hv _ hp hr
        have hpr := (AC.regTally_iff.mp hC).1
        change p.time = 4 * r.1.ΔAC * (p.slot + 1 : Nat) + 2 * r.1.ΔAC at hpr
        push_cast at hpr
        linarith only [hpr, hpt, hat, hm, hΔ]
      · have hpo := (AC.optTally_iff.mp (Family.optimistic_event hv _ hp ho)).2.1
        change p.time < 4 * r.1.ΔAC * p.slot + 2 * r.1.ΔAC at hpo
        linarith only [hpo, hpt, hat, hm, hΔ]
  -- into the cast frame
  have hc1' : Extends q.frame x l₁.target ∨ Extends q.frame l₁.target x :=
    (nodesComparable_iff.mp hc1).imp
      (fun h => runExtends_in_cast hv hnc hq hqa hj hHon h hxr hr1)
      (fun h => runExtends_in_cast hv hnc hq hqa hj hHon h hr1 hxr)
  have hc0 := comparable_of_extends hRoot hc1' hpath1
  rcases hmove (by rw [← hs0]; exact hOld) with h | ⟨y, hy, -, hy0, -⟩
  · rw [h]; exact Or.inl hF
  · rw [hy]; exact (comparable_of_extends hRoot hc0 hy0).symm

open Classical in
/-- **The cast anchor of one written source with a held slow member**: an honest cast above the
source records a walk anchor comparable with every node `x` at the source's root, at or below its
target, that the ballots after the source's slot and before the cast extend. Needs neither
earlier-node carry nor earlier source lines. -/
theorem walkAnchor_comparable_of_writtenAnyHeld {g z : Time} {s₀ : Nat}
    (hh : RunHealthy r g) (hn : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC + 4 * r.1.ΔAC * ep.k ≤ slotStart r s₀) {l : Lock} {n : Nat}
    (hl : WrittenAnyHeld r s₀ z l n) {x : Node} (hxr : x.root = l.target.root)
    (hxl : RunExtends r x l.target) {a : HeadVote (Fintype.card V)} {j : Nat}
    (ha : EmittedAt r a j) (hjz : r.2.cutTime (j + 1) ≤ z) (hla : l.slot < a.slot)
    (hcarry : ∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → RunExtends r x b.target)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) {aq : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq))
    (hF : Extends q.frame ⟨q.frame.F.root, .pending⟩ x) :
    Extends q.frame aq x ∨ Extends q.frame x aq := by
  obtain ⟨hl, hHeld⟩ := hl
  have hv := hh.clean.1
  have hnc := hh.clean.2
  have : Nonempty V := ⟨r.2.key a.signer⟩
  have hk := ep.two_le_k
  have mono {u w : Nat} (h : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by linarith only [r.1.ΔAC_pos])
  obtain ⟨-, hks, hgk⟩ := warm_start hg
  have hg0 : g ≤ slotStart r (s₀ - ep.k) := by
    linarith only [hgk, le_max_left g 0, r.1.ΔAC_pos]
  have hgσ1 := hg0.trans (mono (show s₀ - ep.k ≤ s₀ - 1 by omega))
  have hgσ := hg0.trans (mono (Nat.sub_le s₀ ep.k))
  have hCH := committeeHonestHalf_of_healthy_gst hv hh.healthy hgσ
  -- the caster and its cast state with lock origins
  have hσl := hl.2.1
  have hj := emittedAt_lt_length hv ha
  obtain ⟨q₀, hq₀, hqa₀, hqh₀⟩ := emittedAt_iff.mp ha
  have hHon := (head_cast_sends hv hq₀ hqa₀).2.1 ▸ hqh₀
  have hqh := (head_cast_sends hv hq hqa).2.1 ▸ hHon
  have hhalf := committeeHonestHalf_iff.mp hCH a.slot (by omega)
    ((emittedAt_time hv ha).1.trans (hjz.trans hzH))
  obtain ⟨A, hA, hOrigins⟩ := castState_lock_origins hv hq hqa hHon hhalf
  obtain ⟨-, -, hslot, -, -, hRoot, hWI, -⟩ := castState_iff.mp hA
  obtain ⟨B, hB, hBr⟩ := root_of_extends ⟨q.frame.F, cast_frame_F_mem r hv hq hqa, rfl⟩ hF
  obtain ⟨P, hP, hPr⟩ :=
    (writtenAny_counted hv hnc hn hzH hh.healthy (by omega) hgσ1 hl).1
  refine walk_anchor_comparable_of_clipping hWI hRoot hd hF ?_ ?_
  · -- older labels: clipping
    intro old hold hOld
    rcases Nat.lt_or_ge (l.slot + 1) a.slot with hs | hs
    · exact later_unlock_comparable hh hn hzH hgσ hσl ha hjz hs hq hqa hqh hA hP
        (hPr.trans hxr.symm) hB (hBr.trans (hPr.trans hxr.symm).symm) hF
        (fun c i hi hc hcs => ⟨(ballotAbove_of_runExtends hv hnc hc (hcarry c i hi hc hcs)).2,
          hcarry c i hi hc hcs⟩) old hold hOld
    have has : a.slot = l.slot + 1 := by omega
    cases hfast : l.fast with
    | false =>
      exact firstClip_heldSlow hh hn hg0 (hHeld hfast) hfast (by omega) hxl ha hjz has hcarry
        hq hqa hHon hA hOrigins hF old hold hOld
    | true =>
      obtain ⟨⟨v, k, p, y, hW, -, hFW⟩, -, hnl, hnz⟩ := hl
      have hpl := runExtends_in_cast hv hnc hq hqa hj hHon hxl ⟨B, hB, hBr⟩
        ⟨B, hB, hBr.trans hxr⟩
      have h := writtenFast_first_unlock_comparable hh hn hzH hgσ
        ⟨⟨v, k, p, y, hW, hFW⟩, hfast, hσl, hnl, hnz⟩ ha hjz has hq hqa hqh hA
        hP hPr hB (hBr.trans (hxr.trans hPr.symm)) (hF.trans hpl) old hold hOld
      exact h.elim (fun h => comparable_of_extends hRoot (Or.inl h) hpl)
        (fun h => Or.inr (hpl.trans h))
  · -- retained labels: origins
    intro old hold hkeep _ hOldRoot
    rw [← hslot] at hkeep
    have hc : NodesComparable r x old.target := by
      rcases castLockOrigins_iff.mp hOrigins old hold with ⟨b, i, hi, hb, hbs, hExt⟩ |
        ⟨hs, i, p, y, hw, hgap, hfast, -⟩
      · exact nodesComparable_of_common hv hnc (hcarry b i hi hb (by omega)) hExt
      · exact retained_of_olderWriter hh hn hzH (by omega) hgσ1 hgσ hl hxl
          ha hjz hla (by omega) hw hgap hfast hcarry
    exact ((nodesComparable_iff.mp hc).imp
      (fun h => runExtends_in_cast hv hnc hq hqa hj hHon h ⟨B, hB, hBr⟩ hOldRoot)
      (fun h => runExtends_in_cast hv hnc hq hqa hj hHon h hOldRoot ⟨B, hB, hBr⟩)).symm

/-- **The PENDING cast anchor of one written source with a held slow member**, with no earlier-node
or earlier-line premise. -/
theorem pendingAnchor_of_writtenAnyHeld {g z : Time} {s₀ : Nat}
    (hh : RunHealthy r g) (hn : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC + 4 * r.1.ΔAC * ep.k ≤ slotStart r s₀) {l : Lock} {n : Nat}
    (hl : WrittenAnyHeld r s₀ z l n)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hla : l.slot < a.slot)
    (hprior : ∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) {aq : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq))
    (hF : Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩) :
    Extends q.frame aq ⟨l.target.root, .pending⟩ ∨
      Extends q.frame ⟨l.target.root, .pending⟩ aq := by
  have hv := hh.clean.1
  have hnc := hh.clean.2
  have hxl := runExtends_pending_of_anc (honestChildBinds hv hnc) hP (.refl : Anc _ P P)
    l.target.status
  rw [hPr] at hxl
  exact walkAnchor_comparable_of_writtenAnyHeld hh hn hzH hg hl (x := ⟨l.target.root, .pending⟩)
    rfl hxl ha hjz hla
    (fun b j' hj' hb hs => runExtends_pending_of_ballotAbove hv hnc (hprior b j' hj' hb hs))
    hq hqa hd hF

end Consensus.EpbsGoldilocks

end
