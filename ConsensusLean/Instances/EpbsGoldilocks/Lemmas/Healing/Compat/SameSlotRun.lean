module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay

/-! # Fast locks of one slot, compared through their writing reads

Every lock of the joint family lies below the confirmation of a read of its slot, recorded by its
holder at an earlier event (`jointLock_writer`, from `writer_atCut` and `writer_tickPre`). The reads
of two locks of one slot confirm comparable nodes (`SlotRead.comparable`), so both locks lie below
the larger one (`written_comparable`). The other theorems supply its premises: the relay of the
counted ballots, from the network service, and the committee bound for two optimistic reads. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The writing read of a lock**: a tally of the lock's slot recorded by an honest node `v` at
event `j < n`, confirming `x`, with the lock's target below `x` in the honest tree. -/
def WrittenBy (r : (epbsSystem ep V).Run) (l : Lock) (n : Nat) (v : V) (j : Nat)
    (q : Tally (Fintype.card V)) (x : Node) : Prop :=
  j < n ∧ j < r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime (j + 1)) ∧
    q ∈ Reads.talliesAt r v j ∧ q.slot = l.slot ∧ ReadPooled r v j q ∧
    Compat.Confirms (Family.params (Reads.atCut r v j)) q x ∧ RunExtends r l.target x

theorem writtenBy_iff {l : Lock} {n : Nat} {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    {x : Node} : WrittenBy r l n v j q x ↔ j < n ∧ j < r.2.events.length ∧
      r.2.point.HonestAt v (r.2.cutTime (j + 1)) ∧ q ∈ Reads.talliesAt r v j ∧
      q.slot = l.slot ∧ ReadPooled r v j q ∧
      Compat.Confirms (Family.params (Reads.atCut r v j)) q x ∧ RunExtends r l.target x := Iff.rfl

/-- **The fast threshold of a regular writer** (stock's counted supporters at the first
transfer, `hfast.half_fastCounted`, Goldilocks/Lemmas/Growing/AC/Transfer.lean:154-158): a
fast lock written by a regular read lies, in the honest tree, below a node `f` of the read's
frame that is below the read's confirmation `x'` there, with at least half the committee in the
read's score at `f`. -/
def FastWriter (r : (epbsSystem ep V).Run) (l : Lock) (v : V) (j : Nat)
    (q : Tally (Fintype.card V)) : Prop :=
  q.kind = .regular → l.fast = true → ∃ f x', RunExtends r l.target f ∧ Extends q.frame f x' ∧
    Compat.Confirms (Family.params (Reads.atCut r v j)) q x' ∧
    (Family.params (Reads.atCut r v j)).committeeSize ≤ 2 * q.heads.score (Extends q.frame f) ∧
    (∃ B ∈ q.frame.tree, B.root = f.root) ∧
    (f ≠ ⟨(Family.params (Reads.atCut r v j)).genesisRoot, .pending⟩ ∨ True)

theorem fastWriter_iff {l : Lock} {v : V} {j : Nat} {q : Tally (Fintype.card V)} :
    FastWriter r l v j q ↔ (q.kind = .regular → l.fast = true → ∃ f x',
      RunExtends r l.target f ∧ Extends q.frame f x' ∧
      Compat.Confirms (Family.params (Reads.atCut r v j)) q x' ∧
      (Family.params (Reads.atCut r v j)).committeeSize ≤
        2 * q.heads.score (Extends q.frame f) ∧
      (∃ B ∈ q.frame.tree, B.root = f.root) ∧
      (f ≠ ⟨(Family.params (Reads.atCut r v j)).genesisRoot, .pending⟩ ∨ True)) := Iff.rfl

/-- `lock_writer_atCut` with the fast threshold of a regular writer (`FastWriter`). -/
theorem lock_writer_atCut_fast (hv : (epbsSystem ep V).Valid r) {l : Lock} {n : Nat} {v : V}
    (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hl : l ∈ (Reads.atCut r v n).node.ac.locks) :
    ∃ v j q x, WrittenBy r l n v j q x ∧ (q.kind = .optimistic → l.fast = true) ∧
      FastWriter r l v j q := by
  obtain ⟨j, hj, q, hq, hqs, hse, hko, ⟨x, hc, hx⟩, hfw⟩ := writer_atCut_fast v n l hl
  have hsub := store_subset_honestBlocks hv hn hvn
  obtain ⟨R, hR, -⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v n)).2.2.1 l hl
  refine ⟨v, j, q, x, ⟨hj, by omega, fun hf' => hvn (r.2.faultyAt_mono
    (cutTime_le hv (by omega) hn) hf'), hq, hqs, hse, hc,
    runExtends_of_local hsub (hsub hR) hx⟩, hko, fun hk hf => ?_⟩
  obtain ⟨f, x', hf', hfx, hc', hsc, hfB, hfg⟩ := hfw hk hf
  exact ⟨f, x', runExtends_of_local hsub (hsub hR) hf', hfx, hc', hsc, hfB, hfg⟩

/-- **Every joint lock has a writing read**, with the fast threshold of a regular writer. -/
theorem jointLock_writer_fast (hv : (epbsSystem ep V).Valid r) {σ : Nat} {l : Lock} {n : Nat}
    (h : JointLock r σ l n) :
    ∃ v j q x, WrittenBy r l n v j q x ∧ (q.kind = .optimistic → l.fast = true) ∧
      FastWriter r l v j q := by
  rcases jointLock_iff.mp h with h | ⟨v, j, t, pre, post, rfl, he, hw, hds, hvH, hl, -, -⟩
  · obtain ⟨hn, v, hvn, hl, -, -⟩ := honestFastLock_iff.mp h
    exact lock_writer_atCut_fast hv hn hvn hl
  · have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨j', hj', q, hq, hqs, hse, hko, ⟨x, hc, hx⟩, hfw⟩ := writer_tickPre_fast v he hw hds l hl
    have hte : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
    have hvt : r.2.point.HonestAt v (r.2.cutTime (j + 1)) := hte ▸ hvH
    have hsub := (tickPre_store_sub hv he hw hds).trans (store_subset_honestBlocks hv hj hvt)
    have hc' := (Family.nodeStepOn_tickPre r (Compat.grows_step _ _ fun _ => True) v he hw trivial
      hds (Compat.grows_refl _)).2.1
    obtain ⟨R, hR, -⟩ := (AC.nodeChain_iff.mp hc').2.2.1 l hl
    refine ⟨v, j', q, x, ⟨hj', by omega, fun hf' => hvt (r.2.faultyAt_mono
      (cutTime_le hv (by omega) hj) hf'), hq, hqs, hse, hc,
      runExtends_of_local hsub (hsub hR) hx⟩, hko, fun hk hf => ?_⟩
    obtain ⟨f, x', hf', hfx, hc'', hsc, hfB, hfg⟩ := hfw hk hf
    exact ⟨f, x', runExtends_of_local hsub (hsub hR) hf', hfx, hc'', hsc, hfB, hfg⟩

/-- **Every lock held at a cut by an honest node has a writing read**, fast or slow (a slow lock
is written by `AC.regular`'s `z` path below the regular confirmation, as the fast `f` path is). An
optimistic writer writes only fast locks. -/
theorem lock_writer_atCut (hv : (epbsSystem ep V).Valid r) {l : Lock} {n : Nat} {v : V}
    (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hl : l ∈ (Reads.atCut r v n).node.ac.locks) :
    ∃ v j q x, WrittenBy r l n v j q x ∧ (q.kind = .optimistic → l.fast = true) :=
  let ⟨v, j, q, x, h, hf, _⟩ := lock_writer_atCut_fast hv hn hvn hl
  ⟨v, j, q, x, h, hf⟩

/-- **Every joint lock has a writing read.** -/
theorem jointLock_writer (hv : (epbsSystem ep V).Valid r) {σ : Nat} {l : Lock} {n : Nat}
    (h : JointLock r σ l n) :
    ∃ v j q x, WrittenBy r l n v j q x ∧ (q.kind = .optimistic → l.fast = true) :=
  let ⟨v, j, q, x, h, hf, _⟩ := jointLock_writer_fast hv h
  ⟨v, j, q, x, h, hf⟩

/-- **The source family**: the joint locks, and every lock (fast or slow) of slot at least `σ`
held at a cut by a node honest at the cut. `AC.anchor` ranges over all live locks, slow ones
included. -/
def SourceLock (r : (epbsSystem ep V).Run) (σ : Nat) (l : Lock) (n : Nat) : Prop :=
  JointLock r σ l n ∨ (n ≤ r.2.events.length ∧ ∃ v, r.2.point.HonestAt v (r.2.cutTime n) ∧
    l ∈ (Reads.atCut r v n).node.ac.locks ∧ σ ≤ l.slot)

theorem sourceLock_iff {σ : Nat} {l : Lock} {n : Nat} : SourceLock r σ l n ↔
    JointLock r σ l n ∨ (n ≤ r.2.events.length ∧ ∃ v, r.2.point.HonestAt v (r.2.cutTime n) ∧
      l ∈ (Reads.atCut r v n).node.ac.locks ∧ σ ≤ l.slot) := Iff.rfl

/-- A fast source lock is a joint lock. -/
theorem SourceLock.joint_of_fast {σ : Nat} {l : Lock} {n : Nat} (h : SourceLock r σ l n)
    (hf : l.fast = true) : JointLock r σ l n := by
  rcases sourceLock_iff.mp h with h | ⟨hn, v, hvn, hl, hσ⟩
  · exact h
  · exact jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr ⟨hn, v, hvn, hl, hf, hσ⟩))

theorem SourceLock.slot_ge {σ : Nat} {l : Lock} {n : Nat} (h : SourceLock r σ l n) :
    σ ≤ l.slot := by
  rcases sourceLock_iff.mp h with h | ⟨-, -, -, -, hσ⟩
  · rcases jointLock_iff.mp h with h | ⟨-, -, -, -, -, -, -, -, -, -, -, -, hσ⟩
    · obtain ⟨-, -, -, -, -, hσ⟩ := honestFastLock_iff.mp h
      exact hσ
    · exact hσ
  · exact hσ

/-- **Every source lock has a writing read.** -/
theorem sourceLock_writer (hv : (epbsSystem ep V).Valid r) {σ : Nat} {l : Lock} {n : Nat}
    (h : SourceLock r σ l n) :
    ∃ v j q x, WrittenBy r l n v j q x ∧ (q.kind = .optimistic → l.fast = true) := by
  rcases sourceLock_iff.mp h with h | ⟨hn, v, hvn, hl, -⟩
  · exact jointLock_writer hv h
  · exact lock_writer_atCut hv hn hvn hl

private theorem WrittenBy.read {l : Lock} {n : Nat} {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    {x : Node} (h : WrittenBy r l n v j q x) : SlotRead r v j q l.slot x :=
  let ⟨_, hj, hv, hq, hs, _, hc, _⟩ := h
  ⟨hj, hv, hq, hs, hc⟩

open Classical in
/-- **Two locks of one slot are comparable** when their writing reads are (`SlotRead.comparable`):
each lock is below its read's confirmation. -/
private theorem written_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {l₁ l₂ : Lock} {n₁ n₂ : Nat} {v₁ v₂ : V} {j₁ j₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {x₁ x₂ : Node} (h₁ : WrittenBy r l₁ n₁ v₁ j₁ q₁ x₁) (h₂ : WrittenBy r l₂ n₂ v₂ j₂ q₂ x₂)
    (hs : l₁.slot = l₂.slot)
    (forth : q₂.kind = .regular → ∀ a ∈ q₁.heads.support, HoldsOrEquivocates q₂.heads a)
    (back : q₁.kind = .regular → ∀ a ∈ q₂.heads.support, HoldsOrEquivocates q₁.heads a)
    (half : q₁.kind = .optimistic → q₂.kind = .optimistic → 2 * ((r.2.sel (.c1 l₁.slot)).filter
      fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card <
        min (Fintype.card V) ep.headSeats) : NodesComparable r l₁.target l₂.target := by
  have hx₁ := (writtenBy_iff.mp h₁).2.2.2.2.2.2.2
  have hx₂ := (writtenBy_iff.mp h₂).2.2.2.2.2.2.2
  rcases nodesComparable_iff.mp (h₁.read.comparable hv hnc (hs ▸ h₂.read) forth back fun k k' =>
    ⟨_, (evtTime_bounds hv h₁.read.lt).2, (evtTime_bounds hv h₂.read.lt).2, half k k'⟩) with h | h
  · exact nodesComparable_of_common hv hnc (runExtends_trans hx₁ h) hx₂
  · exact nodesComparable_of_common hv hnc hx₁ (runExtends_trans hx₂ h)

/-- **Two locks of one slot written by regular reads are comparable**, given the relay of regular
reads (`RegularRelayed`), a slot after the GST and reads by the service horizon. -/
theorem regular_written_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hR : RegularRelayed r g z)
    {l₁ l₂ : Lock} {n₁ n₂ : Nat} {v₁ v₂ : V} {j₁ j₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {x₁ x₂ : Node} (h₁ : WrittenBy r l₁ n₁ v₁ j₁ q₁ x₁) (h₂ : WrittenBy r l₂ n₂ v₂ j₂ q₂ x₂)
    (hk₁ : q₁.kind = .regular) (hk₂ : q₂.kind = .regular) (hs : l₁.slot = l₂.slot)
    (hg : g ≤ 4 * r.1.ΔAC * l₁.slot) (hsz : 4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z) :
    NodesComparable r l₁.target l₂.target :=
  have r₁ := h₁.read.regular hk₁
  have r₂ : RegularRead r v₂ j₂ q₂ l₁.slot x₂ := hs ▸ h₂.read.regular hk₂
  written_comparable hv hnc h₁ h₂ hs
    (fun _ => regularRelayed_iff.mp hR _ _ _ _ _ _ _ _ _ r₁ r₂ hg hsz)
    (fun _ => regularRelayed_iff.mp hR _ _ _ _ _ _ _ _ _ r₂ r₁ hg hsz)
    fun h => nomatch hk₁.symm.trans h

/-! ### Optimistic writers -/

/-- **Named input: optimistic reads are relayed to regular reads.** Every resolved supporter of an
honest optimistic read of slot `s` is held, or equivocated, by every honest regular read of slot
`s`: the optimistic read is before `ts(s) + 2Δ`, so its supporters were admitted before it, and
the regular read is at `ts(s) + 6Δ`, after the freeze `ts(s) + 3Δ` (F2's
`head_held_before_freeze`, as for `RegularRelayed`). -/
def OptimisticRelayed (r : (epbsSystem ep V).Run) (g z : Time) : Prop :=
  ∀ v₁ i₁ (q₁ : Tally (Fintype.card V)) v₂ i₂ q₂ s x₂, i₁ < r.2.events.length →
    r.2.point.HonestAt v₁ (r.2.cutTime (i₁ + 1)) → q₁ ∈ Reads.talliesAt r v₁ i₁ →
    q₁.kind = .optimistic → q₁.slot = s → RegularRead r v₂ i₂ q₂ s x₂ →
    g ≤ 4 * r.1.ΔAC * s → 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
    ∀ v ∈ q₁.heads.support, HoldsOrEquivocates q₂.heads v

theorem optimisticRelayed_iff {g z : Time} : OptimisticRelayed r g z ↔
    ∀ v₁ i₁ (q₁ : Tally (Fintype.card V)) v₂ i₂ q₂ s x₂, i₁ < r.2.events.length →
      r.2.point.HonestAt v₁ (r.2.cutTime (i₁ + 1)) → q₁ ∈ Reads.talliesAt r v₁ i₁ →
      q₁.kind = .optimistic → q₁.slot = s → RegularRead r v₂ i₂ q₂ s x₂ →
      g ≤ 4 * r.1.ΔAC * s → 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
      ∀ v ∈ q₁.heads.support, HoldsOrEquivocates q₂.heads v := Iff.rfl

/-- **An optimistic and a regular writer of one slot are comparable**: the optimistic quorum,
relayed to the regular read, meets the regular majority in a counted ballot above both
confirmations. -/
theorem optimistic_regular_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hO : OptimisticRelayed r g z)
    {l₁ l₂ : Lock} {n₁ n₂ : Nat} {v₁ v₂ : V} {j₁ j₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {x₁ x₂ : Node} (h₁ : WrittenBy r l₁ n₁ v₁ j₁ q₁ x₁) (h₂ : WrittenBy r l₂ n₂ v₂ j₂ q₂ x₂)
    (hk₁ : q₁.kind = .optimistic) (hk₂ : q₂.kind = .regular) (hs : l₁.slot = l₂.slot)
    (hg : g ≤ 4 * r.1.ΔAC * l₁.slot) (hsz : 4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z) :
    NodesComparable r l₁.target l₂.target :=
  written_comparable hv hnc h₁ h₂ hs (fun _ => optimisticRelayed_iff.mp hO _ _ _ _ _ _ _ _
      h₁.read.lt h₁.read.honest h₁.read.tally hk₁ h₁.read.slot (hs ▸ h₂.read.regular hk₂) hg hsz)
    (fun h => nomatch hk₁.symm.trans h) fun _ h => nomatch hk₂.symm.trans h

/-- **Two optimistic writers of one slot are comparable**: their three-quarter quorums meet in a
seat honest at the horizon, whose single ballot is above both selections. -/
theorem optimistic_optimistic_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {σ : Nat} (hF : CommitteeHonestHalf r σ)
    (_hE : HonestEmitsOnce r)
    {l₁ l₂ : Lock} {n₁ n₂ : Nat} {v₁ v₂ : V} {j₁ j₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {x₁ x₂ : Node} (h₁ : WrittenBy r l₁ n₁ v₁ j₁ q₁ x₁) (h₂ : WrittenBy r l₂ n₂ v₂ j₂ q₂ x₂)
    (hk₁ : q₁.kind = .optimistic) (hk₂ : q₂.kind = .optimistic) (hs : l₁.slot = l₂.slot)
    (hσ : σ ≤ l₁.slot) (hH : 4 * r.1.ΔAC * l₁.slot ≤ r.2.horizon) :
    NodesComparable r l₁.target l₂.target :=
  written_comparable hv hnc h₁ h₂ hs (fun h => nomatch hk₂.symm.trans h)
    (fun h => nomatch hk₁.symm.trans h) fun _ _ => committeeHonestHalf_iff.mp hF _ hσ hH

/-! ### The relay of regular reads, from the network service -/

/-- **`RegularRelayed` holds under the network service** (F2's `regular_supporters_relayed'`,
from `head_held_before_freeze`). -/
theorem regularRelayed_of_netService (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) : RegularRelayed r g z := by
  rw [regularRelayed_iff]
  intro v₁ i₁ q₁ v₂ i₂ q₂ s x₁ x₂ h₁ h₂ hg hsz
  obtain ⟨-, hh₁, hq₁, hk₁, hs₁, -⟩ := regularRead_iff.mp h₁
  obtain ⟨-, hh₂, hq₂, hk₂, hs₂, -⟩ := regularRead_iff.mp h₂
  exact fun a ha => holdsOrEquivocates_iff.mpr
    (regular_supporters_relayed' hv hnet hq₁ hk₁ hs₁ hh₁ hq₂ hk₂ hs₂ hh₂ hg hsz a ha)

/-- **`OptimisticRelayed` holds under the network service** (F2's
`optimistic_supporters_relayed'`). -/
theorem optimisticRelayed_of_netService (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) : OptimisticRelayed r g z := by
  rw [optimisticRelayed_iff]
  intro v₁ i₁ q₁ v₂ i₂ q₂ s x₂ hl₁ hh₁ hq₁ hk₁ hs₁ h₂ hg hsz
  obtain ⟨-, hh₂, hq₂, hk₂, hs₂, -⟩ := regularRead_iff.mp h₂
  exact fun a ha => holdsOrEquivocates_iff.mpr
    (optimistic_supporters_relayed' hv hnet hl₁ hh₁ hq₁ hk₁ hs₁ hq₂ hk₂ hs₂ hh₂ hg hsz a ha)

/-- The two named relays together: a regular read holds what any read of its slot supports. -/
theorem SlotRead.relayed {g z : Time} (hR : RegularRelayed r g z) (hO : OptimisticRelayed r g z)
    {v w : V} {i j s : Nat} {q Q : Tally (Fintype.card V)} {x y : Node}
    (h : SlotRead r v i q s x) (h' : SlotRead r w j Q s y) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hsz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z) (hk : Q.kind = .regular) :
    ∀ a ∈ q.heads.support, HoldsOrEquivocates Q.heads a :=
  h.kind.elim (fun k => regularRelayed_iff.mp hR _ _ _ _ _ _ _ _ _ (h.regular k) (h'.regular hk)
    hg hsz) fun k => optimisticRelayed_iff.mp hO _ _ _ _ _ _ _ _ h.lt h.honest h.tally k h.slot
      (h'.regular hk) hg hsz

/-! ### Same-slot comparability of the joint locks -/

/-- **Source locks of one slot are comparable** when the slot's relay deadline is within the
service horizon, by `written_comparable` on their writing reads. Two optimistic writers write fast
locks, which are joint locks. The floor `σ` starts after the GST. The locks may be held, and their
regular reads made, after `z`. -/
theorem sourceLocks_sameSlot (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} {σ : Nat} (hR : RegularRelayed r g z)
    (hO : OptimisticRelayed r g z) (hF : CommitteeHonestHalf r σ) (_hE : HonestEmitsOnce r)
    (hg : g ≤ 4 * r.1.ΔAC * σ) :
    ∀ l₁ n₁ l₂ n₂, SourceLock r σ l₁ n₁ → SourceLock r σ l₂ n₂ → l₁.slot = l₂.slot →
      4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z → NodesComparable r l₁.target l₂.target := by
  intro l₁ n₁ l₂ n₂ h₁ h₂ hs hsz
  have hgl : g ≤ 4 * r.1.ΔAC * l₁.slot := by
    have hσ : (σ : Time) ≤ l₁.slot := by exact_mod_cast h₁.slot_ge
    have hΔ : (0 : Time) ≤ 4 * r.1.ΔAC := Int.mul_nonneg (by decide) r.1.ΔAC_pos.le
    exact hg.trans (mul_le_mul_of_nonneg_left hσ hΔ)
  obtain ⟨v₁, j₁, q₁, x₁, hw₁, hko₁⟩ := sourceLock_writer hv h₁
  obtain ⟨v₂, j₂, q₂, x₂, hw₂, -⟩ := sourceLock_writer hv h₂
  have r₂ : SlotRead r v₂ j₂ q₂ l₁.slot x₂ := hs ▸ hw₂.read
  exact written_comparable hv hnc hw₁ hw₂ hs (hw₁.read.relayed hR hO r₂ hgl hsz)
    (r₂.relayed hR hO hw₁.read hgl hsz) fun h _ => committeeHonestHalf_iff.mp hF _ h₁.slot_ge
      (jointLock_slot_le_horizon hv (h₁.joint_of_fast (hko₁ h)))

/-- **Joint locks of one slot are comparable** (`sourceLocks_sameSlot` on joint locks). -/
theorem jointLocks_sameSlot (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} {σ : Nat} (hR : RegularRelayed r g z)
    (hO : OptimisticRelayed r g z) (hF : CommitteeHonestHalf r σ) (hE : HonestEmitsOnce r)
    (hg : g ≤ 4 * r.1.ΔAC * σ) :
    ∀ l₁ n₁ l₂ n₂, JointLock r σ l₁ n₁ → JointLock r σ l₂ n₂ → l₁.slot = l₂.slot →
      4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z → NodesComparable r l₁.target l₂.target :=
  fun l₁ n₁ l₂ n₂ h₁ h₂ => sourceLocks_sameSlot hv hnc hR hO hF hE hg l₁ n₁ l₂ n₂ (Or.inl h₁)
    (Or.inl h₂)

/-- **The same at the beacon level** (Joint's same-slot input, with the deadline premise). -/
theorem jointLocks_sameSlot_roots (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} {σ : Nat} (hR : RegularRelayed r g z)
    (hO : OptimisticRelayed r g z) (hF : CommitteeHonestHalf r σ) (hE : HonestEmitsOnce r)
    (hg : g ≤ 4 * r.1.ΔAC * σ) :
    ∀ l₁ n₁ l₂ n₂, JointLock r σ l₁ n₁ → JointLock r σ l₂ n₂ → l₁.slot = l₂.slot →
      4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z →
      RootsComparable r l₁.target.root l₂.target.root := by
  intro l₁ n₁ l₂ n₂ h₁ h₂ hs hsz
  have hC := refinedCountedBefore_iff.mp (refinedCountedBefore_of_run hv hF)
  exact rootsComparable_of_nodesComparable hv hnc (hC l₁ n₁ h₁).1 (hC l₂ n₂ h₂).1
    (jointLocks_sameSlot hv hnc hR hO hF hE hg l₁ n₁ l₂ n₂ h₁ h₂ hs hsz)

end Consensus.EpbsGoldilocks

end
