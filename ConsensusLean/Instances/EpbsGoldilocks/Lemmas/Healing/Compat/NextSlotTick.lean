module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotDrained
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

/-! # The next-slot fast carry at a tick's `.attest` duty

`nextSlotFastCarry_of_drained` covers the fast locks of slot `C.slot − 1` held at honest cuts
before `ts(C.slot)`. The joint lock family also has the locks of the state a tick's `.attest` duty
reads (`JointLock`'s second disjunct), where the tick's earlier duties (`.retry`, `.receive`) may
have changed the locks. `prevSlotJointLock_comparable` applies to them too, from the lock's writing
read (`writer_tickPre_fast`) and the tick state's own node chain and lock-slot bound. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Family
open FGProjection.RunCuts (HeldBlocks)

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **A next-slot fast lock of a tick's `.attest` state is comparable with the proposal**, at an
honest proposal `C` in an admissible run drained at `C.slot`: a fast lock of slot `C.slot − 1` in
the state the `.attest` duty of an awake tick of a node honest at the tick reads, at a tick before
`ts(C.slot)`: `prevSlotJointLock_comparable` with the lock's writing read (`writer_tickPre_fast`)
and the tick state's node chain and lock-slot bound. -/
theorem tickPreLock_comparable (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j' s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedFrom r g rh aR C.slot z)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j' + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    {v : V} {j : Nat} {t : Time} {pre post : List Duty}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true)
    (hds : (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post)
    (hvt : r.2.point.HonestAt v t) (hts : t < slotStart r C.slot)
    {l : Lock} (hl : l ∈ (Family.tickPre r v j t pre).1.st.node.ac.locks) (hlf : l.fast = true)
    (hls : l.slot + 1 = C.slot) :
    NodesComparable r ⟨C.root, .pending⟩ l.target := by
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  -- the tick: its cut, its state's node chain, store and lock-slot bound
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hjt : r.2.cutTime (j + 1) = t := evtTime_of_getElem he
  have hts' : t < 4 * r.1.ΔAC * (s + 1 : Nat) := by
    rw [show ((s + 1 : Nat) : Time) = (C.slot : Time) by rw [hs]]; exact hts
  have hT' : ∀ k < j, ∀ e, r.2.events[k]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (s + 1 : Nat) := by
    intro k hk e hke _ _
    have hcut : r.2.cutTime (k + 1) = e.time := by simp only [Model.Run.cutTime, hke]
    have h1 := hmono (k + 1) (j + 1) (by omega) hjl
    change r.2.cutTime (k + 1) ≤ r.2.cutTime (j + 1) at h1
    rw [hcut, hjt] at h1
    exact lt_of_le_of_lt h1 hts'
  set Lt := (Family.tickPre r v j t pre).1.st with hLt
  obtain ⟨hLS, hNC, -⟩ := Family.nodeStepOn_tickPre r (Family.lockSlot_lift _ s).toStep v he hw
    hts' (pre := pre) (post := .attest :: post) hds (Family.lockSlot_atCut r hv v hjl.le s hT')
  have hgrow := (Compat.grows_iff.mp (Family.nodeStepOn_tickPost r
    (Compat.grows_step Lt _ (fun _ => True)) v he hw trivial hds (Compat.grows_refl _))).2
  have hvj : r.2.point.HonestAt v (r.2.cutTime (j + 1)) := by rw [hjt]; exact hvt
  have hsubL : Lt.node.fg.tree ⊆ HonestBlocks r :=
    fun B hB => store_subset_honestBlocks hv hjl hvj (hgrow hB)
  obtain ⟨R, hR, hRr⟩ := (AC.nodeChain_iff.mp hNC).2.2.1 l hl
  have hRH := hsubL hR
  have hnt : r.2.cutTime (j + 1) < slotStart r C.slot := by rw [hjt]; exact hts
  have hJ : ∀ σ, σ ≤ l.slot → JointLock r σ l (j + 1) := fun σ hσ =>
    jointLock_iff.mpr (Or.inr ⟨v, j, t, pre, post, rfl, he, hw, hds, hvt, hl, hlf, hσ⟩)
  -- the lock's writing read, at or before the tick
  obtain ⟨j₁, hj₁j, q, hq, hqs, hp, -, ⟨x', hc, hx'⟩, -⟩ :=
    writer_tickPre_fast v he hw (pre := pre) (post := .attest :: post) hds l hl
  have hj₁ : j₁ < r.2.events.length := by omega
  have hh₁ : r.2.point.HonestAt v (r.2.cutTime (j₁ + 1)) := fun hf =>
    hvj (r.2.point.faultyAt_mono (hmono (j₁ + 1) (j + 1) (by omega) hjl) hf)
  have hxx' : RunExtends r l.target x' := runExtends_of_local hsubL hRH hx'
  have hW : WrittenBy r l (j + 1) v j₁ q x' :=
    writtenBy_iff.mpr ⟨by omega, hj₁, hh₁, hq, hqs, hp, hc, hxx'⟩
  -- a refined target is named by a held block of slot below `s`
  have hRef : l.target.status ≠ .pending →
      ∃ X ∈ HonestBlocks r, X.root = l.target.root ∧ X.slot < s := fun hp' => by
    obtain ⟨X, hX, hXr, hXs⟩ := ((AC.lockSlot_iff.mp hLS).2 l hl).2 hp'
    exact ⟨X, hsubL hX, hXr, hXs⟩
  exact prevSlotJointLock_comparable hv hnc hD hC hs hij hCH hcut hy hz hJ hjl hnt hls
    ⟨v, j₁, q, x', hW⟩ ⟨R, hRH, hRr⟩ hRef

/-- **SC2's `htick`**: every next-slot fast lock of a tick's `.attest` state at a tick before
`ts(C.slot)` is root-comparable with the honest proposal `C` (`tickPreLock_comparable`). -/
theorem tickPre_prevSlot_roots_early (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j' s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedFrom r g rh aR C.slot z)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j' + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z) :
    ∀ (v : V) (j : Nat) (t : Time) (pre post : List Duty),
      r.2.events[j]? = some (.tick v t) → r.1.awake v t = true →
      (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post →
      r.2.point.HonestAt v t → t < slotStart r C.slot →
      ∀ l ∈ (Family.tickPre r v j t pre).1.st.node.ac.locks, l.fast = true →
        l.slot + 1 = C.slot → RootsComparable r l.target.root C.root := by
  intro v j t pre post he hw hds hvt hts l hl hlf hls
  have hcmp := tickPreLock_comparable hv hnc hD hC hs hij hCH hcut hy hz he hw hds hvt hts
    hl hlf hls
  -- the target's block, held by the tick state, is honest
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hjt : r.2.cutTime (j + 1) = t := evtTime_of_getElem he
  have hgrow := (Compat.grows_iff.mp (Family.nodeStepOn_tickPost r
    (Compat.grows_step (Family.tickPre r v j t pre).1.st _ (fun _ => True)) v he hw trivial hds
    (Compat.grows_refl _))).2
  have hNC := (Family.nodeStepOn_tickPre r (Compat.grows_step (Reads.atCut r v j) _
    (fun _ => True)) v he hw trivial hds (Compat.grows_refl _)).2.1
  obtain ⟨R, hR, hRr⟩ := (AC.nodeChain_iff.mp hNC).2.2.1 l hl
  have hvj : r.2.point.HonestAt v (r.2.cutTime (j + 1)) := by rw [hjt]; exact hvt
  have hRH := store_subset_honestBlocks hv hjl hvj (hgrow hR)
  have h := rootsComparable_of_nodesComparable hv hnc ⟨C, hCH, rfl⟩ ⟨R, hRH, hRr⟩ hcmp
  rw [rootsComparable_iff] at h ⊢
  exact fun X hX hXr Y hY hYr => (h Y hY hYr X hX hXr).symm

end Consensus.EpbsGoldilocks

end
