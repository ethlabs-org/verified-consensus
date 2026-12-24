module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.PayloadSide
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # An honest HEAD's target block is of its slot or earlier, PENDING in its own slot

At every cut before the end of slot `c`, a node stores blocks of slot at most `c`, and its
non-PENDING lock targets are on blocks of slot below `c` (`AC.LockSlot`). The state that casts a
HEAD of slot `c` has locks that extend to such locks or to confirmations of its event, so they have
the same bound (`AC.SlotOk`). The walk starts below a lock target and keeps a block of slot `c`
PENDING, and the retreat goes to an ancestor: the cast target has the bound too.
-/

public section

namespace Consensus.EpbsGoldilocks

open Model Family Wire

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time} {T : Set (Beacon sp.n)}
  {c : Nat} (hsub : Φ.tree ⊆ T) (hRT : Set.InjOn (fun B : Beacon sp.n => B.root) T)
include hsub hRT

/-- An ancestor of a node named below `c` is named below `c`. -/
private theorem refinedBelow_down (hTc : ∀ X ∈ T, X.slot ≤ c) {x y : Node} (h : Extends Φ x y)
    (hy : RefinedBelow T c y) : RefinedBelow T c x := by
  rcases h.cases_head with rfl | ⟨_, ⟨B, hB, hBr, -⟩, -⟩
  · exact hy
  · exact refinedBelow_of_extends hsub hRT hTc hy h ⟨B, hB, hBr⟩

/-- The target of a cast HEAD is named below the clock's slot when it is not PENDING. -/
private theorem tryHead_refinedBelow (hTc : ∀ X ∈ T, X.slot ≤ sp.slot t) (hFt : Φ.F ∈ Φ.tree)
    (hA : ∀ l ∈ A.locks, SlotOk T (sp.slot t) l) (self : Fin sp.n) {e : Em sp}
    (he : e ∈ (tryHead sp A Φ t self).2) {a : HeadVote sp.n} (hm : e.msg = .head a) :
    RefinedBelow T (sp.slot t) a.target := by
  classical
  have hH : RefinedBelow T (sp.slot t) (walk sp A Φ t false).2.1 := by
    unfold walk
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hB, hBr⟩ := beacon_spec (sp := sp) (Φ := Φ) (anchor_root (t := t)
      (A := unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)) hFt)
    refine headWalk_refinedBelow hsub _ _ _ (hsub hB) ?_
    rw [hBr]
    exact anchor_refinedBelow hsub hRT hTc fun l hl => unlock_slotOk hsub hRT hTc hFt hA hl
  unfold tryHead at he
  dsimp only at he
  split at he
  · cases he
  generalize walk sp A Φ t false = w at he hH
  obtain ⟨U, H, d⟩ := w
  dsimp only at he hH
  split at he
  · cases he
  split at he
  · cases he
  obtain rfl := List.mem_singleton.mp he
  cases hm
  dsimp only
  split
  · exact hH
  cases hd : Confirmation.deepest Φ _ with
  | none => exact refinedBelow_iff.mpr fun h => absurd rfl h
  | some y => exact refinedBelow_down hsub hRT hTc (Confirmation.deepest_spec hd).1.2.1 hH

end AC

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A block that the caster holds at the target's root after an honest cast is of the HEAD's slot or
earlier, and the target is PENDING if it is of the HEAD's slot. -/
private theorem emitted_target_slot (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (hE : EmittedAt r a j) {X : Beacon (Fintype.card V)}
    (hX : X ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree)
    (hXr : X.root = a.target.root) :
    X.slot ≤ a.slot ∧ (X.slot = a.slot → a.target.status = .pending) := by
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  generalize r.2.key a.signer = v at hq hhon hX
  have hΔ := r.1.ΔAC_pos
  obtain ⟨-, -, -, hhi⟩ := head_cast_sends hv hq hqa
  obtain ⟨ev, hev, -⟩ := cast_event r hv hq hqa
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hend : evtTime r j < 4 * r.1.ΔAC * (a.slot + 1 : Nat) := by push_cast; linarith
  obtain ⟨hqt, hsub⟩ := tally_frame_retained r.2 hv v j hj q hq
  obtain ⟨A, -, -, -, hs, -, -, -, -, -, -, -, -, ⟨self, e, he, hm⟩, -, -, -, -, -, hlocks, -⟩ :=
    walkInput_of_head_cast_locks_own hv hq hqa (hqt ▸ hhon)
  have hcut (i) (hi : i ≤ j + 1) := AC.lockSlot_iff.mp (Family.lockSlot_atCut r hv v
    (hi.trans hj) a.slot fun j' hj' e he _ _ =>
      evtTime_of_getElem he ▸ (evtTime_mono hv (by omega) hj).trans_lt hend)
  -- the store `T` after the event, and its erasure, which holds the frames of the event
  set T := (Reads.atCut r v (j + 1)).node.fg.tree
  have hTc : ∀ X ∈ T, X.slot ≤ a.slot := (hcut _ le_rfl).1
  have hRT : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) T := by
    intro X hX Y hY h
    have hX' : (Reads.atCut r v (j + 1)).node.fg.blocks X.root = some X := hX
    rw [show X.root = Y.root from h] at hX'
    exact Option.some.inj (hX'.symm.trans hY)
  have hRT' : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (eraseBlock '' T) := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ h
    exact congrArg eraseBlock (hRT hX hY h)
  have hTc' : ∀ X ∈ eraseBlock '' T, X.slot ≤ a.slot := by
    rintro _ ⟨X, hX, rfl⟩
    exact hTc X hX
  let sp := params (Reads.atCut r v j)
  have erased {x : Node} : AC.RefinedBelow (sp := sp) T a.slot x ↔
      AC.RefinedBelow (sp := sp) (eraseBlock '' T) a.slot x := by
    refine (AC.refinedBelow_iff (sp := sp)).trans
      (Iff.trans ?_ (AC.refinedBelow_iff (sp := sp)).symm)
    exact forall_congr' fun _ => ⟨fun ⟨X, hX, h⟩ => ⟨_, ⟨X, hX, rfl⟩, h⟩,
      fun ⟨_, ⟨X, hX, rfl⟩, h⟩ => ⟨X, hX, h⟩⟩
  -- the locks of the casting state have the bound
  have hA : ∀ l ∈ A.locks, AC.SlotOk (sp := sp) (eraseBlock '' T) a.slot l := by
    intro l hl
    have down {x : Node} (h : LocalExtends (Reads.atCut r v (j + 1)) l.target x)
        (hx : AC.RefinedBelow (sp := sp) (eraseBlock '' T) a.slot x) :=
      erased.mp (AC.refinedBelow_down subset_rfl hRT hTc (localExtends_iff.mp h)
        (erased.mpr hx))
    rw [AC.slotOk_iff]
    rcases hlocks l hl with ⟨l₀, hl₀, hls, -, -, hx⟩ | ⟨q', hq', hls, -, ⟨x, hc, hx⟩, -⟩
    · obtain ⟨h₁, h₂⟩ := (hcut j j.le_succ).2 l₀ hl₀
      exact ⟨hls ▸ h₁, down hx (erased.mp (AC.refinedBelow_iff.mpr fun hp =>
        (h₂ hp).imp fun X hX => ⟨Family.fg_blocks_mono hv v j.le_succ hX.1, hX.2⟩))⟩
    · obtain ⟨hqt', hsub'⟩ := tally_frame_retained r.2 hv v j hj q' hq'
      obtain ⟨hreg, hopt⟩ := tallyRead_timing hv hj hq'
      have hle : 4 * r.1.ΔAC * (q'.slot : Int) ≤ evtTime r j := by
        rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
        · linarith [(hreg hk).1]
        · exact (hopt hk).1
      have hqs : q'.slot ≤ a.slot := Nat.lt_succ_iff.mp
        (by exact_mod_cast lt_of_mul_lt_mul_left (hle.trans_lt hend) (by positivity))
      refine ⟨hls ▸ hqs, down hx ?_⟩
      rcases Compat.confirms_iff.mp hc with ⟨-, h⟩ | ⟨-, jn, ve, h⟩
      · exact AC.candidate_refinedBelow hsub' hqs (Confirmation.deepest_spec h).1.1
      · exact AC.select_refinedBelow hsub' (hqt'.trans hqt.symm ▸ hs.ge) h
  refine ⟨hTc X hX, fun hslot => ?_⟩
  by_contra hp
  rw [hs] at hTc' hA erased
  obtain ⟨Y, hY, hYr, hlt⟩ := AC.refinedBelow_iff.mp (erased.mpr (AC.tryHead_refinedBelow hsub hRT'
    hTc' (cast_frame_F_mem r hv hq hqa) hA self he hm)) hp
  obtain rfl := hRT hX hY (hXr.trans hYr.symm)
  omega

/-- **An honest HEAD's target block is of its slot or earlier**: the caster holds it after its cast
(`emitted_target_held`). -/
theorem emitted_target_slot_le (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (hE : EmittedAt r a j) :
    ∃ T ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
      T.root = a.target.root ∧ T.slot ≤ a.slot :=
  have ⟨_, hq, hqa, _⟩ := emittedAt_iff.mp hE
  have ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
  ⟨T, hT, hTr, (emitted_target_slot hv hE hT hTr).1⟩

/-- **An honest HEAD's target is PENDING when its block is of the HEAD's slot.** The walk keeps a
block of the current slot PENDING (`chooseStatus`) except at its anchor, a live lock target or the
finalized root; every lock target is PENDING on a current-slot block, so the anchor is too; and
`present` keeps the status of a current-slot target. -/
theorem emitted_target_pending (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (hE : EmittedAt r a j) {T : Beacon (Fintype.card V)}
    (hT : T ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree)
    (hTr : T.root = a.target.root) (hslot : T.slot = a.slot) : a.target.status = .pending :=
  (emitted_target_slot hv hE hT hTr).2 hslot

end Consensus.EpbsGoldilocks

end
