module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadReach
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The anchor at an honest cut is comparable with a node compatible with every confirmation

A lock that is live after the slot of the start lies below a node confirmed from the start on
(`SleepyFrom.live_lock_from`). So a node `b` of an honest frame that is compatible with all of these
is comparable with every live lock target (`AC.live_comparable`), hence with the anchor
(`AC.anchor_comparable`). No lock needs to exist, so no committee bound is used. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **A lock that is live after the slot of the start is below a node confirmed from the start
on.** -/
theorem SleepyFrom.live_lock_from {r : (epbsSystem ep V).Run} {st : Start}
    (sleepy : SleepyFrom r st) {y : V} {k : Nat} (hcut : HonestCut r y k) {t : Time}
    (hpast : st.Past r t) {l : Lock} (hl : l ∈ (Reads.atCut r y k).node.ac.locks)
    (hlive : (Family.params (Reads.atCut r y k)).slot t ≤ l.expiry) :
    ∃ c, EventFrom r st k c ∧ RunExtends r l.target c := by
  refine lock_from sleepy.clean.1 sleepy.start hcut hl ?_
  have h1 := Family.lockExpiry_atCut r y k l hl
  change l.expiry ≤ l.slot + ep.k at h1
  rcases Start.past_iff.mp hpast with h | h
  · have := ep.two_le_k
    omega
  · have hΔ := r.1.ΔAC_pos
    have := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y k))
      (le_trans (by positivity) h) ((st.slot + 1 : Nat) : Int)).mp h
    omega

/-- An honest confirmation after the slot of the start is one from the start on. -/
theorem EventFrom.of_past {r : (epbsSystem ep V).Run} {st : Start} (hv : (epbsSystem ep V).Valid r)
    {y : V} {i p n : Nat} {x : Node} (hi : i < n) (hy : r.2.point.HonestAt y (evtTime r i))
    (hx : ConfirmedEvent r y i p x) (hpast : st.Past r (evtTime r i)) : EventFrom r st n x := by
  obtain ⟨s, hx⟩ := confirmedEvent_iff_exists_slot.mp hx
  refine eventFrom_iff.mpr (.inr ⟨y, i, p, s, hi, hy, ?_, hx⟩)
  rcases Start.past_iff.mp hpast with h | h
  · exact h.le.trans (Nat.zero_le s)
  · by_contra! hs
    have h1 := slotStart_le (E := r.1) (Nat.succ_le_of_lt hs)
    have hΔ := r.1.ΔAC_pos
    push_cast at h1 h
    rcases (slottedConfirmation_time hv hx).2 with h2 | h2 <;> push_cast at h2 <;> linarith

/-! ### The raw frame of an honest cut

The read (`Family`'s confirmed output) walks the raw frame and state, not their erasures. -/

variable (r : (epbsSystem ep V).Run) (y : V) (k : Nat) in
/-- The raw frame of a cut: finite, roots injective, holding its root, and anchored at it. -/
theorem rawFrame_wellFormed :
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    Φ.tree.Finite ∧ Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree ∧
      Φ.F ∈ Φ.tree ∧
      ∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x := by
  intro Φ
  obtain ⟨hr, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hr
  obtain ⟨-, -, -, hanch, -⟩ := Family.frame_wellFormed_atCut r y k
  refine ⟨hacc.1.subset (fun _ h => h.1), fun X hX Y hY he => hacc.2.1.1 hX.1 hY.1 he,
    ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hr).1, .refl⟩, fun x ⟨X, hX, hXr⟩ => ?_⟩
  have h := hanch x ⟨eraseBlock X, ⟨X, hX, rfl⟩, (eraseBlock_root X).trans hXr⟩
  have hF : (eraseFrame Φ).F.root = Φ.F.root := eraseBlock_root _
  rw [hF] at h
  exact extends_of_eraseFrame h

/-- **The anchor of the raw frame and state at an honest cut is comparable with a frame node
compatible with every node confirmed from the start on**, after the slot of the start. -/
theorem anchor_comparable_atCut_raw {r : (epbsSystem ep V).Run} {st : Start}
    (sleepy : SleepyFrom r st) {y : V} {k : Nat} (hcut : HonestCut r y k) {b : Node}
    (hbΦ : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = b.root)
    (hP : ∀ c, EventFrom r st k c → CompatibleNodes r c b) {t : Time}
    (hpast : st.Past r t) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) b
        (AC.anchor (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
          (Goldilocks.Node.frame (Reads.atCut r y k).node) t) ∨
      Extends (Goldilocks.Node.frame (Reads.atCut r y k).node)
        (AC.anchor (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
          (Goldilocks.Node.frame (Reads.atCut r y k).node) t) b := by
  obtain ⟨-, hR, -, hanch⟩ := rawFrame_wellFormed r y k
  have erased {x : Node}
      (hx : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root) :
      ∃ X ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)).tree,
        X.root = x.root := by
    obtain ⟨X, hX, hXr⟩ := hx
    exact ⟨eraseBlock X, ⟨X, hX, rfl⟩, (eraseBlock_root X).trans hXr⟩
  refine AC.anchor_comparable (sp := Family.params (Reads.atCut r y k))
    (A := (Reads.atCut r y k).node.ac) (t := t) (hanch b hbΦ)
    (fun l hl => AC.live_comparable hR (fun l hl hlive hlΦ => ?_) hl)
  obtain ⟨c, hc, hlc⟩ := sleepy.live_lock_from hcut hpast hl hlive
  exact (CompatibleNodes.below sleepy.clean (hP c hc).symm hlc).imp
    (fun h => extends_of_eraseFrame (extends_frame_of_run sleepy.clean hcut (erased hbΦ)
      (erased hlΦ) h))
    fun h => extends_of_eraseFrame (extends_frame_of_run sleepy.clean hcut (erased hlΦ)
      (erased hbΦ) h)

/-- **The read cut's head covers a PENDING node compatible with every node confirmed from the start
on** (the `HeadCover` shape at cut `k`): the node is below the finalized root, or it lies in the
frame between the finalized root and the output head. The anchor is comparable with the node
(`anchor_comparable_atCut_raw`); below the anchor the node is below the output head, and above it
the output walk's per-step conditions (`hStatus`, `hWin`, as in `outputHead_extends_of_path`) carry
the walk to it. -/
theorem headCover_of_walk {r : (epbsSystem ep V).Run} {st : Start} (sleepy : SleepyFrom r st)
    {y : V} {k : Nat} (hcut : HonestCut r y k) (hpast : st.Past r (Reads.atCut r y k).time)
    {b : Node} (hb : b.status = .pending) (hP : ∀ c, EventFrom r st k c → CompatibleNodes r c b)
    (hin : RunExtends r b ⟨(Goldilocks.Node.frame (Reads.atCut r y k).node).F.root, .pending⟩ ∨
      ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = b.root)
    (hStatus : let L := Reads.atCut r y k
      let sp := Family.params L
      let A := L.node.ac
      let Φ := Goldilocks.Node.frame L.node
      let t := L.time
      ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ b → Extends Φ (AC.anchor sp A Φ t) ⟨B.root, .pending⟩ →
      chooseStatus Φ (AC.anchor sp A Φ t) (sp.slot t) B (AC.views sp A Φ t false)
        (AC.splitCount sp A Φ (sp.slot t) false B) (AC.domain sp A Φ Φ.tree) A.holds id
        (if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
          else AC.views sp A Φ t true) = st)
    (hWin : let L := Reads.atCut r y k
      let sp := Family.params L
      let A := L.node.ac
      let Φ := Goldilocks.Node.frame L.node
      let t := L.time
      let W := if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
        else AC.views sp A Φ t true
      ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ b → Extends Φ (AC.anchor sp A Φ t) ⟨B.root, st⟩ →
      AC.domain sp A Φ Φ.tree ⟨C.root, .pending⟩ ∧ (B ∉ Φ.viableHeads ∨ C.slot = sp.slot t ∨
        W.participants.card < 2 * W.score (Extends Φ ⟨C.root, .pending⟩) true) ∧
      ∀ D ∈ Φ.tree, D ≠ C → AC.domain sp A Φ Φ.tree ⟨D.root, .pending⟩ → ChildBinds B D st →
        (B ∉ Φ.viableHeads ∨ D.slot = sp.slot t ∨
          W.participants.card < 2 * W.score (Extends Φ ⟨D.root, .pending⟩) true) →
        W.score (Extends Φ ⟨D.root, .pending⟩) true <
          W.score (Extends Φ ⟨C.root, .pending⟩) true) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    RunExtends r b ⟨Φ.F.root, .pending⟩ ∨ (Extends Φ ⟨Φ.F.root, .pending⟩ b ∧
      Extends Φ b (AC.outputHead (Family.params L) L.node.ac Φ L.time)) := by
  intro L Φ
  rcases hin with h | hbΦ
  · exact Or.inl h
  obtain ⟨hTree, hR, hF, hanch⟩ := rawFrame_wellFormed r y k
  exact Or.inr ⟨hanch b hbΦ, outputHead_extends_of_comparable hTree hR hF hb
    (anchor_comparable_atCut_raw sleepy hcut hbΦ hP hpast)
    hStatus hWin⟩

end Consensus.EpbsGoldilocks

end
