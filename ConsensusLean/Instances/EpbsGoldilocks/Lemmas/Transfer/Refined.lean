module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitReady
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OutboxShape
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Carrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.HonestBallots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

/-! # Refined ancestry transport and pre-retreat walk replay -/

public section

namespace Consensus.EpbsGoldilocks

open Model

/-- Enlarging the frame tree keeps every binding and status step of a refined path. -/
theorem extends_of_tree_subset {n : Nat} {Φ Ψ : Frame n} (hTree : Φ.tree ⊆ Ψ.tree)
    {x y : Node} (h : Extends Φ x y) : Extends Ψ x y := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨B, hB, hRoot, hSplit | ⟨hPending, C, hC, hChild, hBind⟩⟩ := he
    · exact ih.tail ⟨B, hTree hB, hRoot, Or.inl hSplit⟩
    · exact ih.tail ⟨B, hTree hB, hRoot, Or.inr ⟨hPending, C, hTree hC, hChild, hBind⟩⟩

/-- A path in an honest cut's FG frame witnesses run ancestry with the same refined endpoints.
It remains a witness even if a later frame prunes the blocks on that path. -/
theorem runExtends_of_honestCut {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {i : Nat} (hi : HonestCut r v i) {x y : Node}
    (h : Extends (Goldilocks.Node.frame (Reads.atCut r v i).node) x y) : RunExtends r x y := by
  let L := Reads.atCut r v i
  have hmono := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hSeen : ∀ B ∈ L.node.fg.tree, B ∈ HonestBlocks r := by
    intro B hB
    exact ⟨v, i, r.2.cutTime i, hi.1, hmono 0 i (Nat.zero_le _) hi.1,
      fun k hk => hmono (k + 1) i hk hi.1, hi.2, hB⟩
  have hFrame : (Goldilocks.Node.frame L.node).tree ⊆ HonestBlocks r :=
    fun _ hB => hSeen _ hB.1
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hF : L.node.fg.F ∈ L.node.fg.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  exact ⟨L.node.fg.F, hSeen _ hF, extends_of_tree_subset hFrame h⟩

private theorem headWalk_tip {n : Nat} {Φ : Frame n} (a : Node) (s : Nat)
    (H V : Declaration n Node) (P : Beacon n → PtcCount n) (dom : Node → Prop)
    (held : Envelope n → Prop) (fuel : Nat) (B : Beacon n) (i : Status) (hB : B ∈ Φ.tree)
    (hi : s ≤ B.slot → i = .pending) :
    let x := headWalk Φ a s H P V dom held id fuel B i
    ∃ C ∈ Φ.tree, C.root = x.root ∧ (s ≤ C.slot → x.status = .pending) := by
  classical
  have stop (B : Beacon n) (i : Status) (hs : s ≤ B.slot) (hi : i = .pending) :
      (if i = .pending then chooseStatus Φ a s B H (P B) dom held id V else i) = .pending := by
    rw [ite_eq_left hi, chooseStatus, ite_eq_left hs]
  induction fuel generalizing B i with
  | zero =>
    rw [headWalk]
    exact ⟨B, hB, rfl, fun hs => stop B i hs (hi hs)⟩
  | succ k ih =>
    have hstop := fun hs => stop B i hs (hi hs)
    rw [headWalk]
    dsimp only
    generalize (if i = .pending then chooseStatus Φ a s B H (P B) dom held id V else i) = st
      at hstop ⊢
    split
    · rename_i h
      exact ih h.choose .pending h.choose_spec.1.1 (fun _ => rfl)
    · exact ⟨B, hB, rfl, hstop⟩

/-- A voter walk that reaches a current-slot beacon stops at its PENDING node if its
anchor is on the path to the beacon and the frame has no later-slot beacons. This is
about the raw walk result, not the HEAD target after sampling retreat. -/
theorem walk_eq_pending_of_reaches {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {Q : Beacon sp.n} (hQ : Q ∈ Φ.tree) (hs : Q.slot = sp.slot t)
    (hSlots : ∀ B ∈ Φ.tree, B.slot ≤ Q.slot)
    (hAnchor : ∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) → Extends Φ a ⟨Q.root, .pending⟩)
    (hReach : Extends Φ ⟨Q.root, .pending⟩ (AC.walk sp A Φ t false).2.1) :
    (AC.walk sp A Φ t false).2.1 = ⟨Q.root, .pending⟩ := by
  classical
  unfold AC.walk at hAnchor hReach ⊢
  dsimp only at hAnchor hReach ⊢
  obtain ha := hAnchor _ _ rfl
  generalize AC.unlock sp A Φ t _ _ = U at ha hReach ⊢
  let a := AC.anchor sp U Φ t
  let B := AC.beacon sp Φ a
  have ⟨hB, hBa⟩ := AC.beacon_spec (sp := sp) (Φ := Φ) (h := AC.anchor_root (A := U) (t := t) hF)
  have ha' : Extends Φ ⟨B.root, a.status⟩ ⟨Q.root, .pending⟩ := by
    rw [hBa]; exact ha
  have same {C : Beacon sp.n} (hC : C ∈ Φ.tree) {x : Node} (hx : x.root = C.root)
      (hpath : Extends Φ ⟨Q.root, .pending⟩ x) : C.root = Q.root := by
    by_contra hCQ
    obtain ⟨_, D, hD, hQD, -, hDx⟩ := extends_child hRoot hQ hpath (hx ▸ hCQ)
    obtain ⟨E, hE, -, hDE⟩ := slot_le_of_extends hRoot hDx hD rfl
    exact (hQD.2.1.trans_le hDE).not_ge (hSlots E hE)
  have hi : sp.slot t ≤ B.slot → a.status = .pending := by
    intro hBs
    have hBQ : Q.root = B.root := by
      by_contra hne
      obtain ⟨_, D, hD, hBD, -, hDQ⟩ := extends_child hRoot hB ha' hne
      obtain ⟨E, hE, -, hDE⟩ := slot_le_of_extends hRoot hDQ hD rfl
      exact (hBD.2.1.trans_le hDE).not_ge ((hSlots E hE).trans (hs.le.trans hBs))
    by_contra hp
    have he : Extends Φ ⟨Q.root, .pending⟩ ⟨B.root, a.status⟩ :=
      .single ⟨Q, hQ, rfl, Or.inl ⟨rfl, hBQ.symm, hp⟩⟩
    exact hp (congrArg Node.status (extends_antisymm hTree hRoot ha' he))
  obtain ⟨C, hC, hCx, hPending⟩ := headWalk_tip a _ _ _ _ _ _ _ B a.status hB hi
  have hCQ := same hC hCx.symm hReach
  have hCeq := hRoot hC hQ hCQ
  subst C
  exact (Node.mk.injEq ..).mpr ⟨hCx.symm, hPending hs.ge⟩

private theorem headWalk_reaches_best {n : Nat} {Φ : Frame n} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a : Node} {s : Nat}
    {V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {Q : Beacon n} (hQ : Q ∈ Φ.tree)
    {checkpoint : Node} (hCheckpoint : Extends Φ checkpoint ⟨Q.root, .pending⟩)
    (hStep : ∀ B C st, B ∈ Φ.tree → C ∈ Φ.tree → ChildBinds B C st →
      Extends Φ a ⟨B.root, st⟩ →
      Extends Φ checkpoint ⟨B.root, st⟩ →
      Extends Φ ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      let score (D : Beacon n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
      let gate (D : Beacon n) := B ∉ Φ.viableHeads ∨ D.slot = s ∨ V.participants.card < 2 * score D
      (a ≠ ⟨B.root, st⟩ → chooseStatus Φ a s B V (P B) dom held id V = st) ∧
      (dom ⟨C.root, .pending⟩ ∧ gate C) ∧
      ∀ D ∈ Φ.tree, ChildBinds B D st → dom ⟨D.root, .pending⟩ → gate D →
        score D < score C ∨ (score D = score C ∧ C.root ≤ D.root))
    (fuel : Nat) (B : Beacon n) (i : Status) (hB : B ∈ Φ.tree)
    (hPrefix : Extends Φ a ⟨B.root, i⟩)
    (hpath : Extends Φ ⟨B.root, i⟩ ⟨Q.root, .pending⟩)
    (hfuel : Confirmation.rank Φ ⟨Q.root, .pending⟩ ≤ Confirmation.rank Φ ⟨B.root, i⟩ + 2*fuel)
    (hReach : Extends Φ checkpoint (headWalk Φ a s V P V dom held id fuel B i)) :
    Extends Φ ⟨Q.root, .pending⟩ (headWalk Φ a s V P V dom held id fuel B i) := by
  classical
  induction fuel generalizing B i with
  | zero =>
    have he : (⟨B.root, i⟩ : Node) = ⟨Q.root, .pending⟩ := by
      by_contra hn
      have := rank_lt_of_extends hTree hRoot hpath hn
      omega
    rw [← he]
    exact headWalk_extends a s V V P dom held 0 B i hB
  | succ k ih =>
    by_cases hr : Q.root = B.root
    · have he : (⟨B.root, i⟩ : Node) = ⟨Q.root, .pending⟩ := by
        by_cases hi : i = .pending
        · exact (Node.mk.injEq ..).mpr ⟨hr.symm, hi⟩
        · exact extends_antisymm hTree hRoot hpath
            (.single ⟨Q, hQ, rfl, Or.inl ⟨rfl, hr.symm, hi⟩⟩)
      rw [← he]
      exact headWalk_extends a s V V P dom held _ B i hB
    obtain ⟨st, C, hC, hbind, hist, hCQ⟩ := extends_child hRoot hB hpath hr
    have hBi : Extends Φ ⟨B.root, i⟩ ⟨B.root, st⟩ :=
      split_extends hB _ _ (fun h => hist.resolve_left h |>.symm)
    have hBC : Extends Φ ⟨B.root, st⟩ ⟨C.root, .pending⟩ :=
      .single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩
    have next := ih C .pending hC (hPrefix.trans (hBi.trans hBC)) hCQ (by
      have hne : (⟨B.root, st⟩ : Node) ≠ ⟨C.root, .pending⟩ := by
        intro h
        rw [((Node.mk.injEq ..).mp h).2] at hbind
        exact hbind.2.2
      have h₁ := rank_lt_of_extends hTree hRoot hBC hne
      have h₂ : Confirmation.rank Φ ⟨B.root, i⟩ ≤ Confirmation.rank Φ ⟨B.root, st⟩ := by
        by_cases h : (⟨B.root, i⟩ : Node) = ⟨B.root, st⟩
        · rw [h]
        · exact (rank_lt_of_extends hTree hRoot hBi h).le
      have h₃ := rank_pending_even (Φ := Φ) Q
      have h₄ := rank_pending_even (Φ := Φ) C
      omega)
    by_cases hReplay : Extends Φ checkpoint ⟨B.root, st⟩
    swap
    -- Before the checkpoint, the actual walk must take its binding child.
    · have hCr : Extends Φ ⟨C.root, .pending⟩ checkpoint := by
        have hBr := (extends_total hRoot hCheckpoint (hBC.trans hCQ)).resolve_left hReplay
        rcases hBr.cases_head with he | ⟨x, ⟨D, hD, hDr, hs | ⟨hx, E, hE, hEr, hDE⟩⟩, hxr⟩
        · exact (hReplay (he ▸ .refl)).elim
        · have hb := hbind.2.2
          have hp : st = .pending := hs.1
          rw [hp] at hb
          exact hb.elim
        · obtain rfl := hRoot hD hB hDr
          have he : x = ⟨E.root, .pending⟩ := (Node.mk.injEq ..).mpr ⟨hEr.symm, hx⟩
          subst x
          obtain rfl := child_unique hRoot hB hE hC hDE hbind (hxr.trans hCheckpoint) hCQ
          exact hxr
      revert hReach
      rw [headWalk]
      dsimp only
      generalize (if i = .pending then chooseStatus Φ a s B V (P B) dom held id V else i) = actual
      split
      · rename_i h
        intro hReach
        have hE := h.choose_spec.1
        have hEt := headWalk_extends a s V V P dom held k h.choose .pending hE.1
        obtain he := child_unique hRoot hB hE.1 hC hE.2.2.1 hbind hEt (hCr.trans hReach)
        rw [he] at hReach ⊢
        exact next hReach
      · intro hReach
        obtain ⟨D, hD, hDr, hCD⟩ := slot_le_of_extends hRoot (hCr.trans hReach) hC rfl
        exact (hbind.2.1.not_ge ((hRoot hD hB hDr) ▸ hCD)).elim
    obtain ⟨hStatus, ⟨hDom, hGate⟩, hBest⟩ :=
      hStep B C st hB hC hbind (hPrefix.trans hBi) hReplay hCQ
    have hst : (if i = .pending then chooseStatus Φ a s B V (P B) dom held id V else i) = st := by
      rcases hist with hi | hi
      · rw [ite_eq_left hi]
        apply hStatus
        intro he
        have hI := extends_antisymm hTree hRoot hBi (he ▸ hPrefix)
        have hb := hbind.2.2
        rw [← ((Node.mk.injEq ..).mp hI).2, hi] at hb
        exact hb
      · have hn : i ≠ .pending := by
          intro hp
          rw [← hi, hp] at hbind
          exact hbind.2.2
        rw [ite_eq_right hn, hi]
    let score (D : Beacon n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
    let eligible (D : Beacon n) := D ∈ Φ.tree ∧ dom ⟨D.root, .pending⟩ ∧ ChildBinds B D st ∧
      (B ∉ Φ.viableHeads ∨ D.slot = s ∨ V.participants.card < 2 * score D)
    have hCe : eligible C := ⟨hC, hDom, hbind, hGate⟩
    have hex : ∃ X, eligible X ∧ ∀ D, eligible D → score D < score X ∨
        (score D = score X ∧ X.root ≤ D.root) :=
      ⟨C, hCe, fun D hD => hBest D hD.1 hD.2.2.1 hD.2.1 hD.2.2.2⟩
    revert hReach
    rw [headWalk]
    simp only [hst]
    let tail := if h : ∃ X, eligible X ∧ ∀ D, eligible D → score D < score X ∨
        (score D = score X ∧ X.root ≤ D.root) then
      headWalk Φ a s V P V dom held id k h.choose .pending else ⟨B.root, st⟩
    change Extends Φ checkpoint tail → Extends Φ ⟨Q.root, .pending⟩ tail
    dsimp only [tail]
    rw [dite_eq_left hex]
    have hXe := hex.choose_spec.1
    have hCX : score hex.choose < score C ∨
        (score hex.choose = score C ∧ C.root ≤ hex.choose.root) :=
      hBest _ hXe.1 hXe.2.2.1 hXe.2.1 hXe.2.2.2
    have hXC : hex.choose = C := by
      rcases hex.choose_spec.2 C hCe with hlt | ⟨heq, hle⟩ <;>
        rcases hCX with hh | ⟨hh, hroot⟩
      · exact (lt_asymm hlt hh).elim
      · exact (hlt.ne hh.symm).elim
      · exact (hh.ne heq.symm).elim
      · exact hRoot hXe.1 hC (le_antisymm hle hroot)
    rw [hXC]
    exact next

theorem walk_eq_pending_of_checkpoint {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {Q : Beacon sp.n} (hQ : Q ∈ Φ.tree) (hs : Q.slot = sp.slot t)
    (hSlots : ∀ B ∈ Φ.tree, B.slot ≤ Q.slot)
    (hAnchor : ∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) → Extends Φ a ⟨Q.root, .pending⟩)
    (checkpoint : Node → Node)
    (hCheckpoint : ∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) → Extends Φ (checkpoint a) ⟨Q.root, .pending⟩ ∧
        Extends Φ (checkpoint a) (AC.walk sp A Φ t false).2.1)
    (hStep : ∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) → ∀ B C st, B ∈ Φ.tree → C ∈ Φ.tree → ChildBinds B C st →
        Extends Φ a ⟨B.root, st⟩ → Extends Φ (checkpoint a) ⟨B.root, st⟩ →
        Extends Φ ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
        let V := AC.views sp A Φ t false
        let score (D : Beacon sp.n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
        let gate (D : Beacon sp.n) := B ∉ Φ.viableHeads ∨ D.slot = Q.slot ∨
          V.participants.card < 2 * score D
        (a ≠ ⟨B.root, st⟩ →
          chooseStatus Φ a Q.slot B V (AC.splitCount sp A Φ Q.slot false B) d A.holds id V = st) ∧
        (d ⟨C.root, .pending⟩ ∧ gate C) ∧
        ∀ D ∈ Φ.tree, ChildBinds B D st → d ⟨D.root, .pending⟩ → gate D →
          score D < score C ∨ (score D = score C ∧ C.root ≤ D.root)) :
    (AC.walk sp A Φ t false).2.1 = ⟨Q.root, .pending⟩ := by
  refine walk_eq_pending_of_reaches hTree hRoot hF hQ hs hSlots hAnchor ?_
  classical
  unfold AC.walk at hAnchor hCheckpoint hStep ⊢
  dsimp only at hAnchor hCheckpoint hStep ⊢
  obtain ha := hAnchor _ _ rfl
  obtain ⟨hc, hr⟩ := hCheckpoint _ _ rfl
  obtain hstep := hStep _ _ rfl
  generalize AC.unlock sp A Φ t _ _ = U at ha hc hr hstep ⊢
  rw [← hs] at hr hstep ⊢
  have ⟨hB, hBa⟩ := AC.beacon_spec (sp := sp) (Φ := Φ) (h := AC.anchor_root (A := U) (t := t) hF)
  refine headWalk_reaches_best hTree hRoot hQ hc hstep _ _ _ hB ?_ ?_ ?_ hr
  · rw [hBa]
  · rw [hBa]; exact ha
  · have hc : {B ∈ Φ.tree | Extends Φ ⟨B.root, .pending⟩ ⟨Q.root, .pending⟩}.ncard ≤ Φ.tree.ncard :=
      Set.ncard_le_ncard Set.inter_subset_left hTree
    simp only [Confirmation.rank, ↓reduceIte] at hc ⊢
    omega

theorem recorded_anchor_extends {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {mode : Bool} (hF : Φ.F ∈ Φ.tree) {a d}
    (hd : (AC.walk sp A Φ t mode).1.tallies.head?.bind Tally.walkDomain = some (a, d)) :
    Extends Φ a (AC.walk sp A Φ t mode).2.1 := by
  classical
  unfold AC.walk at hd ⊢
  dsimp only at hd ⊢
  simp only [Bool.false_eq_true, ite_false] at hd ⊢
  obtain rfl := (Prod.mk.inj (Option.some.inj hd)).1.symm
  generalize AC.unlock sp A Φ t (AC.views sp A Φ t mode) = U
  have ⟨hB, hBa⟩ := AC.beacon_spec (h := AC.anchor_root (A := U) (t := t) hF)
  have he : (⟨(AC.beacon sp Φ (AC.anchor sp U Φ t)).root, (AC.anchor sp U Φ t).status⟩ : Node) =
      AC.anchor sp U Φ t := by rw [hBa]
  nth_rw 1 [← he]
  exact headWalk_extends _ _ _ _ _ _ _ _ _ _ hB

/-- A FULL node on the line to the unique current proposal passes the fresh gate. If it
is fresh, the proposal must be its first binding child; no receipt must predate freeze. -/
theorem freshFullReady_of_uniqueProposal_line {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {s : Nat} {B Q : Beacon sp.n}
    (hRoot : Set.InjOn (fun C : Beacon sp.n => C.root) Φ.tree) (hB : B ∈ Φ.tree)
    (hQ : AC.uniqueProposal sp A Φ s Q)
    (hpath : Extends Φ ⟨B.root, .full⟩ ⟨Q.root, .pending⟩) :
    AC.freshFullReady sp A Φ s ⟨B.root, .full⟩ := by
  intro D hD hDs hEq
  have hBD : B = D := hRoot hB hD ((Node.mk.injEq ..).mp hEq).1
  subst D
  have hQs := hQ.2.1
  have hne : Q.root ≠ B.root := by
    intro he
    have := congrArg Goldilocks.Block.slot (hRoot hQ.1 hB he)
    omega
  obtain ⟨st, C, hC, hBC, hst, hCQ⟩ := extends_child hRoot hB hpath hne
  have hst' : Status.full = st := hst.resolve_left (by decide)
  subst st
  have hCs : s ≤ C.slot := by
    have := hBC.2.1
    omega
  have hCQ' : Q.root = C.root := by
    by_contra hn
    obtain ⟨_, E, hE, hCE, -, hEQ⟩ := extends_child hRoot hC hCQ hn
    obtain ⟨X, hX, hx, hEX⟩ := slot_le_of_extends hRoot hEQ hE rfl
    have hXQ := congrArg Goldilocks.Block.slot (hRoot hX hQ.1 hx)
    have := hCE.2.1
    omega
  obtain rfl := hRoot hQ.1 hC hCQ'
  exact Or.inl ⟨Q, hQ, hBC⟩

/-- A frozen viable witness and local FULL readiness put the proposal line in the
recorded domain of the same cast input. -/
theorem cast_domain_of_proposal_line {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) {aq dq} (hd : q.walkDomain = some (aq, dq))
    (hTree : q.frame.tree.Finite) (hRoot : Set.InjOn Goldilocks.Block.root q.frame.tree)
    (hF : q.frame.F ∈ q.frame.tree) {Q : Beacon sp.n}
    (hQ : AC.uniqueProposal sp A q.frame (sp.slot q.time) Q)
    (hReady : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload B A.holds A.sampled id)
    (hViable : ∃ W ∈ q.frame.viableHeads, W ∈ q.frame.tree ∧ q.frame.Anc Q W ∧
      (A.targetStamp ⟨W.root, .pending⟩ < Goldilocks.AC.ETime.of
        (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc W C)) :
    ∀ x, Extends q.frame ⟨q.frame.F.root, .pending⟩ x →
      Extends q.frame x ⟨Q.root, .pending⟩ → dq x := by
  obtain ⟨W, hWV, hW, hQW, hStamp⟩ := hViable
  refine AC.walkDomain_of_line (A := A) (t := q.time) (b := Q) hTree hRoot hF hQ.1 ?_ ?_ aq dq ?_
  · intro B hB hFB hBQ
    exact Goldilocks.Frame.mem_viableTree_iff.mpr
      ⟨⟨hB, Or.inr ⟨Q, hQ.1, hQ.2.1, hBQ⟩⟩, hFB, W, ⟨hW, hStamp⟩, hWV, hBQ.trans hQW⟩
  · intro B hB hPath
    exact ⟨hReady B hB hPath, Or.inr ⟨Q, hQ.1, hQ.2.1, hPath⟩,
      freshFullReady_of_uniqueProposal_line hRoot hB hQ hPath⟩
  · unfold WalkInput at hA
    simpa only [hA, List.head?_cons, Option.bind_some] using hd

set_option backward.isDefEq.respectTransparency false in
private theorem recordOwn_tick_fg {ep : EpbsParams} {p : Model.Public}
    (L : Family.Local ep p) (hTick : L.atTick = true) (o : Wire.Object p.n) (ds)
    (ho : (∃ m, o.msg = .data (.ac m)) ∨ Wire.Forwarding o) :
    (Family.recordOwn L o ds).node.fg = L.node.fg ∧ (Family.recordOwn L o ds).atTick = true := by
  classical
  let R := Family.noteProposals L [o] ds
  let U := Family.ingest R o ds
  have hi : U.node.fg = L.node.fg ∧ U.atTick = true := by
    rcases ho with ⟨m, hm⟩ | hf
    · unfold U Family.ingest
      by_cases h₁ : Wire.Forwarding o
      · rw [ite_eq_left h₁]; exact ⟨rfl, hTick⟩
      rw [ite_eq_right h₁]
      by_cases h₂ : o ∈ R.seen
      · rw [ite_eq_left h₂]; exact ⟨rfl, hTick⟩
      rw [ite_eq_right h₂]
      by_cases h₃ : Family.futureSlot R o
      · rw [ite_eq_left h₃]; exact ⟨rfl, hTick⟩
      rw [ite_eq_right h₃]
      by_cases h₄ : Family.missingDependency R o
      · rw [ite_eq_left h₄]; exact ⟨rfl, hTick⟩
      rw [ite_eq_right h₄, hm]
      dsimp only
      by_cases ha : Wire.authentic o m
      · rw [ite_eq_left ha]; exact ⟨rfl, hTick⟩
      · rw [ite_eq_right ha]; exact ⟨rfl, hTick⟩
    · unfold U Family.ingest
      rw [ite_eq_left hf]
      exact ⟨rfl, hTick⟩
  have hU : (Family.release U).node.fg = L.node.fg ∧ (Family.release U).atTick = true := by
    unfold Family.release
    constructor <;> dsimp only <;> split
    all_goals first | exact hi.1 | exact hi.2
  let S := Family.release U
  have hretry : Family.retry (if L.atTick then 0 else S.pending.length) S = S := by
    rw [hTick]; rfl
  unfold Family.recordOwn
  dsimp only
  rw [hretry]
  exact hU

set_option backward.isDefEq.respectTransparency false in
/-- The proposal reads the FG store at the pre-event cut: the first tick duty only
flushes AC messages and wrappers, and recording those does not admit a block. -/
theorem proposalRead_fg_eq_atCut {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} (r : (epbsSystem ep V).Run) (v : V) (i s : Nat) :
    (proposalRead ep r i v (slotStart r (s + 1))).node.fg =
      (Reads.atCut r v i).node.fg := by
  let t := slotStart r (s + 1)
  let nd := r.2.stateBefore i v
  let P := (protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t)
  have hs : (Family.params P).slot t = s + 1 := Family.slot_slotStart P s
  have hts : t = (Family.params P).ts ((Family.params P).slot t) := by rw [hs]; rfl
  have hem := AC.tick_slotStart (eraseState P.node.ac)
    (eraseFrame (Goldilocks.Node.frame P.node)) P.key hts
  change (r.2.dutyStep v ⟨P, nd.seen⟩ (.tick t)).1.st.node.fg = nd.st.node.fg
  rw (config := {transparency := .default}) [r.2.dutyStep_msgs]
  by_cases hsel : r.2.ownKey v ∈ r.2.sel ((RunProto r).role (.tick t))
  · rw [ite_eq_left hsel]
    suffices h : (let U := (releaseAll (RunProto r) r.2.hash (r.2.ownKey v)
          ⟨(Family.act P (.tick t)).1, nd.seen⟩
          (r.2.signedMsgs v (.tick t) (Family.act P (.tick t)).2)).1.st
        U.node.fg = nd.st.node.fg ∧ U.atTick = true) from h.1
    refine releaseAll_invariant (P := RunProto r) (fun U : Family.Local ep (pubOf r.1) =>
      U.node.fg = nd.st.node.fg ∧ U.atTick = true) _ _ _ _ ?_ ?_
    · intro L o ds ho hL
      have ho' := releaseAll_subset (P := RunProto r) _ _ _ _ o ho
      rw (config := {transparency := .default}) [Model.Run.signedMsgs_eq] at ho'
      split at ho' <;> try contradiction
      obtain ⟨⟨m, parts⟩, hc, he⟩ := List.mem_filterMap.mp ho'
      dsimp only at he
      split at he <;> try contradiction
      cases he
      let x : Wire.Object (Fintype.card V) :=
        .mk (.signed (r.2.ownKey v) (Wire.signRole m)) m parts
      have hm : (∃ a, x.msg = .data (.ac a)) ∨ Wire.Forwarding x := by
        rcases List.mem_append.mp hc with hc | hc
        · left
          change (m, parts) ∈ P.outbox ++ _ at hc
          rcases List.mem_append.mp hc with hc | hc
          · exact (Family.outboxAC_iff _).mp (Family.outboxAC_atCut r v i) _ hc
          · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
            change (m, parts) ∈ List.map _ (AC.tick (Family.params P) (eraseState P.node.ac)
              (eraseFrame (Goldilocks.Node.frame P.node)) t P.key).2 at hc
            rw [hem] at hc
            cases hc
        · right
          obtain ⟨f, -, hf⟩ := List.mem_map.mp hc
          obtain ⟨tm, hf'⟩ := Family.forwardCandidate_msg f
          exact ⟨tm, hf'.imp ((congrArg Prod.fst hf).symm.trans) fun ⟨a, ha⟩ =>
            ⟨a, (congrArg Prod.fst hf).symm.trans ha⟩⟩
      have h := recordOwn_tick_fg L hL.2 x ds hm
      exact ⟨h.1.trans hL.1, h.2⟩
    · exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hsel]; rfl

/-- In a Healthy run after GST, the block relay row gives acceptance strictly
before the slot's first AC deadline. An honest recipient's restarts are at or before GST. -/
theorem proposal_accepted_before_deadline {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g z : Time} (hr : HealthyRun r g)
    (hnet : NetService r g z)
    {i k : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hLocal : AcceptAt r (r.2.key Q.proposer) i Q ∨ OwnBlockAt r (r.2.key Q.proposer) i Q)
    (hg : max g 0 ≤ slotStart r Q.slot)
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k) (hz : evtTime r k ≤ z)
    (ht : slotStart r Q.slot + r.1.ΔAC ≤ evtTime r k)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F Q) :
    ∃ a ≤ k, AcceptAt r y a Q ∧ evtTime r a < slotStart r Q.slot + r.1.ΔAC := by
  classical
  have hstart : evtTime r i = slotStart r Q.slot := by
    have he := hQ.1.1
    simp only [evtTime, Run.cutTime, he, Event.time, slotStart]
  have hhonest : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := by
    intro hf
    apply hQ.2
    exact r.2.point.faultyAt_mono (hstart ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le) hf
  have hdeadline (a : Nat) : deadline r y a (max (evtTime r i) g) r.1.ΔAC =
      slotStart r Q.slot + r.1.ΔAC := by
    rw [hstart, max_eq_left ((le_max_left g 0).trans hg)]
    unfold deadline
    cases hlast : lastRestart r y a with
    | none => rfl
    | some w =>
      unfold lastRestart at hlast
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hlast
      have hjr := (List.mem_filter.mp (List.mem_of_getLast? hj)).2
      obtain ⟨u, hu⟩ := Family.restart_event hr.1.1 (of_decide_eq_true hjr)
      have htime : evtTime r j = u := by simp only [evtTime, Run.cutTime, hu, Event.time]
      have huG := restart_event_le_gst_of_healthy hr.1.1 hr.2.2 (List.mem_of_getElem? hu)
      have hjt : evtTime r j ≤ slotStart r Q.slot := htime.symm ▸ (huG.trans hg)
      simp only [Option.elim_some, max_eq_left hjt]
  obtain ⟨a, hak, hA, hat⟩ := hnet.block _ i Q hhonest hLocal y k hy hc hz
    (by rw [hdeadline k]; exact ht) ha
  exact ⟨a, hak, hA, (hdeadline a) ▸ hat⟩

/-- No beacon in the actual frame of an emitted HEAD is from a later slot. The frame
blocks survive at the post-event cut, whose store contains no later-slot block. -/
theorem cast_frame_slot_le {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) :
    ∀ B ∈ q.frame.tree, B.slot ≤ h.slot := by
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hh
  obtain ⟨_, _, hs, hd, _⟩ := walkInput_of_head_cast r hv hq hh
  let sp := Family.params (Reads.atCut r y j)
  change h.slot = sp.slot q.time at hs
  change q.time ≤ sp.ts (sp.slot q.time) + sp.Δ at hd
  have hnext : q.time < 4 * r.1.ΔAC * (h.slot + 1 : Nat) := by
    rw [← hs] at hd
    change q.time ≤ 4 * r.1.ΔAC * (h.slot : Int) + r.1.ΔAC at hd
    have hΔ : (0 : Int) < r.1.ΔAC := r.1.ΔAC_pos
    push_cast
    rw [Int.mul_add, Int.mul_one]
    exact hd.trans_lt (Int.add_lt_add_left (by omega) _)
  have hj : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hjTime : r.2.cutTime (j + 1) = q.time := by simpa only [Run.cutTime, he] using ht
  have hb := Family.lockSlot_atCut r hv y hj h.slot fun k hk e' he' _ _ => by
    have hkTime : r.2.cutTime (k + 1) = e'.time := by simp only [Run.cutTime, he']
    have hle := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (k + 1) (j + 1) (by omega) hj
    change r.2.cutTime (k + 1) ≤ r.2.cutTime (j + 1) at hle
    rw [hkTime, hjTime] at hle
    exact hle.trans_lt hnext
  have hb' := (AC.lockSlot_iff.mp hb).1
  have hc := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y (j + 1))).2.1
  intro B hB
  obtain ⟨u, hu | hu⟩ := cast_frame_blocks r hv hq hh B hB
  · obtain ⟨D, hD, rfl⟩ := hc B u hu
    exact hb' D hD
  · obtain ⟨D, hD, hDB⟩ := hc (eraseBlock B) u hu
    exact (congrArg Goldilocks.Block.slot hDB) ▸ hb' D hD

/-- A signed proposal of the honest proposer's slot in an honest voter's view has the
same content as the proposal released at the duty, even if it is still pending. -/
theorem signedProposal_eq_of_view {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i j : Nat} {y : V} {Q B : Beacon (Fintype.card V)}
    {o : Wire.Object (Fintype.card V)} (hQ : Proposed ep r i Q) (hslot : B.slot = Q.slot)
    (hB : SignedProposal ep r o B) (hView : o ∈ r.2.ViewIdx y j)
    (hj : j ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime j))
    (hHonest : r.2.point.HonestAt (r.2.key Q.proposer) (r.2.cutTime j)) : B = Q := by
  obtain ⟨hit, c, hc, q, hcm, hca, hQb⟩ := hQ
  obtain ⟨b, hom, hoa, hBb⟩ := hB
  have hcr := hc
  rw [Run.releasesAt, hit] at hcr
  have hcSel := r.2.tick_selected _ _ _ hcr hca
  have hoSel := r.2.selected_of_observed hv ⟨y, j, hj, hy, hView⟩ (Obj.Contains.refl o) hoa
    (fun d hd => by cases hom.symm.trans hd)
  have hcard : (r.2.sel (.proposer Q.slot)).card ≤ 1 := by
    have hs := hv.selValid (.proposer Q.slot)
    change (r.2.sel (.proposer Q.slot)).card = min 1 (Fintype.card V) at hs
    omega
  have hkey := Finset.card_le_one.mp hcard B.proposer (hslot ▸ hoSel) Q.proposer hcSel
  rw [hkey, hslot] at hoa
  have hsign : r.2.signerOf o = some (r.2.key Q.proposer) := by
    cases o with
    | mk auth msg args => cases hoa; rfl
  obtain ⟨k, _, u, hk, ho⟩ := r.2.signed_seen_released hv hj hView hHonest hsign
  have heq := released_proposer_item_unique hv.nodup ⟨k, hk, ho⟩ ⟨i, Or.inl hit, hc⟩
    hom hcm hoa hca
  have hbq := Model.Msg.item.inj (hom.symm.trans ((congrArg Model.Obj.msg heq).trans hcm))
  rw [hBb, hQb, hbq, hkey]

/-- Admission of the honest proposal gives walk uniqueness, including against receipts
for proposals not yet admitted to the cast frame. -/
theorem uniqueProposal_of_castReceipts {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i j : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    {A : State (Fintype.card V)} {Φ : Frame (Fintype.card V)}
    (hj : j ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime j))
    (ht : r.2.cutTime j ≤ slotStart r Q.slot + r.1.ΔAC)
    (hReceipts : A.proposalReceipts ⊆ (Reads.atCut r y j).node.ac.proposalReceipts)
    (hMem : Q ∈ Φ.tree) :
    AC.uniqueProposal (Family.params (Reads.atCut r y j)) A Φ Q.slot Q := by
  refine ⟨hMem, rfl, fun root hr => ?_⟩
  obtain ⟨o, ho, B, hB, hs, hroot⟩ := proposalReceipt_source_atCut r y j (hReceipts hr)
  have hon : r.2.point.HonestAt (r.2.key Q.proposer) (r.2.cutTime j) :=
    fun hf => hQ.2 (r.2.point.faultyAt_mono ht hf)
  have heq := signedProposal_eq_of_view hv hQ.1 hs hB ho hj hy hon
  exact hroot.symm.trans (congrArg Goldilocks.Block.root heq)

/-- A ready current-slot walk tip is the emitted HEAD target, without retreat or
EMPTY presentation at the deadline. -/
theorem tryHead_target_of_ready_walk {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n}
    (_hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {Q : Beacon sp.n}
    (_hQ : Q ∈ Φ.tree) (_hs : Q.slot = sp.slot t)
    (hWalk : (AC.walk sp A Φ t false).2.1 = ⟨Q.root, .pending⟩)
    (hReady : ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload B A.holds (fun E => ∃ τ < sp.ts (sp.slot t) + sp.Δ,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    {e : AC.Em sp} (he : e ∈ (AC.tryHead sp A Φ t self).2)
    {h : HeadVote sp.n} (hh : e.msg = .head h) : h.target = ⟨Q.root, .pending⟩ := by
  classical
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  rw [hWalk, ite_eq_left hReady] at he
  split at he
  · cases he
  split at he
  · cases he
  rw [List.mem_singleton] at he
  subst he
  cases hh
  rfl

/-- A finite proposer walk cannot stop at a beacon whose bound child passes its
domain and score gates. The claim is about the final status, including a refined anchor. -/
theorem headWalk_tip_has_no_eligible_child {n : Nat} {Φ : Frame n} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {a : Node} {s : Nat}
    {V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {B : Beacon n} (hB : B ∈ Φ.tree) {i : Status}
    {fuel : Nat} (hf : {D ∈ Φ.tree | B.slot ≤ D.slot}.ncard ≤ fuel)
    {X C : Beacon n} (hX : X ∈ Φ.tree) (hC : C ∈ Φ.tree)
    (hTip : (headWalk Φ a s V P V dom held id fuel B i).root = X.root)
    (hBind : ChildBinds X C (headWalk Φ a s V P V dom held id fuel B i).status)
    (hDom : dom ⟨C.root, .pending⟩) :
    ¬ (X ∉ Φ.viableHeads ∨ C.slot = s ∨
      V.participants.card < 2 * V.score (Extends Φ ⟨C.root, .pending⟩) true) := by
  classical
  have hFin (b : Beacon n) : {D ∈ Φ.tree | b.slot ≤ D.slot}.Finite :=
    hTree.subset (fun _ h => h.1)
  induction fuel generalizing B i with
  | zero =>
    have hpos := (Set.ncard_pos (hFin B)).2 ⟨B, hB, le_rfl⟩
    omega
  | succ k ih =>
    let st := if i = .pending then chooseStatus Φ a s B V (P B) dom held id V else i
    let score (D : Beacon n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
    let ok (D : Beacon n) := D ∈ Φ.tree ∧ dom ⟨D.root, .pending⟩ ∧ ChildBinds B D st ∧
      (B ∉ Φ.viableHeads ∨ D.slot = s ∨ V.participants.card < 2 * score D)
    let Best := ∃ D, ok D ∧ ∀ E, ok E → score E < score D ∨
      (score E = score D ∧ D.root ≤ E.root)
    let tip := if h : Best then headWalk Φ a s V P V dom held id k h.choose .pending
      else (⟨B.root, st⟩ : Node)
    change tip.root = X.root at hTip
    change ChildBinds X C tip.status at hBind
    by_cases h : Best
    · have hD := h.choose_spec.1
      have hlt : {D ∈ Φ.tree | h.choose.slot ≤ D.slot}.ncard <
          {D ∈ Φ.tree | B.slot ≤ D.slot}.ncard := by
        apply Set.ncard_lt_ncard _ (hFin B)
        refine lt_of_le_not_ge (fun _ h' => ⟨h'.1, hD.2.2.1.2.1.le.trans h'.2⟩) ?_
        exact fun hsub => hD.2.2.1.2.1.not_ge (hsub ⟨hB, le_rfl⟩).2
      simp only [tip, dite_eq_left h] at hTip hBind
      exact ih hD.1 (by omega) hTip hBind
    · simp only [tip, dite_eq_right h] at hTip hBind
      obtain rfl : B = X := hRoot hB hX hTip
      intro hGate
      let S := hTree.toFinset.filter ok
      have hS (D : Beacon n) : D ∈ S ↔ ok D := by
        simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨And.right, fun hD => ⟨hD.1, hD⟩⟩
      obtain ⟨D, hD, hMax⟩ := Finset.exists_max_image S score
        ⟨C, (hS C).mpr ⟨hC, hDom, hBind, hGate⟩⟩
      let T := S.filter fun E => score E = score D
      obtain ⟨E, hE, hMin⟩ := Finset.exists_min_image T Goldilocks.Block.root
        ⟨D, Finset.mem_filter.mpr ⟨hD, rfl⟩⟩
      obtain ⟨hES, hEq⟩ := Finset.mem_filter.mp hE
      refine h ⟨E, (hS E).mp hES, fun F hF => ?_⟩
      rcases (hMax F ((hS F).mpr hF)).lt_or_eq with hLt | hTie
      · exact Or.inl (hLt.trans_eq hEq.symm)
      · exact Or.inr ⟨hTie.trans hEq.symm, hMin F (Finset.mem_filter.mpr ⟨(hS F).mpr hF, hTie⟩)⟩

/-- An eligible older child cannot be reflected into the domain of a proposer that
stopped at its binding parent, with unchanged previous-slot scores and a reflected waiver. -/
theorem old_child_gate_false_of_proposer_tip {sp : Goldilocks.AC.ACParams}
    {p : Tally sp.n} {P : State sp.n} (hP : WalkInput sp p true P)
    (hTree : p.frame.tree.Finite) (hRoot : Set.InjOn Goldilocks.Block.root p.frame.tree)
    (hF : p.frame.F ∈ p.frame.tree) {a d} (hd : p.walkDomain = some (a, d))
    {B C : Beacon sp.n} (hB : B ∈ p.frame.tree) (hC : C ∈ p.frame.tree)
    (hTip : (AC.walk sp P p.frame p.time true).2.1.root = B.root)
    (hBind : ChildBinds B C (AC.walk sp P p.frame p.time true).2.1.status)
    (hDom : d ⟨C.root, .pending⟩) {Ψ : Frame sp.n} {s : Nat} {V : Declaration sp.n Node}
    (hBv : B ∈ p.frame.viableHeads → B ∈ Ψ.viableHeads) (hCs : C.slot < s)
    (hCount : V.participants.card = p.heads.participants.card)
    (hScore : V.score (Extends Ψ ⟨C.root, .pending⟩) true =
      p.heads.score (Extends p.frame ⟨C.root, .pending⟩) true) :
    ¬ (B ∉ Ψ.viableHeads ∨ C.slot = s ∨
      V.participants.card < 2 * V.score (Extends Ψ ⟨C.root, .pending⟩) true) := by
  classical
  unfold WalkInput at hP
  have hT := (List.cons.inj hP).1
  have hD := congrArg Tally.walkDomain hT
  have hHeads := congrArg Tally.heads hT
  unfold AC.walk at hTip hBind
  dsimp only at hTip hBind
  change some _ = p.walkDomain at hD
  rw [hd] at hD
  obtain ⟨ha, hdom⟩ := Prod.mk.inj (Option.some.inj hD)
  beta_reduce at hdom
  rw [ha] at hdom
  change AC.views sp P p.frame p.time true = p.heads at hHeads
  rw [ha, hdom, hHeads] at hTip hBind
  simp only [Bool.false_eq_true, ite_false] at hTip hBind
  have ⟨hStart, _⟩ := AC.beacon_spec (sp := sp) (Φ := p.frame) (h := AC.anchor_root (A :=
    AC.unlock sp P p.frame p.time (AC.views sp P p.frame p.time true)) (t := p.time) hF)
  have hStart' : AC.beacon sp p.frame a ∈ p.frame.tree := ha ▸ hStart
  have hf : {D ∈ p.frame.tree | (AC.beacon sp p.frame a).slot ≤ D.slot}.ncard ≤
      p.frame.tree.ncard := Set.ncard_le_ncard Set.inter_subset_left hTree
  have hStop := headWalk_tip_has_no_eligible_child hTree hRoot hStart' hf hB hC hTip hBind hDom
  rintro (hn | hs | hMajority)
  · exact hStop (Or.inl (hn ∘ hBv))
  · exact hCs.ne hs
  · exact hStop (Or.inr (Or.inr (hCount ▸ hScore ▸ hMajority)))

/-- At the final descent, current-slot admission gives the proposal its gate;
older siblings cannot tie or outrank it because none passes the gate. -/
theorem proposal_child_best_of_old_ineligible {n : Nat} {Φ : Frame n} {s : Nat}
    {Q B : Beacon n} {st : Status} {d : Node → Prop} {V : Declaration n Node}
    (hs : Q.slot = s) (hSlots : ∀ C ∈ Φ.tree, C.slot ≤ s)
    (hUnique : ∀ C ∈ Φ.tree, C.slot = s → C = Q)
    (hDomain : d ⟨Q.root, .pending⟩)
    (hOld : ∀ C ∈ Φ.tree, C.slot < s → ChildBinds B C st → d ⟨C.root, .pending⟩ →
      ¬ (B ∉ Φ.viableHeads ∨ C.slot = s ∨
        V.participants.card < 2 * V.score (Extends Φ ⟨C.root, .pending⟩) true)) :
    let score (C : Beacon n) := V.score (Extends Φ ⟨C.root, .pending⟩) true
    let gate (C : Beacon n) := B ∉ Φ.viableHeads ∨ C.slot = s ∨ V.participants.card < 2 * score C
    (d ⟨Q.root, .pending⟩ ∧ gate Q) ∧
      ∀ C ∈ Φ.tree, ChildBinds B C st → d ⟨C.root, .pending⟩ → gate C →
        score C < score Q ∨ (score C = score Q ∧ Q.root ≤ C.root) := by
  refine ⟨⟨hDomain, Or.inr (Or.inl hs)⟩, ?_⟩
  intro C hC hBind hDom hGate
  rcases (hSlots C hC).lt_or_eq with hLt | hEq
  · exact (hOld C hC hLt hBind hDom hGate).elim
  · obtain rfl := hUnique C hC hEq
    exact Or.inr ⟨rfl, le_rfl⟩

/-- Carried ballots give the reverse held inclusion. A frozen ballot missing from
the proposer can only add to an already equivocal seat, where support is immaterial. -/
theorem headSeatsAgree_of_carried {n : Nat} {d e : Declaration n Node}
    (hBack : d.held ⊆ e.held)
    (hHeld : ∀ v ∈ e.held, v ∈ d.held ∨
      1 < (d.held.filter fun w => w.signer = v.signer).card) :
    d.participants = e.participants ∧ ∀ k ∈ d.participants,
      let dv := d.held.filter fun v => v.signer = k
      let ev := e.held.filter fun v => v.signer = k
      (1 < dv.card ↔ 1 < ev.card) ∧ (dv.card ≤ 1 → dv = ev) := by
  classical
  constructor
  · unfold Declaration.participants
    apply Finset.Subset.antisymm (Finset.image_subset_image hBack)
    intro k hk
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    rcases hHeld v hv with hd | heq
    · exact Finset.mem_image_of_mem Ballot.signer hd
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.zero_lt_one.trans heq)
      obtain ⟨hd, hs⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_image.mpr ⟨w, hd, hs⟩
  · intro k _
    dsimp only
    have hsub : (d.held.filter fun v => v.signer = k) ⊆ e.held.filter (fun v => v.signer = k) := by
      intro v hv
      obtain ⟨hd, hs⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hBack hd, hs⟩
    have rev (hle : (d.held.filter fun v => v.signer = k).card ≤ 1) :
        (e.held.filter fun v => v.signer = k) ⊆ d.held.filter (fun v => v.signer = k) := by
      intro v hv
      obtain ⟨he, hs⟩ := Finset.mem_filter.mp hv
      rcases hHeld v he with hd | heq
      · exact Finset.mem_filter.mpr ⟨hd, hs⟩
      · exact (Nat.not_lt_of_ge hle (hs ▸ heq)).elim
    refine ⟨⟨fun h => h.trans_le (Finset.card_le_card hsub), fun h => ?_⟩, fun hle => ?_⟩
    · by_contra! hle
      exact (Nat.not_lt_of_ge (Finset.card_le_card (rev hle) |>.trans hle)) h
    · exact Finset.Subset.antisymm hsub (rev hle)

/-- Admission determines the participants and equivocation flags globally. Support
transport only needs to resolve votes that count at the node being scored. -/
theorem headMerge_restricted {n s : Nat} {frozen declared : Declaration n Node}
    {verified resolved : HeadVote n → Prop}
    (hBack : ∀ v ∈ declared.held, v.slot = s ∧ verified v)
    (hHeld : ∀ v ∈ frozen.held, v ∈ declared.held ∨
      1 < (declared.held.filter fun w => w.signer = v.signer).card) :
    let e := frozen.merge s [declared] verified resolved
    declared.participants = e.participants ∧
      ∀ k ∈ declared.participants,
        let dv := declared.held.filter fun v => v.signer = k
        let ev := e.held.filter fun v => v.signer = k
        (1 < dv.card ↔ 1 < ev.card) ∧ (dv.card ≤ 1 →
          ∀ (P Q : Node → Prop),
            (∀ v ∈ declared.support, P v.target → resolved v ∧ Q v.target) →
            (∀ v ∈ frozen.support, v ∈ declared.held → Q v.target → v ∈ declared.support) →
            (∀ v ∈ declared.support, Q v.target → P v.target) →
            ∀ v, (v ∈ dv ∧ v ∈ declared.support ∧ P v.target) ↔
              (v ∈ ev ∧ v ∈ e.support ∧ Q v.target)) := by
  classical
  let e := frozen.merge s [declared] verified resolved
  have hm := views_merge_declared frozen declared s verified resolved
  have hSeats := headSeatsAgree_of_carried (d := declared) (e := e)
    (fun v hv => (hm.1 v).mpr (Or.inr ⟨hv, hBack v hv⟩))
    (fun v hv => ((hm.1 v).mp hv).elim (hHeld v) (fun h => Or.inl h.1))
  refine ⟨hSeats.1, fun k hk => ?_⟩
  obtain ⟨hEquiv, hSingle⟩ := hSeats.2 k hk
  refine ⟨hEquiv, fun hle P Q hForward hFrozen hReverse v => ?_⟩
  rw [← hSingle hle]
  constructor
  · rintro ⟨hv, hs, hP⟩
    have hvh := (Finset.mem_filter.mp hv).1
    obtain ⟨hr, hQ⟩ := hForward v hs hP
    exact ⟨hv, (hm.2 v).mpr (Or.inr ⟨⟨hvh, hBack v hvh⟩, hs, hr⟩), hQ⟩
  · rintro ⟨hv, hs, hQ⟩
    have hs' := ((hm.2 v).mp hs).elim
      (fun hf => hFrozen v hf (Finset.mem_filter.mp hv).1 hQ) (fun hd => hd.2.1)
    exact ⟨hv, hs', hReverse v hs' hQ⟩

/-- Repeated receipts of the same screened proposal do not change the merge recorded
by the actual HEAD walk. -/
theorem cast_heads_eq_merge {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) {s : Nat} (hs : sp.slot q.time = s + 1)
    {Q : Beacon sp.n} (hQ : AC.uniqueProposal sp A q.frame (s + 1) Q)
    (hBlock : Q ∈ A.blocks.map Prod.fst)
    (hUnique : ∀ C ∈ q.frame.tree, C.slot = s + 1 → C = Q)
    {decl : Declaration sp.n Node} (hDecl : A.declarations Q.root = decl) :
    let F := Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1))
    q.heads = (A.headView q.frame s F).merge s [decl] A.heads.counts
      (fun v => A.headStamp q.frame v < ⊤) := by
  dsimp only
  classical
  let screen (C : Beacon sp.n) : Bool := decide (AC.uniqueProposal sp A q.frame (s + 1) C)
  let xs := (A.blocks.map Prod.fst).filter screen
  let resolved (v : HeadVote sp.n) := A.headStamp q.frame v < ⊤
  have hAll (C) (hC : C ∈ xs) : A.declarations C.root = decl := by
    have hc := of_decide_eq_true (List.mem_filter.mp hC).2
    obtain rfl := hUnique C hc.1 hc.2.1
    exact hDecl
  have hNonempty : Q ∈ xs := List.mem_filter.mpr ⟨hBlock, decide_eq_true hQ⟩
  have merge_eq (base : Declaration sp.n Node) : ∀ ys : List (Beacon sp.n),
      (∀ C ∈ ys, A.declarations C.root = decl) → ys ≠ [] →
      base.merge s (ys.map fun C => A.declarations C.root) A.heads.counts resolved =
        base.merge s [decl] A.heads.counts resolved := by
    intro ys
    induction ys generalizing base with
    | nil => simp
    | cons C ys ih =>
      intro hall _
      rw [List.map_cons, hall C List.mem_cons_self]
      by_cases h : ys = []
      · simp only [h, List.map_nil]
      change (base.merge s [decl] A.heads.counts resolved).merge s
        (ys.map fun C => A.declarations C.root) A.heads.counts resolved = _
      rw [ih _ (fun D hD => hall D (List.mem_cons_of_mem _ hD)) h]
      simp only [Declaration.merge, List.foldl_cons, List.foldl_nil, Finset.union_assoc,
        Finset.union_idempotent]
  unfold WalkInput at hA
  have hHeads : AC.views sp A q.frame q.time false = q.heads :=
    congrArg Tally.heads (List.cons.inj hA).1
  rw [← hHeads]
  let frozen := A.headView q.frame s (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1)))
  have hm := merge_eq frozen xs hAll (List.ne_nil_of_mem hNonempty)
  simp only [AC.views, hs, Nat.succ_ne_zero, ite_false, dite_false, Bool.false_eq_true,
    Nat.add_sub_cancel]
  exact hm

/-- Admission's slot and support filters leave the recorded proposer view unchanged. -/
theorem proposer_heads_admission_eq {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {P : State sp.n} (hP : WalkInput sp q true P) {s : Nat} (hs : sp.slot q.time = s + 1) :
    let held := q.heads.held.filter fun v => v.slot + 1 = s + 1
    (⟨held, q.heads.support ∩ held⟩ : Declaration sp.n Node) = q.heads := by
  classical
  unfold WalkInput at hP
  have hHeads : AC.views sp P q.frame q.time true = q.heads :=
    congrArg Tally.heads (List.cons.inj hP).1
  have hRead : q.heads = P.headView q.frame s ⊤ := by
    rw [← hHeads]
    simp only [AC.views, hs, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel, dite_true, ite_true]
  rw [hRead]
  have hSlot (v) (hv : v ∈ (P.headView q.frame s ⊤).held) : v.slot = s := by
    simp only [State.headView, Pool.read, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hv
    obtain ⟨⟨b, u⟩, ⟨_, hb, _⟩, rfl⟩ := hv
    exact hb
  have hFilter : ((P.headView q.frame s ⊤).held.filter fun v => v.slot + 1 = s + 1) =
      (P.headView q.frame s ⊤).held := Finset.filter_eq_self.mpr fun v hv => by rw [hSlot v hv]
  dsimp only
  rw [hFilter]
  have hSub : (P.headView q.frame s ⊤).support ⊆ (P.headView q.frame s ⊤).held :=
    Finset.filter_subset _ _
  rw [Finset.inter_eq_left.mpr hSub]

/-- Identify the merge and frozen HEAD admission on a fixed recorded cast input. -/
theorem cast_heads_carrier_of_honestProposal {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {s i j : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hs : Q.slot = s + 1) {p q : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i) (hpk : p.kind = .proposer)
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hhs : h.slot = Q.slot) (hy : r.2.point.HonestAt y q.time) (hMem : Q ∈ q.frame.tree)
    (hSync : AdmissionSync ep r s State.heads p.heads)
    {A : State (Fintype.card V)} (hCast : CastState r y j q h A) :
    let sp := Family.params (Reads.atCut r y j)
    let frozen := A.headView q.frame s (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1)))
    A.declarations Q.root = p.heads ∧ Q.acPayload.heads = p.heads ∧
      q.heads = frozen.merge s [p.heads] A.heads.counts (fun v => A.headStamp q.frame v < ⊤) ∧
      (∀ v ∈ p.heads.held, v.slot = s) ∧ p.heads.support ⊆ p.heads.held ∧
      ∀ v ∈ frozen.held, v ∈ p.heads.held ∨
        1 < (p.heads.held.filter fun w => w.signer = v.signer).card := by
  obtain ⟨_, -, hslot, hd, -, hRoot, hA, hUpper, -, hBlocks, -, -, hRec, -, -, hDecl⟩ :=
    castState_iff.mp hCast
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hh
  have hj : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j + 1) = q.time := by simpa only [Run.cutTime, he] using ht
  have hDeadline : q.time ≤ slotStart r Q.slot + r.1.ΔAC := by rw [← hslot, hhs] at hd; exact hd
  have hHon : r.2.point.HonestAt (r.2.key Q.proposer) q.time :=
    fun hf => hQ.2 (r.2.point.faultyAt_mono hDeadline hf)
  have hUnique D (hD : D ∈ q.frame.tree) (hDs : D.slot = s + 1) : D = Q := by
    have heq := slot_succ_tree_unique r hv hs hQ.1 hq hh hHon D hD hDs
    have hr : (eraseBlock D).root = Q.root := congrArg Goldilocks.Block.root heq
    exact hRoot hD hMem hr
  have hScreen := uniqueProposal_of_castReceipts hv hQ hj (hcut.symm ▸ hy)
    (hcut.trans_le hDeadline) hRec hMem
  obtain ⟨_, _, _, hHeads⟩ := proposed_carrier_views r hQ.1 (by omega) hp hpk
  obtain ⟨_, _, hpTime, _, _, _⟩ := proposed_read_walk r hs hQ.1 hp hpk
  have hpSlot : (Family.params (Reads.atCut r (r.2.key Q.proposer) i)).slot p.time = s + 1 :=
    hpTime ▸ slot_at_start r _ (s + 1)
  have hCarrier : A.declarations Q.root = p.heads := by
    rw [hDecl Q hMem, declOf_eq, hs, hHeads]
    exact proposer_heads_admission_eq (proposed_read_walkInput r hs hQ.1 hp hpk) hpSlot
  have hFiltered := proposer_heads_admission_eq (proposed_read_walkInput r hs hQ.1 hp hpk) hpSlot
  have hBatch v (hv : v ∈ p.heads.held) : v.slot = s := by
    rw [← congrArg Declaration.held hFiltered] at hv
    exact Nat.add_right_cancel (Finset.mem_filter.mp hv).2
  have hSupportHeld : p.heads.support ⊆ p.heads.held := by
    intro v hv
    rw [← congrArg Declaration.support hFiltered] at hv
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).1
  obtain ⟨u, hu⟩ := hBlocks Q hMem
  let sp := Family.params (Reads.atCut r y j)
  let frozen := A.headView q.frame s (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s+1)))
  have hFreeze : Goldilocks.AC.freeze sp (s + 1) = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    unfold Goldilocks.AC.freeze Goldilocks.AC.ACParams.ts
    rw [show ((s + 1 : Nat) : Int) - 1 = s by omega]
    rfl
  obtain ⟨-, htv, hStart, -⟩ := head_cast_sends hv hq hh
  rw [htv, hhs, hs, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hStart
  have hHeld : ∀ v ∈ frozen.held, v ∈ p.heads.held ∨
      1 < (p.heads.held.filter fun w => w.signer = v.signer).card := by
    intro v hv'
    change v ∈ (A.headView q.frame s
      (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1)))).held at hv'
    rw [hFreeze] at hv'
    have hΔ := r.1.ΔAC_pos
    refine admissionSync_frozen hSync hj (fun _ _ hmem => hUpper hmem) ?_ _ hv'
    intro u hu hf
    have hGap : 3 * r.1.ΔAC ≤ 4 * r.1.ΔAC :=
      Int.mul_le_mul_of_nonneg_right (by decide) hΔ.le
    have hle : u ≤ q.time := hu.le.trans ((Int.add_le_add_left hGap _).trans hStart)
    exact hy (r.2.point.faultyAt_mono hle hf)
  rw [hs] at hScreen
  exact ⟨hCarrier, hHeads, cast_heads_eq_merge hA (hslot.symm.trans (hhs.trans hs)) hScreen
    (List.mem_map.mpr ⟨(Q,u), hu, rfl⟩) hUnique hCarrier, hBatch, hSupportHeld, hHeld⟩

/-- Unlike FULL and EMPTY, a PENDING competitor on a viable branch needs no
payload or binding witness to enter the unrestricted proposer domain. -/
theorem proposer_pending_domain_of_viableTree {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {P : State sp.n} (hP : WalkInput sp q true P) {a d} (hd : q.walkDomain = some (a, d))
    {C : Beacon sp.n} (hC : C ∈ q.frame.viableTree q.frame.tree) : d ⟨C.root, .pending⟩ := by
  unfold WalkInput at hP
  have hD := congrArg Tally.walkDomain (List.cons.inj hP).1
  change some _ = q.walkDomain at hD
  rw [hd] at hD
  obtain ⟨_, hdom⟩ := Prod.mk.inj (Option.some.inj hD)
  rw [← hdom]
  refine ⟨Or.inl ⟨?_, by simp⟩, by simp⟩
  simp only [true_or, ite_true]
  exact ⟨C, hC, rfl, Or.inl rfl⟩

/-- A rival child of a split cannot use the proposal on the chosen child's line as its
viability witness. With no other present-slot block, its witness is earlier. -/
theorem rival_witness_earlier {n s : Nat} {Φ : Frame n}
    (hΦ : Goldilocks.Coherent Φ.tree) {B C D Q W : Beacon n}
    (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree) (hD : D ∈ Φ.tree) (hW : W ∈ Φ.tree)
    (hDC : D ≠ C) (hBC : C.parent = some B.root) (hBD : D.parent = some B.root)
    (hCQ : Φ.Anc C Q) (hDW : Φ.Anc D W)
    (hSlots : ∀ X ∈ Φ.tree, X.slot ≤ s) (hUnique : ∀ X ∈ Φ.tree, X.slot = s → X = Q) :
    W.slot < s := by
  refine lt_of_le_of_ne (hSlots W hW) ?_
  intro hWs
  obtain rfl := hUnique W hW hWs
  have noDesc {X Y : Beacon n} (hXt : X ∈ Φ.tree) (hXY : X ≠ Y)
      (hX : X.parent = some B.root) (hYp : Y.parent = some B.root) (hXYa : Φ.Anc X Y) : False := by
    rcases hXYa.cases_tail with he | ⟨Z, hXZ, hZY⟩
    · exact hXY he.symm
    · obtain rfl := hΦ.1 hZY.1 hB (Option.some.inj (hZY.2.2.symm.trans hYp))
      have hXL := (Goldilocks.Anc.slot_le hΦ hXZ).1
      exact (not_lt_of_ge hXL) (hΦ.2 Z hB X hXt hX)
  rcases hDW.total hΦ hCQ with h | h
  · exact noDesc hD hDC hBD hBC h
  · exact noDesc hC hDC.symm hBC hBD h

/-- A binding edge between the start and tip of a proposer walk won the
proposer's comparison at its parent. The start may already be resolved. -/
theorem headWalk_edge_best {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {a : Node} {s : Nat}
    {V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {B C : Beacon n} {st : Status}
    (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree) (hBind : ChildBinds B C st)
    {fuel : Nat} {X : Beacon n} {i : Status} (hX : X ∈ Φ.tree)
    (hPrefix : Extends Φ ⟨X.root, i⟩ ⟨B.root, st⟩)
    (hTip : Extends Φ ⟨C.root, .pending⟩ (headWalk Φ a s V P V dom held id fuel X i)) :
    let score (D : Beacon n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
    let gate (D : Beacon n) := B ∉ Φ.viableHeads ∨ D.slot = s ∨ V.participants.card < 2 * score D
    (⟨X.root, i⟩ ≠ (⟨B.root, st⟩ : Node) → chooseStatus Φ a s B V (P B) dom held id V = st) ∧
    (dom ⟨C.root, .pending⟩ ∧ gate C) ∧
      ∀ D ∈ Φ.tree, ChildBinds B D st → dom ⟨D.root, .pending⟩ → gate D →
        score D < score C ∨ (score D = score C ∧ C.root ≤ D.root) := by
  classical
  let score (D : Beacon n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
  have hBC : Extends Φ ⟨B.root, st⟩ ⟨C.root, .pending⟩ :=
    .single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hBind⟩⟩
  have resolved {D : Beacon n} {u : Status} (hb : ChildBinds B D u) : u ≠ .pending := by
    rintro rfl
    exact hb.2.2
  have noStop {X : Beacon n} {i j : Status} (hX : X ∈ Φ.tree)
      (hp : Extends Φ ⟨X.root, i⟩ ⟨B.root, st⟩)
      (ht : Extends Φ ⟨C.root, .pending⟩ ⟨X.root, j⟩) : False := by
    obtain ⟨Y, hY, hYr, hCY⟩ := slot_le_of_extends hRoot ht hC rfl
    obtain ⟨Z, hZ, hZr, hXZ⟩ := slot_le_of_extends hRoot hp hX rfl
    exact hBind.2.1.not_ge ((hRoot hY hX hYr ▸ hCY).trans (hRoot hZ hB hZr ▸ hXZ))
  induction fuel generalizing X i with
  | zero =>
    rw [headWalk] at hTip
    exact (noStop hX hPrefix hTip).elim
  | succ k ih =>
    let status := if i = .pending then chooseStatus Φ a s X V (P X) dom held id V else i
    let ok (D : Beacon n) := D ∈ Φ.tree ∧ dom ⟨D.root, .pending⟩ ∧ ChildBinds X D status ∧
      (X ∉ Φ.viableHeads ∨ D.slot = s ∨ V.participants.card < 2 * score D)
    change Extends Φ ⟨C.root, .pending⟩ (if h : ∃ D, ok D ∧ ∀ E, ok E →
      score E < score D ∨ (score E = score D ∧ D.root ≤ E.root) then
        headWalk Φ a s V P V dom held id k h.choose .pending else ⟨X.root, status⟩) at hTip
    split at hTip
    · rename_i h
      have hD := h.choose_spec.1
      have hDt := headWalk_extends a s V V P dom held k h.choose .pending hD.1
      have hXD : Extends Φ ⟨X.root, status⟩ ⟨h.choose.root, .pending⟩ :=
        .single ⟨X, hX, rfl, Or.inr ⟨rfl, h.choose, hD.1, rfl, hD.2.2.1⟩⟩
      by_cases hEq : X = B
      · subst X
        have hDC := child_unique hRoot hB hD.1 hC hD.2.2.1 hBind hDt hTip
        have hSt := split_exclusive hRoot hB (resolved hD.2.2.1) (hXD.trans hDt)
          (hBC.trans hTip) (resolved hBind)
        refine ⟨fun hne => ?_, hDC ▸ ⟨hD.2.1, hD.2.2.2⟩, fun E hE hEB hEd hEg => ?_⟩
        · by_cases hi : i = .pending
          · simpa only [status, hi, ↓reduceIte] using hSt
          · exact (hne (congrArg (Node.mk B.root) ((ite_eq_right hi).symm.trans hSt))).elim
        rw [← hDC]
        exact h.choose_spec.2 E ⟨hE, hEd, hSt.symm ▸ hEB, hEg⟩
      · have hne : B.root ≠ X.root := fun h => hEq (hRoot hX hB h.symm)
        obtain ⟨j, E, hE, hXE, _, hEB⟩ := extends_child hRoot hX hPrefix hne
        have hED := child_unique hRoot hX hE hD.1 hXE hD.2.2.1 (hEB.trans (hBC.trans hTip)) hDt
        obtain ⟨hst, hbest⟩ := ih hD.1 (hED ▸ hEB) hTip
        exact ⟨fun _ => hst (fun he => resolved hBind ((congrArg Node.status he).symm)), hbest⟩
    · exact (noStop hX hPrefix hTip).elim

/-- Read the winning edge from the proposer call attached to the logged tally. -/
theorem proposer_edge_best {sp : Goldilocks.AC.ACParams} {p : Tally sp.n}
    {P : State sp.n} (hP : WalkInput sp p true P) {a d} (hd : p.walkDomain = some (a, d))
    (hRoot : Set.InjOn Goldilocks.Block.root p.frame.tree) (hF : p.frame.F ∈ p.frame.tree)
    {B C : Beacon sp.n} {st : Status} (hB : B ∈ p.frame.tree) (hC : C ∈ p.frame.tree)
    (hBind : ChildBinds B C st) (hPrefix : Extends p.frame a ⟨B.root, st⟩)
    (hTip : Extends p.frame ⟨C.root, .pending⟩ (AC.walk sp P p.frame p.time true).2.1) :
    let score (D : Beacon sp.n) := p.heads.score (Extends p.frame ⟨D.root, .pending⟩) true
    let gate (D : Beacon sp.n) := B ∉ p.frame.viableHeads ∨ D.slot = sp.slot p.time ∨
      p.heads.participants.card < 2 * score D
    (a ≠ ⟨B.root, st⟩ → chooseStatus p.frame a (sp.slot p.time) B p.heads
      (AC.splitCount sp P p.frame (sp.slot p.time) true B) d P.holds id = st) ∧
    (d ⟨C.root, .pending⟩ ∧ gate C) ∧
      ∀ D ∈ p.frame.tree, ChildBinds B D st → d ⟨D.root, .pending⟩ → gate D →
        score D < score C ∨ (score D = score C ∧ C.root ≤ D.root) := by
  classical
  unfold WalkInput at hP
  have hT := (List.cons.inj hP).1
  have hD := congrArg Tally.walkDomain hT
  have hHeads := congrArg Tally.heads hT
  unfold AC.walk at hTip
  dsimp only at hTip
  change some _ = p.walkDomain at hD
  rw [hd] at hD
  obtain ⟨ha, hdom⟩ := Prod.mk.inj (Option.some.inj hD)
  beta_reduce at hdom
  rw [ha] at hdom
  change AC.views sp P p.frame p.time true = p.heads at hHeads
  rw [ha, hdom, hHeads] at hTip
  simp only [Bool.false_eq_true, ite_false] at hTip
  have ⟨hStart, hr⟩ := AC.beacon_spec (sp := sp) (Φ := p.frame) (h := AC.anchor_root (A :=
    AC.unlock sp P p.frame p.time (AC.views sp P p.frame p.time true)) (t := p.time) hF)
  simp only [Bool.false_eq_true, ite_false] at ha
  rw [ha] at hStart hr
  have he : (⟨(AC.beacon sp p.frame a).root, a.status⟩ : Node) = a := by rw [hr]
  have hStartPath : Extends p.frame ⟨(AC.beacon sp p.frame a).root, a.status⟩ ⟨B.root, st⟩ := by
    rwa [he]
  have hEdge := headWalk_edge_best hRoot hB hC hBind hStart hStartPath hTip
  exact ⟨fun hn => hEdge.1 (fun h => hn (he.symm.trans h)), hEdge.2⟩

theorem child_binding_unique {n : Nat} {B Q : Beacon n} {u v : Status}
    (hu : ChildBinds B Q u) (hv : ChildBinds B Q v) : u = v := by
  have hU := hu.2.2
  have hV := hv.2.2
  clear hu hv
  cases u <;> cases v <;> simp_all

/-- A resolved status cannot receive singleton HEAD support at its own slot. -/
theorem proposer_fresh_support_off_split {sp : Goldilocks.AC.ACParams} {P : State sp.n}
    {p : Tally sp.n} (hP : WalkInput sp p true P) {k : Nat} (ht : sp.slot p.time = k + 1)
    (hFin : p.frame.tree.Finite) (hRoot : Set.InjOn Goldilocks.Block.root p.frame.tree)
    {B : Beacon sp.n} (hB : B ∈ p.frame.tree) (hs : B.slot = k) {s : Status}
    (hne : s ≠ .pending) {v : HeadVote sp.n} (hv : v ∈ p.heads.support) :
    ¬ Extends p.frame ⟨B.root, s⟩ v.target := by
  classical
  obtain ⟨D, hD, hDr, hDs⟩ := tally_proposer_support sp P hP ht v hv
  have hViews : AC.views sp P p.frame p.time true = p.heads :=
    congrArg Tally.heads (List.cons.inj hP).1
  rw [← hViews] at hv
  have hv : v ∈ (P.headView p.frame k ⊤).support := by simpa [AC.views, ht] using hv
  obtain ⟨hheld, hstamp⟩ := Finset.mem_filter.mp hv
  have vs : v.slot = k := by
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hheld
    obtain ⟨⟨w, t⟩, ⟨_, hw, _⟩, rfl⟩ := hheld
    exact hw
  intro hpath
  obtain ⟨E, hE, hEr, hBE⟩ := slot_le_of_extends hRoot hpath hB rfl
  obtain rfl := hRoot hE hD (hEr.trans hDr.symm)
  have heq : E.slot = k := le_antisymm hDs (hs ▸ hBE)
  have hr := root_eq_of_extends_slot hRoot hB hpath hE hEr (hs.symm ▸ hDs)
  unfold State.headStamp at hstamp
  split at hstamp
  · rename_i hshape
    obtain ⟨X, hX, hXr, _, hXp⟩ := hshape
    obtain rfl := hRoot hX hE (hXr.trans hEr.symm)
    have hvEq : v.target = ⟨B.root, .pending⟩ :=
      (Node.mk.injEq ..).mpr ⟨hr, hXp (heq.trans vs.symm)⟩
    have hback := split_extends hB .pending s (fun h => (h rfl).elim)
    exact hne (congrArg Node.status (extends_antisymm hFin hRoot (hvEq ▸ hpath) hback))
  · exact (not_top_lt hstamp).elim

/-- The score gate for a viable older FULL rival against a viable EMPTY binding: with both
children viable, `olderStatus` takes FULL only on a strict majority with `e ≤ f`. -/
def OlderFullWins {n : Nat} (Φ : Frame n) (J : Declaration n Node) (B : Beacon n) : Prop :=
  let f := J.score (Extends Φ ⟨B.root, .full⟩) true
  let e := J.score (Extends Φ ⟨B.root, .empty⟩) true
  J.participants.card < 2 * f ∧ e ≤ f
theorem olderFullWins_iff {n : Nat} {Φ : Frame n} {J : Declaration n Node} {B : Beacon n} :
    OlderFullWins Φ J B ↔
      J.participants.card < 2 * J.score (Extends Φ ⟨B.root, .full⟩) true ∧
      J.score (Extends Φ ⟨B.root, .empty⟩) true ≤ J.score (Extends Φ ⟨B.root, .full⟩) true :=
  Iff.rfl

/-- Shrinking the rival's domain preserves the chosen split when the chosen
status stays eligible and the fresh PTC comparison moves toward that status. -/
theorem split_replay {n k : Nat} {Φ Ψ : Frame n} {B : Beacon n}
    {a b : Node} {H J : Declaration n Node} {p q : PtcCount n} {dp dq : Node → Prop}
    {P A : State n} {st : Status} (hs : B.slot ≤ k) (hne : st ≠ .pending)
    (hChosen : chooseStatus Φ a (k + 1) B H p dp P.holds id = st)
    (hDomain : dq ⟨B.root, st⟩)
    (hRivalF : st = .empty → dq ⟨B.root, .full⟩ →
      (B.slot = k ∧ directMajority B q ∨ B.slot < k ∧ OlderFullWins Ψ J B) → dp ⟨B.root, .full⟩)
    (hRivalE : st = .full → dq ⟨B.root, .empty⟩ → dp ⟨B.root, .empty⟩)
    (hQHeld : st = .full → FullHeld A.holds id B)
    (hPHeld : dp ⟨B.root, .full⟩ → FullHeld P.holds id B)
    (hScore : ∀ s, H.score (Extends Φ ⟨B.root, s⟩) true =
      J.score (Extends Ψ ⟨B.root, s⟩) true)
    (hTie : B.slot = k → J.score (Extends Ψ ⟨B.root, .full⟩) true =
      J.score (Extends Ψ ⟨B.root, .empty⟩) true)
    (hSeats : H.participants.card = J.participants.card)
    (hLive : B.slot = k → st = .full → directMajority B p → directMajority B q)
    (hFrozen : B.slot = k → st = .empty → directMajority B q → directMajority B p) :
    chooseStatus Ψ b (k + 1) B J q dq A.holds id = st := by
  classical
  have hlt : ¬ k + 1 ≤ B.slot := by omega
  by_cases h : B.slot = k
  · have heq : k + 1 = B.slot + 1 := by omega
    simp only [chooseStatus, heq, Nat.not_succ_le_self, ite_false, ite_true, hScore] at hChosen ⊢
    cases st with
    | pending => exact (hne rfl).elim
    | full => split_ifs at hChosen ⊢ <;> grind
    | empty =>
      have hF (hd : dq ⟨B.root, .full⟩) (hm : directMajority B q) := hRivalF rfl hd (.inl ⟨h, hm⟩)
      have := hTie h
      split_ifs at hChosen ⊢ <;> grind
  · have hlt' := lt_of_le_of_ne hs h
    have heq : k + 1 ≠ B.slot + 1 := by omega
    simp only [chooseStatus, hlt, heq, ite_false, ForkChoice.olderStatus, hScore,
      hSeats] at hChosen ⊢
    cases st with
    | pending => exact (hne rfl).elim
    | full => split_ifs at hChosen ⊢ <;> grind
    | empty =>
      have hF (hd : dq ⟨B.root, .full⟩)
          (hg : J.participants.card < 2 * J.score (Extends Ψ ⟨B.root, .full⟩) true)
          (he : J.score (Extends Ψ ⟨B.root, .empty⟩) true ≤
            J.score (Extends Ψ ⟨B.root, .full⟩) true) :=
        hRivalF rfl hd (.inr ⟨hlt', show OlderFullWins Ψ J B from ⟨hg, he⟩⟩)
      split_ifs at hChosen ⊢ <;> grind

theorem recorded_domain_exists {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} {proposer : Bool} (h : WalkInput sp q proposer A) :
    ∃ a d, q.walkDomain = some (a, d) := by
  have hd := congrArg Tally.walkDomain (List.cons.inj h).1
  exact ⟨_, _, hd.symm⟩

private theorem erased_frame_ok {n : Nat} {Φ : Frame n} (hΦ : Goldilocks.FrameOK Φ) :
    Goldilocks.FrameOK (eraseFrame Φ) := by
  refine ⟨hΦ.finite.image _, ⟨?_, ?_⟩, ⟨⟨_, hΦ.rooted.1, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    exact congrArg eraseBlock (hΦ.coherent.1 hB hC he)
  · rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    exact hΦ.coherent.2 B hB C hC he
  · rintro _ ⟨C, hC, rfl⟩
    exact anc_erase (hΦ.rooted.2 C hC)
  · rintro _ ⟨C, hC, rfl⟩
    exact ⟨C, hΦ.viableHeads_subset hC, rfl⟩

-- Without a resolved-tip witness, a FULL header suffices and an EMPTY header needs eligibility.
theorem recorded_proposer_tip_of_binding {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {i k : Nat}
    {Q R : Beacon (Fintype.card V)} (hQs : Q.slot = k + 1) (hQ : Proposed ep r i Q)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) (hFrame : Goldilocks.FrameOK p.frame)
    (hR : R ∈ p.frame.tree) {u : Status} (hBind : ChildBinds R Q u) :
    let sp := Family.params (Reads.atCut r (r.2.key Q.proposer) i)
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
    let x := (AC.walk sp P p.frame p.time true).2.1
    (x.status ≠ .pending ∨ (u = .empty → R ∈ p.frame.viableHeads ∨
      ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) → x = ⟨R.root, u⟩ := by
  intro sp P x hResolve
  obtain ⟨-, hFrameEq, ht, hNone, hPar, hPay⟩ := proposed_read_walk r hQs hQ hp hpk
  have hP : WalkInput sp p true P := proposed_read_walkInput r hQs hQ hp hpk
  have he : {p with emittedHead := none} = p := by cases p; simp_all
  have hw := hP.trans (congrArg (· :: P.tallies) he)
  have hParent : Q.parent = some (AC.walk sp P p.frame p.time true).2.2.head.root := by
    simpa only [ht, hFrameEq] using hPar
  have hPayload : Q.acPayload.parentPayload = (if x.status = .full then
      some (AC.walk sp P p.frame p.time true).2.2.head.acPayload.bid.digest else none) := by
    simpa only [x, ht, hFrameEq] using hPay
  obtain ⟨a, d, hd⟩ := recorded_domain_exists hP
  obtain ⟨B, hB, hHead, hRoot, hCase⟩ :=
    proposer_walk_tip_status sp P p.frame p.time hFrame.coherent.1 hFrame.rooted.1 hw hd
  rw [hHead] at hParent
  obtain rfl := hFrame.coherent.1 hR hB (Option.some.inj (hBind.1.symm.trans hParent))
  change x.root = R.root at hRoot
  refine (Node.mk.injEq ..).mpr ⟨hRoot, ?_⟩
  rw [hHead] at hPayload
  have hx : x.status ≠ .pending := by
    rcases hResolve with hx | hEmpty
    · exact hx
    intro hx
    have hu : u = .empty := by
      have hStatus := hBind.2.2
      have hNo : Q.acPayload.parentPayload = none := by
        simpa only [hx, reduceCtorEq, ↓reduceIte] using hPayload
      cases u
      · exact hStatus.elim
      · have h := hStatus.symm.trans hNo
        contradiction
      · rfl
    have hV : R ∈ p.frame.viableTree p.frame.tree := by
      rcases hEmpty hu with h | ⟨C, hC, hRC⟩
      · exact ⟨hR, hFrame.rooted.2 R hR, R, hR, h, .refl⟩
      · obtain ⟨hCt, _, W, hWt, hWv, hCW⟩ := hC
        exact ⟨hR, hFrame.rooted.2 R hR, W, hWt, hWv,
          (Relation.ReflTransGen.single ⟨hR, hCt, hRC.1⟩).trans hCW⟩
    have hdE : d ⟨R.root, .empty⟩ := by
      unfold WalkInput AC.walk at hP
      have he := congrArg Tally.walkDomain (List.cons.inj hP).1
      rw [hd] at he
      have hdom := congrArg Prod.snd (Option.some.inj he)
      dsimp only [Prod.snd] at hdom
      rw [← hdom]
      exact ⟨Or.inl ⟨⟨R, hV, rfl, Or.inr ⟨nofun, hEmpty hu⟩⟩, Or.inl (Or.inl rfl)⟩, Or.inl rfl⟩
    have hs : R.slot < sp.slot p.time := by
      rw [ht, slot_at_start r _ (k + 1), ← hQs]
      exact hBind.2.1
    change (x.status = .pending) at hx
    rcases hCase with ⟨-, ha, he⟩ | he
    · exact ha (he.symm.trans hx)
    · have h := he.symm.trans hx
      classical
      unfold chooseStatus at h
      simp only [not_le.mpr hs, ite_false, ForkChoice.olderStatus] at h
      split_ifs at h
  have hStatus := hBind.2.2
  change x.status = u
  generalize x.status = s at hx hPayload ⊢
  cases u <;> cases s <;> first | rfl | exact (hx rfl).elim | simp at hStatus hPayload
  all_goals have h := hStatus.symm.trans hPayload; contradiction

/-- Supply both PTC comparisons on the same recorded cast input, using the pool before
the cast for live relay and the retained pool after it for frozen relay. Only the two
ticks, not full participation throughout the run, are required. -/
theorem deadline_ptc_of_tick {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g z : Time}
    (hv : (epbsSystem ep V).Valid r) (hnet : NetService r g z)
    {i j k : Nat} {y : V} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hQs : Q.slot = k + 1)
    (hj : r.2.events[j]? = some (.tick y (slotStart r (k + 1) + r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (slotStart r (k + 1) + r.1.ΔAC))
    (hz : slotStart r (k + 1) + r.1.ΔAC ≤ z) (hg : g ≤ slotStart r k)
    (hri : ∀ l ≤ i, RestartAt r (r.2.key Q.proposer) l → evtTime r l ≤ slotStart r k)
    (hrj : ∀ l ≤ j, RestartAt r y l → evtTime r l ≤ slotStart r k)
    {A : State (Fintype.card V)} (hpre : (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc)
    (hpost : A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc) :
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac
    (∀ w t, (w, t) ∈ A.ptc → w.slot = k →
      t < Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1) → P.ptc.counts w) ∧
    (∀ w t, (w, t) ∈ P.ptc → w.slot = k → A.ptc.counts w) := by
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hjt : evtTime r j = slotStart r (k + 1) + r.1.ΔAC := by
    simp only [evtTime, Run.cutTime, hj, Event.time]
  have hi : r.2.events[i]? = some (.tick (r.2.key Q.proposer) (slotStart r (k + 1))) := hQs ▸ hQ.1.1
  have hΔ := r.1.ΔAC_pos
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (slotStart r (k + 1)) :=
    fun hf => hQ.2 (r.2.point.faultyAt_mono
      (by rw [hQs]; exact Int.le_add_of_nonneg_right hΔ.le) hf)
  have hz' : slotStart r (k + 1) ≤ z := (Int.le_add_of_nonneg_right hΔ.le).trans hz
  have hgF : g ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC :=
    hg.trans (Int.le_add_of_nonneg_right (by positivity))
  have hgL : g ≤ slotStart r (k + 1) := hg.trans
    (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.le_succ k)) (by positivity))
  exact ⟨Family.frozenPtc_premise hv hnet hjl (hjt.symm ▸ hy) hpost hi hyi hz' hgF hri,
    Family.livePtc_premise hv hnet hi hyi hj hy hz hgL hrj hpre⟩

/-- In a healthy run the deadline cast comes from the scheduled tick. -/
theorem deadline_ptc_of_relay {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g z : Time} (hr : HealthyRun r g)
    (hnet : NetService r g z) {i j k : Nat} {y : V} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hQs : Q.slot = k + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z) (hg : g ≤ slotStart r k)
    (hri : ∀ l ≤ i, RestartAt r (r.2.key Q.proposer) l → evtTime r l ≤ slotStart r k)
    (hrj : ∀ l ≤ j, RestartAt r y l → evtTime r l ≤ slotStart r k)
    {A : State (Fintype.card V)} (hpre : (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc)
    (hpost : A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc) :
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac
    (∀ w t, (w, t) ∈ A.ptc → w.slot = k →
      t < Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1) → P.ptc.counts w) ∧
    (∀ w t, (w, t) ∈ P.ptc → w.slot = k → A.ptc.counts w) := by
  have hv := hr.1.1
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
  have hjt : evtTime r j = q.time := by simp only [evtTime, Run.cutTime, hev, het]
  have hhSlot : h.slot = k + 1 := hs.trans hQs
  have hdl : evtTime r j = slotStart r h.slot + r.1.ΔAC := hjt.trans (hs ▸ ht)
  have hg' : g ≤ 4 * r.1.ΔAC * (h.slot - 1 : Nat) := by simpa [hhSlot, slotStart] using hg
  have hj : r.2.events[j]? = some (.tick y (slotStart r (k + 1) + r.1.ΔAC)) := by
    simpa only [hhSlot, slotStart] using deadline_cast_is_tick hv hr.2.2 hq hh hg' (by omega) hdl
  exact deadline_ptc_of_tick hv hnet hQ hQs hj (hQs ▸ ht ▸ hy) (hQs ▸ ht ▸ hz) hg hri hrj hpre hpost

/-- A strict majority of singleton resolved votes above the chosen child
supplies the comparison even if the proposer skipped the edge. -/
theorem skipped_child_best_of_majority {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {B C : Beacon sp.n} {st : Status}
    (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree) (hBind : ChildBinds B C st) {V : Declaration sp.n Node}
    (H : Finset (Fin sp.n)) (hH : H ⊆ V.participants) (hMaj : V.participants.card < 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ a ∈ V.held, a.signer = k ∧ a ∈ V.support ∧
      Extends Φ ⟨C.root, .pending⟩ a.target ∧ ∀ a' ∈ V.held, a'.signer = k → a' = a) :
    let score (D : Beacon sp.n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
    V.participants.card < 2 * score C ∧
      ∀ D ∈ Φ.tree, ChildBinds B D st → D ≠ C → score D < score C := by
  classical
  dsimp only
  have hCover k (hk : k ∈ H) : k ∈ V.participants ∧
      (1 < (V.held.filter fun a => a.signer = k).card ∨
        ∃ a ∈ V.held, a.signer = k ∧ a ∈ V.support ∧ Extends Φ ⟨C.root, .pending⟩ a.target) := by
    obtain ⟨a, ha, hk', hs, hx, _⟩ := hVotes k hk
    exact ⟨hH hk, Or.inr ⟨a, ha, hk', hs, hx⟩⟩
  have hCscore :=
    (AC.score_bounds_cover (sp := sp) hRoot H hCover (x := ⟨C.root, .pending⟩)).1 .refl
  have hcards := Finset.card_sdiff_add_card_inter V.participants H
  rw [Finset.inter_eq_right.mpr hH] at hcards
  have hBad : (V.participants.filter fun k => k ∉ H ∨
      1 < (V.held.filter fun a => a.signer = k).card) = V.participants \ H := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    refine and_congr_right (fun _ => ⟨?_, Or.inl⟩)
    rintro (hn | he)
    · exact hn
    · intro hk
      obtain ⟨a, _, _, _, _, hu⟩ := hVotes k hk
      exact (not_lt_of_ge (Finset.card_le_one.mpr fun b hb c hc =>
        (hu b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).trans
          (hu c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).symm)) he
  refine ⟨by omega, fun D hD hBD hDC => ?_⟩
  have hOff : ¬ Extends Φ ⟨D.root, .pending⟩ ⟨C.root, .pending⟩ := fun h =>
    hDC (child_unique hRoot hB hD hC hBD hBind h .refl)
  have hOff' : ¬ Extends Φ ⟨C.root, .pending⟩ ⟨D.root, .pending⟩ := fun h =>
    hDC (child_unique hRoot hB hD hC hBD hBind .refl h)
  have hDscore :=
    (AC.score_bounds_cover (sp := sp) hRoot H hCover (x := ⟨D.root, .pending⟩)).2 hOff hOff'
  rw [hBad] at hDscore
  omega

end Consensus.EpbsGoldilocks

end
