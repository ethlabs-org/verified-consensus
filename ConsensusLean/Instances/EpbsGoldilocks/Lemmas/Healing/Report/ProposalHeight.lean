module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalCross
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ItemLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnBlock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PayloadReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

/-- The proposal uses the erased parent. It still includes all rows selected for
the raw parent: any row already on the erased parent's chain was already on the
raw parent's chain. The converse need not follow from the common root, because
ancestry inside the raw store has a reflexive case. -/
private theorem proposalAttestations_subset_erase {P : Goldilocks.Params}
    {st : Store P (Header P.n)} {D : NodeBlock P (Header P.n)} (hD : D ∈ st.tree)
    (hinj : ∀ X ∈ st.tree, ∀ Y ∈ st.tree, X.root = Y.root → X = Y) :
    ∀ a ∈ st.proposalAttestations D, a ∈ st.proposalAttestations (eraseBlock D) := by
  classical
  intro a ha
  unfold Store.proposalAttestations at ha ⊢
  simp only [List.mem_filter, decide_eq_true_eq] at ha ⊢
  refine ⟨ha.1, ha.2.1, ?_⟩
  rintro ⟨X, hX, hXD, hrow⟩
  have hE : eraseBlock D ∈ st.tree := by
    by_cases h : X = eraseBlock D
    · exact h ▸ hX
    · exact (Goldilocks.Anc.mem hXD h).2
  obtain hED : eraseBlock D = D := hinj _ hE _ hD rfl
  exact ha.2.2 ⟨X, hX, hED ▸ hXD, hrow⟩

/-- At an older split, a usable status cannot lose the split to PENDING: the sole usable
child wins without votes. The winning status can differ from the one witnessed by the caller. -/
private theorem olderStatus_available {n : Nat} {Φ : Frame n} {B : Beacon n}
    {votes : Declaration n Node} {dom : Node → Prop}
    (havail : dom ⟨B.root, .full⟩ ∨ dom ⟨B.root, .empty⟩) :
    let status := ForkChoice.olderStatus Φ votes B dom
    status ≠ .pending ∧ dom ⟨B.root, status⟩ := by
  classical
  unfold ForkChoice.olderStatus
  dsimp only
  split
  · rename_i h
    exact ⟨by decide, h.1.1⟩
  · rename_i h
    split
    · rename_i he
      exact ⟨by decide, he⟩
    · rename_i he
      exact (h ⟨⟨havail.resolve_right he, Or.inl he⟩, Or.inl he⟩).elim

/-- A PENDING arrival at a nonviable beacon cannot stop in the proposer's full
domain, provided admitted FULL edges still have their ready payloads. -/
private theorem pending_has_binding_child {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {B : Beacon sp.n} {slot : Nat} {anchor : Node}
    {heads votes : Declaration sp.n Node} {ptc : PtcCount sp.n}
    (hB : B ∈ Φ.viableTree Φ.tree) (hn : B ∉ Φ.viableHeads)
    (hco : Coherent Φ.tree)
    (hslots : ∀ X ∈ Φ.tree, X.slot < slot)
    (hbind : ∀ C ∈ Φ.tree, C.parent = some B.root →
      C.acPayload.parentPayload = none ∨ C.acPayload.parentPayload = some B.acPayload.bid.digest)
    (hready : ∀ C ∈ Φ.tree, ChildBinds B C .full → ReadyPayload B A.holds A.sampled id) :
    let status := chooseStatus Φ anchor slot B heads ptc (AC.domain sp A Φ Φ.tree) A.holds id votes
    ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds B C status := by
  classical
  obtain ⟨hBt, hFB, W, hWt, hWv, hBW⟩ := hB
  rcases hBW.cases_head with rfl | ⟨C, hBC, hCW⟩
  · exact (hn hWv).elim
  have hC : C ∈ Φ.viableTree Φ.tree := ⟨hBC.2.1, hFB.tail hBC, W, hWt, hWv, hCW⟩
  have hstep := hco.2 B hBt C hC.1 hBC.2.2
  have hlt : B.slot + 1 < slot := by
    have := hslots C hC.1
    omega
  have havail : AC.domain sp A Φ Φ.tree ⟨B.root,.full⟩ ∨
      AC.domain sp A Φ Φ.tree ⟨B.root,.empty⟩ := by
    have hB : B ∈ Φ.viableTree Φ.tree := ⟨hBt, hFB, W, hWt, hWv,
      (Relation.ReflTransGen.single hBC).trans hCW⟩
    rcases hbind C hC.1 hBC.2.2 with he | hf
    · exact Or.inr ⟨B, hB, rfl, Or.inr ⟨(fun h => nomatch h), Or.inr ⟨C, hC, hBC.2.2, hstep, he⟩⟩⟩
    · have hbc : ChildBinds B C .full := ⟨hBC.2.2, hstep, hf⟩
      exact Or.inl ⟨B, hB, rfl, Or.inr ⟨fun _ => hready C hC.1 hbc, Or.inr ⟨C, hC, hbc⟩⟩⟩
  simp only [chooseStatus, ite_eq_right (show ¬ slot ≤ B.slot by omega),
    ite_eq_right (show slot ≠ B.slot + 1 by omega)]
  obtain ⟨hs, D, hD, hr, hp | ⟨_, hv | hc⟩⟩ :=
    olderStatus_available (Φ := Φ) (votes := votes) havail
  · exact (hs hp).elim
  · exact (hn (hco.1 hD.1 hBt hr ▸ hv)).elim
  · exact hco.1 hD.1 hBt hr ▸ hc

/-- A proposer with the full domain never stops at a nonviable beacon.
At a PENDING start or arrival the older split has a binding child; a
refined anchor already witnesses a child of its own status if nonviable. -/
private theorem proposer_headWalk_viable {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {slot : Nat} {anchor : Node} {heads : Declaration sp.n Node}
    {ptc : Beacon sp.n → PtcCount sp.n} (hTree : Φ.tree.Finite) (hco : Coherent Φ.tree)
    (hslots : ∀ X ∈ Φ.tree, X.slot < slot)
    (hbind : ∀ X ∈ Φ.tree, ∀ C ∈ Φ.tree, C.parent = some X.root →
      C.acPayload.parentPayload = none ∨ C.acPayload.parentPayload = some X.acPayload.bid.digest)
    (hready : ∀ X ∈ Φ.tree, ∀ C ∈ Φ.tree,
      ChildBinds X C .full → ReadyPayload X A.holds A.sampled id)
    {B : Beacon sp.n} {initial : Status} {fuel : Nat} (hB : B ∈ Φ.viableTree Φ.tree)
    (hinit : initial = .pending ∨ AC.domain sp A Φ Φ.tree ⟨B.root, initial⟩)
    (hf : {D ∈ Φ.tree | B.slot ≤ D.slot}.ncard ≤ fuel) :
    ∃ W ∈ Φ.viableHeads,
      (headWalk Φ anchor slot heads ptc heads (AC.domain sp A Φ Φ.tree) A.holds id
        fuel B initial).root = W.root := by
  classical
  have hFin (b : Beacon sp.n) : {D ∈ Φ.tree | b.slot ≤ D.slot}.Finite :=
    hTree.subset (fun _ h => h.1)
  induction fuel generalizing B initial with
  | zero =>
    have hpos := (Set.ncard_pos (hFin B)).2 ⟨B, hB.1, le_rfl⟩
    omega
  | succ k ih =>
    let dom := AC.domain sp A Φ Φ.tree
    let st := if initial = .pending then
      chooseStatus Φ anchor slot B heads (ptc B) dom A.holds id heads else initial
    let score (D : Beacon sp.n) := heads.score (Extends Φ ⟨D.root, .pending⟩) true
    let ok (D : Beacon sp.n) := D ∈ Φ.tree ∧ dom ⟨D.root, .pending⟩ ∧ ChildBinds B D st ∧
      (B ∉ Φ.viableHeads ∨ D.slot = slot ∨ heads.participants.card < 2 * score D)
    let Best := ∃ D, ok D ∧ ∀ E, ok E → score E < score D ∨
      (score E = score D ∧ E.root ≤ D.root)
    by_cases h : Best
    · have hD := h.choose_spec.1
      obtain ⟨X, hX, hXr, -⟩ := hD.2.1
      obtain rfl : X = h.choose := hco.1 hX.1 hD.1 hXr
      have hlt : {D ∈ Φ.tree | h.choose.slot ≤ D.slot}.ncard <
          {D ∈ Φ.tree | B.slot ≤ D.slot}.ncard := by
        apply Set.ncard_lt_ncard _ (hFin B)
        refine lt_of_le_not_ge (fun _ h' => ⟨h'.1, hD.2.2.1.2.1.le.trans h'.2⟩) ?_
        exact fun hsub => hD.2.2.1.2.1.not_ge (hsub ⟨hB.1, le_rfl⟩).2
      change ∃ W ∈ Φ.viableHeads, (if h' : Best then
        headWalk Φ anchor slot heads ptc heads dom A.holds id k h'.choose .pending
        else ⟨B.root, st⟩).root = W.root
      rw [dite_eq_left h]
      exact ih hX (Or.inl rfl) (by omega)
    · have hwalk : headWalk Φ anchor slot heads ptc heads dom A.holds id (k + 1) B initial =
          ⟨B.root, st⟩ := by
        change (if h' : Best then
          headWalk Φ anchor slot heads ptc heads dom A.holds id k h'.choose .pending
          else ⟨B.root, st⟩) = _
        exact dite_eq_right h
      by_cases hv : B ∈ Φ.viableHeads
      · exact ⟨B, hv, congrArg Node.root hwalk⟩
      have hc : ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds B C st := by
        by_cases hp : initial = .pending
        · simpa only [st, hp, ite_true] using pending_has_binding_child (A := A) (anchor := anchor)
            (heads := heads) (votes := heads) (ptc := ptc B) hB hv hco hslots
            (fun C hC => hbind B hB.1 C hC) (fun C hC => hready B hB.1 C hC)
        · obtain ⟨D, hD, hDr, hd⟩ := hinit.resolve_left hp
          obtain rfl : D = B := hco.1 hD.1 hB.1 hDr
          rcases hd with hd | ⟨_, hd | hc⟩
          · exact (hp hd).elim
          · exact (hv hd).elim
          · simpa only [st, hp, ite_false] using hc
      obtain ⟨C, hC, hBC⟩ := hc
      exact (headWalk_tip_has_no_eligible_child hTree hco.1 hB.1 hf hB.1 hC.1
        (congrArg Node.root hwalk) (by rw [hwalk]; exact hBC)
        ⟨C, hC, rfl, Or.inl rfl⟩ (Or.inl hv)).elim

open Family in
/-- The successful proposal's erased head denotes a viable raw parent in the
proposer's own store, given that the finalized tip of the proposer's frame is in its viable tree.
Both live and default anchors start in the viable tree. -/
theorem proposal_read_walk_parent_viable_of_F {ep : EpbsParams} {V : Type} [Fintype V]
    [DecidableEq V] {r : (epbsSystem ep V).Run} (hc : CleanRun r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hs : 0 < B.slot)
    (hFv : let L := proposalRead ep r i (r.2.key B.proposer) (slotStart r B.slot)
      let Φ := eraseFrame L.node.fg.toFrame
      Φ.F ∈ Φ.viableTree Φ.tree) :
    let L := proposalRead ep r i (r.2.key B.proposer) (slotStart r B.slot)
    let Φ := eraseFrame L.node.fg.toFrame
    (AC.walk (params L) (eraseState L.node.ac) Φ (slotStart r B.slot) true).2.2.head ∈
      Φ.viableHeads := by
  intro L Φ
  classical
  let t := slotStart r B.slot
  let A := eraseState L.node.ac
  let sp := params L
  let Vw := AC.views sp A Φ t true
  let a := AC.anchor sp (AC.unlock sp A Φ t Vw) Φ t
  let P := AC.beacon sp Φ a
  have hslot : B.slot - 1 + 1 = B.slot := by omega
  have ht : t = 4 * r.1.ΔAC * (B.slot - 1 + 1 : Nat) := by rw [hslot]; rfl
  obtain ⟨hl, hn⟩ := lockSlot_proposalRead r hc.1 ht hB.1
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp hn
  have hst : sp.slot t = B.slot := by
    rw [ht]
    exact (slot_slotStart L (B.slot - 1)).trans hslot
  have hf := AC.erase_finite hr
  have hco : Coherent Φ.tree := by
    refine ⟨AC.erase_injOn hr, ?_⟩
    rintro X ⟨X₀, hX, rfl⟩ C ⟨C₀, hC, rfl⟩ hp
    exact (Store.accepted_tree _ _ _ _ hr).2.1.2 X₀ hX.1 C₀ hC.1 hp
  have hsl : ∀ X ∈ Φ.tree, X.slot < sp.slot t := by
    rintro _ ⟨X, hX, rfl⟩
    have h := (AC.lockSlot_iff.mp hl).1 X hX.1
    rw [hst]
    change X.slot < B.slot
    omega
  have hin : P ∈ Φ.viableTree Φ.tree ∧ (a.status = .pending ∨ AC.domain sp A Φ Φ.tree a) := by
    rcases AC.anchor_cases (sp := sp) (A := AC.unlock sp A Φ t Vw) (Φ := Φ) (t := t) with ha | h
    · have hF := hFv
      change a = ⟨Φ.F.root, .pending⟩ at ha
      have hP : P = Φ.F := beacon_of_root sp hco.1 hF.1 (congrArg Node.root ha).symm
      exact ⟨hP.symm ▸ hF, Or.inl (congrArg Node.status ha)⟩
    · obtain ⟨l, hl, ha⟩ := h
      have hdom := (AC.mem_live hl)
      obtain ⟨_, _, _, _, _, _, _, hdom, _⟩ := hdom
      change l.target = a at ha
      have hd : AC.domain sp A Φ Φ.tree a := ha ▸ hdom
      refine ⟨?_, Or.inr hd⟩
      obtain ⟨X, hX, hXa, -⟩ := hd
      have hP : P = X := beacon_of_root sp hco.1 hX.1 hXa
      exact hP.symm ▸ hX
  have har : P.root = a.root := by
    have hname : ∃ X ∈ Φ.tree, X.root = a.root :=
      AC.anchor_root (A := AC.unlock sp A Φ t Vw) (t := t) (AC.erase_F_mem hr)
    exact (AC.beacon_spec (sp := sp) (Φ := Φ) hname).2
  have hinit : a.status = .pending ∨ AC.domain sp A Φ Φ.tree ⟨P.root, a.status⟩ := by
    rw [har]
    exact hin.2
  obtain ⟨W, hW, hWr⟩ := proposer_headWalk_viable (A := A) (heads := Vw) hf hco hsl
    (by
      rintro X ⟨X₀, hX, rfl⟩ C ⟨C₀, hC, rfl⟩ hp
      obtain ⟨st, h⟩ := (boundTree_iff.mp hb) C₀ hC.1 X₀ hX.1 hp
      cases st
      · exact h.2.2.elim
      · exact Or.inr h.2.2
      · exact Or.inl h.2.2)
    (by
      rintro X ⟨X₀, hX, rfl⟩ C ⟨C₀, hC, rfl⟩ hp
      have hfg : L.node.fg = _ := proposalRead_fg_of_pos r _ i hs
      exact proposalRead_readyPayload hB hs ((run_fullParentsReady r.2 i _).ready_of_binding
        (B := X₀) (C := C₀) (hfg ▸ hX.1) (hfg ▸ hC.1) hp))
    (ptc := AC.splitCount sp A Φ (sp.slot t) true) (anchor := a) hin.1 hinit
    (Set.ncard_le_ncard Set.inter_subset_left hf)
  have he : (AC.walk sp A Φ t true).2.1.root = W.root := by
    unfold AC.walk
    simp only [Bool.false_eq_true, ite_false, true_or, and_true, ite_true,
      show ∀ p q r s : Prop, (p ∨ q ∧ r ∧ s ∧ p ∧ False) = p from fun _ _ _ _ =>
        propext (or_iff_left_of_imp fun h => h.2.2.2.1)]
    exact hWr
  change AC.beacon sp Φ (AC.walk sp A Φ t true).2.1 ∈ Φ.viableHeads
  rw [beacon_of_root sp hco.1 (show W ∈ Φ.tree from by
    obtain ⟨X, hX, rfl⟩ := hW
    exact ⟨X, ⟨hX.1, hX.2.1⟩, rfl⟩) he.symm]
  exact hW

open Family FGProjection.RunCuts in
/-- The successful proposal's erased head denotes a viable raw parent in the
proposer's own store. Both live and default anchors start in the viable tree. -/
theorem proposal_read_walk_parent_viable {ep : EpbsParams} {V : Type} [Fintype V]
    [DecidableEq V]
    {r : (epbsSystem ep V).Run} (hc : CleanRun r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hs : 0 < B.slot)
    (hagree : let st := (Reads.atCut r (r.2.key B.proposer) i).node.fg
      st.CertsAgreeWith st) :
    let L := proposalRead ep r i (r.2.key B.proposer) (slotStart r B.slot)
    let Φ := eraseFrame L.node.fg.toFrame
    (AC.walk (params L) (eraseState L.node.ac) Φ (slotStart r B.slot) true).2.2.head ∈
      Φ.viableHeads := by
  refine proposal_read_walk_parent_viable_of_F hc hB hs ?_
  let y := r.2.key B.proposer
  let st := (Reads.atCut r y i).node.fg
  intro L Φ
  have hfg : L.node.fg = st := proposalRead_fg_of_pos r _ i hs
  have hr := (AC.nodeChain_iff.mp (nodeChain_atCut r y i)).1
  obtain ⟨hF, _, _, _, _, ⟨W, hW, hWh⟩, _⟩ := Store.cache_invariants _ _ _ st hr
  -- a block of maximum height is above the finalized tip by FG attestation safety
  have hsub : st.tree ⊆ HeldBlocks r :=
    fun _ h => mem_heldBlocks.mpr ⟨y, i, h⟩
  have hFW := ProtocolBlocks.F_anc_of_hmax_le_of_safe hr hr
    (held_coherent r hc.1 hc.2 subset_rfl) hsub hsub hagree hW hWh.ge
  dsimp only [Φ]
  rw [hfg]
  exact ⟨⟨st.F, ⟨hF, .refl⟩, rfl⟩, .refl, eraseBlock W, ⟨W, ⟨hW, hFW⟩, rfl⟩,
    ⟨W, ⟨hW, hFW, Store.isViable_of_hmax_le hWh.ge⟩, rfl⟩,
    anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict .refl hFW)⟩

/-- The log does not end with an accepted block: such a call is followed by the block's AC call. -/
private def EndsPaired {sp : Goldilocks.AC.ACParams} (ℓ : List (LogEntry sp)) : Prop :=
  ∀ e ∈ ℓ.getLast?, ∀ B, e.cut ≠ .fg (.block B true)

private theorem EndsPaired.append {sp : Goldilocks.AC.ACParams} {a b : List (LogEntry sp)}
    (ha : EndsPaired a) (hb : EndsPaired b) : EndsPaired (a ++ b) := by
  intro e he
  rw [List.getLast?_append, Option.mem_def, Option.or_eq_some_iff] at he
  exact he.elim (hb e) fun h => ha e h.2

open Family CallLog in
private theorem endsPaired_inv {ep : EpbsParams} {p : Model.Public} (L₀ : Local ep p) :
    LogDutyInv L₀ (fun _ => True) AnyObj fun _ ℓ => EndsPaired ℓ where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := h
  start _ _ h := h
  step {L _ _ _} s h := by
    refine h.append ?_
    cases s with
    | message o m _ g => rintro e ⟨⟩ B ⟨⟩
    | attestation o a => rintro e ⟨⟩ B ⟨⟩
    | block o ds B d _ _ _ _ hs g =>
      rcases onBlock_cases (S := declared L d) hs with ⟨-, h⟩ | ⟨fg, -, h⟩ <;>
        change _ = _ at h <;> rw [h] <;> rintro e ⟨⟩ B ⟨⟩
    | _ => rintro e ⟨⟩
  own s _ h := by
    refine h.append ?_
    cases s <;> rintro e ⟨⟩ B ⟨⟩

open Family in
/-- The accepted cut of a positive-slot proposal in a clean run has
both height bounds. The FG calculation uses the raw parent and the rows the
proposer actually signed, not a reconstruction in a later store. -/
theorem own_proposal_height {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    {r : (epbsSystem ep V).Run} (hclean : CleanRun r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hagree : let st := (Reads.atCut r (r.2.key B.proposer) i).node.fg
      st.CertsAgreeWith st)
    (hsame : let st := (Reads.atCut r (r.2.key B.proposer) i).node.fg
      ∀ W ∈ st.tree, st.SameEntryAs W) :
    let y := r.2.key B.proposer
    ∃ p e o, (eventLog r y i)[p]? = some e ∧
      e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) ∧
      p + 1 < (eventLog r y i).length ∧
      let pre := fgBeforeCall r y i p
      let post := fgBeforeCall r y i (p + 1)
      pre.hmax - 1 ≤ (post.σ B.root).h ∧ pre.hj < (post.σ B.root).h := by
  intro y
  have hs : 0 < B.slot := by
    obtain ⟨htick, o, ho, it, hm, ha, _⟩ := hB
    exact (released_proposer_item_tick ⟨i, Or.inl htick, ho⟩ hm ha).1
  obtain ⟨-, p, e, o, he, ho, hc⟩ := proposed_own_accept hclean.1 hclean.2 hB hs
  have hstore := (own_propose_index he ho hc).1
  rw [evtTime_of_getElem hB.1] at hstore
  obtain ⟨t, ht, -, -, -, n₁, c₁, d, h, hprop, it, _, _, hpar, -, hatts, -, hBe, -⟩ :=
    own_propose_block_entry (List.mem_of_getElem? he) ho hc
  obtain ⟨-, rfl⟩ := Model.Event.tick.inj (Option.some.inj (ht.symm.trans hB.1))
  let L := proposalRead ep r i y (slotStart r B.slot)
  change fgBeforeCall r y i p = L.node.fg at hstore
  have hnext : p + 1 < (eventLog r y i).length := by
    have hend : EndsPaired (eventLog r y i) := by
      obtain ⟨htick, o, ho, it, hm, -⟩ := hB
      simp only [eventLog, htick]
      rw [ite_eq_left rfl]
      exact ((endsPaired_inv _).eventInd ((CallLog.digestsOk_iff _ _).mpr
        fun _ _ _ => trivial)).tick (released_item_dutyStep hs htick ho hm).1
        (fun _ _ => trivial) (fun _ h => nomatch h)
    by_contra hlast
    have hp : p < (eventLog r y i).length := (List.getElem?_eq_some_iff.mp he).1
    refine hend e ?_ B hc
    rw [List.getLast?_eq_getElem?, show (eventLog r y i).length - 1 = p by omega]
    exact he
  -- the proposal's parent is the viable head of the proposer's walk
  have hr := reachable_fgBeforeCall (r := r) y i p
  rw [hstore] at hr
  have hinj := AC.erase_injOn hr
  obtain ⟨-, _, _, _, _, _, hWp, -⟩ := proposed_walk_read hB hs
  obtain ⟨D, ⟨hD, hFD, hDv⟩, hDW⟩ := proposal_read_walk_parent_viable hclean hB hs hagree
  have hd : d.head = eraseBlock D := by
    have hm := (AC.proposal_parent_ready (params L) (eraseState L.node.ac) _ L.time
      (fun _ hX _ hY h => hinj hX hY h) (congrArg (fun x => (x.1.ac, x.2.2)) hprop)).2.2.1
    refine hinj (hm.elim id fun h => h ▸ AC.erase_F_mem hr) ⟨D, ⟨hD, hFD⟩, rfl⟩ ?_
    rw [hDW]
    refine Option.some.inj (Eq.trans ?_ hWp)
    rw [hBe]
    change _ = some (Wire.parentRoot ep.genesisRoot it.parent)
    rw [hpar, FGProjection.Calls.parentRoot_parentRef]
  have hfg : fgBeforeCall r y i p = (Reads.atCut r y i).node.fg :=
    hstore.trans (proposalRead_fg_of_pos r y i hs)
  have hDp : D ∈ (fgBeforeCall r y i p).tree := hstore ▸ hD
  refine ⟨p, e, o, he, ho, hc, hnext, accepted_proposal_height he hc ?_ hDp (hstore ▸ hDv)
    (by rw [hfg]; exact hsame D (hfg ▸ hDp)) fun a ha => ?_⟩
  · rw [hBe]
    change some (Wire.parentRoot ep.genesisRoot it.parent) = _
    rw [hpar, FGProjection.Calls.parentRoot_parentRef, hd]
    rfl
  · rw [hstore] at ha
    rw [hBe]
    change a ∈ it.atts
    rw [hatts, hd]
    exact proposalAttestations_subset_erase hD (fun _ hX _ hY h =>
      (Store.accepted_tree _ _ _ _ hr).2.1.1 hX hY h) a ha

/-- The proposer reads its store while honest, before the horizon. -/
theorem HonestProposal.readStore {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    {r : (epbsSystem ep V).Run} {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hv : (epbsSystem ep V).Valid r)
    {hn : 0 < (Model.pubOf r.1).n} :
    HonestStore r r.2.horizon (hn := hn) (Reads.atCut r (r.2.key B.proposer) i).node.fg := by
  have hi := (List.getElem?_eq_some_iff.mp hB.1.1).1
  have ht := evtTime_of_getElem hB.1.1
  refine honestStore_atCut hi.le (evtTime_nonneg hv i) ?_
    (fun k hk => evtTime_mono hv hk.le hi) (honestAt_of_le ?_ hB.2)
  · rw [ht]; exact (hv.in_horizon _ (List.mem_of_getElem? hB.1.1)).2
  · rw [ht]
    exact le_add_of_nonneg_right r.1.ΔAC_pos.le

open Family in
/-- A healthy proposal supplies its indexed acceptance and the following AC cut. -/
theorem own_proposal_height_index_of_healthy {ep : EpbsParams} {V : Type}
    [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} {g : Time} (hh : RunHealthy r g)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) :
    let y := r.2.key B.proposer
    ∃ (q : Nat) (e : LogEntry (params (Reads.atCut r y i))),
      evtTime r i = slotStart r B.slot ∧ (eventLog r y i)[q]? = some e ∧
      e.cut = .fg (.block B true) ∧ q + 1 < (eventLog r y i).length ∧
      (fgBeforeCall r y i q).hmax - 1 ≤ ((fgBeforeCall r y i (q + 1)).σ B.root).h ∧
      (fgBeforeCall r y i q).hj < ((fgBeforeCall r y i (q + 1)).σ B.root).h := by
  intro y
  have ht : evtTime r i = slotStart r B.slot := by
    exact evtTime_of_getElem hB.1.1
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  have hs := hB.readStore hh.clean.1 (hn := hn)
  have hqf := hh.healthy.quorum hn
  obtain ⟨q, e, -, hq, -, hc, hn, hheight⟩ := own_proposal_height hh.clean hB.1
    (hs.agree hqf.agree hs) (fun _ hw => hs.sameEntryAs hqf.entry hw)
  exact ⟨q, e, ht, hq, hc, hn, hheight⟩

end Consensus.EpbsGoldilocks

end
