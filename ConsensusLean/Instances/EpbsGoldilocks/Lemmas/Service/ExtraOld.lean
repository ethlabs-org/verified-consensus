module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RelayDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame

public section

/-! # The caster's extra old blocks above the proposer's floor

At an honest deadline cast `q` of the slot `k + 1` of an honest proposal `B`, a block `X` of a slot
`≤ k` in the caster's frame, outside the proposer's frame and above the proposer's finalized block
(or the caster's finalized block is in the proposer's frame, so `X` is above it), was stamped by the
caster no earlier than the freeze of slot `k + 1`: an earlier acceptance is relayed to the proposer
before its slot-start read (NetService, from Healthy), and an accepted block above the proposer's
finalized block is in its frame (`extraOld_entry_late`). Nor does such a block have a slot-`(k + 1)`
descendant in the caster's frame: the only such block is `B`, whose parent is in the proposer's
frame (`extraOld_late`). -/

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A block of a node's store equals its erasure: the store holds the retained AC headers. -/
theorem erase_of_tree {y : V} {i : Nat} {X : Beacon (Fintype.card V)}
    (hX : X ∈ (Reads.atCut r y i).node.fg.tree) : eraseBlock X = X := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((Family.store_header_retained r y i X).mp hX)
  have h := ((Family.headers_iff _).mp (Family.headers_atCut r y i) e he).2.1
  obtain ⟨⟨_, _, _, _, _, _, ⟨_, _, _, ev⟩⟩, _⟩ := e
  change ev = [] at h
  subst h
  rfl

omit [DecidableEq V] in
/-- An ancestor of a store block, inside the store, is a store block. -/
private theorem mem_of_anc {S : Set (Beacon (Fintype.card V))} {X Y : Beacon (Fintype.card V)}
    (h : Goldilocks.Anc S X Y) (hY : Y ∈ S) : X ∈ S := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨Z, hXZ, -⟩
  · exact hY
  · exact hXZ.1

/-- A stamp is at least `c` when every matching entry is. -/
private theorem le_stamp {α : Type} (P : α → Prop) (c : Time) :
    ∀ (es : List (α × Time)) (u : Goldilocks.AC.ETime), Goldilocks.AC.ETime.of c ≤ u →
      (∀ e ∈ es, P e.1 → c ≤ e.2) →
      Goldilocks.AC.ETime.of c ≤ (by classical exact es.foldl (fun u e =>
        if P e.1 then min u (Goldilocks.AC.ETime.of e.2) else u) u) := by
  classical
  intro es
  induction es with
  | nil => intro u hu _; exact hu
  | cons e es ih =>
    intro u hu hes
    refine ih _ ?_ fun e' he' => hes e' (List.mem_cons_of_mem _ he')
    dsimp only
    split
    · rename_i hp
      exact le_min hu
        (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (hes e List.mem_cons_self hp)))
    · exact hu

/-- The proposer's slot-start frame is the erased frame of its store at the proposal's cut. -/
private theorem proposer_frame {i k : Nat} {B : Beacon (Fintype.card V)} (hk : B.slot = k + 1)
    (hB : Proposed ep r i B) {p : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i) (hpk : p.kind = .proposer) :
    p.frame = eraseFrame (Reads.atCut r (r.2.key B.proposer) i).node.fg.toFrame ∧
      B.parent = some (AC.walk (Family.params (proposalRead ep r i (r.2.key B.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))))
        (eraseState (proposalRead ep r i (r.2.key B.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame (4 * r.1.ΔAC * (k + 1 : Nat))
          true).2.2.head.root := by
  obtain ⟨-, hfr, -, -, hpar, -⟩ := proposed_read_walk r hk hB hp hpk
  have hfg := proposalRead_fg_eq_atCut r (r.2.key B.proposer) i k
  refine ⟨?_, ?_⟩
  · rw [hfr]
    change eraseFrame (proposalRead ep r i (r.2.key B.proposer)
      (slotStart r (k + 1))).node.fg.toFrame = _
    rw [hfg]
  · rw [hpar, hfr]

/-- An honest proposer is honest at its proposal event, and its store there holds honest blocks. -/
private theorem proposer_store_honest (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) :
    r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) ∧
      (Reads.atCut r (r.2.key B.proposer) i).node.fg.tree ⊆ HonestBlocks r := by
  have hil := (List.getElem?_eq_some_iff.mp hB.1.1).1
  have hvh : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := honestAt_of_le (by
    rw [proposed_evtTime hB.1]; linarith [r.1.ΔAC_pos]) hB.2
  exact ⟨hvh, store_subset_honestBlocks hv hil.le
    (honestAt_of_le (cutTime_le hv i.le_succ hil) hvh)⟩

/-- The store after an honest cast holds the cast's frame, and honest blocks. -/
private theorem cast_frame_honest (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hy : r.2.point.HonestAt y q.time) :
    q.frame.tree ⊆ (Reads.atCut r y (j + 1)).node.fg.tree ∧
      (Reads.atCut r y (j + 1)).node.fg.tree ⊆ HonestBlocks r := by
  obtain ⟨ev, hevj, -⟩ := cast_event r hv hq hh
  have hjl := (List.getElem?_eq_some_iff.mp hevj).1
  obtain ⟨htq, hsub⟩ := tally_frame_retained r.2 hv y j hjl q hq
  refine ⟨fun Z hZ => ?_, store_subset_honestBlocks hv hjl (htq ▸ hy)⟩
  obtain ⟨Z', hZ', rfl⟩ := hsub hZ
  rwa [erase_of_tree hZ']

/-- **A block of the caster's frame outside the proposer's frame, above the floor, is not in the
proposer's store**, and it is above the proposer's finalized block: directly when the caster's
finalized block is outside the proposer's frame, and through that block when it is inside. -/
private theorem extraOld_not_stored (hclean : CleanRun r) {i k : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h)
    (hy : r.2.point.HonestAt y q.time)
    {X : Beacon (Fintype.card V)} (hX : X ∈ q.frame.tree) (hXp : X ∉ p.frame.tree)
    (hFX : q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) :
    Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key B.proposer) i).node.fg.F X ∧
      X ∉ (Reads.atCut r (r.2.key B.proposer) i).node.fg.tree := by
  have hv := hclean.1
  have hPsub := (proposer_store_honest hv hB).2
  obtain ⟨hQC, hCsub⟩ := cast_frame_honest hv hq hh hy
  have hQsub := hQC.trans hCsub
  obtain ⟨hpf, -⟩ := proposer_frame hk hB.1 hp hpk
  have hr := reachable_atCut (r := r) (r.2.key B.proposer) i
  have hFtree := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hanc : Goldilocks.Anc (HonestBlocks r)
      (Reads.atCut r (r.2.key B.proposer) i).node.fg.F X := by
    by_cases hm : q.frame.F ∈ p.frame.tree
    · refine .trans ?_ (((deadline_cast_frame_ok hv hq hh).rooted.2 X hX).mono hQsub)
      rw [hpf] at hm
      obtain ⟨Z, ⟨hZ, hZa⟩, hZe⟩ := hm
      exact hZe.symm.trans (erase_of_tree hZ) ▸ hZa.mono hPsub
    · have h := (hFX hm).mono hQsub
      rw [hpf] at h
      exact erase_of_tree hFtree ▸ h
  refine ⟨hanc, fun hXf => hXp ?_⟩
  rw [hpf]
  exact ⟨X, ⟨hXf, reachable_anc_of_honest_anc (honestBlocks_coherent hclean).1 hr hPsub hanc hXf⟩,
    erase_of_tree hXf⟩

/-- **The caster stamped an extra old block above the proposer's floor no earlier than the
freeze.** Every entry of the caster's AC block list after the cast with `X`'s root is at the
freeze of slot `k + 1` or later. -/
theorem extraOld_entry_late {g : Time} (hH : RunHealthy r g) {i k : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    (hgB : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h)
    (hy : r.2.point.HonestAt y q.time)
    {X : Beacon (Fintype.card V)} (hX : X ∈ q.frame.tree) (hXp : X ∉ p.frame.tree)
    (hFX : q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) :
    ∀ e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks, e.1.root = X.root →
      Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1) ≤ e.2 := by
  classical
  intro e he hroot
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  obtain ⟨hclean, hHl⟩ := hH
  have hv := hclean.1
  have hinj := (honestBlocks_coherent hclean).1
  have hfz : Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1) =
      4 * r.1.ΔAC * (k : Int) + 3 * r.1.ΔAC := by
    have hd : (Family.params (Reads.atCut r y j)).Δ = r.1.ΔAC := rfl
    simp only [Goldilocks.AC.freeze, Goldilocks.AC.ACParams.ts, hd]
    push_cast
    ring
  set v := r.2.key B.proposer with hvdef
  obtain ⟨hvh, hPsub⟩ := proposer_store_honest hv hB
  obtain ⟨hQC, hCsub⟩ := cast_frame_honest hv hq hh hy
  obtain ⟨hAncH, hin⟩ := extraOld_not_stored hclean hB hk hp hpk hq hh hy hX hXp hFX
  have hXh : X ∈ HonestBlocks r := hCsub (hQC hX)
  obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
  rcases block_entry_inserted r hv y (j + 1) e he with h0 | ⟨k', hk', hte, D, hDe, hacc⟩
  · -- the genesis entry: `X` is the genesis block, which the proposer's store keeps
    change e ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
      (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at h0
    obtain rfl := List.mem_singleton.mp h0
    set G := (Family.params (Reads.atCut r y 0)).toParams.genesisBlock
      (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload
    have hG0 : (Reads.atCut r v 0).node.fg.blocks G.root = some G := by
      change (if G.root = _ then some _ else none) = some G
      exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
    have hGi := Family.fg_blocks_mono hv v (Nat.zero_le i) hG0
    exact hin (hinj hXh (hPsub hGi) hroot.symm ▸ hGi)
  · -- an accepted block: `X` itself, relayed to the proposer before its slot start
    have hD := store_tree_mono_le hk' hjl (Family.accept_tree hv hacc)
    obtain rfl : D = X := hinj (hCsub hD) hXh (by change D.root = X.root; rw [← hroot, ← hDe]; rfl)
    have hkj := (evtTime_mono hv (Nat.lt_succ_iff.mp hk') hjl).trans_eq
      ((evtTime_of_getElem hevj).trans hevt)
    refine hin (mem_tree_of_healthy hv hclean.2 hHl (honestAt_of_le hkj hy) hacc hvh
      (Family.tick_isCall hv hB.1.1) ?_ hAncH)
    rw [hfz, hte] at hlt
    have hs : slotStart r B.slot = 4 * r.1.ΔAC * k + 4 * r.1.ΔAC := by
      rw [hk]; simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    rw [proposed_evtTime hB.1]
    have := max_le hlt.le (show g ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC by
      linarith [le_max_left g 0, r.1.ΔAC_pos])
    linarith

/-- **The caster's extra old blocks above the proposer's floor**, at an honest deadline cast of
the slot `k + 1` of an honest proposal: each was stamped no earlier than the freeze of slot
`k + 1` in every walk input whose block entries are entries of the caster's AC block list after
the cast (or their erasures), and has no slot-`(k + 1)` descendant in the caster's frame. -/
theorem extraOld_late {g : Time} (hH : RunHealthy r g) {i k : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    (hgB : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time) :
    let sp := Family.params (Reads.atCut r y j)
    ∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) →
      (∀ A, WalkInput sp q false A →
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (k + 1)) ≤
          A.targetStamp ⟨X.root, .pending⟩) ∧
      ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C := by
  classical
  intro sp X hX hXs hXp hFX
  have hcore := extraOld_entry_late hH hB hk hgB hp hpk hq hh hy hX hXp hFX
  refine ⟨fun A _ hA => ?_, fun C hC hCs hXC => ?_⟩
  · unfold State.targetStamp
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => by cases h))]
    unfold State.stamp
    refine le_stamp (fun B : Beacon (Fintype.card V) => B.root = X.root) _ A.blocks ⊤ le_top
      fun e he hroot => ?_
    rcases hA e he with h1 | h1
    · exact hcore e h1 hroot
    · exact hcore (eraseBlock e.1, e.2) h1 hroot
  · have hclean := hH.clean
    have hv := hclean.1
    have hinj := (honestBlocks_coherent hclean).1
    obtain ⟨hpf, hpar⟩ := proposer_frame hk hB.1 hp hpk
    have hPsub := (proposer_store_honest hv hB).2
    obtain ⟨hQC, hCsub⟩ := cast_frame_honest hv hq hh hy
    have hQsub := hQC.trans hCsub
    have hr := reachable_atCut (r := r) (r.2.key B.proposer) i
    refine (extraOld_not_stored hclean hB hk hp hpk hq hh hy hX hXp hFX).2 ?_
    -- the slot-`(k + 1)` block is `B`
    obtain rfl : C = B := by
      have he := slot_succ_tree_unique r hv hk hB.1 hq hh (ht ▸ hB.2) C hC hCs
      rwa [erase_of_tree (hQC hC)] at he
    -- `X` is below `B`'s parent, which is the proposer's walk head
    rcases Relation.ReflTransGen.cases_tail hXC with hXB | ⟨Y, hXY, hYB⟩
    · rw [← hXB] at hXs; omega
    have hR := AC.beacon_mem_of_F (sp := Family.params (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat)))) (Φ := p.frame)
      (deadline_proposer_frame_ok hk hB hp hpk).rooted.1 (AC.walk (Family.params (proposalRead ep r
        i (r.2.key C.proposer) (4 * r.1.ΔAC * (k + 1 : Nat)))) (eraseState (proposalRead ep r i
        (r.2.key C.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame
        (4 * r.1.ΔAC * (k + 1 : Nat)) true).2.1
    have hPf : ∀ Z ∈ p.frame.tree, Z ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree := by
      rw [hpf]
      rintro _ ⟨Z, ⟨hZ, -⟩, rfl⟩
      exact (erase_of_tree hZ).symm ▸ hZ
    replace hR := hPf _ hR
    obtain rfl := hinj (hQsub hYB.1) (hPsub hR) (Option.some.inj (hYB.2.2.symm.trans hpar))
    exact mem_of_anc
      (reachable_anc_of_honest_anc hinj hr hPsub (Goldilocks.Anc.mono hQsub hXY) hR) hR

end Consensus.EpbsGoldilocks

end
