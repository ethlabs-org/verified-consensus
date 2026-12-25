module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Regime
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticBase
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ViableLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticPremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

/-! # The optimistic window along a run

The window invariant (`baseWin_step`) holds at the last cut before the slot starts: the locks are
comparable with `x` there (O1, a premise), and no vote of the slot is pooled yet, so the batch is
not full. It is carried to a read at a time `u` of the slot's first two delays, where a full batch
gives the confirmation and a fast lock of the slot at or above `x` (`window_read`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

/-- Full views ignore the erasure of the frame's payment evidence. -/
theorem headView_eraseFrame {n : Nat} (A : State n) (Φ : Frame n) (s : Nat)
    (cut : Goldilocks.AC.ETime) : A.headView (eraseFrame Φ) s cut = A.headView Φ s cut := by
  classical
  have h : A.headStamp (eraseFrame Φ) = A.headStamp Φ := by
    funext v
    unfold State.headStamp
    have hc : (∃ B ∈ (eraseFrame Φ).tree, B.root = v.target.root ∧ B.slot ≤ v.slot ∧
        (B.slot = v.slot → v.target.status = .pending)) ↔
        ∃ B ∈ Φ.tree, B.root = v.target.root ∧ B.slot ≤ v.slot ∧
          (B.slot = v.slot → v.target.status = .pending) := by
      constructor
      · rintro ⟨_, ⟨B, hB, rfl⟩, h⟩
        exact ⟨B, hB, h⟩
      · rintro ⟨B, hB, h⟩
        exact ⟨eraseBlock B, ⟨B, hB, rfl⟩, h⟩
    simp only [hc]
  unfold State.headView
  rw [h]

/-- **A full batch from the votes in the reader's view.** -/
theorem fullBatch_of_votes {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {s : Nat} {Hn : Finset (Fin sp.n)}
    (h : ∀ k ∈ Hn, ∃ a : HeadVote sp.n, a.signer = k ∧ a ∈ (A.headView Φ s ⊤).support) :
    AC.FullBatch (eraseFrame Φ) s Hn A :=
  AC.fullBatch_iff.mpr fun k hk => by
    obtain ⟨a, hs, ha⟩ := h k hk
    exact ⟨a, by rw [headView_eraseFrame]; exact ha, hs⟩

section Run

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

private theorem cutTime_endCut_le {u : Time}
    (h : ((epbsSystem ep V).trace r).endCut u ≠ 0) :
    r.2.cutTime (((epbsSystem ep V).trace r).endCut u) ≤ u :=
  Nat.findGreatest_of_ne_zero rfl h

/-- **No vote of slot `s` is pooled before the slot starts.** -/
theorem no_slot_vote_before (hv : (epbsSystem ep V).Valid r) (v : V) {s i : Nat}
    (hi : ∀ e < i, evtTime r e < (Family.params (Reads.atCut r v i)).ts s)
    {a : HeadVote (Fintype.card V)} {w : Time} (ha : (a, w) ∈ (Reads.atCut r v i).node.ac.heads) :
    a.slot < s := by
  obtain ⟨-, hslot, hstamp⟩ := Family.poolInv_iff.mp (Family.poolInv hv v i)
  obtain ⟨hw0, hle⟩ := Family.slotOk_iff.mp hslot _ ha
  obtain ⟨e, he, -, hwe⟩ := hstamp _ ha
  have hw : w < (Family.params (Reads.atCut r v i)).ts s := lt_of_le_of_lt hwe (hi e he)
  have hsl : (Family.params (Reads.atCut r v i)).slot w < s := by
    have hd := Consensus.ProtocolBlocks.four_delta_pos (Family.params (Reads.atCut r v i))
    have he := Consensus.ProtocolBlocks.slot_eq (Family.params (Reads.atCut r v i)) hw0
    simp only [Goldilocks.AC.ACParams.ts] at hw
    have : (((Family.params (Reads.atCut r v i)).slot w : Nat) : Int) < s := by
      rw [he]
      exact Int.ediv_lt_of_lt_mul hd (by linarith)
    exact_mod_cast this
  exact lt_of_le_of_lt hle hsl

/-- **The window's read is on the confirmed chain.** At a read whose store holds `B` above its
finalized tip, with every lock on `⟨B, st⟩`'s line, the confirmation and a fast lock of a slot at
least the read's slot store paths above it, and `⟨B, st⟩` in the read frame's domain, `B` is on the
reader's confirmed chain with a status refining `st`. -/
theorem onChain_of_window {v : V} {u : Time} {B : Beacon (Fintype.card V)} {st : Status} {s : Nat}
    (hB : B ∈ (localAt ep r v u).node.fg.tree)
    (hFB : (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F B)
    (hl : AC.LocksLine (eraseFrame (Goldilocks.Node.frame (localAt ep r v u).node)) ⟨B.root, st⟩
      s (localAt ep r v u).node.ac)
    (hlat : LocalExtends (localAt ep r v u) ⟨B.root, st⟩
      (localAt ep r v u).node.ac.latestConfirmed)
    (hlock : ∃ l ∈ (localAt ep r v u).node.ac.locks, l.fast = true ∧ l.slot = s ∧ s ≤ l.expiry ∧
      LocalExtends (localAt ep r v u) ⟨B.root, st⟩ l.target)
    (hslot : (Family.params (localAt ep r v u)).slot (localAt ep r v u).time = s)
    (hDomU : AC.domain (Family.params (localAt ep r v u)) (localAt ep r v u).node.ac
      (Goldilocks.Node.frame (localAt ep r v u).node)
      (Goldilocks.Node.frame (localAt ep r v u).node).tree ⟨B.root, st⟩) :
    ∃ observed, (st = .pending ∨ st = observed) ∧ OnChain ep r .confirmed v u B observed := by
  set L := localAt ep r v u with hL
  have hn := Family.nodeChain_atCut r v (((epbsSystem ep V).trace r).endCut u)
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp hn
  have hacc := Goldilocks.Store.accepted_tree _ _ _ L.node.fg hr
  have hTree : (Goldilocks.Node.frame L.node).tree.Finite :=
    hacc.1.subset fun _ h => h.1
  have hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root)
      (Goldilocks.Node.frame L.node).tree := fun _ h₁ _ h₂ he => hacc.2.1.1 h₁.1 h₂.1 he
  have hBΦ : B ∈ (Goldilocks.Node.frame L.node).tree := ⟨hB, hFB⟩
  have hFΦ : (Goldilocks.Node.frame L.node).F ∈ (Goldilocks.Node.frame L.node).tree :=
    ⟨(Goldilocks.Store.cache_invariants _ _ _ L.node.fg hr).1, .refl⟩
  have hxT : ∃ C ∈ (Goldilocks.Node.frame L.node).tree, C.root = (⟨B.root, st⟩ : Node).root :=
    ⟨B, hBΦ, rfl⟩
  have toΦ : ∀ {y : Node}, LocalExtends L ⟨B.root, st⟩ y →
      Extends (Goldilocks.Node.frame L.node) ⟨B.root, st⟩ y := fun h =>
    extends_of_erase subset_rfl (extends_erase_of_local hr h hB rfl hFB)
  have hcomp : ∀ l ∈ AC.live (Family.params L) L.node.ac (Goldilocks.Node.frame L.node) L.time,
      Extends (Goldilocks.Node.frame L.node) ⟨B.root, st⟩ l.target ∨
        Extends (Goldilocks.Node.frame L.node) l.target ⟨B.root, st⟩ := by
    intro l hlv
    obtain ⟨l₀, h₀, he, ⟨C, hC, hCr⟩, -, -, -, -, hx⟩ := AC.mem_live hlv
    have h₀c := AC.locksIn_iff.mp hl l₀ h₀ (hslot ▸ he) ⟨eraseBlock C, ⟨C, hC, rfl⟩, hCr⟩
    have h₀c' : Extends (Goldilocks.Node.frame L.node) ⟨B.root, st⟩ l₀.target ∨
        Extends (Goldilocks.Node.frame L.node) l₀.target ⟨B.root, st⟩ :=
      h₀c.imp (extends_of_erase subset_rfl) (extends_of_erase subset_rfl)
    exact comparable_of_extends hRoot h₀c' hx
  obtain ⟨l₀, h₀, -, -, he₀, hx₀⟩ := hlock
  obtain ⟨l, hlv, -, -, -, hxl⟩ := AC.exists_live (t := L.time) hTree hRoot h₀ (hslot.trans_le he₀)
    (root_of_extends hxT (toΦ hx₀)) hDomU (toΦ hx₀)
  refine onChain_of_record_and_anchor ⟨hFΦ, hBΦ, ?_, toΦ hlat,
    AC.extends_anchor hTree hRoot hcomp hlv hxl⟩
  exact anchored_of_bound (Φ := Goldilocks.Node.frame L.node)
    (fun C (hC : C ∈ L.node.fg.tree ∧ L.node.fg.Anc L.node.fg.F C) =>
      Goldilocks.Anc.restrict .refl hC.2)
    (boundTree_iff.mpr fun C (hC : C ∈ L.node.fg.tree ∧ L.node.fg.Anc L.node.fg.F C) Q
      (hQ : Q ∈ L.node.fg.tree ∧ L.node.fg.Anc L.node.fg.F Q) hp =>
        boundTree_iff.mp hb C hC.1 Q hQ.1 hp) hxT

/-- **`b`'s PENDING node is in the domain** of every reachable store inside an honest read store
holding `b` above its finalized tip, after a line reset (`viableHead_of_line`), in the store's
frame and in its erased frame. -/
theorem pending_domain_of_line (hv : (epbsSystem ep V).Valid r) {g a : Time} {u : Nat}
    {z : Time}
    (hD : DrainedFrom r g rh a u z) {b : Beacon (Fintype.card V)} {v : V} {k : Nat}
    (hvk : HonestCut r v k) (hTL : HonestTargetsOnLineBefore r (resetCut r g) rh b k)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hh : rh + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    (hslot : ∀ Y ∈ (Reads.atCut r v k).node.fg.tree, Y.slot ≤ b.slot + 1)
    (L : Family.Local ep (Model.pubOf r.1))
    (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V)))
    (hst : st.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hT : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hx : ∃ X ∈ st.tree, X.root = b.root ∧ st.Anc st.F X) (A' : State (Fintype.card V)) :
    AC.domain (Family.params L) A' st.toFrame st.toFrame.tree ⟨b.root, .pending⟩ ∧
      AC.domain (Family.params L) A' (eraseFrame st.toFrame) (eraseFrame st.toFrame).tree
        ⟨b.root, .pending⟩ := by
  obtain ⟨hX, hFX, hXh, hXv⟩ := viableHead_of_line hv hD hvk hTL hbk hh hslot L st hst hT hx
  have frame_anc : ∀ {Y : Beacon (Fintype.card V)}, st.Anc st.F Y →
      st.toFrame.Anc st.toFrame.F Y := by
    intro Y h
    induction h with
    | refl => exact .refl
    | @tail Y C hFY hYC ih =>
      exact ih.tail ⟨⟨hYC.1, hFY⟩, ⟨hYC.2.1, hFY.tail hYC⟩, hYC.2.2⟩
  have hbt : b ∈ st.toFrame.tree := ⟨hX, hFX⟩
  have hXt : eraseBlock b ∈ (eraseFrame st.toFrame).tree := ⟨b, hbt, rfl⟩
  exact ⟨⟨b, ⟨hbt, frame_anc hFX, b, hbt, hXh, .refl⟩, rfl, Or.inl rfl⟩,
    ⟨eraseBlock b, ⟨hXt, anc_erase (frame_anc hFX), eraseBlock b, hXt, hXv, .refl⟩, rfl,
      Or.inl rfl⟩⟩

/-- **O1 from its fast and slow parts.** A lock unexpired at slot `s` is of slot at least
`s - k` (`lockExpiry_atCut`), so the reader's locks at a cut are comparable with `x` when its fast
locks of slot at least `s - k` are, and its slow locks unexpired at `s` are. -/
theorem lockComparable_of_parts (v : V) (x : Node) (s : Nat)
    (seats F : Finset (Fin (Fintype.card V))) (i : Nat)
    (hfast : ∀ l ∈ (Reads.atCut r v i).node.ac.locks, l.fast = true →
      s - (Family.params (Reads.atCut r v i)).k ≤ l.slot → NodesComparable r x l.target)
    (hslow : ∀ l ∈ (Reads.atCut r v i).node.ac.locks, l.fast = false → s ≤ l.expiry →
      NodesComparable r x l.target) :
    LockComparable r x s seats F (Reads.atCut r v i) := by
  refine lockComparable_iff.mpr fun _ _ _ => AC.locksIn_iff.mpr fun l hl he _ => ?_
  cases hf : l.fast with
  | true =>
    have := Family.lockExpiry_atCut r v i l hl
    exact hfast l hl hf (by omega)
  | false => exact hslow l hl hf he

/-- **The slot's HEAD committee has `committeeSize` seats** on a valid run (the selection is
admitted, `selection`'s `.sized headSeats`). -/
theorem sel_c1_card (hv : (epbsSystem ep V).Valid r) (s : Nat)
    (L : Family.Local ep (Model.pubOf r.1)) :
    (r.2.sel (.c1 s)).card = (Family.params L).committeeSize := by
  have h : (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) :=
    (hv : r.2.ExecutionValid).selValid (.c1 s)
  rw [h, min_comm]
  rfl

open Classical in
/-- **Fewer than a quarter of the slot's seats are faulty at `τ`** under the Healthy batch's
fault bound at the horizon, for `τ` up to the horizon. -/
theorem honestSeats_fault {s : Nat} (hfb : HeadFaultBound ep r s 4 r.2.horizon) {τ : Time}
    (hτ : τ ≤ r.2.horizon) :
    4 * (r.2.sel (.c1 s) \ (r.2.sel (.c1 s)).filter
      (fun k => r.2.point.HonestAt (r.2.key k) τ)).card < (r.2.sel (.c1 s)).card := by
  classical
  have hsub : (r.2.sel (.c1 s) \ (r.2.sel (.c1 s)).filter
      (fun k => r.2.point.HonestAt (r.2.key k) τ)).map r.2.key.toEmbedding ⊆
      (r.2.sel (.c1 s)).map r.2.key.toEmbedding ∩ r.2.point.faultyAt r.2.horizon := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hks, hkh⟩ := Finset.mem_sdiff.mp hk
    refine Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ hks, ?_⟩
    have hf : r.2.key k ∈ r.2.point.faultyAt τ := by
      by_contra h
      exact hkh (Finset.mem_filter.mpr ⟨hks, h⟩)
    exact r.2.point.faultyAt_mono hτ hf
  have hle := Finset.card_le_card hsub
  rw [Finset.card_map] at hle
  have hfb' : 4 * ((r.2.sel (.c1 s)).map r.2.key.toEmbedding ∩
      r.2.point.faultyAt r.2.horizon).card < ((r.2.sel (.c1 s)).map r.2.key.toEmbedding).card :=
    hfb
  rw [Finset.card_map] at hfb'
  omega

/-- A vote in the full view names a target rooted in the frame. -/
theorem root_of_support {n : Nat} {A : State n} {Φ : Frame n} {s : Nat} {a : HeadVote n}
    (ha : a ∈ (A.headView Φ s ⊤).support) : ∃ B ∈ Φ.tree, B.root = a.target.root := by
  classical
  have h := (mem_headView_top_support.mp ha).2
  unfold State.headStamp at h
  split at h
  · obtain ⟨B, hB, hr, -⟩ := ‹∃ B ∈ Φ.tree, _›
    exact ⟨B, hB, hr⟩
  · exact absurd h (lt_irrefl _)

end Run

end Consensus.EpbsGoldilocks

end
