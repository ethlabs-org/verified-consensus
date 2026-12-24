module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredEarlyTimingLow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchorRoute
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredRelayStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredCastAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticCastCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes

/-! # No early restored cast is misled by a late block

Setting: `EarlyCast` with `P`'s block `Bx` two heights below the top of the call store. If the
honestly named entry above `Bx` at the height below the top is neither current-slot nor held by an
honest node by `ts s + 2Δ`, some honest slot-`(s + 1)` cast before `v`'s is above such a *late*
block. The first such cast cannot exist: its anchor is not above a late block, its walk crosses into
a late block only from a viable parent, and such a step needs a current-slot child or a majority. -/

public section

namespace Consensus.EpbsGoldilocks

open Classical in
/-- **No strict majority without the holders.** If every participant is in `H` or `O`, every
member of `H` participates with exactly one held ballot that is not positive, and `|O| < |H|`, the
positive score (with wildcard credit for equivocators) is not a strict majority of the
participants. -/
private theorem declaration_no_majority {n : Nat} {α : Type} {d : Declaration n α} {pos : α → Prop}
    {H O : Finset (Fin n)} (hc : O.card < H.card) (hH : H ⊆ d.participants)
    (hPO : d.participants ⊆ H ∪ O)
    (hone : ∀ i ∈ H, ∀ u ∈ d.held, ∀ u' ∈ d.held, u.signer = i → u'.signer = i → u = u')
    (hneg : ∀ u ∈ d.held, u.signer ∈ H → ¬ pos u.target) :
    ¬ d.participants.card < 2 * d.score pos true := by
  have hs : d.score pos true ≤ (d.participants \ H).card := Finset.card_le_card fun i hi => by
    obtain ⟨hip, hown⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_sdiff.mpr ⟨hip, fun hiH => ?_⟩
    have hle : (d.held.filter fun v => v.signer = i).card ≤ 1 :=
      Finset.card_le_one.mpr fun u hu u' hu' => hone i hiH u (Finset.mem_filter.mp hu).1 u'
        (Finset.mem_filter.mp hu').1 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hu').2
    simp only [hle.not_gt, ↓reduceIte] at hown
    obtain ⟨v, hv, -, hpos⟩ := hown
    obtain ⟨hvh, hvs⟩ := Finset.mem_filter.mp hv
    exact hneg v hvh (hvs ▸ hiH) hpos
  have hO : (d.participants \ H).card ≤ O.card := Finset.card_le_card fun i hi =>
    (Finset.mem_union.mp (hPO (Finset.mem_sdiff.mp hi).1)).resolve_left (Finset.mem_sdiff.mp hi).2
  have := Finset.card_sdiff_add_card_eq_card hH
  omega

open Classical in
/-- **A walk ending above a beacon that its start does not extend crossed into it eligibly.** The
walk descends only to eligible children, so it stepped into `C` from a parent `B'` with `B'` not a
viable head, `C` of the walk's slot, or a strict majority for `C`. -/
private theorem headWalk_crosses {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a : Node}
    {s : Nat} {H V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {C : Beacon n} (hC : C ∈ Φ.tree) (fuel : Nat) (B : Beacon n)
    (i : Status) (hB : B ∈ Φ.tree)
    (hCw : Extends Φ ⟨C.root, .pending⟩ (headWalk Φ a s H P V dom held id fuel B i))
    (hCB : ¬ Φ.Anc C B) :
    ∃ B' ∈ Φ.tree, ∃ st, ChildBinds B' C st ∧ (B' ∉ Φ.viableHeads ∨ C.slot = s ∨
      V.participants.card < 2 * V.score (Extends Φ ⟨C.root, .pending⟩) true) := by
  -- the walk does not stop at a beacon that does not extend `C`
  have here {B : Beacon n} (hB : B ∈ Φ.tree) (hCB : ¬ Φ.Anc C B) {st : Status}
      (h : Extends Φ ⟨C.root, .pending⟩ ⟨B.root, st⟩) : False := by
    obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends hRoot hC h
    exact hCB (hRoot hD hB hDr ▸ hCD)
  induction fuel generalizing B i with
  | zero =>
    unfold headWalk at hCw
    exact (here hB hCB hCw).elim
  | succ k ih =>
    unfold headWalk at hCw
    dsimp only at hCw
    generalize (if i = .pending then chooseStatus Φ a s B H (P B) dom held id V else i) = st at hCw
    split at hCw
    · rename_i hex
      obtain ⟨⟨hC', -, hbind, hgate⟩, -⟩ := hex.choose_spec
      by_cases hin : Φ.Anc C hex.choose
      · rcases hin.cases_tail with h | ⟨Z, hCZ, hZ⟩
        · rw [h] at hbind hgate
          exact ⟨B, hB, _, hbind, hgate⟩
        · obtain rfl : Z = B := hRoot hZ.1 hB (Option.some.inj (hZ.2.2.symm.trans hbind.1))
          exact (hCB hCZ).elim
      · exact ih _ _ hC' hCw hin
    · exact (here hB hCB hCw).elim

open AC in
/-- An emitted HEAD's target is at or below the presented walk head, or the finalized root's
PENDING node. -/
private theorem tryHead_target_below {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A Φ t self).2, ∀ w, e.msg = .head w →
      Extends Φ w.target (walk sp A Φ t false).2.1 ∨ w.target = ⟨Φ.F.root, .pending⟩ := by
  classical
  unfold tryHead
  dsimp only
  split
  · exact fun _ he => (List.not_mem_nil he).elim
  generalize walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  dsimp only
  split
  · exact fun _ he => (List.not_mem_nil he).elim
  split
  · exact fun _ he => (List.not_mem_nil he).elim
  intro e he a ha
  obtain rfl := List.mem_singleton.mp he
  cases ha
  dsimp only
  split
  · exact Or.inl .refl
  · cases hd : Confirmation.deepest Φ _ with
    | none => exact Or.inr rfl
    | some m => exact Or.inl (Confirmation.deepest_spec hd).1.2.1

namespace Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- **A cast above a block its anchor's beacon does not extend crossed into it eligibly**, in the
recorded views: the cast's target is at or below the presented walk head, or the finalized root,
which is below the anchor. -/
private theorem cast_crosses_into (hv : (epbsSystem ep V).Valid r)
    {w : HeadVote (Fintype.card V)} {v : V} {k : Nat} {qw : Tally (Fintype.card V)}
    (hq : qw ∈ Reads.talliesAt r v k) (hqw : qw.emittedHead = some w)
    {a : Node} {d : Node → Prop} (hwd : qw.walkDomain = some (a, d))
    {C : Beacon (Fintype.card V)} (hC : C ∈ qw.frame.tree)
    (hCa : ∀ D ∈ qw.frame.tree, D.root = a.root → ¬ qw.frame.Anc C D)
    (hCw : Extends qw.frame ⟨C.root, .pending⟩ w.target) :
    ∃ B ∈ qw.frame.tree, ∃ st, ChildBinds B C st ∧ (B ∉ qw.frame.viableHeads ∨ C.slot = w.slot ∨
      qw.heads.participants.card <
        2 * qw.heads.score (Extends qw.frame ⟨C.root, .pending⟩) true) := by
  obtain ⟨st, hr, hbt, hf, -⟩ := Family.castStore_in_cut hq hqw
  obtain ⟨A, -, -, hslot, -, -, -, hWI, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq hqw
  obtain ⟨-, ha, hhead⟩ := walk_head_eq hWI hwd
  have hR : Set.InjOn (fun B : Beacon _ => B.root) qw.frame.tree := by
    rw [hf]; exact AC.erase_injOn hr
  have hF : qw.frame.F ∈ qw.frame.tree := by rw [hf]; exact AC.erase_F_mem hr
  have hroot : ∃ B ∈ qw.frame.tree, B.root = a.root := by
    rw [ha]; exact AC.anchor_root (sp := Family.params (Reads.atCut r v k)) hF
  obtain ⟨hb, hbr⟩ := AC.beacon_spec (sp := Family.params (Reads.atCut r v k)) hroot
  rcases tryHead_target_below self e he w hem with h | h
  · rw [hhead] at h
    rw [hslot]
    exact headWalk_crosses hR hC _ _ _ hb (hCw.trans h) (hCa _ hb hbr)
  · have hFa : Extends qw.frame ⟨qw.frame.F.root, .pending⟩ a := by
      rw [hf] at hroot ⊢
      exact AC.erase_anchored hbt a hroot
    obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends hR hC ((h ▸ hCw).trans hFa)
    exact (hCa D hD hDr hCD).elim

/-- `D` is held by an honest node at a cut by `ts s + 2Δ`. -/
def EarlyHeld (r : (epbsSystem ep V).Run) (s : Nat) (D : Beacon (Fintype.card V)) : Prop :=
  ∃ x k, HonestCut r x k ∧ D ∈ (Reads.atCut r x k).node.fg.tree ∧
    r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC

theorem earlyHeld_iff {s : Nat} {D : Beacon (Fintype.card V)} :
    EarlyHeld r s D ↔ ∃ x k, HonestCut r x k ∧ D ∈ (Reads.atCut r x k).node.fg.tree ∧
      r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := Iff.rfl

/-- A **late** block: an honest block strictly above `Bx`, of slot at most `s`, not held early. -/
private def LateBlock (r : (epbsSystem ep V).Run) (s : Nat) (Bx L : Beacon (Fintype.card V)) :
    Prop :=
  Goldilocks.Anc (HonestBlocks r) Bx L ∧ L ≠ Bx ∧ L.slot ≤ s ∧ ¬ EarlyHeld r s L

/-- A **late cast** at event `m`: an honest slot-`(s + 1)` HEAD emitted at `m` whose target is at
or above a late block. -/
private def LateCast (r : (epbsSystem ep V).Run) (s : Nat) (Bx : Beacon (Fintype.card V))
    (m : Nat) : Prop :=
  ∃ w : HeadVote (Fintype.card V), EmittedAt r w m ∧ w.slot = s + 1 ∧
    ∃ L, LateBlock r s Bx L ∧ RunExtends r ⟨L.root, .pending⟩ w.target

/-- The caster of an honest HEAD is honest at the cut after its emission. -/
theorem honestCut_of_emittedAt (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {k : Nat} (h : EmittedAt r a k) : HonestCut r (r.2.key a.signer) (k + 1) := by
  obtain ⟨q, hq, hqa, hh⟩ := emittedAt_iff.mp h
  exact ⟨emittedAt_lt_length hv h, ((head_cast_sends hv hq hqa).2.1.symm ▸ hh :
    r.2.point.HonestAt _ (evtTime r k))⟩

/-- **A late block below an honest HEAD of an early-enough event makes it a late cast.** An
older-slot HEAD's target block, held by its caster by `ts s + Δ`, would hold the late block; a
HEAD of a slot after `s + 1` is emitted after `ts (s + 1) + Δ`. -/
private theorem late_cast_of_supporter (clean : CleanRun r) {s : Nat}
    {Bx L : Beacon (Fintype.card V)} (hL : LateBlock r s Bx L) {b : HeadVote (Fintype.card V)}
    {k : Nat} (hb : EmittedAt r b k) (hkt : evtTime r k < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC)
    (hLb : RunExtends r ⟨L.root, .pending⟩ b.target) : LateCast r s Bx k := by
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hcut := honestCut_of_emittedAt hv hb
  obtain ⟨T, hT, hTr, -⟩ := emitted_target_slot_le hv hb
  have hLT := store_anc_of_runExtends clean
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key b.signer) (k + 1))).1
    (fun _ => honestBlocks_of_cut hv hcut) (hL.1.mem hL.2.1.symm).2 rfl hT hTr hLb
  obtain ⟨lo, hi⟩ := emittedAt_time hv hb
  rcases lt_trichotomy b.slot (s + 1) with h | h | h
  · refine (hL.2.2.2 ⟨_, k + 1, hcut, anc_mem_left hLT hT, hi.trans ?_⟩).elim
    have := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.lt_succ_iff.mp h))
      (show 0 ≤ 4 * r.1.ΔAC by linarith)
    linarith
  · exact ⟨b, hb, h, L, hL, hLb⟩
  · have := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (show 0 ≤ 4 * r.1.ΔAC by linarith)
    change r.2.cutTime (k + 1) < _ at hkt
    push_cast at this hkt
    linarith

/-- **A late block named by an honest row signed before an early-enough event `n` makes an earlier
late cast**: the row's supporting HEAD (`released_row_supporter`). -/
private theorem late_cast_of_row (clean : CleanRun r) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) {n s : Nat} (hn : n < r.2.events.length)
    (hnt : evtTime r n < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC)
    {Bx L : Beacon (Fintype.card V)} (hL : LateBlock r s Bx L)
    {row : Goldilocks.FG.Att (Fintype.card V)} (hrow : HonestRow r n row) (hT : row.T = L.root) :
    ∃ m < n, LateCast r s Bx m := by
  obtain ⟨j, hj, hsign, hjh⟩ := honestRow_iff.1 hrow
  obtain ⟨t, o, hs, ho, hm⟩ := signAt_released hsign
  obtain ⟨b, k, hb, hkj, hext⟩ := released_row_supporter clean hout hs ho hm hjh
  have hk := hkj.trans_lt hj
  exact ⟨k, hk, late_cast_of_supporter clean hL hb
    ((evtTime_mono clean.1 hk.le hn).trans_lt hnt) (hT ▸ hext)⟩

/-- **The first late cast's anchor is not above a late block.** The anchor is below the genesis
PENDING node or below an honest HEAD emitted at an earlier event
(`restored_cast_anchor_provenance`, supplied as `prov`). A late block is strictly above `Bx`, so
not below genesis; below an earlier HEAD it would make that event a late cast. -/
private theorem late_cast_anchor (clean : CleanRun r) {s : Nat}
    {Bx : Beacon (Fintype.card V)} {m : Nat} (hml : m < r.2.events.length)
    (hmt : evtTime r m < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC)
    (hfirst : ∀ m' < m, ¬ LateCast r s Bx m') {a : Node}
    (prov : RunExtends r a ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ (b : HeadVote (Fintype.card V)) (m' : Nat), m' < m ∧ EmittedAt r b m' ∧
        RunExtends r a b.target)
    {L : Beacon (Fintype.card V)} (hL : LateBlock r s Bx L) :
    ¬ RunExtends r ⟨L.root, .pending⟩ a := by
  intro hLa
  rcases prov with hg | ⟨b, m', hm', hb, hab⟩
  · obtain ⟨C, hC, hCr, hLC⟩ := anc_of_runExtends clean.1 clean.2
      (hL.1.mem hL.2.1.symm).2 rfl (hLa.trans hg)
    have bottom {X} (h : Goldilocks.Anc (HonestBlocks r) X C) : X = C := by
      rcases h.cases_tail with h | ⟨Z, -, -, -, h⟩
      · exact h.symm
      · rw [honest_genesis_parentless hC hCr] at h
        cases h
    exact hL.2.1 ((bottom hLC).trans (bottom (hL.1.trans hLC)).symm)
  · exact hfirst m' hm' (late_cast_of_supporter clean hL hb
      ((evtTime_mono clean.1 hm'.le hml).trans_lt hmt) (hLa.trans hab))

variable {T b₀ b₁ : Time} {v : HeadVote (Fintype.card V)} {i p s : Nat}
  {q : Tally (Fintype.card V)} {P : Node} {Bx : Beacon (Fintype.card V)}
  {st : Goldilocks.Store (Family.params (Reads.atCut r (r.2.key v.signer) i)).toParams
    (Header (Fintype.card V))}

/-- **Every block from `Bx` on is viable in the first late cast's store.** The store `stw` of `w`
has `hmax_w ≤ hmax − 1`: a block at `hmax` would need an honestly named entry above `Bx` at
`hmax − 1`, which is not held early (`hnone`), not of `w`'s own slot, and not late, by
minimality. So `B` is at most one height below `hmax_w`, and `stw.J` is below `Bx` when it sits at
that height. -/
private theorem late_parent_viable (E : EarlyCast r b₁ v i p s q P Bx st) (clean : CleanRun r)
    (hfail : FaultyShort r) (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    (hBxh : (st.σ Bx.root).h + 2 = st.hmax)
    (hnone : ∀ Z ∈ st.tree, st.Anc Bx Z → (st.σ Z.root).h + 1 = st.hmax →
      RunExtends r P ⟨Z.root, .pending⟩ → ¬ EarlyHeld r s Z)
    {w : HeadVote (Fintype.card V)} {m : Nat} {qw : Tally (Fintype.card V)}
    (hqw : qw ∈ Reads.talliesAt r (r.2.key w.signer) m) (hqww : qw.emittedHead = some w)
    (hws : w.slot = s + 1) (hwc : HonestCut r (r.2.key w.signer) (m + 1)) (hmi : m < i)
    (hmt : evtTime r m < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC)
    (hfirst : ∀ m' < m, ¬ LateCast r s Bx m')
    {stw : Goldilocks.Store (Family.params (Reads.atCut r (r.2.key w.signer) (m + 1))).toParams
      (Header (Fintype.card V))}
    (hrw : stw.Reachable
      (epbsAC (Family.params (Reads.atCut r (r.2.key w.signer) (m + 1)))).genesisPayload)
    (hsubw : stw.tree ⊆ (Reads.atCut r (r.2.key w.signer) (m + 1)).node.fg.tree)
    {B : Beacon (Fintype.card V)} (hB : B ∈ stw.tree)
    (hBxB : Goldilocks.Anc (HonestBlocks r) Bx B) : stw.IsViable B := by
  have hv := clean.1
  have hinj := honestBlocks_root_inj clean
  have hr := E.reachable
  have hst := E.honest hv
  have hwH : stw.tree ⊆ HonestBlocks r := fun _ h => honestBlocks_of_cut hv hwc (hsubw h)
  have hBx1 := ProtocolBlocks.hj_lt_h hr E.mem
  have hBxBw : stw.Anc Bx B := reachable_anc_of_honest_anc hinj hrw hwH hBxB hB
  have hBxw : Bx ∈ stw.tree := anc_mem_left hBxBw hB
  have hσ {X} (h₁ : X ∈ st.tree) (h₂ : X ∈ stw.tree) : (st.σ X.root).h = (stw.σ X.root).h :=
    congrArg FG.ChainState.h (ProtocolBlocks.σ_eq_of_mem hr hrw hinj hst hwH h₁ h₂)
  have hBxσ := hσ E.mem hBxw
  have hGw := certRows_inEvent clean hfail hwc hrw hsubw
  -- a block named by a row signed before `m` is comparable with `Bx`
  have named {N : Beacon (Fintype.card V)} (hN : N ∈ stw.tree) {a} (ha : HonestRow r m a)
      (haT : a.T = N.root) :
      (RunExtends r P ⟨N.root, .pending⟩ ∧ stw.Anc Bx N) ∨ stw.Anc N Bx := by
    rcases haT ▸ E.rows a (ha.mono hmi.le) with h | h
    · exact Or.inl ⟨h, store_anc_of_runExtends clean hrw hwH (hwH hBxw) E.root hN rfl h⟩
    · exact Or.inr (store_anc_of_runExtends clean hrw hwH (hwH hN) rfl hBxw E.root h)
  have hmaxw : stw.hmax + 1 ≤ st.hmax := by
    by_contra hcon
    obtain ⟨W, hW, hWh⟩ := (Goldilocks.Store.cache_invariants _ _ _ _ hrw).2.2.2.2.2.1
    obtain ⟨N, hN, hNW, hNh, a, ha, haT⟩ := named_entry_of_lt hrw hGw hW (h := st.hmax - 1)
      (by omega) (by omega)
    rcases named hN ha haT with ⟨hPN, hBxN⟩ | h
    swap
    · have := Healing.h_le_of_store_anc hrw h
      omega
    rcases Nat.lt_or_ge s N.slot with hcur | hold
    · -- an entry of the current slot is the top block itself
      have hs := (castCut_slot_le hv hqw hqww W (hsubw hW)).trans_eq hws
      have hN := (AC.nodeChain_iff.mp
        (Family.nodeChain_atCut r (r.2.key w.signer) (m + 1))).2.1
      have hb : BoundTree stw.tree := boundTree_iff.mpr fun X hX Y hY =>
        boundTree_iff.mp hN X (hsubw hX) Y (hsubw hY)
      rcases AC.slot_lt_of_store_anc hb hNW with rfl | h <;> omega
    have hBxNH := Goldilocks.Anc.mono hwH hBxN
    by_cases hNe : EarlyHeld r s N
    · -- an early entry reaches the call store, against `hnone`
      obtain ⟨x, k, hk, hNk, hkt⟩ := id hNe
      have hNst : N ∈ st.tree := by
        have hFN := (Goldilocks.Anc.mono hst (E.finalized_anc clean)).trans hBxNH
        rw [E.store] at hFN ⊢
        exact relay_into_store clean post E.tally E.emitted E.cast E.slot E.restore hk.1 hk.2 hNk
          hkt hFN
      have := hσ hNst hN
      exact hnone N hNst (reachable_anc_of_honest_anc hinj hr hst hBxNH hNst) (by omega) hPN hNe
    · -- a late entry makes an earlier late cast
      obtain ⟨k, hk, hl⟩ := late_cast_of_row clean hout hwc.1 hmt
        ⟨hBxNH, fun h => by subst h; omega, hold, hNe⟩ ha haT
      exact hfirst k hk hl
  have hBh := Healing.h_le_of_store_anc hrw hBxBw
  by_cases hge : stw.hmax ≤ (stw.σ B.root).h
  · exact Or.inl hge
  refine Or.inr ⟨by omega, ?_⟩
  have hjw := ProtocolBlocks.hj_lt_hmax_of_reachable hrw
  by_cases hjlt : stw.hj + 1 < stw.hmax
  · exact Or.inl hjlt
  -- the justification is at `Bx`'s height, and an honest row names it
  rcases ProtocolBlocks.J_self_entry hrw with ⟨-, h0⟩ | ⟨hJh, hJT⟩
  · omega
  have hJw := (Goldilocks.Store.cache_invariants _ _ _ _ hrw).2.1
  obtain ⟨-, -, a, -, ha, -, haT⟩ := ProtocolBlocks.J_honest_att hrw hGw (H := stw.hj - 1)
    (by omega)
  suffices h : stw.Anc stw.J Bx from Or.inr (h.trans hBxBw)
  rcases named hJw ha haT with ⟨-, hBxJ⟩ | h
  · obtain ⟨⟨N, hN, hNr, hNBx, -⟩, -⟩ :=
      Goldilocks.Store.entry_state_of_source _ _ _ stw hrw Bx hBxw
    obtain rfl : N = stw.J := (Goldilocks.Store.accepted_tree _ _ _ stw hrw).2.1.1 hN hJw
      (hNr.trans ((Healing.Th_eq_of_anc hrw hBxJ (by omega)).symm.trans hJT))
    exact hNBx
  · exact h

open Classical in
/-- **There is no first late cast.** Let `C` be a late block below the target of the first late cast
`w`. Its anchor does not extend `C` (`late_cast_anchor`), so the walk crossed into `C` from its
parent `B` (`cast_crosses_into`): `B` is viable, `C` is old-slot, and `C` has no majority, since the
`H` ballots of `scored` are held early, hence not above `C` (`declaration_no_majority`). -/
private theorem late_cast_absurd (E : EarlyCast r b₁ v i p s q P Bx st) (clean : CleanRun r)
    (hfail : FaultyShort r) (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀)
    (post : PostStopService r b₁) (hBxh : (st.σ Bx.root).h + 2 = st.hmax)
    (hnone : ∀ Z ∈ st.tree, st.Anc Bx Z → (st.σ Z.root).h + 1 = st.hmax →
      RunExtends r P ⟨Z.root, .pending⟩ → ¬ EarlyHeld r s Z)
    {m : Nat} (hmi : m < i) (hlate : LateCast r s Bx m)
    (hfirst : ∀ m' < m, ¬ LateCast r s Bx m') : False := by
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hinj := honestBlocks_root_inj clean
  obtain ⟨w, hw, hws, C, hC, hCw⟩ := hlate
  obtain ⟨qw, hqw, hqww, hwh⟩ := emittedAt_iff.mp hw
  have hwc := honestCut_of_emittedAt hv hw
  have hmt := (evtTime_mono hv hmi.le E.cut.1).trans_lt E.early
  have hCH : C ∈ HonestBlocks r := (hC.1.mem hC.2.1.symm).2
  -- the cast store, its frame and its anchor
  obtain ⟨stw, hrw, hbt, hfw, -, hhi, -⟩ := Family.castStore_in_cut hqw hqww
  have hstH : stw.tree ⊆ HonestBlocks r := fun _ hB => honestBlocks_of_cut hv hwc (hhi hB)
  have toRun {x y : Node} (h : Extends qw.frame x y) : RunExtends r x y := by
    rw [hfw] at h
    exact runExtends_of_erase (Φ := stw.toFrame) (fun _ hB => hstH hB.1)
      ⟨_, hstH (Goldilocks.Store.cache_invariants _ _ _ _ hrw).1⟩ h
  obtain ⟨A, -, -, -, -, -, -, hWI, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hqw hqww
  obtain ⟨a, d, hwd⟩ := recorded_domain_exists hWI
  obtain ⟨hV, ha, -⟩ := walk_head_eq hWI hwd
  have hF : qw.frame.F ∈ qw.frame.tree := by rw [hfw]; exact AC.erase_F_mem hrw
  have hAnch (y : Node) (hy : ∃ B ∈ qw.frame.tree, B.root = y.root) :
      Extends qw.frame ⟨qw.frame.F.root, .pending⟩ y := by
    rw [hfw] at hy ⊢
    exact AC.erase_anchored hbt y hy
  have hroot : ∃ B ∈ qw.frame.tree, B.root = a.root := by
    rw [ha]; exact AC.anchor_root (sp := Family.params (Reads.atCut r (r.2.key w.signer) m)) hF
  have hT := tryHead_target_root A qw.frame qw.time self hF e he w hem
  have hCa := late_cast_anchor clean hwc.1 hmt hfirst
    (restored_cast_anchor_provenance clean hfail hout pre post hqw hqww hwh hwd) hC
  -- `C` is in the frame, since it is above the finalized root
  have hFC := (run_extends_total clean (toRun (hAnch _ hT)) hCw).resolve_right fun h =>
    hCa (h.trans (toRun (hAnch _ hroot)))
  have hCf := castFrame_mem_between clean hqw hqww hwc.2 hFC hCw hT
  have hCw' := castFrame_extends_of_run clean hwc.1 hwc.2 hqw hqww hCf hT hCw
  obtain ⟨X, hX, hXr⟩ := hCf
  rw [hfw] at hX
  obtain ⟨C', hC', rfl⟩ := hX
  obtain rfl : C' = C := hinj (hstH hC'.1) hCH hXr
  have hCf : eraseBlock C' ∈ qw.frame.tree := by rw [hfw]; exact ⟨C', hC', rfl⟩
  -- the walk crossed into `C` from its parent
  obtain ⟨X, hX, _, hbind, hgate⟩ := cast_crosses_into hv hqw hqww hwd hCf
    (fun D hD hDr h => hCa (by
      rw [hfw] at hD h
      obtain ⟨D, hD, rfl⟩ := hD
      obtain ⟨D', hD', hDD, hCD⟩ := anc_of_anc_erase (Φ := stw.toFrame)
        (fun _ h _ h' e => hinj (hstH h.1) (hstH h'.1) e) hC' h
      obtain rfl : D' = D := hinj (hstH hD'.1) (hstH hD.1) (root_of_erase hDD)
      have := runExtends_pending_of_anc (honestChildBinds hv clean.2) hCH
        (Goldilocks.Anc.mono (fun _ h => hstH h.1) hCD) a.status
      rwa [show D'.root = a.root from hDr] at this)) hCw'
  rw [hfw] at hX
  obtain ⟨B, hB, rfl⟩ := hX
  have hBxB : Goldilocks.Anc (HonestBlocks r) Bx B := by
    rcases hC.1.cases_tail with h | ⟨Z, hZ, hZC⟩
    · exact (hC.2.1 h).elim
    · exact hinj hZC.1 (hstH hB.1) (Option.some.inj (hZC.2.2.symm.trans hbind.1)) ▸ hZ
  rcases hgate with hnv | hcur | hmaj
  · apply hnv
    rw [hfw]
    refine ⟨B, ⟨hB.1, hB.2, ?_⟩, rfl⟩
    exact late_parent_viable E clean hfail hout post hBxh hnone hqw hqww hws hwc hmi hmt hfirst hrw
      hhi hB.1 hBxB
  · have : C'.slot = w.slot := hcur
    have := hC.2.2.1
    omega
  · obtain ⟨H, O, hc, hHP, hPO, hHb⟩ := E.scored w m qw hqw hqww hws hwc.2
    refine declaration_no_majority hc hHP hPO ?_ ?_ hmaj
    · intro x hx u hu u' hu' hus hus'
      obtain ⟨mu, hmu, -⟩ := hHb u hu (hus ▸ hx)
      obtain ⟨mu', hmu', -⟩ := hHb u' hu' (hus' ▸ hx)
      rw [hV] at hu hu'
      exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) u u' mu mu' hmu hmu'
        (hus.trans hus'.symm) ((views_held_slot hu).1.trans (views_held_slot hu').1.symm)
    · intro u hu hus hpos
      obtain ⟨mu, hmu, -, hmut⟩ := hHb u hu hus
      refine hfirst mu ?_ (late_cast_of_supporter clean hC hmu (by push_cast; linarith)
        (toRun hpos))
      by_contra! hge
      have h := evtTime_mono hv hge (emittedAt_lt_length hv hmu)
      have hlo : 4 * r.1.ΔAC * w.slot ≤ evtTime r m := (emittedAt_time hv hw).1
      rw [hws] at hlo
      push_cast at hlo
      linarith

open Classical in
/-- **An honestly named entry above `Bx` at the height below the top is current-slot or held
early.** From an honest row naming such an entry `N`: `N` itself, or, when `N` is late, some other
one, since otherwise the row makes a late cast before `v`'s, and there is no first one. -/
theorem EarlyCast.held_entry (E : EarlyCast r b₁ v i p s q P Bx st) (clean : CleanRun r)
    (hfail : FaultyShort r) (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀)
    (post : PostStopService r b₁) (hBxh : (st.σ Bx.root).h + 2 = st.hmax)
    {N : Beacon (Fintype.card V)} (hN : N ∈ st.tree) (hNh : (st.σ N.root).h + 1 = st.hmax)
    {a : Goldilocks.FG.Att (Fintype.card V)} (ha : HonestRow r i a) (haT : a.T = N.root) :
    ∃ Z ∈ st.tree, st.Anc Bx Z ∧ (st.σ Z.root).h + 1 = st.hmax ∧
      RunExtends r P ⟨Z.root, .pending⟩ ∧ (Z.slot = s + 1 ∨ EarlyHeld r s Z) := by
  obtain ⟨hBxN, hPN⟩ := E.named_above clean hN (by omega) ha haT
  by_contra hnone
  have hnone' (Z) (hZ : Z ∈ st.tree) (h₁ : st.Anc Bx Z) (h₂ : (st.σ Z.root).h + 1 = st.hmax)
      (h₃ : RunExtends r P ⟨Z.root, .pending⟩) : ¬ (Z.slot = s + 1 ∨ EarlyHeld r s Z) :=
    fun h => hnone ⟨Z, hZ, h₁, h₂, h₃, h⟩
  obtain ⟨hcur, hearly⟩ := not_or.mp (hnone' N hN hBxN hNh hPN)
  have hs : N.slot ≤ s + 1 := (castCut_slot_le clean.1 E.tally E.emitted N
    ((fgBeforeCall_tree_bounds _ i p).2 (E.store ▸ hN))).trans_eq E.slot
  obtain ⟨m, hmi, hl⟩ := late_cast_of_row clean hout E.cut.1 E.early
    ⟨Goldilocks.Anc.mono (E.honest clean.1) hBxN, fun h => by subst h; omega, by omega, hearly⟩
    ha haT
  have hex : ∃ m, LateCast r s Bx m := ⟨m, hl⟩
  exact late_cast_absurd E clean hfail hout pre post hBxh
    (fun Z hZ h₁ h₂ h₃ h => hnone' Z hZ h₁ h₂ h₃ (Or.inr h))
    ((Nat.find_min' hex hl).trans_lt hmi) (Nat.find_spec hex) fun m' h => Nat.find_min hex h

end Correct

end Consensus.EpbsGoldilocks

end
