module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Model.Laws

/-! # The setting of an early restored cast, and its viable current-slot block

* `EarlyCast`: an honest slot-`(s + 1)` HEAD cast before `ts (s + 1) + Δ`, a node `P` that is
  comparable with every honest row signed before the cast and above the finalized root of the
  cast's call store `st`, and `P`'s block `Bx`, which `st` does not consider viable.
* `EarlyCast.named_above`: a store block higher than `Bx` that an honest row names extends `Bx`,
  and its PENDING node extends `P`.
* `EarlyCast.viable_current_slot`: `st` has a viable current-slot block above its finalized tip.
  The walk stops at its anchor's beacon or at a beacon of its domain, both below a viable head;
  the early gate makes that beacon current-slot, and the cast store holds no later slot. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- A head walk stops at its start or at a beacon its domain admits as PENDING. -/
private theorem headWalk_stop_of {n : Nat} {Φ : Frame n} (a : Node) (s : Nat)
    (H Vd : Declaration n Node) (Pc : Beacon n → PtcCount n) (dom : Node → Prop)
    (held : Envelope n → Prop) (Q : Beacon n → Prop)
    (hQ : ∀ C ∈ Φ.tree, dom ⟨C.root, .pending⟩ → Q C) :
    ∀ (fuel : Nat) (B : Beacon n) (i : Status), Q B →
      ∃ C, Q C ∧ C.root = (headWalk Φ a s H Pc Vd dom held id fuel B i).root := by
  classical
  intro fuel
  induction fuel with
  | zero => intro B i hB; rw [headWalk]; exact ⟨B, hB, rfl⟩
  | succ k ih =>
    intro B i hB
    rw [headWalk]
    dsimp only
    generalize (if i = .pending then chooseStatus Φ a s B H (Pc B) dom held id Vd else i) = st
    split
    · rename_i h
      exact ih h.choose .pending (hQ _ h.choose_spec.1.1 h.choose_spec.1.2.1)
    · exact ⟨B, hB, rfl⟩

open Classical in
/-- **The voter walk's head is below a viable head** when the finalized tip is in the viable
tree: the anchor is the finalized tip or a live target in the whole-tree domain, and every
further step enters a domain beacon. -/
private theorem walk_head_below_viable {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hinj : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hF : Φ.F ∈ Φ.viableTree Φ.tree) :
    ∃ W ∈ Φ.tree, W ∈ Φ.viableHeads ∧
      Φ.Anc (AC.beacon sp Φ (AC.walk sp A Φ t false).2.1) W := by
  let Q : Beacon sp.n → Prop := fun C => C ∈ Φ.tree ∧ ∃ W ∈ Φ.tree, W ∈ Φ.viableHeads ∧ Φ.Anc C W
  have ofVT : ∀ {S : Set (Beacon sp.n)}, S ⊆ Φ.tree → ∀ C ∈ Φ.viableTree S, Q C := by
    rintro S hS C ⟨hC, -, W, hW, hWv, hCW⟩
    exact ⟨hS hC, W, hS hW, hWv, hCW⟩
  have ofDom : ∀ {A' : State sp.n} {S : Set (Beacon sp.n)}, S ⊆ Φ.tree → ∀ {x : Node} {C},
      C ∈ Φ.tree → C.root = x.root → AC.domain sp A' Φ S x → Q C := by
    intro A' S hS x C hC hCr hd
    obtain ⟨B, hB, hBr, -⟩ := hd
    obtain rfl : B = C := hinj (hS hB.1) hC (hBr.trans hCr.symm)
    exact ofVT hS B hB
  have hQa : ∀ U : State sp.n, Q (AC.beacon sp Φ (AC.anchor sp U Φ t)) := by
    intro U
    rcases AC.anchor_cases (sp := sp) (A := U) (Φ := Φ) (t := t) with h | ⟨l, hl, h⟩
    · rw [h, beacon_of_root sp hinj hF.1 rfl]
      exact ofVT subset_rfl _ hF
    · obtain ⟨_, _, _, _, _, _, _, hd, _⟩ := AC.mem_live hl
      rw [← h]
      obtain ⟨B, hB, hBr, -⟩ := hd
      rw [beacon_of_root sp hinj hB.1 hBr]
      exact ofVT subset_rfl B hB
  have hstop : ∃ C, Q C ∧ C.root = (AC.walk sp A Φ t false).2.1.root := by
    unfold AC.walk
    dsimp only
    refine headWalk_stop_of _ _ _ _ _ _ _ Q ?_ _ _ _ (hQa _)
    intro C hC hd
    rcases hd.1 with ⟨hd, -⟩ | ⟨-, -, -, hd⟩
    · refine ofDom ?_ hC rfl hd
      split
      · exact subset_rfl
      · exact fun _ h => h.1
    · exact ofDom subset_rfl hC rfl hd
  obtain ⟨C, ⟨hC, hCW⟩, hCr⟩ := hstop
  rw [beacon_of_root sp hinj hC hCr]
  exact hCW

/-- **Named entries below a store block.** If every certificate has a row with `G`, the entry of
height `h < h(W)` below `W` is named by such a row. -/
theorem named_entry_of_lt {Pr : Consensus.Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Consensus.Goldilocks.Store Pr ACP} (hr : st.Reachable acp₀) {G : FG.Att Pr.n → Prop}
    (hG : st.CertRows G) {W : NodeBlock Pr ACP} (hW : W ∈ st.tree) {h : Nat} (h1 : 1 ≤ h)
    (hlt : h < (st.σ W.root).h) :
    ∃ N ∈ st.tree, st.Anc N W ∧ (st.σ N.root).h = h ∧ ∃ a, G a ∧ a.T = N.root := by
  obtain ⟨Z, -, hZW, hZh, -, -, a, -, ha, -, haT⟩ := entry_att_of_lt hr hG hW h h1 hlt
  obtain ⟨N, hN, hNW, hNh, hNT⟩ := Goldilocks.Store.entry_at_height _ _ hr hW h1 hlt.le
  refine ⟨N, hN, hNW, hNh, a, ha, haT.trans ?_⟩
  rcases Goldilocks.Anc.total (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1 hZW hNW with h | h
  · exact (Healing.Th_eq_of_anc hr h (by omega)).symm.trans hNT
  · exact (Healing.Th_eq_of_anc hr h (by omega)).trans hNT

/-- Run ancestry from an honest block to a block of a reachable honest store is store ancestry. -/
theorem store_anc_of_runExtends {r : (epbsSystem ep V).Run} (clean : CleanRun r) {y : V} {j : Nat}
    {st : Goldilocks.Store (Family.params (Reads.atCut r y j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r y j))).genesisPayload)
    (hsub : st.tree ⊆ HonestBlocks r) {X Y : Beacon (Fintype.card V)} {a b : Node}
    (hX : X ∈ HonestBlocks r) (hXa : X.root = a.root) (hY : Y ∈ st.tree) (hYb : Y.root = b.root)
    (h : RunExtends r a b) : st.Anc X Y :=
  reachable_anc_of_honest_anc (honestBlocks_root_inj clean) hr hsub
    (honest_anc_of_runExtends clean.1 clean.2 h hX hXa (hsub hY) hYb) hY

/-- **An early restored cast whose store does not hold the protected block as viable.** The honest
HEAD `v` of slot `s + 1` is cast at entry `p` of event `i`, before `ts (s + 1) + Δ`, from the call
store `st`, which holds the block `Bx` of the protected node `P`, but not as a viable block. (When
`Bx` is viable, the walk to `P` needs none of this.) -/
structure EarlyCast (r : (epbsSystem ep V).Run) (b₁ : Time) (v : HeadVote (Fintype.card V))
    (i p s : Nat) (q : Tally (Fintype.card V)) (P : Node) (Bx : Beacon (Fintype.card V))
    (st : Goldilocks.Store (Family.params (Reads.atCut r (r.2.key v.signer) i)).toParams
      (Header (Fintype.card V))) : Prop where
  store : st = fgBeforeCall r (r.2.key v.signer) i p
  tally : q ∈ Reads.talliesAt r (r.2.key v.signer) i
  emitted : q.emittedHead = some v
  cast : HonestHeadAt r (r.2.key v.signer) i p v
  slot : v.slot = s + 1
  restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC
  early : evtTime r i < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC
  /-- Every honest row signed before the cast's event is comparable with `P`. -/
  rows : ∀ row, HonestRow r i row → CompatibleNodes r P ⟨row.T, .pending⟩
  /-- An honest slot-`(s + 1)` cast scores fewer other participants than `H`, whose held ballots
  are honest emissions by `ts s + Δ` above `P`. -/
  scored : ∀ (w : HeadVote (Fintype.card V)) (k : Nat) (qw : Tally (Fintype.card V)),
    qw ∈ Reads.talliesAt r (r.2.key w.signer) k → qw.emittedHead = some w →
    w.slot = s + 1 → r.2.point.HonestAt (r.2.key w.signer) (evtTime r k) →
    ∃ H O : Finset (Fin (Fintype.card V)), O.card < H.card ∧ H ⊆ qw.heads.participants ∧
      qw.heads.participants ⊆ H ∪ O ∧
      ∀ c ∈ qw.heads.held, c.signer ∈ H → ∃ m, EmittedAt r c m ∧
        RunExtends r P c.target ∧ evtTime r m ≤ 4 * r.1.ΔAC * s + r.1.ΔAC
  floor : RunExtends r ⟨st.F.root, .pending⟩ P
  mem : Bx ∈ st.tree
  root : Bx.root = P.root
  notViable : ¬ st.IsViable Bx

namespace EarlyCast

variable {r : (epbsSystem ep V).Run} {b₁ : Time} {v : HeadVote (Fintype.card V)} {i p s : Nat}
  {q : Tally (Fintype.card V)} {P : Node} {Bx : Beacon (Fintype.card V)}
  {st : Goldilocks.Store (Family.params (Reads.atCut r (r.2.key v.signer) i)).toParams
    (Header (Fintype.card V))}

theorem cut (E : EarlyCast r b₁ v i p s q P Bx st) : HonestCut r (r.2.key v.signer) (i + 1) :=
  let ⟨h, hy, _⟩ := honestHeadAt_iff.mp E.cast
  ⟨h, hy⟩

theorem reachable (E : EarlyCast r b₁ v i p s q P Bx st) :
    st.Reachable (epbsAC (Family.params (Reads.atCut r (r.2.key v.signer) i))).genesisPayload :=
  E.store ▸ reachable_fgBeforeCall (r := r) (r.2.key v.signer) i p

theorem honest (E : EarlyCast r b₁ v i p s q P Bx st) (hv : (epbsSystem ep V).Valid r) :
    st.tree ⊆ HonestBlocks r :=
  E.store ▸ fgBeforeCall_honestBlocks hv E.cut.1 E.cut.2

theorem certRows (E : EarlyCast r b₁ v i p s q P Bx st) (clean : CleanRun r)
    (hfail : FaultyShort r) : st.CertRows (HonestRow r i) :=
  E.store ▸ certRows_beforeCall clean hfail E.cut p

theorem time_slot (E : EarlyCast r b₁ v i p s q P Bx st) (hv : (epbsSystem ep V).Valid r) :
    (Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time = s + 1 :=
  (cast_times hv E.tally E.emitted (by have := E.slot; omega)).1.trans E.slot

theorem finalized_anc (E : EarlyCast r b₁ v i p s q P Bx st) (clean : CleanRun r) :
    st.Anc st.F Bx :=
  store_anc_of_runExtends clean E.reachable (E.honest clean.1)
    (E.honest clean.1 (Store.cache_invariants _ _ _ _ E.reachable).1) rfl E.mem E.root E.floor

/-- A store block higher than `Bx` that an honest row names is above `Bx`, and above `P`. -/
theorem named_above (E : EarlyCast r b₁ v i p s q P Bx st) (clean : CleanRun r)
    {N : Beacon (Fintype.card V)} (hN : N ∈ st.tree)
    (hlt : (st.σ Bx.root).h < (st.σ N.root).h) {a : Goldilocks.FG.Att (Fintype.card V)}
    (ha : HonestRow r i a) (haT : a.T = N.root) :
    st.Anc Bx N ∧ RunExtends r P ⟨N.root, .pending⟩ := by
  have hsub := E.honest clean.1
  have h := (E.rows a ha).resolve_right fun h => hlt.not_ge
    (Healing.h_le_of_store_anc E.reachable
      (store_anc_of_runExtends clean E.reachable hsub (hsub hN) haT.symm E.mem E.root h))
  exact ⟨store_anc_of_runExtends clean E.reachable hsub (hsub E.mem) E.root hN haT.symm h,
    haT ▸ h⟩

open Classical FGProjection.RunCuts in
/-- **An early cast's call store has a viable current-slot block above its finalized tip**, when
`Bx` is at least two heights below `hmax`. The `hmax` block extends `Bx` through its named entry
one height above `Bx`, so `st.F` is in the viable tree; the voter walk then stops below a viable
head, at a current-slot beacon (the early gate), and the store holds no later slot. -/
theorem viable_current_slot (E : EarlyCast r b₁ v i p s q P Bx st) (clean : CleanRun r)
    (hfail : FaultyShort r) (hdeep : (st.σ Bx.root).h + 2 ≤ st.hmax) :
    ∃ W ∈ st.tree, st.Anc st.F W ∧ st.IsViable W ∧ W.slot = s + 1 := by
  have hv := clean.1
  let sp := Family.params (Reads.atCut r (r.2.key v.signer) i)
  obtain ⟨hil, hy, e, he, ℓ, hcut, em, hem, hm⟩ := honestHeadAt_iff.mp E.cast
  have hr := E.reachable
  have hinjF : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) st.toFrame.tree :=
    fun _ h _ h' e => (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1.1 h.1 h'.1 e
  have hFst := (Store.cache_invariants _ _ _ _ hr).1
  have hqt : evtTime r i = q.time := (head_cast_sends hv E.tally E.emitted).2.1
  have hcs : sp.slot q.time = s + 1 := E.time_slot hv
  -- the finalized tip is in the viable tree
  obtain ⟨W₀, hW₀, hW₀h⟩ := (Store.cache_invariants _ _ _ st hr).2.2.2.2.2.1
  obtain ⟨N, hN, hNW, hNh, a, ha, haT⟩ := named_entry_of_lt hr (E.certRows clean hfail) hW₀
    (h := (st.σ Bx.root).h + 1) (by omega) (by omega)
  let Φ := eraseFrame st.toFrame
  have hinjΦ : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree := AC.erase_injOn hr
  have hFW₀ := ((E.finalized_anc clean).trans
    (E.named_above clean hN (by omega) ha haT).1).trans hNW
  have hFv : Φ.F ∈ Φ.viableTree Φ.tree :=
    ⟨⟨st.F, ⟨hFst, .refl⟩, rfl⟩, .refl, eraseBlock W₀, ⟨W₀, ⟨hW₀, hFW₀⟩, rfl⟩,
      ⟨W₀, ⟨hW₀, hFW₀, Store.isViable_of_hmax_le hW₀h.ge⟩, rfl⟩,
      anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict .refl hFW₀)⟩
  -- the walk of the cast stops at a current-slot beacon
  obtain ⟨self, A, -, hem', -⟩ := eventLog_head_tally hv (List.mem_of_getElem? he) hcut hem hm
  rw [show eraseFrame ℓ.frame = Φ from congrArg eraseFrame ((acCall_frame_eq_replay he hcut).trans
    (congrArg Goldilocks.Store.toFrame E.store.symm))] at hem'
  have hearly : evtTime r i < sp.ts (sp.slot (evtTime r i)) + sp.Δ := by
    rw [hqt, hcs, ← hqt]
    exact E.early
  have hslotH : (AC.beacon sp Φ (AC.walk sp A Φ (evtTime r i) false).2.1).slot =
      sp.slot (evtTime r i) := by
    unfold AC.tryHead at hem'
    dsimp only at hem'
    split at hem'
    · cases hem'
    have hd := AC.walk_head_beacon (sp := sp) A Φ (evtTime r i) false
    rcases hw : AC.walk sp A Φ (evtTime r i) false with ⟨U, X, d⟩
    rw [hw] at hem' hd
    dsimp only at hem' hd ⊢
    split at hem'
    · cases hem'
    rename_i hgate
    rw [← hd]
    exact Classical.not_not.mp (not_or.mp (not_or.mp (not_and.mp hgate hearly)).2).1
  rw [hqt, hcs, ← hqt] at hslotH
  -- back to the store: a viable block above that beacon has its slot
  obtain ⟨W', hW', hW'v, hHW'⟩ := walk_head_below_viable (A := A) (t := evtTime r i) hinjΦ hFv
  obtain ⟨Bh, hBh, hBhe⟩ := (AC.beacon_mem (sp := sp) (Φ := Φ)
    (AC.walk sp A Φ (evtTime r i) false).2.1).elim id (fun h => h ▸ ⟨st.F, ⟨hFst, .refl⟩, rfl⟩)
  rw [← hBhe] at hHW' hslotH
  obtain ⟨W, hW, hWe, hBhW⟩ := anc_of_anc_erase hinjF hBh hHW'
  obtain ⟨W₂, ⟨hW₂, hFW₂, hW₂v⟩, hW₂e⟩ := hW'v
  obtain rfl : W₂ = W := hinjF ⟨hW₂, hFW₂⟩ hW (root_of_erase (hW₂e.trans hWe.symm))
  have hsub : st.tree ⊆ (Reads.atCut r (r.2.key v.signer) (i + 1)).node.fg.tree :=
    E.store ▸ (fgBeforeCall_tree_bounds (r := r) (r.2.key v.signer) i p).2
  have hN := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key v.signer) (i + 1))).2.1
  have hb : BoundTree st.tree := boundTree_iff.mpr fun C hC P hP =>
    boundTree_iff.mp hN C (hsub hC) P (hsub hP)
  have hle := (castCut_slot_le hv E.tally E.emitted W₂ (hsub hW₂)).trans_eq E.slot
  have hge : Bh.slot ≤ W₂.slot :=
    (AC.slot_lt_of_store_anc hb (Goldilocks.Anc.mono (fun _ h => h.1) hBhW)).elim
      (fun h => (congrArg _ h).le) le_of_lt
  exact ⟨W₂, hW₂, hFW₂, hW₂v, hle.antisymm ((Eq.symm hslotH).trans_le hge)⟩

end EarlyCast

end Consensus.EpbsGoldilocks.Correct

end
