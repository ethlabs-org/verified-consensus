module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportFollow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastProposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # Honest proposals above the previous slot's votes -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A viable witness in the proposal store supplies the refined frame-or-floor alternative.
Only the non-PENDING case needs the witness's refined ancestry, unless the witness is the
target beacon itself. In that case the target is a viable head, even if it is the floor. -/
theorem proposal_frame_or_floor_of_viable_witness
    (clean : CleanRun r) {i : Nat} {C P W : Beacon (Fintype.card V)}
    (hpos : 0 < C.slot)
    (hcut : HonestCut r (r.2.key C.proposer) i) {x : Node}
    (hP : P ∈ HonestBlocks r) (hPr : P.root = x.root) (hAge : P.slot + 1 < C.slot)
    (hPW : Anc (HonestBlocks r) P W)
    (hOW : x.status ≠ .pending → W = P ∨ RunExtends r x ⟨W.root, .pending⟩)
    (hWitness : let S := (Reads.atCut r (r.2.key C.proposer) i).node.fg
      W ∈ S.tree ∧ S.Anc S.F W ∧ S.IsViable W) :
    let S := (Reads.atCut r (r.2.key C.proposer) i).node.fg
    let Φ := eraseFrame (Goldilocks.Node.frame
      (proposalRead ep r i (r.2.key C.proposer) (slotStart r C.slot)).node)
    RunExtends r x ⟨S.F.root, .pending⟩ ∨
      ∃ D ∈ Φ.viableTree Φ.tree, D.root = x.root ∧ D.slot < C.slot ∧
        (x.status ≠ .pending → D.slot + 1 < C.slot) ∧
        (x.status ≠ .pending → D ∈ Φ.viableHeads ∨
          ∃ E ∈ Φ.viableTree Φ.tree, ChildBinds D E x.status) := by
  let v := r.2.key C.proposer
  let S := (Reads.atCut r v i).node.fg
  dsimp only
  have hs : C.slot - 1 + 1 = C.slot := by omega
  have hfg := proposalRead_fg_eq_atCut r v i (C.slot - 1)
  rw [hs] at hfg
  have hΦ : eraseFrame (Goldilocks.Node.frame
      (proposalRead ep r i (r.2.key C.proposer) (slotStart r C.slot)).node) =
      eraseFrame S.toFrame := congrArg (fun st => eraseFrame st.toFrame) hfg
  rw [hΦ]
  obtain ⟨hW, hFW, hWV⟩ := hWitness
  have hsub := store_subset_honestBlocks clean.1 hcut.1 hcut.2
  have hcoh := honestBlocks_coherent clean
  have hFXW := hFW.mono hsub
  have bind := honestChildBinds clean.1 clean.2
  have hgeo {X Y : Beacon (Fintype.card V)} (h : ParentIn (HonestBlocks r) X Y) :
      X.slot < Y.slot := by
    rcases honestChildBinds_iff.mp bind X h.1 Y h.2.1 h.2.2 with hb | hb <;> exact hb.2.1
  have hx : x = ⟨P.root, x.status⟩ := by rw [hPr]
  let Ψ := eraseFrame S.toFrame
  have inFrame {X : Beacon (Fintype.card V)} (hX : X ∈ S.tree) (hFX : S.Anc S.F X) :
      eraseBlock X ∈ Ψ.tree := ⟨X, ⟨hX, hFX⟩, rfl⟩
  have frameAnc {X Y : Beacon (Fintype.card V)} (hFX : S.Anc S.F X) (hXY : S.Anc X Y) :
      S.toFrame.Anc X Y := by
    induction hXY with
    | refl => exact .refl
    | tail hXY hYZ ih =>
      exact ih.tail ⟨⟨hYZ.1, hFX.trans hXY⟩, ⟨hYZ.2.1, (hFX.trans hXY).tail hYZ⟩, hYZ.2.2⟩
  have hHead : eraseBlock W ∈ Ψ.viableHeads := ⟨W, ⟨hW, hFW, hWV⟩, rfl⟩
  have inViable {X : Beacon (Fintype.card V)} (hFX : Anc (HonestBlocks r) S.F X)
      (hXW : Anc (HonestBlocks r) X W) : eraseBlock X ∈ Ψ.viableTree Ψ.tree := by
    have hXW' := store_anc_of_honest_anc hcoh hsub hXW hW
    have hX := anc_mem_left hXW' hW
    have hFX' := store_anc_of_honest_anc hcoh hsub hFX hX
    exact ⟨inFrame hX hFX', anc_erase (frameAnc .refl hFX'), eraseBlock W, inFrame hW hFW,
      hHead, anc_erase (frameAnc hFX' hXW')⟩
  by_cases hf : P ≠ S.F ∧ Anc (HonestBlocks r) P S.F
  · left
    obtain ⟨hne, hPF⟩ := hf
    by_cases hp : x.status = .pending
    · rw [hx, hp]
      exact runExtends_pending_of_anc bind hP hPF .pending
    rcases hOW hp with rfl | hpath
    · exact (hne (hPF.antisymm hcoh hFXW)).elim
    obtain ⟨G, hG, hE⟩ := runExtends_iff.mp hpath
    have hlt : P.slot < S.F.slot := by
      rcases hPF.cases_tail with he | ⟨Y, hPY, hYF⟩
      · exact (hne he.symm).elim
      · exact (slot_le_of_frame_anc (Φ := ⟨HonestBlocks r, G, ∅⟩) hgeo hPY).trans_lt (hgeo hYF)
    exact runExtends_iff.mpr ⟨G, hG,
      extends_through_pending hcoh.1 hgeo hE hP hPr hlt W (hsub hW) rfl hFXW⟩
  have hFP : Anc (HonestBlocks r) S.F P := by
    rcases hPW.total hcoh hFXW with hPF | hFP
    · by_cases he : P = S.F
      · exact he ▸ .refl
      exact (hf ⟨he, hPF⟩).elim
    · exact hFP
  right
  refine ⟨eraseBlock P, inViable hFP hPW, hPr, by change P.slot < C.slot; omega, ?_, ?_⟩
  · exact fun _ => hAge
  intro hp
  rcases hOW hp with rfl | hpath
  · exact Or.inl hHead
  by_cases hEq : W = P
  · exact Or.inl (hEq ▸ hHead)
  obtain ⟨G, -, hE⟩ := runExtends_iff.mp hpath
  rw [hx] at hE
  have hne : W.root ≠ P.root := fun h => hEq (hcoh.1 (hsub hW) hP h)
  obtain ⟨st, E, hEhon, hb, hst, hEW⟩ := extends_child hcoh.1 hP hE hne
  obtain ⟨W', hW', hWr, hEW'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hcoh.1 hEhon hEW
  obtain rfl : W' = W := hcoh.1 hW' (hsub hW) hWr
  have hFE := hFP.tail ⟨hP, hEhon, hb.1⟩
  exact Or.inr ⟨eraseBlock E, inViable hFE hEW', hst.resolve_left hp ▸ hb⟩

/-- A line-height witness held by an earlier caster is served to the proposal read.
The source is the caster's honest acceptance of the block, not the caster's ballot. -/
theorem proposal_holds_cast_witness {g : Time} {s₀ N M : Nat} {top : Prop}
    {J W : Beacon (Fintype.card V)} (hh : RunHealthy r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i j : Nat} {C : Beacon (Fintype.card V)} (hC : HonestProposal r i C) (hCN : C.slot ≤ N)
    {c : HeadVote (Fintype.card V)} (hc : EmittedAt r c j) (hcs : c.slot + 1 ≤ C.slot)
    (hlo : s₀ ≤ c.slot)
    (hLine : LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J W)
    {p : Nat} (hp : p < (eventLog r (r.2.key c.signer) j).length)
    (hHeld : W ∈ (fgBeforeCall r (r.2.key c.signer) j p).tree) :
    W ∈ (fgBeforeCall r (r.2.key C.proposer) i 0).toFrame.viableHeads := by
  have hv := hh.clean.1
  have hΔ := r.1.ΔAC_pos
  have mono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by linarith only [hΔ])
  have htime : evtTime r i = slotStart r C.slot := by
    simp only [evtTime, Model.Run.cutTime, hC.1.1]; rfl
  have hstep : slotStart r c.slot + 4 * r.1.ΔAC ≤ slotStart r C.slot := by
    have h := mono hcs
    simpa only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one] using h
  have hcl := (mono hlo).trans (emittedAt_time hv hc).1
  have hch := (emittedAt_time hv hc).2
  change evtTime r j ≤ slotStart r c.slot + r.1.ΔAC at hch
  have hil : slotStart r s₀ ≤ evtTime r i := htime.symm ▸ mono (by omega)
  have hih : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC := by
    linarith only [htime, mono hCN, hΔ]
  have hjh : evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC := by
    linarith only [hch, htime, hstep, hih, hΔ]
  have hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i) := fun hf =>
    hC.2 (r.2.point.faultyAt_mono (htime.trans_le (le_add_of_nonneg_right hΔ.le)) hf)
  obtain ⟨p', e, he, -⟩ := proposal_call_logged hC.1 (by omega)
  have h0 := (Nat.zero_le p').trans_lt (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨q, hq, hqc, hhon⟩ := emittedAt_iff.mp hc
  have hx := (head_cast_sends hv hq hqc).2.1 ▸ hhon
  obtain ⟨hHeight, hTop⟩ := lineHeight_iff.mp hLine _ _ _ hp hx hcl hjh hHeld
  have hV := isViable_of_frameWindow hW hh.clean hp hx hcl hjh hHeld hHeight hTop
  rcases callStore_accept_source hv hp hx hHeld with hgen | ⟨k, hk, hacc, hkj⟩
  · have hMem : W ∈ (fgBeforeCall r (r.2.key C.proposer) i 0).tree := by
      rw [hgen]
      exact ProtocolBlocks.genesis_mem (reachable_fgBeforeCall (r := r) (r.2.key C.proposer) i 0)
    exact ⟨hMem, (fgAtCall_of_frameWindow hW hh.clean hLine
      hh.healthy.certsAgree h0 hy hil hih hMem).2.2.1,
      isViable_transfer_of_frameWindow hW hh.clean hp h0 hx hy hcl hjh hil hih hHeld hMem hV⟩
  have hdl : max (evtTime r k) (max g 0) + r.1.ΔAC ≤ evtTime r i := by
    rcases max_cases (evtTime r k) (max g 0) with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he]; linarith only [hkj, hch, htime, hstep, hΔ]
    · rw [he]; linarith only [hg, hil, hΔ]
  exact rooted_viable_at_close_of_service hW hh hp h0 hx hy hcl hjh hil hih hHeld hV
    hnet hk (Or.inl hacc) hih hdl

open Classical in
/-- Carry the refined previous-slot ballot line into a warm proposal. A target already below
the proposer floor needs no walk; otherwise, the frame geometry must give a viable target
(with a status-binding child if needed). The carried line then puts the ballot targets above
the proposer floor. -/
theorem proposal_above_of_prevSlot_votes_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)}
    (hh : RunHealthy r g) (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : HonestProposal r i C)
    (hwarm : s₀ + 2 * ep.k ≤ C.slot) (hCN : C.slot ≤ N) {x : Node}
    (habove : ∀ a j, EmittedAt r a j → C.slot - 1 ≤ a.slot →
      r.2.cutTime (j + 1) ≤ slotStart r C.slot → RunExtends r x a.target)
    (hgeometry :
      let S := (Reads.atCut r (r.2.key C.proposer) i).node.fg
      let Φ := eraseFrame (Goldilocks.Node.frame
        (proposalRead ep r i (r.2.key C.proposer) (slotStart r C.slot)).node)
      RunExtends r x ⟨S.F.root, .pending⟩ ∨
      ∃ D ∈ Φ.viableTree Φ.tree, D.root = x.root ∧ D.slot < C.slot ∧
        (x.status ≠ .pending → D.slot + 1 < C.slot) ∧
        (x.status ≠ .pending → D ∈ Φ.viableHeads ∨
          ∃ E ∈ Φ.viableTree Φ.tree, ChildBinds D E x.status)) :
    RunExtends r x ⟨C.root, .pending⟩ := by
  have hv := hh.clean.1
  have hnc := hh.clean.2
  have hΔ := r.1.ΔAC_pos
  have hk := ep.two_le_k
  let s := C.slot - 1
  let v := r.2.key C.proposer
  let _ : Nonempty V := ⟨v⟩
  have hs : C.slot = s + 1 := by dsimp [s]; omega
  have hs₀ : s₀ ≤ s - 1 := by dsimp [s]; omega
  have hpos : 0 < C.slot := by omega
  have hmono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by linarith only [hΔ])
  have hg1 : g ≤ slotStart r (s - 1) := by
    linarith only [hg, le_max_left g 0, hmono hs₀, hΔ]
  have hgs := hg1.trans (hmono (Nat.sub_le s 1))
  have hit : evtTime r i = slotStart r C.slot := by
    simp only [evtTime, Model.Run.cutTime, hC.1.1]
    rfl
  have hstep : slotStart r C.slot = slotStart r s + 4 * r.1.ΔAC := by
    conv_lhs => rw [hs]
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hhi : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC := by
    rw [hit]; linarith only [hmono hCN, hΔ]
  have hdeadline : slotStart r s + 3 * r.1.ΔAC ≤ slotStart r N + 2 * r.1.ΔAC := by
    linarith only [hhi, hit, hstep, hΔ]
  have hy : r.2.point.HonestAt v (evtTime r i) := fun hf =>
    hC.2 (r.2.point.faultyAt_mono (hit.trans_le (le_add_of_nonneg_right hΔ.le)) hf)
  obtain ⟨p, e, he, -⟩ := proposal_call_logged hC.1 hpos
  have hp := (List.getElem?_eq_some_iff.mp he).1
  have hcall := isCall_of_log_index hp
  have hcut : HonestCut r v i := ⟨hcall.1.le, fun hf =>
    hy (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ i) hcall.1) hf)⟩
  have hCH := honestProposal_mem_honestBlocks hv hnc hC hpos
  have hsub := store_subset_honestBlocks hv hcut.1 hcut.2
  rcases hgeometry with hfloor | ⟨D, hD, hDr, hDs, hDst, hTop⟩
  · have hlo := hmono (show s₀ ≤ C.slot by omega)
    have hzero : 0 < (eventLog r v i).length := (Nat.zero_le p).trans_lt hp
    have hFC := proposal_floor_of_window hW hh hC hlo (hit ▸ hhi) hzero hy (hit.symm ▸ hlo) hhi
    have hS := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
    have hFH := hsub (Store.cache_invariants _ _ _ _ hS).1
    simp only [fgBeforeCall, List.take_zero, List.foldl_nil] at hFC
    exact runExtends_trans hfloor
      (runExtends_pending_of_anc (honestChildBinds hv hnc) hFH hFC .pending)
  have htimely {a j} (ha : EmittedAt r a j) (has : a.slot = s) :
      r.2.cutTime (j + 1) ≤ slotStart r C.slot := by
    have ht := (emittedAt_time hv ha).2
    rw [has] at ht
    change r.2.cutTime (j + 1) ≤ slotStart r s + r.1.ΔAC at ht
    linarith only [ht, hstep, hΔ]
  have hFB : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Anc (HonestBlocks r) (Reads.atCut r v i).node.fg.F B := by
    intro a j ha has _ B hB hBr
    have hfg := proposalRead_fg_eq_atCut r v i s
    rw [← hs] at hfg
    have hD' := hD.1
    change D ∈ (eraseFrame (proposalRead ep r i v (slotStart r C.slot)).node.fg.toFrame).tree at hD'
    rw [hfg] at hD'
    obtain ⟨R, ⟨hR, hFR⟩, rfl⟩ := hD'
    have hinj := (honestBlocks_coherent hh.clean).1
    obtain ⟨F, -, hE⟩ := runExtends_iff.mp (habove a j ha has.ge (htimely ha has))
    have hRr : R.root = x.root := hDr
    have hx : x = ⟨R.root, x.status⟩ := by rw [hRr]
    rw [hx] at hE
    obtain ⟨B', hB', hB'r, hRB⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hinj (hsub hR) hE
    exact (hFR.mono hsub).trans (hinj hB' hB (hB'r.trans hBr.symm) ▸ hRB)
  have hcast := honest_seat_casts hv hb hh.healthy.awake s (by dsimp [s]; omega) hg1 hdeadline
  have hhalf := committeeHonestHalf_of_healthy_gst hv hh.healthy hgs
  have hsh : slotStart r s ≤ r.2.horizon := by linarith only [hdeadline, hb, hΔ]
  have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
    rw [min_comm]; exact (show r.2.ExecutionValid from hv).selValid (.c1 s)
  have hbad := committeeHonestHalf_iff.mp hhalf s le_rfl hsh
  obtain ⟨k, hk, hkh⟩ : ∃ k ∈ r.2.sel (.c1 s),
      r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    by_contra! h
    have heq : ((r.2.sel (.c1 s)).filter fun k =>
        ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) = r.2.sel (.c1 s) :=
      Finset.filter_eq_self.mpr h
    rw [heq, ← hcard] at hbad
    omega
  obtain ⟨a, j, ha, -, has⟩ := hcast k hk hkh
  have hDom := proposerDomain_of_viable hv hnc (relayed_of_valid hh.clean.1).1
    (relayed_of_valid hh.clean.1).2 hnet hh.healthy
    hC.1 hpos hy hcall hhi hgs ha has (habove a j ha has.ge (htimely ha has)) hD hDr.symm hTop
  exact runExtends_of_proposerStatusCover hv hnc hC.1 hpos hCH hcut
    (proposerStatusCover_of_casts hv hnc hnet hC.1 hs hy hcall hhi
      (restarts_le_of_healthy hv hh.healthy hgs v i) hgs hhalf hcast hFB
      (fun _ _ ha _ _ _ => emitted_target_shape hv hnc ha)
      ⟨D, hD.1, hDr, hDs, hDst⟩ habove hDom)

end Consensus.EpbsGoldilocks
