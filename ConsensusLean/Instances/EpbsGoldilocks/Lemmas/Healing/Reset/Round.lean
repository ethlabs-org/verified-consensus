module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Rise
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ParentQuorum
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp

public section

/-! # One round of the reset rise

Under a constant frame, a warm honest proposal is below every reader's justified cache
(stock `HealingRounds.lean:report_kind_of_warm_at_of_healing`, leaf 9), and a later honest
proposal a full FG timeout after it is one height above it in its proposer's store
(stock `HealingRounds.lean:round_of_warm_at_of_healing`, leaf 11). -/

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks

/-- An accepted block call leaves its block held in the store right after the call. -/
theorem mem_fgBeforeCall_of_accepted {y : V} {i p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))} {B : Beacon (Fintype.card V)}
    (he : (eventLog r y i)[p]? = some e) (hb : e.cut = .fg (.block B true)) :
    B ∈ (fgBeforeCall r y i (p + 1)).tree := by
  obtain ⟨-, -, -, -, -, -, hbl, -, -⟩ :=
    Store.onBlock_fields (fgBeforeCall_of_accepted_block he hb)
  change (fgBeforeCall r y i (p + 1)).blocks B.root = some B
  rw [hbl, Function.update_self]
  rfl

/-- **A followed report**: `y` reports a raw source `R` above the proposal `B`, between the start of
`B`'s slot and its close, and every later honest proposal by slot `N` extends `R`. -/
private def FollowedReport (r : (epbsSystem ep V).Run) (N : Nat) (B : Beacon (Fintype.card V))
    (y : V) : Prop :=
  ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
    R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
    evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧ Anc (HonestBlocks r) B R ∧
    ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
      ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
        e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
      slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
      ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧ Anc (HonestBlocks r) R D

/-- **The own height `h` of an honest proposal `B`**: `B`'s height in its proposer's store right
after its acceptance at event `i`, at least `hmax - 1` and above `hj` of the store before it. -/
private def OwnHeight (r : (epbsSystem ep V).Run) (i : Nat) (B : Beacon (Fintype.card V))
    (h : Nat) : Prop :=
  let y := r.2.key B.proposer
  AcceptAt r y i B ∧ ∃ p < (eventLog r y i).length, B ∈ (fgBeforeCall r y i (p + 1)).tree ∧
    ((fgBeforeCall r y i (p + 1)).σ B.root).h = h ∧
    (fgBeforeCall r y i p).hmax - 1 ≤ h ∧ (fgBeforeCall r y i p).hj < h

/-- Every honest proposal of a healthy run has an own height. -/
private theorem exists_ownHeight {g : Time} (hrun : RunHealthy r g) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) : ∃ h, OwnHeight r i B h := by
  obtain ⟨p, e, -, he, hc, -, h1, h2⟩ := own_proposal_height_index_of_healthy hrun hB
  have hp := (List.getElem?_eq_some_iff.mp he).1
  exact ⟨_, ⟨(isCall_of_log_index hp).1, e, List.mem_of_getElem? he, hc⟩, p, hp,
    mem_fgBeforeCall_of_accepted he hc, rfl, h1, h2⟩

/-- The proposer of an honest proposal is honest at the event that proposes it. -/
private theorem proposer_honestAt {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) :=
  fun hf => hB.2 (r.2.faultyAt_mono
    ((proposed_evtTime hB.1).trans_le (le_add_of_nonneg_right r.1.ΔAC_pos.le)) hf)

/-- Every honest store that holds the proposal has it at its own height. -/
private theorem OwnHeight.eq {i h : Nat} {B : Beacon (Fintype.card V)} (hBh : OwnHeight r i B h)
    (hclean : CleanRun r) (hB : HonestProposal r i B) {y : V} {j q : Nat}
    (hj : j < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r j))
    (hBy : B ∈ (fgBeforeCall r y j q).tree) : ((fgBeforeCall r y j q).σ B.root).h = h := by
  obtain ⟨hacc, p, -, hBp, rfl, -⟩ := hBh
  rw [ProtocolBlocks.σ_eq_of_mem (reachable_fgBeforeCall (r := r) y j q)
    (reachable_fgBeforeCall (r := r) _ i (p + 1)) (honestBlocks_coherent hclean).1
    (fgBeforeCall_honestBlocks hclean.1 hj hy)
    (fgBeforeCall_honestBlocks hclean.1 hacc.1 (proposer_honestAt hB)) hBy hBp]

/-- **Leaf 9.** In a constant frame, an honest proposal's own height is above the justified cache
of every honest call in the frame: either the frame is a top frame and both caches sit at `M - 1`,
or the cache is at most `M - 2`. -/
private theorem hj_lt_of_frame {lo hi : Time} {M : Nat} {top : Prop} {J : Beacon (Fintype.card V)}
    (hW : FrameWindow r lo hi M top J) {i h : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hBh : OwnHeight r i B h) (hBlo : lo ≤ slotStart r B.slot)
    (hBhi : slotStart r B.slot ≤ hi) {y : V} {j q : Nat} (hq : q < (eventLog r y j).length)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hlo : lo ≤ evtTime r j) (hhi : evtTime r j ≤ hi) :
    (fgBeforeCall r y j q).hj < h := by
  obtain ⟨-, p, hp, -, -, h1, h2⟩ := hBh
  have ht := proposed_evtTime hB.1
  obtain ⟨hMB, htB, -⟩ := hW _ i p hp (proposer_honestAt hB) (ht ▸ hBlo) (ht ▸ hBhi)
  obtain ⟨hMy, hty, -⟩ := hW y j q hq hy hlo hhi
  have hlt := ProtocolBlocks.hj_lt_hmax_of_reachable (reachable_fgBeforeCall (r := r) y j q)
  by_cases htop : top
  · have := htB.mpr htop
    have := hty.mpr htop
    omega
  · have := mt hty.mp htop
    omega

/-- A report's raw source is held in the replayed store of its call. -/
private theorem report_source_held {y : V} {j p : Nat} {Φ : Frame (Fintype.card V)}
    {E R : Beacon (Fintype.card V)} (hrep : ReportEntry r y j p Φ E) (hR : R ∈ Φ.tree) :
    p < (eventLog r y j).length ∧ R ∈ (fgBeforeCall r y j p).tree := by
  obtain ⟨e, he, ℓ, hc, hcall, rfl, -⟩ := hrep
  rw [report_frame_eq_replay he hc hcall] at hR
  exact ⟨(List.getElem?_eq_some_iff.mp he).1, hR.1⟩

/-- Slot starts are ordered as the slots. -/
private theorem slotStart_le_iff {u w : Nat} : slotStart r u ≤ slotStart r w ↔ u ≤ w := by
  unfold slotStart
  rw [mul_le_mul_iff_of_pos_left (by linarith only [r.1.ΔAC_pos])]
  exact Int.ofNat_le

/-- `m` slots last `m * 4Δ`. -/
private theorem slotStart_add (u m : Nat) :
    slotStart r (u + m) = slotStart r u + 4 * r.1.ΔAC * m := by
  simp only [slotStart, Nat.cast_add, mul_add]

/-- **One round of the rise (leaf 11).** In a constant frame, a later honest proposal `X` a
full FG timeout after a warm honest proposal `B` has an own height at least one above `B`'s.
Every honest validator's report at `B`'s close extends `B` and lies below `X`'s actual parent
(`hfol`); below the reader's justified cache (leaf 9) the report is at `B`'s height and yields a
row for `B`'s entry, served to `X`'s proposer before its proposal; a quorum of these rows
crosses. -/
private theorem round_of_warm {g z : Time} (hrun : RunHealthy r g) (hnet : NetService r g z)
    (hfgT : ep.fgSlots ≤ ep.timeout) {lo hi : Time} {M N : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J)
    {i hB0 : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (hBh : OwnHeight r i B hB0) (hlo : lo ≤ slotStart r B.slot)
    (hhi : slotStart r (B.slot + 1) + 2 * r.1.ΔAC ≤ hi)
    (hfol : ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      FollowedReport r N B y)
    {k hX0 : Nat} {X : Beacon (Fintype.card V)} (hX : HonestProposal r k X)
    (hXh : OwnHeight r k X hX0) (hgap : B.slot + ep.timeout ≤ X.slot)
    (h3 : B.slot + 3 ≤ X.slot) (hXN : X.slot ≤ N) (hkz : slotStart r X.slot ≤ z)
    (hgB : max g 0 ≤ slotStart r B.slot) : hB0 + 1 ≤ hX0 := by
  have hclean := hrun.clean
  have hv := hclean.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hfg2 := ep.two_le_fgSlots
  have hstep1 := slotStart_add (r := r) B.slot 1
  have hstep3 := (slotStart_add (r := r) B.slot 3).symm.trans_le (slotStart_le_iff.mpr h3)
  push_cast at hstep1 hstep3
  have hti := proposed_evtTime hX.1
  have hcB : slotStart r (B.slot + 1) + 2 * r.1.ΔAC ≤ evtTime r k := by
    linarith only [hti, hstep1, hstep3, hΔ]
  obtain ⟨hacc, pX, -, hXpost, rfl, -⟩ := hXh
  have hkl := hacc.1
  have hyk := proposer_honestAt hX
  have hcoh := honestBlocks_coherent hclean
  have hXpos : 0 < X.slot := by omega
  -- `X`'s actual parent, read at its logged proposal call and at the anchor height bound
  obtain ⟨pp, e, ℓ, choice, h, Pr, he, hc, hcall, hprop, hPr, hd, hpar, -⟩ :=
    proposal_parent_logged hX.1 hXpos
  obtain ⟨pp', Pr', hpar', hPr', hfinal⟩ :=
    anchor_height_of_parent_rows (hB0 - 1) hX.1 hXpos hacc
  let st' := fgBeforeCall r (r.2.key X.proposer) k pp'
  have hreach' := reachable_fgBeforeCall (r := r) (r.2.key X.proposer) k pp'
  have hsub' : st'.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hkl hyk
  obtain rfl : Pr' = Pr := hcoh.1 (hsub' hPr') (fgBeforeCall_honestBlocks hv hkl hyk hPr)
    (Option.some.inj (hpar'.symm.trans hpar))
  -- it lies above every report
  have hrepv : ∀ x, r.2.point.HonestAt x (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r x j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
        st'.Anc B R ∧ st'.Anc R Pr' := by
    intro x hx
    obtain ⟨j, p, Φ, E, R, h1, h2, h3', -, h5, h6, h7, hR⟩ := hfol x hx
    obtain ⟨D, -, hDd, hDH, hRD⟩ := hR _ k hyk e (List.mem_of_getElem? he) ℓ hc hcall choice
      h hprop (hti ▸ slotStart_le_iff.mpr h3) (hti ▸ slotStart_le_iff.mpr hXN)
    obtain rfl : D = Pr' := hcoh.1 hDH (hsub' hPr') (congrArg (·.root) (hDd.trans hd.symm))
    have hRPr := ProtocolBlocks.anc_of_anc_universe hreach' hcoh hsub' hRD hPr'
    exact ⟨j, p, Φ, E, R, h1, h2, h3', h5, h6, ProtocolBlocks.anc_of_anc_universe hreach' hcoh
      hsub' h7 (anc_mem_left hRPr hPr'), hRPr⟩
  obtain ⟨-, -, -, -, R0, -, -, -, -, -, hBR0, hR0Pr⟩ :=
    hrepv _ fun hf => hyk (r.2.faultyAt_mono hcB hf)
  have hBPr := hBR0.trans hR0Pr
  have hBst := anc_mem_left hBPr hPr'
  have hhB : (st'.σ B.root).h = hB0 := hBh.eq hclean hB hkl hyk hBst
  have hB1 : 0 < hB0 := by obtain ⟨-, p, -, -, -, -, hj⟩ := hBh; exact Nat.zero_lt_of_lt hj
  have hgoal := hfinal ?_
  · rw [(fgBeforeCall_sub_atCut (Nat.lt_succ_self k)).2 X hXpost] at hgoal
    omega
  -- the parent is already high, or every honest report gives a row for its entry
  have hle : (st'.σ B.root).h ≤ (st'.σ Pr'.root).h := Healing.h_le_of_store_anc hreach' hBPr
  change hB0 - 1 + 2 ≤ (st'.σ Pr'.root).h ∨ hB0 - 1 + 1 ≤ (st'.σ Pr'.root).h ∧
    (st'.σ Pr'.root).ThSlot + ep.timeout ≤ X.slot ∧ _
  by_cases hhigh : hB0 - 1 + 2 ≤ (st'.σ Pr'.root).h
  · exact Or.inl hhigh
  have hPh : (st'.σ Pr'.root).h = (st'.σ B.root).h := by omega
  have hThS : (st'.σ Pr'.root).ThSlot = (st'.σ B.root).ThSlot :=
    ProtocolBlocks.ThSlot_eq_of_anc hreach' hBPr hPh
  have hThB : (st'.σ B.root).ThSlot ≤ B.slot := ProtocolBlocks.ThSlot_le_slot hreach' hBst
  classical
  refine Or.inr ⟨by omega, by omega,
    Finset.univ.filter fun v => r.2.point.HonestAt (r.2.key v) (evtTime r k),
    hrun.healthy.honest_quorum hclean hX hPr' hpar', fun v hvS => ?_⟩
  have hxc : r.2.point.HonestAt (r.2.key v) (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) :=
    fun hf => (Finset.mem_filter.1 hvS).2 (r.2.faultyAt_mono hcB hf)
  obtain ⟨j, p, Φ, E, R, hrep, hRΦ, hRE, hjlo, hjhi, hBR, hRPr⟩ := hrepv _ hxc
  obtain ⟨hpl, hRst⟩ := report_source_held hrep hRΦ
  have hjl := (isCall_of_log_index hpl).1
  have hxj : r.2.point.HonestAt (r.2.key v) (evtTime r j) :=
    fun hf => hxc (r.2.faultyAt_mono hjhi hf)
  have hσR : (fgBeforeCall r (r.2.key v) j p).σ R.root = st'.σ R.root :=
    ProtocolBlocks.σ_eq_of_mem (reachable_fgBeforeCall (r := r) _ j p) hreach' hcoh.1
      (fgBeforeCall_honestBlocks hv hjl hxj) hsub' hRst (anc_mem_left hRPr hPr')
  have h1 : (st'.σ B.root).h ≤ (st'.σ R.root).h := Healing.h_le_of_store_anc hreach' hBR
  have h2 : (st'.σ R.root).h ≤ (st'.σ Pr'.root).h := Healing.h_le_of_store_anc hreach' hRPr
  have hlt := hj_lt_of_frame hW hB hBh hlo (by linarith only [hstep1, hhi, hΔ]) hpl hxj
    (hlo.trans hjlo) (hjhi.trans hhi)
  obtain ⟨k', hk', a, hs, hah, haT⟩ := report_row_of_above_hj hclean hrun.healthy.certsAgree
    hrep hRst hRE hxj (by rw [hσR]; omega)
  -- the row, served to `X`'s proposer before its proposal
  have hk'j := evtTime_mono hv hk' hjl
  have hFG : (ep.fgDelay : Time) * r.1.ΔAC = ((4 * ep.fgSlots - 6 : ℕ) : Time) * r.1.ΔAC := rfl
  rw [Nat.cast_sub (by omega : 6 ≤ 4 * ep.fgSlots)] at hFG
  have hfgX := (slotStart_add (r := r) B.slot ep.fgSlots).symm.trans_le
    (slotStart_le_iff.mpr (show B.slot + ep.fgSlots ≤ X.slot by omega))
  push_cast at hFG hfgX
  have hτ : max (evtTime r k') (max g 0) ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC :=
    max_le (hk'j.trans hjhi) (by linarith only [hgB, hstep1, hΔ])
  obtain ⟨k'', hk'', hproc⟩ := served_row_processed hnet
    (fun hf => hxj (r.2.faultyAt_mono hk'j hf)) hs hyk
    ⟨hkl, by obtain ⟨-, e, he, -⟩ := hacc; exact List.ne_nil_of_mem he⟩ (hti ▸ hkz)
    ((healthy_deadline_le hrun).trans (by linarith only [hτ, hFG, hfgX, hstep1, hti]))
  refine ⟨a, k'', signAt_val hs, ?_, ?_, hk'', hproc⟩
  · rw [hah, hσR]
    exact h2.antisymm (by omega)
  · rw [haT, hσR]
    exact (Healing.Th_eq_of_anc hreach' hRPr (h2.antisymm' (by omega))).symm

/-- A frame window restricts to every subinterval. -/
theorem FrameWindow.mono {lo hi lo' hi' : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (h : FrameWindow r lo hi M top J) (hlo : lo ≤ lo')
    (hhi : hi' ≤ hi) : FrameWindow r lo' hi' M top J :=
  fun y i p hp hy h1 h2 => h y i p hp hy (hlo.trans h1) (h2.trans hhi)

/-- Nonfinal progress gives an honest proposal in the `X` slots from any slot `u` that starts
after the ready point. -/
private theorem honest_proposal_from {cap : Capability} (hc : cap = .available ∨ cap = .stable)
    {X : ℕ+} {ready stop : Time} (hv : (epbsSystem ep V).Valid r)
    (hp : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) cap X ready stop r)
    {u : Nat} (hu : max ready 0 < slotStart r u) (hstop : slotStart r (u + X) ≤ stop)
    (hhor : slotStart r (u + X) + r.1.ΔAC ≤ r.2.horizon) :
    ∃ i B, HonestProposal r i B ∧ u ≤ B.slot ∧ B.slot < u + X := by
  have hΔ := r.1.ΔAC_pos
  have htX : slotStart r u - 1 + (X : Time) * (4 * r.1.ΔAC) = slotStart r (u + X) - 1 := by
    rw [slotStart_add]; ring
  obtain ⟨s, hafter, hup, ⟨k, hk⟩, hkeys⟩ := exists_ready_proposer_slot_of_nonfinal_prog hc hp
    (Int.le_sub_one_of_lt hu) (by linarith only [htX, hstop]) (by linarith only [htX, hhor, hΔ])
  obtain ⟨hready, hhonest⟩ := hkeys k hk
  have hus : u ≤ s := slotStart_le_iff.mp (Int.le_of_sub_one_lt hafter)
  have hsX : s < u + X := by
    by_contra! hn
    linarith only [slotStart_le_iff (r := r).mpr hn, hup, htX]
  have hs0 : 0 < slotStart r s :=
    ((le_max_right _ _).trans_lt hu).trans_le (slotStart_le_iff.mpr hus)
  have hlook : slotStart r s + r.1.ΔAC ≤ r.2.horizon := by linarith only [hup, htX, hhor]
  obtain ⟨i, B, hprop, rfl, rfl⟩ := exists_proposed_of_ready
    (Nat.pos_of_ne_zero fun h => by simp [h, slotStart] at hs0) hk hv
    ⟨hs0.le, by linarith only [hlook, hΔ], hready⟩
  refine ⟨i, B, ⟨hprop, ?_⟩, hus, hsX⟩
  change r.2.point.HonestAt _ (min (slotStart r B.slot + r.1.ΔAC) r.2.horizon) at hhonest
  rwa [min_eq_left hlook] at hhonest

/-- **The rise in a constant frame.** In a frame window `[a, hi]` holding a warm-up, an honest
opening and `n` timeout-spaced rounds, with `n` rounds enough to lift the proposal height
bound `M - 1` (or `M` in a top frame) above `H`, some horizon-honest validator signs above `H`
by `hi` (stock `HealingEdges.lean:rise_reset_rounds_within_of`). Proposals come from nonfinal
progress; the followed reports are given for this run. -/
private theorem rise_signs {g z : Time} (hrun : RunHealthy r g) (hnet : NetService r g z)
    (hz : z ≤ r.2.horizon) (hfgT : ep.fgSlots ≤ ep.timeout) (h3 : 3 ≤ ep.timeout)
    (hrf : ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC + 4 * r.1.ΔAC * ep.k ≤ slotStart r s₀ →
      slotStart r N + 2 * r.1.ΔAC ≤ z →
      ∀ i B, HonestProposal r i B → s₀ + ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
        FollowedReport r N B y)
    {cap : Capability} (hc : cap = .available ∨ cap = .stable) {X : ℕ+} {ready stop : Time}
    (hp : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) cap X ready stop r)
    {a hi : Time} {M : Nat} {top : Prop} {J : Beacon (Fintype.card V)}
    (hW : FrameWindow r a hi M top J) (hga : max g 0 + 4 * r.1.ΔAC + 4 * r.1.ΔAC * ep.k ≤ a)
    (hra : max ready 0 ≤ a) (hhis : hi ≤ stop) (hhiz : hi ≤ z) {s₀ n H : Nat}
    (hs₀ : a ≤ slotStart r s₀)
    (hbud : slotStart r (s₀ + ep.k + X + n * (ep.timeout + X) + 1) + 2 * r.1.ΔAC ≤ hi)
    (hMn : ¬ top → H + 2 ≤ M + n) (htop : top → H + 1 ≤ M + n) :
    ∃ y j att, r.2.point.HonestAt y r.2.horizon ∧ SignAt r y j att ∧ H < att.h ∧
      evtTime r j ≤ hi := by
  have hclean := hrun.clean
  have hv := hclean.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hzh : hi ≤ r.2.horizon := hhiz.trans hz
  have hk2 := ep.two_le_k
  have hga' : max g 0 + 4 * r.1.ΔAC ≤ a := by
    linarith only [hga, mul_nonneg hΔ.le (Int.natCast_nonneg ep.k)]
  set L := s₀ + ep.k + X + n * (ep.timeout + X) + 1 with hL
  have hclose {s : Nat} (h : s ≤ L) : slotStart r s + 2 * r.1.ΔAC ≤ hi := by
    linarith only [slotStart_le_iff (r := r).mpr h, hbud]
  have hopen {s : Nat} (h : s₀ ≤ s) : a ≤ slotStart r s := hs₀.trans (slotStart_le_iff.mpr h)
  -- the next honest proposal after a warm slot
  have next {u : Nat} (hu : s₀ < u) (huL : u + X ≤ L) :
      ∃ i B, HonestProposal r i B ∧ u ≤ B.slot ∧ B.slot < u + X := by
    have h1 := slotStart_add (r := r) s₀ 1
    have h2 := slotStart_le_iff (r := r).mpr hu
    push_cast at h1
    exact honest_proposal_from hc hv hp (by linarith only [hra, hs₀, h1, h2, hΔ])
      (by linarith only [hclose huL, hhis, hΔ]) (by linarith only [hclose huL, hzh, hΔ])
  -- a proposal already above `H` makes a horizon-honest reporter sign above `H`
  have finish : ∀ i B h, HonestProposal r i B → OwnHeight r i B h → s₀ + ep.k ≤ B.slot →
      B.slot + 1 ≤ L → H + 1 ≤ h → ∃ y j att, r.2.point.HonestAt y r.2.horizon ∧
        SignAt r y j att ∧ H < att.h ∧ evtTime r j ≤ hi := by
    intro i B h hB hBh hwarm hBL hhigh
    have : Nonempty V := ⟨r.2.key B.proposer⟩
    obtain ⟨v, -, hvh⟩ := exists_honest_seat hv
      (committeeHonestHalf_of_healthy_gst hv hrun.healthy (σ := s₀)
        (show g ≤ slotStart r s₀ by linarith only [le_max_left g 0, hga', hs₀, hΔ])) le_rfl
      (show slotStart r s₀ ≤ _ by
        linarith only [hclose (show s₀ ≤ L by omega), hzh, hΔ]) (Fin.pos B.proposer)
    have hcl := hclose hBL
    obtain ⟨j, p, Φ, E, R, hrep, hRΦ, hRE, -, -, hjhi, hBR, -⟩ :=
      hrf s₀ (B.slot + 1) M top J (hW.mono hs₀ hcl) (hga.trans hs₀) (hcl.trans hhiz) i B hB
        hwarm le_rfl (r.2.key v) (fun hf => hvh (r.2.faultyAt_mono (hcl.trans hzh) hf))
    obtain ⟨hpl, hRst⟩ := report_source_held hrep hRΦ
    have hjl := (isCall_of_log_index hpl).1
    have hxj : r.2.point.HonestAt (r.2.key v) (evtTime r j) :=
      fun hf => hvh (r.2.faultyAt_mono (hjhi.trans (hcl.trans hzh)) hf)
    have hreachv := reachable_fgBeforeCall (r := r) (r.2.key v) j p
    have hBRv := ProtocolBlocks.anc_of_anc_universe hreachv (honestBlocks_coherent hclean)
      (fgBeforeCall_honestBlocks hv hjl hxj) hBR hRst
    have hle := Healing.h_le_of_store_anc hreachv hBRv
    rw [hBh.eq hclean hB hjl hxj (anc_mem_left hBRv hRst)] at hle
    obtain ⟨k, hk, att, hs, hatt⟩ := report_signs_at_height hrep hRst hRE (hhigh.trans hle)
    exact ⟨r.2.key v, k, att, hvh, hs, hatt, (evtTime_mono hv hk hjl).trans (hjhi.trans hcl)⟩
  -- each round lifts the height by one
  have iter : ∀ m i B h, HonestProposal r i B → OwnHeight r i B h → s₀ + ep.k ≤ B.slot →
      B.slot + m * (ep.timeout + X) + 1 ≤ L → H + 1 ≤ h + m →
      ∃ y j att, r.2.point.HonestAt y r.2.horizon ∧ SignAt r y j att ∧ H < att.h ∧
        evtTime r j ≤ hi := by
    intro m
    induction m with
    | zero => exact fun i B h hB hBh hwarm hbd => finish i B h hB hBh hwarm (by omega)
    | succ m ih =>
      intro i B h hB hBh hwarm hbd hH
      rw [Nat.succ_mul] at hbd
      by_cases hhigh : H + 1 ≤ h
      · exact finish i B h hB hBh hwarm (by omega) hhigh
      -- the next honest proposal, a full timeout later
      obtain ⟨k, Y, hY, hY1, hY2⟩ := next (u := B.slot + ep.timeout) (by omega) (by omega)
      obtain ⟨h', hYh⟩ := exists_ownHeight hrun hY
      have hBa := hopen (show s₀ ≤ B.slot by omega)
      have hYN := hclose (show Y.slot ≤ L by omega)
      have := round_of_warm hrun hnet hfgT hW hB hBh hBa (hclose (by omega))
        (hrf s₀ Y.slot M top J (hW.mono hs₀ hYN) (hga.trans hs₀) (hYN.trans hhiz) i B hB hwarm
          (by omega)) hY hYh hY1 (by omega) le_rfl (by linarith only [hYN, hhiz, hΔ])
        (by linarith only [hga', hBa, hΔ])
      exact ih k Y h' hY hYh (by omega) (by omega) (by omega)
  -- the honest opening after the warm-up
  obtain ⟨i, B, hB, hB1, hB2⟩ := next (u := s₀ + ep.k) (by omega) (by omega)
  obtain ⟨h, hBh⟩ := exists_ownHeight hrun hB
  refine iter n i B h hB hBh hB1 (by omega) ?_
  obtain ⟨-, p, hpl, -, -, h1, h2⟩ := hBh
  have hti := proposed_evtTime hB.1
  obtain ⟨hM, htB, -⟩ := hW _ i p hpl (proposer_honestAt hB) (hti ▸ hopen (by omega))
    (by linarith only [hti, hclose (show B.slot ≤ L by omega), hΔ])
  by_cases ht : top
  · have := htB.mpr ht
    have := htop ht
    omega
  · have := hMn ht
    omega

section Bounded

/-! The two premises of the bounded reset: the conclusion of
`acHealing_report_follow_of_window_warm` (`hrf`), and for every healthy run network service and no
honest restart later than `max g 0`, both through any `z ≤ r.2.horizon`, and catch-up
(`hservice`). -/

variable
    (hrf : ∀ (r : (epbsSystem ep V).Run) g b, RunHealthy r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC + 4 * r.1.ΔAC * ep.k ≤ slotStart r s₀ →
      slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i B, HonestProposal r i B → s₀ + ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
        Goldilocks.Anc (HonestBlocks r) B R ∧
        ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
        ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
          e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
        slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
        ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
          Goldilocks.Anc (HonestBlocks r) R D)
    (hservice : ∀ (r : (epbsSystem ep V).Run) g z, RunHealthy r g → z ≤ r.2.horizon →
      NetService r g z ∧ CatchRun r g (2 * r.1.ΔAC) ∧
        ∀ y i, r.2.point.HonestAt y (evtTime r i) → RestartAt r y i → evtTime r i ≤ z →
          evtTime r i ≤ max g 0)
include hrf hservice

/-- **The bounded reset.** If nonfinal progress lasts from the ready point to the reset bound, an
honest signature above the snapshot height, hence a reset strictly after the snapshot, occurs within
the reset coefficient and `k` slots (stock `HealingEdges.lean:exists_reset_within`,
`PreparationReset.lean:204–220`). The progress may start earlier and last longer. -/
theorem exists_reset_of_rise {g : Time} {rh : Nat} {cap : Capability} {X : ℕ+}
    (hc : cap = .available ∨ cap = .stable) (h3fg : HealTimeout ep)
    (hrun : RunHealthy r g) (hbd : ResetBound r g rh r.2.horizon) {ready stop : Time}
    (hp : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) cap X ready stop r)
    (hle : ready ≤ (epbsSystem ep V).ready (epbsContract ep) g r)
    (hTs : (epbsSystem ep V).ready (epbsContract ep) g r +
      ((resetCoeff ep X : Time) + 4 * ep.k) * r.1.ΔAC ≤ stop)
    (hTz : (epbsSystem ep V).ready (epbsContract ep) g r +
      ((resetCoeff ep X : Time) + 4 * ep.k) * r.1.ΔAC ≤ r.2.horizon) :
    ∃ a, IsResetAt r g rh a ∧ resetCut r g < a ∧
      a ≤ (epbsSystem ep V).ready (epbsContract ep) g r +
        ((resetCoeff ep X : Time) + 4 * ep.k) * r.1.ΔAC := by
  let S := epbsSystem ep V
  let K := epbsContract ep
  have hclean := hrun.1
  have hv := hclean.1
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hΔ1 : (1 : Time) ≤ r.1.ΔAC := hΔ
  have hfg2 := ep.two_le_fgSlots
  have hready : S.ready K g r = max g 0 + (epbsSystem ep V).cDur (epbsContract ep) r + 1 := rfl
  have hcl := twelve_le_cDur (r := r)
  have hR0 : (0 : Time) ≤ ((resetCoeff ep X : Time) + 4 * ep.k) * r.1.ΔAC :=
    mul_nonneg (by positivity) hΔ.le
  set T := S.ready K g r + ((resetCoeff ep X : Time) + 4 * ep.k) * r.1.ΔAC with hT
  obtain ⟨hnet, hcatch, hrest⟩ := hservice r g T hrun hTz
  obtain ⟨hcut, hcut2⟩ := resetCut_bounds (r := r) g
  have hczT : resetCut r g ≤ T := by linarith only [hcut2, hready, hcl, hR0, hΔ]
  have hczh : resetCut r g ≤ r.2.horizon := hczT.trans hTz
  suffices hs : ∃ y j att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r j)) ∧
      SignAt r y j att ∧ rh < att.h ∧ evtTime r j ≤ T from
    hbd.exists_reset_of_high hv hTz hs
  by_cases hn : ∃ a, IsResetAt r g rh a ∧ a ≤ T
  · obtain ⟨a, ⟨⟨y, j, att, hy, hs, hh', hj⟩, -⟩, haT⟩ := hn
    exact ⟨y, j, att, hy, hs, by omega, hj ▸ haT⟩
  -- otherwise the frame is constant on one of four key windows
  set base := rh with hbase
  let ρ : Nat := ep.timeout + X
  let L0 : Nat := ep.k + X + 2
  let nr : Nat → Nat := fun key =>
    if key = 2 * base then 2 else if key = 2 * base + 3 then 0 else 1
  let len : Nat → Time := fun key => 4 * r.1.ΔAC * ((L0 + nr key * ρ : Nat) : Time) +
    2 * r.1.ΔAC
  have hlen : ∀ key, 0 ≤ len key := fun key =>
    add_nonneg (mul_nonneg (by linarith only [hΔ]) (Nat.cast_nonneg _)) (by linarith only [hΔ])
  have hrest' : ∀ y i, r.2.point.HonestAt y (evtTime r i) → IsCall r y i → evtTime r i ≤ T →
      ∀ w, lastRestart r y i = some w → w ≤ max g 0 := by
    intro y i hy hi hiz w hw
    obtain ⟨j, hj, hres, rfl⟩ := lastRestart_some hw
    have hji : evtTime r j ≤ evtTime r i := laws.cutTime_mono (j + 1) (i + 1) (by omega) hi.1
    exact hrest y j (fun hf => hy (r.2.faultyAt_mono hji hf)) hres (hji.trans hiz)
  have hkΔ : 0 ≤ r.1.ΔAC * (ep.k : Time) := mul_nonneg hΔ.le (Int.natCast_nonneg _)
  -- the search starts `k` slots after `ready`
  set lo := S.ready K g r + 4 * r.1.ΔAC * ep.k with hlo
  have hsum : lo + ∑ j ∈ Finset.range 4, (len (2 * base + j) + r.1.ΔAC) < T := by
    have h0 : nr (2 * base + 0) = 2 := by simp [nr]
    have h1 : nr (2 * base + 1) = 1 := by simp [nr]
    have h2 : nr (2 * base + 2) = 1 := by simp [nr]
    have h3' : nr (2 * base + 3) = 0 := by simp [nr]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, len, h0, h1, h2, h3']
    have hρ : (6 : Time) ≤ ρ := by
      have : 6 ≤ ρ := h3fg.six.trans (Nat.le_add_right _ _)
      exact_mod_cast this
    have hcoef : (resetCoeff ep X : Time) =
        16 * (ep.k : Time) + 16 * (X : Nat) + 16 * ((ep.timeout : Time) + (X : Nat)) + 48 := by
      unfold resetCoeff; push_cast; ring
    have hρd : (ρ : Time) = (ep.timeout : Time) + (X : Nat) := by simp only [ρ]; push_cast; ring
    rw [hlo, hT, hcoef]
    simp only [L0]
    push_cast
    rw [hρd] at hρ ⊢
    nlinarith only [hΔ1, mul_le_mul_of_nonneg_right hρ hΔ.le]
  have hrz : max g 0 + 2 * r.1.ΔAC ≤ lo := by linarith only [hready, hcl, hΔ, hkΔ, hlo]
  have hrc : resetCut r g + r.1.ΔAC ≤ lo := by
    have hk1 : r.1.ΔAC * 1 ≤ r.1.ΔAC * (ep.k : Time) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (one_le_two.trans ep.two_le_k)) hΔ.le
    linarith only [hready, hcl, hcut2, hΔ, hk1, hlo]
  obtain ⟨key, hk1, hk2, a, ha, hak, J, hW⟩ := hbd.exists_frameWindow hclean
    hrun.healthy.certsAgree hnet hcatch hcut hn hrz hrc hrest' len hlen hsum
  have hpart : ∑ j ∈ Finset.range (key - 2 * base + 1), (len (2 * base + j) + r.1.ΔAC) ≤
      ∑ j ∈ Finset.range 4, (len (2 * base + j) + r.1.ΔAC) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun j _ _ => add_nonneg (hlen _) hΔ.le)
  have hhiT : a + len key < T := by linarith only [hak, hpart, hsum]
  -- the first slot of the window
  have ha0 : 0 ≤ a := by linarith only [ha, hready, hcl, le_max_right g 0, hΔ, hkΔ, hlo]
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith only [hΔ]
  have hq : 0 ≤ a / (4 * r.1.ΔAC) := Int.ediv_nonneg ha0 hL.le
  have hmod := Int.emod_lt_of_pos a hL
  have hmod₀ := Int.emod_nonneg a hL.ne'
  have hdiv := Int.emod_add_mul_ediv a (4 * r.1.ΔAC)
  set s₀ := (a / (4 * r.1.ΔAC)).toNat + 1 with hs₀
  have hs₀a : a < slotStart r s₀ ∧ slotStart r s₀ ≤ a + 4 * r.1.ΔAC := by
    change a < 4 * r.1.ΔAC * (((a / (4 * r.1.ΔAC)).toNat + 1 : Nat) : Time) ∧
      4 * r.1.ΔAC * (((a / (4 * r.1.ΔAC)).toNat + 1 : Nat) : Time) ≤ a + 4 * r.1.ΔAC
    push_cast
    rw [Int.toNat_of_nonneg hq]
    constructor <;> nlinarith only [hmod, hmod₀, hdiv]
  have hbud : slotStart r (s₀ + ep.k + X + nr key * (ep.timeout + X) + 1) +
      2 * r.1.ΔAC ≤ a + len key := by
    have he : slotStart r (s₀ + ep.k + X + nr key * (ep.timeout + X) + 1) =
        slotStart r s₀ + 4 * r.1.ΔAC * ((ep.k + X + nr key * (ep.timeout + X) + 1 : Nat) :
          Time) := by
      simp only [slotStart]; push_cast; ring
    rw [he]
    simp only [len, L0, ρ]
    push_cast
    nlinarith only [hs₀a.2]
  obtain ⟨y, j, att, hy, hs, hlt, hj⟩ := rise_signs hrun hnet hTz h3fg.slots
    (le_trans (by decide) h3fg.six)
    (hrf r g T hrun hnet hcatch hTz) hc hp hW
    (by linarith only [ha, hready, hcl, hΔ, hkΔ, hlo])
    (by
      have hr0 : 0 ≤ S.ready K g r := by linarith only [hready, hcl, le_max_right g 0, hΔ]
      exact max_le (by linarith only [hle, ha, hΔ, hkΔ, hlo])
        (by linarith only [hr0, ha, hΔ, hkΔ, hlo]))
    (hhiT.le.trans hTs)
    hhiT.le (n := nr key) (H := base) hs₀a.1.le hbud
    (by intro ht; simp only [nr]; split_ifs <;> omega)
    (by intro ht; simp only [nr]; split_ifs <;> omega)
  have hjT : evtTime r j ≤ T := hj.trans hhiT.le
  exact ⟨y, j, att, fun hf => hy (r.2.faultyAt_mono (max_le hczh (hjT.trans hTz)) hf), hs, hlt,
    hjT⟩

/-- **The bounded reset and its drain budget**: `AnyRule.ResetHealBudgetSupply`, from progress
through heal. -/
theorem resetHealBudgetSupply_of_rise : AnyRule.ResetHealBudgetSupply ep V :=
  resetHealBudgetSupply_of_observed_reset (hservice := hservice) <| by
  intro r g rh cap X hc h3fg hrun hbd S K heal hp hzh
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hΔ1 : (1 : Time) ≤ r.1.ΔAC := hΔ
  have hready : S.ready K g r = max g 0 + (epbsSystem ep V).cDur (epbsContract ep) r + 1 := rfl
  have hcu := cDur_le (r := r)
  have hheal : heal = max g 0 + ((epbsContract ep).params.heal cap X : Time) * r.1.ΔAC := rfl
  have hfit : ((12 + (resetCoeff ep X + 8 * ep.k + 4 * (X : Nat) + 34) + 3 : Nat) : Time) ≤
      ((epbsContract ep).params.heal cap X : Time) := by
    exact_mod_cast resetCoeff_fits ep X cap h3fg
  push_cast at hfit
  have hk0 : (0 : Time) ≤ (ep.k : Time) * r.1.ΔAC := mul_nonneg (Nat.cast_nonneg _) hΔ.le
  have hX0 : (0 : Time) ≤ ((X : Nat) : Time) * r.1.ΔAC := mul_nonneg (Nat.cast_nonneg _) hΔ.le
  have hTh : S.ready K g r + ((resetCoeff ep X : Time) + 4 * ep.k) * r.1.ΔAC ≤ heal := by
    rw [hready, hheal]
    nlinarith only [mul_le_mul_of_nonneg_right hfit hΔ.le, hcu, hk0, hX0, hΔ1]
  exact exists_reset_of_rise hrf hservice hc h3fg hrun hbd hp le_rfl hTh (hTh.trans hzh)

end Bounded

end Consensus.EpbsGoldilocks

end
