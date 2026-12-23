module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SharedViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.RelayViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Round
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastMemSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineOlderEvents
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ExtraOld

/-! # Viability at a Sleepy deadline cast

At an honest HEAD cast whose earlier confirmations are all compatible with a block `X` of the cast
frame at or above the start, `X` has a viable head of the cast frame above it
(`castFrame_viable_above`, by `SleepyFrom.viable_from`). For a proposal `B` of the cast's slot in
the cast frame, a frame block above `B` is of a later slot unless it is `B`, and no frame block is
of a later slot (`cast_frame_slot_le`), so `B` is itself a viable head
(`deadline_proposal_viableHead`), and so is its parent (`castFrame_parent_viable`). A viable head of
the caster's frame at or above the start is a viable head of the proposer's
(`deadline_sharedViable_sleepy`): below the start the finality votes may disagree, and nothing is
said. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- **The start is at or below the parent of a later honest block above it**: honest votes of the
start's slot are for the start or above, and name no block of a later slot, so the start is not the
later block itself. -/
theorem SleepyFrom.start_le_parent (hrun : SleepyFrom r s₀) {Q R : Beacon (Fintype.card V)}
    (hQ : Q ∈ HonestBlocks r) (hR : R ∈ HonestBlocks r) (hslot : s₀.slot < Q.slot)
    (hH : 4 * r.1.ΔAC * s₀.slot + r.1.ΔAC ≤ r.2.horizon) (y : V)
    (hsQ : RunExtends r s₀.node ⟨Q.root, .pending⟩) (hpar : Q.parent = some R.root) :
    ∃ st, ChildBinds R Q st ∧ RunExtends r s₀.node ⟨R.root, st⟩ := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    honestBlocks_root_inj hrun.clean
  obtain ⟨G, hG, hext⟩ := id hsQ
  rcases Relation.ReflTransGen.cases_tail hext with he |
    ⟨z, hz, D, hD, hDz, hs | ⟨-, C, hC, hCr, hb⟩⟩
  · exfalso
    obtain ⟨a, j, ha, has⟩ := vote_exists hrun y le_rfl hH
    have h := hrun.start.votes a j ha has
    rw [← he] at h
    obtain ⟨G', -, hext'⟩ := h
    obtain ⟨T, hT, hTr, hQT⟩ :=
      slot_le_of_extends (Φ := ⟨HonestBlocks r, G', ∅⟩) hinj hext' hQ rfl
    have := (emitted_target_slot r hrun.clean ha hT hTr).1
    omega
  · exact (hs.2.2 rfl).elim
  · obtain rfl := hinj hC hQ hCr
    obtain rfl := hinj hD hR (Option.some.inj (hb.1.symm.trans hpar))
    exact ⟨z.status, hb, G, hG, by rw [show (⟨D.root, z.status⟩ : Node) = z by rw [hDz]]; exact hz⟩

/-- **The parent of an honest proposal is in the proposer's store before it**, in the frame that the
proposer reads. -/
theorem proposal_parent_in_store {i k : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hk : B.slot = k + 1) {p : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i) (hpk : p.kind = .proposer) :
    ∃ S ∈ (Reads.atCut r (r.2.key B.proposer) i).node.fg.tree,
      B.parent = some S.root ∧ eraseBlock S ∈ p.frame.tree := by
  obtain ⟨hw, hpf, -, -, hpar, -⟩ := proposed_read_walk r hk hB.1 hp hpk
  have hOK := deadline_proposer_frame_ok hk hB hp hpk
  obtain ⟨a, d, hd⟩ := recorded_domain_exists (proposed_read_walkInput r hk hB.1 hp hpk)
  rw [hpf] at hOK
  obtain ⟨S, hS, hSh, -⟩ := proposer_walk_tip_status _ _ _ _ hOK.coherent.1 hOK.rooted.1 hw hd
  rw [hSh] at hpar
  have h := hS
  change S ∈ (eraseFrame (proposalRead ep r i (r.2.key B.proposer)
    (slotStart r (k + 1))).node.fg.toFrame).tree at h
  rw [proposalRead_fg_eq_atCut] at h
  obtain ⟨S₀, hS₀, rfl⟩ := h
  exact ⟨S₀, hS₀.1, hpar, hpf ▸ hS⟩

/-- **A cast-frame block at or above the start that is compatible with every earlier confirmation
has a viable head above it.** -/
theorem castFrame_viable_above (hrun : SleepyFrom r s₀) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {X : Beacon (Fintype.card V)} (hX : X ∈ q.frame.tree)
    (hP : ∀ x, EventFrom r s₀ j x → CompatibleNodes r x ⟨X.root, .pending⟩)
    (hsX : RunExtends r s₀.node ⟨X.root, .pending⟩) :
    ∃ W ∈ q.frame.tree, W ∈ q.frame.viableHeads ∧ q.frame.Anc X W := by
  obtain ⟨st, hr, -, hf, -, hhi, -, -, -⟩ := Family.castStore_in_cut hq ha
  rw [hf] at hX ⊢
  obtain ⟨X₀, ⟨hX₀, hFX₀⟩, rfl⟩ := hX
  have hcut : HonestCut r v (j + 1) := ⟨hjl, hvh⟩
  obtain ⟨-, -, W, hW, hWv, hXW⟩ := viableTree_erase' (hrun.viable_from hcut hr hhi
    (certRows_inEvent hrun.clean hrun.fail hcut hr hhi) hX₀ hFX₀ (x := ⟨X₀.root, .pending⟩)
    rfl hP hsX)
  exact ⟨W, hW, hWv, hXW⟩

/-- **The parent of a cast-frame block that is compatible with every earlier confirmation, with no
later-slot block above it, is a viable head** if it is at or above the start
(`parent_mem_viableHeads_of_line` at the start's height). -/
theorem castFrame_parent_viable (hrun : SleepyFrom r s₀) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {X : Beacon (Fintype.card V)} (hX : X ∈ q.frame.tree) (hXs : a.slot ≤ X.slot)
    (hP : ∀ x, EventFrom r s₀ j x → CompatibleNodes r x ⟨X.root, .pending⟩)
    (hsR : ∀ R ∈ q.frame.tree, X.parent = some R.root → ∃ st, RunExtends r s₀.node ⟨R.root, st⟩) :
    ∀ R ∈ q.frame.tree, X.parent = some R.root → R ∈ q.frame.viableHeads := by
  have hv := hrun.clean.1
  obtain ⟨st, hr, -, hf, -, hhi, -, -, -⟩ := Family.castStore_in_cut hq ha
  have hslot := cast_frame_slot_le hv hq ha
  rw [hf] at hX hslot hsR ⊢
  intro R hR hpar
  obtain ⟨t, hsR⟩ := hsR R hR hpar
  obtain ⟨X₀, ⟨hX₀, hFX₀⟩, rfl⟩ := hX
  obtain ⟨R₀, ⟨hR₀, hFR₀⟩, rfl⟩ := hR
  have hcut : HonestCut r v (j + 1) := ⟨hjl, hvh⟩
  refine ⟨R₀, parent_mem_viableHeads_of_line hr
    (certRows_inEvent hrun.clean hrun.fail hcut hr hhi) s₀.height
    (fun Y _ a _ haH hah E hE hEr => ?_) hR₀ hX₀ hpar hFR₀
    (hrun.start.height_lt hrun.clean hcut hr hhi hR₀ (x := ⟨R₀.root, t⟩) rfl hsR)
    fun Y hY hXY => (hslot _ ⟨Y, ⟨hY, hFX₀.trans hXY⟩, rfl⟩).trans hXs, rfl⟩
  obtain ⟨k, hk, hsign, hon⟩ := honestRow_iff.1 haH
  obtain ⟨t, o, hs, ho, hom⟩ := signAt_released hsign
  exact (nodesComparable_iff.mp (released_row_comparable hrun.clean hrun.start hP hs ho hom
    hah hk hon
    hEr)).imp (store_anc_of_run hrun.clean hcut hr hhi hE hX₀)
      (store_anc_of_run hrun.clean hcut hr hhi hX₀ hE)

open Goldilocks in
/-- **Old viable heads at a Sleepy deadline cast**: a block of the proposer's frame at or above the
start that is a viable head of the caster's frame is a viable head of the proposer's. The proposer's
blocks above the caster's finalized tip reach the caster's call store before the deadline
(`ACService.relay`; the caster has not restarted since the previous slot), and the honest finality
votes above the start's height name blocks at or below nodes confirmed from the start on, which
agree (`attestation_source_from`, `SleepyFrom.compatible`), so
`ProtocolBlocks.isViable_of_relay_targets` applies without FG safety. At exactly the start's height
two stores may justify different blocks, so a block that is not above the start's height can be
viable in one frame only. -/
theorem deadline_sharedViable_sleepy (hrun : SleepyFrom r s₀)
    (hsvc : ACService r s₀.gst r.2.horizon)
    {i k : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hk : B.slot = k + 1)
    (hslot : s₀.slot < B.slot)
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hsl : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time) :
    ∀ X ∈ p.frame.tree, ∀ u, RunExtends r s₀.node ⟨X.root, u⟩ → X ∈ q.frame.viableHeads →
      X ∈ p.frame.viableHeads := by
  classical
  intro X hXp u hsX hXq
  have hv := hrun.clean.1
  have hnc := hrun.clean.2
  have hΔ := r.1.ΔAC_pos
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hcoh : Coherent (HonestBlocks r) := FGProjection.RunCuts.held_coherent r hv hnc
    fun _ ⟨y', i', _, _, _, _, _, h'⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y', i', h'⟩
  set v := r.2.key B.proposer with hvdef
  set P := (Reads.atCut r v i).node.fg with hPdef
  have hpf : p.frame = eraseFrame P.toFrame := by
    obtain ⟨-, hfr, -, -, -, -⟩ := proposed_read_walk r hk hB hp hpk
    rw [hfr]
    change eraseFrame (proposalRead ep r i v (slotStart r (k + 1))).node.fg.toFrame = _
    rw [proposalRead_fg_eq_atCut r v i k]
  obtain ⟨c, e, ℓ, hce, -, -, hqf⟩ := cast_call_store hv hq hh
  set S := fgBeforeCall r y j c with hSdef
  have hcl : c < (eventLog r y j).length := (List.getElem?_eq_some_iff.mp hce).1
  have hcall : IsCall r y j := isCall_of_log_index hcl
  have hjl : j < r.2.events.length := hcall.1
  have hev := hB.1
  have hti : evtTime r i = 4 * r.1.ΔAC * (B.slot : Int) := evtTime_of_getElem hev
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hvh : r.2.point.HonestAt v (evtTime r i) := fun hf => hhold (r.2.faultyAt_mono
    (show evtTime r i ≤ evtTime r i + r.1.ΔAC by linarith) hf)
  obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hh
  have htq : evtTime r j = q.time := (evtTime_of_getElem hevj).trans hevt
  have hyj : r.2.point.HonestAt y (evtTime r j) := htq ▸ hy
  have hSsub : S.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hjl hyj
  have hPsub : P.tree ⊆ HonestBlocks r := fun _ hX =>
    ⟨v, i, evtTime r i, hil.le, evtTime_nonneg hv i,
      fun k' hk' => evtTime_mono hv hk'.le hil, hvh, hX⟩
  have hrP := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hrS := reachable_fgBeforeCall (r := r) y j c
  have hjH : evtTime r j ≤ r.2.horizon := hlaws.cutTime_le_horizon (j + 1) hjl
  have hij : i < j := by
    by_contra hc
    have := evtTime_mono hv (Nat.le_of_not_lt hc) hil
    rw [hti, htq, ht] at this
    change 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC ≤ _ at this
    linarith
  -- the rows of both stores that were signed while their signers were honest
  have hfail := hrun.fail
  have hcP : HonestCut r v i := ⟨hil.le, fun hf => hvh (r.2.faultyAt_mono
    (hlaws.cutTime_mono i (i + 1) (Nat.le_succ i) hil) hf)⟩
  have hC₁ : P.CertRows (HonestRow r j) :=
    (certRows_atCut hrun.1 hfail hcP).mono fun _ _ _ _ h => h.mono hij.le
  have hC₂ : S.CertRows (HonestRow r j) := certRows_beforeCall hrun.1 hfail ⟨hjl, hyj⟩ c
  have hcS : HonestCut r y (j + 1) := ⟨hjl, hyj⟩
  -- honest targets above the start's height, and the caster's finalized tip, are below
  -- confirmations
  have hanch : ∀ a, HonestRow r j a → s₀.height < a.h →
      ∃ c, EventFrom r s₀ (j + 1) c ∧ RunExtends r ⟨a.T, .pending⟩ c := by
    intro a haH hah
    obtain ⟨j', hj', hsign, hon⟩ := honestRow_iff.1 haH
    obtain ⟨t, o, hs, ho, hom⟩ := signAt_released hsign
    obtain ⟨c, hc, hac⟩ := attestation_source_from hrun.clean hrun.start hs ho hom hah hon
    exact ⟨c, hc.mono (by omega), hac⟩
  have both {E₁ E₂ : Beacon (Fintype.card V)} (hE₁ : E₁ ∈ HonestBlocks r)
    (hE₂ : E₂ ∈ HonestBlocks r)
      (h₁ : ∃ c, EventFrom r s₀ (j + 1) c ∧ RunExtends r ⟨E₁.root, .pending⟩ c)
      (h₂ : ∃ c, EventFrom r s₀ (j + 1) c ∧ RunExtends r ⟨E₂.root, .pending⟩ c) :
      Goldilocks.Compatible (HonestBlocks r) E₁ E₂ := by
    obtain ⟨c₁, hc₁, h₁⟩ := h₁
    obtain ⟨c₂, hc₂, h₂⟩ := h₂
    have h := CompatibleNodes.below hrun.clean
      (CompatibleNodes.below hrun.clean (hrun.compatible hsvc hcS hc₁ hc₂) h₂).symm h₁
    exact h.symm.imp (honest_anc_of_runExtends' hv hnc hE₁ hE₂)
      (honest_anc_of_runExtends' hv hnc hE₂ hE₁)
  have hFS := (Goldilocks.Store.cache_invariants _ _ _ _ hrS).1
  -- the proposer's blocks above the caster's finalized tip are relayed into the call store
  have hrelay : ∀ Z ∈ P.tree, Goldilocks.Anc (HonestBlocks r) S.F Z → Z ∈ S.tree := by
    intro Z hZ hFZ
    have hcut := (fgBeforeCall_tree_bounds (r := r) y j c).1
    rcases Family.tree_first v hZ with h0 | ⟨e', he', h1, h2⟩
    · have h0' : (Reads.atCut r y 0).node.fg.blocks Z.root = some Z := h0
      exact hcut (Family.fg_blocks_mono hv y (Nat.zero_le j) h0')
    have hacc := (Family.new_block hv v h1 h2).1
    have hei := evtTime_mono hv he'.le hil
    have hve : r.2.point.HonestAt v (evtTime r e') := fun hf => hvh (r.2.faultyAt_mono hei hf)
    have hrs := head_cast_restarts hv hq hh
    rw [hsl, hk] at hrs
    have hgB : s₀.gst ≤ 4 * r.1.ΔAC * ((k + 1 : Nat) : Int) :=
      hk ▸ hrun.start.gst.trans (slotStart_le hslot.le)
    have hdl : deadline r y j (max (evtTime r e') s₀.gst) r.1.ΔAC ≤ evtTime r j := by
      have hd := Family.deadline_le (r := r) (y := y) (k := j) (τ := max (evtTime r e') s₀.gst)
        (δ := r.1.ΔAC) (fun l hl hR => hrs l hl hR)
      have hmx : max (max (evtTime r e') s₀.gst) (4 * r.1.ΔAC * ((k + 1 - 1 : Nat) : Int)) ≤
          4 * r.1.ΔAC * ((k + 1 : Nat) : Int) := by
        refine max_le (max_le (by rw [hti, hk] at hei; exact hei) hgB) ?_
        have : ((k + 1 - 1 : Nat) : Int) ≤ ((k + 1 : Nat) : Int) := by exact_mod_cast (by omega)
        nlinarith
      rw [htq, ht]
      change _ ≤ 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC
      rw [hk]
      linarith
    obtain ⟨k', p', e'', hEarl, he'', hcb, -⟩ := hsvc.relay v e' Z hve hacc y j c hyj hcl
      (hdl.trans hjH) hdl hFZ
    rcases hEarl with hlt | ⟨rfl, hpc⟩
    · have hk'l : k' < r.2.events.length := hlt.trans hjl
      have hacc' : Z ∈ (Reads.atCut r y (k' + 1)).node.fg.tree :=
        Family.accept_tree hv ⟨hk'l, e'', List.mem_of_getElem? he'', hcb⟩
      exact hcut (store_tree_mono_le (by omega) hjl.le hacc')
    · exact (fgBeforeCall_mono (r := r) y k' hpc).1 (mem_fgBeforeCall_of_accepted he'' hcb)
  -- transfer through the stores
  rw [hpf] at hXp ⊢
  rw [hqf] at hXq
  obtain ⟨X0, hX0, rfl⟩ := hXp
  obtain ⟨X1, hX1, hX1e⟩ := hXq
  have hX1P : X1 = X0 :=
    ((erase_of_tree ((fgBeforeCall_tree_bounds (r := r) y j c).2 hX1.1)).symm.trans
      hX1e).trans (erase_of_tree hX0.1)
  subst hX1P
  exact ⟨X1, ProtocolBlocks.isViable_of_relay_targets hrP hrS hcoh hPsub hSsub hC₁ hC₂
    (H := s₀.height)
    (fun E hE ⟨a, haH, hah, haT⟩ => both (hPsub hE) (hSsub hFS) (haT ▸ hanch a haH hah)
      (hrun.finalized_from hcS hrS (fgBeforeCall_tree_bounds (r := r) y j c).2 hC₂ |>.imp
        fun _ h => ⟨h.1.mono (Nat.le_succ j), h.2⟩))
    (fun E₁ hE₁ E₂ hE₂ ⟨a₁, h₁, hh₁, hT₁⟩ ⟨a₂, h₂, hh₂, hT₂⟩ => both (hPsub hE₁) (hSsub hE₂)
      (hT₁ ▸ hanch a₁ h₁ hh₁) (hT₂ ▸ hanch a₂ h₂ hh₂))
    hrelay hX0 (hrun.start.height_lt hrun.clean hcP hrP (fun _ h => h) hX0.1 (x := ⟨X1.root, u⟩) rfl
      hsX) hX1, rfl⟩

open Goldilocks in
/-- **The finalized tip of a proposer's frame is in its viable tree**, for a proposal after the
start: the tip and the start are comparable, both are in the proposer's store (the start is at or
below the proposal's parent), and the higher of the two has a viable head above it. -/
theorem proposal_finalized_viableTree_sleepy (hrun : SleepyFrom r s₀)
    (hsvc : ACService r s₀.gst r.2.horizon)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hslot : s₀.slot < B.slot)
    (hsB : RunExtends r s₀.node ⟨B.root, .pending⟩)
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC)) :
    let L := proposalRead ep r i (r.2.key B.proposer) (slotStart r B.slot)
    let Φ := eraseFrame L.node.fg.toFrame
    Φ.F ∈ Φ.viableTree Φ.tree := by
  intro L Φ
  have hv := hrun.clean.1
  have hnc := hrun.clean.2
  have hΔ := r.1.ΔAC_pos
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  set v := r.2.key B.proposer with hvdef
  let st := (Reads.atCut r v i).node.fg
  have hs := Proposed.slot_pos hB
  have hk : B.slot = B.slot - 1 + 1 := by omega
  have hfg : L.node.fg = st := by
    change (proposalRead ep r i v (slotStart r B.slot)).node.fg = _
    rw [hk, proposalRead_fg_eq_atCut]
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hB.1).1
  have hvh : r.2.point.HonestAt v (evtTime r i) := fun hf => hhold (r.2.faultyAt_mono
    (show evtTime r i ≤ evtTime r i + r.1.ΔAC by linarith) hf)
  have hcut : HonestCut r v i := ⟨hil.le, fun hf => hvh (r.2.faultyAt_mono
    (hlaws.cutTime_mono i (i + 1) (Nat.le_succ i) hil) hf)⟩
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hrows := certRows_atCut hrun.clean hrun.fail hcut
  have hHP : HonestProposal r i B := by
    refine ⟨hB, ?_⟩
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
    rw [← proposed_time hB]
    exact hhold
  obtain ⟨c, hc, hFc⟩ := hrun.finalized_atCut hcut
  have hP : ∀ x, EventFrom r s₀ i x → CompatibleNodes r x s₀.node := fun x hx =>
    hrun.compatible hsvc hcut hx (.start (n := i))
  rw [show Φ = eraseFrame st.toFrame from congrArg (fun s => eraseFrame s.toFrame) hfg]
  suffices h : st.F ∈ st.toFrame.viableTree st.toFrame.tree from viableTree_erase' h
  rcases CompatibleNodes.below hrun.clean (hP c hc).symm hFc with hsF | hFs
  · exact hrun.viable_from hcut hr (fun _ h => h) hrows hF .refl (x := ⟨st.F.root, .pending⟩) rfl
      (fun x hx => hrun.compatible_of_le hsvc hcut hc hFc hx) hsF
  -- the start is below the proposal's parent, which the proposer held
  obtain ⟨-, -, p, hp, hpk, -⟩ := proposed_parent_status r hB hs
  obtain ⟨S₀, hS₀, hpar, -⟩ := proposal_parent_in_store hHP hk hp hpk
  have hiH : evtTime r i ≤ r.2.horizon := hlaws.cutTime_le_horizon (i + 1) hil
  obtain ⟨u, -, hsS⟩ := hrun.start_le_parent (honestProposal_mem_honestBlocks hv hnc hHP hs)
    (honestBlocks_of_cut hv hcut hS₀) hslot (by
      have h : 4 * r.1.ΔAC * ((s₀.slot + 1 : Nat) : Int) ≤ 4 * r.1.ΔAC * B.slot :=
        slotStart_le (E := r.1) (Nat.succ_le_of_lt hslot)
      rw [proposed_time hB] at hiH
      push_cast at h
      linarith) v hsB hpar
  obtain ⟨X, hX, hXr⟩ := root_of_extends_left ⟨S₀, hS₀, rfl⟩
    (extends_store_of_run_valid hv hnc hcut hsS ⟨S₀, hS₀, rfl⟩)
  have hFX : st.Anc st.F X := store_anc_of_run hrun.clean hcut hr (fun _ h => h) hF hX
    (a := .pending) (b := .pending) (by rw [hXr]; exact hFs)
  have hself : RunExtends r s₀.node s₀.node := by
    rcases hP _ .start with h | h <;> exact h
  obtain ⟨-, -, W, hW, hWv, hXW⟩ := hrun.viable_from hcut hr (fun _ h => h) hrows hX hFX
    hXr hP hself
  exact ⟨⟨hF, .refl⟩, .refl, W, hW, hWv, (Goldilocks.Anc.restrict .refl hFX).trans hXW⟩

/-- **The proposer walk's tip at a Sleepy proposal** (the third conjunct of `DeadlineViable`):
the proposal's parent, the walk's head, is a viable head of the proposer's frame
(`proposal_read_walk_parent_viable_of_F` with `proposal_finalized_viableTree_sleepy`), so the
EMPTY-binding arm holds. -/
theorem deadline_proposer_tip_sleepy (hrun : SleepyFrom r s₀)
    (hsvc : ACService r s₀.gst r.2.horizon)
    {i k : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hk : B.slot = k + 1)
    (hslot : s₀.slot < B.slot) (hsB : RunExtends r s₀.node ⟨B.root, .pending⟩)
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {j : Nat} :
    let sp := Family.params (Reads.atCut r y j)
    (AC.walk sp (eraseState (proposalRead ep r i (r.2.key B.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
      (∀ R ∈ p.frame.tree, ChildBinds R B .empty → R ∈ p.frame.viableHeads ∨
        ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty) := by
  refine Or.inr fun R hR hBind => Or.inl ?_
  have hHP : HonestProposal r i B := by
    refine ⟨hB, ?_⟩
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
    rw [← proposed_time hB]
    exact hhold
  have hV := proposal_read_walk_parent_viable_of_F hrun.clean hB (by omega)
    (proposal_finalized_viableTree_sleepy hrun hsvc hB hslot hsB hhold)
  obtain ⟨-, hframe, -, -, hparent, -⟩ := proposed_read_walk r hk hB hp hpk
  rw [← hk] at hframe hparent
  let t := slotStart r B.slot
  let L := proposalRead ep r i (r.2.key B.proposer) t
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  change p.frame = Φ at hframe
  change (AC.walk (Family.params L) (eraseState L.node.ac) Φ t true).2.2.head ∈ Φ.viableHeads
    at hV
  rw [← hframe] at hV
  have hOK := deadline_proposer_frame_ok hk hHP hp hpk
  change B.parent = some (AC.walk (Family.params L) (eraseState L.node.ac) Φ t true).2.2.head.root
    at hparent
  rw [← hframe] at hparent
  obtain rfl := hOK.coherent.1 hR (hOK.viableHeads_subset hV)
    (Option.some.inj (hBind.1.symm.trans hparent))
  exact hV

/-- **A proposal in its deadline cast frame is a viable head there**, when it is above the start and
compatible with every confirmation before the cast. -/
theorem deadline_proposal_viableHead (hrun : SleepyFrom r s₀) {B : Beacon (Fintype.card V)}
    (hsB : RunExtends r s₀.node ⟨B.root, .pending⟩)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hsl : h.slot = B.slot)
    (hy : r.2.point.HonestAt y q.time) (hmem : B ∈ q.frame.tree)
    (hP : ∀ x, EventFrom r s₀ j x → CompatibleNodes r x ⟨B.root, .pending⟩) :
    B ∈ q.frame.viableHeads := by
  have hv := hrun.clean.1
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hct : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, hev] using het
  obtain ⟨W, hW, hWv, hBW⟩ :=
    castFrame_viable_above hrun hjl (hct ▸ hy) hq hh hmem hP hsB
  rcases (castFrame_line hv hq hh).2.1 B W hBW with rfl | hlt
  · exact hWv
  · have := cast_frame_slot_le hv hq hh W hW
    omega

/-- **The Sleepy supplier of the viability family** (`DeadlineViable`), from the proposal's
membership in the deadline cast frame (`DeadlineCastMem`) and the compatibility of every
confirmation before an honest deadline cast with the proposal (`DeadlineEventsCompatible`). -/
theorem deadlineViable_sleepy (mem : SleepyDeadlineFamily ep V DeadlineCastMem)
    (hP : DeadlineEventsCompatible ep V) : SleepyDeadlineFamily ep V DeadlineViable := by
  rw [sleepyDeadlineFamily_iff]
  intro r st hrun hsvc i B hB hslot hready hhold
  have hv := hrun.clean.1
  have hsB := start_le_heldProposal hrun hsvc hB hslot hready hhold
  rw [deadlineViable_iff]
  intro y j q h hq hh hsl ht hy hcasts sp k p hk hp hpk
  have hmem := (deadlineCastMem_iff.mp (sleepyDeadlineFamily_iff.mp mem r st hrun hsvc hB hslot
    hready hhold)) y j q h hq hh hsl ht hy hcasts
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hct : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, hev] using het
  have hcut : HonestCut r y (j + 1) := ⟨hjl, hct ▸ hy⟩
  have hPj := deadlineEventsCompatible_iff.mp hP r st hrun hsvc hB hslot hready hhold hjl
    (((evtTime_of_getElem hev).trans het).trans ht).le hcasts
  refine ⟨castFrame_parent_viable hrun hjl hcut.2 hq hh hmem hsl.le hPj fun R hR hpar => ?_,
    deadline_proposer_tip_sleepy hrun hsvc hB hk hslot hsB hhold hp hpk,
    deadline_proposal_viableHead hrun hsB hq hh hsl hy hmem hPj⟩
  obtain ⟨-, hsub⟩ := tally_frame_retained r.2 hv y j hjl q hq
  obtain ⟨R₀, hR₀, rfl⟩ := hsub hR
  have hBH := honestProposal_mem_honestBlocks (r := r) hv hrun.clean.2 (i := i) (B := B) ⟨hB, by
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
    rw [← proposed_time hB]
    exact hhold⟩ (Proposed.slot_pos hB)
  refine (hrun.start_le_parent (R := R₀) hBH (honestBlocks_of_cut hv hcut hR₀) hslot ?_ y hsB
    hpar).imp fun _ h => h.2
  have h : r.2.cutTime (j + 1) ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (j + 1) hjl
  rw [hct, ht] at h
  have : 4 * r.1.ΔAC * (st.slot : Int) ≤ 4 * r.1.ΔAC * B.slot := slotStart_le (E := r.1) hslot.le
  change 4 * r.1.ΔAC * B.slot + r.1.ΔAC ≤ _ at h
  linarith

end Consensus.EpbsGoldilocks

end
