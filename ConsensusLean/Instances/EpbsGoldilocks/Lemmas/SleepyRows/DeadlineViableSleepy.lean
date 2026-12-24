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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly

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

/-- **The start is at or below the parent of a held proposal** (`SleepyFrom.start_le_parent`). -/
theorem start_le_proposal_parent {i : Nat} {B R : Beacon (Fintype.card V)}
    (hB : SleepyProposal r s₀ i B) (hR : R ∈ HonestBlocks r) (hpar : B.parent = some R.root) :
    ∃ st, ChildBinds R B st ∧ RunExtends r s₀.node ⟨R.root, st⟩ := by
  refine hB.run.start_le_parent (honestProposal_mem_honestBlocks hB.run.clean.1 hB.run.clean.2
    hB.honest (proposed_slot_pos hB.proposed)) hR hB.after ?_ (r.2.key B.proposer)
    (start_le_heldProposal hB) hpar
  have h := slotStart_le (E := r.1) (Nat.succ_le_of_lt hB.after)
  have hH := hB.ready.2.1
  rw [proposed_time hB.proposed] at hH
  push_cast at h
  linarith [r.1.ΔAC_pos]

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
theorem deadline_sharedViable_sleepy {i k : Nat} {B : Beacon (Fintype.card V)}
    (hB : SleepyProposal r s₀ i B) {p : Tally (Fintype.card V)} (hp : ProposerRead r i B k p)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hc : DeadlineCast r B y j q h) :
    ∀ X ∈ p.frame.tree, ∀ u, RunExtends r s₀.node ⟨X.root, u⟩ → X ∈ q.frame.viableHeads →
      X ∈ p.frame.viableHeads := by
  classical
  intro X hXp u hsX hXq
  have hrun := hB.run
  have ⟨hv, hnc⟩ := hrun.clean
  have hcoh := honestBlocks_coherent hrun.clean
  set v := r.2.key B.proposer with hvdef
  set P := (Reads.atCut r v i).node.fg with hPdef
  have hpf : p.frame = eraseFrame P.toFrame :=
    deadline_proposer_frame_eq hB.proposed hp.slot hp.tally hp.kind
  obtain ⟨c, e, ℓ, hce, -, -, hqf⟩ := cast_call_store hv hc.tally hc.emits
  set S := fgBeforeCall r y j c with hSdef
  obtain ⟨⟨-, hjl, -⟩, hjt, -⟩ := head_cast_sends hv hc.tally hc.emits
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hc.honest
  have hti := proposed_evtTime hB.proposed
  have hcP : HonestCut r v i := proposer_honestCut hv hB.honest
  have hSsub : S.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hjl hyj
  have hPsub : P.tree ⊆ HonestBlocks r := store_subset_honestBlocks hv hcP.1 hcP.2
  have hrP := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hrS := reachable_fgBeforeCall (r := r) y j c
  have hil := (List.getElem?_eq_some_iff.mp hB.proposed.1).1
  have hij : i < j := by
    by_contra hn
    have := evtTime_mono hv (Nat.le_of_not_lt hn) hil
    rw [hti, hjt, hc.time] at this
    linarith [r.1.ΔAC_pos]
  -- the rows of both stores that were signed while their signers were honest
  have hfail := hrun.fail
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
      (CompatibleNodes.below hrun.clean (hrun.compatible hB.service hcS hc₁ hc₂) h₂).symm h₁
    exact h.symm.imp (honest_anc_of_runExtends hv hnc · hE₁ rfl hE₂ rfl)
      (honest_anc_of_runExtends hv hnc · hE₂ rfl hE₁ rfl)
  have hFS := (Goldilocks.Store.cache_invariants _ _ _ _ hrS).1
  -- the proposer's blocks above the caster's finalized tip are relayed into the call store
  have hrelay : ∀ Z ∈ P.tree, Goldilocks.Anc (HonestBlocks r) S.F Z → Z ∈ S.tree := by
    intro Z hZ hFZ
    rcases Family.tree_first v hZ with h0 | ⟨e', he', h1, h2⟩
    · have h0' : (Reads.atCut r y 0).node.fg.blocks Z.root = some Z := h0
      exact (fgBeforeCall_tree_bounds (r := r) y j c).1
        (Family.fg_blocks_mono hv y (Nat.zero_le j) h0')
    have hle := evtTime_mono hv he'.le hil
    exact relayed_mem hv hB.service (honestAt_of_le hle hB.ready.2.2.1)
      (Family.new_block hv v h1 h2).1 hyj (List.getElem?_eq_some_iff.mp hce).1 (hc.due hv
        (max_le (hle.trans_eq hti) (hrun.start.gst.trans (slotStart_le hB.after.le)))) hFZ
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
theorem proposal_finalized_viableTree_sleepy {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : SleepyProposal r s₀ i B) :
    (proposerFrame r i B).F ∈ (proposerFrame r i B).viableTree (proposerFrame r i B).tree := by
  have hrun := hB.run
  have ⟨hv, hnc⟩ := hrun.clean
  have hs := proposed_slot_pos hB.proposed
  have hk : B.slot = B.slot - 1 + 1 := by omega
  have hcut := proposer_honestCut hv hB.honest
  set v := r.2.key B.proposer
  let st := (Reads.atCut r v i).node.fg
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hrows := certRows_atCut hrun.clean hrun.fail hcut
  obtain ⟨c, hc, hFc⟩ := hrun.finalized_atCut hcut
  have hP : ∀ x, EventFrom r s₀ i x → CompatibleNodes r x s₀.node := fun x hx =>
    hrun.compatible hB.service hcut hx (.start (n := i))
  rw [show proposerFrame r i B = eraseFrame st.toFrame from proposerFrame_eq hk]
  suffices h : st.F ∈ st.toFrame.viableTree st.toFrame.tree from viableTree_erase' h
  rcases CompatibleNodes.below hrun.clean (hP c hc).symm hFc with hsF | hFs
  · exact hrun.viable_from hcut hr (fun _ h => h) hrows hF .refl (x := ⟨st.F.root, .pending⟩) rfl
      (fun x hx => hrun.compatible_of_le hB.service hcut hc hFc hx) hsF
  -- the start is below the proposal's parent, which the proposer held
  obtain ⟨-, -, p, hp, hpk, -⟩ := proposed_parent_status r hB.proposed hs
  obtain ⟨S₀, hS₀, hpar, -⟩ := proposal_parent_in_store hB.honest hk hp hpk
  obtain ⟨u, -, hsS⟩ := start_le_proposal_parent hB (honestBlocks_of_cut hv hcut hS₀) hpar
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
theorem deadline_proposer_tip_sleepy {i k : Nat} {B : Beacon (Fintype.card V)}
    (hB : SleepyProposal r s₀ i B) {p : Tally (Fintype.card V)} (hp : ProposerRead r i B k p) :
    ∀ R ∈ p.frame.tree, ChildBinds R B .empty → R ∈ p.frame.viableHeads := by
  intro R hR hBind
  have hV := proposal_read_walk_parent_viable_of_F hB.run.clean hB.proposed
    (by have := hp.slot; omega) (proposal_finalized_viableTree_sleepy hB)
  obtain ⟨-, hframe, -, -, hparent, -⟩ := proposed_read_walk r hp.slot hB.proposed hp.tally hp.kind
  rw [← hp.slot] at hframe hparent
  have hOK := deadline_proposer_frame_ok hp.slot hB.honest hp.tally hp.kind
  change p.frame = proposerFrame r i B at hframe
  rw [hframe] at hOK hR ⊢
  exact hOK.coherent.1 hR (hOK.viableHeads_subset hV) (Option.some.inj (hBind.1.symm.trans hparent))
    ▸ hV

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
  refine sleepyDeadlineFamily_iff.mpr fun {r st i B} hB => ⟨fun {y j q h k p} hc hp => ?_⟩
  have hv := hB.run.clean.1
  have hmem := deadlineCastMem_iff.mp (sleepyDeadlineFamily_iff.mp mem hB) hc
  have hPj := deadlineEventsCompatible_iff.mp hP hB hc
  obtain ⟨⟨-, hjl, -⟩, hjt, -⟩ := head_cast_sends hv hc.tally hc.emits
  have hjy : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hc.honest
  refine ⟨castFrame_parent_viable hB.run hjl hjy hc.tally hc.emits hmem hc.slot.le hPj
      fun R hR hpar => ?_, .inr fun R hR hb => .inl (deadline_proposer_tip_sleepy hB hp R hR hb),
    deadline_proposal_viableHead hB.run (start_le_heldProposal hB) hc.tally hc.emits hc.slot
      hc.honest hmem hPj⟩
  exact (start_le_proposal_parent hB (cast_frame_honest hv hc.tally hc.emits hc.honest hR) hpar).imp
    fun _ h => h.2

end Consensus.EpbsGoldilocks

end
