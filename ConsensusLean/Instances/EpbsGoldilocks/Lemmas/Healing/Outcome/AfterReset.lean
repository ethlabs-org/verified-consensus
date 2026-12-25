module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposerWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PayloadReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # Assembling the post-reset proposal line -/
public section
namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks (Anc)
variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run} {u : Nat} {z : Time}

/-- The proposer of an honest proposal is honest at the proposal event. -/
private theorem honestAt_proposal {j : Nat} {D : Beacon (Fintype.card V)}
    (hD : HonestProposal r j D) : r.2.point.HonestAt (r.2.key D.proposer) (evtTime r j) :=
  fun hf => hD.2 (r.2.point.faultyAt_mono
    ((proposed_evtTime hD.1).symm ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le) hf)

/-- The store of an honest proposer before its proposal holds honest blocks. -/
private theorem proposal_store_honest (hv : (epbsSystem ep V).Valid r) {j : Nat}
    {D : Beacon (Fintype.card V)} (hD : HonestProposal r j D) :
    (Reads.atCut r (r.2.key D.proposer) j).node.fg.tree ⊆ HonestBlocks r := by
  have hj := (List.getElem?_eq_some_iff.mp hD.1.1).1
  exact store_subset_honestBlocks hv hj.le fun hf =>
    honestAt_proposal hD (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hj) hf)

/-- Service through the proposer call suffices for relaying the preceding
slot's cast and its dependencies. The proposer's own close is irrelevant. -/
private theorem drained_proposal_relay_window (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {j s : Nat} (hd : DrainedFrom r g rh a u z)
    {D : Beacon (Fintype.card V)} (hD : HonestProposal r j D)
    (hs : D.slot = s + 1) (hg : g ≤ slotStart r s) (hz : slotStart r D.slot ≤ z) :
    let y := r.2.key D.proposer
    r.2.point.HonestAt y (evtTime r j) ∧ evtTime r j ≤ z ∧
      slotStart r s + 2 * r.1.ΔAC ≤ evtTime r j ∧
      (∀ k ≤ j, RestartAt r y k → evtTime r k ≤ slotStart r s) := by
  intro y
  have hΔ := r.1.ΔAC_pos
  have htime := proposed_evtTime hD.1
  have hj := (List.getElem?_eq_some_iff.mp hD.1.1).1
  have hy := honestAt_proposal hD
  refine ⟨hy, htime.trans_le hz, ?_, fun k hk hr => ?_⟩
  · rw [htime, hs]
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith only [hΔ]
  have hkj := cutTime_le hv (show k + 1 ≤ j + 1 by omega) hj
  exact (hd.reset.restart y k (fun hf => hy (r.2.point.faultyAt_mono hkj hf)) hr
    (hkj.trans (htime.trans_le hz))).trans
    (max_le hg (mul_nonneg (by linarith) (Int.natCast_nonneg s)))

/-- A cast in the carrier's direction relays into the proposer's store before the proposal.
The relay's ancestry premise follows from global ancestry above the receiver's
finalized floor. The carrier need not already be held at the receiver. -/
private theorem drained_cast_target (hclean : CleanRun r) {g a : Time} {j s : Nat}
    (hd : DrainedFrom r g rh a u z) {B D : Beacon (Fintype.card V)}
    (hD : HonestProposal r j D) (hs : D.slot = s + 1) (hg : g ≤ slotStart r s)
    (hz : slotStart r D.slot ≤ z) (hc : IsCall r (r.2.key D.proposer) j)
    {i : Nat} {b : HeadVote (Fintype.card V)} (he : EmittedAt r b i)
    (hbs : b.slot = s) (hcast : RunExtends r ⟨B.root, .pending⟩ b.target) :
    let U := Reads.atCut r (r.2.key D.proposer) j
    B ∈ HonestBlocks r → Anc (HonestBlocks r) U.node.fg.F B →
    ∃ X ∈ U.node.fg.tree, X.root = b.target.root ∧ Anc (HonestBlocks r) B X ∧
      (∃ t, (eraseBlock X, t) ∈ U.node.ac.blocks) ∧
      (b.target.status = .full → ∃ E t, (E, t) ∈ U.node.ac.envelopes ∧
        E.Binds (eraseBlock X) id) := by
  intro U hB hFB
  obtain ⟨hy, hjz, h2, hrs⟩ := drained_proposal_relay_window hclean.1 hd hD hs hg hz
  obtain ⟨q, hq, hqb, hh⟩ := emittedAt_iff.mp he
  obtain ⟨hsend, hi, _, _⟩ := head_cast_sends hclean.1 hq hqb
  have hAnc : ∀ X ∈ (Reads.atCut r (r.2.key b.signer) (i + 1)).node.fg.tree,
      X.root = b.target.root → Anc (HonestBlocks r) B X := fun X hX hXr =>
    honest_anc_of_runExtends hclean.1 hclean.2 hcast hB rfl
      (store_subset_honestBlocks hclean.1 (Nat.succ_le_of_lt hsend.2.1)
        (show r.2.point.HonestAt _ (evtTime r i) from hi ▸ hh) hX) hXr
  obtain ⟨X, hX₀, hXr, hX, ⟨t, _, ht⟩, hE⟩ := cast_target_relayed_early hclean.1 hd.reset.net hq
    hqb hh hbs hg hy hc hjz h2 hrs fun X hX hXr => hFB.trans (hAnc X hX hXr)
  exact ⟨X, hX, hXr, hAnc X hX₀ hXr, ⟨t, ht⟩, fun hf =>
    let ⟨E, t, _, hE, hbind⟩ := hE hf; ⟨E, t, hE, hbind⟩⟩

/-- A resolved majority along the seed line handles all locks older than the
preceding batch. Only live locks that unlock leaves at their clipped target
need a separate comparison. -/
theorem proposer_anchor_of_directional_votes {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {B : Beacon sp.n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree)
    (hFloor : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨B.root, .pending⟩)
    (H : Finset (Fin sp.n)) (hMajority : sp.committeeSize ≤ 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ v ∈ (AC.views sp A Φ t true).support,
      v ∈ (AC.views sp A Φ t true).held ∧ v.signer = k ∧ Extends Φ ⟨B.root, .pending⟩ v.target)
    (hRecent : ∀ l ∈ AC.live sp A Φ t, sp.slot t - 1 ≤ l.slot →
      Extends Φ ⟨B.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨B.root, .pending⟩) :
    ∀ a d, (AC.walk sp A Φ t true).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      Extends Φ ⟨B.root, .pending⟩ a ∨ Extends Φ a ⟨B.root, .pending⟩ := by
  intro a d hd
  unfold AC.walk at hd
  simp only [List.head?_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, -⟩ := hd
  let U := AC.unlock sp A Φ t (AC.views sp A Φ t true)
  change Extends Φ ⟨B.root, .pending⟩ (AC.anchor sp U Φ t) ∨
    Extends Φ (AC.anchor sp U Φ t) ⟨B.root, .pending⟩
  refine AC.anchor_comparable hFloor fun _ hl => AC.live_comparable hRoot (fun m hm _ _ => ?_) hl
  by_cases hlt : m.slot < sp.slot t - 1
  · exact AC.unlock_comparable hRoot hFloor H hMajority hVotes hm hlt
  · obtain ⟨l₀, hl₀, hslot, -, -, heq, -⟩ := AC.unlock_locks hm
    have h := hslot ▸ Nat.le_of_not_gt hlt
    exact heq h ▸ hRecent l₀ hl₀ h

/-- Unlike the voter, the proposer needs only the viable prefix and its sampled FULL
ancestors. The viability witness must be supplied in the actual proposal frame. -/
theorem proposer_walk_extends_sampled_viable_carrier {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {B : Beacon sp.n} (hB : B ∈ Φ.viableTree Φ.tree) (hBs : B.slot < sp.slot t)
    (hFloor : ∀ x : Node, (∃ X ∈ Φ.tree, X.root = x.root) →
      Extends Φ ⟨Φ.F.root, .pending⟩ x)
    (hFull : ∀ X ∈ Φ.tree, Extends Φ ⟨X.root, .full⟩ ⟨B.root, .pending⟩ →
      ReadyPayload X A.holds A.sampled id)
    (seats honest : Finset (Fin sp.n)) (hHonest : honest ⊆ seats)
    (hFault : 2 * (seats \ honest).card < seats.card)
    (hPart : (AC.views sp A Φ t true).participants ⊆ seats)
    (hVotes : ∀ k ∈ honest, ∃ v ∈ (AC.views sp A Φ t true).held,
      v.signer = k ∧ v ∈ (AC.views sp A Φ t true).support ∧
      Extends Φ ⟨B.root, .pending⟩ v.target ∧
      ∀ w ∈ (AC.views sp A Φ t true).held, w.signer = k → w = v)
    (hAnchor : ∀ a d,
      (AC.walk sp A Φ t true).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
        Extends Φ ⟨B.root, .pending⟩ a ∨ Extends Φ a ⟨B.root, .pending⟩) :
    (AC.walk sp A Φ t true).2.2.head ∈ Φ.tree ∧
      Extends Φ ⟨B.root, .pending⟩ ⟨(AC.walk sp A Φ t true).2.2.head.root,
        (AC.walk sp A Φ t true).2.1.status⟩ := by
  classical
  have hline : ∀ X ∈ Φ.tree, Φ.Anc Φ.F X → Φ.Anc X B → X ∈ Φ.viableTree Φ.tree := by
    intro X hX hFX hXB
    obtain ⟨_, _, W, hW, hv, hBW⟩ := hB
    exact ⟨hX, hFX, W, hW, hv, hXB.trans hBW⟩
  have hsplit := Finset.card_sdiff_add_card_inter seats honest
  rw [Finset.inter_eq_right.mpr hHonest] at hsplit
  have hExt := AC.walk_proposer_cover (st := .pending) hTree hRoot hF hB.1 hBs
    (fun h => absurd rfl h) honest
    (fun k hk => by
      obtain ⟨v, hv, hkey, hs, he, -⟩ := hVotes k hk
      exact ⟨Finset.mem_image.mpr ⟨v, hv, hkey⟩, Or.inr ⟨v, hv, hkey, hs, he⟩⟩)
    (lt_of_le_of_lt (Finset.card_le_card fun k hk => ?_)
      (show (seats \ honest).card < honest.card by omega))
    (hAnchor _ _ rfl) (fun x hx => AC.domain_of_line hTree hRoot hF hB.1 hline hFull
      (hFloor x (root_of_extends_left ⟨B, hB.1, rfl⟩ hx)) hx)
  · obtain ⟨hmem, hroot⟩ :=
      AC.beacon_spec (sp := sp) (Φ := Φ) (root_of_extends ⟨B, hB.1, rfl⟩ hExt)
    refine ⟨hmem, ?_⟩
    change Extends Φ ⟨B.root, .pending⟩ ⟨(AC.beacon sp Φ (AC.walk sp A Φ t true).2.1).root, _⟩
    rwa [hroot]
  -- an honest seat holds one vote, so it does not equivocate
  obtain ⟨hp, h⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_sdiff.mpr ⟨hPart hp, fun hkH => ?_⟩
  obtain ⟨v, -, -, -, -, hu⟩ := hVotes k hkH
  have hle : ((AC.views sp A Φ t true).held.filter fun w => w.signer = k).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      (hu a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2).trans
        (hu b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).symm
  exact h.elim (fun h => h hkH) hle.not_gt

theorem proposal_views_eq {j s : Nat} {D : Beacon (Fintype.card V)} (hs : D.slot = s + 1) :
    let L := proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    AC.views (Family.params L) A Φ (slotStart r D.slot) true = A.headView Φ s ⊤ := by
  intro L A Φ
  have hslot : (Family.params L).slot (slotStart r D.slot) = s + 1 := by
    rw [hs]
    exact Family.slot_slotStart L s
  unfold AC.views
  rw [hslot]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem proposal_participants_seated (hv : (epbsSystem ep V).Valid r)
    {j s : Nat} {D : Beacon (Fintype.card V)} (hD : Proposed ep r j D) :
    let L := proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    (A.headView Φ s ⊤).participants ⊆ r.2.sel (.c1 s) := by
  intro L A Φ k hk
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨w, hw, hs⟩ := AC.mem_headView_held hb
  exact hs ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv _ (j + 1))).2 (b, w)
    (proposalRead_heads_sub_next hv hD.1 _ hw)

/-- A FULL edge on the prefix to a held PENDING node comes from a held child
that binds FULL. Admission supplies the sample independently of the walk. -/
theorem sampled_full_prefix_of_proposal {j : Nat} {B D : Beacon (Fintype.card V)}
    (hv : (epbsSystem ep V).Valid r) (hD : Proposed ep r j D) :
    let y := r.2.key D.proposer
    let L := proposalRead ep r j y (slotStart r D.slot)
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    L.node.fg = (Reads.atCut r y j).node.fg →
    ∀ X ∈ Φ.tree, Extends Φ ⟨X.root, .full⟩ ⟨B.root, .pending⟩ →
      ReadyPayload X A.holds A.sampled id := by
  intro y L A Φ hfg X hX he
  rcases he.cases_head with h | ⟨_, ⟨X', hX', hroot, hstep⟩, _⟩
  · cases congrArg Node.status h
  rcases hstep with ⟨h, _⟩ | ⟨-, C, hC, -, hbind⟩
  · cases h
  obtain ⟨N, ⟨hN, -⟩, rfl⟩ := hX
  obtain ⟨N', ⟨hN', -⟩, rfl⟩ := hX'
  obtain ⟨M, ⟨hM, -⟩, rfl⟩ := hC
  change _ ∈ L.node.fg.tree at hN hN' hM
  rw [hfg] at hN hN' hM
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  obtain rfl := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1 hN' hN hroot
  exact readyPayload_erase (proposalRead_readyPayload hD (proposed_slot_pos hD)
    (full_parent_ready hv (List.getElem?_eq_some_iff.mp hD.1).1.le hM hbind.1 hN hbind.2.2))

/-- A recent live lock is comparable with the seed if its stored source has
an honest counted ballot on the seed's line. The clipped target is not used
as a source, and the counted ballot need not be held in the proposal frame. -/
theorem live_lock_comparable_of_counted_seed (hclean : CleanRun r)
    {L : Family.Local ep (Model.pubOf r.1)} {t : Time} {B : Beacon (Fintype.card V)}
    (hreach : L.node.fg.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hsub : L.node.fg.tree ⊆ HonestBlocks r) (hB : B ∈ L.node.fg.toFrame.tree) :
    let Φ := eraseFrame L.node.fg.toFrame
    let A := eraseState L.node.ac
    let s := (Family.params L).slot t - 1
    (∀ m ∈ A.locks, s ≤ m.slot → ∃ b : HeadVote (Fintype.card V),
      RunExtends r m.target b.target ∧ RunExtends r ⟨B.root, .pending⟩ b.target) →
    ∀ l ∈ AC.live (Family.params L) A Φ t, s ≤ l.slot →
      Extends Φ ⟨B.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨B.root, .pending⟩ := by
  intro Φ A s counted l hl hs
  obtain ⟨m, hm, -, -, hsm, -, -, -, hclip⟩ := AC.mem_live hl
  obtain ⟨b, hmb, hBb⟩ := counted m hm (hsm ▸ hs)
  obtain ⟨_, ⟨X, hX, rfl⟩, hXr⟩ := AC.live_root hl
  have hlm : RunExtends r l.target m.target :=
    ⟨B, hsub hB.1, extends_of_erase (Ψ := L.node.fg.toFrame) (fun _ h => hsub h.1) hclip⟩
  exact (nodesComparable_iff.mp (nodesComparable_of_common hclean.1 hclean.2 hBb
    (runExtends_trans hlm hmb))).imp
    (runExtends_to_frame hclean.1 hclean.2 (L := L) hreach hsub ⟨B, hB, rfl⟩ ⟨X, hX, hXr⟩)
    (runExtends_to_frame hclean.1 hclean.2 (L := L) hreach hsub ⟨X, hX, hXr⟩ ⟨B, hB, rfl⟩)

/-- The old seed is below the proposer floor or is viable in the actual frame.
In the second case, obtain the held seed via a predecessor cast's relayed
target. Only the seed needs to be viable; the target's line may diverge above it. -/
theorem opening_seed_viable_of_predecessor_cast (hclean : CleanRun r) {g a : Time} {j s : Nat}
    (hd : DrainedFrom r g rh a u z) {B D : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    {x : V} {k : Nat} (hBx : B ∈ (Reads.atCut r x k).node.fg.tree)
    (hHigh : rh < ((Reads.atCut r x k).node.fg.σ B.root).h)
    (hD : HonestProposal r j D) (hs : D.slot = s + 1) (hg : g ≤ slotStart r s)
    (hz : slotStart r D.slot ≤ z) (hc : IsCall r (r.2.key D.proposer) j)
    {i : Nat} {b : HeadVote (Fintype.card V)} (he : EmittedAt r b i)
    (hbs : b.slot = s) (hcast : RunExtends r ⟨B.root, .pending⟩ b.target) :
    let y := r.2.key D.proposer
    let st := (Reads.atCut r y j).node.fg
    let L := proposalRead ep r j y (slotStart r D.slot)
    L.node.fg = st →
    (Anc (HonestBlocks r) B st.F ∨ Anc (HonestBlocks r) st.F B) →
    (B ∈ st.tree → st.Anc st.F B → rh + 1 ≤ (st.σ B.root).h →
      B ∈ st.toFrame.viableTree st.tree) →
    Anc (HonestBlocks r) B st.F ∨
      B ∈ (Goldilocks.Node.frame L.node).viableTree (Goldilocks.Node.frame L.node).tree := by
  intro y st L hfg hcompare seedViable
  rcases hcompare with hBF | hFB
  · exact Or.inl hBF
  obtain ⟨W, hW, _, hBW, -⟩ := drained_cast_target hclean hd hD hs hg hz hc he hbs hcast hB hFB
  have hrx := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x k)).1
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  have hcoh := heldBlocks_coherent hclean.1 hclean.2
  have held {v n} : (Reads.atCut r v n).node.fg.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, n, h⟩
  have hBy : B ∈ st.tree := anc_mem_left
    (store_anc_of_held_anc hcoh (hBW.mono honestBlocks_subset_held) hW) hW
  have hEq := ProtocolBlocks.σ_eq_of_mem hrx hreach hcoh.1 held held hBx hBy
  have hFBy := store_anc_of_held_anc hcoh (hFB.mono honestBlocks_subset_held) hBy
  obtain ⟨_, hF, X, _, hhead, hBX⟩ := seedViable hBy hFBy (hEq ▸ hHigh)
  right
  change B ∈ L.node.fg.toFrame.viableTree L.node.fg.toFrame.tree
  rw [hfg]
  exact ⟨⟨hBy, hFBy⟩, hF, X, ⟨hhead.1, hFBy.trans (hBX.mono fun _ h => h.1)⟩, hhead, hBX⟩

/-- Count the horizon-honest seats from the next-slot ballot supplier. -/
theorem directional_cast_majority (hv : (epbsSystem ep V).Valid r)
    {σ s : Nat} (hHalf : CommitteeHonestHalf r σ) (hσ : σ ≤ s)
    (hs : slotStart r s ≤ r.2.horizon) {B : Beacon (Fintype.card V)}
    (hEmit : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ b i, EmittedAt r b i ∧ b.signer = k ∧ b.slot = s)
    (above : ∀ b i, EmittedAt r b i → r.2.point.HonestAt (r.2.key b.signer) r.2.horizon →
      b.signer ∈ r.2.sel (.c1 b.slot) → B.slot ≤ b.slot → b.slot ≤ B.slot + 1 →
      RunExtends r ⟨B.root, .pending⟩ b.target)
    (hlo : B.slot ≤ s) (hhi : s ≤ B.slot + 1) :
    ∃ H ⊆ r.2.sel (.c1 s), (r.2.sel (.c1 s)).card < 2 * H.card ∧
      ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
        ∃ b i, b.signer = k ∧ b.slot = s ∧ EmittedAt r b i ∧
          RunExtends r ⟨B.root, .pending⟩ b.target := by
  classical
  have hbad := committeeHonestHalf_iff.mp hHalf s hσ hs
  rw [← Compat.headCommittee_card hv s] at hbad
  have hcard := Finset.card_filter_add_card_filter_not (s := r.2.sel (.c1 s))
    fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  refine ⟨_, Finset.filter_subset (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon) _,
    by omega, fun k hk => ?_⟩
  obtain ⟨hks, hHon⟩ := Finset.mem_filter.mp hk
  obtain ⟨b, i, he, rfl, rfl⟩ := hEmit k hks hHon
  exact ⟨hHon, b, i, rfl, rfl, he, above b i he hHon hks hlo hhi⟩

/-- Horizon-honest slot-`s` casts extending a viable proposer-frame block `B` are unique held,
supported votes at the actual proposer read. -/
theorem proposal_votes_of_emitted_casts (hclean : CleanRun r)
    {g a : Time} {j s : Nat} (hd : DrainedFrom r g rh a u z)
    {B D : Beacon (Fintype.card V)} (hD : HonestProposal r j D)
    (hs : D.slot = s + 1) (hg : g ≤ slotStart r s) (hz : slotStart r D.slot ≤ z)
    (hcall : IsCall r (r.2.key D.proposer) j) (H : Finset (Fin (Fintype.card V))) :
    let y := r.2.key D.proposer
    let L := proposalRead ep r j y (slotStart r D.slot)
    let raw := Goldilocks.Node.frame L.node
    let A := eraseState L.node.ac
    let Φ := eraseFrame raw
    let views := AC.views (Family.params L) A Φ (slotStart r D.slot) true
    L.node.fg = (Reads.atCut r y j).node.fg → B ∈ raw.viableTree raw.tree →
    (∀ k ∈ H, r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
      ∃ b i, b.signer = k ∧ b.slot = s ∧ EmittedAt r b i ∧
        RunExtends r ⟨B.root, .pending⟩ b.target) →
    ∀ k ∈ H, ∃ b ∈ views.held, b.signer = k ∧ b ∈ views.support ∧
      Extends Φ ⟨B.root, .pending⟩ b.target ∧ ∀ c ∈ views.held, c.signer = k → c = b := by
  intro y L raw A Φ views hfg hB hCasts k hk
  obtain ⟨hHon, b, i, rfl, hbs, he, hcast⟩ := hCasts k hk
  have hclean' := hclean
  obtain ⟨hv, hnc⟩ := hclean
  obtain ⟨hy, hjz, -, hrs⟩ := drained_proposal_relay_window hv hd hD hs hg hz
  have hsub : L.node.fg.tree ⊆ HonestBlocks r := hfg ▸ proposal_store_honest hv hD
  have hreach : L.node.fg.Reachable (epbsAC (Family.params L)).genesisPayload := by
    rw [hfg]
    exact (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  have hj := hcall.1
  -- the read pool holds the cast, the only ballot of its honest signer for the slot
  have once {c : HeadVote (Fintype.card V)} (hck : c.signer = b.signer) (hcs : c.slot = b.slot)
      {w : Time} (hw : (c, w) ∈ L.node.ac.heads) : c = b := by
    obtain ⟨j', -, hce⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hj)
      (proposalRead_heads_sub_next hv hD.1.1 _ hw)
      (hck ▸ fun hf => hHon (r.2.point.faultyAt_mono (evtTime_bounds hv hj).2 hf))
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c b j' i hce he hck hcs
  obtain ⟨w, hw⟩ : ∃ w, (b, w) ∈ L.node.ac.heads := by
    obtain ⟨q, hq, hqb, hh⟩ := emittedAt_iff.mp he
    obtain ⟨hsend, hi, _, hhi⟩ := head_cast_sends hv hq hqb
    have hΔ := r.1.ΔAC_pos
    change g ≤ 4 * r.1.ΔAC * s at hg
    rw [← hbs] at hrs hg
    rcases proposalRead_head_held hv hd.reset.net hD.1 hy hcall hjz (by omega) hrs (hi ▸ hh) hsend
        (max_lt (by linarith) (by linarith)) with
      ⟨w, -, hw⟩ | ⟨a₁, a₂, hne, -, -, h₁, h₂, hs₁, hs₂, ⟨_, -, hw₁⟩, _, -, hw₂⟩
    · exact ⟨w, hw⟩
    · exact (hne ((once h₁ hs₁ hw₁).trans (once h₂ hs₂ hw₂).symm)).elim
  -- its target block and envelope are relayed before the proposal and kept by the read
  have hFB : Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B := by
    rw [← hfg]
    exact Goldilocks.Anc.mono hsub hB.1.2
  obtain ⟨X, hX, hXr, hBX, ⟨t, ht⟩, hE⟩ :=
    drained_cast_target hclean' hd hD hs hg hz hcall he hbs hcast (hsub hB.1.1) hFB
  have hXraw : X ∈ L.node.fg.toFrame.tree := ⟨hfg ▸ hX, hfg ▸ store_anc_of_held_anc
    (heldBlocks_coherent hv hnc) (Goldilocks.Anc.mono honestBlocks_subset_held (hFB.trans hBX)) hX⟩
  have hshape := emitted_target_shape hv hnc he (hsub hXraw.1) hXr
  obtain ⟨hblocks, henvs⟩ := proposalRead_receipts hv y j
    ((hv.in_horizon _ (List.mem_of_getElem? hD.1.1)).1 : 0 ≤ slotStart r D.slot)
  have hblock : (eraseBlock (eraseBlock X), t) ∈ A.blocks :=
    List.mem_map.mpr ⟨_, hblocks _ ht, rfl⟩
  have top (t : Time) : Goldilocks.AC.ETime.of t < ⊤ :=
    WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top t)
  have hsup : b ∈ (A.headView Φ s ⊤).support := mem_headView_top_support.mpr ⟨⟨w, hw, hbs⟩,
    AC.headStamp_lt_iff.mpr ⟨⟨_, ⟨X, hXraw, rfl⟩, hXr, hshape⟩, ⟨_, t, hblock, hXr, top t⟩,
      fun hf => let ⟨E, t', hE, hbind⟩ := hE hf
        ⟨E, t', henvs _ hE, top t', _, t, hblock, hXr, hbind⟩⟩⟩
  rw [show views = _ from proposal_views_eq (r := r) (j := j) hs]
  refine ⟨b, mem_headView_top_held hw hbs, rfl, hsup, runExtends_to_frame hv hnc (L := L) hreach
    hsub ⟨B, hB.1, rfl⟩ ⟨X, hXraw, hXr⟩ hcast, fun c hc hck => ?_⟩
  obtain ⟨w', hw', hcs⟩ := AC.mem_headView_held hc
  exact once hck (hcs.trans hbs.symm) hw'

/-- Join the accepting FG call to the actual proposal walk. The replay inputs
describe the logged call, not the event as a whole. The preceding slot need
only start after GST. If the finalized block is already above `C`, the
directional-cast premises are unnecessary. -/
theorem held_parent_of_drained_accept_of_slotStart (hclean : CleanRun r)
    {g a z : Time} {u j p s : Nat} (hd : DrainedFrom r g rh a u z)
    {C D : Beacon (Fintype.card V)} (hD : HonestProposal r j D)
    (hs : D.slot = s + 1) (hg : g ≤ slotStart r s) (hz : slotStart r D.slot ≤ z)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key D.proposer) j))}
    (he : (eventLog r (r.2.key D.proposer) j)[p]? = some e)
    (hc : e.cut = .fg (.block D true)) :
    let y := r.2.key D.proposer
    let pre := fgBeforeCall r y j p
    let L := proposalRead ep r j y (slotStart r D.slot)
    let raw := Goldilocks.Node.frame L.node
    let Φ := eraseFrame raw
    let A := eraseState L.node.ac
    (Anc (HonestBlocks r) C pre.F ∨
      (L.node.fg = (Reads.atCut r y j).node.fg ∧
        ∃ B ∈ raw.viableTree raw.tree, Anc (HonestBlocks r) C B ∧ B.slot < D.slot ∧
        (∀ x d, (AC.walk (Family.params L) A Φ (slotStart r D.slot) true).1.tallies.head?.bind
          Tally.walkDomain = some (x, d) →
          Extends Φ ⟨B.root, .pending⟩ x ∨ Extends Φ x ⟨B.root, .pending⟩) ∧
        ∃ H ⊆ r.2.sel (.c1 s), (r.2.sel (.c1 s)).card < 2 * H.card ∧
          ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
            ∃ b i, b.signer = k ∧ b.slot = s ∧ EmittedAt r b i ∧
              RunExtends r ⟨B.root, .pending⟩ b.target)) →
    ∃ P ∈ HonestBlocks r, D.parent = some P.root ∧ Anc (HonestBlocks r) C P ∧ P ∈ pre.tree := by
  intro y pre L raw Φ A hcase
  have hstep : pre.onBlock D = some (fgBeforeCall r y j (p + 1)) :=
    fgBeforeCall_of_accepted_block he hc
  have hpre := reachable_fgBeforeCall (r := r) y j p
  have held (q : Nat) := (fgBeforeCall_tree_bounds (r := r) y j q).2
  rcases hcase with hfinal | ⟨hfg, B, hB, hCB, hBs, hAnchor, H, hH, hMajority, hCasts⟩
  · exact held_parent_of_finalized_at_accept hclean hD hstep hpre (held p) (held (p + 1)) hfinal
  classical
  have hcall := isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1
  have hdiff := Finset.card_sdiff_add_card_inter (r.2.sel (.c1 s)) H
  rw [Finset.inter_eq_right.mpr hH] at hdiff
  have hFault : 2 * (r.2.sel (.c1 s) \ H).card < (r.2.sel (.c1 s)).card := by omega
  have hΦ : eraseFrame (Goldilocks.Node.frame (Reads.atCut r y j).node) = Φ :=
    congrArg (fun st => eraseFrame (Goldilocks.Store.toFrame st)) hfg.symm
  obtain ⟨hTree, hRoot, hF, hfloor, -⟩ := Family.frame_wellFormed_atCut r y j
  rw [hΦ] at hTree hRoot hF hfloor
  have hslot : (Family.params L).slot (slotStart r D.slot) = D.slot := by
    rw [hs]
    exact Family.slot_slotStart L s
  have hPart : (AC.views (Family.params L) A Φ (slotStart r D.slot) true).participants ⊆
      r.2.sel (.c1 s) := by
    rw [proposal_views_eq (r := r) (j := j) hs]
    exact proposal_participants_seated hclean.1 hD.1
  have ⟨_, _, W, hW, hWv, hBW⟩ := hB
  obtain ⟨hw, hx⟩ := proposer_walk_extends_sampled_viable_carrier (Φ := Φ) (B := eraseBlock B)
    hTree hRoot hF
    ⟨⟨B, hB.1, rfl⟩, anc_erase hB.2.1, eraseBlock W, ⟨W, hW, rfl⟩, ⟨W, hWv, rfl⟩, anc_erase hBW⟩
    (hslot.symm ▸ hBs) hfloor (sampled_full_prefix_of_proposal (B := B) hclean.1 hD.1 hfg)
    _ H hH hFault hPart
    (proposal_votes_of_emitted_casts (B := B) hclean hd hD hs hg hz hcall H hfg hB hCasts) hAnchor
  exact held_parent_of_proposer_line hclean hD hstep hpre (held p) ⟨B, hB.1,
    fun X hX => proposal_store_honest hclean.1 hD (hfg ▸ hX.1), hCB, hw, hx⟩

/-- A drained source satisfies the clean-label floor of the status family. -/
theorem drained_source_floor {g a : Time} (hd : DrainedFrom r g rh a u z) {s : Nat} (hs : u ≤ s) :
    (a / (4 * r.1.ΔAC)).toNat + ep.k + 5 + ep.k ≤ s := by
  have h := hd.drain.trans hs
  unfold drainTime at h
  omega

/-- Own acceptance supplies the indexed call to both parent transfers. -/
theorem heal_after_reset_of_short_horizon {g a : Time} (hd : DrainedFrom r g rh a u z)
    (hclean : CleanRun r)
    (transfer : ShortHorizonParentTransfer r g rh a z)
    (nextParent : ∀ i j B C, HonestProposal r i B → HonestProposal r j C → u ≤ B.slot →
      C.slot = B.slot + 1 → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r (r.2.key C.proposer) j))),
        (eventLog r (r.2.key C.proposer) j)[p]? = some e → e.cut = .fg (.block C true) →
        ∃ P ∈ HonestBlocks r, C.parent = some P.root ∧ Anc (HonestBlocks r) B P) :
    HealedFrom r u z := by
  intro i j B C hB hC hu hBC hz
  obtain ⟨hA, p, e, _, hp, _, hc⟩ := proposal_own_accept hclean.1 hclean.2 hC (by omega)
  have hCH := honestBlocks_of_proposal_held hclean.1 hC (Family.accept_tree hclean.1 hA)
  by_cases hn : C.slot = B.slot + 1
  · obtain ⟨P, hP, hpar, hBP⟩ := nextParent i j B C hB hC hu hn hz p e hp hc
    exact hBP.tail ⟨hP, hCH, hpar⟩
  have hgap : B.slot + 2 ≤ C.slot := by omega
  have hΔ := r.1.ΔAC_pos
  obtain ⟨P, hP, hpar, hBP, _⟩ := (shortHorizonParentTransfer_iff r g a z).mp transfer
    u i j B C (hd.run hclean) hd hB hC hu hgap
    (by linarith only [close_relay_le_proposal_start (r := r) hgap, hz, hΔ])
    (by linarith only [hz, hΔ]) p e hp hc
  exact hBP.tail ⟨hP, hCH, hpar⟩

/-- A carried record's earlier writer is still an actual honest confirmation for a reader
honest at the later cut. Provenance alone does not bound its label from below. -/
theorem confirmed_record_eventWithin (hv : (epbsSystem ep V).Valid r) {y : V} {j k : Nat}
    (hjk : j ≤ k) (hk : HonestCut r y k) :
    let record := (Reads.atCut r y j).node.ac.latestConfirmed
    record = ⟨ep.genesisRoot, .pending⟩ ∨ EventWithin r j record := by
  intro record
  rcases Compat.latestConfirmed_writer r hv y j with h | ⟨i, hi, p, e, he, ℓ, hcut, hw⟩
  · exact Or.inl h
  right
  have hit : evtTime r i ≤ r.2.cutTime k :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (i + 1) k (by omega) hk.1
  refine ⟨y, i, p, hi, fun hf => hk.2 (r.2.faultyAt_mono hit hf), e, he, ℓ, hcut, ?_⟩
  rcases (Compat.recordWrite_iff.mp hw).2 with ⟨U, hU, hsel, -⟩ | ⟨q, hq, hkind, -, hsel, -⟩
  · exact Or.inr ⟨U, hU, hsel⟩
  · exact Or.inl ⟨q, hq, hkind, hsel⟩

/-- A source below the floor can survive pruning. Otherwise the source must
reach both the recorded confirmation and the walk anchor in the actual frame. -/
theorem source_extends_confirmed_of_honestCut (hv : (epbsSystem ep V).Valid r)
    {y : V} {k : Nat} {x : Node} (hk : HonestCut r y k) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    (RunExtends r x ⟨Φ.F.root, .pending⟩ ∨
      Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
      Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time)) →
    RunExtends r x (confirmedReadAtCut r y k) := by
  classical
  intro L Φ hsource
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hr
  rcases hsource with hx | ⟨hfloor, hrecord, hanchor⟩
  · refine runExtends_trans hx (runExtends_of_honestCut hv hk ?_)
    dsimp only [confirmedReadAtCut, AC.refinedTip, Confirmation.deepest]
    split
    · rename_i h
      exact h.choose_spec.1.1
    · exact .refl
  · exact runExtends_of_honestCut hv hk
      (extends_refinedTip_of_record_and_anchor (hacc.1.subset fun _ h => h.1)
        (fun _ hX _ hY he => hacc.2.1.1 hX.1 hY.1 he)
        ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hr).1, .refl⟩ hfloor hrecord hanchor)

/-- An end cut for a ready time read is honest and cannot end after the query.
It need not be ready at its own earlier timestamp. -/
theorem honestCut_endCut_of_readyRead {y : V} {t : Time} (hy : ReadyRead ep r y t) :
    let k := ((epbsSystem ep V).trace r).endCut t
    HonestCut r y k ∧ r.2.cutTime k ≤ t := by
  intro k
  have hkt : r.2.cutTime k ≤ t := Nat.findGreatest_spec
    (P := fun i => r.2.cutTime i ≤ t) (Nat.zero_le _)
    (by simpa [Model.Run.cutTime] using hy.1)
  exact ⟨⟨Nat.findGreatest_le _, fun hf => hy.2.2.1 (r.2.faultyAt_mono hkt hf)⟩, hkt⟩

end Consensus.EpbsGoldilocks
end
