module
public import ConsensusLean.Instances.EpbsGoldilocks.TableHost
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Link
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Requests
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Effective
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.FinalAnc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Proposes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Bids
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ReadSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
public import ConsensusLean.Lemmas.Model.Causal
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Main
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # The node of ePBS, for every policy

`epbs_link` connects a run of `epbsFamily ep` to the calls of its node. With it, the facts of
`TraceLink` hold for ePBS. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks Goldilocks.TableRule FGProjection.RunCuts
  FGProjection.Calls

variable {ep : EpbsParams} {M : Mechanism} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- With the rule of `M` in the parameters, the node counts with `M`. -/
theorem epbsHost_counts (hS : ep.quorum = M.quorum) {pub : Public} {hn : 1 ≤ pub.n} :
    (epbsHost ep pub hn).P.fg.quorum = M.quorum (epbsHost ep pub hn).P.fg :=
  (congrFun hS { n := pub.n, hn := hn, δt := ep.timeout, genesis := ep.genesisRoot }).trans
    (M.quorum_rule _ _).symm

/-- **The link for ePBS**, on every valid run without a hash collision. -/
theorem epbs_link (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) :
    TraceLink (epbsHost ep (pubOf E) hn) rho rfl (runTrace rho hn) (honestAt rho)
      ((runTrace rho hn).HonestBlocksAt (honestAt rho)) (offs rho hn) where
  local_ := fgLocalRun ⟨E, rho⟩ hn hv hc
  stores := RunTrace.storesFG_iff.2 fun y i _ _ _ _ => congrArg Prod.fst (projFG_state rho hn y i)
  honest t _ v := by
    have h : ownOf rho rfl v = rho.ownKey v := ownOf_rfl rho v
    refine (iff_of_eq (congrArg (· ∈ honestAt rho t) h)).trans ((mem_honestAt rho).trans ?_)
    rw [show rho.key (rho.ownKey v) = v from rho.key.apply_symm_apply v]
  mono _ _ := offs_mono rho hn
  before i hi := time_le_of_lt_offs rho hn hv hi
  event k hk := by
    cases hc : (cuts rho hn)[k]? with
    | none => exact absurd (label_none hc) hk
    | some c =>
      obtain ⟨he, l, hk', -⟩ := cuts_inv rho hn hc
      obtain ⟨ev, hev⟩ : ∃ ev, rho.events[c.1]? = some ev := ⟨_, List.getElem?_eq_getElem he⟩
      refine ⟨c.1, he, by omega, by rw [offs_succ]; omega, ?_⟩
      rw [time_of hc, evTime_of hev]
      simp only [Model.Run.cutTime, hev]
  state i hi v := by
    have h := congrArg Prod.fst (projFG_state rho hn (rho.ownKey v) (offs rho hn i))
    have e : ownOf rho rfl v = rho.ownKey v := ownOf_rfl rho v
    exact (congrArg (fun y => ((runTrace rho hn).state y (offs rho hn i)).fg) e).trans
      (h.symm.trans (store_offs rho hn v hi))

/-- **ePBS: the facts about a node** that `faultsBelow_of_active` uses. -/
theorem epbs_finalFacts (hS : ep.quorum = M.quorum) (hM : M.HandsOver)
    (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {K : Advert} (hβ : K.params.β ≤ 1 / 3) :
    FinalFacts K M (epbsHost ep (pubOf E) hn) rho :=
  (epbs_link rho hn hv hc).finalFacts hM hv hβ (epbsHost_counts hS)

/-- **ePBS: conflicting final reads convict a third of the weight of one table** that
both sides used, on every run without a hash collision. -/
theorem epbs_shared_accountable (hS : ep.quorum = M.quorum) (hM : M.HandsOver)
    (rho : Model.Run (epbsFamily ep) E)
    (hn : 1 ≤ (pubOf E).n) (hs : rho.StructuralValid) (hc : ¬ rho.HashCollision) {K : Advert}
    (hα : K.params.α ≤ 1 / 3) {g : epbsSchema.Id} (hg : epbsSchema.output .final = some g) :
    SharedAccountable K M (epbsHost ep (pubOf E) hn) rho g := by
  have coh := epbs_held_coherent rho hs hc
  change some Output.finalized = some g at hg
  obtain rfl := Option.some.inj hg
  refine shared_accountable hM hα (epbsHost_counts hS) (heldRun_of (hn := rfl) coh.1
    (fun v i h => ⟨epbs_reachable rho hn v h.1, epbs_tree_subset rho hn v h.1⟩) ?_ ?_)
  · intro u i v j hu hw hF anc
    exact finalized_ledger_prefix ⟨E, rho⟩ u v i j coh (epbs_tree_subset rho hn u hu.1)
      (epbs_tree_subset rho hn v hw.1) hF anc
  · intro u i v j hu hw x y ⟨X, hX, hx⟩ ⟨Y, hY, hy⟩ hxy
    obtain ⟨a, ha, sa, ma⟩ := attestation_in_view rho hn u i hX hx
    obtain ⟨b, hb, sb, mb⟩ := attestation_in_view rho hn v j hY hy
    classical
    unfold Consensus.convicted
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, Or.inl ha, b, Or.inr hb, sa, ?_, ?_⟩
    · rw [← hxy.1] at sb
      exact sb
    · simp only [protoOf, epbsFamily]
      erw [ma, mb]
      exact @decide_eq_true _ (FG.instDecidableSlashable x y) hxy

/-- The head of a node is a block that it holds, above its finalized block. -/
theorem epbs_head (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {v : V} {j : Nat} (h : HonestCut rho v j) :
    let N := epbsHost ep (pubOf E) hn
    ∃ B ∈ (nodeAt N rho v j).fg.tree,
      B.root = (N.A.head (nodeAt N rho v j).ac (nodeAt N rho v j).fg.toFrame
        (N.now (rho.stateBefore j v).st)).root ∧
      (nodeAt N rho v j).fg.Anc (nodeAt N rho v j).fg.F B := by
  have hr := ((epbs_link rho hn hv hc).holds hv h).1
  have hΦ := Store.frame_realization _ _ _ _ hr
  let Φ := (nodeAt (epbsHost ep (pubOf E) hn) rho v j).fg.toFrame
  let sp := clock ep (pubOf E) hn
  have key : ∀ x, ∃ B ∈ Φ.tree, B.root = (AC.beacon sp (eraseFrame Φ) x).root := by
    intro x
    rcases AC.beacon_mem sp (eraseFrame Φ) x with ⟨B, hB, he⟩ | he
    · exact ⟨B, hB, by rw [← he]; rfl⟩
    · exact ⟨_, hΦ.rooted.1, by rw [he]; rfl⟩
  obtain ⟨B, hB, he⟩ := key _
  exact ⟨B, hB.1, he, hB.2⟩

/-- A node holds no block before the block's slot starts. -/
theorem epbs_starts (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) {v : V} {j : Nat} (h : HonestCut rho v j) :
    let N := epbsHost ep (pubOf E) hn
    ∀ B ∈ (nodeAt N rho v j).fg.tree, N.P.slotTime B.slot ≤ rho.cutTime j := by
  intro N B hB
  let r : (epbsSystem ep V).Run := ⟨E, rho⟩
  have laws := (sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have h0 : (0 : Time) ≤ rho.cutTime j := laws.cutTime_mono 0 j (Nat.zero_le _) h.1
  obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v j)).1 B hB
  have hs := blockSlots_iff.mp (blockSlots_atCut r v j) _ hu
  change B.slot ≤ Params.slotOf _ u at hs
  refine ((Params.slotTime_strictMono _).monotone hs).trans ?_
  rcases Nat.eq_zero_or_pos (Params.slotOf (Family.params (Reads.atCut r v j)).toParams u) with
    hz | hz
  · exact (congrArg _ hz).le.trans ((Params.slotTime_zero _).le.trans h0)
  · cases j with
    | zero =>
      change (eraseBlock B, u) ∈ [((Family.params (Reads.atCut r v 0)).toParams.genesisBlock
        (epbsAC (Family.params (Reads.atCut r v 0))).genesisPayload, (0 : Time))] at hu
      obtain rfl := (Prod.mk.inj (List.mem_singleton.mp hu)).2
      exact (Nat.findGreatest_of_ne_zero rfl hz.ne').trans h0
    | succ k =>
      exact (Nat.findGreatest_of_ne_zero rfl hz.ne').trans
        (Family.blocks_stamp_le (r := r) hv v (k + 1) _ hu k le_rfl h.1)

/-- **ePBS: heads extend the finalized block, and no block is held before its slot**,
on every valid run without a hash collision. -/
theorem epbs_headFacts (hS : ep.quorum = M.quorum) (rho : Model.Run (epbsFamily ep) E)
    (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) :
    HeadFacts M (epbsHost ep (pubOf E) hn) rho :=
  (epbs_link rho hn hv hc).headFacts hv (epbsHost_counts hS)
    (fun _ _ h => epbs_head rho hn hv hc h) fun _ _ h => epbs_starts rho hn hv h

/-! ## Requests -/

/-- **No node holds an envelope for genesis.** -/
theorem held_envelope_root_ne (rho : Model.Run (epbsFamily ep) E) (v : V) (i : Nat) :
    ∀ e, (rho.stateBefore i v).st.node.ac.holds e → e.root ≠ ep.genesisRoot := by
  have hn : 0 < (pubOf E).n := Nat.zero_lt_of_lt (rho.ownKey v).isLt
  have inv : NodeInv (ep := ep) (hn := hn) (rho.ownKey v) fun st =>
      ∀ x ∈ st.ac.envelopes, x.1.root ≠ ep.genesisRoot := by
    have call (st : NodeSt ep (pubOf E) hn) (t : Time) (c : (epbsAC (clock ep _ hn)).Call)
        (h : ∀ x ∈ st.ac.envelopes, x.1.root ≠ ep.genesisRoot) :
        ∀ x ∈ (Node.acCall (rho.ownKey v) st t c).1.ac.envelopes, x.1.root ≠ ep.genesisRoot :=
      fun x hx => (AC.envelopes_step_new (sp := clock ep _ hn) st.ac (Node.frame st) t _ c x hx).elim
        (h x) id
    intro st st' hs h
    cases hs with
    | call t c => exact call st t c h
    | block t B =>
      unfold Node.onBlock
      split
      · exact h
      split
      · exact h
      · exact call _ t _ h
    | _ => exact h
  rintro e ⟨u, hu⟩
  exact inv.stateBefore (fun _ x hx => by cases hx) i _ hu

/-- **A payload that a block of the finalized chain builds on is FULL on the finalized path.** -/
private theorem full_on_final_path (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {A C : Beacon (Fintype.card V)} (hA : A ∈ (Reads.atCut r v i).node.fg.tree)
    (hC : C ∈ (Reads.atCut r v i).node.fg.tree) (hb : ChildBinds A C .full)
    (h : (Reads.atCut r v i).node.fg.Anc C (Reads.atCut r v i).node.fg.F) :
    (eraseBlock A, .full) ∈ Family.chain (Reads.atCut r v i) .finalized := by
  let L := Reads.atCut r v i
  let Φ : Frame (Fintype.card V) := ⟨L.node.fg.tree, L.node.fg.F, ∅⟩
  have hAnc : Φ.Anc C Φ.F := h
  obtain ⟨-, hBound, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)
  have he := extends_pending_of_anc (Φ := eraseFrame Φ)
    (fun hp => by
      obtain ⟨s, hs⟩ := boundTree_iff.mp (boundTree_erase hBound) _ hp.2.1 _ hp.1 hp.2.2
      refine ⟨hs.2.1, ?_⟩
      cases s with
      | pending => exact hs.2.2.elim
      | full => exact Or.inr hs.2.2
      | empty => exact Or.inl hs.2.2) (anc_erase hAnc)
  obtain ⟨status, hs, hm⟩ := mem_refinedPath_of_extends (Φ := eraseFrame Φ)
    (fun _ ⟨C, hC, hEq⟩ => hEq ▸ eraseBlock_mem_retained r v i hC)
    (Family.retained_headers r v i).2 ⟨A, hA, rfl⟩
    (.head (a := ⟨A.root, .full⟩) ⟨eraseBlock A, ⟨A, hA, rfl⟩, rfl,
      .inr ⟨rfl, eraseBlock C, ⟨C, hC, rfl⟩, rfl, hb⟩⟩ he)
  obtain rfl : Status.full = status := hs.resolve_left (by simp)
  exact hm

/-- **The input of a block after genesis is the payload that it builds on**: that of its parent, if
it is not empty. -/
private theorem input_binds (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n) {v : V}
    {i : Nat} {A C : Beacon (Fintype.card V)}
    (hA : A ∈ (Reads.atCut (ep := ep) ⟨E, rho⟩ v i).node.fg.tree)
    (hC : C ∈ (Reads.atCut (ep := ep) ⟨E, rho⟩ v i).node.fg.tree) (hp : C.parent = some A.root)
    {x : Tx} (hx : x ∈ Blocks.decodeTxs C.input) :
    ChildBinds A C .full ∧ x ∈ Blocks.decodeTxs A.acPayload.bid.digest := by
  obtain ⟨-, -, -, -, -, hin, -⟩ := block_in_view rho hn (v := v) (i := i) hC
    (Option.isSome_iff_exists.2 ⟨_, hp⟩)
  obtain ⟨-, hb, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut (ep := ep) ⟨E, rho⟩ v i)
  obtain ⟨s, h1, h2, h3⟩ := boundTree_iff.mp hb C hC A hA hp
  rw [hin] at hx
  cases s with
  | pending => exact h3.elim
  | full => rw [show C.acPayload.parentPayload = _ from h3] at hx; exact ⟨⟨h1, h2, h3⟩, hx⟩
  | empty =>
    rw [show C.acPayload.parentPayload = none from h3] at hx
    simp [Blocks.decodeTxs] at hx

/-- **The final read contains every transaction of the finalized chain's inputs**
(`RequestsKept.read`), on every run: they are those of the payloads that the chain builds on. -/
theorem epbs_read (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n)
    {g : epbsSchema.Id} (hg : epbsSchema.output .final = some g) (v : V) (i : Nat) :
    ∀ x ∈ txs (finalChain (nodeAt (epbsHost ep (pubOf E) hn) rho v i)), x ∈ rho.readIdx g v i := by
  intro x hx
  change some Output.finalized = some g at hg
  obtain rfl := Option.some.inj hg
  obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 hx
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut (ep := ep) ⟨E, rho⟩ v i)
  obtain ⟨c, d, hcd⟩ := List.append_of_mem hb
  obtain ⟨A, hA, C, hC, hp, rfl, hanc, -⟩ := ProtocolBlocks.held_prefix hr
    (Store.cache_invariants _ _ _ _ hr).1 (d := c) (D := b) ⟨d, by
      change _ = finalChain (nodeAt (epbsHost ep (pubOf E) hn) rho v i)
      rw [hcd]; exact List.append_assoc c [b] d⟩
  obtain ⟨hbind, hxA⟩ := input_binds rho hn (v := v) (i := i) hA hC hp hxb
  -- the parent is not genesis, for which nobody holds an envelope
  have h0 : (eraseBlock A).slot ≠ 0 := by
    obtain ⟨e, he, hb⟩ := full_parent_envelope_atCut ⟨E, rho⟩ v i hA hC hbind
    have hg : A.root ≠ ep.genesisRoot := hb.2.2.1 ▸ held_envelope_root_ne rho v i e he
    rcases FGProjection.Calls.prov_iff.1 ((FGProjection.Calls.treeFrom_stateBefore rho (hn' := hn) i
      v).prov hA) with rfl | ⟨-, -, it, -, -, hAi, -⟩
    · exact absurd rfl hg
    · obtain ⟨Q, hQ, hQr⟩ := Store.parent_held hr hA (congrArg (·.parent) hAi)
      have := (Store.accepted_tree _ _ _ _ hr).2.1.2 Q hQ A hA
        ((congrArg (·.parent) hAi).trans (congrArg some hQr).symm)
      change A.slot ≠ 0
      omega
  change x ∈ Family.out (Reads.atCut (ep := ep) ⟨E, rho⟩ v i) .finalized
  rw [out_finalized_eq (ep := ep) ⟨E, rho⟩ v i]
  exact List.mem_eraseDups.2 (List.mem_flatMap.2
    ⟨_, full_on_final_path ⟨E, rho⟩ v i hA hC hbind hanc, mem_canonicalTxs_full h0 hxA⟩)

/-- On a causal run with the eager relay, every transaction of an accepted chain was submitted by
then: a builder pays with what it has. -/
theorem epbs_submitted (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) (hc : rho.Causal)
    (hrel : rho.relay = eagerRelay E rho.faultyAt rho.submit) {v : V} {i : Nat}
    (hi : HonestCut rho v i) {c} (ha : Accepted (nodeAt (epbsHost ep (pubOf E) hn) rho v i) c) :
    ∀ x ∈ txs c, ∃ w t, t ≤ rho.cutTime i ∧ x ∈ rho.submit w t := by
  obtain ⟨B, hB, -, rfl⟩ := ha
  intro x hx
  obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 hx
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut (ep := ep) ⟨E, rho⟩ v i)
  obtain ⟨d, d', hd⟩ := List.append_of_mem hb
  obtain ⟨A, hA, C, hC, hp, rfl, -, -⟩ := ProtocolBlocks.held_prefix hr hB (d := d) (D := b)
    ⟨d', by
      change _ = chainOf (nodeAt (epbsHost ep (pubOf E) hn) rho v i) B.root
      rw [hd]; exact List.append_assoc d [b] d'⟩
  obtain ⟨-, hxA⟩ := input_binds rho hn (v := v) (i := i) hA hC hp hxb
  -- the signer of the parent's bid had the transaction
  rcases FGProjection.Calls.prov_iff.1 ((FGProjection.Calls.treeFrom_stateBefore rho (hn' := hn) i
    v).prov hA) with rfl | ⟨o, ho, it, hm, hauth, hAi, -, hbid⟩
  · change x ∈ Blocks.decodeTxs 0 at hxA
    simp [Blocks.decodeTxs] at hxA
  have hbe : A.acPayload.bid = it.header.bid := congrArg (·.acPayload.bid) hAi
  have hview {x : Wire.Object (Fintype.card V)} (hx : x ∈ o.parts) : x ∈ rho.ViewIdx v i :=
    part_in_view rho ho hx
  have time {u : V} {j : Nat} {t : Time} (hs : rho.SendsAt u j t) (hji : j < i) :
      t ≤ rho.cutTime i := by
    have h := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace ⟨E, rho⟩ hv).cutTime_mono (j + 1) i
      hji hi.1
    change rho.cutTime (j + 1) ≤ rho.cutTime i at h
    rcases hs with he | ⟨_, he⟩ <;> simpa only [Run.cutTime, he, Event.time] using h
  by_cases hself : A.acPayload.bid.builder = A.proposer
  · have hsg : rho.signerOf o = some (rho.key A.proposer) := by
      obtain ⟨auth, msg, carried⟩ := o
      change auth = _ at hauth
      subst auth
      rfl
    obtain ⟨j, hji, t, hsend, hrel'⟩ := rho.released_before_of_causal hc
      (hview (Obj.Contains.refl o)) hsg
    rw [hbe, released_self_bid rho hsend hrel' hm hauth (by
      rw [← hbe, hself]; exact (rho.key.symm_apply_apply _).symm), Blocks.decode_encodeTxs] at hxA
    obtain ⟨w, τ, hτ, hw⟩ := mempool_submitted_by rho hrel hxA
    exact ⟨w, τ, hτ.trans (time hsend hji), hw⟩
  · obtain ⟨j, hji, t, hsend, hrel'⟩ := rho.released_before_of_causal hc (hview (hbid hself)) rfl
    rw [released_bid rho ⟨j, hsend, hrel'⟩ rfl, Blocks.decode_encodeTxs] at hxA
    obtain ⟨w, τ, hτ, hw⟩ := mempool_submitted_by rho hrel hxA
    exact ⟨w, τ, hτ.trans (time hsend hji), hw⟩

end Consensus.EpbsGoldilocks
end
