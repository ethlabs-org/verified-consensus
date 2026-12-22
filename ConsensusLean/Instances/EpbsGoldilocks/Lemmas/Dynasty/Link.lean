module
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyHost
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Link
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Effective
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.FinalAnc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
public import ConsensusLean.Lemmas.Model.Causal
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection

public section

/-! # The node of ePBS, for dynasties

`epbs_link` connects a run of `epbsFamily ep` to the calls of its node. With it, the facts of
`TraceLink` hold for ePBS with dynasties. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks Goldilocks.TableRule Goldilocks.DynastyRule FGProjection.RunCuts
  FGProjection.Calls

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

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
  before i hi k hk := by
    have hlen : k < (cuts rho hn).length := by
      rw [cuts_length]; exact hk.trans_le (offs_mono rho hn hi)
    obtain ⟨c, hc⟩ : ∃ c, (cuts rho hn)[k]? = some c := ⟨_, List.getElem?_eq_getElem hlen⟩
    obtain ⟨he, l, hk', -⟩ := cuts_inv rho hn hc
    have hci : c.1 < i := by
      by_contra! hle
      have := offs_mono rho hn hle
      omega
    obtain ⟨ev, hev⟩ : ∃ ev, rho.events[c.1]? = some ev := ⟨_, List.getElem?_eq_getElem he⟩
    rw [time_of hc, evTime_of hev]
    have h := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace ⟨E, rho⟩ hv).cutTime_mono
      (c.1 + 1) i hci hi
    change rho.cutTime (c.1 + 1) ≤ rho.cutTime i at h
    simpa only [Model.Run.cutTime, hev] using h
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

/-- **ePBS with dynasties: the facts about a node** that `faultsBelow_of_active` uses. -/
theorem epbs_finalFacts (rho : Model.Run (epbsFamily (withDynasties ep)) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {K : Advert} (hβ : K.params.β ≤ 1 / 3) :
    FinalFacts K dynasty (epbsHost (withDynasties ep) (pubOf E) hn) rho :=
  (epbs_link rho hn hv hc).finalFacts hv hβ (dynasty.quorum_rule _ _).symm

/-- **ePBS with dynasties: conflicting final reads convict a third of the weight of one table** that
both sides used, on every valid run without a hash collision. -/
theorem epbs_shared_accountable (rho : Model.Run (epbsFamily (withDynasties ep)) E)
    (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {K : Advert}
    (hα : K.params.α ≤ 1 / 3) {g : epbsSchema.Id} (hg : epbsSchema.output .final = some g) :
    SharedAccountable K dynasty (epbsHost (withDynasties ep) (pubOf E) hn) rho g := by
  have L := epbs_link rho hn hv hc
  change some Output.finalized = some g at hg
  obtain rfl := Option.some.inj hg
  refine shared_accountable hα (dynasty.quorum_rule _ _).symm (L.heldRun hv ?_ ?_)
  · intro u i v j hu hw su sw hF anc
    exact finalized_ledger_prefix ⟨E, rho⟩ u v i j L.local_.coherent su sw hF anc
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

/-- **ePBS with dynasties: heads extend the finalized block, and no block is held before its slot**,
on every valid run without a hash collision. -/
theorem epbs_headFacts (rho : Model.Run (epbsFamily (withDynasties ep)) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) :
    HeadFacts (epbsHost (withDynasties ep) (pubOf E) hn) rho :=
  (epbs_link rho hn hv hc).headFacts hv (dynasty.quorum_rule _ _).symm
    (fun _ _ h => epbs_head rho hn hv hc h) fun _ _ h => epbs_starts rho hn hv h

/-! ## Requests -/

/-- Every held ancestor of the finalized block is on the finalized path of the read. -/
private theorem on_final_path (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v i).node.fg.tree)
    (h : (Reads.atCut r v i).node.fg.Anc B (Reads.atCut r v i).node.fg.F) :
    ∃ status, (eraseBlock B, status) ∈ Family.chain (Reads.atCut r v i) .finalized := by
  let L := Reads.atCut r v i
  let Φ : Frame (Fintype.card V) := ⟨L.node.fg.tree, L.node.fg.F, ∅⟩
  have hAnc : Φ.Anc B Φ.F := h
  obtain ⟨-, hBound, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)
  have he := extends_pending_of_anc (Φ := eraseFrame Φ)
    (fun hp => by
      obtain ⟨s, hs⟩ := boundTree_iff.mp (boundTree_erase hBound) _ hp.2.1 _ hp.1 hp.2.2
      refine ⟨hs.2.1, ?_⟩
      cases s with
      | pending => exact hs.2.2.elim
      | full => exact Or.inr hs.2.2
      | empty => exact Or.inl hs.2.2) (anc_erase hAnc)
  obtain ⟨status, -, hm⟩ := mem_refinedPath_of_extends (Φ := eraseFrame Φ)
    (fun _ ⟨C, hC, hEq⟩ => hEq ▸ eraseBlock_mem_retained r v i hC)
    (Family.retained_headers r v i).2 ⟨B, hB, rfl⟩ he
  exact ⟨status, hm⟩

/-- **The final read contains every transaction of the finalized chain's inputs**
(`SetCorrect.read`), on every run. -/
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
  obtain ⟨s, hs⟩ := on_final_path ⟨E, rho⟩ v i hC hanc
  have h0 : (eraseBlock C).slot ≠ 0 := by
    have := (Store.accepted_tree _ _ _ _ hr).2.1.2 A hA C hC hp
    change C.slot ≠ 0
    omega
  change x ∈ Family.out (Reads.atCut ⟨E, rho⟩ v i) .finalized
  unfold Family.out
  refine List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨_, hs, ?_⟩)
  dsimp only
  split
  · exact absurd ‹_› h0
  · exact List.mem_append_left _ hxb

/-- A held block other than genesis is the beacon of an item that the node has seen, signed by the
block's proposer for its slot. -/
theorem epbs_held_seen (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n) {v : V} {i : Nat}
    {B} (hB : (nodeAt (epbsHost ep (pubOf E) hn) rho v i).fg.blocks B.root = some B)
    (hp : B.parent.isSome) :
    ∃ o ∈ rho.ViewIdx v i, ∃ it, o.msg = .item it ∧ o.auth = .signed B.proposer (.proposer B.slot) ∧
      B.input = it.input ∧ rho.signerOf o = some (rho.key B.proposer) := by
  rcases prov_iff.1 ((treeFrom_stateBefore rho (hn' := hn) i v).prov hB) with rfl |
    ⟨o, ho, it, hm, ha, hBi, -⟩
  · cases hp
  have hs : rho.signerOf o = some (rho.key B.proposer) := by
    obtain ⟨auth, msg, carried⟩ := o
    change auth = _ at ha
    subst auth
    rfl
  refine ⟨o, ?_, it, hm, ha, congrArg (·.input) hBi, hs⟩
  have H := allParts_iff.mp ((held_iff.mp (held_stateBefore rho i v)).1 o ho) o
    (by rw [Obj.parts_eq]; exact List.mem_cons_self)
  apply (rho.mem_viewIdx_iff).mpr
  rcases (src_iff rho).mp H with ⟨j, hj, O, t, he, hp⟩ | ⟨j, hj, t, he, hp⟩
  · exact ⟨j, O, hj, Or.inr ⟨t, he⟩, hp⟩
  · exact ⟨j, o, hj, Or.inl ⟨t, he, hp⟩, Obj.Contains.refl o⟩

/-- **An honest proposer makes up no transaction** (`SetCorrect.included`): a block of an honest
proposer carries only what the proposer's own inbox gave it by the start of the block's slot. -/
theorem epbs_included (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) :
    let N := epbsHost ep (pubOf E) hn
    ∀ v i, HonestCut rho v i → ∀ B, (nodeAt N rho v i).fg.blocks B.root = some B →
      B.parent.isSome → ∀ k, k.val = B.proposer.val →
        rho.point.HonestAt (rho.key k) (rho.cutTime i) → ∀ x ∈ Blocks.decodeTxs B.input,
          ∃ s, 0 ≤ s ∧ s ≤ N.P.slotTime B.slot ∧ x ∈ rho.inbox (rho.key k) s := by
  intro N v i hi B hB hp k hk hh x hx
  obtain rfl : k = B.proposer := Fin.ext hk
  obtain ⟨o, hview, it, hm, ha, hBin, hs⟩ := epbs_held_seen rho hn hB hp
  obtain ⟨j, -, t, hsend, hrel⟩ := rho.signed_seen_released hv hi.1 hview hh hs
  obtain ⟨hpos, rfl, he⟩ := released_proposer_item_tick_at (r := ⟨E, rho⟩) hsend hrel hm ha
  have hin := released_item_input (r := ⟨E, rho⟩) hpos he hrel hm
  rw [hBin, hin, Blocks.decode_encodeTxs] at hx
  unfold mempool at hx
  split at hx
  · cases hx
  · rename_i h0
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨m, hm, rfl⟩ : ∃ m ∈ List.range ((4 * E.ΔAC * B.slot : Time).toNat + 1),
      s = (m : Time) := by simpa using hs
    refine ⟨m, Int.natCast_nonneg m, ?_, hx⟩
    change (m : Int) ≤ 4 * E.ΔAC * (B.slot : Int)
    have := List.mem_range.1 hm
    dsimp only [Time] at *
    omega

/-- On a causal run with the eager relay, every transaction of an accepted chain was submitted. -/
theorem epbs_submitted (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n)
    (hc : rho.Causal) (hrel : rho.relay = eagerRelay E rho.faultyAt rho.submit) {v : V} {i : Nat}
    (hi : HonestCut rho v i) {c} (ha : Accepted (nodeAt (epbsHost ep (pubOf E) hn) rho v i) c) :
    ∀ x ∈ txs c, ∃ w t, x ∈ rho.submit w t := by
  obtain ⟨B, hB, -, rfl⟩ := ha
  intro x hx
  obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 hx
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut (ep := ep) ⟨E, rho⟩ v i)
  obtain ⟨d, d', hd⟩ := List.append_of_mem hb
  obtain ⟨A, -, C, hC, hp, rfl, -, -⟩ := ProtocolBlocks.held_prefix hr hB (d := d) (D := b)
    ⟨d', by
      change _ = chainOf (nodeAt (epbsHost ep (pubOf E) hn) rho v i) B.root
      rw [hd]; exact List.append_assoc d [b] d'⟩
  obtain ⟨o, ho, it, hm, hauth, hin, hs⟩ := epbs_held_seen rho hn (v := v) (i := i) hC
    (Option.isSome_iff_exists.2 ⟨_, hp⟩)
  obtain ⟨j, t, hsend, hrel'⟩ := rho.released_of_causal hc ⟨v, i, hi.1, hi.2, ho⟩ hs
  obtain ⟨hpos, rfl, he⟩ := released_proposer_item_tick_at (r := ⟨E, rho⟩) hsend hrel' hm hauth
  change x ∈ Blocks.decodeTxs C.input at hxb
  rw [hin, released_item_input (r := ⟨E, rho⟩) hpos he hrel' hm, Blocks.decode_encodeTxs] at hxb
  exact mempool_submitted_of_eager rho hrel hxb

end Consensus.EpbsGoldilocks
end
