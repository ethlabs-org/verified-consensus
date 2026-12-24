module
public import ConsensusLean.Milestones.SysOf
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Calls
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Held
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Bids
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Model.Invented
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection

public section

/-! # ePBS nodes invent no transaction

A transaction that an honest node reads is in the input of a block that it holds, or in a payload
that such a block commits to. The block is in the node's view, signed by its proposer, and it
carries the builder's signed bid unless the proposer builds the payload itself. If the signer is
still honest and no signature was forged, the input, or the payload that the bid commits to, is the
signer's mempool. -/

namespace Consensus.EpbsGoldilocks
open Goldilocks Model Family FGProjection FGProjection.Calls FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- Every part of an object that the node has processed is in its view. -/
private theorem part_in_view (rho : Model.Run (epbsFamily ep) E) {v : V} {i : Nat}
    {o x : Wire.Object (Fintype.card V)} (ho : o ∈ (rho.stateBefore i v).st.seen)
    (hx : x ∈ o.parts) : x ∈ rho.ViewIdx v i := by
  have H := allParts_iff.mp ((held_iff.mp (held_stateBefore rho i v)).1 o ho) x hx
  apply (rho.mem_viewIdx_iff).mpr
  rcases (src_iff rho).mp H with ⟨j, hj, O, t, he, hp⟩ | ⟨j, hj, t, he, hp⟩
  · exact ⟨j, O, hj, Or.inr ⟨t, he⟩, hp⟩
  · exact ⟨j, x, hj, Or.inl ⟨t, he, hp⟩, Obj.Contains.refl x⟩

private theorem mem_collect {n : Nat} (blocks : List (Beacon n)) (k : Nat) (x : Node)
    {y : Beacon n × Status} (hy : y ∈ refinedPath.collect blocks k x) : y.1 ∈ blocks := by
  induction k generalizing x with
  | zero => cases hy
  | succ k ih =>
    rw [refinedPath.collect] at hy
    split at hy
    · cases hy
    · rename_i B hB
      dsimp only at hy
      rcases List.mem_append.1 hy with hy | hy
      · split at hy
        · cases hy
        · exact ih _ hy
      · obtain rfl := List.mem_singleton.1 hy
        exact List.mem_of_find?_eq_some hB

/-- What a block of the slot `s` lists. -/
private theorem mem_block {p : Model.Public} {k : Fin p.n} {s : Nat} {it : Wire.Item p.n}
    {cs : List (Wire.Object p.n)} (h0 : s ≠ 0) (hs : it.slot = s) :
    (∀ y ∈ Blocks.decodeTxs it.input,
      y ∈ epbsTxs ep p (.mk (.signed k (.proposer s)) (.item it) cs)) ∧
    (it.header.bid.builder = k → ∀ y ∈ Blocks.decodeTxs it.header.bid.digest,
      y ∈ epbsTxs ep p (.mk (.signed k (.proposer s)) (.item it) cs)) := by
  simp only [epbsTxs]
  rw [ite_eq_left ⟨h0, hs⟩]
  refine ⟨fun y hy => List.mem_append_left _ hy, fun h y hy => List.mem_append_right _ ?_⟩
  rw [ite_eq_left h]
  exact hy

private theorem mem_bid {p : Model.Public} {b : Bid p.n} {y : Tx}
    (hy : y ∈ Blocks.decodeTxs b.digest) :
    y ∈ epbsTxs ep p (Wire.acObj b.builder (.bid b)) := by
  simp only [epbsTxs, Wire.acObj, Wire.msgRole]
  rw [ite_eq_left trivial]
  exact hy

/-- **Nodes invent no transaction** (`AlwaysRun.noneInvented`), for any quorum rule. -/
theorem epbs_noneInvented (rho : Model.Run (epbsFamily ep) E) (hs : rho.StructuralValid) :
    (∀ c g, epbsSchema.output c = some g → ∀ v i, i ≤ rho.events.length →
      rho.point.HonestAt v (rho.cutTime i) → ∀ x ∈ rho.readIdx g v i,
        (∃ u t, 0 ≤ t ∧ t ≤ rho.cutTime i ∧ x ∈ rho.inbox u t) ∨
        ∃ o ∈ rho.ViewIdx v i, x ∈ epbsTxs ep (pubOf E) o ∧
          ∃ u ∈ rho.faultyAt (rho.cutTime i), rho.signerOf o = some u) ∨
      rho.Forgery ∨ rho.HashCollision := by
  by_cases hf : rho.Forgery
  · exact .inr (.inl hf)
  have hv : rho.ExecutionValid := ⟨hs, hf⟩
  refine .inl fun _ g _ v i hi _ x hx => ?_
  have hn : 0 < (pubOf E).n := Fintype.card_pos_iff.mpr ⟨v⟩
  -- A signed object in the view: its signer is faulty, or released it with its mempool.
  have source {o : Wire.Object (Fintype.card V)} {k : Fin (Fintype.card V)}
      (ho : o ∈ rho.ViewIdx v i) (hsg : rho.signerOf o = some (rho.key k))
      (hin : x ∈ epbsTxs ep (pubOf E) o)
      (hx : ∀ j t, rho.SendsAt (rho.key k) j t → o ∈ rho.releasesAt j →
        x ∈ mempool rho.inbox (rho.key k) t) :
      (∃ u t, 0 ≤ t ∧ t ≤ rho.cutTime i ∧ x ∈ rho.inbox u t) ∨
        ∃ o ∈ rho.ViewIdx v i, x ∈ epbsTxs ep (pubOf E) o ∧
          ∃ u ∈ rho.faultyAt (rho.cutTime i), rho.signerOf o = some u := by
    by_cases hk : rho.key k ∈ rho.faultyAt (rho.cutTime i)
    · exact .inr ⟨o, ho, hin, _, hk, hsg⟩
    · obtain ⟨j, hj, t, hse, hr⟩ := rho.signed_seen_released hv hi ho hk hsg
      exact .inl (rho.inbox_of_mempool hs hi hj hse (hx j t hse hr))
  change x ∈ Family.out (Reads.atCut ⟨E, rho⟩ v i) g at hx
  unfold Family.out at hx
  obtain ⟨⟨B, s⟩, hB, hx⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hx)
  dsimp only at hx
  split at hx
  · cases hx
  rename_i hslot
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (mem_collect _ _ _ hB)
  obtain ⟨-, -, D, hD, hDe⟩ := (headers_iff _).1 (headers_atCut ⟨E, rho⟩ v i) e he
  have hroot : D.root = e.1.root := by rw [← hDe]; rfl
  have hDt : D ∈ (rho.stateBefore i v).st.node.fg.tree := by
    change _ = some D
    rw [hroot]; exact hD
  rw [← hDe] at hx hslot
  obtain rfl | ⟨o, ho, it, hm, ha, hDi, -, hbid⟩ :=
    prov_iff.1 ((treeFrom_stateBefore rho (hn' := hn) i v).prov hDt)
  · exact absurd rfl hslot
  have hview := part_in_view rho ho (Obj.Contains.refl o)
  have hsg : rho.signerOf o = some (rho.key D.proposer) := by
    obtain ⟨auth, msg, carried⟩ := o
    change auth = _ at ha
    subst auth
    rfl
  have hsay : (∀ y ∈ Blocks.decodeTxs it.input, y ∈ epbsTxs ep (pubOf E) o) ∧
      (it.header.bid.builder = D.proposer →
        ∀ y ∈ Blocks.decodeTxs it.header.bid.digest, y ∈ epbsTxs ep (pubOf E) o) := by
    obtain ⟨auth, msg, carried⟩ := o
    change auth = _ at ha
    change msg = _ at hm
    subst auth msg
    exact mem_block hslot (congrArg (·.slot) hDi).symm
  have hin : D.input = it.input := congrArg (·.input) hDi
  have hbe : D.acPayload.bid = it.header.bid := congrArg (·.acPayload.bid) hDi
  rcases List.mem_append.1 hx with hx | hx
  · refine source hview hsg (hsay.1 x (hin ▸ hx)) fun j t hse hr => ?_
    obtain ⟨hpos, rfl, het⟩ := released_proposer_item_tick_at (r := ⟨E, rho⟩) hse hr hm ha
    have h := released_item_input (r := ⟨E, rho⟩) hpos het hr hm
    change x ∈ Blocks.decodeTxs D.input at hx
    rwa [hin, h, Blocks.decode_encodeTxs] at hx
  · split at hx
    swap
    · cases hx
    obtain ⟨P, hP, hx⟩ := List.mem_flatMap.1 hx
    have hbind := List.find?_some (Option.mem_toList.1 hP)
    have hpay : P.1.payload = D.acPayload.bid.digest := (@of_decide_eq_true _ (_) hbind).2.2.2
    rw [hpay] at hx
    by_cases hself : D.acPayload.bid.builder = D.proposer
    · refine source hview hsg (hsay.2 (hbe ▸ hself) x (hbe ▸ hx)) fun j t hse hr => ?_
      have h := released_self_bid rho hse hr hm ha (by
        rw [← hbe, hself]; exact (rho.key.symm_apply_apply _).symm)
      rwa [hbe, h, Blocks.decode_encodeTxs] at hx
    · refine source (part_in_view rho ho (hbid hself)) rfl (mem_bid hx) fun j t hse hr => ?_
      have h := released_bid rho ⟨j, hse, hr⟩ rfl
      rwa [h, Blocks.decode_encodeTxs] at hx

end Consensus.EpbsGoldilocks
end
