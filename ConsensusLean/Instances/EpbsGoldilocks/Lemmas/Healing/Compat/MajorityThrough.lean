module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CoverThrough
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined

/-! # A cast walk passes a node above which a strict majority of single ballots lies

`walk_through_of_cover` for a signer set `H`, each with exactly one held ballot, supported and at
or above `x`, and more than half of a seat set `K` holding all participants: the tested-regular-lock
origin of the proposer's anchor. -/

public section

namespace Consensus.EpbsGoldilocks

variable {sp : Goldilocks.AC.ACParams}

/-- **The majority-supported node is below the raw cast walk head.** In the recorded cast walk
(`hA`, `hq`), let `x` (of beacon `b`) be above `aq`, and let every signer of `H ⊆ K` hold exactly
one ballot in `q.heads`, supported and at or above `x`, with the participants inside `K` and
`|K| < 2|H|`. If every edge `B → C` between `aq` and `x` has `C`'s PENDING node and `B`'s chosen
status in the walk domain `dq` and an older split (`B.slot + 2 ≤ slot`), and a refined `x` is in
`dq` with `b.slot + 2 ≤ slot`, then `x` is below the raw walk head. -/
theorem walk_through_of_majority {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hq : q.walkDomain = some (aq, dq)) (hTree : q.frame.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree)
    {x : Node} {b : Beacon sp.n} (hb : b ∈ q.frame.tree) (hxb : x.root = b.root)
    (hax : Extends q.frame aq x) (H K : Finset (Fin sp.n)) (hHK : H ⊆ K)
    (hPK : q.heads.participants ⊆ K) (hMaj : K.card < 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
      Extends q.frame x a.target ∧ ∀ a' ∈ q.heads.held, a'.signer = k → a' = a)
    (hDom : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ x →
      dq ⟨C.root, .pending⟩ ∧ dq ⟨B.root, st⟩ ∧ B.slot + 2 ≤ sp.slot q.time)
    (hHere : x.status ≠ .pending → dq x ∧ b.slot + 2 ≤ sp.slot q.time) :
    Extends q.frame x (AC.walk sp A q.frame q.time false).2.1 := by
  classical
  have hHP : H ⊆ q.heads.participants := by
    intro k hk
    obtain ⟨a, ha, rfl, -⟩ := hVotes k hk
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  refine walk_through_of_cover hA hq hTree hRoot hb hxb hax .refl H (fun k hk => ?_) ?_ hDom hHere
  · obtain ⟨a, ha, hak, hs, hxa, -⟩ := hVotes k hk
    exact ⟨hHP hk, Or.inr ⟨a, ha, hak, hs, hxa⟩⟩
  -- no signer of `H` equivocates, so the bad signers are participants outside `H`
  · refine (Finset.card_le_card (t := K \ H) fun k hk => ?_).trans_lt (by
      rw [Finset.card_sdiff_of_subset hHK]; omega)
    obtain ⟨hkP, h⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_sdiff.mpr ⟨hPK hkP, fun hkH => h.elim (· hkH) fun hlt => ?_⟩
    obtain ⟨a, -, -, -, -, hu⟩ := hVotes k hkH
    exact not_lt_of_ge (Finset.card_le_one.mpr fun c hc d hd =>
      (hu c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).trans
        (hu d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2).symm) hlt

end Consensus.EpbsGoldilocks

end
