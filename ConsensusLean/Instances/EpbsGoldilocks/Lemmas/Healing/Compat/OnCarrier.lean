module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OwnEmission
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # Post-reset fast locks lie on a protected line (beacon level)

Let `σ = slot(g) + 3` and let `P` be the protected beacon (G1: the revealed block `B`; G3: the
honest carrier `C`). `PostResetFastOnCarrier r g P` says that the beacon of every honest fast lock
of a slot at least `σ` is ancestry-comparable with `P` in every honest store that holds both.

Route, in the honest block universe `U = HonestBlocks r`:

* **Provenance**: a fast lock of slot `s` has at least half of the slot-`s` committee as counted
  signers, and each counted signer whose key is honest at the lock's writing time released a
  slot-`s` ballot whose target beacon descends from the lock's beacon.
* **Fault bound** (`CommitteeHonestHalf`): strictly fewer than half of each such committee's
  seats are faulty, so a counted signer is honest (`Compat.half_quorum_honest`).
* **Lock slot at or after `P`'s slot**: that honest ballot is comparable with `P` (the AC
  persistence of `P`'s line), so the lock's beacon, an ancestor of the ballot's target, is
  comparable with `P`.
* **Lock slot before `P`'s slot**: an honest ballot of a slot at least `P`'s slot descends from `P`
  and, being later than the lock, from the lock's beacon (the AC carry of an honest fast lock). Two
  ancestors of one block are comparable.
* **Coherence** (`Coherent U`, from `held_coherent` without a hash collision): roots are injective
  on `U`, and each store holds the parent chain of its blocks, so ancestry in `U` is ancestry in
  the store (`store_anc_of_honest_anc`).

The carry is where the optimistic count must meet `unlock`. It is stated at the
beacon level: status disagreements between honest readers (a payload one camp sampled and the other
did not) do not move a beacon off the line. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **`a` is emitted at event `j`** by a tally of its signer's node, honest at the tally's
time. -/
def EmittedAt (r : (epbsSystem ep V).Run) (a : HeadVote (Fintype.card V)) (j : Nat) : Prop :=
  ∃ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a ∧
    r.2.point.HonestAt (r.2.key a.signer) q.time

theorem emittedAt_iff {r : (epbsSystem ep V).Run} {a : HeadVote (Fintype.card V)} {j : Nat} :
    EmittedAt r a j ↔ ∃ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a ∧
      r.2.point.HonestAt (r.2.key a.signer) q.time := Iff.rfl

/-- A tally appended at event `j` with an emitted HEAD is `v`'s, at the time of that event,
where `v` is honest. -/
private theorem talliesAt_honest {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) :
    r.2.point.HonestAt v q.time := by
  have hv' : r.2.ExecutionValid := hv
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hh
  have hw : e.node = v := by
    by_contra hw
    have hsame : Reads.atCut r v (j + 1) = Reads.atCut r v j := by
      unfold Reads.atCut
      rw [r.2.stateBefore_succ he]
      congr 1
      cases e <;> exact Function.update_of_ne (Ne.symm hw) ..
    unfold Reads.talliesAt at hq
    dsimp only at hq
    rw [hsame, Nat.sub_self, List.take_zero, List.reverse_nil] at hq
    exact List.not_mem_nil hq
  have hmem : e ∈ r.2.events := List.mem_of_getElem? he
  rw [← ht, ← hw]
  exact hv'.honest_only e hmem

/-- **A HEAD released at the top level was emitted** at that event or before (stock
`HonestObjects.pool_vote`, `Goldilocks/Milestones/Spec/AC/Events.lean:135-136`, an obligation
there; here `Compat.recorded_of_release`). -/
theorem emittedAt_of_release {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} {τ : Time} {x : Wire.Object (Fintype.card V)}
    (hs : r.2.SendsAt (r.2.key a.signer) j τ) (hx : x ∈ r.2.releasesAt j)
    (hm : x.msg = .data (.ac (.head a))) : ∃ j' ≤ j, EmittedAt r a j' := by
  obtain ⟨j', hj', q, hq, hqe⟩ := Compat.recorded_of_release r hs hx hm
  exact ⟨j', hj', q, hq, hqe, talliesAt_honest hv hq hqe⟩

/-- **An own pool HEAD was emitted before the cut** or is backed by a seen object
(`Compat.recorded_or_backed_of_own`). -/
theorem emittedAt_or_backed_of_own {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (v : V) {i : Nat} (hi : i ≤ r.2.events.length) {a : HeadVote (Fintype.card V)} {u : Time}
    (ha : (a, u) ∈ (Reads.atCut r v i).node.ac.heads) (hk : a.signer = (Reads.atCut r v i).key) :
    (∃ j' < i, EmittedAt r a j') ∨ Wire.backed (Reads.atCut r v i).seen (.head a) := by
  have hkv : r.2.key a.signer = v := by
    rw [hk]
    change r.2.key (r.2.stateBefore i v).st.key = v
    rw [(Family.key_time_queuedHeads r hv v hi).1]
    exact r.2.key.apply_symm_apply v
  rcases Compat.recorded_or_backed_of_own r v i ha hk with ⟨j, hj, q, hq, hqe⟩ | hb
  · rw [← hkv] at hq
    exact Or.inl ⟨j, hj, q, hq, hqe, talliesAt_honest hv hq hqe⟩
  · exact Or.inr hb

/-- **A seen HEAD of a signer honest at the cut was released at the top level** by the signer's
key, at an earlier event. -/
theorem released_of_backed {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V}
    {i : Nat} (hi : i ≤ r.2.events.length) {a : HeadVote (Fintype.card V)}
    (hb : Wire.backed (Reads.atCut r v i).seen (.head a))
    (hk : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime i)) :
    ∃ j < i, ∃ τ, ∃ x : Wire.Object (Fintype.card V), r.2.SendsAt (r.2.key a.signer) j τ ∧
      x ∈ r.2.releasesAt j ∧ x.msg = .data (.ac (.head a)) := by
  have hv' : r.2.ExecutionValid := hv
  obtain ⟨x, hx, hm, hauth⟩ := hb
  have hauth' : x.auth = .signed a.signer (.c1 a.slot) := hauth
  have hsrc := (FGProjection.Calls.held_iff.mp
    (FGProjection.RunCuts.held_stateBefore r.2 i v)).1 x hx |>.self
  obtain ⟨j', hj', τ, O, hc, hxO⟩ : ∃ j' < i, ∃ τ, ∃ O : Wire.Object (Fintype.card V),
      ((r.2.SendsAt v j' τ ∧ O ∈ r.2.releasesAt j') ∨
        r.2.events[j']? = some (.deliver v O τ)) ∧ x ∈ O.parts := by
    rcases (FGProjection.RunCuts.src_iff r.2).mp hsrc with
      ⟨j', hj', O, τ, hd, hxO⟩ | ⟨j', hj', τ, hs, hr⟩
    · exact ⟨j', hj', τ, O, Or.inr hd, hxO⟩
    · exact ⟨j', hj', τ, x, Or.inl ⟨hs, hr⟩, Model.Obj.Contains.refl x⟩
  have hjl : j' < r.2.events.length := by omega
  have hτ : τ ≤ r.2.cutTime i := by
    have hev : r.2.events[j']? = some r.2.events[j'] := List.getElem?_eq_getElem hjl
    have hτ' : τ = r.2.events[j'].time := by
      rcases hc with ⟨hs, -⟩ | hd
      · rcases hs with h | ⟨_, h⟩ <;> rw [← Option.some.inj (h.symm.trans hev)] <;> rfl
      · rw [← Option.some.inj (hd.symm.trans hev)]; rfl
    have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (j' + 1) i (by omega) hi
    change r.2.cutTime (j' + 1) ≤ r.2.cutTime i at hmono
    simp only [Model.Run.cutTime, hev] at hmono
    rw [hτ']
    exact hmono
  have hk' : r.2.key a.signer ∉ r.2.faultyAt τ := fun hf => hk (r.2.faultyAt_mono hτ hf)
  obtain ⟨j'', hj'', τ', hs', hr'⟩ :=
    FGProjection.RunCuts.signed_part_released r.2 hv' hc hxO hauth' hk'
  exact ⟨j'', by omega, τ', x, hs', hr', hm⟩

/-- **A pool ballot of a signer honest at the cut was emitted before the cut.** -/
theorem pool_ballot_emitted {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V}
    {i : Nat} (hi : i ≤ r.2.events.length) {a : HeadVote (Fintype.card V)} {u : Time}
    (ha : (a, u) ∈ (Reads.atCut r v i).node.ac.heads)
    (hk : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime i)) :
    ∃ j' < i, EmittedAt r a j' := by
  have backed : Wire.backed (Reads.atCut r v i).seen (.head a) → ∃ j' < i, EmittedAt r a j' := by
    intro hb
    obtain ⟨j, hj, τ, x, hs, hx, hm⟩ := released_of_backed hv hi hb hk
    obtain ⟨j', hj', he⟩ := emittedAt_of_release hv hs hx hm
    exact ⟨j', by omega, he⟩
  rcases head_pool_backed_atCut r v i ha with hb | hown
  · exact backed hb
  · rcases emittedAt_or_backed_of_own hv v hi ha hown with h | hb
    · exact h
    · exact backed hb

/-! ### Honest stores in the honest block universe -/

/-! ### Provenance -/

open FGProjection FGProjection.RunCuts in
/-- A node's store only grows across an event (F2's `fg_tree_mono` through `state_offs`). -/
theorem store_tree_mono_atCut (r : (epbsSystem ep V).Run) (v : V) {j : Nat}
    (hj : j < r.2.events.length) :
    (Reads.atCut r v j).node.fg.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree := by
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hk : r.2.key (r.2.ownKey v) = v := r.2.key.apply_symm_apply v
  have off {i : Nat} (hi : i ≤ r.2.events.length) :
      ((runTrace r.2 hn).projFG.store (r.2.ownKey v) (offs r.2 hn i)) =
        (Reads.atCut r v i).node.fg := by
    have h := congrArg Prod.fst (state_offs r.2 hn hi (r.2.ownKey v))
    rw [hk] at h
    exact h
  have sub := fg_tree_mono r.2 hn (r.2.ownKey v) (offs_mono r.2 hn (Nat.le_succ j))
  rw [off hj.le, off hj] at sub
  exact sub

/-! ### Write record -/

/-! ### Assembly -/

end Consensus.EpbsGoldilocks

end
