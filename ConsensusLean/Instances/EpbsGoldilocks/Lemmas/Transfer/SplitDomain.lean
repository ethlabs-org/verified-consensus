module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree

/-! # The rival status at a replayed binding edge

At a binding edge `B → C` (status `st`) on the cast frame's ancestry of the unique current-slot
proposal `Q`, with `B` of slot at most `k` (the frames agree on blocks and viable heads up to slot
`k`), membership of the *rival* node `⟨B, σ⟩` (`σ ≠ st`) in the cast walk's restricted domain gives
its membership in the proposer's unrestricted domain (`domain_empty_of_cast`,
`domain_full_of_cast`, the latter with the proposer's readiness of `B`). The viable witness of a
rival node cannot be `Q`: `Q` is reached through `C`, the only child of `B` on its ancestry. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

/-- Slots grow along ancestry in a bound tree. -/
private theorem slot_le_of_anc {T : Set (Beacon n)} (hBound : BoundTree T) {X Y : Beacon n}
    (h : Goldilocks.Anc T X Y) : X.slot ≤ Y.slot := by
  induction h with
  | refl => exact le_rfl
  | tail _ hp ih =>
    obtain ⟨st, hs⟩ := boundTree_iff.mp hBound _ hp.2.1 _ hp.1 hp.2.2
    exact ih.trans hs.2.1.le

/-- Ancestry below slot `k` carries to a frame with the same blocks up to slot `k`. -/
private theorem anc_transfer {Φ Ψ : Frame n} {k : Nat} (hBound : BoundTree Φ.tree)
    (hTree : {X ∈ Ψ.tree | X.slot ≤ k} = {X ∈ Φ.tree | X.slot ≤ k}) {X W : Beacon n}
    (h : Φ.Anc X W) (hW : W ∈ Φ.tree) (hWs : W.slot ≤ k) : Ψ.Anc X W := by
  revert hW hWs
  induction h with
  | refl => exact fun _ _ => .refl
  | @tail P W' _ hp ih =>
    intro hW hWs
    obtain ⟨st, hs⟩ := boundTree_iff.mp hBound _ hp.2.1 _ hp.1 hp.2.2
    have hPs : P.slot ≤ k := hs.2.1.le.trans hWs
    exact (ih hp.1 hPs).tail ⟨(hTree.ge ⟨hp.1, hPs⟩).1, (hTree.ge ⟨hW, hWs⟩).1, hp.2.2⟩

/-- The recorded domain of a walk input lies in a walk domain over a subset of its frame. -/
theorem domain_of_walkInput {sp : Goldilocks.AC.ACParams} {q : Tally sp.n} {A : State sp.n}
    {proposer : Bool} (hA : WalkInput sp q proposer A) {a : Node} {d : Node → Prop}
    (hq : q.walkDomain = some (a, d)) {x : Node} (hx : d x) :
    ∃ S ⊆ q.frame.tree, AC.domain sp A q.frame S x := by
  have h1 : (AC.walk sp A q.frame q.time proposer).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) := by rw [show _ = _ from hA]; exact hq
  simp only [AC.walk, List.head?_cons, Option.bind_some, Option.some.injEq,
    Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1
  rcases hx.1 with ⟨hdom, -⟩ | ⟨-, -, -, hdom⟩
  · refine ⟨_, ?_, hdom⟩
    split
    · exact subset_rfl
    · exact fun B hB => hB.1
  · exact ⟨_, subset_rfl, hdom⟩

/-- The proposer's recorded domain contains its unrestricted walk domain. -/
theorem dp_of_domain {sp : Goldilocks.AC.ACParams} {p : Tally sp.n} {P : State sp.n}
    (hP : WalkInput sp p true P) {a : Node} {d : Node → Prop}
    (hp : p.walkDomain = some (a, d)) {x : Node}
    (hx : AC.domain sp P p.frame p.frame.tree x) : d x := by
  have h1 : (AC.walk sp P p.frame p.time true).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) := by rw [show _ = _ from hP]; exact hp
  simp only [AC.walk, List.head?_cons, Option.bind_some, Option.some.injEq,
    Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1
  exact ⟨Or.inl ⟨by simpa using hx, by simp⟩, by simp⟩

end Consensus.EpbsGoldilocks

end
