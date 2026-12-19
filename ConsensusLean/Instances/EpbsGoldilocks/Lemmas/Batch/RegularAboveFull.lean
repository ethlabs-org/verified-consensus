module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # The regular confirmation above a FULL node, with the anchor on that node's line

`regular_confirms_above` and `onChain_of_regular_above` ask the anchor before the tick to be
comparable with every honest batch target. That suffices for PENDING but not for FULL: an
equivocating slot-`σ` proposer can split the honest batch between two children of
`x = ⟨b, FULL⟩`, so an anchor on one child is incomparable with the honest targets on the
other, while both children still extend `x`.

Here the anchor need only be comparable with `x`. When the anchor is not below `x`, the
confirmed candidate may be vetoed and then is not recorded, so the record before the tick must
already be at or above `x`; it is, since the anchor is then a live lock target above `x` and
every rooted stored lock is below the record (`record_above_of_anchor`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

namespace AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

open Classical in
/-- **Regular confirmation above `x` with the anchor on `x`'s line.** As
`regular_confirms_above`, with the anchor comparable with `x` only, and the record before the
tick at or above `x` whenever the anchor is not below `x`. -/
theorem regular_confirms_above_x (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {s : Nat} {x : Node}
    (hx : Confirmation.Candidate Φ s x) (hgen : x.root ≠ sp.genesisRoot)
    (seats H : Finset (Fin sp.n)) (hHs : H ⊆ seats) (hseats : seats.card = sp.committeeSize)
    (hFault : 3 * (seats \ H).card < seats.card)
    (hPart : (A.headView Φ s ⊤).participants ⊆ seats)
    (hVotes : ∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
      a ∈ (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support ∧ Extends Φ x a.target ∧
      ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a)
    (hAnchor : Extends Φ x (anchor sp A Φ t) ∨ Extends Φ (anchor sp A Φ t) x)
    (hAbove : ¬ Extends Φ (anchor sp A Φ t) x → Extends Φ x A.latestConfirmed) :
    Extends Φ x (regular sp A Φ t s).latestConfirmed ∧
      (∃ y, Extends Φ x y ∧ (⟨y, s, true, fastExpiry sp A Φ t s⟩ : Lock) ∈
        (regular sp A Φ t s).locks) ∧
      ∀ l ∈ (regular sp A Φ t s).locks,
        l ∈ live sp A Φ t ∨ (l.slot = s ∧ (Extends Φ x l.target ∨ Extends Φ l.target x)) := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  let D : Declaration sp.n Node := {A.headView Φ s ⊤ with
    support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support}
  have hD : D.participants ⊆ seats := hPart
  have hsd := Finset.card_sdiff_add_card_inter seats H
  rw [Finset.inter_eq_right.mpr hHs] at hsd
  have hpS := Finset.card_le_card hD
  have hown {k} (hk : k ∈ H) : ∃ a ∈ D.held, a.signer = k ∧ a ∈ D.support ∧ Extends Φ x a.target ∧
      D.held.filter (fun v => v.signer = k) = {a} := by
    obtain ⟨a, ha, hka, hs, hb, hu⟩ := hVotes k hk
    refine ⟨a, ha, hka, hs, hb, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu v h.1 h.2, fun h => h ▸ ⟨ha, hka⟩⟩
  have hux : H.card ≤ D.score (Extends Φ x) := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨a, ha, rfl, hs, hb, he⟩ := hown hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    rw [he]
    simp only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton, exists_eq_left]
    exact ⟨hs, hb⟩
  -- a node with more than the faulty share of positives is on `x`'s line
  have line : ∀ y, (seats \ H).card < D.score (Extends Φ y) →
      Extends Φ x y ∨ Extends Φ y x := by
    intro y hy
    by_contra hno
    unfold Declaration.score at hy
    refine absurd hy (not_lt.mpr (Finset.card_le_card ?_))
    intro k hk
    obtain ⟨hp, hk⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_sdiff.mpr ⟨hD hp, fun hkH => ?_⟩
    obtain ⟨a, -, -, -, hxa, he⟩ := hown hkH
    rw [he] at hk
    simp only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton,
      exists_eq_left] at hk
    exact hno (extends_total hRoot hxa hk.2)
  have hpH : H.card ≤ D.participants.card := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨a, ha, rfl, -⟩ := hown hk
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hxs : (seats \ H).card < D.score (Extends Φ x) := by omega
  have hroot : ∀ {p : Node → Prop}, (∀ y, p y → Confirmation.Candidate Φ s y) →
      ∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root := by
    intro p hp y hy
    obtain ⟨B, hB, -, hr, -⟩ := hp y hy
    exact ⟨B, hB, hr⟩
  let pc := fun y => Confirmation.Candidate Φ s y ∧ D.participants.card < 2 * D.score (Extends Φ y)
  have hxc : pc x := ⟨hx, by omega⟩
  obtain ⟨c, hc⟩ := Confirmation.deepest_exists hTree hxc (hroot fun y hy => hy.1)
  have hcs := (Confirmation.deepest_spec hc).1
  have hxc' : Extends Φ x c :=
    Confirmation.extends_deepest hTree hRoot hc hxc (line c (by have := hcs.2; omega))
  have hget : Confirmation.getConfirmation Φ s D = some c := hc
  have hxv : ¬ veto sp A Φ t x := fun hv => hAnchor.elim hv.1 hv.2
  unfold regular
  dsimp only
  rw [hget]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · split_ifs with hv
    · exact hAbove fun hax => hv.2 (hax.trans hxc')
    · unfold record
      split
      · exact hxc'.trans (by assumption)
      · exact hxc'
  · let pf := fun y => (Confirmation.Candidate Φ s y ∧ y ≠ ⟨sp.genesisRoot, .pending⟩ ∧
      Extends Φ y c ∧ ¬veto sp A Φ t y) ∧ sp.committeeSize ≤ 2 * D.score (Extends Φ y)
    have hxf : pf x := ⟨⟨hx, fun h => hgen (congrArg Node.root h), hxc', hxv⟩, by omega⟩
    obtain ⟨f, hf⟩ := Confirmation.deepest_exists hTree hxf (hroot fun y hy => hy.1.1)
    have hfs := (Confirmation.deepest_spec hf).1
    refine ⟨f, Confirmation.extends_deepest hTree hRoot hf hxf
      (extends_total hRoot hxc' hfs.1.2.2.1), ?_⟩
    apply List.mem_append_left
    apply List.mem_append_left
    rw [hf]
    exact List.mem_singleton_self _
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · cases hf : Confirmation.deepest Φ _ with
        | none => rw [hf] at hl; simp at hl
        | some y =>
          rw [hf] at hl
          obtain rfl := List.mem_singleton.mp hl
          exact Or.inr ⟨rfl, extends_total hRoot hxc' (Confirmation.deepest_spec hf).1.1.2.2.1⟩
      · cases hz : Confirmation.deepest Φ _ with
        | none => rw [hz] at hl; simp at hl
        | some y =>
          rw [hz] at hl
          obtain rfl := List.mem_singleton.mp hl
          exact Or.inr ⟨rfl, extends_total hRoot hxc' (Confirmation.deepest_spec hz).1.1.2.2.1⟩
    · exact Or.inl hl

/-- **The record is above `x` when the anchor is.** With every rooted stored lock below the
record (the run invariant `storedLock_le_record_atCut`) and `x` above the finalized root, an
anchor on `x`'s line and not below `x` puts the record at or above `x`. -/
theorem record_above_of_anchor {x : Node} (hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x)
    (hCov : ∀ l ∈ A.locks, (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ l.target A.latestConfirmed)
    (hAnchor : Extends Φ x (anchor sp A Φ t) ∨ Extends Φ (anchor sp A Φ t) x)
    (hn : ¬ Extends Φ (anchor sp A Φ t) x) : Extends Φ x A.latestConfirmed := by
  have hxa := hAnchor.resolve_right hn
  rcases anchor_cases (sp := sp) (A := A) (Φ := Φ) (t := t) with ha | ⟨l, hl, ha⟩
  · exact (hn (ha ▸ hFx)).elim
  · obtain ⟨l₀, hl₀, -, hr, -, -, -, -, hll₀⟩ := mem_live hl
    exact ((ha ▸ hxa).trans hll₀).trans (hCov l₀ hl₀ hr)

end AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Regular tick to the confirmed read of a status node, anchor on `x`'s line.** As
`onChain_of_regular_above`, with the anchor before the tick comparable with `x = ⟨B, status⟩`
only; `x` is above the finalized root of the tick's frame and every rooted stored lock before
the tick is below the record (`storedLock_le_record_atCut`), so a vetoed confirmation still
leaves the record above `x`. -/
theorem onChain_of_regular_above_x {r : (epbsSystem ep V).Run} {v : V} {T : Time}
    {B : Beacon (Fintype.card V)} {status : Status} {s : Nat}
    (A : State (Fintype.card V)) (Φ : Frame (Fintype.card V))
    (seats H : Finset (Fin (Fintype.card V)))
    (h : let L := localAt ep r v T
      let Ψ := Goldilocks.Node.frame L.node
      let sp := Family.params L
      let x : Node := ⟨B.root, status⟩
      -- the tick's frame
      Φ.tree.Finite ∧ Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) Φ.tree ∧
      Confirmation.Candidate Φ s x ∧ x.root ≠ sp.genesisRoot ∧
      -- B1: the early view of the batch
      H ⊆ seats ∧ seats.card = sp.committeeSize ∧ 3 * (seats \ H).card < seats.card ∧
      (A.headView Φ s ⊤).participants ⊆ seats ∧
      (∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
        a ∈ (A.headView Φ s (AC.ETime.of (sp.ts s + 2 * sp.Δ))).support ∧ Extends Φ x a.target ∧
        ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a) ∧
      -- B2: the anchor is on `x`'s line, rooted stored locks are below the record, and live
      -- locks are on `x`'s line
      Extends Φ ⟨Φ.F.root, .pending⟩ x ∧
      (Extends Φ x (AC.anchor sp A Φ T) ∨ Extends Φ (AC.anchor sp A Φ T) x) ∧
      (∀ l ∈ A.locks, (∃ C ∈ Φ.tree, C.root = l.target.root) →
        Extends Φ l.target A.latestConfirmed) ∧
      (∀ l ∈ AC.live sp A Φ T, Extends Φ x l.target ∨ Extends Φ l.target x) ∧
      -- the read frame
      Ψ.F ∈ Ψ.tree ∧ B ∈ Ψ.tree ∧ Extends Ψ ⟨Ψ.F.root, .pending⟩ x ∧
      AC.domain sp L.node.ac Ψ Ψ.tree x ∧
      (∀ C ∈ Φ.tree, ∀ D ∈ Ψ.tree, C.root = D.root → C = D) ∧
      (∀ C ∈ Ψ.tree, ∀ D ∈ Φ.tree, D.parent = some C.root → D ∈ Ψ.tree) ∧
      -- the read state is the tick's result, one slot later
      L.time = T ∧ sp.slot T = s + 1 ∧
      L.node.ac.locks = (AC.regular sp A Φ T s).locks ∧
      L.node.ac.latestConfirmed = (AC.regular sp A Φ T s).latestConfirmed) :
    ∃ observed, (status = .pending ∨ status = observed) ∧
      OnChain ep r .confirmed v T B observed := by
  classical
  obtain ⟨hTree, hRoot, hCand, hgen, hHs, hseats, hFault, hPart, hVotes, hFxΦ, hAnch, hCov, hLive,
    hF, hB, hFxΨ, hDom, hSame, hClosed, hTime, hSlot, hLocks, hRec⟩ := h
  let x : Node := ⟨B.root, status⟩
  have hxΨ : ∃ X ∈ (Goldilocks.Node.frame (localAt ep r v T).node).tree, X.root = x.root :=
    ⟨B, hB, rfl⟩
  have move {x y : Node} (hx : ∃ X ∈ (Goldilocks.Node.frame (localAt ep r v T).node).tree,
      X.root = x.root) (hxy : Extends Φ x y) :=
    extends_transport hSame hClosed hx hxy
  obtain ⟨hRecΦ, ⟨y, hxy, hLock⟩, hAll⟩ := AC.regular_confirms_above_x hTree hRoot hCand hgen
    seats H hHs hseats hFault hPart hVotes hAnch (AC.record_above_of_anchor hFxΦ hCov hAnch)
  refine onChain_of_locks ⟨hF, hB, hFxΨ, ?_, hDom, ?_, ?_⟩
  · rw [hRec]
    exact (move hxΨ hRecΦ).1
  · obtain ⟨hy, hyr⟩ := move hxΨ hxy
    refine ⟨⟨y, s, true, _⟩, hLocks ▸ hLock, ?_, hy, hyr⟩
    rw [hTime]
    exact AC.slot_le_fastExpiry (sp := Family.params (localAt ep r v T)) (A := A) (Φ := Φ)
      (t := T) (s := s) (by omega)
  · intro l hl _ hr
    rw [hLocks] at hl
    rcases hAll l hl with hl | ⟨-, h | h⟩
    · rcases hLive l hl with h | h
      · exact Or.inl (move hxΨ h).1
      · exact Or.inr (move hr h).1
    · exact Or.inl (move hxΨ h).1
    · exact Or.inr (move hr h).1

end Consensus.EpbsGoldilocks

end
