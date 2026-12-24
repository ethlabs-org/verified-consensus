module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk

/-! # An honest next-slot HEAD vote stays on the candidate's line

The cut-down A1.1 step of G4(b): a voter of a later slot whose merged view of the candidate's
slot holds more than two thirds of the seats as unique resolved votes above the candidate, whose
anchor after the batch unlock is on the candidate's line, and whose walk domain contains that
line, votes at or above the candidate. The domain hypothesis is the FG viability of the line;
the readiness hypothesis is the sample timeliness of its FULL ancestors. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- The beacon of a node with a root in the frame carries that root. -/
theorem beacon_spec {x : Node} (h : ∃ B ∈ Φ.tree, B.root = x.root) :
    beacon sp Φ x ∈ Φ.tree ∧ (beacon sp Φ x).root = x.root := by
  classical
  unfold beacon
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- The anchor has a root in the frame. -/
theorem anchor_root (hF : Φ.F ∈ Φ.tree) :
    ∃ B ∈ Φ.tree, B.root = (anchor sp A Φ t).root := by
  rcases anchor_cases (sp := sp) (A := A) (Φ := Φ) (t := t) with h | ⟨l, hl, h⟩
  · rw [h]; exact ⟨Φ.F, hF, rfl⟩
  · rw [← h]; exact live_root hl

/-- A node at or below a node of `B` is that node, or at or below `B`'s PENDING node. -/
theorem extends_status_cases {a : Node} {B : Beacon sp.n} {i : Status}
    (h : Extends Φ a ⟨B.root, i⟩) : a = ⟨B.root, i⟩ ∨ Extends Φ a ⟨B.root, .pending⟩ := by
  rcases h.cases_tail with h | ⟨c, hac, A, hA, hAr, ⟨hi, hcr, -⟩ | ⟨hcp, -⟩⟩
  · exact Or.inl h.symm
  · have : c = ⟨B.root, .pending⟩ := (Node.mk.injEq ..).mpr ⟨hAr.symm.trans hcr.symm, hi⟩
    exact Or.inr (this ▸ hac)
  · obtain rfl : i = .pending := hcp
    exact Or.inr h

/-- **The voter's walk head is at or above the candidate `⟨b, i⟩`.** -/
private theorem walk_extends (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {b : Beacon sp.n} {i : Status} (hb : b ∈ Φ.tree) (hbs : b.slot < sp.slot t)
    (hi : i ≠ .pending → b.slot + 1 < sp.slot t)
    (seats Hn : Finset (Fin sp.n)) (hHs : Hn ⊆ seats) (hFault : 2 * (seats \ Hn).card < seats.card)
    (hPart : (views sp A Φ t false).participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ a ∈ (views sp A Φ t false).held, a.signer = k ∧
      a ∈ (views sp A Φ t false).support ∧ Extends Φ ⟨b.root, i⟩ a.target ∧
      ∀ a' ∈ (views sp A Φ t false).held, a'.signer = k → a' = a)
    (hWalk : ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      (Extends Φ ⟨b.root, i⟩ a ∨ Extends Φ a ⟨b.root, i⟩) ∧
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, i⟩ → d x)
    (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y) :
    Extends Φ ⟨b.root, i⟩ (walk sp A Φ t false).2.1 := by
  classical
  unfold walk at hWalk ⊢
  dsimp only at hWalk ⊢
  obtain ⟨hAnchor, hDom'⟩ := hWalk _ _ rfl
  have hDom := fun x (hx : Extends Φ x ⟨b.root, i⟩) =>
    hDom' x (hAnch x (root_of_extends_left ⟨b, hb, rfl⟩ hx)) hx
  generalize unlock sp A Φ t _ _ = U at hAnchor hDom ⊢
  obtain ⟨hB, hBr⟩ := beacon_spec (sp := sp) (anchor_root (A := U) (t := t) hF)
  have ha : (⟨(beacon sp Φ (anchor sp U Φ t)).root, (anchor sp U Φ t).status⟩ : Node) =
      anchor sp U Φ t := by rw [hBr]
  rcases show Extends Φ ⟨b.root, i⟩ (anchor sp U Φ t) ∨
      Extends Φ (anchor sp U Φ t) ⟨b.root, .pending⟩ from
    hAnchor.elim Or.inl fun h => (extends_status_cases h).imp_left fun h => by rw [h] with h | h
  · rw [← ha] at h
    exact h.trans (headWalk_extends _ _ _ _ _ _ _ _ _ _ hB)
  · rw [← ha] at h
    exact headWalk_majority hTree hRoot hb hbs hi seats Hn hHs hFault hPart hVotes hDom hB h

open Classical in
/-- The retreat from an unready head keeps a ready candidate below the head. -/
theorem retreat_extends (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {ready : Node → Prop} {b H : Node} (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ b)
    (hbH : Extends Φ b H) (hb : ready b) :
    Extends Φ b (if ready H then H else (Confirmation.deepest Φ fun x =>
      Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x H ∧ ready x).getD ⟨Φ.F.root, .pending⟩) := by
  split
  · exact hbH
  let p := fun x => Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x H ∧ ready x
  have hroots : ∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root :=
    fun y hy => root_of_extends ⟨Φ.F, hF, rfl⟩ hy.1
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree (p := p) ⟨hFb, hbH, hb⟩ hroots
  change Extends Φ b ((Confirmation.deepest Φ p).getD _)
  rw [hm]
  exact Confirmation.extends_deepest hTree hRoot hm ⟨hFb, hbH, hb⟩
    (extends_total hRoot hbH (Confirmation.deepest_spec hm).1.2.1)

/-- **An honest later-slot HEAD vote is at or above the candidate `⟨b, i⟩`**, for a resolved `i` in
a slot after the next one. The voter's merged view of the batch slot holds more than two thirds of
the seats as unique resolved votes at or above the candidate; the walk recorded for the cast has
its anchor on the candidate's line and its domain containing that line (FG viability); every FULL
node at or below the candidate was sampled before the deadline (sample timeliness). -/
theorem tryHead_target_extends (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {b : Beacon sp.n} {i : Status} (hb : b ∈ Φ.tree) (hbs : b.slot < sp.slot t)
    (hi : i ≠ .pending → b.slot + 1 < sp.slot t)
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨b.root, i⟩)
    (seats Hn : Finset (Fin sp.n)) (hHs : Hn ⊆ seats) (hFault : 2 * (seats \ Hn).card < seats.card)
    (hPart : (views sp A Φ t false).participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ a ∈ (views sp A Φ t false).held, a.signer = k ∧
      a ∈ (views sp A Φ t false).support ∧ Extends Φ ⟨b.root, i⟩ a.target ∧
      ∀ a' ∈ (views sp A Φ t false).held, a'.signer = k → a' = a)
    (hWalk : ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      (Extends Φ ⟨b.root, i⟩ a ∨ Extends Φ a ⟨b.root, i⟩) ∧
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, i⟩ → d x)
    (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (hReady : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ ⟨b.root, i⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A Φ t self).2, ∀ a, e.msg = .head a →
      Extends Φ ⟨b.root, i⟩ a.target := by
  classical
  have hH := walk_extends hTree hRoot hF hb hbs hi seats Hn hHs hFault hPart hVotes hWalk hAnch
  unfold tryHead
  dsimp only
  split
  · intro e he; exact (List.not_mem_nil he).elim
  generalize walk sp A Φ t false = w at hH ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hH ⊢
  split
  · intro e he; exact (List.not_mem_nil he).elim
  split
  · intro e he; exact (List.not_mem_nil he).elim
  intro e he a ha
  obtain rfl := List.mem_singleton.mp he
  cases ha
  exact retreat_extends hTree hRoot hF (ready := fun x => ∀ C ∈ Φ.tree,
    Extends Φ ⟨C.root, .full⟩ x → ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) hFb hH hReady

end Consensus.EpbsGoldilocks.AC

end
