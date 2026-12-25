module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable

/-! # The recorded cast walk: its anchor below a node, and a node on its path

Tally-local reductions of the two halves of stock's start-prefix pair
(`vote_anchor_below_of_earlier_heads_at`, `proposal_start_prefix_at`) for a cast walk read through
its recorded inputs `WalkInput sp q false A` and `q.walkDomain = some (aq, dq)`:

- `walkInput_anchor`, `walk_head_eq`: the recorded anchor is the anchor after unlocking the walk
  input against the cast views, and the raw (pre-retreat) walk head is `headWalk` from it.
- `walk_through`: a node `x` above `aq` is below the raw walk head when every edge between `aq`
  and `x` is chosen: its status, and its child against every sibling. -/

public section

namespace Consensus.EpbsGoldilocks

variable {sp : Goldilocks.AC.ACParams}

/-- **The recorded walk inputs**: the recorded tally reads the walk views, its anchor is the
anchor after unlocking against them, and the raw walk head is `headWalk` from that anchor. -/
theorem walk_head_eq {q : Tally sp.n} {A : State sp.n} (hA : WalkInput sp q false A)
    {aq : Node} {dq : Node → Prop} (hq : q.walkDomain = some (aq, dq)) :
    q.heads = AC.views sp A q.frame q.time false ∧
    aq = AC.anchor sp (AC.unlock sp A q.frame q.time (AC.views sp A q.frame q.time false)
      (sp.slot q.time - 1)) q.frame q.time ∧
    (AC.walk sp A q.frame q.time false).2.1 = headWalk q.frame aq (sp.slot q.time) q.heads
      (AC.splitCount sp A q.frame (sp.slot q.time) false) q.heads dq A.holds id
      q.frame.tree.ncard (AC.beacon sp q.frame aq) aq.status := by
  unfold WalkInput at hA
  have hV : AC.views sp A q.frame q.time false = q.heads :=
    congrArg Tally.heads (List.cons.inj hA).1
  have hD : (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
      some (aq, dq) := by rw [hA]; exact hq
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hD)
  refine ⟨hV.symm, h1.symm, ?_⟩
  subst h1 h2
  rw [← hV]
  rfl

/-- The recorded anchor of a cast walk. -/
theorem walkInput_anchor {q : Tally sp.n} {A : State sp.n} (hA : WalkInput sp q false A)
    {aq : Node} {dq : Node → Prop} (hq : q.walkDomain = some (aq, dq)) :
    aq = AC.anchor sp (AC.unlock sp A q.frame q.time (AC.views sp A q.frame q.time false)
      (sp.slot q.time - 1)) q.frame q.time :=
  (walk_head_eq hA hq).2.1

section Through

variable {n : Nat} {Φ : Frame n}

/-- The walk head is above the status the walk takes at its start: a walk from a PENDING node is the
walk from the status its split selects. -/
theorem headWalk_extends_status (a : Node) (s : Nat) (H V : Declaration n Node)
    (P : Beacon n → PtcCount n) (dom : Node → Prop) (held : Envelope n → Prop) (fuel : Nat)
    (B : Beacon n) (i : Status) (hB : B ∈ Φ.tree) :
    Extends Φ ⟨B.root, if i = .pending then chooseStatus Φ a s B H (P B) dom held id V else i⟩
      (headWalk Φ a s H P V dom held id fuel B i) := by
  by_cases hi : i = .pending
  · subst hi
    have he : headWalk Φ a s H P V dom held id fuel B .pending =
        headWalk Φ a s H P V dom held id fuel B (chooseStatus Φ a s B H (P B) dom held id V) := by
      have h : (if (Status.pending : Status) = .pending then
          chooseStatus Φ a s B H (P B) dom held id V else .pending) =
            chooseStatus Φ a s B H (P B) dom held id V := ite_eq_left rfl
      cases fuel <;> rw [headWalk, headWalk, h, ite_self]
    rw [he, ite_eq_left rfl]
    exact headWalk_extends _ _ _ _ _ _ _ _ _ _ hB
  · rw [ite_eq_right hi]
    exact headWalk_extends _ _ _ _ _ _ _ _ _ _ hB

/-- A path into a node of another root passes that node's PENDING split. -/
theorem extends_pending_of_root {y x : Node} (h : Extends Φ y x) (hr : y.root ≠ x.root) :
    Extends Φ y ⟨x.root, .pending⟩ := by
  rcases h.cases_tail with he | ⟨z, hyz, hzx⟩
  · exact (hr (by rw [he])).elim
  have hyx := hyz.tail hzx
  obtain ⟨B, -, hBz, hsplit | ⟨hxp, -⟩⟩ := hzx
  · obtain ⟨hzp, hxr, -⟩ := hsplit
    have hz : z = ⟨x.root, .pending⟩ := by
      obtain ⟨zr, zs⟩ := z
      simp only [Node.mk.injEq]
      exact ⟨hBz.symm.trans hxr.symm, hzp⟩
    exact hz ▸ hyz
  · have hx : (⟨x.root, .pending⟩ : Node) = x := by
      obtain ⟨xr, xs⟩ := x
      change xs = .pending at hxp
      rw [hxp]
    rw [hx]
    exact hyx

/-- At `x`'s own beacon the walk head is above `x` when the walk chooses `x`'s status there. -/
private theorem headWalk_here {a : Node} {s : Nat} {H V : Declaration n Node}
    {P : Beacon n → PtcCount n} {dom : Node → Prop} {held : Envelope n → Prop}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {x : Node} {b : Beacon n} (hb : b ∈ Φ.tree) (hxb : x.root = b.root)
    (hHere : x.status ≠ .pending → chooseStatus Φ a s b H (P b) dom held id V = x.status)
    (fuel : Nat) (i : Status) (hpath : Extends Φ ⟨b.root, i⟩ x) :
    Extends Φ x (headWalk Φ a s H P V dom held id fuel b i) := by
  obtain ⟨xr, xs⟩ := x
  obtain rfl : xr = b.root := hxb
  by_cases hi : i = .pending
  · subst hi
    refine Relation.ReflTransGen.trans ?_ (headWalk_extends_status a s H V P dom held fuel b _ hb)
    by_cases hxs : xs = .pending
    · subst hxs
      exact split_extends hb _ _ fun h => (h rfl).elim
    · rw [ite_eq_left rfl, hHere hxs]
  have hxi : i = xs := by
    by_cases hxs : xs = .pending
    · subst hxs
      exact congrArg Node.status (extends_antisymm hTree hRoot hpath
        (.single ⟨b, hb, rfl, Or.inl ⟨rfl, rfl, hi⟩⟩))
    · exact split_exclusive hRoot hb hi hpath .refl hxs
  exact hxi ▸ headWalk_extends _ _ _ _ _ _ _ _ _ _ hb

/-- **The walk passes a node whose edges it chooses.** From a start `⟨B, i⟩` above `a₀` and below
`x` (a node of beacon `b`), the walk head is above `x` when every edge `B' → C` between `a₀` and
`x` has its status chosen and its child eligible and strictly ahead of every sibling, and, for a
refined `x`, the walk chooses `x`'s status at `b`. -/
theorem headWalk_through_edges (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a a₀ : Node} {s : Nat}
    {H V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {x : Node} {b : Beacon n} (hb : b ∈ Φ.tree) (hxb : x.root = b.root)
    (hStatus : ∀ B C st, B ∈ Φ.tree → C ∈ Φ.tree → ChildBinds B C st →
      Extends Φ a₀ ⟨B.root, st⟩ → Extends Φ ⟨C.root, .pending⟩ x →
        chooseStatus Φ a s B H (P B) dom held id V = st)
    (hChild : ∀ B C st, B ∈ Φ.tree → C ∈ Φ.tree → ChildBinds B C st →
      Extends Φ a₀ ⟨B.root, st⟩ → Extends Φ ⟨C.root, .pending⟩ x →
      (dom ⟨C.root, .pending⟩ ∧ (B ∉ Φ.viableHeads ∨ C.slot = s ∨
        V.participants.card < 2 * V.score (Extends Φ ⟨C.root, .pending⟩) true)) ∧
      ∀ D ∈ Φ.tree, ChildBinds B D st → D ≠ C →
        V.score (Extends Φ ⟨D.root, .pending⟩) true < V.score (Extends Φ ⟨C.root, .pending⟩) true)
    (hHere : x.status ≠ .pending → chooseStatus Φ a s b H (P b) dom held id V = x.status)
    (fuel : Nat) (B : Beacon n) (i : Status) (hB : B ∈ Φ.tree)
    (ha₀ : Extends Φ a₀ ⟨B.root, i⟩) (hpath : Extends Φ ⟨B.root, i⟩ x)
    (hfuel : Confirmation.rank Φ ⟨b.root, .pending⟩ ≤ Confirmation.rank Φ ⟨B.root, i⟩ + 2 * fuel) :
    Extends Φ x (headWalk Φ a s H P V dom held id fuel B i) := by
  by_cases hr : b.root = B.root
  · obtain rfl := hRoot hb hB hr
    exact headWalk_here hTree hRoot hb hxb hHere fuel i hpath
  have hbx : Extends Φ ⟨b.root, .pending⟩ x := by
    rw [show x = ⟨b.root, x.status⟩ by rw [← hxb]]
    exact split_extends hb _ _ fun h => (h rfl).elim
  have hp := extends_pending_of_root hpath (by rw [hxb]; exact Ne.symm hr)
  rw [hxb] at hp
  refine headWalk_reaches_of_steps hTree hRoot hb (x₀ := a₀) hp
    (fun k => headWalk_here hTree hRoot hb hxb hHere k _ hbx) ?_ fuel B i hB ha₀ hp hfuel
    (headWalk_extends _ _ _ _ _ _ _ _ _ _ hB)
  intro B C st hB hC hbind ha _ hCb
  obtain ⟨hGate, hBest⟩ := hChild B C st hB hC hbind ha (hCb.trans hbx)
  refine ⟨fun _ => hStatus B C st hB hC hbind ha (hCb.trans hbx), hGate, fun D hD hBD _ _ => ?_⟩
  by_cases hDC : D = C
  · exact Or.inr ⟨by rw [hDC], by rw [hDC]⟩
  · exact Or.inl (hBest D hD hBD hDC)

/-- **The raw cast walk head is above a node `x` above the recorded anchor** (the tally-local
half of stock's `proposal_start_prefix_at`), when the walk chooses every edge between `aq` and
`x` against the recorded views, PTC counts and domain, and, for a refined `x`, `x`'s status at
its beacon `b`. -/
theorem walk_through {q : Tally sp.n} {A : State sp.n} (hA : WalkInput sp q false A)
    {aq : Node} {dq : Node → Prop} (hq : q.walkDomain = some (aq, dq))
    (hTree : q.frame.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree)
    {x : Node} {b : Beacon sp.n} (hb : b ∈ q.frame.tree) (hxb : x.root = b.root)
    (hax : Extends q.frame aq x)
    (hStatus : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ x →
        chooseStatus q.frame aq (sp.slot q.time) B q.heads
          (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = st)
    (hChild : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ x →
      (dq ⟨C.root, .pending⟩ ∧ (B ∉ q.frame.viableHeads ∨ C.slot = sp.slot q.time ∨
        q.heads.participants.card <
          2 * q.heads.score (Extends q.frame ⟨C.root, .pending⟩) true)) ∧
      ∀ D ∈ q.frame.tree, ChildBinds B D st → D ≠ C →
        q.heads.score (Extends q.frame ⟨D.root, .pending⟩) true <
          q.heads.score (Extends q.frame ⟨C.root, .pending⟩) true)
    (hHere : x.status ≠ .pending → chooseStatus q.frame aq (sp.slot q.time) b q.heads
      (AC.splitCount sp A q.frame (sp.slot q.time) false b) dq A.holds id = x.status) :
    Extends q.frame x (AC.walk sp A q.frame q.time false).2.1 := by
  rw [(walk_head_eq hA hq).2.2]
  have har := root_of_extends_left ⟨b, hb, hxb.symm⟩ hax
  obtain ⟨hB, hBr⟩ := AC.beacon_spec (sp := sp) (Φ := q.frame) har
  have haq : (⟨(AC.beacon sp q.frame aq).root, aq.status⟩ : Node) = aq := by
    rw [hBr]
  refine headWalk_through_edges hTree hRoot hb hxb hStatus hChild hHere _ _ _ hB
    (by rw [haq]) (by rw [haq]; exact hax) ?_
  have hsub : {B ∈ q.frame.tree | Extends q.frame ⟨B.root, .pending⟩ ⟨b.root, .pending⟩} ⊆
      q.frame.tree := fun _ h => h.1
  have := Set.ncard_le_ncard hsub hTree
  unfold Confirmation.rank
  simp only [↓reduceIte]
  omega

end Through

end Consensus.EpbsGoldilocks

end
