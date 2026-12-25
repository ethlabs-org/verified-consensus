module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.WalkSpanDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWildcardCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # The output head of a sleepy reader reaches a covered node

At an honest cut, let `x` be a node above the start that is compatible with every node confirmed
from the start on and in the walk's domain (`WalkTarget`). Then the anchor is comparable with `x`
(`anchor_comparable_atCut_raw`), the walk's domain holds the span to `x` (`walkSpan_domain`), and
every resolved split on the way is older than the clock's slot, with its payload held if it is FULL.
So `x` is at or below the output head as soon as the reader holds an unexpired lock at or above `x`
(`WalkTarget.head_of_lock`) or its score view covers `x` (`WalkTarget.head_of_cover`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start} {y : V} {k : Nat} {x : Node}

/-- **A node that the output walk at an honest cut can reach.** Its own beacon is older than the
clock's slot if it is resolved. -/
structure WalkTarget (r : (epbsSystem ep V).Run) (s₀ : Start) (y : V) (k : Nat) (x : Node) :
    Prop where
  run : SleepyFrom r s₀
  cut : HonestCut r y k
  past : s₀.Past r (Reads.atCut r y k).time
  above : RunExtends r s₀.node x
  compatible : ∀ c, EventFrom r s₀ k c → CompatibleNodes r c x
  domain : AC.domain (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
    (Goldilocks.Node.frame (Reads.atCut r y k).node)
    (Goldilocks.Node.frame (Reads.atCut r y k).node).tree x
  older : x.status ≠ .pending → ∀ C ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree,
    C.root = x.root → C.slot < (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time

namespace WalkTarget

/-- The node is rooted in the frame. -/
theorem rooted (h : WalkTarget r s₀ y k x) :
    ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root :=
  let ⟨X, hX, hXr, _⟩ := h.domain
  ⟨X, hX.1, hXr⟩

/-- **An unexpired lock at or above the node puts it below the output head**: the lock's deepest
clip to the domain is live and at or above the node, hence so is the anchor. -/
theorem head_of_lock (h : WalkTarget r s₀ y k x) (hl : CoveringLock r y k x) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x (headReadAtCut r y k) := by
  obtain ⟨hTree, hR, hF, -⟩ := rawFrame_wellFormed r y k
  obtain ⟨l₀, hl₀, hexp, hxl⟩ := coveringLock_iff.mp hl
  obtain ⟨l, hl, -, -, -, hxl'⟩ :=
    AC.exists_live hTree hR hl₀ hexp (root_of_extends h.rooted hxl) h.domain hxl
  exact (AC.extends_anchor_of_comparable hTree hR (anchor_comparable_atCut_raw h.run h.cut h.rooted
    h.compatible h.past) hl hxl').trans (outputHead_extends_anchor hF)

/-- **A cover of the node in the score view puts it below the output head**
(`headReadAtCut_extends_of_wildcardCover`). -/
theorem head_of_cover (h : WalkTarget r s₀ y k x) (hc : ReadWildcardCover r y k x) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x (headReadAtCut r y k) := by
  have hdom := walkSpan_domain h.run h.cut h.compatible h.above h.domain
  obtain ⟨-, hR, -, -⟩ := rawFrame_wellFormed r y k
  refine headReadAtCut_extends_of_wildcardCover ⟨anchor_comparable_atCut_raw h.run h.cut h.rooted
    h.compatible h.past, fun u _ => hdom u, fun C hC st hst _ hcx => ⟨?_, fun _ hfull => ?_⟩, hc⟩
  · by_cases hx : (⟨C.root, st⟩ : Node) = x
    · subst hx
      exact h.older hst C hC rfl
    · exact resolved_split_slot_lt h.run.clean.1 h.cut.1 hC hst hcx hx
  · subst hfull
    obtain ⟨B, hB, hBr, hp | ⟨hready, -⟩⟩ := hdom _ hcx
    · cases hp
    obtain ⟨P, hP, hPB, -⟩ := hready rfl
    obtain rfl : B = C := hR hB.1 hC hBr
    exact ⟨P, hP, hPB⟩

end WalkTarget

end Consensus.EpbsGoldilocks

end
