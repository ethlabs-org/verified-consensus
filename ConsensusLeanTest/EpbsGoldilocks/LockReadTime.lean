module
public import ConsensusLeanTest.EpbsGoldilocks.G4bRejection.Kit

@[expose] public section

/-! # A FULL lock reads below FULL without its payload and as FULL once it arrives

`AC.live` keeps each lock's stored node and projects it on every read to its deepest ancestor in
the current refined domain. The domain requires a FULL node's payload to be ready (`ReadyPayload`
over the held envelopes and receipt stamps). So a lock written for `⟨B.root, FULL⟩` reads below
FULL while the reader holds no envelope for `B`, and reads as FULL again after the envelope
handler `AC.receive` stores the envelope, which writes no lock. Stock Goldilocks projects at every
read too, but onto its viable tree, which holds no payloads.

No valid run reaches such a lock: a FULL lock is written from resolved votes, which need the
envelope, and a node keeps its envelopes. The theorems here are about the definition on an
arbitrary state. -/

namespace Consensus.EpbsGoldilocks.Test.LockReadTime

open Goldilocks.AC (ACParams)
open G4bRejection (deepest_eq_top deepest_spec)

variable (sp : ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time)

/-- Without an envelope for `B`, no live lock reads as `⟨B.root, FULL⟩`, whatever it stores. -/
theorem live_not_full_without_envelope {B : Beacon sp.n}
    (henv : ∀ e ∈ A.envelopes, e.1.root ≠ B.root) :
    ∀ l ∈ AC.live sp A Φ t, l.target ≠ ⟨B.root, .full⟩ := by
  intro l hl ht
  unfold AC.live at hl
  obtain ⟨l₀, -, hl₀⟩ := List.mem_filterMap.mp hl
  split_ifs at hl₀ with hlive
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hl₀
  obtain ⟨⟨C, -, hCy, hs⟩, -⟩ := deepest_spec hy
  have hy' : y = ⟨B.root, .full⟩ := ht
  subst hy'
  rcases hs with hp | ⟨hfull, -⟩
  · cases hp
  · obtain ⟨P, ⟨u, hu⟩, hb, -⟩ := hfull rfl
    exact henv _ hu (hb.2.2.1.trans hCy)

/-- **Back to FULL between rewrites.** Take a node with one live lock written for
`x = ⟨B.root, FULL⟩` and no envelope for `B`: its read is not `x`. The envelope handler then
stores the binding envelope and leaves the lock unchanged; if `x` is now in the domain, the read
of the same lock is `x` again. -/
theorem live_full_lock_returns_after_envelope (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {B : Beacon sp.n} (hB : B ∈ Φ.tree)
    {l : Lock} (hlocks : A.locks = [l]) (hx : l.target = ⟨B.root, .full⟩)
    (hexp : sp.slot t ≤ l.expiry) (henv : ∀ e ∈ A.envelopes, e.1.root ≠ B.root)
    (P : Envelope sp.n)
    (hdom : AC.domain sp (AC.receive sp A t (.envelope P)) Φ Φ.tree ⟨B.root, .full⟩) :
    (∀ l' ∈ AC.live sp A Φ t, l'.target ≠ ⟨B.root, .full⟩) ∧
      (AC.receive sp A t (.envelope P)).locks = [l] ∧
      AC.live sp (AC.receive sp A t (.envelope P)) Φ t = [l] := by
  have hkeep : (AC.receive sp A t (.envelope P)).locks = A.locks := by
    simp only [AC.receive]
    split <;> rfl
  refine ⟨live_not_full_without_envelope sp A Φ t henv, hkeep.trans hlocks, ?_⟩
  have hd : Confirmation.deepest Φ (fun y =>
      AC.domain sp (AC.receive sp A t (.envelope P)) Φ Φ.tree y ∧ Extends Φ y l.target) =
      some l.target := by
    rw [hx]
    exact deepest_eq_top hTree hRoot ⟨hdom, Relation.ReflTransGen.refl⟩ fun _ hy => hy.2
  have hheld : ∃ C ∈ Φ.tree, C.root = l.target.root := ⟨B, hB, by rw [hx]⟩
  unfold AC.live
  rw [hkeep, hlocks, List.filterMap_cons, List.filterMap_nil]
  simp only [hexp, hheld, and_self, ↓reduceIte, hd, Option.map_some]

end Consensus.EpbsGoldilocks.Test.LockReadTime

end
