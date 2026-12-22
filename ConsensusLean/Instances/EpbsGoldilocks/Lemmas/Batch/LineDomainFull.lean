module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # The voter's walk domain holds a FULL candidate's line

`walkDomain_of_line_full`: the conjunct-4 form of `walkDomain_of_line`. Every node between `F` and
`⟨b, FULL⟩` is in the recorded walk domain when the line to `⟨b, PENDING⟩` is (the hypotheses of
`walkDomain_of_line`) and `⟨b, FULL⟩` itself is in the domain over the frozen tree and passes its
status checks (an early stamp or a current-slot descendant, and the frozen receipts of a fresh
FULL edge). -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- **The walk domain holds `⟨b, FULL⟩`'s line once it holds `⟨b, PENDING⟩`'s.** -/
theorem walkDomain_full_of_pending
    {b : Beacon sp.n}
    (hPend : ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .pending⟩ → d x)
    (hTop : domain sp A Φ {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ <
        ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
          ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C} ⟨b.root, .full⟩)
    (hTopStamp : A.targetStamp ⟨b.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
      ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ ⟨b.root, .full⟩ ⟨C.root, .pending⟩)
    (hTopFresh : freshFullReady sp A Φ (sp.slot t) ⟨b.root, .full⟩) :
    ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .full⟩ → d x := by
  classical
  intro a d hd x hFx hxb
  rcases extends_full_cases hxb with rfl | hxp
  · have hd' := hd
    unfold walk at hd'
    simp only [List.head?_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hd'
    obtain ⟨-, rfl⟩ := hd'
    refine ⟨Or.inl ⟨?_, Or.inr (Or.inr hTopStamp)⟩, Or.inr (Or.inr (Or.inl hTopFresh))⟩
    split
    · obtain ⟨B, hB, hBr, h⟩ := hTop
      exact ⟨B, viableTree_mono (fun _ h => h.1) hB, hBr, h.imp_right fun h =>
        ⟨h.1, h.2.imp_right fun ⟨C, hC, hbind⟩ => ⟨C, viableTree_mono (fun _ h => h.1) hC, hbind⟩⟩⟩
    · exact hTop
  · exact hPend a d hd x hFx hxp

end Consensus.EpbsGoldilocks.AC

end
