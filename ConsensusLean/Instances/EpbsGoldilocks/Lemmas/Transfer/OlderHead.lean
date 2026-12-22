module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined

/-! # The older rival-FULL edge at a viable head

The remaining case of the older FULL-rival disjunct of `hSplitF`: `B` (slot below `k`) is a viable
head of the cast frame, the caster's domain holds `⟨B, FULL⟩`, and the gate `OlderFullWins` holds.
Then `⟨B, FULL⟩` is in the proposer's domain once the proposer is ready for `B`.

The readiness comes from an honest counted ballot that extends `⟨B, FULL⟩` (its voter sampled
`B`'s payload). Such a ballot exists by counting alone, given an honest majority of the
participants and non-equivocating honest participants: the gate's strict FULL majority
(`participants < 2f`) exceeds the dishonest participants. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

/-- `Finset.mem_filter` with the decidability instance found by unification. -/
private theorem mem_filter' {α : Type} {s : Finset α} {p : α → Prop} {inst : DecidablePred p}
    {a : α} : a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p inst s a

open Classical in
/-- **An honest ballot carries an older FULL win.** At a gate `OlderFullWins Φ J B`, with an honest
majority of `J`'s participants and honest participants holding at most one ballot, some honest
supported ballot of `J` extends `⟨B, FULL⟩`. -/
theorem honestFull_of_olderFullWins {Φ : Frame n} {J : Declaration n Node} {B : Beacon n}
    (Honest : Fin n → Prop)
    (hMaj : (J.participants.filter fun i => ¬ Honest i).card <
      (J.participants.filter Honest).card)
    (hSingle : ∀ i ∈ J.participants, Honest i → (J.held.filter fun v => v.signer = i).card ≤ 1)
    (hG : OlderFullWins Φ J B) :
    ∃ v ∈ J.held, v ∈ J.support ∧ Honest v.signer ∧ Extends Φ ⟨B.root, .full⟩ v.target := by
  by_contra hno
  push Not at hno
  have hcard := Finset.card_filter_add_card_filter_not (s := J.participants) Honest
  have hF : J.score (Extends Φ ⟨B.root, .full⟩) true ≤
      (J.participants.filter fun i => ¬ Honest i).card := by
    unfold Declaration.score
    refine Finset.card_le_card fun i hi => ?_
    rw [mem_filter'] at hi ⊢
    refine ⟨hi.1, fun hH => ?_⟩
    have h2 := hi.2
    simp only at h2
    split at h2
    · exact absurd (hSingle i hi.1 hH) (by omega)
    · obtain ⟨v, hv, hs, hFv⟩ := h2
      rw [mem_filter'] at hv
      exact hno v hv.1 hs (hv.2 ▸ hH) hFv
  have := (olderFullWins_iff.mp hG).1
  omega

end Consensus.EpbsGoldilocks

end
