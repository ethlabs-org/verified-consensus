module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Dynamic
public import ConsensusLean.Instances.Goldilocks.Proofs.DynastyRule.Split
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Instances.Goldilocks.Proofs.Always.Main

public section

/-! # Goldilocks is correct while its validator set changes

The certified theorem. It follows from `goldilocksDynasty_split` (`Split`), which speaks about the
chains of the Goldilocks node. -/

namespace Consensus.Goldilocks
open Model TableRule DynastyRule AsChainShape

/-- **`GoldilocksDynamicCorrect` holds.** -/
theorem goldilocksDynamicCorrect : GoldilocksDynamicCorrect := by
  refine ⟨fun c => by cases c <;> rfl, fun S A => ?_⟩
  intro L K N W D
  obtain ⟨⟨-, ho, -, -, hq, h⟩, h'⟩ := goldilocksDynasty_split S A
  refine ⟨hq, ho,
    fun V _ _ E rho hs => ⟨goldilocks_always rho hs fun g hg => accountable_view rfl
        fun hn => (h' V hn E rho hs g hg).imp_left And.left,
      requestsRead_view fun hn => ((h V hn).1 E rho hs).2.1.read⟩,
    fun V _ _ E rho hs => ?_, fun V _ _ E rho hs => ?_, fun V _ _ hr => ?_⟩
  · rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
    · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
      exact Or.inl sleepyRun_empty
    · refine ((h V hn).1 E rho hs).2.2.imp_left fun q => ⟨?_, ?_, ?_⟩
      · exact fun c g hc hg x => q.1.sleepySafe c g hc hg ((regimes_sleepy hn).1 x)
      · exact fun c g hc hg i x => q.1.sleepyLive c g hc hg i ((regimes_sleepy hn).1 x)
      · exact fun g hg T b₀ b₁ x => q.1.persists g hg T b₀ b₁ ((regimes_outage hn).1 x)
  · rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
    · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
      exact Or.inl ⟨healthyRun_empty, requestsRun_empty⟩
    · refine ((h V hn).1 E rho hs).2.2.imp_left fun q =>
        ⟨⟨?_, ?_⟩, requestsRun_view hn (fun _ _ => rfl) q.2.2⟩
      · exact fun c g hg i t x => q.2.1.healthyLive c g hg i t ((regimes_healthy hn).1 x)
      · exact fun c g hc hg i t x => q.2.1.healedSafe c g hc hg i t ((regimes_healthy hn).1 x)
  · have hn := room_pos hr
    obtain ⟨o, c⟩ := (h V hn).2 hr
    exact ⟨occurs_view hn o, changesOccur_view hn (fun _ _ => rfl) c⟩

end Consensus.Goldilocks
end
