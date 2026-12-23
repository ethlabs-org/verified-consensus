module
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyCorrect
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Dynasty.Split
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.Link
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.Occurs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Main
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # ePBS Goldilocks is correct while its validator set changes

The certified theorem. It follows from `epbsDynasty_split` (`Split`), which speaks about the chains
of the Goldilocks node. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks.TableRule Goldilocks.DynastyRule

/-- **`EpbsDynamicCorrect` holds.** The sleepy guarantees come from the regime proofs, which use the
timeout only for the healthy ones. -/
theorem epbsDynamicCorrect : EpbsDynamicCorrect := by
  refine ⟨fun c => by cases c <;> rfl, fun ep => ?_⟩
  intro L K N W D
  obtain ⟨h, h'⟩ := epbsDynasty_split ep
  refine ⟨fun _ _ => ⟨rfl, (dynasty.quorum_rule _ _).symm⟩, ⟨rfl, rfl, rfl⟩,
    fun V _ _ E rho hs => ⟨epbs_always rho hs fun g hg =>
      accountable_view rfl fun hn => (h' V hn E rho hs).finalAccountable g hg,
      requestsRead_view fun hn g hg => Or.inl fun v i _ => epbs_read rho hn hg v i⟩,
    fun V _ _ E rho hs => ?_, fun V _ _ hr =>
      occurs_view (room_pos hr) (epbs_weighted_occurs (withDynasties ep) dynasty V hr),
    fun ht => ?_⟩
  · rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
    · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
      exact Or.inl sleepyRun_empty
    · refine or_failure_of_valid hs fun hv hc => ⟨?_, ?_, ?_⟩
      · intro c g hcap hg x
        have x := (regimes_sleepy hn).1 x
        exact Correct.sleepySafe_of_faultyFail hn hv hc x.1
          (epbs_faultyFail rho hn hv hc (x.2 hn) _) hcap hg
      · intro c g hcap hg i x led
        have x := (regimes_sleepy hn).1 x
        exact Correct.sleepyLive_of_faultyFail hn hv hc x.1
          (epbs_faultyFail rho hn hv hc (x.2 hn) _) hcap hg led
      · intro g hg T b₀ b₁ x
        have x := (regimes_outage hn).1 x
        exact Correct.persists_of_faultyFail hn hv hc x.1
          (epbs_faultyFail rho hn hv hc (x.2 hn) _) hg
  · obtain ⟨-, -, -, -, -, h⟩ := h ht
    refine ⟨fun V _ _ E rho hs => ?_, fun V _ _ hr => ?_⟩
    · rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
      · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
        exact Or.inl ⟨healthyRun_empty, requestsRun_empty⟩
      · refine ((h V hn).1 E rho hs).2.2.imp_left fun q =>
          ⟨⟨?_, ?_⟩, requestsRun_view hn (fun _ _ => rfl) q.2.2⟩
        · exact fun c g hg i t x => q.2.1.healthyLive c g hg i t ((regimes_healthy hn).1 x)
        · exact fun c g hc hg i t x => q.2.1.healedSafe c g hc hg i t ((regimes_healthy hn).1 x)
    · exact changesOccur_view (room_pos hr) (fun _ _ => rfl) ((h V (room_pos hr)).2 hr).2

end Consensus.EpbsGoldilocks
end
