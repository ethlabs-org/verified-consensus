module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.TableRule.Epbs
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Effective
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Split
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Assembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Link
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Occurs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Main
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # ePBS Goldilocks is correct with every policy that hands over and settles

`epbs_split` speaks about the chains of the Goldilocks node, and `epbs_with` about the sets that it
shows. A policy supplies the same two facts about chains as for Goldilocks. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks.TableRule

variable {M : Mechanism} {r : Nat}

/-- ePBS is correct, with the guarantees in the groups of a fixed validator set:
`epbs_split_of` on the regime proofs, which hold for every quorum rule
(`Correct.regimeProofs`). -/
theorem epbs_split (hM : M.HandsOver) (one : 1 ≤ r) (settles : M.Settles r) (ep : EpbsParams)
    (hS : ep.quorum = M.quorum) :
    let L := epbsLeaders ep
    let K := epbsAdvert ep
    let N := epbsHost ep
    (3 * ep.fgSlots ≤ ep.timeout →
      Split.Correct (epbsTxs ep) L K M (settleBy r K)
        N) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V) (E : Env V)
      (rho : Model.Run (epbsFamily ep) E), rho.StructuralValid →
      AlwaysRun rho (epbsTxs ep (pubOf E))
        (SharedAccountable K M (N (pubOf E) hn) rho) :=
  epbs_split_of hM one settles (fun _ ht _ _ _ _ hn _ hv hc => Correct.regimeProofs ht hn hv hc)
    (fun _ _ _ _ _ rho hs _ h => epbs_always rho hs h) ep hS

/-- **ePBS is correct with every policy that hands over and settles.** The sleepy guarantees come
from the regime proofs, which use the timeout only for the healthy ones. -/
theorem epbs_with (hM : M.HandsOver) (one : 1 ≤ r) (settles : M.Settles r) : EpbsWith M r := by
  refine ⟨fun c => by cases c <;> rfl, fun ep => ?_⟩
  intro L K N W D
  obtain ⟨h, h'⟩ := epbs_split hM one settles (withPolicy M ep) rfl
  refine ⟨fun _ _ => ⟨rfl, epbsHost_counts rfl⟩, ⟨rfl, rfl, rfl⟩,
    fun V _ _ E rho hs => ⟨epbs_always rho hs fun g hg =>
      accountable_view rfl fun hn => (h' V hn E rho hs).finalAccountable g hg,
      requestsRead_view fun hn g hg => Or.inl fun v i _ => epbs_read rho hn hg v i⟩,
    fun V _ _ E rho hs => ?_, fun V _ _ hr =>
      occurs_view (room_pos hr) (epbs_weighted_occurs (withPolicy M ep) M V hr
        fun hn {E} rho hv hc hf hs _ _ hcap hg _ led =>
          Correct.sleepyLive_of_faultyFail hn hv hc hs
            (epbs_faultyFail (M := M) rfl rho hn hv hc hf _) hcap hg led),
    fun ht => ?_⟩
  · rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
    · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
      exact Or.inl sleepyRun_empty
    · refine or_failure_of_valid hs fun hv hc => ⟨?_, ?_, ?_⟩
      · intro c g hcap hg x
        have x := (regimes_sleepy hn).1 x
        exact Correct.sleepySafe_of_faultyFail hn hv hc x.1
          (epbs_faultyFail (M := M) rfl rho hn hv hc (x.2 hn) _) hcap hg
      · intro c g hcap hg i x led
        have x := (regimes_sleepy hn).1 x
        exact Correct.sleepyLive_of_faultyFail hn hv hc x.1
          (epbs_faultyFail (M := M) rfl rho hn hv hc (x.2 hn) _) hcap hg led
      · intro g hg T b₀ b₁ x
        have x := (regimes_outage hn).1 x
        exact Correct.persists_of_faultyFail hn hv hc x.1
          (epbs_faultyFail (M := M) rfl rho hn hv hc (x.2 hn) _) hg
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
