module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Model FGProjection FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **Honest releases never conflict**: the finality signatures that a node releases are signings of
its store, and no two signings of one store are slashable. -/
theorem releases_not_conflict {E : Env V} (rho : Model.Run (epbsFamily ep) E)
    (hv : rho.ExecutionValid) {o o' : (protoOf (epbsFamily ep) E).Object} {i j : Nat}
    (ho : o ∈ rho.releasesAt i) (ho' : o' ∈ rho.releasesAt j) :
    (protoOf (epbsFamily ep) E).conflicts o o' ≠ true := by
  intro hc
  simp only [protoOf, epbsFamily] at hc
  split at hc
  · rename_i a b ha hb
    have hn : 0 < (pubOf E).n := (Nat.zero_le _).trans_lt a.val.isLt
    have hslash := of_decide_eq_true hc
    obtain ⟨i, hi⟩ := signAt_of_release rho hn hv ho ha
    obtain ⟨j, hj⟩ := signAt_of_release rho hn hv ho' hb
    rw [← hslash.1] at hj
    obtain ⟨ins, hins, hsign⟩ := Store.signed_run_of_exec (H := Set.univ)
      ⟨fun y _ => fg_init rho hn y, fun k ℓ hl _ => fg_exec rho hn k ℓ hl⟩
      (Set.mem_univ a.val) (i+j+1)
    exact FG.client_safety _ _ _ hins a (hsign i (by omega) a hi)
      b (hsign j (by omega) b hj) hslash
  · contradiction

/-- Non-framing uses the local FG signing record, not the collision-free global
projection: both observed objects must actually have been released. It needs no availability
predicate, so it holds on the unrestricted system. -/
theorem nonFraming_unrestricted : (epbsSystem ep V).HoldsAlways (epbsSystem ep V).NonFraming := by
  rintro ⟨E, rho⟩ hv v d hvh ⟨o, ho, o', ho', hs, hs', hc⟩
  have released {w : (protoOf (epbsFamily ep) E).Object}
      (hw : (⟨E, w⟩ : (epbsSystem ep V).Obs) ∈ (epbsSystem ep V).honestEvidenceBy ⟨E, rho⟩ d)
      (hsw : rho.signerOf w = some v) : ∃ j, w ∈ rho.releasesAt j := by
    obtain ⟨u, i, hi, ht, _, q, hq, heq⟩ := hw
    obtain rfl : w = q := eq_of_heq (Sigma.mk.inj heq).2
    have hui : v ∉ rho.faultyAt (rho.cutTime i) := fun h => hvh (rho.faultyAt_mono ht h)
    obtain ⟨j, _, _, _, hj⟩ :=
      rho.signed_seen_released hv hi (rho.viewIdx_closure hq) hui hsw
    exact ⟨j, hj⟩
  obtain ⟨i, hi⟩ := released ho hs
  obtain ⟨j, hj⟩ := released ho' hs'
  exact releases_not_conflict rho hv hi hj hc

theorem nonFraming : NonFraming ep V := fun r hv => nonFraming_unrestricted r hv

end Consensus.EpbsGoldilocks.Correct

end
