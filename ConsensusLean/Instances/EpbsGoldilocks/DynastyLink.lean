module
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyHost
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Link
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.FinalAnc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Lemmas.Model.Laws

public section

/-! # The node of ePBS, for dynasties

`epbs_link` connects a run of `epbsFamily ep` to the calls of its node. With it, the facts of
`TraceLink` hold for ePBS with dynasties. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks Goldilocks.TableRule Goldilocks.DynastyRule FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- **The link for ePBS**, on every valid run without a hash collision. -/
theorem epbs_link (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) :
    TraceLink (epbsHost ep (pubOf E) hn) rho rfl (runTrace rho hn) (honestAt rho)
      ((runTrace rho hn).HonestBlocksAt (honestAt rho)) (offs rho hn) where
  local_ := fgLocalRun ⟨E, rho⟩ hn hv hc
  stores := RunTrace.storesFG_iff.2 fun y i _ _ _ _ => congrArg Prod.fst (projFG_state rho hn y i)
  honest t _ v := by
    have h : ownOf rho rfl v = rho.ownKey v := ownOf_rfl rho v
    refine (iff_of_eq (congrArg (· ∈ honestAt rho t) h)).trans ((mem_honestAt rho).trans ?_)
    rw [show rho.key (rho.ownKey v) = v from rho.key.apply_symm_apply v]
  mono _ _ := offs_mono rho hn
  before i hi k hk := by
    have hlen : k < (cuts rho hn).length := by
      rw [cuts_length]; exact hk.trans_le (offs_mono rho hn hi)
    obtain ⟨c, hc⟩ : ∃ c, (cuts rho hn)[k]? = some c := ⟨_, List.getElem?_eq_getElem hlen⟩
    obtain ⟨he, l, hk', -⟩ := cuts_inv rho hn hc
    have hci : c.1 < i := by
      by_contra! hle
      have := offs_mono rho hn hle
      omega
    obtain ⟨ev, hev⟩ : ∃ ev, rho.events[c.1]? = some ev := ⟨_, List.getElem?_eq_getElem he⟩
    rw [time_of hc, evTime_of hev]
    have h := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace ⟨E, rho⟩ hv).cutTime_mono
      (c.1 + 1) i hci hi
    change rho.cutTime (c.1 + 1) ≤ rho.cutTime i at h
    simpa only [Model.Run.cutTime, hev] using h
  event k hk := by
    cases hc : (cuts rho hn)[k]? with
    | none => exact absurd (label_none hc) hk
    | some c =>
      obtain ⟨he, l, hk', -⟩ := cuts_inv rho hn hc
      obtain ⟨ev, hev⟩ : ∃ ev, rho.events[c.1]? = some ev := ⟨_, List.getElem?_eq_getElem he⟩
      refine ⟨c.1, he, by omega, by rw [offs_succ]; omega, ?_⟩
      rw [time_of hc, evTime_of hev]
      simp only [Model.Run.cutTime, hev]
  state i hi v := by
    have h := congrArg Prod.fst (projFG_state rho hn (rho.ownKey v) (offs rho hn i))
    have e : ownOf rho rfl v = rho.ownKey v := ownOf_rfl rho v
    exact (congrArg (fun y => ((runTrace rho hn).state y (offs rho hn i)).fg) e).trans
      (h.symm.trans (store_offs rho hn v hi))

/-- **ePBS with dynasties: the facts about a node** that `faultsBelow_of_active` uses. -/
theorem epbs_finalFacts (rho : Model.Run (epbsFamily (withDynasties ep)) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {K : Advert} (hβ : K.params.β ≤ 1 / 3) :
    FinalFacts K dynasty (epbsHost (withDynasties ep) (pubOf E) hn) rho :=
  (epbs_link rho hn hv hc).finalFacts hv hβ (dynasty.quorum_rule _ _).symm

/-- **ePBS with dynasties: conflicting final reads convict a third of the weight of one table** that
both sides used, on every valid run without a hash collision. -/
theorem epbs_shared_accountable (rho : Model.Run (epbsFamily (withDynasties ep)) E)
    (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {K : Advert}
    (hα : K.params.α ≤ 1 / 3) {g : epbsSchema.Id} (hg : epbsSchema.output .final = some g) :
    SharedAccountable K dynasty (epbsHost (withDynasties ep) (pubOf E) hn) rho g := by
  have L := epbs_link rho hn hv hc
  change some Output.finalized = some g at hg
  obtain rfl := Option.some.inj hg
  refine shared_accountable hα (dynasty.quorum_rule _ _).symm (L.heldRun hv ?_ ?_)
  · intro u i v j hu hw su sw hF anc
    exact finalized_ledger_prefix ⟨E, rho⟩ u v i j L.local_.coherent su sw hF anc
  · intro u i v j hu hw x y ⟨X, hX, hx⟩ ⟨Y, hY, hy⟩ hxy
    obtain ⟨a, ha, sa, ma⟩ := attestation_in_view rho hn u i hX hx
    obtain ⟨b, hb, sb, mb⟩ := attestation_in_view rho hn v j hY hy
    classical
    unfold Consensus.convicted
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, Or.inl ha, b, Or.inr hb, sa, ?_, ?_⟩
    · rw [← hxy.1] at sb
      exact sb
    · simp only [protoOf, epbsFamily]
      erw [ma, mb]
      exact @decide_eq_true _ (FG.instDecidableSlashable x y) hxy

end Consensus.EpbsGoldilocks
end
