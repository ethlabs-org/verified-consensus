module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.GoldilocksLink
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SleepyNumbers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.LeaderFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Offline
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Quiet
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Proofs.RegimesRealizable.Main
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The weighted regimes occur

`weighted_occurs`: the regimes of a changing validator set occur, for Goldilocks that counts with
any mechanism. `weighted_sleepyOccurs`: the sleepy and outage ones need no assumption set. The runs
are those of a fixed set (`Shape.occurs_of_quiet`): the only
transaction is `0`, which is no request, so every table that tests a block still has the weights of
genesis, and one validator at most is faulty.

`weighted_badProposer`: the healthy regime also occurs with a faulty proposer in every window.

These runs show that the regimes are not empty. That changes happen is a separate claim
(`ChangesOccur`). -/

namespace Consensus.Goldilocks.TableRule
open Model AsChainShape Shape

private theorem quiet_onlyZero {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (hn : 1 ≤ (pubOf E).n) {rho : Model.Run (compiled (goldilocks S)) E} (hq : Quiet rho)
    (hv : rho.ExecutionValid) : OnlyZero (compiledHost S (pubOf E) hn) rho :=
  onlyZero_of_submitted hq fun _ _ _ hi ha x hx =>
    have ⟨w, t, _, h⟩ := compiled_submitted rho hn hv hq.causal hq.relay hi ha x hx
    ⟨w, t, h⟩

open Outages in
/-- **The weighted sleepy and outage regimes occur** wherever there is room, for every mechanism
that the node counts with and every advert with the sleepy numbers. -/
theorem weighted_sleepyOccurs (S : Setup) (M : Mechanism) (hS : S.quorum = M.quorum) {K : Advert}
    (hK : Obligations.SleepyNumbers S K.contract) (ha : K.params.Admissible)
    (hf : ProgressFits K.contract (goldilocks S)) (ht : ProgressTolerant schema K.contract)
    (V : Type) [Fintype V] [DecidableEq V] (hr : K.params.Room (Fintype.card V))
    (h4 : 4 ≤ Fintype.card V) :
    let L := goldilocksLeaders S
    SleepyOccurs L K (weighted L K M (goldilocksHost S)) V := by
  intro L
  have live : ∀ {E : Env V} (hn : 1 ≤ (pubOf E).n) (rho : Model.Run (goldilocksFamily S) E),
      rho.ExecutionValid → ¬ rho.HashCollision →
      NoFaultyQuorum M (goldilocksHost S (pubOf E) hn) rho → ∀ cap g, cap ≠ .final →
      schema.output cap = some g → ∀ i, Sleepy L K rho → LedOn L K rho cap i 0 rho.horizon →
        (reads rho).TxLive (delays rho K.params.catchUp) g 0
          (delays rho (K.params.latency cap i)) :=
    fun hn rho hv hc hf cap g hcap hg i hs hl =>
      (goldilocks_sleepyLive S hS hK rho hn hv cap g hcap hg i ⟨hs, fun _ => hf⟩ hl).resolve_right
        hc
  revert live
  refine of_compiled_led S (p := fun F L N => (∀ {E : Env V} (hn : 1 ≤ (pubOf E).n)
      (rho : Model.Run F E), rho.ExecutionValid → ¬ rho.HashCollision →
      NoFaultyQuorum M (N (pubOf E) hn) rho → ∀ cap g, cap ≠ .final →
      schema.output cap = some g → ∀ i, Sleepy L K rho → LedOn L K rho cap i 0 rho.horizon →
        (reads rho).TxLive (delays rho K.params.catchUp) g 0
          (delays rho (K.params.latency cap i))) → SleepyOccurs L K (weighted L K M N) V)
    fun live => ?_
  have h2 : 2 ≤ Fintype.card V := by omega
  exact sleepyOccurs_of_quiet (goldilocks S) (shapeLeaders_observes S) ha hf ht V
    (shapeLeaders_progress S V) hr
    (fun rho q hv _ h => ⟨h, fun hn => quiet_noFaultyQuorum (quiet_onlyZero hn q hv) q h2⟩)
    (outagesOccur_of ha hr h4 (compiled_leadersSend hK) compiled_readsLeaders
      (fun E => exists_lead_selection (goldilocks S) (shapeLeaders_observes S)
        (fun pub s => congrFun (congrFun (shapeLeaders_role S) pub) s) E (fun _ => rfl) (by omega))
      rfl rfl
      (fun rho hv hc q => live (by change 1 ≤ Fintype.card V; omega) rho hv hc
        (quiet_noFaultyQuorum (quiet_onlyZero _ (q rfl) hv) (q rfl) h2))
      fun rho T b₀ b₁ hv _ q h =>
        ⟨h, fun hn => quiet_noFaultyQuorum (quiet_onlyZero hn q hv) q h2⟩)

/-- **The weighted regimes occur** wherever there is room, for every mechanism that the node counts
with. -/
theorem weighted_occurs (S : Setup) (A : ContractAssumptions S) (M : Mechanism)
    (hS : S.quorum = M.quorum) (V : Type) [Fintype V] [DecidableEq V]
    (hr : (goldilocksAdvert A).params.Room (Fintype.card V)) :
    let L := goldilocksLeaders S
    let K := goldilocksAdvert A
    Occurs L K (weighted L K M (goldilocksHost S)) V := by
  intro L K
  have ha : K.params.Admissible := Obligations.meetsObligations_admissible S A
  have hf := Obligations.meetsObligations_progressFits S A
  have h1 : 1 < K.params.β * Fintype.card V := by
    have := ha.β_range.1
    have := hr.2.1
    linarith
  have h5 := (Obligations.meetsObligations_optimalFaultTolerance S A).room_iff _ |>.1 hr
  have sleepy := weighted_sleepyOccurs S M hS (Obligations.sleepyNumbers S A) ha hf
    (Obligations.meetsObligations_progressTolerant S A) V hr (by omega)
  revert sleepy
  exact of_compiled_led S (p := fun F L N => SleepyOccurs L K (weighted L K M N) V →
    Occurs L K (weighted L K M N) V) (occurs_of_quiet (goldilocks S) (shapeLeaders_observes S) ha hf
    V (shapeLeaders_progress S V) hr fun rho g q hv _ h => ⟨(TableRule.healthy_iff.1 h).2, fun hn =>
      quiet_faultsBelow (quiet_onlyZero hn q hv) q h1 (by omega)⟩)

/-- **Liveness needs no honest proposer in every slot**, for every mechanism: at some index, a clean
healthy run in the weighted regime has a faulty proposer in every `gap` consecutive slots, while the
leader pattern of `cap` recurs, a transaction is owed, and one whole window of the pattern lies
between the first ready time and the horizon. -/
theorem weighted_badProposer (S : Setup) (A : ContractAssumptions S) (M : Mechanism) (V : Type)
    [Fintype V] [DecidableEq V] (hr : (goldilocksAdvert A).params.Room (Fintype.card V))
    (cap : Capability) (Δ g : Time) (h₁ : 1 < Δ) :
    let L := goldilocksLeaders S
    let K := goldilocksAdvert A
    ∃ (i : K.Idx) (E : Env V) (rho : Model.Run (goldilocksFamily S) E),
      CleanAt Δ rho ∧ StaticFaults rho.point ∧
      HealthyLed L K (weighted L K M (goldilocksHost S)) rho cap i g ∧
      rho.point.TxLiveActive (delays rho K.params.catchUp) (healFrom K rho cap i g)
        (delays rho (K.params.latency cap i)) ∧
      readyFrom K rho g + ((K.progress cap i).len : Time) * (L.grid (pubOf E)).slotLen ≤
        rho.horizon ∧
      ∀ a : Blocks.Slot, ∃ s, a ≤ s ∧ s < a + ((K.progress cap i).gap : Nat) ∧
        (rho.sel (L.role (pubOf E) s)).Nonempty ∧
          ∀ k ∈ rho.sel (L.role (pubOf E) s), rho.key k ∈ rho.faultyAt 0 := by
  intro L K
  refine of_compiled_led S (p := fun F L N => ∃ (i : K.Idx) (E : Env V) (rho : Model.Run F E),
    CleanAt Δ rho ∧ StaticFaults rho.point ∧ HealthyLed L K (weighted L K M N) rho cap i g ∧
    rho.point.TxLiveActive (delays rho K.params.catchUp) (healFrom K rho cap i g)
      (delays rho (K.params.latency cap i)) ∧
    readyFrom K rho g + ((K.progress cap i).len : Time) * (L.grid (pubOf E)).slotLen ≤
      rho.horizon ∧
    ∀ a : Blocks.Slot, ∃ s, a ≤ s ∧ s < a + ((K.progress cap i).gap : Nat) ∧
      (rho.sel (L.role (pubOf E) s)).Nonempty ∧
        ∀ k ∈ rho.sel (L.role (pubOf E) s), rho.key k ∈ rho.faultyAt 0) ?_
  have ha : K.params.Admissible := Obligations.meetsObligations_admissible S A
  have h1 : 1 < K.params.β * Fintype.card V := by
    have := ha.β_range.1
    have := hr.2.1
    linarith
  obtain ⟨i, ⟨E, rho⟩, q, ⟨⟨hv, hc, hst⟩, hA⟩, ⟨he, hs, hp, hl⟩, hact, hbad⟩ :=
    quiet_badProposer (goldilocks S) K.contract V ha hr
      (Obligations.meetsObligations_progressFits S A)
      (Obligations.meetsObligations_progressTolerant S A) cap (by cases cap <;> rfl) Δ g h₁
  rw [← shapeLeaders_progress S V] at hs hp
  refine ⟨i, E, rho, ⟨hA, hv.toStructuralValid, hv.unforged, hc⟩, hst,
    ⟨(sysOf_eagerFrom_iff rho g).1 he,
    ⟨(TableRule.healthy_iff.1 ((Consensus.healthy_iff (shapeLeaders_observes S) rho g).1 hs)).2, fun
      hn =>
      quiet_faultsBelow (quiet_onlyZero hn q hv) q h1 (by omega)⟩, hp⟩, hl, ?_, ?_⟩
  · rw [shapeLeaders_grid]
    have h0 : 0 ≤ readyFrom K rho g := by
      have := le_max_right g 0
      have : 0 ≤ delays rho K.params.catchUp := mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le
      unfold readyFrom
      linarith
    refine le_trans (add_le_add_left (le_max_left _ 0) _) ?_
    exact hact
  · rw [shapeLeaders_role]
    exact hbad

end Consensus.Goldilocks.TableRule
end
