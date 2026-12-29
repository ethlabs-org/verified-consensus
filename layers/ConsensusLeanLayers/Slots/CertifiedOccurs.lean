module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.LeaderFacts
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SleepyNumbers
public import ConsensusLean.Proofs.RegimesRealizable.Main
import ConsensusLeanLayers.Slots.EpbsCorrect
import ConsensusLeanLayers.Slots.TodayRunCorrect
import ConsensusLeanLayers.Slots.EpbsHealthySlots
import ConsensusLeanLayers.Slots.EpbsSituations
import ConsensusLeanLayers.Slots.EpbsSteady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.GoodSlotsOccur
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Steady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Obligations.Main

public section

/-! # The certified situations occur, from the layers

`goldilocksRegimesOccur` and `epbsRegimesOccur` prove the certified statements
`GoldilocksRegimesOccur` and `EpbsRegimesOccur` word for word. The runs are those of the library.
An outage is shown to matter by a transaction that would have come in without it, and that is where
these proofs need the sleepy liveness. Here it comes from the layers.

`sleepyLive_of` is what makes one theorem enough for Goldilocks: every advert with the sleepy
numbers asks for the same liveness as `goldilocksSleepyAdvert`, only its indices can be fewer. -/

namespace Consensus.Layers.Slots

open Consensus Model Shape Blocks

/-! ## Goldilocks -/

section
open Goldilocks Goldilocks.AsChainShape TodayRun Outages

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {S : Setup}

/-- **Liveness at the sleepy advert is liveness at every advert with the sleepy numbers.** -/
theorem sleepyLive_of {L : Leaders F} {K : Advert} (hK : Obligations.SleepyNumbers S K.contract)
    (h1 : K.params.catchUp = (goldilocksSleepyAdvert S).params.catchUp)
    {rho : Run F E} {g : O.Id} {cap : Capability} (hcap : cap ≠ .final)
    (live : let A := goldilocksSleepyAdvert S
      ∀ X, Sleepy A rho → LedOn L A rho cap X 0 rho.horizon →
        (reads rho).TxLive (delays rho A.params.catchUp) g 0 (delays rho (A.params.latency cap X)))
    (i : K.Idx) (hs : Sleepy K rho) (hl : LedOn L K rho cap i 0 rho.horizon) :
    (reads rho).TxLive (delays rho K.params.catchUp) g 0 (delays rho (K.params.latency cap i)) := by
  obtain ⟨X, hX, hlat⟩ := hK.progress cap i (by cases cap <;> simp at hcap ⊢)
  have h2 : K.params.latency cap i = 4 * X + 6 := hlat
  have h3 : K.progress cap i = ⟨Pattern.single, X, 1⟩ := ProgressReq.recur.inj hX
  have h4 : K.params.θ = 1 / 2 := hK.θ
  have h5 : K.params.ahead = 5 := hK.ahead
  have h6 : K.params.committeeAhead = 5 := hK.committeeAhead
  unfold Sleepy at hs
  unfold LedOn at hl
  rw [h1, h4, h5, h6] at hs
  rw [h1, h3] at hl
  rw [h1, h2]
  exact live X hs hl

/-- Transactions get in on quiet sleepy runs. -/
private theorem live (S : Setup) [S.Stock] {K : Advert}
    (hK : Obligations.SleepyNumbers S K.contract)
    (hc : K.params.catchUp = (goldilocksSleepyAdvert S).params.catchUp) (V : Type) [Fintype V]
    [DecidableEq V] : LiveOn (goldilocksLeaders S) K (fun _ _ => False) V [] :=
  (iff_compiled S fun _ L => LiveOn L _ (fun _ _ => False) V []).2
    fun _ hv hd _ _ hs led cap g hcap hg i =>
    sleepyLive_of hK hc hcap (fun X => (engineSleepyCorrect (on := S.optimistic)
      { valid := hv.toStructuralValid, signed := hv.unforged, digests := hd,
        quorum := inferInstance, optimistic := rfl }).sleepyLive cap g hcap hg X) i hs (led cap i)

/-- **All situations occur under the healthy assumptions**, at the numbers of `healthyAdvert A`. -/
theorem goldilocksHealthyOccur (S : Setup) (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn)
    (A : HealthyAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (hr : (healthyAdvert A).params.Room (Fintype.card V)) :
    Occurs (goldilocksLeaders S) (healthyAdvert A) (regimes (healthyAdvert A)) V :=
  have : S.Stock := ⟨hq⟩
  Growing.healthy_regimes_occur_of S A V hr
    (live S (K := healthyAdvert A) (Obligations.sleepyNumbers S A) rfl V)

/-- **The certified situations of Goldilocks occur**, with the sleepy liveness of the layers. -/
theorem goldilocksRegimesOccur : GoldilocksRegimesOccur :=
  Growing.regimes_occur_of fun S _ _ hK hc V _ _ => live S hK hc V

end

/-! ## ePBS -/

section
open EpbsGoldilocks EpbsRun Outages

/-- **Transactions get in on steady runs of ePBS**, with the latency for a good slot in every slot.
The runs on which an outage is shown to matter use this. -/
theorem epbs_liveOn {ep : EpbsParams} (hq : ∀ gp, ep.quorum gp = .stock gp.n gp.hn) {V : Type}
    [Fintype V] [DecidableEq V] (h5 : 5 ≤ Fintype.card V) (ys : List Tx) :
    LiveOn (epbsLeaders ep) (epbsTxAdvert ep 1) (committeeSeats ep) V ys := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  intro E rho hv hd _ steady hs led cap g hcap hg _
  have hc : Clean (⟨E, rho⟩ : (epbsSystem ep V).Run) :=
    ⟨⟨hv.toStructuralValid, hv.unforged, hd⟩, hq⟩
  have h := steadyLive hc.toFaithful (noneAlone_of hc (sleepy_good hc.toFaithful hs).1) h5
    steady hs led
  cases cap <;> first | exact absurd rfl hcap | (obtain rfl := Option.some.inj hg; exact h)

/-- **The certified situations of ePBS occur, and good slots do**, with the sleepy guarantees of the
layers. -/
theorem epbsRegimesOccur : EpbsRegimesOccur := by
  intro ep V _ _ hq hr
  have h5 := EpbsGoldilocks.Correct.room_population (ep := ep) hr
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  refine ⟨EpbsGoldilocks.Correct.occurs_if hr (epbs_liveOn hq h5 []),
    goodSlotsOccur_if hr fun {E rho _} hΔ A _ => ?_⟩
  have hc : Clean (⟨E, rho⟩ : (epbsSystem ep V).Run) :=
    ⟨⟨A.valid.toStructuralValid, A.valid.unforged, A.clean⟩, hq⟩
  refine ⟨fun i B hB hz => sleepyFollowed hc.toFaithful
    (noneAlone_of hc (sleepy_good hc.toFaithful A.sleepy).1) A.sleepy hB (A.awake _) hz,
    A.sleepy, A.eager.psync le_rfl hΔ, ⟨?_, fun v t _ _ _ => A.awake v t⟩,
    A.eager.slowWithin le_rfl hΔ, A.committee _ _⟩
  change ((rho.faultyAt rho.horizon).card : ℚ) < 1 / 3 * Fintype.card V
  rw [show rho.faultyAt rho.horizon = ∅ by rw [A.faulty]; split_ifs <;> rfl, Finset.card_empty,
    Nat.cast_zero]
  have : (0 : ℚ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  linarith

end

end Consensus.Layers.Slots

/-- info: 'Consensus.Layers.Slots.goldilocksRegimesOccur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.goldilocksRegimesOccur

/-- info: 'Consensus.Layers.Slots.epbsRegimesOccur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.epbsRegimesOccur

/-- info: 'Consensus.Layers.Slots.goldilocksHealthyOccur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.goldilocksHealthyOccur
end
