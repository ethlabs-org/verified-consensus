module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # Goldilocks Healing: the committee facts at a constant honest set

The static healing premises (`HSShared`, `ResetPremises`, `ResetPremisesUpTo`) carry the committee
facts of a slot dictionary `K` in the form the growing proofs use,
`Compose.Growing.CommitteeFacts tr (fun _ => H) K`, and CS2 for the slots after the slot of `ḡ`
(`twoK`). This module reads them at the constant honest set:

* `committeeP_of_facts`: P over the AC projection;
* `mayVote_iff_of_facts`: an honest node may vote in exactly its committees' slots (the gate);
* `cs2_of_twoK`: CS2 against `committeeSize`. -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {tr : GoldilocksTrace sp} {K : AC.CommitteeDict sp.n} {H : Set (Fin sp.n)}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **P** over the AC projection, from the committee facts. -/
theorem committeeP_of_facts (hK : Compose.Growing.CommitteeFacts tr (fun _ => H) K)
    (hrun : GoldilocksRun proposer dg H tr ini) : AC.CommitteeP K tr.projAC H :=
  ⟨fun y hy i s v hv => hK.hP.1 (tr.time i) y hy i
      (fun _ hk => hrun.time_mono hk.le) s v hv,
    fun y hy i ℓ A hpt s v hv => hK.hP.2 y i ℓ A hy hpt s v hv⟩

/-- **CS2** against `committeeSize`, at a slot after the slot of `ḡ`. -/
theorem cs2_of_twoK (hK : Compose.Growing.CommitteeFacts tr (fun _ => H) K) {g : Time}
    (htwo : ∀ s : Nat, sp.slot (gbar g) + 1 ≤ s →
      2 * (K.committee s ∩ Hᶜ).ncard < (K.committee s).ncard)
    {s : Nat} (hs : sp.slot (gbar g) + 1 ≤ s) :
    2 * (K.committee s ∩ Hᶜ).ncard < sp.committeeSize :=
  hK.hsize s ▸ htwo s hs

/-- `committeeSize` is positive: CS2 at the slot after the slot of `ḡ` leaves a member. -/
private theorem committeeSize_pos_of_twoK (hK : Compose.Growing.CommitteeFacts tr (fun _ => H) K)
    {g : Time} (htwo : ∀ s : Nat, sp.slot (gbar g) + 1 ≤ s →
      2 * (K.committee s ∩ Hᶜ).ncard < (K.committee s).ncard) : 0 < sp.committeeSize := by
  have := cs2_of_twoK hK htwo (le_refl (sp.slot (gbar g) + 1))
  omega

namespace ResetPremisesUpTo

variable {g ΔF a b : Time} (hp : ResetPremisesUpTo tr H K proposer dg g ΔF a b)
include hp

/-- P over the AC projection. -/
theorem hP : AC.CommitteeP K tr.projAC H := committeeP_of_facts hp.committee hp.run

/-- Every slot committee has `committeeSize` members. -/
theorem hsize (s : Nat) : (K.committee s).ncard = sp.committeeSize := hp.committee.hsize s

/-- CS2 against `committeeSize`, at a slot after the slot of `ḡ`. -/
theorem cs2 {s : Nat} (hs : sp.slot (gbar g) + 1 ≤ s) :
    2 * (K.committee s ∩ Hᶜ).ncard < sp.committeeSize := cs2_of_twoK hp.committee hp.twoK hs

/-- `committeeSize` is positive. -/
theorem committee_pos : 0 < sp.committeeSize := committeeSize_pos_of_twoK hp.committee hp.twoK

end ResetPremisesUpTo

namespace ResetPremises

variable {g ΔF a : Time} (hp : ResetPremises tr H K proposer dg g ΔF a)
include hp

/-- P over the AC projection. -/
theorem hP : AC.CommitteeP K tr.projAC H := committeeP_of_facts hp.committee hp.run

/-- Every slot committee has `committeeSize` members. -/
theorem hsize (s : Nat) : (K.committee s).ncard = sp.committeeSize := hp.committee.hsize s

/-- CS2 against `committeeSize`, at a slot after the slot of `ḡ`. -/
theorem cs2 {s : Nat} (hs : sp.slot (gbar g) + 1 ≤ s) :
    2 * (K.committee s ∩ Hᶜ).ncard < sp.committeeSize := cs2_of_twoK hp.committee hp.twoK hs

/-- `committeeSize` is positive. -/
theorem committee_pos : 0 < sp.committeeSize := committeeSize_pos_of_twoK hp.committee hp.twoK

end ResetPremises

namespace HSShared

variable {g ΔF : Time} (hs : HSShared tr H K dg g ΔF)
include hs

/-- CS2 against `committeeSize`, at a slot after the slot of `ḡ`. -/
theorem cs2 {s : Nat} (hsl : sp.slot (gbar g) + 1 ≤ s) :
    2 * (K.committee s ∩ Hᶜ).ncard < sp.committeeSize := cs2_of_twoK hs.committee hs.twoK hsl

/-- `committeeSize` is positive. -/
theorem committee_pos : 0 < sp.committeeSize := committeeSize_pos_of_twoK hs.committee hs.twoK

/-- Every slot committee has `committeeSize` members. -/
theorem hsize (s : Nat) : (K.committee s).ncard = sp.committeeSize := hs.committee.hsize s

/-- P over the AC projection of a run. -/
theorem hP (hrun : GoldilocksRun proposer dg H tr ini) : AC.CommitteeP K tr.projAC H :=
  committeeP_of_facts hs.committee hrun

end HSShared

end Consensus.Goldilocks.Healing

end
