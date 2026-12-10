module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Ticks

@[expose] public section

/-! # Healthy kit: released envelopes and the run facts decided with them

`availOf hz b τ`: some envelope of payload `b` was released in the run to the horizon `hz` by `τ`
(`availH` for HK). The G5 bundles read it as a fact about the run: the payload of a FULL edge was
actually released by the read. The kernel checks of HL (`Segs.lean`, `HLCheck.lean`) also decide,
per segment, that every held stamp is of a payload released by its time (`SampW`), that every
tally majority for a FULL status is of a released payload (`OrW`), that held envelopes stay held
with their stamp (`ServOkOf`) and that end cuts are at their times (`CutTimeOkOf`). These are facts
about the run, not assumptions of any statement. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- The envelopes of a list of releases: payload key and release time. -/
def envOfRel (R : Rel) : List (PayloadId × Time) :=
  R.filterMap fun x =>
    match x.2.2.msg with
    | .data (.ac (.envelope P)) => some (envKey P, x.2.1)
    | _ => none

/-- The envelopes the run to the horizon `hz` releases. -/
noncomputable def envRel (hz : Nat) : List (PayloadId × Time) := envOfRel (relOf w0 (esOf hz))

/-- Availability from a list of envelope releases: one of the payload was released by the time. -/
def availL (L : List (PayloadId × Time)) (b : PayloadId) (τ : Time) : Prop :=
  ∃ x ∈ L, x.1 = b ∧ x.2 ≤ τ

instance (L : List (PayloadId × Time)) (b : PayloadId) (τ : Time) : Decidable (availL L b τ) := by
  unfold availL; infer_instance

/-- The kit's availability: an envelope of the payload was released by the time. -/
def availOf (hz : Nat) (b : PayloadId) (τ : Time) : Prop := availL (envRel hz) b τ

noncomputable instance (hz : Nat) (b : PayloadId) (τ : Time) : Decidable (availOf hz b τ) := by
  unfold availOf; infer_instance

/-- HK's availability. -/
abbrev availH : PayloadId → Time → Prop := availOf 18

/-- Every envelope a node holds at the horizon `hz` is held from its receipt, with a sample of its
payload, at the end of every time. -/
def ServOkOf (hz : Nat) : Prop := ∀ z ∈ List.range (hz + 1), ∀ v : VH,
  ∀ x ∈ (worldH hz v).S.ac.envelopes, x.2 ≤ (z : Time) → x ∈ (worldH z v).S.ac.envelopes ∧
    ∃ y ∈ (worldH z v).S.ac.observations, y.1 = envKey x.1 ∧ y.2 ≤ (z : Time)

noncomputable instance (hz : Nat) : Decidable (ServOkOf hz) := by unfold ServOkOf; infer_instance

/-- The service facts of HK. -/
abbrev ServOk : Prop := ServOkOf 18

/-- The end cut of each time to the horizon `hz` is at that time. -/
def CutTimeOkOf (hz : Nat) : Prop :=
  ∀ z ∈ List.range (hz + 1), (runH (esOf hz) hz).cutTime (cutH z) = (z : Time)

noncomputable instance (hz : Nat) : Decidable (CutTimeOkOf hz) := by
  unfold CutTimeOkOf; infer_instance

/-- The end-cut times of HK. -/
abbrev CutTimeOk : Prop := CutTimeOkOf 18

/-- Every sample of every node of `w` is of a payload available by the releases `L`. The kit
passes the run's releases (`envRel hz`), or a literal list proved equal to them, so a check of a
segment of the run does not simulate the run a second time to read them. -/
def SampAt (L : List (PayloadId × Time)) (w : Wd) : Prop :=
  ∀ v : VH, ∀ y ∈ (w v).S.ac.observations, availL L y.1 y.2

noncomputable instance (L : List (PayloadId × Time)) (w : Wd) : Decidable (SampAt L w) := by
  unfold SampAt; infer_instance

/-- `SampAt` before every event of the list and after the last. -/
def SampW (L : List (PayloadId × Time)) : Wd → List Ev → Prop
  | w, [] => SampAt L w
  | w, e :: es => SampAt L w ∧ SampW L (stepE w e).1 es

noncomputable instance decSampW (L : List (PayloadId × Time)) :
    ∀ (w : Wd) (es : List Ev), Decidable (SampW L w es)
  | w, [] => by unfold SampW; infer_instance
  | w, e :: es => by
    unfold SampW
    haveI := decSampW L (stepE w e).1 es
    infer_instance

/-- The availability conditions on the tallies event `e` adds, over each node's held chain. -/
def OrAt (L : List (PayloadId × Time)) (w : Wd) (e : Ev) : Prop :=
  ∀ v : VH, ∀ q ∈ talW w e v, ∀ B ∈ ((stepE w e).1 v).S.E,
  ((participantsC q.heads).card < 2 * (actualC ((stepE w e).1 v).S.E q.heads ⟨B.root, .full⟩).card →
    availL L (payloadId B) q.time) ∧
  ∀ p ∈ q.ptc, B.slot = q.slot →
    directMajorityC B p →
    availL L (payloadId B) q.time

noncomputable instance (L : List (PayloadId × Time)) (w : Wd) (e : Ev) :
    Decidable (OrAt L w e) := by
  unfold OrAt; infer_instance

/-- `OrAt` at every event of the list. -/
def OrW (L : List (PayloadId × Time)) : Wd → List Ev → Prop
  | _, [] => True
  | w, e :: es => OrAt L w e ∧ OrW L (stepE w e).1 es

noncomputable instance decOrW (L : List (PayloadId × Time)) :
    ∀ (w : Wd) (es : List Ev), Decidable (OrW L w es)
  | _, [] => isTrue trivial
  | w, e :: es => by
    unfold OrW
    haveI := decOrW L (stepE w e).1 es
    infer_instance

end Consensus.EpbsGoldilocks.Healthy

end
