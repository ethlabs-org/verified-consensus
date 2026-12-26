module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Defs

public section

/-! # What the payload argument assumes: the envelope and the payload committee

`EnvelopeBy r b d`: an honest node has an envelope that binds `b` by time `d`.

The voters of the next slot read the ballots of the payload committee of `b` by `t + 5Δ`, `t` the
start of the slot of `b`. `PayloadMajority` says that the honest YES votes are more than half of
the seats that may count in such a read. It is an assumption on the payload committee, which the
regimes do not watch: without it, faulty members can outvote the honest ones, and a voter then
chooses EMPTY although every honest member holds the payload. A seat that is honest at `t + 2Δ`
and faulty before the read counts against the majority, since a second, conflicting vote turns its
YES into a NO. So does an honest member that votes otherwise, for example because it has just woken
up. -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- An honest node sends or admits an envelope that binds `b` by time `d`. -/
def EnvelopeBy (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) (d : Time) : Prop :=
  ∃ v i P, SendOrAdmitAt r v i (.envelope P) ∧ r.2.point.HonestAt v (evtTime r i) ∧
    evtTime r i ≤ d ∧ P.Binds b id

theorem envelopeBy_iff {r : (epbsSystem ep V).Run} {b : Beacon (Fintype.card V)} {d : Time} :
    EnvelopeBy r b d ↔ ∃ v i P, SendOrAdmitAt r v i (.envelope P) ∧
      r.2.point.HonestAt v (evtTime r i) ∧ evtTime r i ≤ d ∧ P.Binds b id := Iff.rfl

open Classical in
/-- The payload committee seats, honest at `t + 5Δ`, whose node votes YES for `b` at `t + 2Δ`. -/
noncomputable def payloadYes (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) :
    Finset (Fin (Fintype.card V)) :=
  (r.2.sel (.ptc b.slot)).filter fun k =>
    r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * b.slot + 5 * r.1.ΔAC) ∧
    ∃ j, evtTime r j = 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ∧
      SendOrAdmitAt r (r.2.key k) j (.ptc (yesBallot b k))

theorem mem_payloadYes {r : (epbsSystem ep V).Run} {b : Beacon (Fintype.card V)}
    {k : Fin (Fintype.card V)} : k ∈ payloadYes r b ↔ k ∈ r.2.sel (.ptc b.slot) ∧
      r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * b.slot + 5 * r.1.ΔAC) ∧
      ∃ j, evtTime r j = 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ∧
        SendOrAdmitAt r (r.2.key k) j (.ptc (yesBallot b k)) := by
  classical
  exact Finset.mem_filter

open Classical in
/-- The payload committee seats that may count in a read by `t + 5Δ`: those faulty by then, and
those whose node sends a ballot at `t + 2Δ`. -/
noncomputable def payloadVoters (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) :
    Finset (Fin (Fintype.card V)) :=
  (r.2.sel (.ptc b.slot)).filter fun k =>
    ¬ r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * b.slot + 5 * r.1.ΔAC) ∨
    ∃ j a, evtTime r j = 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ∧
      SendOrAdmitAt r (r.2.key k) j (.ptc a) ∧ a.signer = k ∧ a.slot = b.slot

theorem mem_payloadVoters {r : (epbsSystem ep V).Run} {b : Beacon (Fintype.card V)}
    {k : Fin (Fintype.card V)} : k ∈ payloadVoters r b ↔ k ∈ r.2.sel (.ptc b.slot) ∧
      (¬ r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * b.slot + 5 * r.1.ΔAC) ∨
        ∃ j a, evtTime r j = 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ∧
          SendOrAdmitAt r (r.2.key k) j (.ptc a) ∧ a.signer = k ∧ a.slot = b.slot) := by
  classical
  exact Finset.mem_filter

/-- **The honest YES votes are more than half of the payload committee seats that vote.** -/
def PayloadMajority (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop :=
  (payloadVoters r b).card < 2 * (payloadYes r b).card

theorem payloadMajority_iff {r : (epbsSystem ep V).Run} {b : Beacon (Fintype.card V)} :
    PayloadMajority r b ↔ (payloadVoters r b).card < 2 * (payloadYes r b).card := Iff.rfl

end Consensus.EpbsGoldilocks
end
