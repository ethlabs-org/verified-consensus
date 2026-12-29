module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct

@[expose] public section

/-! # ePBS users agree on blocks and on payloads: the statements

**Not certified.** The certified statement speaks of the transactions that users read. Here it is
the tip of the confirmed chain: a block, and what is decided about its payload, which is there, is
not there, or is still open (`confirmedReadAtCut`). A tip extends another if it is reached from it
along blocks that honest nodes had. After a tip that says that the payload is there come only blocks
that build on it (`RunExtends`). So two users whose tips are compatible never say opposite things
about a payload. One of them may know less.

| | who agrees |
| --- | --- |
| `sleepy` | all ready users, throughout a sleepy run |
| `healed` | all ready users from the certified heal point of a healthy run on |
| `outage` | whoever is ready before an outage with whoever is ready 9 delays after it or later |

**Against the statements of older proofs** (`AnyRule.HealthyReadPoint.healed`,
`AnyRule.OutageReadPoint.protection`, `AnyRule.SleepyLayer1`):
* `outage` and `sleepy` say the same, in the certified situations.
* `healed` has other conditions, and neither statement gives the other. There users agree from 6
  delays after a leader's block on, if finality was reset before by a lock of an honest node. Here
  nothing is asked of locks: honest leaders came until the heal point, and users agree from this
  point on. The timeout is `fgSlots` or more, and at least 6.
* That the block of a leader is in what all users read later is the third part of `healed` there.
  Here this is `Included.blockHealed` in `EpbsIncluded`.

`EpbsAgreeProof` proves it. -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

/-- **From time `t₀` on ready users agree on blocks and on payloads.** They are asked after any
event of the run. -/
structure ReadsAgree (t₀ : Time) : Prop where
  /-- Of any two tips one extends the other, or they are the same. -/
  compatible : ∀ u v i j, t₀ ≤ r.2.cutTime i → t₀ ≤ r.2.cutTime j → ReadyCut r u i →
    ReadyCut r v j → CompatibleNodes r (confirmedReadAtCut r u i) (confirmedReadAtCut r v j)
  /-- What one user reads later extends what it read before. -/
  grows : ∀ v i j, i ≤ j → t₀ ≤ r.2.cutTime i → ReadyCut r v i → ReadyCut r v j →
    RunExtends r (confirmedReadAtCut r v i) (confirmedReadAtCut r v j)

/-- **What a ready user reads at time `T` every ready user reads from time `t₀` on**: the block, and
what is decided about its payload. -/
def ReadStays (T t₀ : Time) : Prop := ∀ u, ReadyRead ep r u T → ∀ t ≥ t₀, ∀ v,
  ReadyRead ep r v t → RunExtends r (confirmedRead r u T) (confirmedRead r v t)

/-- **When users agree** in a run. -/
structure Agreement : Prop where
  sleepy : Sleepy (epbsAdvert ep) r.2 → ReadsAgree r 0
  healed : ∀ (cap : Capability) (X : (epbsAdvert ep).Idx) (gst : Time), cap ≠ .final →
    (ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout) → Healthy (epbsAdvert ep) r.2 gst →
      LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 cap X (readyFrom (epbsAdvert ep) r.2 gst)
        (healFrom (epbsAdvert ep) r.2 cap X gst) →
          ReadsAgree r (healFrom (epbsAdvert ep) r.2 cap X gst)
  outage : ∀ T b₀ b₁, Outage (epbsAdvert ep) r.2 T b₀ b₁ → ReadStays r T (b₁ + 9 * r.1.ΔAC)

variable (ep V)

/-- **Users agree on blocks and on payloads**, on every run without a forged signature or a hash
collision, with the stock quorum. -/
def UsersAgree : Prop := (∀ gp, ep.quorum gp = .stock gp.n gp.hn) →
  ∀ r : (epbsSystem ep V).Run, (epbsSystem ep V).Valid r → ¬ r.2.HashCollision → Agreement r

end Consensus.Layers.Slots.EpbsRun
end
