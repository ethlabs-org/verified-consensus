module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ArmedLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # A reader's own lock above a prefix survives to a later cut

The lock route for a record whose own lock is still stored (the same-slot optimistic case): a
lock written by a logged call of the reader, above a prefix `x`, is retained (its target
possibly shortened, still above `x`; slot, fast flag and expiry unchanged) at every later honest
cut, unless the finalized floor covers `x` first (`floor_or_stored_lock_of_retention`, started
inside the writing event). One call keeps it (`armed_lock_call`) when the call's frame holds `x`
above its floor in the walk's domain, the lock is unexpired at the call, and the call's unlock
batch is not after the lock's slot (`AC.step_keeps_armed_lock` with its batch guard false). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **One AC step keeps an armed lock whose unlock batch is not after the lock's slot.** -/
theorem armed_lock_call {sp : Goldilocks.AC.ACParams} {pre : State sp.n} {Ψ : Frame sp.n}
    {t : Time} {a : Node} {l : Lock} (self : Fin sp.n) (c : (epbsAC sp).Call)
    (hTree : (eraseFrame Ψ).tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame Ψ).tree)
    (hF : (eraseFrame Ψ).F ∈ (eraseFrame Ψ).tree)
    (hFa : Extends (eraseFrame Ψ) ⟨(eraseFrame Ψ).F.root, .pending⟩ a)
    (hDomain : AC.domain sp (eraseState pre) (eraseFrame Ψ) (eraseFrame Ψ).tree a)
    (hl : l ∈ pre.locks) (hExpiry : sp.slot t ≤ l.expiry) (hal : Extends (eraseFrame Ψ) a l.target)
    (hbatch : sp.slot t ≤ l.slot + 1) :
    ∃ x, Extends (eraseFrame Ψ) a x ∧
      {l with target := x} ∈ ((epbsAC sp).step self pre Ψ t c).1.locks :=
  AC.step_keeps_armed_lock self c hTree hRoot hF hFa hDomain hl hExpiry hal
    (fun _ _ hb => absurd hb (by omega))

end Consensus.EpbsGoldilocks

end
