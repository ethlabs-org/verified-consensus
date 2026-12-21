module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.VoteBranch
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FreshLock
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.LockHistory

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

/-- A current-slot read lock lies below the common head of earlier honest
casts. This supplies the causal induction step without assuming future votes
or extending the reader's honesty past its own clock. -/
theorem projectedTrace_current_read_lock_below_of_earlier_heads
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e)
    {l : AC.Lock} (hl : l ∈ e.readPoint.locks) (hs : l.slot = e.msg.slot)
    (hP : AC.CommitteeP (voteK S epochOf rho)
      ((projectedTrace S epochOf rho hn).projAC.upTo ((projectedTrace S epochOf rho hn).time i))
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)})
    (hf : 4 * ((voteK S epochOf rho).committee e.msg.slot ∩
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)}ᶜ).ncard <
        3 * (S.params (pubOf E) hn).committeeSize)
    {B L : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {z | rho.key z ∉ rho.faultyAt t}))
    (hIH : ∀ x j e', j < i →
      rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e' →
      e'.msg.slot = e.msg.slot → e'.msg.head = B.root)
    (hL : L ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {z | rho.key z ∉ rho.faultyAt t})) (hLr : L.root = l.block) :
    Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {z | rho.key z ∉ rho.faultyAt t})) L B := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  exact AC.current_read_lock_below_of_earlier_heads hr hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hl hs (voteK S epochOf rho) hP hf hB
    (fun x hx j hji e' he hes => by
      obtain ⟨ht, he⟩ := AC.upTo_voteAt.mp he
      exact hIH x j e' hji (hac.localRun.antitone ht hx) he hes) hL hLr

end Consensus.Goldilocks.Dynasty.Simulation

end
