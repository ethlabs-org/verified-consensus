module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationProvenance

public section

/-! # Goldilocks Obligations: an own forwarding release in the simulating trace

Two facts of the simulating trace of a valid execution, independent of which nodes are honest:

* `cutMap_succ_le_of_time_lt`: the trace cuts of an engine event before the time of a trace cut
  come before that cut;
* `sent_forward_accepted`: a forwarding wrapper a node releases at its sending event is stamped
  with that event's time, and the node accepted the wrapped block at that time, at a cut of the
  event.

The holdings and the observation deadline are their users'. -/

namespace Consensus.Goldilocks.Obligations
open AsChainShape Simulation

open Shape Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E)

/-- **An own forwarding release is an own acceptance**: a forwarding wrapper of `B` with stamp `t`
that `y`'s node releases at its sending event `i` at `u` has `t = u`, and `y` accepts `B` at time
`t` at a cut of the event. -/
theorem sent_forward_accepted (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    {y x : Fin (Fintype.card V)} {i : Nat} {u t : Time} {o : Wire (Fintype.card V) S.vote}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (Model.pubOf E) hn)}
    (hi : rho.SendsAt (rho.key y) i u) (ho : o ∈ rho.releasesAt i)
    (hdecode : decodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B)) :
    t = u ∧ ∃ k < cutMap S rho hn (i + 1),
      (simTrace S rho hn).AcceptAt y k B ∧ (simTrace S rho hn).time k = t := by
  have hxy := released_forward_signer S rho hn hi ho hdecode
  rw [hxy] at hdecode
  have hkey : rho.ownKey (rho.key y) = y := rho.key.symm_apply_apply _
  refine ⟨released_forward_stamp S rho hn hv hi ho hdecode, ?_⟩
  obtain ⟨k, hk, ha, ht⟩ : ∃ k < cutMap S rho hn (i + 1),
      (simTrace S rho hn).AcceptAt (rho.ownKey (rho.key y)) k B ∧
      (simTrace S rho hn).time k = t := by
    rcases hi with he | ⟨receipt, he⟩
    · exact tick_released_forward_acceptance S rho hn hv he ho hdecode
    · exact delivery_released_forward_acceptance S rho hn hv he ho hdecode
  exact ⟨k, hk, hkey ▸ ha, ht⟩

end Consensus.Goldilocks.Obligations

end
