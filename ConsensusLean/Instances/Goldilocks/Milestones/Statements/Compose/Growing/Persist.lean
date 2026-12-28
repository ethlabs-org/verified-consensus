module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Persist
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Growing.Run
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Growing

@[expose] public section

/-! # Goldilocks Persist vocabulary under growing faults (statements)

The vocabulary of C1.1's premises (`Statements/Compose/Persist`) for a time-indexed honest set `H`
(antitone), over `Growing.GoldilocksRun`; C1.1 itself is retired as a milestone statement. Its
premises read faults as follows:

* the writer is honest at its write; votes are those of nodes honest at their votes; every node
  named at a cut is honest at that cut; caches at `t_s` are those of nodes honest at `t_s`;
* the counts are charged where they are consumed: `f < h_t` at each vote time; the
  half-committee of slot `s'` among the validators honest at `t_{s'+1} + Δ`, by when the votes of
  slot `s' + 1` that read it are cast, that voted in slot `s'` while honest; and `2 f < n` at
  `t_m + Δ`, the last `ac_to_fg` call the attestations read;
* **(K1)**, the attestation cut of G1.10 at the scope of C1.1, is charged at the consumption
  horizon of the whole induction, `d = t_m + 2Δ` (every block the cuts cover is accepted before
  `t_{s'} + 2Δ ≤ t_m + 2Δ`): the namers of an excluded entry are the validators compromised by
  `d` or naming it by `T₀ = t_{s+1} + Δ`. A consumer discharges it from a fault bound at `d`, not
  from a fixed honest set.

Statements only: no proofs here. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams goldilocksAC Vote Payload)

variable {sp : ACParams}
  (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))

/-- The votes of slot `σ` of the validators honest at their votes. -/
def honestVotes (σ : Nat) : Set (Vote sp.n) :=
  {v | ∃ x j e', x ∈ H (tr.time j) ∧ AC.VoteAt tr.projAC x j e' ∧ e'.msg = v ∧ v.slot = σ}

end Consensus.Goldilocks.Compose.Growing

end
