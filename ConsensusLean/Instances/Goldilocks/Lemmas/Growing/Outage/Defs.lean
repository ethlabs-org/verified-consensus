module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Core
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.FastExpiry
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.Outputs
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.HeadLock
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPointLocks

public section

/-! # Outage lock bases and extending majorities

* `ExtendingMajorityAt tr H K B q d`: the extending majority of label `q`, with the opponents
  charged at `d` in the slot-`q` committee of `K` (`(H d)ᶜ` and the slot-`q` casters honest at `d`
  whose vote does not extend `B`). -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Payload Vote)

end Consensus.Goldilocks.Compose

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}

/-- The base of the label-`(j₀ − 1)` protection at `x`'s update at cut `c`: root cover, or a
fresh lock of label `j` and expiry `j + k` on a frame block above `P`. -/
def PrevBaseAt (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (P : AC.Blk sp.n (List (FG.Att sp.n)))
    (j : Nat) (x : Fin sp.n) (c : Nat) (ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))) :
    Prop :=
  Anc (tr.HonestBlocksAt H) P (tr.state x c).fg.F ∨
    ∃ L f, L ∈ ℓ.frame.tree ∧ ℓ.frame.Anc P L ∧
      (⟨L.root, j, f, j + sp.k⟩ : AC.Lock) ∈ (tr.state x (c + 1)).ac.locks

/-- The base of the label-`j₀` protection at `x`'s first label-`j₀` update at cut `c`: root
cover, or a fresh label-`j` lock of expiry `j + k` on a frame block above `P`. -/
def CoverBaseAt (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (P : AC.Blk sp.n (List (FG.Att sp.n)))
    (j : Nat) (x : Fin sp.n) (c : Nat) (ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))) :
    Prop :=
  Anc (tr.HonestBlocksAt H) P (tr.state x c).fg.F ∨
    ∃ L f, ℓ.frame.Anc P L ∧
      (⟨L.root, j, f, j + sp.k⟩ : AC.Lock) ∈ (tr.state x (c + 1)).ac.locks

variable {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}

end Consensus.Goldilocks.Compose.Growing

end
