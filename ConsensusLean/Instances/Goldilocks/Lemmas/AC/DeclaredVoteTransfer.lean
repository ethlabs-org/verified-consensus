module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Views
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt

public section

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type} {A : ACState sp.n} {Φ : Frm sp.n FGP} {s : Nat}

/-- Each effective previous-slot entry is backed in the reader's actual pool. -/
theorem merged_declared_backing {v : Vote sp.n} (hs : v.slot = s)
    (hv : v ∈ (mergedVoteView sp A Φ (s + 1)).votes) :
    v ∈ A.pool s ∨ v.val ∈ equivocators {w | w ∈ A.pool s} := by
  rcases hv with base | ⟨_, _, _, backed⟩
  · left
    simpa using (List.mem_filter.mp base).1
  · simpa [ShouldCountDeclaredVote, hs] using backed

end Consensus.Goldilocks.AC

end
