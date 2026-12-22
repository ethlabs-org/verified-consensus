module
public import ConsensusLean.Instances.Goldilocks.Family
namespace Consensus.Goldilocks
open Model Blocks Shape AsChainShape
/-- The role of a queued body is the one the old text chose. -/
theorem pollRole_eq (B : VoteBinding) (n t : Nat) (b : Body) :
    pollRole B n b = (B.candidateRole n (.poll t) (.data b)).getD .poll := by
  cases b with
  | vote w z =>
    cases hp : B.participationKind with
    | none => cases hd : decodeVote n w <;> simp [pollRole, VoteBinding.candidateRole, VoteBinding.voteRole, hp, hd]
    | some k => cases hd : decodeVote n w <;> simp [pollRole, VoteBinding.candidateRole, hp, hd]
  | _ => cases hp : B.participationKind <;> simp [pollRole, VoteBinding.candidateRole, hp]
/-- A proposal keeps its duty's role. -/
theorem proposal_role (B : VoteBinding) (n s : Nat) (hs : 0 < s) (h : Header Info) :
    (B.candidateRole n (.propose s hs) (.item h)).getD (.proposer s) = .proposer s := by
  cases hp : B.participationKind <;> simp [VoteBinding.candidateRole, hp]
#print axioms pollRole_eq
#print axioms proposal_role
end Consensus.Goldilocks
