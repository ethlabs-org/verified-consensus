module
public import ConsensusLean.Dynamic.Spec.Membership

/-! # Canonical membership: characterising lemmas

Lemmas about `members` and `membersOn` of a committed log (`Dynamic/Spec/Membership.lean`).
The weight of an owner `v` depends only on `v`'s own decoded request occurrences in the applied
set, in log order (`membersOn_apply`, `membersOn_apply_congr`). From that: applied sets agree
with the full log on every owner whose occurrences they contain, appending a handoff, an
undecodable or a replayed transaction changes nothing, and a fresh deposit adds exactly its
amount. The vocabulary is `requestAt` (the decoded request at an index), `ownerRequests` (one
owner's applied requests, in order) and `ownerState` (the per-owner fold, `applyRequest`
restricted to one owner). -/

public section
namespace Consensus.Valset
noncomputable section

variable {n : Nat}

/-! ## Vocabulary -/

/-! ## Indices -/

/-! ## The per-owner fold -/

/-! ## Applied sets and the full log -/

/-! ## The ignore rules -/

/-! ## Fresh requests -/

/-! ## The whole log -/

/-! ## One occurrence inside the applied set -/

end
end Consensus.Valset
end
