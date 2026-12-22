module
public import ConsensusLean.ProtocolBlocks.Spec.Blocks

public section

/-! # No ledger lists a transaction twice -/

namespace Consensus.Blocks

/-- Removing the duplicates of a list leaves none. -/
theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    subst h
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨fun h => ?_, ih _ (Nat.lt_succ_of_le (List.length_filter_le _ _)) _ rfl⟩
      have := (List.mem_filter.1 (List.mem_eraseDups.1 h)).2
      simp at this

theorem ledgerOf_nodup {I : Type} (c : Chain I) : (ledgerOf c).Nodup := nodup_eraseDups _

end Consensus.Blocks

end
