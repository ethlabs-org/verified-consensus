module
public import CheckFixtures.SolType.Statements

@[expose] public section

/-! The theorem has exactly the statement as its type: passes. -/

namespace CheckFixtures.SolType

theorem holds : Stmt := rfl

end CheckFixtures.SolType

end
