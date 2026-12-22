module
public import CheckFixtures.SolType.Statements

@[expose] public section

/-! No theorem for the statement: must fail. -/

namespace CheckFixtures.SolType

theorem other : Stmt := rfl

end CheckFixtures.SolType

end
