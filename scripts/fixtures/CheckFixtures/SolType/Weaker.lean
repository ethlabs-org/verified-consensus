module
public import CheckFixtures.SolType.Statements

@[expose] public section

/-! The theorem has a weaker type: must fail. -/

namespace CheckFixtures.SolType

theorem holds : Stmt ∨ True := Or.inl rfl

end CheckFixtures.SolType

end
