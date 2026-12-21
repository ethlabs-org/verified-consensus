module

public import CheckFixtures.Manifest.Other

@[expose] public section

/-! Fixture of the review manifest self-test (check.sh step 9b, `spec-surface manifest`). `Base` is the baseline;
each variant changes one line of it: `AbbrevDep` an abbreviation's body, `DefaultDep` a field default and
`InstanceDep` an instance body, each to name a definition that `Base` does not reach, which the manifest must
show; `ProofOnly` changes only a theorem's proof, which the manifest must not show. `Pair`'s derived instance has a
ranged helper (`instDecidableEqPair.decEq`) inside its own range, which the manifest folds into the instance;
`Wide.short` lies inside the lines of `Wide`, but `Wide` is declared in `Other`, so it keeps its own row. -/

namespace Manifest

def viaAbbrev : Nat := 1
def viaDefault : Nat := 2
def viaInstance : Nat := 3

abbrev bound : Nat := 0

structure Config where
  width : Nat := 0
  width_nonneg : 0 ≤ width := Nat.zero_le _

class Pick where
  pick : Nat

instance instPickNat : Pick := ⟨viaInstance⟩

theorem two_lt_three : 2 < 3 := by decide

def w : Fin 3 := ⟨2, two_lt_three⟩

structure Pair where
  a : Nat
  b : Nat
  deriving DecidableEq

def pairCode (p : Pair) : Nat := if p = ⟨0, 0⟩ then 0 else 1

def Wide.short (v : Wide) : Nat := v.f1

def Stmt : Prop := ∀ c : Config, ∀ v : Wide, c.width + bound + Pick.pick + w.val + pairCode ⟨1, 2⟩ + v.short ≥ 0

end Manifest
