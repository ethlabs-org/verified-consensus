module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.WalkDomain

/-! # The reader's domain on the whole span from the anchor to a node

`headReadAtCut_extends_of_majority` asks for the walk's domain at every node `u` between the
anchor and the target `x` (its `hDom` premise). At an honest cut of a sleepy run, with `x` above the
start and compatible with every node confirmed from it on, every such `u` other than `x` has an outgoing frame edge towards `x`: a bound
child edge puts `u` in the domain (`walkPath_domain`); a status edge from a PENDING `u` leads to
a resolved node of the same beacon, which is either `x` itself (whose beacon the terminal domain
places in the viable tree) or the parent of a bound child edge towards `x` (`walkPath_viable`).
Only the terminal node `x` needs its own domain evidence. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- **The walk's domain on the span to a node compatible with every confirmation**, given the terminal
node's domain (the `hDom` premise of `headReadAtCut_extends_of_majority`). -/
theorem walkSpan_domain (sleepy : SleepyFrom r s₀) {y : V} {j : Nat} (hj : HonestCut r y j)
    {x : Node} (hP : ∀ c, EventFrom r s₀ j c → CompatibleNodes r c x)
    (hx : RunExtends r s₀.node x) (a : Node)
    (hterm : let L := Reads.atCut r y j
      let Φ := Goldilocks.Node.frame L.node
      AC.domain (Family.params L) L.node.ac Φ Φ.tree x) :
    let L := Reads.atCut r y j
    let Φ := Goldilocks.Node.frame L.node
    ∀ u, Extends Φ a u → Extends Φ u x → AC.domain (Family.params L) L.node.ac Φ Φ.tree u := by
  intro L Φ u hau hux
  rcases Relation.ReflTransGen.cases_head hux with rfl | ⟨w, huw, hwx⟩
  · exact hterm
  obtain ⟨B, hB, hBr, ⟨hup, hwr, hws⟩ | ⟨hwp, C, hC, hCr, hbind⟩⟩ := huw
  · -- a status edge from a PENDING `u` to `w`, a resolved node of `u`'s beacon
    have hv : ∃ B' ∈ Φ.viableTree Φ.tree, B'.root = B.root := by
      rcases Relation.ReflTransGen.cases_head hwx with rfl | ⟨w', hww', hw'x⟩
      · obtain ⟨B', hB', hB'r, -⟩ := hterm
        exact ⟨B', hB', hB'r.trans hwr⟩
      · obtain ⟨B₁, hB₁, hB₁r, ⟨hwp', -, -⟩ | ⟨hw'p, C, hC, hCr, hbind⟩⟩ := hww'
        · exact absurd hwp' hws
        · obtain ⟨wr, ws⟩ := w'
          simp only at hw'p hCr
          subst hw'p hCr
          obtain ⟨hB₁v, -⟩ :=
            walkPath_viable sleepy hj hP hx B₁ hB₁ C hC _ hbind hw'x
          exact ⟨B₁, hB₁v, hB₁r.trans hwr⟩
    obtain ⟨B', hB', hr⟩ := hv
    exact ⟨B', hB', hr.trans hBr, Or.inl hup⟩
  · -- a bound child edge from `u` towards `x`
    obtain ⟨wr, ws⟩ := w
    simp only at hwp hCr
    subst hwp hCr
    obtain ⟨ur, us⟩ := u
    simp only at hBr hbind
    subst hBr
    exact (walkPath_domain sleepy hj hP hx a B hB C hC us hbind hwx hau).1

end Consensus.EpbsGoldilocks

end
