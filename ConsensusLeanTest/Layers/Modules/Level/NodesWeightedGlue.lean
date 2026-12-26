module
public import ConsensusLeanTest.Layers.Modules.Level.NodesWeighted
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksCodeObligations
public import ConsensusLeanTest.Layers.Modules.Feature.ProposalsObligations
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksGlue
public import ConsensusLeanTest.Layers.Modules.Feature.LifetimeGlue
public import ConsensusLeanTest.Layers.Modules.Feature.WeightsGlue
public import ConsensusLeanTest.Layers.Modules.Node.Glue
public import ConsensusLeanTest.Layers.Modules.Restart.Glue

public section

/-! # The claims of nodes with weights and another lifetime follow from the obligations -/

namespace Consensus.Layers.Modules.NodesWeighted

variable {V B : Type} [PartialOrder B] [OrderBot B] {weight : Nat → V → Nat} {k l : Nat}

/-- The code does what the design says, because that of `Level/Nodes` does. -/
theorem coded (h : (Slow.code k : Node.Code V B).Implements (.plain (slow k))) (hl : l ≤ k) :
    (code weight k l : Node.Code V B).Implements
      (.simple (weigh weight) ((slow k).upTo l)) where
  simple := rfl
  locks q v j := by
    funext s
    have e : ∀ s, slow k q v j s = _ := fun s => congrFun (h.locks q v j) s
    ext X
    constructor
    · exact fun ⟨hX, hs⟩ => ⟨((Set.ext_iff.1 (e s) X).1 hX).1, hs⟩
    · exact fun ⟨hX, hs⟩ => ⟨(Set.ext_iff.1 (e s) X).2
        ⟨hX, le_trans hs (Nat.add_le_add_left hl j)⟩, hs⟩

theorem claims (start : Chain.SafeFromStart) (again : Chain.SafeAgain)
    (survives : Chain.SurvivesOutage) (progress : Proposals.Progress) (fits : Slow.Fits)
    (steady : Slow.Steady) (slowCoded : Slow.Coded) (follows : Node.Follows)
    (locks : Node.SameLocks) (good : Node.GoodSlots) (remembers : Node.Remembers) : Claims := by
  intro V B _ _ _ weight k l hl hk
  let D : Design V B := .simple (weigh weight) ((slow k).upTo l)
  have hD := measure_weigh weight
  have back : D.locks.Backed l := (Slow.backed (k := k) (by omega)).upTo
  have sound := (Slow.sound fits steady (by omega) hD (D := D)).upTo hk
  have safe := fun r : Led D => (start V B D l hD back r.chain r.follows
    (.simple hD r.follows)).1.or
    (again V B D k l (by omega) hk hD back Slow.rooted.upTo r.chain r.follows
      (.simple hD r.follows) (.simple hD r.follows))
  have short : D.locks.Fits l := fun r v tree h => sound.fits r v tree fun i s Y hY =>
    ⟨(h i s Y hY).1.trans (by omega), (h i s Y hY).2⟩
  have rooted : D.locks.Rooted k := Slow.rooted.upTo
  by_cases fin : ∀ X : B, {Y | Y ≤ X}.Finite
  swap
  · exact Node.meets_infinite fin
  have impl : _ → (code weight k l : Node.Code V B).Implements D := fun tree =>
    coded (slowCoded V B k (by omega) tree fin) hk
  have h : Node.Linked (code weight k l : Node.Code V B) := Node.linked follows locks good hD hl hk
    (fun tree _ => impl tree) back sound.shrinks short rooted
  have m := (Node.same remembers (show 1 ≤ k by omega) rfl impl back rooted).refines
    (k + l - 2) k l |>.meets
    (fun r => r.follows.tree)
    (((meets_calm safe).and (meets_due fun r =>
      progress V B D _ hD r (safe r) (.simple hD r.follows)
      (.simple hD r.follows _) calm_good)).and
      (meets_outage fun r => survives V B D _ k l (by omega) hk hD sound (Slow.covers.upTo hk)
        r.chain r.follows trivial (.simple hD r.follows)))
  refine h.meets (fun r hr g s hs => ?_) m
  have hg := fun i hi => (h.good r hr i (hs.1 i hi)).1
  exact hs.2.imp (fun e => ⟨e, fun i => hg i (e ▸ Nat.zero_le i)⟩) fun h => ⟨hg, h⟩

end Consensus.Layers.Modules.NodesWeighted
end
