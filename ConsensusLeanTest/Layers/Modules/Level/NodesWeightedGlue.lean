module
public import ConsensusLeanTest.Layers.Modules.Level.NodesWeighted
public import ConsensusLeanTest.Layers.Modules.Level.NodesObligations
public import ConsensusLeanTest.Layers.Modules.Feature.ProposalsObligations
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksGlue
public import ConsensusLeanTest.Layers.Modules.Feature.LifetimeGlue
public import ConsensusLeanTest.Layers.Modules.Feature.WeightsGlue
public import ConsensusLeanTest.Layers.Modules.Node.Glue

public section

/-! # The claims of nodes with weights and another lifetime follow from the obligations -/

namespace Consensus.Layers.Modules.NodesWeighted

variable {V B : Type} [PartialOrder B] [OrderBot B] {weight : Nat → V → Nat} {k l : Nat}

omit [OrderBot B] in
/-- The code does what the design says, because that of `Level/Nodes` does. -/
theorem coded (h : (Nodes.code k : Node.Code V B).Implements (Paper.design k)) (hl : l ≤ k) :
    (code weight k l : Node.Code V B).Implements ⟨weigh weight, (slow k).upTo l⟩ where
  size := rfl
  locks q v j := by
    have e := h.locks q v j
    ext L
    constructor
    · rintro ⟨M, hM, h1, h2⟩
      obtain ⟨Y, h3, h4, h5⟩ : M ∈ _ := e ▸ (show M ∈ (Paper.design k).locks q v j from hM)
      have h5 : M.last = j + k := h5
      exact ⟨Y, h3, h1 ▸ h4, by simp only [code]; omega⟩
    · rintro ⟨Y, h3, h4, h5⟩
      have h5 : L.last = j + l := h5
      have hM : (⟨L.block, j + k⟩ : Lock B) ∈ (Paper.design k).locks q v j :=
        (congrArg (_ ∈ ·) e).mpr ⟨Y, h3, h4, rfl⟩
      exact ⟨_, hM, rfl, by simp only; omega⟩

theorem claims (start : Chain.SafeFromStart) (again : Chain.SafeAgain)
    (survives : Chain.SurvivesOutage) (progress : Proposals.Progress) (fits : Slow.Fits)
    (steady : Slow.Steady) (slowCoded : Nodes.SlowCoded) (follows : Node.Follows)
    (locks : Node.LocksKept) (good : Node.GoodSlots) : Claims := by
  intro V B _ _ _ weight k l hl hk
  let D : Design V B := ⟨weigh weight, (slow k).upTo l⟩
  have hD := measure_weigh weight
  have back : D.locks.Backed l := (Slow.backed (k := k) (by omega)).upTo
  have sound := (Slow.sound fits steady (by omega) hD (D := D)).upTo hk
  have safe := fun r : Led D => (start V B D l hD back r.chain r.follows).or
    (again V B D k l (by omega) hk hD back Slow.rooted.upTo r.chain r.follows)
  have short : D.locks.Fits l := fun r v tree h => sound.fits r v tree fun i M hM =>
    ⟨(h i M hM).1.trans (by omega), (h i M hM).2⟩
  have h : Node.Linked (code weight k l) D := Node.linked follows locks good hD hl hk
    (fun tree fin => coded (slowCoded V B k (by omega) tree fin) hk) back short
  refine h.meets (p := recovering D (k + l - 2)) (fun r hr g s hs => ?_)
    (((meets_calm safe).and (meets_due fun r => progress V B D _ hD r (safe r) calm_good)).and
      (meets_outage fun r => survives V B D _ k l (by omega) hk hD sound (Slow.covers.upTo hk)
        r.chain r.follows trivial))
  have hg := fun i hi => (h.good r hr i (hs.1 i hi)).1
  exact hs.2.imp (fun e => ⟨e, fun i => hg i (e ▸ Nat.zero_le i)⟩) fun h => ⟨hg, h⟩

end Consensus.Layers.Modules.NodesWeighted
end
