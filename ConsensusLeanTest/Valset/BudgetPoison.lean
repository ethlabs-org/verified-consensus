module
public import ConsensusLean.Dynamic.Spec.Correctness

@[expose] public section

/-! # A protocol can falsify its own fault budget

`FGObservationBudget` ranges over the read-path tables that the interface reports, and no clause
of `DynamicBehaviour` asks those tables to be `Bound`. `poison` adds a zero-weight read-path table
at the cuts where `bad` holds. Every binding, accountability, sleepy and outage clause survives
(`poisoned_behaviour`), while the budget is false on every run with an honest bad cut
(`poisoned_budget_false`). So the healthy rows and change liveness need to hold only on runs
without a bad cut: a protocol that stops finalizing may report the table when it stops. -/

namespace Consensus.Valset.Poison
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A table without weight. -/
def zero (V : Type) : Snapshot V := ⟨0, 0, fun _ => 0⟩

/-- `S`, reporting the zero table on every read path at the bad cuts. -/
abbrev system (S : WSystem V) (bad : S.Run → V → Nat → Prop) : WSystem V where
  toSystem := S.toSystem
  weights r v i :=
    { readSnapshots := fun g => {p | p ∈ (S.weights r v i).readSnapshots g ∨
        (bad r v i ∧ p = zero V)}
      uses := (S.weights r v i).uses }

/-- `I`, with the matching read-path source; every other reader is unchanged. -/
abbrev interface {S : WSystem V} (I : Interface S) (bad : S.Run → V → Nat → Prop) :
    Interface (system S bad) where
  governing := I.governing
  governingOf := I.governingOf
  tests := I.tests
  events := I.events
  adoptedChain := I.adoptedChain
  authentic := I.authentic
  genesisRoot := I.genesisRoot
  commitLog := I.commitLog
  finalLog := I.finalLog
  readChain := I.readChain
  transactions := I.transactions
  entryTime := I.entryTime
  entryFinalizedEpoch := I.entryFinalizedEpoch
  entryFinalizedTime := I.entryFinalizedTime
  onReadPath r g v i s := I.onReadPath r g v i s ∨
    (bad r v i ∧ s = ⟨zero V, I.readChain r g v i, [], [], ∅⟩)
  runKey := I.runKey

variable {S : WSystem V} {I : Interface S} {bad : S.Run → V → Nat → Prop}

/-- No honest reader reports the zero table on the run. -/
def Good (S : WSystem V) (bad : S.Run → V → Nat → Prop) (r : S.Run) : Prop :=
  ∀ v i, i ≤ (S.trace r).cuts → (S.pt r).HonestAt v ((S.trace r).cutTime i) → ¬ bad r v i

omit [DecidableEq V] in
/-- **The budget is false on every run that is not good.** -/
theorem poisoned_budget_false (g : S.schema.Id) {r : S.Run} (h : ¬ Good S bad r) :
    ¬ FGObservationBudget (system S bad) (interface I bad) r := by
  intro hB
  refine h fun v i hi hh hb => ?_
  have h0 := (hB.2 v i hi hh _ (Or.inr ⟨g, Or.inr ⟨hb, rfl⟩⟩)).1
  simp [total, mass, zero] at h0

omit [DecidableEq V] in
/-- The poisoned budget implies the original one. -/
theorem budget_of_poisoned {r : S.Run}
    (h : FGObservationBudget (system S bad) (interface I bad) r) : FGObservationBudget S I r :=
  ⟨h.1, fun v i hi hh s hs => h.2 v i hi hh s
    (hs.imp_right fun ⟨g, hg⟩ => ⟨g, Or.inl hg⟩)⟩

/-- **Every binding clause survives, and the budgeted rows are owed on good runs only.** The
hypotheses are `DynamicBehaviour` of the original system with `Good` added to the premise of each
row that assumes the budget. -/
theorem poisoned_behaviour {Prog : Type} {X : Progress S.toSystem Prog} {K : Contract Prog}
    {D : Service K.Idx} {E : ExecutionData S} (g : S.schema.Id)
    (final : (S.schema.output .final).isSome)
    (execution : ∃ B : ExecutionBinding S I, B.toExecutionData = E)
    (integrity : S.Holds (ConsentedSubmitted S I) (fun _ => RequestIntegrity E))
    (reads : S.Holds (fun _ => True) (ReadBinding S I))
    (paths : S.Holds (fun _ => True) (PathBinding S I))
    (bind : S.Holds (fun _ => True) (Bind S I))
    (stamps : ∀ gst, S.Holds
      (fun r => S.Healthy X.toExternal K gst r ∧ FGObservationBudget S I r ∧ Good S bad r)
      (FaithfulStamps S I D))
    (rows : Rows S X K (fun r g => AccountablySafe S I r K.params.α g)
      (fun gst r => S.Healthy X.toExternal K gst r ∧ FGObservationBudget S I r ∧ Good S bad r)
      (fun r => S.Sleepy X.toExternal K r ∧ PairBudget S I (S.aheadDur K r) r)
      (fun T b₀ b₁ r => S.Outage X.toExternal K T b₀ b₁ r ∧ PairBudget S I (S.aheadDur K r) r))
    (change : ∀ g, S.schema.output .final = some g → ∀ idx gst,
      S.Holds (fun r => S.Healthy X.toExternal K gst r ∧
        (FGObservationBudget S I r ∧ Good S bad r) ∧
        S.prog X K .final idx (S.ready K gst r) (S.pt r).horizon r)
      (fun r => ∀ u k j, k ≤ (S.trace r).cuts →
        (S.pt r).HonestAt u ((S.trace r).cutTime k) →
        IsRequestAt (Fintype.card V) (I.finalLog r g u k) j →
        ∀ v i, i ≤ (S.trace r).cuts → (S.pt r).Ready (S.cDur K r) v ((S.trace r).cutTime i) →
        deadline S K D idx r (max ((S.trace r).cutTime k) (S.heal K .final idx gst r)) ≤
          (S.trace r).cutTime i →
        ∀ s ∈ I.governing r v i, (I.finalLog r g u k).take (j + 1) <+: s.log ∧ j ∈ s.applied)) :
    DynamicBehaviour (system S bad) X K (interface I bad) D
      ⟨E.decoder, E.actualBlock, E.blockTime, E.finalizedPrefix, E.finalizedSlot, E.eligibleTest,
        E.acceptedCheckpoint, E.signed⟩ := by
  have key : ∀ r : S.Run, FGObservationBudget (system S bad) (interface I bad) r →
      FGObservationBudget S I r ∧ Good S bad r := fun r h =>
    ⟨budget_of_poisoned h, by_contra fun hg => poisoned_budget_false g hg h⟩
  obtain ⟨B, rfl⟩ := execution
  exact
    { final := final
      execution := ⟨{ B with }, rfl⟩
      integrity := integrity
      reads := reads
      paths := fun r hv ht => (paths r hv ht).imp_left fun h g v i hi => by
        obtain ⟨h1, h2⟩ := h g v i hi
        refine ⟨?_, ?_⟩
        · ext p
          change (p ∈ (S.weights r v i).readSnapshots g ∨ _) ↔ _
          rw [h1]
          constructor
          · rintro (⟨s, hs, rfl⟩ | ⟨hb, rfl⟩)
            · exact ⟨s, Or.inl hs, rfl⟩
            · exact ⟨_, Or.inr ⟨hb, rfl⟩, rfl⟩
          · rintro ⟨s, hs | ⟨hb, rfl⟩, rfl⟩
            · exact Or.inl ⟨s, hs, rfl⟩
            · exact Or.inr ⟨hb, rfl⟩
        · rintro s (hs | ⟨-, rfl⟩)
          · exact h2 s hs
          · rfl
      stamps := fun gst r hv h => stamps gst r hv ⟨h.1, key r h.2⟩
      bind := bind
      rows :=
        { rows with
          finalAccountable := fun g hg r hv ht => (rows.finalAccountable g hg r hv ht).imp_left
            fun h u i v j hi hj hu hv => (h u i v j hi hj hu hv).imp_right fun
              ⟨a, b, ha, hb, hab, h0, hl, hca, hcb, hra, hrb, rest⟩ =>
                ⟨a, b, ha, hb, hab, h0, hl, hca, hcb, Or.inl hra, Or.inl hrb, rest⟩
          healthyLive := fun cap g hg i gst r hv h =>
            rows.healthyLive cap g hg i gst r hv ⟨⟨h.1.1, key r h.1.2⟩, h.2⟩
          healedSafe := fun cap g hc hg i gst r hv h =>
            rows.healedSafe cap g hc hg i gst r hv ⟨⟨h.1.1, key r h.1.2⟩, h.2⟩ }
      changeLiveness := fun g hg idx gst r hv h =>
        change g hg idx gst r hv ⟨h.1, key r h.2.1, h.2.2⟩ }

end
end Consensus.Valset.Poison
end
