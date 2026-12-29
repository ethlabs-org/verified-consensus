module
public import ConsensusLeanLayers.Check.Backed
public import ConsensusLeanLayers.Check.EpbsRecovery
public import ConsensusLeanLayers.Check.EpbsStretch
public import ConsensusLeanLayers.Check.ResetQuick
public import ConsensusLeanLayers.Combined.TodayEpbsReset

public section

/-! # Today's ePBS is renewed in time: the proof

Not part of the design and not measured. The proof is that of `Check/ResetQuick`, for the walk and
the ballot of ePBS. What ePBS adds is what a vote says of finality (`stop_votes`). A leader builds
on its head, as in Goldilocks. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayEpbsQuick
open Chain Epbs Finality Framed TodayEpbs Optimistic

/-- **A healthy run is renewed in time.** -/
theorem renewsInTime {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {k c : Nat} : RenewsInTime V B onPayload k c := by
  intro committee slot rank pairRank r W f justified K honest q e g H z X G o n R some few grow set good hz hX h6 h8 hk hc
  have := works R
  have S := ground R some few grow.few set.old
  obtain ⟨a, h1, h2, h3⟩ := S.renews (rank := pairRank) (L₀ := f.leaving) (F₀ := f.finalizing) (stop_votes R S.given) (fun _ _ _ _ h => h.ge) (fun _ _ _ hQ => hQ.1.1 ▸ rfl) hk hc R.chain.finality
    (R.chain.tied.toBacked (honest_votes R.chain.enough)) (grow.toBacked R.chain.finality R.chain.enough) set good hz h6 h8 le_rfl
  exact ⟨a, h1, h2, set.toBefore.mono fun i (h : n < i) => h2.trans_lt h, fun i a b => good i a (by omega), h3⟩

/-- **For any quorum rule**: the chain is that of a run in which everybody voted for what a chain decided. -/
theorem backedRenewsInTime {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {k c : Nat} : BackedRenewsInTime V B onPayload k c := by
  intro committee slot rank pairRank r W f justified K honest q e enough tested g H z X G o n hr some few sole grow set good hz hX h6 h8 hk hc
  have : Nonempty V := (some 0).to_type
  have R := hr.toRuns
  have := works R
  have S := ground (g := g) (H := H) R some few sole.byAll set.old
  obtain ⟨a, h1, h2, h3⟩ := S.renews (rank := pairRank) (L₀ := f.leaving) (F₀ := f.finalizing) (stop_votes R S.given) (fun _ _ _ _ h => h.ge) (fun _ _ _ hQ => hQ.1.1 ▸ rfl) hk hc hr.finality
    hr.tied grow { set with } good hz h6 h8 le_rfl
  exact ⟨a, h1, h2, set.toBefore.mono fun i (h : n < i) => h2.trans_lt h, fun i a b => good i a (by omega), h3⟩

end Consensus.Layers.TodayEpbsQuick

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.TodayEpbsQuick.renewsInTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.TodayEpbsQuick.renewsInTime

/-- info: 'Consensus.Layers.TodayEpbsQuick.backedRenewsInTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.TodayEpbsQuick.backedRenewsInTime
end
