module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotFullCoverProof
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Genesis
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry

/-! # Sleepy layer 1 from its remaining fields

`SleepyLayer1`'s event safety and directional read extension are the case of a sleepy run that
starts at genesis (`sleepy_eventSafety`, `read_extension_of_sleepy`); the fields left as inputs are
the anchored frames, output and source provenance and proposal coverage (`SleepyLayer1Rest`). For
any start they give the safety of ready readers (`SleepyFrom.readySafe`). -/

public section

namespace Consensus.EpbsGoldilocks

/-- **Ready readers agree and never roll back** from a time from which every ready read is one from
the start on. -/
theorem SleepyFrom.readySafe {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    {r : (epbsSystem ep V).Run} {s₀ : Start} (sleepy : SleepyFrom r s₀)
    (svc : ACService r s₀.gst r.2.horizon) {t₀ : Time}
    (hread : ∀ y i, ReadyCut r y i → t₀ ≤ r.2.cutTime i → ReadFrom r s₀ y i) :
    ((epbsSystem ep V).trace r).ReadySafe ((epbsSystem ep V).cDur (epbsContract ep) r)
      .confirmed t₀ := by
  have pre {u w : V} {i k : Nat} (hi : ReadFrom r s₀ u i) (hk : ReadFrom r s₀ w k)
      (he : RunExtends r (confirmedReadAtCut r u i) (confirmedReadAtCut r w k)) :
      Family.out (Reads.atCut r u i) .confirmed <+: Family.out (Reads.atCut r w k) .confirmed :=
    confirmed_prefix_of_runExtends sleepy.clean hi.honest hk.honest he
  refine ⟨fun u w i k hi hk hu hw => ?_, fun u i k hi hik hk hu hu' => ?_⟩
  · have h1 := hread u i ⟨hi.1, hu⟩ hi.2
    have h2 := hread w k ⟨hk.1, hw⟩ hk.2
    exact (h1.compatible sleepy svc h2).imp (pre h1 h2) (pre h2 h1)
  · have h1 := hread u i ⟨hi.1, hu⟩ hi.2
    exact pre h1 (hread u k ⟨hk.1, hu'⟩ hk.2)
      (read_extension_of_sleepy sleepy svc u i k hik h1 ⟨hk.1, hu'⟩)

variable (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V]

/-- **`SleepyLayer1` without event safety and read extension.** -/
structure SleepyLayer1Rest : Prop where
  frames : ∀ (r : (epbsSystem ep V).Run), RunSleepy r → AnchoredFrames r
  OutputProvenance : ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ y i, HonestCut r y i →
    let c := confirmedReadAtCut r y i
    let L := Reads.atCut r y i
    (∃ B ∈ L.node.fg.tree, B.root = c.root) ∧
      (Anchored r i c ∨ RunExtends r c ⟨L.node.fg.F.root,.pending⟩)
  SourceProvenance : ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ y i p Φ B,
    r.2.point.HonestAt y (evtTime r i) → ReportEntry r y i p Φ B →
    ∃ R ∈ Φ.tree, eraseBlock R = B ∧ (R.root = ep.genesisRoot ∨ Φ.Anc R Φ.F ∨
      ∃ j q x, Earlier j q i p ∧ r.2.point.HonestAt y (evtTime r j) ∧ ConfirmedEvent r y j q x ∧
        RunExtends r ⟨R.root,.pending⟩ x)
  ProposalCoverage : ∀ (r : (epbsSystem ep V).Run), RunSleepy r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ i B, Proposed ep r i B →
    let t := evtTime r i
    ReadyRead ep r (r.2.key B.proposer) t → r.2.point.HonestAt (r.2.key B.proposer) (t + r.1.ΔAC) →
    ∀ y u, t + 6*r.1.ΔAC ≤ u →
    ReadyRead ep r y u → RunExtends r ⟨B.root,.pending⟩ (confirmedRead r y u)

variable {ep V}

/-- **`SleepyLayer1` from its remaining fields**: a sleepy run starts at genesis
(`RunSleepy.fromGenesis`). -/
theorem sleepyLayer1_of_rest (h : SleepyLayer1Rest ep V) :
    AnyRule.SleepyLayer1 ep V where
  frames := h.frames
  EventSafety := by
    intro r hrun hsvc _ i x y _ hx hy
    have from_genesis {z : Node} (hz : EventWithin r i z) : EventFrom r (.genesis ep) i z :=
      have ⟨_, _, _, hj, hh, hz⟩ := hz
      .of_past hrun.clean.1 hj hh hz (Start.past_iff.mpr (.inl rfl))
    have ⟨v, j, p, _, hh, e, he, _⟩ := hx
    exact hrun.fromGenesis.compatible hsvc (y := v) (k := j + 1) ⟨by
      by_contra! h
      simp [eventLog, List.getElem?_eq_none (Nat.le_of_lt_succ h)] at he, hh⟩
      (from_genesis hx) (from_genesis hy)
  OutputProvenance := h.OutputProvenance
  Extension := fun _ hrun hsvc _ y i j hij hi =>
    read_extension_of_sleepy hrun.fromGenesis hsvc y i j hij (.genesis hrun.clean.1 hi)
  SourceProvenance := h.SourceProvenance
  ProposalCoverage := h.ProposalCoverage

end Consensus.EpbsGoldilocks

end
