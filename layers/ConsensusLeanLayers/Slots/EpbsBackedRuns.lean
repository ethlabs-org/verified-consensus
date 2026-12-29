module
public import ConsensusLeanLayers.Check.Backed
public import ConsensusLeanLayers.Slots.EpbsGoodObligations
public import ConsensusLeanLayers.Slots.EpbsQuorum
import ConsensusLeanLayers.Slots.EpbsBacked
import ConsensusLeanLayers.Slots.EpbsHeard
import ConsensusLeanLayers.Slots.EpbsMust
import ConsensusLeanLayers.Slots.EpbsRuns
import ConsensusLeanLayers.Slots.EpbsSigns
import ConsensusLeanLayers.Slots.EpbsTimed
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A run of today's ePBS engine is a run of the paper level, for any quorum rule

* `engineBacked` proves `EngineBacked`, from what enough votes decided (`EpbsBacked`).
* `paperRuns` gives the claims of the level for the run: in the record in which everybody voted for
  what a chain decided (`decided`), it is a run for a fixed set. As in `EpbsHeard`, the others whose
  vote reaches nobody are left out.
* `engineSole` proves `EngineSole`: no two certificates disagree (`Quorate.agree`), so finality
  does not rule itself out (`binds`), and in the record of what is decided nobody offends. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Chain Epbs Framed Finality TodayEpbs FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

variable (r) in
/-- **What the chains of the run record**, with the votes of everybody for what a chain decided. -/
@[expose] noncomputable def decided [Ordered r] : Record V (Spot r) := (record r).byAll justified (counts r)

section Run
variable [Ordered r] {c W η : Time}

/-- **The run is one of the level**, for the rule of its chains. -/
theorem backedRuns (hc : Faithful r) (ho : (honest r).Nonempty) (hF : NoneAlone r) (c : Time) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) :
    TodayEpbsQuick.BackedRuns ep.k ep.c (committee r c W η) slot Slots.Name.root (run r c W η) (mail r) (record r) justified (knows r) (counts r) (quick r) where
  ranks _ _ h := Slots.Name.ext h
  chain := follows hc ho hW hη (fun _ _ _ _ _ _ _ hu C => start_voter hc c W η hu C) (fun _ _ hu => start_proposer hc c W η hu)
  placed := placed c W η hc ho
  keeps _ _ h5 _ hu _ hd := (seen_keeps c W η hc.exec (h5.trans (by omega)) hu hd).2
  finality := rules hc
  needs := counts_empty
  tied := { tied_by c W η hc ho (fun _ _ _ e => justifies hc e) (fun _ _ _ _ _ _ _ hu => hu.elim) with backed := backed hc hF ho }
  quick := quick_rule hc ho hW hη fun _ _ hu _ _ hr h3 hS hw => quick_must hc c W η hu hr h3 hS hw
  timed :=
    { moments := fun v s d _ => quick_moments hc c W η v s d
      first := fun _ _ _ _ _ _ _ _ hu => hu.elim
      finalizes := fun _ _ _ _ _ _ _ hu => hu.elim
      voted := voted hc hF ho
      finalized := fun v t b hb p hp =>
        let ⟨t', h1, t'', h2, h3⟩ := finalized_locked hc hF ho hW hη v t b hb p hp
        ⟨t', h1, t'', h2.imp_right fun ⟨e, s, h4, h5⟩ => ⟨e, s, h4, h5.trans (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard (Set.sep_subset _ _) (Set.toFinite _)))⟩, h3⟩ }
  fits := quick_fits hc ho

/-- The votes of the payload committees follow their rules, whatever the quorum rule. -/
private theorem reports_run (hc : Faithful r) (ho : (honest r).Nonempty) (c : Time) (hW : 4 * r.1.ΔAC ≤ W) :
    Reports slot Slots.Name.root (bounds r) (run r c W η) (mail r)
      (TodayEpbsQuick.memberLocks ep.k ep.c (committee r c W η) (bounds r) (level r c W η).ballot (run r c W η) (quick r)) (members r c W η) :=
  ⟨member_up c W η hc, fun s _ hv => member_reports c W η hc ho hv _ (start_member hc c W η (member_up c W η hc s hv).1), payloads_genuine c W η hc hW⟩

/-- **The run of the level for a fixed set**, in which everybody voted for what a chain decided. -/
theorem allRuns (hc : Faithful r) (ho : (honest r).Nonempty) (hF : NoneAlone r) (c : Time) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) :
    TodayEpbsQuick.Runs ep.k ep.c (committee r c W η) slot Slots.Name.root (run r c W η) (mail r) (decided r) justified (knows r) Set.univ (quick r) :=
  (backedRuns hc ho hF c hW hη).toRuns

/-- **The same with only the others whose vote reaches a node.** All claims of the level hold for it. -/
theorem paperRuns (hc : Faithful r) (ho : (honest r).Nonempty) (hF : NoneAlone r) (c : Time) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) :
    TodayEpbsQuick.Runs ep.k ep.c (committee r c W η) slot Slots.Name.root (heardRun r c W η) (mail r) (decided r) justified (knows r) Set.univ (quick r) ∧
      Reports slot Slots.Name.root (bounds r) (heardRun r c W η) (mail r)
        (TodayEpbsQuick.memberLocks ep.k ep.c (committee r c W η) (bounds r) (parts r c W η).ballot (heardRun r c W η) (quick r)) (members r c W η) := by
  have hM := reports_run (η := η) hc ho c hW
  refine ⟨fewer_others (allRuns hc ho hF c hW hη) (fun _ => Set.sep_subset _ _) (fun v s d x X h ho => ⟨ho, X, .inl ⟨v, d, h⟩⟩)
    (fun v s w hw x X h ho => ⟨ho, X, .inr (.inl ⟨v, w, hw, h⟩)⟩) (fun v t b hb e T _ _ hd => ?_), hM.awake, fun s v hv => ?_, hM.genuine⟩
  · have hd : (record r).final b = some (e, T) := hd
    obtain ⟨t', h1, h2⟩ := finalized_locked hc hF ho hW hη v t b hb (e, T) hd
    exact ⟨t', h1, b, ((rules hc).decided (justified := justified) hd).byAll, fun _ _ _ => h2⟩
  · rw [heard_member]
    exact hM.votes s v hv

/-- What enough votes decided, somebody could sign for before, also with these others. -/
theorem heard_tied (hc : Faithful r) (ho : (honest r).Nonempty) (hF : NoneAlone r) (c : Time) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) :
    Backed (record r) justified (knows r) ((quick r).signs (parts r c W η) (heardRun r c W η)) (heardRun r c W η) (counts r) :=
  have h := (backedRuns hc ho hF c hW hη).tied
  { h with
    signed := fun _ _ _ _ _ _ _ hu => hu.elim
    backed := fun v t b hb p hp =>
      let ⟨t', h1, w, h2⟩ := h.backed v t b hb p hp
      ⟨t', h1, w, h2.imp_left (·.imp_left heard_locked)⟩ }

/-- **The run with these others is one of the level**, for the rule of its chains. -/
theorem heardBacked (hc : Faithful r) (ho : (honest r).Nonempty) (hF : NoneAlone r) (c : Time) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) :
    TodayEpbsQuick.BackedRuns ep.k ep.c (committee r c W η) slot Slots.Name.root (heardRun r c W η) (mail r) (record r) justified (knows r) (counts r) (quick r) :=
  have h := backedRuns hc ho hF c hW hη
  have R := (paperRuns hc ho hF c hW hη).1
  { ranks := h.ranks, chain := R.chain.chain, keeps := h.keeps, finality := h.finality, needs := h.needs, quick := R.quick, fits := R.fits
    placed := { h.placed with }
    tied := heard_tied hc ho hF c hW hη
    timed :=
      { moments := fun v s d hd w hw => let ⟨N, hN, e⟩ := R.timed.moments v s d hd w hw; ⟨N, { hN with }, e⟩
        first := fun _ _ _ _ _ _ _ _ hu => hu.elim
        finalizes := fun _ _ _ _ _ _ _ hu => hu.elim
        voted := fun s v hv b hb p hp => let ⟨t', h1, w, h2⟩ := voted hc hF ho s v hv b hb p hp; ⟨t', h1, w, h2.imp_left heard_locked⟩
        finalized := fun v t b hb p hp => let ⟨t', h1, t'', h2, w, h3⟩ := finalized_locked hc hF ho hW hη v t b hb p hp; ⟨t', h1, t'', h2, w, h3.imp_left heard_locked⟩ } }
end Run

variable (r) in
/-- **A run of today's ePBS engine is a run on paper for the rule of its chains.** -/
theorem engineBacked : EngineBacked r := by
  intro c W η hc ho hF hW hη
  have := ordered hc
  exact ⟨this, backedRuns hc ho hF c hW hη, reports_run hc ho c hW, fun s => (committee_card hc.exec c W η s).symm⟩

/-! ## Finality does not rule itself out -/

/-- The certificates in any two stores agree. -/
private theorem agreeing [Ordered r] {till : Time} (hQ : Quorate r till) : ∀ st ∈ (reading r).stores, ∀ st' ∈ (reading r).stores, st.CertsAgreeWith st' := by
  have held : ∀ {y : V} {i : Nat} {t : Time}, i ≤ r.2.events.length → 0 ≤ t → (∀ k < i, evtTime r k ≤ t) → r.2.point.HonestAt y t → HonestCut r y i := fun {y i t} hi h0 h1 h2 =>
    ⟨hi, fun hf => h2 (r.2.point.faultyAt_mono (by cases i with | zero => exact h0 | succ k => exact h1 k (Nat.lt_succ_self k)) hf)⟩
  rintro _ ⟨y, i, t, hi, h0, h1, h2, rfl⟩ _ ⟨y', i', t', hi', h0', h1', h2', rfl⟩
  exact hQ.agree (held hi h0 h1 h2) (held hi' h0' h1' h2')

/-- **Where a block is finalized, no chain decided on another one**, for blocks. -/
theorem names_sole [Ordered r] (hc : Faithful r) {till : Time} (hQ : Quorate r till) : (reading r).record.Sole Reading.justified ((reading r).record.byChain Reading.tested) :=
  Reading.sole (sound hc) (agreeing hQ)

/-- **No two places are justified at one height**, on any chains. -/
theorem agree [Ordered r] (hc : Faithful r) {till : Time} (hQ : Quorate r till) {b b' : Spot r} {h : Nat} {J J' : Spot r} (hb : justified b = some (h, J)) (hb' : justified b' = some (h, J')) : J = J' := by
  obtain ⟨⟨_, K⟩, hK, e⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨⟨_, K'⟩, hK', e'⟩ := Option.map_eq_some_iff.1 hb'
  cases e
  cases e'
  rw [Reading.pairs_sole (sound hc) (agreeing hQ) hK hK']

variable (r) in
/-- **The same for places.** -/
theorem engineSole : EngineSole r := by
  rintro _ hc hQ _ b b' h T T' hT hT'
  obtain ⟨⟨i, X⟩, e1, e2⟩ := Option.map_eq_some_iff.1 hT
  obtain ⟨⟨j, Y⟩, e3, hY⟩ := decided_block hT'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e3
  exact congrArg (Place.mk · .open) (names_sole hc hQ _ _ _ _ _ e1 hY)

section Binds
variable [Ordered r]

/-- So a chain that has passed the height of a finalized block has this block. -/
theorem binds (hc : Faithful r) {till : Time} (hQ : Quorate r till) : (record r).Binds := (rules hc).binds_of (engineSole r _ hc hQ _)

/-- **Nobody offends** in the record of what is decided. -/
theorem decided_few (hc : Faithful r) {till : Time} (hQ : Quorate r till) : 3 * {v | (decided r).Offends v}.ncard < Nat.card V :=
  (engineSole r _ hc hQ _).byAll
end Binds

end Consensus.Layers.Slots.EpbsRun

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineBacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.engineBacked

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineSole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.engineSole
end
