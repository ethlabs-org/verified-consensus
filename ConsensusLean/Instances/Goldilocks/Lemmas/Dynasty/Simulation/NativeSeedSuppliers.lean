module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.FGProjection
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.BoundedHighVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Compatibility
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Execution
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteHeads
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SelectedEventLaws
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SelectedResetRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalLaterReport
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighSignSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.RoundPlacement
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

/-- A mature seed-to-child slot gap pays the actual native parent's entry age.
Only the equal-height case needs maturity; neither row placement nor a quorum
budget is needed for this supplier. -/
theorem native_seed_parent_maturity
    {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (dynastyFamily S epochOf) E)
    (hn : 1 ≤ Fintype.card V)
    {p : Fin (Fintype.card V)} {k u x : Nat}
    {B Pr X : Blk (S.params (Model.pubOf E) hn)}
    (hB : B ∈ ((projectedTrace S epochOf rho hn).state p k).fg.tree)
    (hBP : ((projectedTrace S epochOf rho hn).state p k).fg.Anc B Pr)
    (hBs : B.slot = u) (hXs : X.slot = x) (hgap : u + S.δt ≤ x)
    (heq : (((projectedTrace S epochOf rho hn).state p k).fg.σ Pr.root).h =
      (((projectedTrace S epochOf rho hn).state p k).fg.σ B.root).h) :
    (((projectedTrace S epochOf rho hn).state p k).fg.σ Pr.root).ThSlot +
      (S.params (Model.pubOf E) hn).toParams.fg.δt ≤ X.slot := by
  rw [projectedTrace_state, Simulation.project_eq] at hB hBP heq ⊢
  have hage := ancestor_entry_age
    (Simulation.nativeTrace_store_reachable S epochOf rho hn p k) hB hBP heq.symm
  rw [hBs] at hage
  change _ + S.δt ≤ X.slot
  rw [hXs]
  exact (Nat.add_le_add_right hage S.δt).trans hgap

namespace FinalProgress
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- The final query supplies cutoff-scoped wakefulness and the origin-window
network service. Committee data are charged only through the requested cutoff. -/
theorem final_high_origin_votes_before (Q : HealthyQueryAt S A V cfg cap)
    {hi : Time} (hdl : hi ≤ Q.deadline)
    {c : Nat} (hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst)
    (hzb : Healing.cutZ Q.params.toParams Q.gst ≤ hi)
    (hsnap : Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst))
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst hi) :
    ∀ k, Q.trace.time k ≤ hi → ∀ x i j B,
      Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x i j B →
      Q.trace.time i ≤ hi → ∀ y ell e,
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time k) →
      AC.CastAt Q.trace.projAC y k ell e → j < e.msg.slot →
      AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg B := by
  let policy := cfg.epochOf
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨hK, hcf⟩ := final_committee_faults Q
  obtain ⟨hb, _, _, hawake, _⟩ := final_native_regime Q hdl
  exact native_high_origin_votes_before S cfg.epochOf Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget.1 Q.observationBudget Q.gst hi hb
    _ _ _ _ _ _ hr.toLocalRun
    (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
    (Simulation.projectedTrace_selectedEventLaws S policy Q.run.2 Q.hn Q.valid _ _ _)
    (Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn Q.valid _ _ _)
    (NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2) (1 / 2) hac hK
    (fun t d ht hthi hd hdhi hne => hcf t d ht
      (hthi.trans (hdl.trans Q.deadline_bounded)) hd
      (hdhi.trans (hdl.trans Q.deadline_bounded)) hne)
    le_rfl (S.committeeSize_pos _ Q.hn) hawake
    c hz0 hzb hsnap hq (final_syncACAt Q le_rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem native_entry_justification
    {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (dynastyFamily S epochOf) E)
    (hn : 1 ≤ Fintype.card V) (y : Fin (Fintype.card V)) (i : Nat)
    {T W : Blk (S.params (Model.pubOf E) hn)}
    (ha : ((Simulation.nativeTrace S epochOf rho hn).state y i).fg.toStore.Anc T W)
    (hh : (((Simulation.nativeTrace S epochOf rho hn).state y i).fg.σ W.root).h =
      (((Simulation.nativeTrace S epochOf rho hn).state y i).fg.σ T.root).h) :
    (((Simulation.nativeTrace S epochOf rho hn).state y i).fg.σ W.root).J =
      (((Simulation.nativeTrace S epochOf rho hn).state y i).fg.σ T.root).J ∧
    (((Simulation.nativeTrace S epochOf rho hn).state y i).fg.σ W.root).hj =
      (((Simulation.nativeTrace S epochOf rho hn).state y i).fg.σ T.root).hj ∧
    ∀ pair ∈ (((Simulation.nativeTrace S epochOf rho hn).state y i).fg.σ W.root).pending,
      pair ∈ (((Simulation.nativeTrace S epochOf rho hn).state y i).fg.σ T.root).pending := by
  have hr := Simulation.nativeTrace_store_reachable S epochOf rho hn y i
  induction ha with
  | refl => exact ⟨rfl, rfl, fun _ hp => hp⟩
  | tail hAY edge ih =>
    have ht := store_execution_step hr edge.1 edge.2.1 edge.2.2
    simp only [store_execution_stateAt, store_execution_embed] at ht
    have lower := store_ancestry_height hr hAY
    have step {gp : FGParams} {s t : ChainState gp.n gp.registry.App}
        {b : FGBlock gp.n} (ht : stateTransition gp s b = some t)
        (hh : t.h = s.h) : t.J = s.J ∧ t.hj = s.hj ∧
          ∀ pair ∈ t.pending, pair ∈ s.pending := by
      obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
      have hm := countingState_fields s b
      have hj : (countingState s b).J = s.J := by
        obtain ⟨f, p, q, he⟩ := FG.ChainState.foldl_processAtt_eq
          { s.toChainState with s := b.slot } b.atts
        simp only [countingState, he]
      obtain ⟨F, hF, hf, _⟩ := finalizedCountingState_eq s.cfg (countingState s b)
      rcases heightEvents_cases gp.toFGParams s.cfg (countingState s b) with
        ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩
      · simp only [he, FG.ChainState.advance, hf] at hh
        omega
      · simp only [he, FG.ChainState.advance, hf] at hh
        omega
      · simp only [he, hf]
        refine ⟨hj, hm.2.2.1, ?_⟩
        intro pair hp
        exact hm.2.2.2.2 ▸ (List.mem_filter.mp hp).1
    have heights := stateTransition_height _ ht
    simp only [Store.chainState] at heights
    have hs := step ht (by simp only [Store.chainState]; omega)
    simp only [Store.chainState] at hs
    have prior := ih (by omega)
    exact ⟨hs.1.trans prior.1, hs.2.1.trans prior.2.1,
      fun pair hp => prior.2.2 pair (hs.2.2 pair hp)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Report rows are selected using the actual parent's installed quorum, not
the stock numeric threshold. Row production, exact signing fields and causal
delivery are independent suppliers, each preserving the same attestation; row
production is asked only for the acquired reports, those in `Rep`. -/
theorem final_anchor_rows_of_reporters (Q : HealthyQueryAt S A V cfg cap)
    (Rep : Fin (Fintype.card V) → Nat → Blk Q.params → Prop)
    {p : Fin (Fintype.card V)} {kX : Nat} {Pr : Blk Q.params} {c d : Time}
    (hbudget : selectedBudget Q.run.2
      ((FGExecution.dynasty { Q.params.toParams.fg with
        registry := canonicalRegistry (Fintype.card V) cfg.epochOf }).index
        (((Simulation.nativeTrace S cfg.epochOf
          Q.run.2 Q.hn).state p (kX + 1)).fg.chainState Pr.root)) d)
    (hrep : ∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      ∃ r C, Generic.ReportAt Q.trace z r C ∧ Q.trace.time r ≤ c ∧ Rep z r C)
    (hrow : ∀ z r C, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      Generic.ReportAt Q.trace z r C → Q.trace.time r ≤ c → Rep z r C →
      ∃ j a, Q.trace.SignAt z j a ∧ Q.trace.time j ≤ c ∧ a.val = z ∧
        a.h = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).h ∧
        a.T = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).Th)
    (hfields : ∀ z j a, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      Q.trace.SignAt z j a → Q.trace.time j ≤ c →
      a.h = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).h →
      a.T = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).Th →
      a.timeout = false ∧
        (((Q.trace.state p (kX + 1)).fg.σ Pr.root).previousHeightJustified →
          (((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj,
            ((Q.trace.state p (kX + 1)).fg.σ Pr.root).J) ∈
              ((Q.trace.state p (kX + 1)).fg.σ Pr.root).pending →
          a.fin = some (((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj,
            ((Q.trace.state p (kX + 1)).fg.σ Pr.root).J)))
    (hdeliver : ∀ z j a, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      Q.trace.SignAt z j a → Q.trace.time j ≤ c →
      ∃ i < kX, Q.trace.ProcessAttAt p i a) :
    ∃ ids : Finset (Fin (Fintype.card V)),
      ((QuorumFamily.installed (Fintype.card V)).model
        ((FGExecution.dynasty { Q.params.toParams.fg with
          registry := canonicalRegistry (Fintype.card V) cfg.epochOf }).index
          (((Simulation.nativeTrace S cfg.epochOf
            Q.run.2 Q.hn).state p (kX + 1)).fg.chainState Pr.root))).Q ids ∧
      ∀ v ∈ ids, ∃ a : FG.Att (Fintype.card V), a.val = v ∧
        (∃ i < kX, Q.trace.ProcessAttAt p i a) ∧
        a.h = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).h ∧
        a.T = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).Th ∧ a.timeout = false ∧
        (((Q.trace.state p (kX + 1)).fg.σ Pr.root).previousHeightJustified →
          (((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj,
            ((Q.trace.state p (kX + 1)).fg.σ Pr.root).J) ∈
              ((Q.trace.state p (kX + 1)).fg.σ Pr.root).pending →
          a.fin = some (((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj,
            ((Q.trace.state p (kX + 1)).fg.σ Pr.root).J)) := by
  classical
  refine ⟨Finset.univ.filter (fun z => Q.run.2.key z ∉ Q.run.2.faultyAt d),
    selectedBudget_honest_supply Q.run.2 hbudget, ?_⟩
  intro z hz
  have honest := (Finset.mem_filter.mp hz).2
  obtain ⟨r, C, hr, hrc, hrep'⟩ := hrep z honest
  obtain ⟨j, a, hs, hjc, hav, hah, haT⟩ := hrow z r C honest hr hrc hrep'
  obtain ⟨hat, haf⟩ := hfields z j a honest hs hjc hah haT
  exact ⟨a, hav, hdeliver z j a honest hs hjc, hah, haT, hat, haf⟩

set_option backward.isDefEq.respectTransparency false in
/-- The installed quorum uses each report's actual historical signature, once
the signed rows' fields are known at the parent's actual self-naming entry;
they are transported along equal-height ancestry, including pending
predecessor finality. Report acquisition (the reports in `Rep`), exact target
selection and causal delivery remain separate. -/
theorem final_anchor_rows_of_entry_fields (Q : HealthyQueryAt S A V cfg cap)
    (Rep : Fin (Fintype.card V) → Nat → Blk Q.params → Prop)
    {p : Fin (Fintype.card V)} {kX : Nat} {Pr : Blk Q.params} {c d hi : Time}
    {t : Time} (ht : 0 ≤ t) (hti : t ≤ hi) (hpre : ∀ i < kX + 1, Q.trace.time i ≤ t)
    (hp : Q.run.2.key p ∉ Q.run.2.faultyAt t)
    (hPr : Pr ∈ (Q.trace.state p (kX + 1)).fg.tree)
    (hbudget : selectedBudget Q.run.2
      ((FGExecution.dynasty { Q.params.toParams.fg with
        registry := canonicalRegistry (Fintype.card V) cfg.epochOf }).index
        (((Simulation.nativeTrace S cfg.epochOf
          Q.run.2 Q.hn).state p (kX + 1)).fg.chainState Pr.root)) d)
    (hrep : ∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      ∃ r C, Generic.ReportAt Q.trace z r C ∧ Q.trace.time r ≤ c ∧ Rep z r C)
    (hrow : ∀ z r C, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      Generic.ReportAt Q.trace z r C → Q.trace.time r ≤ c → Rep z r C →
      ∃ j a, Q.trace.SignAt z j a ∧ Q.trace.time j ≤ c ∧ a.val = z ∧
        a.h = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).h ∧
        a.T = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).Th)
    (hentry : ∀ T ∈ (Q.trace.state p (kX + 1)).fg.tree,
      (Q.trace.state p (kX + 1)).fg.Anc T Pr →
      ((Q.trace.state p (kX + 1)).fg.σ T.root).Th = T.root →
      ((Q.trace.state p (kX + 1)).fg.σ T.root).h =
        ((Q.trace.state p (kX + 1)).fg.σ Pr.root).h →
      ∀ z j a, Q.run.2.key z ∉ Q.run.2.faultyAt d →
        Q.trace.SignAt z j a → Q.trace.time j ≤ c →
        a.h = ((Q.trace.state p (kX + 1)).fg.σ T.root).h → a.T = T.root →
        a.timeout = false ∧
          (((Q.trace.state p (kX + 1)).fg.σ T.root).previousHeightJustified →
            (((Q.trace.state p (kX + 1)).fg.σ T.root).hj,
              ((Q.trace.state p (kX + 1)).fg.σ T.root).J) ∈
                ((Q.trace.state p (kX + 1)).fg.σ T.root).pending →
            a.fin = some (((Q.trace.state p (kX + 1)).fg.σ T.root).hj,
              ((Q.trace.state p (kX + 1)).fg.σ T.root).J)))
    (hdeliver : ∀ z j a, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      Q.trace.SignAt z j a → Q.trace.time j ≤ c →
      ∃ i < kX, Q.trace.ProcessAttAt p i a) :
    ∃ ids : Finset (Fin (Fintype.card V)),
      ((QuorumFamily.installed (Fintype.card V)).model
        ((FGExecution.dynasty { Q.params.toParams.fg with
          registry := canonicalRegistry (Fintype.card V) cfg.epochOf }).index
          (((Simulation.nativeTrace S cfg.epochOf
            Q.run.2 Q.hn).state p (kX + 1)).fg.chainState Pr.root))).Q ids ∧
      ∀ v ∈ ids, ∃ a : FG.Att (Fintype.card V), a.val = v ∧
        (∃ i < kX, Q.trace.ProcessAttAt p i a) ∧
        a.h = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).h ∧
        a.T = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).Th ∧ a.timeout = false ∧
        (((Q.trace.state p (kX + 1)).fg.σ Pr.root).previousHeightJustified →
          (((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj,
            ((Q.trace.state p (kX + 1)).fg.σ Pr.root).J) ∈
              ((Q.trace.state p (kX + 1)).fg.σ Pr.root).pending →
          a.fin = some (((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj,
            ((Q.trace.state p (kX + 1)).fg.σ Pr.root).J)) := by
  apply final_anchor_rows_of_reporters Q Rep hbudget hrep hrow ?_ hdeliver
  intro z j a hz hs hjc hah haT
  have hmono := Simulation.projectedTrace_time_mono S
    cfg.epochOf Q.run.2 Q.hn Q.valid
  have G := heldStoreGeometry S cfg.epochOf
    Q.run.2 Q.hn hi Q.valid Q.noCollision
  obtain ⟨⟨T, hT, hTr, hTP, hTh, hTTh⟩, _⟩ :=
    G.entry p (kX + 1) t ht hti hpre hp Pr hPr
  have nativeAnc := hTP
  have nativeHeight := hTh.symm
  rw [projectedTrace_state, Simulation.project_eq] at nativeAnc nativeHeight
  obtain ⟨hJ, hhj, hpending⟩ := native_entry_justification S
    cfg.epochOf Q.run.2 Q.hn p (kX + 1)
    nativeAnc nativeHeight
  have projectedFields :
      ((Q.trace.state p (kX + 1)).fg.σ Pr.root).J =
        ((Q.trace.state p (kX + 1)).fg.σ T.root).J ∧
      ((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj =
        ((Q.trace.state p (kX + 1)).fg.σ T.root).hj ∧
      ∀ pair ∈ ((Q.trace.state p (kX + 1)).fg.σ Pr.root).pending,
        pair ∈ ((Q.trace.state p (kX + 1)).fg.σ T.root).pending := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact ⟨hJ, hhj, hpending⟩
  obtain ⟨hJ, hhj, hpending⟩ := projectedFields
  obtain ⟨hat, haf⟩ := hentry T hT hTP (hTTh.trans hTr.symm) hTh z j a hz hs hjc
    (hah.trans hTh.symm) (haT.trans hTr.symm)
  refine ⟨hat, fun hprev hpend => ?_⟩
  have htprev : ((Q.trace.state p (kX + 1)).fg.σ T.root).previousHeightJustified := by
    obtain ⟨hpos, heq⟩ := hprev
    change 0 < ((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj at hpos
    change ((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj + 1 =
      ((Q.trace.state p (kX + 1)).fg.σ Pr.root).h at heq
    exact ⟨hhj ▸ hpos, by rw [← hTh, hhj] at heq; exact heq⟩
  have htp := hpending _ hpend
  rw [hJ, hhj] at htp
  simpa only [← hJ, ← hhj] using haf htprev htp

set_option backward.isDefEq.respectTransparency false in
/-- The native reset signature supplies an actual earlier high origin; no
origin-existence premise is added to the seed floor. Snapshot and quarantine
remain the chronological preconditions of the shared reset extraction. -/
theorem final_reset_high_origin (Q : HealthyQueryAt S A V cfg cap)
    {a hi : Time} {c : Nat}
    (hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst)
    (hzb : Healing.cutZ Q.params.toParams Q.gst ≤ hi)
    (hsnap : Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst))
    (reset : Healing.Growing.IsReset Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst a)
    (ha : a ≤ hi)
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a) :
    ∃ x r m O, Healing.Growing.HighOrigin Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst x r m O ∧
      Q.trace.time r ≤ a ∧ m ≤ Q.params.slot a := by
  let policy := cfg.epochOf
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  exact Generic.selected_reset_seed_of_geometry
    (heldStoreGeometry S policy Q.run.2 Q.hn hi Q.valid Q.noCollision)
    (Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn _ hi)
    (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
    hr.toLocalRun hac.localRun hac.vstart hz0 hzb hsnap reset ha hq

set_option backward.isDefEq.respectTransparency false in
/-- A writing cut after the warm vote deadline contains an honest committee
member's actual slot vote. This is the native batch producer, charged to the
writing cut's honest set, not a separate existence argument. -/
theorem final_warm_vote_exists (Q : HealthyQueryAt S A V cfg cap)
    {u c : Nat} {hi : Time} (hdl : hi ≤ Q.deadline)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (huc : Q.params.ts u + Q.params.Δ ≤ Q.trace.time c)
    (hchi : Q.trace.time c ≤ hi) :
    ∃ w j e, Q.run.2.key w ∉ Q.run.2.faultyAt (Q.trace.time j) ∧
      AC.VoteAt Q.trace.projAC w j e ∧ e.msg.slot = u ∧
      Q.trace.time j ≤ Q.params.ts u + Q.params.Δ := by
  let policy := cfg.epochOf
  obtain ⟨hb, hnet, hboot, hawake, hf, hcs, hnr, _⟩ := final_native_regime Q hdl
  have h0 := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid c
  have h := hcs _ h0 hchi u (by linarith [Q.params.toParams.hΔ])
    (by linarith [Q.params.toParams.hΔ])
  change 2 * ((voteK S policy Q.run.2).committee u ∩
    {x | Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time c)}ᶜ).ncard <
      Q.params.committeeSize at h
  have hK := voteK_ncard S policy Q.run.2 Q.hn Q.valid u
  change ((voteK S policy Q.run.2).committee u).ncard = Q.params.committeeSize at hK
  obtain ⟨w, hw, hwn⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := (voteK S policy Q.run.2).committee u ∩
      {x | Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time c)}ᶜ)
    (t := (voteK S policy Q.run.2).committee u) (by rw [hK]; omega)
  have honest : Q.run.2.key w ∉ Q.run.2.faultyAt (Q.trace.time c) :=
    fun hf => hwn ⟨hw, fun hn => hn hf⟩
  obtain ⟨j, e, hvote, hes, hjt⟩ := Simulation.projectedTrace_warm_vote_batch
    S policy Q.run.2 Q.hn Q.valid Q.noCollision hnet hb hboot hawake hf hcs hnr
    hm huc hchi w ⟨hw, honest⟩
  refine ⟨w, j, e, ?_, hvote, hes, hjt⟩
  exact fun hf => honest (Q.run.2.faultyAt_mono (hjt.trans huc) hf)

set_option backward.isDefEq.respectTransparency false in
/-- A native unanimous slot lifts an earlier high origin to the actual held
seed. Vote extension is derived from the query's bounded native regime, not
from a warm frame window or an assumed stock reset execution. -/
theorem final_seed_floor_of_unanimous (Q : HealthyQueryAt S A V cfg cap)
    {hi t : Time} {c u r k i : Nat} {O B : Blk Q.params}
    {x y : Fin (Fintype.card V)}
    (hdl : hi ≤ Q.deadline)
    (hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst)
    (hzb : Healing.cutZ Q.params.toParams Q.gst ≤ hi)
    (hsnap : Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst))
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst hi)
    (horigin : Healing.Growing.HighOrigin Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst x r k O)
    (hru : Q.trace.time r < Q.params.ts u)
    (hub : Q.params.ts u + Q.params.Δ ≤ hi)
    (hun : ∀ z j e, Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC z j e → e.msg.slot = u →
      Q.trace.time j ≤ hi → e.msg.head = B.root)
    (hvote : ∃ z j e, Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time j) ∧
      Q.trace.time j ≤ hi ∧ AC.VoteAt Q.trace.projAC z j e ∧ e.msg.slot = u)
    (ht : 0 ≤ t) (htb : t ≤ hi) (hprefix : ∀ j < i, Q.trace.time j ≤ t)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    (hB : B ∈ (Q.trace.state y i).fg.tree) :
    Anc (Q.trace.HonestBlocksAt
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t})) O B ∧
      Healing.Growing.HZ Q.trace
        (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
          ((Q.trace.state y i).fg.σ B.root).h := by
  let policy := cfg.epochOf
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have h0 := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid
  have hΔ := Q.params.toParams.hΔ
  have hrb : Q.trace.time r ≤ hi := hru.le.trans (by linarith)
  apply native_seed_floor_of_unanimous_vote S policy Q.run.2 Q.hn Q.valid Q.noCollision
    Q.gst hi _ _ _ _ _ _ hr.toLocalRun x y r k i u t O B horigin hrb
    ⟨y, i, t, ht, hprefix, hy, hB⟩ ?_ hvote hru ?_ ht htb hprefix hy hB
  · intro z j e hz hv hs
    have hjrun := (hac.upTo (h0 j)).localRun
    have vote := AC.upTo_voteAt.mpr ⟨le_rfl, hv⟩
    have hjt := AC.vote_time_leU hjrun.toU hz vote
    have hslot := (AC.vote_signer_slot hjrun hz vote).2
    rw [← hslot, hs] at hjt
    exact hun z j e hz hv hs (hjt.trans hub)
  · intro j hjb z ell e hz hc hke
    exact final_high_origin_votes_before Q hdl hz0 hzb hsnap hq
      j hjb x r k O horigin hrb z ell e hz hc hke

set_option backward.isDefEq.respectTransparency false in
/-- The reset signature supplies the earlier origin needed by the native
unanimous-slot floor. No existential origin or vote-extension premise escapes
this composition, and no warm frame window is required. -/
theorem final_seed_floor_of_reset (Q : HealthyQueryAt S A V cfg cap)
    {a hi t : Time} {c u i : Nat} {B : Blk Q.params}
    {y : Fin (Fintype.card V)}
    (hdl : hi ≤ Q.deadline)
    (hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst)
    (hzb : Healing.cutZ Q.params.toParams Q.gst ≤ hi)
    (hsnap : Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst))
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst hi)
    (reset : Healing.Growing.IsReset Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hau : a < Q.params.ts u) (hub : Q.params.ts u + Q.params.Δ ≤ hi)
    (hun : ∀ z j e, Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC z j e → e.msg.slot = u →
      Q.trace.time j ≤ hi → e.msg.head = B.root)
    (hvote : ∃ z j e, Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time j) ∧
      Q.trace.time j ≤ hi ∧ AC.VoteAt Q.trace.projAC z j e ∧ e.msg.slot = u)
    (ht : 0 ≤ t) (htb : t ≤ hi) (hprefix : ∀ j < i, Q.trace.time j ≤ t)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    (hB : B ∈ (Q.trace.state y i).fg.tree) :
    Healing.Growing.HZ Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y i).fg.σ B.root).h := by
  have hab : a ≤ hi := hau.le.trans (by linarith [Q.params.toParams.hΔ])
  obtain ⟨x, r, k, O, ho, hra, _⟩ := final_reset_high_origin Q hz0 hzb hsnap reset hab
    (fun D hD => hab.trans (hq D hD))
  exact (final_seed_floor_of_unanimous Q hdl hz0 hzb hsnap hq ho
    (hra.trans_lt hau) hub hun hvote ht htb hprefix hy hB).2

end FinalProgress
end Consensus.Goldilocks.Dynasty
end
