module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Milestones.TimelyLeaders
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.FinalWindow

public section

/-! # The internal statements of ePBS, for any quorum rule

The statements that the regime proofs share. They take the premises of `Lemmas/RegimePremises` in
place of the trusted regimes. At the stock rule the regimes give these premises
(`Lemmas/StockStatements`). -/

namespace Consensus.EpbsGoldilocks
open Goldilocks FGProjection.RunCuts

section Window
open Blocks
variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- The run is **led in time** from its ready point on, for windows of `L` slots that start in every
`X` slots: the honest, ready proposers of each window come in time for votes that need `fgSlots`
slots (`Blocks.LedInTime`). One is in the first slot; one directly before the last slot does not
count; the others may be anywhere in the window. -/
abbrev RunLedInTime (r : (epbsSystem ep V).Run) (L : Nat) (X : ℕ+) (g : Time) : Prop :=
  LedInTime r.2.point r.2.key (fun s => r.2.sel (.proposer s))
    ⟨4 * r.1.ΔAC, Int.mul_pos (by decide) r.1.ΔAC_pos⟩ ep.fgSlots ep.timeout L X 1
    ((epbsSystem ep V).cDur (epbsContract ep) r) ((epbsSystem ep V).ready (epbsContract ep) g r)
    r.2.horizon

/-- **The final windows of a run healthy from `g`.** If the ready honest proposers of a window of
`L` slots come in time, and the window starts after the heal point, then the first one proposes `B`,
and an honest node holds a later honest proposal `D` whose chain finalizes `B`; and `B` is on the
finalized chain of every reader that is ready one delay after the window or later. -/
def AnchorWindow (r : (epbsSystem ep V).Run) (g : Time) (X : ℕ+) (L : Nat) : Prop :=
  ∀ s, 0 < s → (epbsSystem ep V).heal (epbsContract ep) .final X g r < slotStart r s →
    slotStart r (s + L) + r.1.ΔAC ≤ r.2.horizon →
    ProtocolBlocks.TimelyLeaders {j | (j ≤ L ∧ j + 1 ≠ L) ∧
      HonestReadyIn r.2.point r.2.key (fun u => r.2.sel (.proposer u))
        (s + j) ((epbsSystem ep V).cDur (epbsContract ep) r) (slotStart r (s + j)) r.1.ΔAC}
      ep.fgSlots ep.timeout →
    ∃ i B l D, EpbsGoldilocks.HonestProposal r i B ∧ B.slot = s ∧
      EpbsGoldilocks.HonestProposal r l D ∧ s ≤ D.slot ∧ D.slot ≤ s + L ∧
      B.root ≠ ep.genesisRoot ∧ ReadyRead ep r (r.2.key B.proposer) (slotStart r s) ∧
      (∃ u k, EpbsGoldilocks.HonestCut r u k ∧ let st := (Reads.atCut r u k).node.fg
        D ∈ st.tree ∧ st.Anc B D ∧ ProtocolBlocks.FinalizesAt st B D) ∧
      ∀ T, slotStart r (s + L) + r.1.ΔAC ≤ T → T ≤ r.2.horizon →
        ∀ y, ReadyRead ep r y T → ∃ status, OnChain ep r .finalized y T (eraseBlock B) status

theorem anchorWindow_iff {r : (epbsSystem ep V).Run} {g : Time} {X : ℕ+} {L : Nat} :
    AnchorWindow r g X L ↔
    ∀ s, 0 < s → (epbsSystem ep V).heal (epbsContract ep) .final X g r < slotStart r s →
      slotStart r (s + L) + r.1.ΔAC ≤ r.2.horizon →
      ProtocolBlocks.TimelyLeaders {j | (j ≤ L ∧ j + 1 ≠ L) ∧
        HonestReadyIn r.2.point r.2.key (fun u => r.2.sel (.proposer u))
          (s + j) ((epbsSystem ep V).cDur (epbsContract ep) r) (slotStart r (s + j)) r.1.ΔAC}
        ep.fgSlots ep.timeout →
      ∃ i B l D, EpbsGoldilocks.HonestProposal r i B ∧ B.slot = s ∧
        EpbsGoldilocks.HonestProposal r l D ∧ s ≤ D.slot ∧ D.slot ≤ s + L ∧
        B.root ≠ ep.genesisRoot ∧ ReadyRead ep r (r.2.key B.proposer) (slotStart r s) ∧
        (∃ u k, EpbsGoldilocks.HonestCut r u k ∧ let st := (Reads.atCut r u k).node.fg
          D ∈ st.tree ∧ st.Anc B D ∧ ProtocolBlocks.FinalizesAt st B D) ∧
        ∀ T, slotStart r (s + L) + r.1.ΔAC ≤ T → T ≤ r.2.horizon →
          ∀ y, ReadyRead ep r y T → ∃ status, OnChain ep r .finalized y T (eraseBlock B) status :=
  Iff.rfl

end Window

namespace AnyRule

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- Nonfinal preparation at every height with the facts of `ResetBound`: choose one reset and one
honest opening before heal. The service horizon `z` covers both the signature and a real
post-snapshot event. The rise needs progress through heal; a healthy run alone is not sufficient. -/
abbrev ResetHealBudgetSupply (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) g cap (X : ℕ+), (cap = .available ∨ cap = .stable) →
  HealTimeout ep → RunHealthy r g →
  ∀ h, ResetBound r g h r.2.horizon →
  let S := epbsSystem ep V
  let K := epbsContract ep
  let heal := S.heal K cap X g r
  S.prog (epbsProgress ep V) K cap X (S.ready K g r) heal r → heal ≤ r.2.horizon →
  ∃ a, ResetWithin r g h a heal ∧ a ≤ S.ready K g r + (resetCoeff ep X : Time)*r.1.ΔAC ∧
    (∃ k < r.2.events.length, resetCut r g < evtTime r k ∧ evtTime r k ≤ heal) ∧
    (∀ u z, drainTime ep r a ≤ u → slotStart r u ≤ z → z ≤ r.2.horizon →
      DrainedFrom r g h a u z) ∧
    slotStart r (drainTime ep r a) + 6*r.1.ΔAC + 1 ≤ heal ∧
    ∃ i B, HonestProposal r i B ∧ drainTime ep r a ≤ B.slot ∧
      max g 0 + 4*r.1.ΔAC ≤ slotStart r B.slot ∧ slotStart r B.slot + 6*r.1.ΔAC ≤ r.2.horizon ∧
      slotStart r B.slot + 6*r.1.ΔAC + 2 ≤ heal

/-- Once there is a drained honest opening, the opening beacon is covered and ready readers agree. A
later proposal's binding may be EMPTY or FULL; no PTC majority is assumed. -/
structure HealthyReadPoint (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop where
  healed : ∀ (r : (epbsSystem ep V).Run) g h a i B z, CleanRun r →
    HonestProposal r i B → DrainedFrom r g h a B.slot z → HealedFrom r B.slot z →
    max g 0 + 4*r.1.ΔAC ≤ evtTime r i → evtTime r i + 6*r.1.ΔAC ≤ z →
    (∀ y w j k, evtTime r i + 6*r.1.ΔAC < r.2.cutTime j → evtTime r i + 6*r.1.ΔAC < r.2.cutTime k →
      r.2.cutTime j ≤ z → r.2.cutTime k ≤ z → ReadyCut r y j → ReadyCut r w k →
      CompatibleNodes r (confirmedReadAtCut r y j) (confirmedReadAtCut r w k)) ∧
    (∀ y j k, j ≤ k → evtTime r i + 6*r.1.ΔAC < r.2.cutTime j → r.2.cutTime k ≤ z →
      ReadyCut r y j → ReadyCut r y k →
      RunExtends r (confirmedReadAtCut r y j) (confirmedReadAtCut r y k)) ∧
    ∀ y t, evtTime r i + 6*r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
      RunExtends r ⟨B.root,.pending⟩ (confirmedRead r y t)
  proposal : ∀ (r : (epbsSystem ep V).Run) g h a i B z, CleanRun r →
    HonestProposal r i B → ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
    DrainedFrom r g h a B.slot z → max g 0 + 6*r.1.ΔAC ≤ evtTime r i →
    ∀ y t, evtTime r i + 6*r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
      RunExtends r ⟨B.root,.pending⟩ (confirmedRead r y t)
  /-- In a post-heal window that is led in time, the proposal of the first slot reaches every
  ready finalized read one delay after the window or later. -/
  finalized : ∀ (r : (epbsSystem ep V).Run) g (X : ℕ+) L, HealTimeout ep → RunHealthy r g →
    RunLedInTime r L X g → AnchorWindow r g X L

/-- At any post-recovery read the source's actual confirmed node, including its status, is an
ancestor. No healthy reset or all-awake suffix is assumed. -/
structure OutageReadPoint (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop where
  protection : ∀ (r : (epbsSystem ep V).Run) T b₀ b₁,
    CleanRun r → FaultyShort r →
    OutagePolicy r T b₀ b₁ → ACServiceBefore r b₀ → PostStopService r b₁ →
    ∀ x, ReadyRead ep r x T → ∀ t, b₁ + 9*r.1.ΔAC ≤ t →
    ∀ y, ReadyRead ep r y t → RunExtends r (confirmedRead r x T) (confirmedRead r y t)

variable (ep) in
/-- In a fully post-GST slot, an honest ready next proposer sees each HEAD admitted by a then-honest
node strictly before the freeze, or two equivocations by its signer. Read the proposer's actual
declaration; it need not have resolved the target or obtained its envelope and sample. PTC counts
come from the pool, not from this declaration. -/
abbrev AdmissionService : Prop := ∀ (r : (epbsSystem ep V).Run) gst s,
  let S := epbsSystem ep V
  let t : Time := 4 * r.1.ΔAC * (s + 1 : Nat)
  S.Valid r → ¬ S.Excuse r → HealthyFor r gst →
  gst ≤ 4 * r.1.ΔAC * s → ∀ i B, Proposed ep r i B → B.slot = s + 1 →
  let p := r.2.key B.proposer
  ReadyRead ep r p t → ∀ q ∈ Reads.talliesAt r p i, q.kind = .proposer → q.time = t →
    AdmissionSync ep r s State.heads q.heads

/-- The network service of each regime. A healthy run has it from GST on. An outage has the pre-stop
deadlines, and the post-stop calls also for a recipient that restarted. -/
structure RegimeService (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop where
  healthy : ∀ (r : (epbsSystem ep V).Run) g, (epbsSystem ep V).Valid r →
    ¬ (epbsSystem ep V).Excuse r → HealthyFor r g → NetService r g r.2.horizon
  sleepy : ∀ (r : (epbsSystem ep V).Run), (epbsSystem ep V).Valid r →
    ¬ (epbsSystem ep V).Excuse r →
    (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r →
    ACServiceBefore r r.2.horizon
  outage : ∀ (r : (epbsSystem ep V).Run) T b₀ b₁, (epbsSystem ep V).Valid r →
    ¬ (epbsSystem ep V).Excuse r →
    (epbsSystem ep V).Outage (epbsProgress ep V).toExternal (epbsContract ep) T b₀ b₁ r →
    ACServiceBefore r b₀ ∧ PostStopService r b₁
  admission : AdmissionService (V := V) ep

/-- Event agreement alone does not give extension by the same reader, so these are separate fields.
Proposal coverage promises the beacon; FULL still needs an envelope and sample. -/
structure SleepyLayer1 (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop where
  frames : ∀ (r : (epbsSystem ep V).Run), RunSleepy r → AnchoredFrames r
  EventSafety : ∀ (r : (epbsSystem ep V).Run), RunSleepy r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ i x y, i ≤ r.2.events.length →
    EventWithin r i x → EventWithin r i y → CompatibleNodes r x y
  OutputProvenance : ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ y i, HonestCut r y i →
    let c := confirmedReadAtCut r y i
    let L := Reads.atCut r y i
    (∃ B ∈ L.node.fg.tree, B.root = c.root) ∧
      (Anchored r i c ∨ RunExtends r c ⟨L.node.fg.F.root,.pending⟩)
  Extension : ∀ (r : (epbsSystem ep V).Run), RunSleepy r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ y i j, i ≤ j → ReadyCut r y i → ReadyCut r y j →
    RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j)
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

end AnyRule

end Consensus.EpbsGoldilocks

end
