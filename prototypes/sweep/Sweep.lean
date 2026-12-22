module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeldHeight
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # The premise sweep: new statements, and the old ones from them

`Sweep.X` is the new text of `X`. The theorems at the end derive each old statement from the new one
under `StockFacts`, the facts that the stock rule gives. -/

namespace Consensus.EpbsGoldilocks.Sweep
open Goldilocks FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-! ## New text -/

/-- `Healthy` with the facts about the quorum rule in place of the bound on the number of faulty
validators, in the order of `Healthy`. -/
def HealthyFor (r : (epbsSystem ep V).Run) (g : Time) : Prop :=
  let S := epbsSystem ep V
  let K := epbsContract ep
  let X := (epbsProgress ep V).toExternal
  (S.log r).PSync (S.pt r) g ∧
    ((∀ hn, QuorumFacts (runTrace r.2 hn) (honestAt r.2) r.2.horizon) ∧
      ∀ v t, max g 0 ≤ t → t ≤ r.2.horizon → r.2.point.HonestAt v t → r.1.awake v t = true) ∧
    r.1.ΔFG ≤ (K.params.fgDelay : Time) * r.1.ΔAC ∧
    (S.pt r).CommitteeHealthyOn (X.selected (S.pt r).env (X.ext r)) K.params.βK (max g 0)
      r.2.horizon

/-- The faulty validators are never a quorum for a block when an honest node first accepts it. -/
def FaultyShort (r : (epbsSystem ep V).Run) : Prop :=
  ∀ hn, FaultyFail (runTrace r.2 hn) (honestAt r.2) r.2.horizon

def HealthyRun (r : (epbsSystem ep V).Run) (g : Time) := CleanRun r ∧ HealthyFor r g

def SleepyRun (r : (epbsSystem ep V).Run) := CleanRun r ∧ FaultyShort r ∧
  (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r

/-- `DrainedAt` for the proofs: the height `h` is a parameter with the facts of `ResetBound`, and
the healthy premise counts no validators. -/
def DrainedFrom (r : (epbsSystem ep V).Run) (g : Time) (h : Nat) (a : Time) (u : Nat) (z : Time) :
    Prop :=
  ep.fgSlots ≤ ep.timeout ∧ g ≤ 4*r.1.ΔAC*u - r.1.ΔAC ∧ HealthyFor r g ∧
  ResetPremisesAt r g h a z ∧ drainTime ep r a ≤ u ∧ z ≤ r.2.horizon ∧
  ResetBound r g h r.2.horizon

/-- Nonfinal preparation at every height with the facts of `ResetBound`: choose one reset and one
honest opening before heal. -/
def ResetHealBudgetSupply (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) g cap (X : ℕ+), (cap = .available ∨ cap = .stable) →
  3*ep.fgSlots ≤ ep.timeout → HealthyRun r g →
  ∀ h, ResetBound r g h r.2.horizon →
  let S := epbsSystem ep V
  let K := epbsContract ep
  let heal := S.heal K cap X g r
  S.prog (epbsProgress ep V) K cap X (S.ready K g r) heal r → heal ≤ r.2.horizon →
  ∃ a, IsResetAt r g h a ∧ a ≤ S.ready K g r + (resetCoeff ep X : Time)*r.1.ΔAC ∧
    (∃ k < r.2.events.length, resetCut r g < evtTime r k ∧ evtTime r k ≤ heal) ∧
    (∀ u z, drainTime ep r a ≤ u → slotStart r u ≤ z → z ≤ r.2.horizon →
      DrainedFrom r g h a u z) ∧
    slotStart r (drainTime ep r a) + 6*r.1.ΔAC + 1 ≤ heal ∧
    ∃ i B, HonestProposal r i B ∧ drainTime ep r a ≤ B.slot ∧
      max g 0 + 4*r.1.ΔAC ≤ slotStart r B.slot ∧ slotStart r B.slot + 6*r.1.ΔAC ≤ r.2.horizon ∧
      slotStart r B.slot + 6*r.1.ΔAC + 2 ≤ heal

structure ACHealing (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop where
  report_in_frame : ∀ (r : (epbsSystem ep V).Run), (epbsSystem ep V).Valid r → ∀ y i,
    r.2.point.HonestAt y (evtTime r i) → ReportInFrame r y i
  proposal_height : ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ lo hi M top J,
    FrameWindow r lo hi M top J → ∀ i B, Proposed ep r i B →
    lo ≤ evtTime r i → evtTime r i ≤ hi →
    let y := r.2.key B.proposer
    r.2.point.HonestAt y (evtTime r i) →
    (∀ hn, CertsAgree (runTrace r.2 hn) (honestAt r.2) (evtTime r i)) →
    ∃ p e o, (eventLog r y i)[p]? = some e ∧
      e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) ∧
      let pre := fgBeforeCall r y i p
      let post := fgBeforeCall r y i (p+1)
      pre.hmax - 1 ≤ (post.σ B.root).h ∧ pre.hj < (post.σ B.root).h
  report_follow : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
    CatchRun r g (2*r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
    FrameWindow r (slotStart r s₀) (slotStart r N + 2*r.1.ΔAC) M top J →
    max g 0 + 4*r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2*r.1.ΔAC ≤ b →
    ∀ i B, HonestProposal r i B → s₀ + 2*ep.k ≤ B.slot → B.slot + 1 ≤ N →
    ∀ y, r.2.point.HonestAt y (slotStart r (B.slot+1) + 2*r.1.ΔAC) →
    ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
      evtTime r j ≤ slotStart r (B.slot+1) + 2*r.1.ΔAC ∧ Goldilocks.Anc (HonestBlocks r) B R ∧
      ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
      ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
        e.acPre ℓ.frame (evtTime r k)).2 = some (d,h) →
      slotStart r (B.slot+3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
      ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
        Goldilocks.Anc (HonestBlocks r) R D
  reset : ResetHealBudgetSupply ep V
  heal_after_reset : ∀ (r : (epbsSystem ep V).Run) g h a u z,
    CleanRun r → DrainedFrom r g h a u z → HealedFrom r u z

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
  /-- In a post-heal four-anchor window, the proposal of the first slot reaches every
  ready finalized read one delay after the fourth slot or later. To exercise this
  field, use four selected ready proposers and a ready reader at that deadline. -/
  finalized : ∀ (r : (epbsSystem ep V).Run) g (X : ℕ+), 3*ep.fgSlots ≤ ep.timeout →
    HealthyRun r g →
    let S := epbsSystem ep V
    let K := epbsContract ep
    S.prog (epbsProgress ep V) K .final X (S.ready K g r) r.2.horizon r →
    ∀ s, 0 < s → S.heal K .final X g r < slotStart r s →
    (∀ j ∈ [0, ep.fgSlots, 2*ep.fgSlots, 3*ep.fgSlots],
      Blocks.HonestReadyIn r.2.point r.2.key (fun u => r.2.sel (.proposer u))
        (s+j) (S.cDur K r) (slotStart r (s+j)) r.1.ΔAC) →
    ∀ T, slotStart r (s+3*ep.fgSlots) + r.1.ΔAC ≤ T → T ≤ r.2.horizon →
    ∃ i B, Proposed ep r i B ∧ B.slot = s ∧ B.root ≠ ep.genesisRoot ∧
      ReadyRead ep r (r.2.key B.proposer) (slotStart r s) ∧
      ∀ y, ReadyRead ep r y T → ∃ status, OnChain ep r .finalized y T (eraseBlock B) status

structure OutageReadPoint (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop where
  protection : ∀ (r : (epbsSystem ep V).Run) T b₀ b₁,
    CleanRun r → FaultyShort r →
    OutagePolicy r T b₀ b₁ → ACServiceBefore r b₀ → PostStopService r b₁ →
    ∀ x, ReadyRead ep r x T → ∀ t, b₁ + 9*r.1.ΔAC ≤ t →
    ∀ y, ReadyRead ep r y t → RunExtends r (confirmedRead r x T) (confirmedRead r y t)

variable (ep) in
def AdmissionService : Prop := ∀ (r : (epbsSystem ep V).Run) gst s,
  let S := epbsSystem ep V
  let t : Time := 4 * r.1.ΔAC * (s + 1 : Nat)
  S.Valid r → ¬ S.Excuse r → HealthyFor r gst →
  gst ≤ 4 * r.1.ΔAC * s → ∀ i B, Proposed ep r i B → B.slot = s + 1 →
  let p := r.2.key B.proposer
  ReadyRead ep r p t → ∀ q ∈ Reads.talliesAt r p i, q.kind = .proposer → q.time = t →
    AdmissionSync ep r s State.heads q.heads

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

/-- Only `SleepyRun` changes in the fields. -/
structure SleepyLayer1 (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop where
  frames : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → AnchoredFrames r
  EventSafety : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ i x y, i ≤ r.2.events.length →
    EventWithin r i x → EventWithin r i y → CompatibleNodes r x y
  OutputProvenance : ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ y i, HonestCut r y i →
    let c := confirmedReadAtCut r y i
    let L := Reads.atCut r y i
    (∃ B ∈ L.node.fg.tree, B.root = c.root) ∧
      (Anchored r i c ∨ RunExtends r c ⟨L.node.fg.F.root,.pending⟩)
  Extension : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ y i j, i ≤ j → ReadyCut r y i → ReadyCut r y j →
    RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j)
  SourceProvenance : ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ y i p Φ B,
    r.2.point.HonestAt y (evtTime r i) → ReportEntry r y i p Φ B →
    ∃ R ∈ Φ.tree, eraseBlock R = B ∧ (R.root = ep.genesisRoot ∨ Φ.Anc R Φ.F ∨
      ∃ j q x, Earlier j q i p ∧ r.2.point.HonestAt y (evtTime r j) ∧ ConfirmedEvent r y j q x ∧
        RunExtends r ⟨R.root,.pending⟩ x)
  ProposalCoverage : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ i B, Proposed ep r i B →
    let t := evtTime r i
    ReadyRead ep r (r.2.key B.proposer) t → r.2.point.HonestAt (r.2.key B.proposer) (t + r.1.ΔAC) →
    ∀ y u, t + 6*r.1.ΔAC ≤ u →
    ReadyRead ep r y u → RunExtends r ⟨B.root,.pending⟩ (confirmedRead r y u)

/-! ## The old statements from the new ones, under the stock rule -/

/-- **What the stock rule gives.** Lane 0 proves these four; here they are assumed. -/
structure StockFacts (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop where
  healthy : ∀ (r : (epbsSystem ep V).Run) g, CleanRun r →
    (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r →
    ∀ hn, QuorumFacts (runTrace r.2 hn) (honestAt r.2) r.2.horizon
  sleepy : ∀ (r : (epbsSystem ep V).Run), CleanRun r →
    (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r → FaultyShort r
  outage : ∀ (r : (epbsSystem ep V).Run) T b₀ b₁, CleanRun r → OutagePolicy r T b₀ b₁ →
    FaultyShort r
  agree : ∀ (r : (epbsSystem ep V).Run) y i, CleanRun r → i < r.2.events.length →
    (r.2.point.faultyAt (evtTime r i)).card <
      2*(Family.params (Reads.atCut r y i)).toParams.fg.q - Fintype.card V →
    ∀ hn, CertsAgree (runTrace r.2 hn) (honestAt r.2) (evtTime r i)

section Old
variable (F : StockFacts ep V) {r : (epbsSystem ep V).Run} {g : Time}
include F

theorem healthyFor_of_healthy (hc : CleanRun r)
    (h : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r) :
    HealthyFor r g :=
  ⟨h.1, ⟨F.healthy r g hc h, h.2.1.2⟩, h.2.2.1, h.2.2.2⟩

theorem healthyRun_of_old (h : EpbsGoldilocks.HealthyRun r g) : HealthyRun r g :=
  ⟨h.1, healthyFor_of_healthy F h.1 h.2.2⟩

theorem sleepyRun_of_old (h : EpbsGoldilocks.SleepyRun r) : SleepyRun r :=
  ⟨h.1, F.sleepy r h.1 h.2.2, h.2.2⟩

/-- The trusted `DrainedAt` gives the new premise at the trusted height. -/
theorem drainedFrom_of_drainedAt (hc : CleanRun r) {a z : Time} {u : Nat}
    (h : DrainedAt ep r g a u z) : DrainedFrom r g (resetHeight r g) a u z := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨p, b⟩ := resetPremisesAt_of_upTo hc.1 h3.2.1.1 h6 h4
  exact ⟨h1, h2, healthyFor_of_healthy F hc h3, p, h5, h6, b⟩

omit F in
theorem resetCut_le_heal (hT : 3*ep.fgSlots ≤ ep.timeout) (X : ℕ+) (cap : Capability) :
    resetCut r g ≤ (epbsSystem ep V).heal (epbsContract ep) cap X g r := by
  have h := resetCoeff_fits ep X cap hT
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := mul_pos (by decide) hΔ
  have hd : (max g 0) / (4 * r.1.ΔAC) * (4 * r.1.ΔAC) ≤ max g 0 :=
    Int.ediv_mul_le _ h4.ne'
  have h0 : 0 ≤ (max g 0) / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right _ _) h4.le
  have hc : (12 : Time) ≤ ((epbsContract ep).params.heal cap X : Time) := by
    exact_mod_cast (by omega : 12 ≤ (epbsContract ep).params.heal cap X)
  have hm := mul_le_mul_of_nonneg_right hc hΔ.le
  change 4 * r.1.ΔAC * (((max g 0) / (4 * r.1.ΔAC)).toNat + 3 : Nat) ≤
    max g 0 + ((epbsContract ep).params.heal cap X : Time) * r.1.ΔAC
  push_cast
  rw [Int.toNat_of_nonneg h0]
  linarith

theorem resetHealBudgetSupply_old (N : ResetHealBudgetSupply ep V) :
    EpbsGoldilocks.ResetHealBudgetSupply ep V := by
  intro r g cap X hcap hT hh S K heal hp hz
  have hcut : resetCut r g ≤ r.2.horizon := (resetCut_le_heal hT X cap).trans hz
  obtain ⟨a, h1, h2, h3, h4, h5⟩ := N r g cap X hcap hT (healthyRun_of_old F hh) _
    (resetBound_resetHeight hh.1.1 hh.2.2.2.1.1 hcut) hp hz
  refine ⟨a, isReset_iff.2 h1, h2, h3, fun u z hu hs hzz => ?_, h5⟩
  obtain ⟨d1, d2, -, d4, d5, d6, -⟩ := h4 u z hu hs hzz
  exact ⟨d1, d2, hh.2.2, resetPremisesUpTo_iff.2 d4, d5, d6⟩

theorem acHealing_old (N : ACHealing ep V) : EpbsGoldilocks.ACHealing ep V where
  report_in_frame := N.report_in_frame
  proposal_height r hc lo hi M top J hw i B hB h1 h2 := fun hy hf =>
    N.proposal_height r hc lo hi M top J hw i B hB h1 h2 hy
      (F.agree r _ i hc (List.getElem?_eq_some_iff.mp hB.1).1 hf)
  report_follow r g b hh := N.report_follow r g b (healthyRun_of_old F hh)
  reset := resetHealBudgetSupply_old F N.reset
  heal_after_reset r g a u z hc _ hd :=
    N.heal_after_reset r g _ a u z hc (drainedFrom_of_drainedAt F hc hd)

theorem healthyReadPoint_old (N : HealthyReadPoint ep V) :
    EpbsGoldilocks.HealthyReadPoint ep V where
  healed r g a i B z hc _ hB hd := N.healed r g _ a i B z hc hB (drainedFrom_of_drainedAt F hc hd)
  proposal r g a i B z hc _ hB hr hd :=
    N.proposal r g _ a i B z hc hB hr (drainedFrom_of_drainedAt F hc hd)
  finalized r g X hT hh := N.finalized r g X hT (healthyRun_of_old F hh)

theorem outageReadPoint_old (N : OutageReadPoint ep V) : EpbsGoldilocks.OutageReadPoint ep V where
  protection r _ T b₀ b₁ hv hx _ ho :=
    N.protection r T b₀ b₁ ⟨hv, hx⟩ (F.outage r _ _ _ ⟨hv, hx⟩ ho) ho

theorem regimeService_old (N : RegimeService ep V) : EpbsGoldilocks.RegimeService ep V where
  healthy r g hv hx _ hh := N.healthy r g hv hx (healthyFor_of_healthy F ⟨hv, hx⟩ hh)
  sleepy r hv hx _ := N.sleepy r hv hx
  outage r T b₀ b₁ hv hx _ := N.outage r T b₀ b₁ hv hx
  admission r gst s hv hx hh := N.admission r gst s hv hx (healthyFor_of_healthy F ⟨hv, hx⟩ hh)

theorem sleepyLayer1_old (N : SleepyLayer1 ep V) : EpbsGoldilocks.SleepyLayer1 ep V where
  frames r h := N.frames r (sleepyRun_of_old F h)
  EventSafety r h := N.EventSafety r (sleepyRun_of_old F h)
  OutputProvenance := N.OutputProvenance
  Extension r h := N.Extension r (sleepyRun_of_old F h)
  SourceProvenance := N.SourceProvenance
  ProposalCoverage r h := N.ProposalCoverage r (sleepyRun_of_old F h)

end Old
end Consensus.EpbsGoldilocks.Sweep
end
