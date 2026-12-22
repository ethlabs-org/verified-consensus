module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy

@[expose] public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} (r : (epbsSystem ep V).Run)

def slotStart (s : Nat) : Time := 4 * r.1.ΔAC * s

def HonestProposal (i : Nat) (B : Beacon (Fintype.card V)) := Proposed ep r i B ∧
  r.2.point.HonestAt (r.2.key B.proposer) (slotStart r B.slot + r.1.ΔAC)

/-- Read the pre-call frame's floor, including in an event with multiple AC/FG cuts. -/
def ReportInFrame (y : V) (i : Nat) := ∀ p Φ B, ReportEntry r y i p Φ B →
  ∃ R ∈ Φ.tree, eraseBlock R = B ∧ Φ.Anc Φ.F R

def FrameWindow (lo hi : Time) (M : Nat) (top : Prop) (J : Beacon (Fintype.card V)) :=
  ∀ y i p, p < (eventLog r y i).length → r.2.point.HonestAt y (evtTime r i) →
  lo ≤ evtTime r i → evtTime r i ≤ hi →
  let fg := fgBeforeCall r y i p
  fg.hmax = M ∧ (fg.hmax = fg.hj + 1 ↔ top) ∧ (top → fg.J = J)

def HealthyRun (g : Time) := CleanRun r ∧ (∃ avail, Relayed r avail) ∧
  (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r

def HealedFrom (u : Nat) (z : Time) := ∀ i j B C, HonestProposal r i B → HonestProposal r j C →
  u ≤ B.slot → B.slot < C.slot → slotStart r C.slot + 6*r.1.ΔAC ≤ z →
  Goldilocks.Anc (HonestBlocks r) B C

def resetCoeff (ep : EpbsParams) (X : Nat) := 16*(2*ep.k+X) + 24*(ep.timeout+X) + 40

/-- The sign-gap-zero reserve, in delays, fits the advertised heal coefficient even
at the smallest allowed timeout. This does not claim existence of a reset. -/
theorem resetCoeff_fits (ep : EpbsParams) (X : ℕ+) (cap : Capability)
    (h : 3 * ep.fgSlots ≤ ep.timeout) :
    19 + (resetCoeff ep X + 8 * ep.k + 4 * (X : Nat) + 34) + 3 ≤
      (epbsContract ep).params.heal cap X := by
  change _ ≤ 40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75
  unfold resetCoeff
  have := ep.two_le_fgSlots
  omega

/-- Nonfinal preparation: choose one reset and one honest opening before heal.
The service horizon `z` covers both the signature and a real post-snapshot event.
The stock rise needs progress through heal; Healthy alone is not sufficient. -/
def ResetHealBudgetSupply (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) g cap (X : ℕ+), (cap = .available ∨ cap = .stable) →
  3*ep.fgSlots ≤ ep.timeout → HealthyRun r g →
  let S := epbsSystem ep V
  let K := epbsContract ep
  let heal := S.heal K cap X g r
  S.prog (epbsProgress ep V) K cap X (S.ready K g r) heal r → heal ≤ r.2.horizon →
  ∃ a, IsReset r g a ∧ a ≤ S.ready K g r + (resetCoeff ep X : Time)*r.1.ΔAC ∧
    (∃ k < r.2.events.length, resetCut r g < evtTime r k ∧ evtTime r k ≤ heal) ∧
    (∀ u z, drainTime ep r a ≤ u → slotStart r u ≤ z → z ≤ r.2.horizon → DrainedAt ep r g a u z) ∧
    slotStart r (drainTime ep r a) + 6*r.1.ΔAC + 1 ≤ heal ∧
    ∃ i B, HonestProposal r i B ∧ drainTime ep r a ≤ B.slot ∧
      max g 0 + 4*r.1.ΔAC ≤ slotStart r B.slot ∧ slotStart r B.slot + 6*r.1.ΔAC ≤ r.2.horizon ∧
      slotStart r B.slot + 6*r.1.ΔAC + 2 ≤ heal

/-- Once there is a drained honest opening, the opening beacon is covered and ready
readers agree. A later proposal's binding may be EMPTY or FULL; no PTC majority
is assumed. Witness using an honest opening followed by two distinct ready reads. -/
structure HealthyReadPoint (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop where
  healed : ∀ (r : (epbsSystem ep V).Run) g a i B z, CleanRun r → (∃ avail, Relayed r avail) →
    HonestProposal r i B → DrainedAt ep r g a B.slot z → HealedFrom r B.slot z →
    max g 0 + 4*r.1.ΔAC ≤ evtTime r i → evtTime r i + 6*r.1.ΔAC ≤ z →
    (∀ y w j k, evtTime r i + 6*r.1.ΔAC < r.2.cutTime j → evtTime r i + 6*r.1.ΔAC < r.2.cutTime k →
      r.2.cutTime j ≤ z → r.2.cutTime k ≤ z → ReadyCut r y j → ReadyCut r w k →
      CompatibleNodes r (confirmedReadAtCut r y j) (confirmedReadAtCut r w k)) ∧
    (∀ y j k, j ≤ k → evtTime r i + 6*r.1.ΔAC < r.2.cutTime j → r.2.cutTime k ≤ z →
      ReadyCut r y j → ReadyCut r y k →
      RunExtends r (confirmedReadAtCut r y j) (confirmedReadAtCut r y k)) ∧
    ∀ y t, evtTime r i + 6*r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
      RunExtends r ⟨B.root,.pending⟩ (confirmedRead r y t)
  proposal : ∀ (r : (epbsSystem ep V).Run) g a i B z,
    CleanRun r → (∃ avail, Relayed r avail) →
    HonestProposal r i B → ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
    DrainedAt ep r g a B.slot z → max g 0 + 6*r.1.ΔAC ≤ evtTime r i →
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

end Consensus.EpbsGoldilocks

end
