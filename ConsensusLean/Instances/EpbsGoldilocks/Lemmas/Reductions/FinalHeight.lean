module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.AcceptTime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FinalWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ParentQuorum
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition

/-! # Suppliers for the fixed-anchor final height advance

These are proof-side interfaces, not additional correctness premises. The fixed anchor is
always an input, never a proposal reselected by a supplier.
-/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  (r : (epbsSystem ep V).Run)

/-- At an actual zero-gap close, the anchor's pending node remains eligible on a
live fast path and the actual report extends the anchor, or a preceding actual
reset-honest report already advanced its height. An origin HEAD names PENDING,
not an agreement on either same-root status child. Eligibility in `AC.domain`
and the live path are tested with the close's own AC state, not inferred from
equality of beacon roots. -/
def FinalAnchorReportCover (g : Time) (rh : Nat) (a z : Time) : Prop :=
  ∀ i B, RunHealthy r g → HonestProposal r i B → 0 < B.slot → B.root ≠ ep.genesisRoot →
    B ∈ HonestBlocks r → DrainedFrom r g rh a B.slot z →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot →
    (∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
      e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
      v.slot = B.slot → evtTime r k ≤ z → v.target = ⟨B.root, .pending⟩) →
    ∀ y j q e ℓ,
      j < r.2.events.length → evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC →
      evtTime r j ≤ z → r.2.point.HonestAt y (evtTime r j) →
      (eventLog r y j)[q]? = some e → e.origin = .duty .attest → e.cut = .ac ℓ →
      ℓ.call = .toFG →
      (let sp := Family.params (Reads.atCut r y j)
       let Φ := eraseFrame ℓ.frame
       let A := eraseState e.acPre
       let t := evtTime r j
       let p : Node := ⟨B.root, .pending⟩
       AC.domain sp A Φ Φ.tree p ∧
       (∃ l ∈ AC.live sp A Φ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Φ p l.target) ∧
       ∃ E R, ReportEntry r y j q ℓ.frame E ∧ R ∈ ℓ.frame.tree ∧ eraseBlock R = E ∧
         Goldilocks.Anc (HonestBlocks r) B R) ∨
      ∃ x k p Φ E C,
        (k < j ∨ (x = y ∧ Earlier k p j q)) ∧
        r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) ∧
        ReportEntry r x k p Φ E ∧ C ∈ Φ.tree ∧ eraseBlock C = E ∧
        B ∈ (fgBeforeCall r x k p).tree ∧ C ∈ (fgBeforeCall r x k p).tree ∧
        Goldilocks.Anc (HonestBlocks r) B C ∧
        ((fgBeforeCall r x k p).σ B.root).h < ((fgBeforeCall r x k p).σ C.root).h

theorem finalAnchorReportCover_iff (g a z : Time) : FinalAnchorReportCover r g rh a z ↔
  ∀ i B, RunHealthy r g → HonestProposal r i B → 0 < B.slot → B.root ≠ ep.genesisRoot →
    B ∈ HonestBlocks r → DrainedFrom r g rh a B.slot z →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot →
    (∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
      e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
      v.slot = B.slot → evtTime r k ≤ z → v.target = ⟨B.root, .pending⟩) →
    ∀ y j q e ℓ,
      j < r.2.events.length → evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC →
      evtTime r j ≤ z → r.2.point.HonestAt y (evtTime r j) →
      (eventLog r y j)[q]? = some e → e.origin = .duty .attest → e.cut = .ac ℓ →
      ℓ.call = .toFG →
      (let sp := Family.params (Reads.atCut r y j)
       let Φ := eraseFrame ℓ.frame
       let A := eraseState e.acPre
       let t := evtTime r j
       let p : Node := ⟨B.root, .pending⟩
       AC.domain sp A Φ Φ.tree p ∧
       (∃ l ∈ AC.live sp A Φ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Φ p l.target) ∧
       ∃ E R, ReportEntry r y j q ℓ.frame E ∧ R ∈ ℓ.frame.tree ∧ eraseBlock R = E ∧
         Goldilocks.Anc (HonestBlocks r) B R) ∨
      ∃ x k p Φ E C,
        (k < j ∨ (x = y ∧ Earlier k p j q)) ∧
        r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) ∧
        ReportEntry r x k p Φ E ∧ C ∈ Φ.tree ∧ eraseBlock C = E ∧
        B ∈ (fgBeforeCall r x k p).tree ∧ C ∈ (fgBeforeCall r x k p).tree ∧
        Goldilocks.Anc (HonestBlocks r) B C ∧
        ((fgBeforeCall r x k p).σ B.root).h < ((fgBeforeCall r x k p).σ C.root).h := by
  exact Iff.rfl

/-- The post-drain opening seeds the fixed first anchor at the reset height plus
two. The gap allows the opening height to mature under the FG timeout; the
height is read after the anchor's own proposal event. The horizon covers the
anchor's close so healed ancestry applies from the opening to the anchor. -/
def FinalAnchorSeed (g : Time) (rh : Nat) (a z : Time) : Prop :=
  ∀ j Q i B, RunHealthy r g → DrainedFrom r g rh a Q.slot z →
    HonestProposal r j Q → 0 < Q.slot → max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot →
    HonestProposal r i B → Q.slot + ep.timeout ≤ B.slot → slotStart r B.slot + 6 * r.1.ΔAC ≤ z →
    let y := r.2.key B.proposer
    AcceptAt r y i B → rh + 2 ≤ ((Reads.atCut r y (i + 1)).node.fg.σ B.root).h

theorem finalAnchorSeed_iff (g a z : Time) : FinalAnchorSeed r g rh a z ↔
  ∀ j Q i B, RunHealthy r g → DrainedFrom r g rh a Q.slot z →
    HonestProposal r j Q → 0 < Q.slot → max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot →
    HonestProposal r i B → Q.slot + ep.timeout ≤ B.slot → slotStart r B.slot + 6 * r.1.ΔAC ≤ z →
    let y := r.2.key B.proposer
    AcceptAt r y i B → rh + 2 ≤ ((Reads.atCut r y (i + 1)).node.fg.σ B.root).h := by
  exact Iff.rfl

open Blocks in
/-- The heal budget places an actual drained opening a full FG timeout before
the already selected first anchor. The final window itself is not reselected. -/
theorem final_opening_before_anchor (reset : AnyRule.ResetHealBudgetSupply ep V) {X : ℕ+}
    {g z : Time} {s L : Nat}
    (htimeout : HealTimeout ep) (run : RunHealthy r g)
    (hbd : ResetBound r g rh r.2.horizon)
    (led : RunLedInTime r L X g)
    (hs : (epbsSystem ep V).heal (epbsContract ep) .final X g r < slotStart r s)
    (hlast : slotStart r (s + L) + r.1.ΔAC ≤ z) (hz : z ≤ r.2.horizon) :
    ∃ a j Q, HonestProposal r j Q ∧ 0 < Q.slot ∧
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot ∧ Q.slot + ep.timeout ≤ s ∧
      DrainedFrom r g rh a Q.slot z ∧ DrainedFrom r g rh a s z := by
  let Δ := r.1.ΔAC
  let T := 4 * Δ
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hT4 : 0 < T := Int.mul_pos (by decide) hΔ
  have mono {u v : Nat} (h : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) hT4.le
  have hsz : slotStart r s + Δ ≤ z :=
    (add_le_add_left (mono (Nat.le_add_right _ _)) Δ).trans hlast
  let S := epbsSystem ep V
  let K := epbsContract ep
  let ready := S.ready K g r
  let heal := S.heal K .available X g r
  have hs' : heal < slotStart r s := hs
  have hzh : heal ≤ r.2.horizon := by linarith only [hs', hsz, hz, hΔ]
  have hprog := available_of_ledInTime (stop := heal) led (by
    have h : slotStart r (s + L) = slotStart r s + (L : Time) * (4 * r.1.ΔAC) := by
      simp only [slotStart]; push_cast; ring
    have h' := hlast.trans hz
    rw [h] at h'
    linarith only [h', hs', r.1.ΔAC_pos])
  obtain ⟨a, ha, hab, _, hdr, _⟩ :=
    reset r g .available X (Or.inl rfl) htimeout run rh hbd hprog hzh
  have ha0 : 0 ≤ a := resetCut_nonneg.trans ha.cut_lt.le
  have hround : slotStart r (drainTime ep r a) ≤ a + (8 * (ep.k : Time) + 20) * Δ := by
    change T * (((a / T).toNat + 2 * ep.k + 5 : Nat) : Time) ≤ _
    push_cast
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg ha0 hT4.le)]
    nlinarith only [Int.emod_add_mul_ediv a T, Int.emod_nonneg a hT4.ne', show T = 4 * Δ from rfl]
  have hready : ready = max g 0 + 12 * Δ + 1 := rfl
  have hready0 : 0 ≤ ready := by linarith only [hready, le_max_right g 0, hΔ]
  let q := max (max ready 0) (slotStart r (drainTime ep r a) - 1)
  have hbudget : q + ((X : Nat) + ep.timeout : Nat) * T ≤ heal + T := by
    have hcoeff : (resetCoeff ep X : Time) =
        16 * (ep.k : Time) + 16 * ep.timeout + 32 * (X : Nat) + 48 := by
      unfold resetCoeff
      push_cast
      ring
    change a ≤ ready + (resetCoeff ep X : Time) * Δ at hab
    rw [hcoeff] at hab
    have hheal : max g 0 +
        ((24 * ep.k + 20 * ep.timeout + 36 * (X : Nat) + 76 : Nat) : Time) * Δ ≤ heal :=
      add_le_add_right (mul_le_mul_of_nonneg_right
        (Int.ofNat_le.mpr (healCoeff_ge ep X .available)) hΔ.le) _
    change max (max ready 0) (slotStart r (drainTime ep r a) - 1) + _ ≤ _
    rw [max_eq_left hready0, ← max_add_add_right]
    push_cast at hheal ⊢
    refine max_le ?_ ?_
    · have hΔ1 : (1 : Time) ≤ Δ := hΔ
      nlinarith only [hheal, hready, hΔ1, mul_nonneg (Int.natCast_nonneg ep.k) hΔ.le,
        mul_nonneg (Int.natCast_nonneg ep.timeout) hΔ.le,
        mul_nonneg (Int.natCast_nonneg (X : Nat)) hΔ.le, show T = 4 * Δ from rfl]
    · have hX1 : (1 : Time) ≤ (X : Nat) := by exact_mod_cast X.pos
      nlinarith only [hheal, hround, hab, hready, hΔ, show T = 4 * Δ from rfl,
        mul_nonneg (Int.natCast_nonneg ep.timeout) hΔ.le, mul_le_mul_of_nonneg_right hX1 hΔ.le,
        mul_nonneg (Int.natCast_nonneg ep.k) hΔ.le]
  have hfit : q + (X : Time) * T ≤ heal := by
    have hT : (1 : Time) ≤ ep.timeout :=
      Int.ofNat_le.mpr (show (1 : Nat) ≤ ep.timeout by have := htimeout.six; omega)
    push_cast at hbudget
    linarith only [hbudget, mul_le_mul_of_nonneg_right hT hT4.le]
  obtain ⟨u, hafter, hup, hdu⟩ := exists_ready_proposer_slot_of_nonfinal_prog
    (Or.inl rfl) hprog (le_max_left _ _) hfit (hfit.trans hzh)
  have hmin : drainTime ep r a ≤ u := by
    by_contra! h
    have htime := Int.le_of_sub_one_lt ((le_max_right (max ready 0) _).trans_lt hafter)
    have hlt : slotStart r u < slotStart r (drainTime ep r a) :=
      mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr h) hT4
    exact hlt.not_ge htime
  have hsep : u + ep.timeout ≤ s := by
    have hlt : ((u + ep.timeout : Nat) : Time) * T < (s + 1 : Time) * T := by
      change T * (u : Time) ≤ q + (X : Time) * T at hup
      change heal < T * (s : Time) at hs'
      push_cast at hbudget ⊢
      linarith only [hup, hbudget, hs']
    exact Nat.lt_succ_iff.mp (by exact_mod_cast lt_of_mul_lt_mul_right hlt hT4.le)
  have hus : u ≤ s := (Nat.le_add_right _ _).trans hsep
  have hu : max g 0 + 4 * Δ ≤ slotStart r u := by
    have hq : max ready 0 ≤ q := le_max_left _ _
    linarith only [hready, (le_max_left ready 0).trans hq, hafter, hΔ]
  have hu0 : 0 < u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, slotStart, Nat.cast_zero, mul_zero] at hu
    linarith only [hu, le_max_right g 0, hΔ]
  have huz : slotStart r u + Δ ≤ z := (add_le_add_left (mono hus) Δ).trans hsz
  obtain ⟨⟨k, hk⟩, hkeys⟩ := hdu
  obtain ⟨hreadyk, hhonest⟩ := hkeys k hk
  have hlook : slotStart r u + Δ ≤ r.2.horizon := huz.trans hz
  have huH : slotStart r u ≤ r.2.horizon := by linarith only [hlook, hΔ]
  have hut0 : 0 ≤ slotStart r u := by linarith only [hu, le_max_right g 0, hΔ]
  obtain ⟨j, Q, hprop, hkey, hQu⟩ := exists_proposed_of_ready
    hu0 hk run.clean.1 ⟨hut0, huH, hreadyk⟩
  have hQ : HonestProposal r j Q := by
    refine ⟨hprop, ?_⟩
    change r.2.point.HonestAt (r.2.key k) (min (slotStart r u + Δ) r.2.horizon) at hhonest
    simpa only [hkey, hQu, min_eq_left hlook] using hhonest
  refine ⟨a, j, Q, hQ, hQu ▸ hu0, hQu ▸ hu, hQu ▸ hsep, ?_, ?_⟩
  · exact hdr _ z (hQu ▸ hmin) (by rw [hQu]; linarith only [huz, hΔ]) hz
  · exact hdr _ z (hmin.trans hus) (by linarith only [hsz, hΔ]) hz

/-- A post-drain report above `h` crosses the actual parent of the later
proposal. Height transfers to every honest holder of that parent. -/
def FinalCrossedParent (g : Time) (rh : Nat) (a z : Time) : Prop :=
  ∀ u x j q Φ E C h i B, RunHealthy r g → DrainedFrom r g rh a u z →
    r.2.point.HonestAt x (evtTime r j) → ReportEntry r x j q Φ E →
    C ∈ Φ.tree → eraseBlock C = E → C ∈ (fgBeforeCall r x j q).tree →
    slotStart r u ≤ evtTime r j → h < ((fgBeforeCall r x j q).σ C.root).h →
    HonestProposal r i B → evtTime r j + r.1.ΔAC ≤ slotStart r B.slot →
    slotStart r B.slot ≤ z →
    ∃ P ∈ HonestBlocks r, B.parent = some P.root ∧ Goldilocks.Anc (HonestBlocks r) C P ∧
      ∀ y k t, k ≤ r.2.events.length → 0 ≤ t → (∀ n < k, evtTime r n ≤ t) →
        r.2.point.HonestAt y t → P ∈ (Reads.atCut r y k).node.fg.tree →
        h < ((Reads.atCut r y k).node.fg.σ P.root).h

theorem finalCrossedParent_iff (g a z : Time) : FinalCrossedParent r g rh a z ↔
  ∀ u x j q Φ E C h i B, RunHealthy r g → DrainedFrom r g rh a u z →
    r.2.point.HonestAt x (evtTime r j) → ReportEntry r x j q Φ E →
    C ∈ Φ.tree → eraseBlock C = E → C ∈ (fgBeforeCall r x j q).tree →
    slotStart r u ≤ evtTime r j → h < ((fgBeforeCall r x j q).σ C.root).h →
    HonestProposal r i B → evtTime r j + r.1.ΔAC ≤ slotStart r B.slot →
    slotStart r B.slot ≤ z →
    ∃ P ∈ HonestBlocks r, B.parent = some P.root ∧ Goldilocks.Anc (HonestBlocks r) C P ∧
      ∀ y k t, k ≤ r.2.events.length → 0 ≤ t → (∀ n < k, evtTime r n ≤ t) →
        r.2.point.HonestAt y t → P ∈ (Reads.atCut r y k).node.fg.tree →
        h < ((Reads.atCut r y k).node.fg.σ P.root).h := by
  exact Iff.rfl

/-- The post-drain opening fixes the target of all honest HEADs for its slot, when the drain
covers the slot's deadline casts and one delay more. -/
structure FinalOpeningHeads (g : Time) (rh : Nat) (a z : Time) : Prop where
  supply : ∀ i Q, RunHealthy r g → DrainedFrom r g rh a Q.slot z → HonestProposal r i Q →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot → slotStart r Q.slot + 2 * r.1.ΔAC ≤ z →
    ∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
      e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
      v.slot = Q.slot → evtTime r k ≤ z → v.target = ⟨Q.root, .pending⟩

open Goldilocks in
/-- The old reset origin is below the unanimous opening and bounds its height. -/
structure FinalOpeningOrigin (g : Time) (rh : Nat) (a z : Time) : Prop where
  supply : ∀ i Q, RunHealthy r g → DrainedFrom r g rh a Q.slot z → HonestProposal r i Q →
    Q ∈ HonestBlocks r →
    (∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
      e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
      v.slot = Q.slot → evtTime r k ≤ z → v.target = ⟨Q.root, .pending⟩) →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot → slotStart r Q.slot + r.1.ΔAC ≤ z →
    ∀ x k att O, r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) →
      SignAt r x k att → evtTime r k ≤ a + 4 * r.1.ΔAC * ep.k →
      evtTime r k < slotStart r Q.slot →
      O ∈ (Reads.atCut r x (k + 1)).node.fg.tree → O.root = att.T →
      ((Reads.atCut r x (k + 1)).node.fg.σ O.root).h = rh + 1 →
      Goldilocks.Anc (HonestBlocks r) O Q ∧
      ∀ y j, HonestCut r y j → r.2.cutTime j ≤ z → Q ∈ (Reads.atCut r y j).node.fg.tree →
        rh + 1 ≤ ((Reads.atCut r y j).node.fg.σ Q.root).h

/-- The opening line covers high targets through the indexed horizon. -/
structure FinalOpeningLine (g : Time) (rh : Nat) (a z : Time) : Prop where
  supply : ∀ j Q, RunHealthy r g → DrainedFrom r g rh a Q.slot z → HonestProposal r j Q →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot → slotStart r Q.slot + 6 * r.1.ΔAC ≤ z →
    ∀ K ≤ r.2.events.length, r.2.cutTime K ≤ slotStart r Q.slot + 6 * r.1.ΔAC →
      HonestTargetsOnLineBefore r (resetCut r g) rh Q K

/-! ### Blocks of the stores before calls

`fgBeforeCall r y i 0` is the store at cut `i`, so these lemmas cover the stores at cuts too. -/

private theorem call_subset_held (y : V) (i p : Nat) :
    (fgBeforeCall r y i p).tree ⊆ FGProjection.RunCuts.HeldBlocks r := fun _ h =>
  FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, i + 1, (fgBeforeCall_tree_bounds y i p).2 h⟩

/-- A store that holds a block holds its honest ancestors, and orders them as the run does. -/
private theorem call_anc (clean : CleanRun r) {y : V} {i p : Nat} {A B : Beacon (Fintype.card V)}
    (h : Goldilocks.Anc (HonestBlocks r) A B) (hB : B ∈ (fgBeforeCall r y i p).tree) :
    A ∈ (fgBeforeCall r y i p).tree ∧ (fgBeforeCall r y i p).Anc A B :=
  have h := ProtocolBlocks.anc_of_anc_universe (reachable_fgBeforeCall y i p)
    (heldBlocks_coherent clean.1 clean.2) (call_subset_held r y i p)
    (h.mono honestBlocks_subset_held) hB
  ⟨anc_mem_left h hB, h⟩

/-- Two stores that hold a block have the same state for it. -/
private theorem call_σ_eq (clean : CleanRun r) {x y : V} {i p j q : Nat}
    {B : Beacon (Fintype.card V)} (hB : B ∈ (fgBeforeCall r x i p).tree)
    (hB' : B ∈ (fgBeforeCall r y j q).tree) :
    (fgBeforeCall r x i p).σ B.root = (fgBeforeCall r y j q).σ B.root :=
  ProtocolBlocks.σ_eq_of_mem (reachable_fgBeforeCall x i p) (reachable_fgBeforeCall y j q)
    (heldBlocks_coherent clean.1 clean.2).1 (call_subset_held r x i p) (call_subset_held r y j q)
    hB hB'

/-- The store after an accepting call holds the block. -/
private theorem accepted_mem_call {y : V} {i p : Nat} {e} {B : Beacon (Fintype.card V)}
    (he : (eventLog r y i)[p]? = some e) (hcut : e.cut = .fg (.block B true)) :
    B ∈ (fgBeforeCall r y i (p + 1)).tree := by
  obtain ⟨_, _, _, _, _, _, hblocks, _, _⟩ :=
    Goldilocks.Store.onBlock_fields (fgBeforeCall_of_accepted_block he hcut)
  exact (congrFun hblocks B.root).trans (Function.update_self _ _ _)

open Goldilocks in
/-- A same-height report yields a normal signature for the carrier's entry. A refusal
due to an earlier higher signature cannot name a different entry at that height:
its writer is comparable with the carrier and its finality entry is below it. The first seed
gives height at least `H+2`. If the previous height was justified, it is therefore above `H` and
the real signature includes its pair. -/
private theorem final_report_normal (hv : (epbsSystem ep V).Valid r) {H K : Nat}
    {Q E S : Beacon (Fintype.card V)}
    {Φ x i p c} {cut : Time}
    (cover : HonestTargetsOnLineBefore r cut H Q K)
    (hx : r.2.point.HonestAt x (max cut (evtTime r i))) (report : ReportEntry r x i p Φ S)
    (hiK : i < K) (hic : i < c) (hc : c ≤ r.2.events.length)
    (hQ : Q ∈ (Reads.atCut r x c).node.fg.tree)
    (hE : E ∈ (Reads.atCut r x c).node.fg.tree) (hEQ : (Reads.atCut r x c).node.fg.Anc E Q) :
    let σ := (Reads.atCut r x c).node.fg.σ E.root
    σ.Th = E.root → H + 2 ≤ σ.h →
    let fg := fgBeforeCall r x i p
    (fg.σ (fg.σ S.root).Th).h = σ.h → (fg.σ (fg.σ S.root).Th).Th = E.root →
    ∃ k ≤ i, ∃ row, SignAt r x k row ∧ row.h = σ.h ∧ row.T = σ.Th ∧
      row.val = (Reads.atCut r x k).key ∧ row.timeout = false ∧
      (σ.previousHeightJustified → row.fin = some (σ.hj, σ.J)) := by
  intro σ hroot hseed fg hheight htarget
  have hhigh : H < σ.h := by omega
  let st := (Reads.atCut r x c).node.fg
  have hr := reachable_atCut (r := r) x c
  have honest {k} (hk : k ≤ i) :=
    honestAt_of_le (max_le_max (le_refl cut) (evtTime_mono hv hk (hic.trans_le hc))) hx
  have ⟨k, hk, row, hs, hh, hT⟩ : ∃ k ≤ i, ∃ row, SignAt r x k row ∧ row.h = σ.h ∧
      row.T = E.root := by
    rcases report_row_or_higher report with
      ⟨k, hk, row, hs, hh, hT⟩ | ⟨T, hn, k, hk, row, hs, hf, hh⟩
    · exact ⟨k, hk, row, hs, hh.trans hheight, hT.trans htarget⟩
    obtain ⟨q, J, hJ, X, hX, hXr, _, hJX, hJr, hJh, hJs⟩ := signAt_fin_entry hs hf
    obtain ⟨sub, same⟩ := fgBeforeCall_sub_atCut (r := r) (y := x) (q := q) (hk.trans hic)
    obtain ⟨t, o, hsend, hrelease, hmsg⟩ := signAt_released hs
    have comparable : st.Anc X Q ∨ st.Anc Q X :=
      honestTargetsOnLineBefore_iff.mp cover k (hk.trans hiK) x t o hsend hrelease
        ((sendsAt_time hsend).1 ▸ honest hk.le) row hmsg (hhigh.trans (hheight ▸ hh)) x c hc X
        (sub hX) hXr Q hQ rfl
    have eq := entry_eq_of_below_comparable hr hE (sub hJ) hQ hEQ (hJX.mono sub) hroot
      ((congrArg FG.ChainState.Th (same J hJ)).trans hJs)
      ((congrArg FG.ChainState.h (same J hJ)).trans (hJh.trans hheight)) comparable
    exact (hn (hJr.symm.trans ((congrArg Block.root eq).trans htarget.symm))).elim
  obtain ⟨hval, htimeout, hfin⟩ := signAt_normal hv cover (honest hk) hs
    (hk.trans hiK.le) (hk.trans_lt hic) hc hQ hE hEQ hT.symm (hh.symm ▸ hhigh)
  refine ⟨k, hk, row, hs, hh, hT.trans hroot.symm, hval, htimeout, fun hp => hfin hp ?_⟩
  change H < σ.hj
  have hp' : σ.hj + 1 = σ.h := hp.2
  omega

/-- A restart in a healthy run is at most the synchrony time. -/
private theorem restart_le {g : Time} (run : RunHealthy r g) {y : V} {j : Nat}
    (h : RestartAt r y j) : evtTime r j ≤ max g 0 := by
  obtain ⟨t, ht⟩ := Family.restart_event run.clean.1 h
  rw [evtTime_of_getElem ht]
  exact restart_event_le_gst_of_healthy run.clean.1 run.healthy (List.mem_of_getElem? ht)

-- The proof reads the restarts from `run` alone; other files give all premises.
set_option linter.unusedVariables false in
/-- At an honest reader's deadline, all earlier calls have the same normalized
relay deadline. No honest restart in the drained horizon can postpone it. -/
theorem final_relay_deadline_eq {g a z : Time} {u y j} {t : Time}
    (dr : DrainedFrom r g rh a u z) (run : RunHealthy r g) (call : IsCall r y j)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hjz : evtTime r j ≤ z)
    (ht : max g 0 ≤ t) (hdeadline : evtTime r j = t + r.1.ΔAC) :
    ∀ k ≤ j, deadline r y k (max t g) r.1.ΔAC = evtTime r j := by
  intro k _
  rw [hdeadline, max_eq_left ((le_max_left g 0).trans ht)]
  unfold deadline
  cases hw : lastRestart r y k with
  | none => rfl
  | some w =>
    obtain ⟨n, -, hn, rfl⟩ := lastRestart_some hw
    change max t _ + r.1.ΔAC = t + r.1.ΔAC
    rw [max_eq_left ((restart_le r run hn).trans ht)]

open Goldilocks in
/-- A quorum of target rows for the actual parent makes the accepted proposal advance, even when
the parent's entry is too young for a timeout. It suffices that the signers are honest at the
proposal and signed one FG delay before it. -/
private theorem final_height_of_drained_targets {g a z v : Time} {u y i p e B Pr}
    (dr : DrainedFrom r g rh a u z) (run : RunHealthy r g)
    (he : (eventLog r y i)[p]? = some e) (hcut : e.cut = .fg (.block B true))
    (hPr : Pr ∈ (fgBeforeCall r y i p).tree) (hparent : B.parent = some Pr.root)
    (hy : r.2.point.HonestAt y (evtTime r i)) (hiz : evtTime r i ≤ z)
    (hpayload : ∀ k row, k < i → ProcessAttAt r y k row →
      ((fgBeforeCall r y i p).σ Pr.root).validAtt row →
      row ∈ B.fgPayload ∨ (fgBeforeCall r y i p).OnChain Pr row)
    {S : Finset (Fin (Fintype.card V))}
    (hS : (Family.params (Reads.atCut r y i)).toParams.fg.quorum.On
      ((fgBeforeCall r y i p).σ Pr.root).chain S)
    (hgv : max g 0 ≤ v) (hv : v + (ep.fgDelay : Time) * r.1.ΔAC ≤ evtTime r i) :
    let σ := (fgBeforeCall r y i p).σ Pr.root
    (∀ k ∈ S, r.2.point.HonestAt (r.2.key k) (evtTime r i) ∧ ∃ j row,
      SignAt r (r.2.key k) j row ∧ evtTime r j ≤ v ∧
      row.val = k ∧ row.h = σ.h ∧ row.T = σ.Th ∧ row.timeout = false ∧
      (σ.previousHeightJustified → row.fin = some (σ.hj, σ.J))) →
    σ.h < ((fgBeforeCall r y i (p+1)).σ B.root).h := by
  intro σ hrows
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hi := isCall_of_log_index (r := r) (y := y) (i := i) (List.getElem?_eq_some_iff.mp he).1
  have hfg : 0 ≤ (ep.fgDelay : Time) * r.1.ΔAC :=
    mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le
  obtain ⟨parent, σ', _, _, hp, hstep, _, hwrite, _⟩ :=
    Store.onBlock_fields (fgBeforeCall_of_accepted_block he hcut)
  obtain rfl : parent = Pr.root := Option.some.inj (hp.symm.trans hparent)
  obtain ⟨bf, bt, brow⟩ := Store.foldl_bits { σ with s := B.slot } B.fgView.atts
  have credit : ∀ v ∈ S,
      v ∈ (B.fgView.atts.foldl FG.ChainState.processAtt { σ with s := B.slot }).target ∧
      (σ.previousHeightJustified → σ.hF < σ.hj →
        v ∈ (B.fgView.atts.foldl FG.ChainState.processAtt { σ with s := B.slot }).fin) := by
    intro w hw
    obtain ⟨hx, j, row, hs, hj, rfl, hh, hT, hto, hf⟩ := hrows w hw
    have hd : deadline r y i (max (evtTime r j) g) ((ep.fgDelay : Time) * r.1.ΔAC) ≤
        evtTime r i := (Family.deadline_le fun _ _ h => restart_le r run h).trans
      ((add_le_add_left (max_le (max_le hj ((le_max_left g 0).trans hgv)) hgv) _).trans hv)
    obtain ⟨k, hki, hproc, htime⟩ := dr.reset.net.signedRow _ j row
      (honestAt_of_le (by linarith only [hj, hv, hfg]) hx) hs y i hy hi hiz hd
    have hlt : k < i := lt_of_le_of_ne hki fun h => (h ▸ htime).not_ge hd
    rcases hpayload k row hlt hproc (Or.inl ⟨hh, hT⟩) with
      hrow | ⟨C, _, hC, hrow⟩
    · obtain ⟨ht, hf'⟩ := brow row hrow hh hT
      exact ⟨ht hto, fun hb hlt =>
        hf' _ (hf hb) (FG.ChainState.mem_pending.2 ⟨hlt, rfl⟩)⟩
    · obtain ⟨_, hl | ⟨_, _, ht, hf'⟩⟩ := Store.Reachable.rows_at hr hPr C hC row hrow
      · exact (Nat.ne_of_lt hl hh).elim
      · exact ⟨bt (ht hto), fun hb hlt =>
          bf (hf' _ (hf hb) (FG.ChainState.mem_pending.2 ⟨hlt, rfl⟩))⟩
  obtain ⟨c, _, _, _, hc⟩ := Store.chain_state_of_chain _ _ _ _ hr Pr hPr
  have hj := ((Family.params (Reads.atCut r y i)).toParams.fg.justify_of_target_chain hc hstep
    (FG.QuorumRule.on_mono _ (fun v hv => (credit v hv).1) hS)
    (fun hb hlt => FG.QuorumRule.on_mono _ (fun v hv => (credit v hv).2 hb hlt) hS)).1
  have hlt := ProtocolBlocks.hj_lt_h (reachable_fgBeforeCall (r := r) y i (p+1))
    (accepted_mem_call r he hcut)
  rw [hwrite, Function.update_self, hj] at hlt
  rw [hwrite, Function.update_self]
  exact hlt

open Goldilocks FGProjection.RunCuts in
/-- When the actual parent and the reported descendant are both still at the
anchor's height, they share its entry and justified pair. The report's own
store already holds the anchor, so its post-event cut suffices for normalization. -/
private theorem final_rows_of_same_height_reports {g : Time} {K : Nat}
    {Q Pr : Beacon (Fintype.card V)} {y i p}
    (run : RunHealthy r g)
    (cover : HonestTargetsOnLineBefore r (resetCut r g) rh Q K)
    (hPr : Pr ∈ (fgBeforeCall r y i p).tree)
    (hQP : Goldilocks.Anc (HonestBlocks r) Q Pr) :
    let pre := fgBeforeCall r y i p
    let σ := pre.σ Pr.root
    (rh + 2 ≤ σ.h) → (pre.σ Q.root).h = σ.h →
    ∀ (v : Fin (Fintype.card V)) j q Φ S R,
      let x := r.2.key v
      r.2.point.HonestAt x (max (resetCut r g) (evtTime r j)) → j < K →
      ReportEntry r x j q Φ S → R ∈ (fgBeforeCall r x j q).tree → eraseBlock R = S →
      Goldilocks.Anc (HonestBlocks r) Q R → ((fgBeforeCall r x j q).σ R.root).h = σ.h →
      ∃ k row, SignAt r x k row ∧ evtTime r k ≤ evtTime r j ∧
        row.val = v ∧ row.h = σ.h ∧ row.T = σ.Th ∧ row.timeout = false ∧
        (σ.previousHeightJustified → row.fin = some (σ.hj, σ.J)) := by
  intro pre σ hseed hQh v j q Φ S R x hx hjK report hR hRS hQR hRh
  let rep := fgBeforeCall r x j q
  let post := (Reads.atCut r x (j+1)).node.fg
  have hpre := reachable_fgBeforeCall (r := r) y i p
  have hrep := reachable_fgBeforeCall (r := r) x j q
  obtain ⟨hQpre, hQP'⟩ := call_anc r run.clean hQP hPr
  obtain ⟨hQrep, hQR'⟩ := call_anc r run.clean hQR hR
  have same : rep.σ Q.root = pre.σ Q.root := call_σ_eq r run.clean hQrep hQpre
  obtain ⟨E, hE, hEr, hEQ, hEh, hET, hEJ, hEj⟩ := ProtocolBlocks.entry_J_hj hrep hQrep
  have hRheight : (rep.σ R.root).h = (rep.σ Q.root).h := by rw [same, hQh, hRh]
  have hRT := Healing.Th_eq_of_anc hrep hQR' hRheight
  have hPT := Healing.Th_eq_of_anc hpre hQP' hQh.symm
  obtain ⟨hPJ, hPj⟩ := ProtocolBlocks.J_hj_eq_of_anc hpre hQP' hQh.symm
  obtain ⟨sub, transfer⟩ := fgBeforeCall_sub_atCut (r := r) (y := x) (q := q) (Nat.lt_succ_self j)
  have hsame : post.σ E.root = rep.σ E.root := transfer E hE
  have hh : (post.σ E.root).h = σ.h := by rw [hsame, hEh, same, hQh]
  have hT : (post.σ E.root).Th = σ.Th := by rw [hsame, hET, same, ← hPT]
  have hJ : (post.σ E.root).J = σ.J := by rw [hsame, hEJ, same, ← hPJ]
  have hj : (post.σ E.root).hj = σ.hj := by rw [hsame, hEj, same, ← hPj]
  have hs : (post.σ E.root).Th = E.root := by rw [hsame, hET, hEr]
  have hlen : j < r.2.events.length := by
    obtain ⟨e, he, _⟩ := report
    exact (isCall_of_log_index (r := r) (List.getElem?_eq_some_iff.mp he).1).1
  have htarget : (rep.σ S.root).Th = E.root := by
    have hr := congrArg Block.root hRS
    change R.root = S.root at hr
    rw [← hr]
    exact hRT.trans hEr.symm
  obtain ⟨k, hk, row, hsign, hrowh, hrowT, hval, htimeout, hfin⟩ :=
    final_report_normal r run.clean.1 cover hx report hjK (Nat.lt_succ_self j) hlen
      (sub hQrep) (sub hE) (hEQ.mono sub) hs (hh.symm ▸ hseed)
      (by rw [htarget, hsame]) (by rw [htarget, hET, hEr])
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
  have hkey : (Reads.atCut r x k).key = v :=
    (key_stateBefore r.2 hn k x).trans (r.2.key.symm_apply_apply v)
  refine ⟨k, row, hsign, evtTime_mono run.clean.1 hk hlen, hval.trans hkey, hrowh.trans hh,
    hrowT.trans hT, htimeout, fun hp => ?_⟩
  have hp' : (post.σ E.root).previousHeightJustified := by
    unfold FG.ChainState.previousHeightJustified at hp ⊢
    rwa [hh, hj]
  rw [← hj, ← hJ]
  exact hfin hp'

/-- The configured FG delay uses the exact time from a zero-gap close to
the next fixed anchor, including when `fgSlots = 2`. -/
private theorem final_close_served_by_next_anchor {s : Nat} :
    slotStart r (s+1) + 2 * r.1.ΔAC + (ep.fgDelay : Time) * r.1.ΔAC ≤
      slotStart r (s+ep.fgSlots) := by
  have hdelay : (ep.fgDelay : Time) * r.1.ΔAC ≤ ((4 * ep.fgSlots - 6 : Nat) : Time) * r.1.ΔAC :=
    le_rfl
  have hf := ep.two_le_fgSlots
  rw [Int.natCast_sub (by omega : 6 ≤ 4 * ep.fgSlots)] at hdelay
  unfold slotStart
  push_cast at hdelay ⊢
  linarith only [hdelay]

open Goldilocks in
/-- At the logged AC proposal, valid pooled rows are signed into the payload
or already carried by the raw parent's chain. -/
def FinalProposalRows : Prop :=
  ∀ j (B : Beacon (Fintype.card V)), Proposed ep r j B → 0 < B.slot →
    let y := r.2.key B.proposer
    ∃ pp e ℓ Pr, (eventLog r y j)[pp]? = some e ∧ e.cut = .ac ℓ ∧ ℓ.call = .proposal ∧
      Pr ∈ (fgBeforeCall r y j pp).tree ∧ B.parent = some Pr.root ∧
      ∀ row, row ∈ (fgBeforeCall r y j pp).atts →
        ((fgBeforeCall r y j pp).σ Pr.root).validAtt row →
        row ∈ B.fgPayload ∨ (fgBeforeCall r y j pp).OnChain Pr row

open Goldilocks in
/-- The erased-head filter cannot omit a valid row missing from the raw chain. -/
theorem finalProposalRows : FinalProposalRows r := by
  classical
  intro j B hB hpos
  obtain ⟨pp, e, ℓ, _, _, Pr, he, hc, hcall, _, hPr, _, hparent, hpayload⟩ :=
    proposal_parent_logged hB hpos
  refine ⟨pp, e, ℓ, Pr, he, hc, hcall, hPr, hparent, fun row hpool hvalid => ?_⟩
  by_cases hon : (fgBeforeCall r (r.2.key B.proposer) j pp).OnChain Pr row
  · exact Or.inr hon
  have hnot : ¬ (fgBeforeCall r (r.2.key B.proposer) j pp).OnChain (eraseBlock Pr) row := by
    by_cases h : eraseBlock Pr = Pr
    · rwa [h]
    · exact not_onChain_erase_of_ne hPr h
  left
  rw [hpayload]
  exact List.mem_filter.mpr ⟨hpool, decide_eq_true ⟨hvalid, hnot⟩⟩

open Goldilocks in
/-- Transport a row processed before the proposal event to the accepting call.
The parent state and its ancestors are fixed across the two stores; no
equality of their pools is required. -/
private theorem final_rows_at_accept {j p : Nat} {B Pr : Beacon (Fintype.card V)}
    (proposal : FinalProposalRows r) (hB : Proposed ep r j B) (hpos : 0 < B.slot)
    (hPr : Pr ∈ (fgBeforeCall r (r.2.key B.proposer) j p).tree)
    (hparent : B.parent = some Pr.root) :
    let y := r.2.key B.proposer
    ∀ k row, k < j → ProcessAttAt r y k row →
      ((fgBeforeCall r y j p).σ Pr.root).validAtt row →
      row ∈ B.fgPayload ∨ (fgBeforeCall r y j p).OnChain Pr row := by
  intro y k row hk hproc hv
  obtain ⟨pp, _, _, P, _, _, _, hP, hpar, hrows⟩ := proposal j B hB hpos
  have hr := reachable_atCut (r := r) y (j + 1)
  have hcoh := (Store.accepted_tree _ _ _ _ hr).2.1
  have sub (q : Nat) := (fgBeforeCall_tree_bounds (r := r) y j q).2
  obtain rfl : P = Pr :=
    hcoh.1 (sub pp hP) (sub p hPr) (Option.some.inj (hpar.symm.trans hparent))
  have hrpp := reachable_fgBeforeCall (r := r) y j pp
  have hrp := reachable_fgBeforeCall (r := r) y j p
  have hσ := ProtocolBlocks.σ_eq_of_mem hrpp hrp hcoh.1 (sub pp) (sub p) hP hPr
  refine (hrows row (mem_atts_of_processed (p := pp) hk hproc) (hσ.symm ▸ hv)).imp_right ?_
  rintro ⟨X, -, hXP, hx⟩
  have hXP := ProtocolBlocks.anc_of_anc_universe hrp hcoh (sub p) (hXP.mono (sub pp)) hPr
  exact ⟨X, anc_mem_left hXP hPr, hXP, hx⟩

open Goldilocks in
/-- Each honest reporter supplies a close report at the fixed anchor's height,
unless the later acceptance has already advanced above it. -/
structure FinalCloseRows (g : Time) (rh : Nat) (a z : Time) : Prop where
  supply : ∀ i j (A B : Beacon (Fintype.card V)), RunHealthy r g → DrainedFrom r g rh a A.slot z →
    HonestProposal r i A → HonestProposal r j B → A.slot + ep.fgSlots ≤ B.slot →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r A.slot →
    AcceptAt r (r.2.key A.proposer) i A → slotStart r B.slot ≤ z →
    ∀ p e, (eventLog r (r.2.key B.proposer) j)[p]? = some e → e.cut = .fg (.block B true) →
    let pre := fgBeforeCall r (r.2.key B.proposer) j p
    let post := fgBeforeCall r (r.2.key B.proposer) j (p + 1)
    let h := (pre.σ A.root).h
    A ∈ pre.tree →
    ∃ K, HonestTargetsOnLineBefore r (resetCut r g) rh A K ∧
      ∀ k, let x := r.2.key k
        r.2.point.HonestAt x (evtTime r j) →
        (∃ l q Φ S R, l < K ∧ evtTime r l ≤ slotStart r (A.slot + 1) + 2 * r.1.ΔAC ∧
          ReportEntry r x l q Φ S ∧ R ∈ (fgBeforeCall r x l q).tree ∧ eraseBlock R = S ∧
          Goldilocks.Anc (HonestBlocks r) A R ∧ ((fgBeforeCall r x l q).σ R.root).h = h) ∨
        h < (post.σ B.root).h

open Goldilocks FGProjection.RunCuts in
/-- Use the actual indexed close unless a report has crossed the fixed anchor's height. A report
above that height is below the actual parent of the later proposal, which is then above it too,
regardless of which rows the proposal carries. -/
theorem finalCloseRows_of_report_cover {g a z : Time} (cover : FinalAnchorReportCover r g rh a z)
    (cross : FinalCrossedParent r g rh a z) (heads : FinalOpeningHeads r g rh a z)
    (line : FinalOpeningLine r g rh a z) : FinalCloseRows r g rh a z := by
  refine ⟨?_⟩
  intro i j A B run dr hA hB hgap hready ha hbz p e he hcut pre post h hapre
  have hv := run.clean.1
  have hΔ := r.1.ΔAC_pos
  have hAB : A.slot + 2 ≤ B.slot := by have := ep.two_le_fgSlots; omega
  have relay := close_relay_le_proposal_start (r := r) hAB
  have htB := proposed_evtTime hB.1
  let t := slotStart r (A.slot + 1) + 2 * r.1.ΔAC
  have ht : t = slotStart r A.slot + 6 * r.1.ΔAC := by
    simp only [t, slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]; ring
  have htz : t ≤ z := by linarith only [ht, relay, hbz, hΔ]
  let K := ((epbsSystem ep V).trace r).endCut t
  have hK : r.2.cutTime K ≤ t :=
    Nat.findGreatest_spec (P := fun k => r.2.cutTime k ≤ t) (Nat.zero_le _)
      (show (0 : Time) ≤ t by linarith only [ht, hready, hΔ, le_max_right g 0])
  refine ⟨K, line.supply i A run dr hA hready (by linarith only [ht, htz]) K
    (Nat.findGreatest_le _) (hK.trans_eq ht), ?_⟩
  intro k x hx
  have hx_t : r.2.point.HonestAt x t := honestAt_of_le (by linarith only [ht, relay, hΔ, htB]) hx
  obtain ⟨l, q, -, f, ℓ, hev, -, hf, ho, hc, hcall, -, hfr, -, -⟩ :=
    CallLog.exists_healthy_close_attest run (s := A.slot)
      (by linarith only [hready, hΔ]) (htz.trans dr.le_horizon) hx_t
  have hl := (List.getElem?_eq_some_iff.mp hev).1
  have hlt : evtTime r l = t := evtTime_of_getElem hev
  have hxl : r.2.point.HonestAt x (evtTime r l) := hlt ▸ hx_t
  have hpos := proposed_slot_pos hA.1
  have hAH := honestBlocks_of_proposal_held hv hA (accepted_mem_post ha)
  have hne : A.root ≠ ep.genesisRoot := by
    intro eq
    have hr := reachable_atCut (r := r) (r.2.key A.proposer) (i+1)
    have heq := (Store.accepted_tree _ _ _ _ hr).2.1.1 (accepted_mem_post ha)
      (ProtocolBlocks.genesis_mem hr) (eq.trans rfl)
    rw [heq] at hpos
    exact (Nat.lt_irrefl 0) hpos
  have same {v m n} (hA' : A ∈ (fgBeforeCall r v m n).tree) :
      ((fgBeforeCall r v m n).σ A.root).h = h :=
    congrArg FG.ChainState.h (call_σ_eq r run.clean hA' hapre)
  have crossed {v m n Φ E C} (hv' : r.2.point.HonestAt v (evtTime r m))
      (rep : ReportEntry r v m n Φ E) (hC : C ∈ Φ.tree) (hCE : eraseBlock C = E)
      (held : C ∈ (fgBeforeCall r v m n).tree) (hA' : A ∈ (fgBeforeCall r v m n).tree)
      (hm : m < r.2.events.length) (hmt : evtTime r m ≤ t)
      (higher : ((fgBeforeCall r v m n).σ A.root).h < ((fgBeforeCall r v m n).σ C.root).h) :
      h < (post.σ B.root).h := by
    obtain ⟨P, hPH, hpar, -, high⟩ := (finalCrossedParent_iff r g a z).mp cross
      A.slot v m n Φ E C h j B run dr hv' rep hC hCE held (slotStart_le_of_held hv hm hA')
      ((same hA') ▸ higher) hB (by linarith only [relay, ht, hmt]) hbz
    have hj := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
    have hBpost := accepted_mem_call r he hcut
    have hBH := honestBlocks_of_proposal_held hv hB ((fgBeforeCall_tree_bounds _ j (p+1)).2 hBpost)
    obtain ⟨hP, hPB⟩ := call_anc r run.clean (.single ⟨hPH, hBH, hpar⟩) hBpost
    obtain ⟨sub, transfer⟩ := fgBeforeCall_sub_atCut (r := r) (y := r.2.key B.proposer) (q := p+1)
      (Nat.lt_succ_self j)
    have hh := high (r.2.key B.proposer) (j+1) (evtTime r j) hj (evtTime_nonneg hv j)
      (fun n hn => evtTime_mono hv (Nat.le_of_lt_succ hn) hj)
      (fun hf => hB.2 (r.2.faultyAt_mono (by linarith only [htB, hΔ]) hf)) (sub hP)
    rw [transfer P hP] at hh
    exact hh.trans_le (Healing.h_le_of_store_anc (reachable_fgBeforeCall _ j (p+1)) hPB)
  rcases (finalAnchorReportCover_iff r g a z).mp cover i A run hA hpos hne hAH dr hready
    (heads.supply i A run dr hA hready (by linarith only [ht, htz, hΔ])) x l q f ℓ hl hlt
      (hlt ▸ htz) hxl hf ho hc hcall with
      horig | hear
  · obtain ⟨-, -, E, R, rep, hR, hRE, hAR⟩ := horig
    have hR' : R ∈ (fgBeforeCall r x l q).tree := by
      rw [hfr, Store.toFrame_tree] at hR
      exact hR.1
    obtain ⟨hA', hAR'⟩ := call_anc r run.clean hAR hR'
    have hle := Healing.h_le_of_store_anc (reachable_fgBeforeCall (r := r) x l q) hAR'
    by_cases eq : ((fgBeforeCall r x l q).σ R.root).h = h
    · exact Or.inl ⟨l, q, ℓ.frame, E, R, event_lt_endCut hl hlt.le, hlt.le,
        rep, hR', hRE, hAR, eq⟩
    · exact Or.inr (crossed hxl rep hR hRE hR' hA' hl hlt.le (by have := same hA'; omega))
  · obtain ⟨v, m, n, Φ, E, C, hml, hv', rep, hC, hCE, hA', hC', -, higher⟩ := hear
    have hml' : m ≤ l := by rcases hml with h | ⟨-, h | ⟨rfl, -⟩⟩ <;> omega
    exact Or.inr (crossed (honestAt_of_le (le_max_right _ _) hv') rep hC hCE hC' hA'
      (hml'.trans_lt hl) ((evtTime_mono hv hml' hl).trans hlt.le) higher)

open Goldilocks in
/-- Use short-horizon transfer to seat the later parent, then advance at the
actual accepting call and carry the seed into the later proposal's post-cut. If the parent or a
report has already crossed the anchor's height, that is the advance; otherwise every honest
validator signed a target row for the parent's entry in time, and the rows justify it. -/
theorem final_adjacent_step_of_suppliers {g a z : Time} {i j p : Nat}
    {A B : Beacon (Fintype.card V)}
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key B.proposer) j))}
    (run : RunHealthy r g) (dr : DrainedFrom r g rh a A.slot z)
    (transfer : ShortHorizonParentTransfer r g rh a z) (proposal : FinalProposalRows r)
    (rows : FinalCloseRows r g rh a z) (hA : HonestProposal r i A) (hB : HonestProposal r j B)
    (hgap : A.slot + ep.fgSlots ≤ B.slot) (hready : max g 0 + 4 * r.1.ΔAC ≤ slotStart r A.slot)
    (ha : AcceptAt r (r.2.key A.proposer) i A)
    (hbz : slotStart r B.slot ≤ z)
    (seed : rh + 2 ≤
      ((Reads.atCut r (r.2.key A.proposer) (i + 1)).node.fg.σ A.root).h)
    (he : (eventLog r (r.2.key B.proposer) j)[p]? = some e)
    (hcut : e.cut = .fg (.block B true)) :
    (let st := fgBeforeCall r (r.2.key B.proposer) j (p + 1)
     (st.σ A.root).h < (st.σ B.root).h) ∧
    rh + 2 ≤ ((Reads.atCut r (r.2.key B.proposer) (j + 1)).node.fg.σ B.root).h := by
  classical
  have hΔ := r.1.ΔAC_pos
  have hg : A.slot + 2 ≤ B.slot := by have := ep.two_le_fgSlots; omega
  have relay := close_relay_le_proposal_start (r := r) hg
  have ht : evtTime r j = slotStart r B.slot := proposed_evtTime hB.1
  obtain ⟨Pr, _, hparent, hAP, hPr⟩ := (shortHorizonParentTransfer_iff r g a z).mp transfer
    A.slot i j A B run dr hA hB le_rfl hg (by linarith only [relay, hbz, hΔ]) hbz p e he hcut
  obtain ⟨hApre, hAPr⟩ := call_anc r run.clean hAP hPr
  obtain ⟨K, cover, reports⟩ :=
    rows.supply i j A B run dr hA hB hgap hready ha hbz p e he hcut hApre
  let pre := fgBeforeCall r (r.2.key B.proposer) j p
  let post := fgBeforeCall r (r.2.key B.proposer) j (p + 1)
  let h := (pre.σ A.root).h
  have grow : pre.tree ⊆ post.tree := (fgBeforeCall_mono _ j (Nat.le_succ p)).1
  have hBpost : B ∈ post.tree := accepted_mem_call r he hcut
  have hseed : rh + 2 ≤ h := by
    have hσ := call_σ_eq r run.clean (p := 0) (accepted_mem_post ha) hApre
    change (Reads.atCut r (r.2.key A.proposer) (i + 1)).node.fg.σ A.root = pre.σ A.root at hσ
    rwa [hσ] at seed
  have step : h < (post.σ B.root).h := by
    have hle : h ≤ (pre.σ Pr.root).h :=
      Healing.h_le_of_store_anc (reachable_fgBeforeCall _ j p) hAPr
    have hPB : (pre.σ Pr.root).h ≤ (post.σ B.root).h := by
      rw [show pre.σ Pr.root = post.σ Pr.root from call_σ_eq r run.clean hPr (grow hPr)]
      exact Healing.h_le_of_store_anc (reachable_fgBeforeCall _ j (p + 1))
        (.single ⟨grow hPr, hBpost, hparent⟩)
    by_contra hn
    have hh : h = (pre.σ Pr.root).h := by omega
    have hrc : resetCut r g ≤ evtTime r j := by
      refine (resetCut_bounds (r := r) g).2.trans ?_
      have hs : slotStart r (A.slot + 2) ≤ slotStart r B.slot := mul_le_mul_of_nonneg_left
        (Int.ofNat_le.mpr hg) (Int.mul_nonneg (by decide) hΔ.le)
      rw [ht]
      unfold slotStart at hs hready ⊢
      push_cast at hs
      linarith only [hs, hready, hΔ]
    refine hn (hh.trans_lt (final_height_of_drained_targets r dr run he hcut hPr hparent
      (fun hf => hB.2 (r.2.faultyAt_mono (by linarith only [ht, hΔ]) hf)) (ht ▸ hbz)
      (final_rows_at_accept r proposal hB.1 (by omega) hPr hparent)
      (run.healthy.honest_quorum run.clean hB hPr hparent)
      (v := slotStart r (A.slot + 1) + 2 * r.1.ΔAC) ?_ ?_ fun k hk => ?_))
    · simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hready ⊢
      linarith only [hready, hΔ]
    · rw [ht]
      exact (final_close_served_by_next_anchor r).trans (mul_le_mul_of_nonneg_left
        (Int.ofNat_le.mpr hgap) (Int.mul_nonneg (by decide) hΔ.le))
    · have hx := (Finset.mem_filter.1 hk).2
      obtain ⟨l, q, Φ, S, R, hlK, hlv, report, hR, hRS, hAR, hRh⟩ :=
        (reports k hx).resolve_right hn
      have hlt : evtTime r l ≤ evtTime r j := by
        simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hlv relay ht
        linarith only [hlv, relay, ht, hΔ]
      obtain ⟨m, row, hs, hm, hrow⟩ := final_rows_of_same_height_reports r run cover hPr hAP
        (hh ▸ hseed) hh k l q Φ S R (honestAt_of_le (max_le hrc hlt) hx) hlK report hR hRS hAR
        (hRh.trans hh)
      exact ⟨hx, m, row, hs, hm.trans hlv, hrow⟩
  constructor
  · dsimp only
    rwa [call_σ_eq r run.clean (grow hApre) hApre]
  · rw [(fgBeforeCall_sub_atCut (r := r) (q := p + 1) (Nat.lt_succ_self j)).2 B hBpost]
    exact hseed.trans step.le

open Goldilocks ProtocolBlocks in
/-- **The window finalizes its first anchor.** The anchors at the slots `u + j`, `j ∈ O`, come in
time, and the height grows between any two of them that are `fgSlots` apart. All are on the chain of
the last one: two that are two slots apart by the parent transfer at the later accepting call, and
an anchor directly before the last one by the healed ancestry, which needs six delays after the
last one. -/
theorem finalizesAt_of_own_accepts {g a z : Time} {u l : Nat} {O : Set Nat} {i : Nat → Nat}
    {Q : Nat → Beacon (Fintype.card V)} (run : RunHealthy r g) (dr : DrainedFrom r g rh a u z)
    (transfer : ShortHorizonParentTransfer r g rh a z) (healed : HealedFrom r u z)
    (hO : TimelyLeaders O ep.fgSlots ep.timeout) (hQ : ∀ j ∈ O, HonestProposal r (i j) (Q j))
    (hslot : ∀ j ∈ O, (Q j).slot = u + j) (hl : l ∈ O) (hlast : ∀ j ∈ O, j ≤ l)
    (hz : slotStart r (u + l) ≤ z)
    (hnext : ∀ j ∈ O, j + 1 = l → slotStart r (u + l) + 6 * r.1.ΔAC ≤ z)
    (step : ∀ m ∈ O, ∀ n ∈ O, m + ep.fgSlots ≤ n → ∀ p e,
      (eventLog r (r.2.key (Q n).proposer) (i n))[p]? = some e →
      e.cut = .fg (.block (Q n) true) →
      let st := fgBeforeCall r (r.2.key (Q n).proposer) (i n) (p + 1)
      (st.σ (Q m).root).h < (st.σ (Q n).root).h) :
    let st := (Reads.atCut r (r.2.key (Q l).proposer) (i l + 1)).node.fg
    st.Anc (Q 0) (Q l) ∧ FinalizesAt st (Q 0) (Q l) := by
  intro st
  have hΔ := r.1.ΔAC_pos
  have hf := ep.two_le_fgSlots
  have accepted {j : Nat} (hj : j ∈ O) :=
    proposal_own_accept run.clean.1 run.clean.2 (hQ j hj) (proposed_slot_pos (hQ j hj).1)
  have honest {j : Nat} (hj : j ∈ O) : Q j ∈ HonestBlocks r :=
    honestBlocks_of_proposal_held run.clean.1 (hQ j hj) (accepted_mem_post (accepted hj).1)
  have pair {m n : Nat} (hm : m ∈ O) (hn : n ∈ O) (hmn : m + 2 ≤ n) :
      Anc (HonestBlocks r) (Q m) (Q n) := by
    have hgap : (Q m).slot + 2 ≤ (Q n).slot := by rw [hslot m hm, hslot n hn]; omega
    have hYz : slotStart r (Q n).slot ≤ z := (mul_le_mul_of_nonneg_left
      (Int.ofNat_le.mpr (by have := hlast n hn; rw [hslot n hn]; omega))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) hΔ.le)).trans hz
    obtain ⟨-, p, e, -, he, -, hc⟩ := accepted hn
    obtain ⟨P, hP, hparent, hXP, -⟩ := (shortHorizonParentTransfer_iff r g a z).mp transfer
      u (i m) (i n) (Q m) (Q n) run dr (hQ m hm) (hQ n hn) (by rw [hslot m hm]; omega) hgap
      (by linarith only [close_relay_le_proposal_start (r := r) hgap, hYz, hΔ]) hYz p e he hc
    exact hXP.tail ⟨hP, honest hn, hparent⟩
  have below {j : Nat} (hj : j ∈ O) : Anc (HonestBlocks r) (Q j) (Q l) := by
    have hle := hlast j hj
    rcases Nat.lt_or_ge (j + 1) l with h | h
    · exact pair hj hl h
    rcases Nat.eq_or_lt_of_le hle with rfl | h'
    · exact .refl
    · refine healed (i j) (i l) (Q j) (Q l) (hQ j hj) (hQ l hl) (by rw [hslot j hj]; omega)
        (by rw [hslot j hj, hslot l hl]; omega) ?_
      rw [hslot l hl]
      exact hnext j hj (by omega)
  have hD : Q l ∈ (fgBeforeCall r (r.2.key (Q l).proposer) (i l + 1) 0).tree :=
    accepted_mem_post (accepted hl).1
  have held {j : Nat} (hj : j ∈ O) := call_anc r run.clean (below hj) hD
  refine ⟨(held hO.first).2, finalizesAt_of_timelyLeaders (reachable_fgBeforeCall _ (i l + 1) 0) hO
    (fun j hj => (held hj).1) (fun j hj => (held hj).2)
    (fun j hj => by rw [hslot j hj, hslot 0 hO.first, Nat.add_zero]) fun m hm n hn hmn => ?_⟩
  -- the step has the same heights in the store of the last anchor
  obtain ⟨-, p, e, -, he, -, hc⟩ := accepted hn
  have h := step m hm n hn hmn p e he hc
  have hn' := accepted_mem_call r he hc
  have hm' := (call_anc r run.clean (pair hm hn (by omega)) hn').1
  rw [call_σ_eq r run.clean (held hm).1 hm', call_σ_eq r run.clean (held hn).1 hn']
  exact h

end Consensus.EpbsGoldilocks

end
