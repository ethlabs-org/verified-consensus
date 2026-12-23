module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.WindowStatusCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SlowLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalAboveVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowConfDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusParts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusReadinessRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowWarmCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocksEff
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree

public section

/-! # The window status step for the written locks: family inputs

The status step's family-specific inputs over `WrittenAny r B.slot z` in the frame window with the
seed `B`, `z = ts N + 2Δ`: the finalized case (whose counted ballot comes from
`writtenAny_counted`), and step D with the slow targets in the proposer's frame discharged. -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The window floor facts at a slot `σ ≥ s₀`**: `1 ≤ σ`, the GST before `ts(σ − 1)` and
`ts(σ)`, and the committee bound from `σ`. -/
theorem windowFloor_at {g : Time} {s₀ σ : Nat} (hh : RunHealthy r g)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hσ : s₀ ≤ σ) [Nonempty V] :
    1 ≤ σ ∧ g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat) ∧ g ≤ 4 * r.1.ΔAC * σ ∧
      CommitteeHonestHalf r σ := by
  have hΔ := r.1.ΔAC_pos
  have hmono {u w : Nat} (h : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by linarith only [hΔ])
  have hs₀ : 1 ≤ s₀ := by
    by_contra! h
    obtain rfl : s₀ = 0 := by omega
    simp only [slotStart, Nat.cast_zero, mul_zero] at hg
    linarith only [hg, hΔ, le_max_right g 0]
  have hstep : slotStart r (s₀ - 1) + 4 * r.1.ΔAC = slotStart r s₀ := by
    simp only [slotStart, Nat.cast_sub hs₀]; ring
  have hgσ : g ≤ slotStart r (σ - 1) := by
    linarith only [hg, hstep, le_max_left g 0, hmono (show s₀ - 1 ≤ σ - 1 by omega)]
  have hgσ' := hgσ.trans (hmono (Nat.sub_le σ 1))
  exact ⟨by omega, hgσ, hgσ', committeeHonestHalf_of_healthy_gst hh.clean.1 hh.healthy hgσ'⟩

/-- The written locks of a floor after GST have counted ballots, and their slots start after GST. -/
private theorem writtenAny_refinedCounted {g z : Time} (hh : RunHealthy r g)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hσ1 : 1 ≤ σ) (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat)) :
    RefinedCountedBefore r (WrittenAny r σ z) ∧
      ∀ l n, WrittenAny r σ z l n → g ≤ 4 * r.1.ΔAC * l.slot := by
  refine ⟨refinedCountedBefore_iff.mpr fun l n hl => ?_, fun l n hl => hgσ.trans
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by have := hl.2.1; omega))
      (by linarith only [r.1.ΔAC_pos]))⟩
  obtain ⟨hR, a, j, hj, ha, has, hla, -⟩ :=
    writtenAny_counted hh.clean.1 hh.clean.2 hnet hzH hh.healthy hCH hσ1 hgσ hl
  exact ⟨hR, a, j, hj, ha, has, hla⟩

/-- **Readiness of the carried line for the written locks** (`StatusReadyInput` over
`WrittenAny r σ z`): `statusReadyInput_of_lineSampled` with the sampled line
(`statusLineSampled_of_service`) and the FULL-domain retention (`statusFullRetained_of_service`),
both from the counted ballot (`writtenAny_counted`) and the floor. -/
theorem statusReadyInput_writtenAny {g z : Time} (hh : RunHealthy r g)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hσ1 : 1 ≤ σ) (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat)) :
    StatusReadyInput r (WrittenAny r σ z) z := by
  have hv := hh.clean.1
  have hnc := hh.clean.2
  obtain ⟨hC, hQg⟩ := writtenAny_refinedCounted hh hnet hzH hCH hσ1 hgσ
  exact statusReadyInput_of_lineSampled
    (statusLineSampled_of_service hv hnc hh.healthy hnet hzH hC hQg)
    (statusFullRetained_of_service hv hnc hh.healthy hnet hzH hC hQg)

/-- If the counted target `T` is strictly above the source beacon `P`, the X3 witness above
`T` retains the source's binding edge. Only the rest of the path needs beacon ancestry. -/
private theorem runExtends_of_counted_strict_anc (hh : CleanRun r) {x y : Node}
    {P T W : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hT : T ∈ HonestBlocks r)
    (hPr : P.root = x.root) (hTr : T.root = y.root) (hPT : P ≠ T)
    (hxy : RunExtends r x y) (hTW : Goldilocks.Anc (HonestBlocks r) T W) :
    RunExtends r x ⟨W.root, .pending⟩ := by
  have hcoh := honestBlocks_coherent hh
  obtain ⟨G, hG, hpath⟩ := runExtends_iff.mp hxy
  let Φ : Frame (Fintype.card V) := ⟨HonestBlocks r, G, ∅⟩
  have hPT' := honest_anc_of_runExtends hh.1 hh.2 hxy hP hPr hT hTr
  have hpend : RunExtends r x ⟨T.root, .pending⟩ :=
    runExtends_iff.mpr ⟨G, hG, extends_through_pending (Φ := Φ) hcoh.1
      (fun {B C} h => hcoh.2 B h.1 C h.2.1 h.2.2) hpath hP hPr ((hPT'.slot_le hcoh).2 hPT) T hT hTr
      .refl⟩
  exact runExtends_trans hpend (runExtends_pending_of_anc (honestChildBinds hh.1 hh.2) hT hTW _)

open Goldilocks Family in
/-- A resolved effective target has a window-height witness at its root or above its status,
held by the receiver before the first applicable freeze. Demoted EMPTY targets are PENDING
and use the pending-domain carry instead. -/
def WarmHeldWitnessEff (r : (epbsSystem ep V).Run) (s₀ N M : Nat) (top : Prop)
    (J : Beacon (Fintype.card V)) : Prop :=
  let z := slotStart r N + 2 * r.1.ΔAC
  ∀ L n, WrittenAny r (s₀ + ep.k) z L n → (effTarget r L).status ≠ .pending →
    ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z → L.slot < c.slot →
      ∃ W : Beacon (Fintype.card V), LineHeight r (slotStart r s₀) z M top J W ∧ W.slot < c.slot ∧
        (∃ k ≤ j, W ∈ (Reads.atCut r (r.2.key c.signer) k).node.fg.tree ∧
          r.2.cutTime k < 4 * r.1.ΔAC * (c.slot - 1 : Nat) + 3 * r.1.ΔAC) ∧
        (RunExtends r (effTarget r L) ⟨W.root, .pending⟩ ∨ W.root = (effTarget r L).root)

theorem warmHeldWitnessEff_iff {s₀ N M : Nat} {top : Prop} {J : Beacon (Fintype.card V)} :
    WarmHeldWitnessEff r s₀ N M top J ↔
      ∀ L n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) L n →
        (effTarget r L).status ≠ .pending →
        ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC →
          L.slot < c.slot →
          ∃ W : Beacon (Fintype.card V),
            LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J W ∧
            W.slot < c.slot ∧
            (∃ k ≤ j, W ∈ (Reads.atCut r (r.2.key c.signer) k).node.fg.tree ∧
              r.2.cutTime k < 4 * r.1.ΔAC * (c.slot - 1 : Nat) + 3 * r.1.ΔAC) ∧
            (RunExtends r (effTarget r L) ⟨W.root, .pending⟩ ∨ W.root = (effTarget r L).root) :=
  Iff.rfl

open Goldilocks Family in
/-- Relay the viable witness of the counted ballot: on its own status line when its target is the
lock's, and on its beacon line when it strictly extends the lock's target. -/
theorem warmHeldWitnessEff_of_window {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) : WarmHeldWitnessEff r s₀ N M top J := by
  intro L n hL hst c j hc hjz hlt
  have heff := effTarget_eq_of_status_ne_pending hst
  rw [heff]
  rw [heff] at hst
  have hv := hh.clean.1
  have : Nonempty V := ⟨r.2.key c.signer⟩
  obtain ⟨hσ1, hgσ, hgσ', hCH⟩ := windowFloor_at hh hg (Nat.le_add_right s₀ ep.k)
  obtain ⟨⟨P, hP, hPr⟩, b₀, i₀, hi₀, hb₀, hbs₀, hLb, -, -⟩ :=
    writtenAny_counted hv hh.clean.2 hnet hb hh.healthy hCH hσ1 hgσ hL
  have hagree := hh.healthy.certsAgree
  have hΔ := r.1.ΔAC_pos
  have hmono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by positivity)
  have hs₀L : s₀ ≤ L.slot := by have : s₀ + ep.k ≤ L.slot := hL.2.1; omega
  obtain ⟨qb, hqb, hqbe, hbon⟩ := emittedAt_iff.mp hb₀
  have hia := (head_cast_sends hv hqb hqbe).2.1 ▸ hbon
  have hil := (hmono (hbs₀ ▸ hs₀L)).trans (emittedAt_time hv hb₀).1
  have hih : evtTime r i₀ ≤ slotStart r N + 2 * r.1.ΔAC :=
    (cutTime_le hv (Nat.succ_le_of_lt hi₀) hL.2.2.1).trans hL.2.2.2
  obtain ⟨p, hp, W, hWi, hWV, hrel⟩ : ∃ p < (eventLog r (r.2.key b₀.signer) i₀).length,
      ∃ W ∈ (fgBeforeCall r (r.2.key b₀.signer) i₀ p).tree,
        (fgBeforeCall r (r.2.key b₀.signer) i₀ p).IsViable W ∧
        (RunExtends r L.target ⟨W.root, .pending⟩ ∨ W.root = L.target.root) := by
    obtain ⟨F, -, hpath⟩ := runExtends_iff.mp hLb
    rcases root_or_slot_lt (Φ := ⟨HonestBlocks r, F, ∅⟩) (honestBlocks_coherent hh.clean).1 hpath
      hP hPr with ⟨-, hpend | he⟩ | ⟨T, hT, hTr, hPT⟩
    · exact (hst hpend).elim
    · obtain ⟨p, hp, W, hWi, hWV, hW⟩ :=
        emitted_resolved_cast_witness hh.clean hb₀ (he ▸ hst) hqb hqbe
      exact ⟨p, hp, W, hWi, hWV, by rw [he]; exact hW.symm⟩
    · obtain ⟨p, hp, W, hWi, hWV, hTW⟩ := emitted_target_viable_descendant hW hh.clean hb₀ hia hil
        hih hh.healthy.certsAgree hT hTr
      exact ⟨p, hp, W, hWi, hWV, Or.inl (runExtends_of_counted_strict_anc
        hh.clean hP hT hPr hTr (fun h => hPT.ne (congrArg (fun B : Beacon _ => B.slot) h)) hLb hTW)⟩
  have hjl := (hmono (hs₀L.trans hlt.le)).trans (emittedAt_time hv hc).1
  obtain ⟨hH, hWs, hk⟩ := viableWitness_stored_before_cast_freeze hh hnet hW hb₀ hc
    (hbs₀.trans_lt hlt) (hbs₀ ▸ hgσ'.trans (hmono hL.2.1)) hjz hil hih hjl hjz hp hWi hWV
  exact ⟨W, hH, hWs, hk, hrel⟩

open Goldilocks Family in
/-- The held witness for an older slow lock with a resolved effective target. A witness
at the target root is the caller's honest block `P`; otherwise it extends the target
in the refined tree. -/
theorem olderSlowHeldWitness_of_window_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {l : Lock} {n : Nat} (hl : WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n)
    (hst : (effTarget r l).status ≠ .pending)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = (effTarget r l).root)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC) (hlt : l.slot < c.slot) :
    ∃ W, LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J W ∧ W.slot < c.slot ∧
      (∃ k ≤ j, W ∈ (Reads.atCut r (r.2.key c.signer) k).node.fg.tree ∧
        r.2.cutTime k < slotStart r (c.slot - 1) + 3 * r.1.ΔAC) ∧
      (W = P ∨ RunExtends r (effTarget r l) ⟨W.root, .pending⟩) := by
  obtain ⟨W, hH, hWs, ⟨k, hkj, hWk, hkt⟩, hrel⟩ :=
    warmHeldWitnessEff_of_window hh hnet hb hW hg l n hl hst c j hc hjz hlt
  refine ⟨W, hH, hWs, ⟨k, hkj, hWk, hkt⟩, hrel.elim Or.inr fun hr => Or.inl ?_⟩
  have hv := hh.clean.1
  obtain ⟨q, hq, hqe, hhon⟩ := emittedAt_iff.mp hc
  have hjh := (head_cast_sends hv hq hqe).2.1 ▸ hhon
  obtain ⟨hkl, hkh⟩ := honestCut_of_le hv (hkj.trans (Nat.le_succ j))
    ⟨Nat.succ_le_of_lt (emittedAt_lt_length hv hc), hjh⟩
  have hWB := store_subset_honestBlocks hv hkl hkh hWk
  exact (honestBlocks_coherent hh.clean).1 hWB hP (hr.trans hPr.symm)

open Goldilocks Goldilocks.AC Family in
/-- A resolved effective target whose root is still in the frame belongs to the cast's
recorded domain. The held witness is independent of the prior-carry induction. -/
theorem statusDomainInput_warmFloor_eff {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {L : Lock} {n : Nat} (hL : WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) L n)
    (hst : (effTarget r L).status ≠ .pending)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC) (hlt : L.slot < c.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqe : q.emittedHead = some c) (hroot : ∃ B ∈ q.frame.tree, B.root = (effTarget r L).root)
    {a : Node} {d : Node → Prop} (hd : q.walkDomain = some (a, d)) : d (effTarget r L) := by
  obtain ⟨W, hH, hWs, ⟨k, hkj, hWk, hkt⟩, hrel⟩ :=
    warmHeldWitnessEff_of_window hh hnet hb hW hg L n hL hst c j hc hjz hlt
  have heff := effTarget_eq_of_status_ne_pending hst
  rw [heff] at hroot hrel ⊢
  let v := r.2.key c.signer
  have hv := hh.clean.1
  have hnc := hh.clean.2
  have hΔ := r.1.ΔAC_pos
  have hsrc : s₀ ≤ L.slot := by have := hL.2.1; omega
  have hlo : slotStart r s₀ ≤ evtTime r j :=
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (hsrc.trans hlt.le))
      (show 0 ≤ 4 * r.1.ΔAC by linarith)).trans (head_cast_sends hv hq hqe).2.2.1
  have hhi : evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC := hjz
  obtain ⟨qc, hqc, hqce, hch⟩ := emittedAt_iff.mp hc
  have hjh : r.2.point.HonestAt v (evtTime r j) :=
    (head_cast_sends hv hqc hqce).2.1 ▸ hch
  have hagree := hh.healthy.certsAgree
  rcases hrel with hline | hWr
  · exact windowStatus_domain_below_seed hh.clean hW hH hagree hq hqe hjh hlo hhi
      hkj hWk (by omega) hWs hroot hline hkt a d hd
  have : Nonempty V := ⟨v⟩
  obtain ⟨hσ1, hgσ, hgσ', hCH⟩ := windowFloor_at hh hg (Nat.le_add_right s₀ ep.k)
  obtain ⟨hC, hQg⟩ := writtenAny_refinedCounted hh hnet hb hCH hσ1 hgσ
  obtain ⟨A, hA⟩ := castState_of_tally hv hq hqe
  obtain ⟨⟨-, hKeep, hEnv, hObs⟩, -, -, -, -, -, hWalk, -⟩ := castState_iff.mp hA
  have hs : 0 < c.slot := by omega
  obtain ⟨-, hfreeze, -⟩ := cast_times hv hq hqe hs
  have hkt' := hkt.trans_eq hfreeze.symm
  obtain ⟨p, -, hframe, hV⟩ := fgAtCast_of_frameWindow hv hW hh.clean hH hagree
    hq hqe hjh hlo hhi
  have hWin := (fgBeforeCall_tree_bounds (r := r) v j p).1 (fg_blocks_mono hv v hkj hWk)
  have hWt : eraseBlock W ∈ q.frame.tree :=
    hframe ▸ ⟨W, ⟨hWin, (hV hWin).2.2.1⟩, rfl⟩
  have htarget : L.target = ⟨W.root, L.target.status⟩ := by
    cases h : L.target
    rw [h] at hWr
    exact congrArg₂ Node.mk hWr.symm rfl
  rw [htarget]
  refine windowStatus_domain_at_viableHead hh.clean hW hH hagree hq hqe hjh hlo hhi
    hkj hWk hKeep hkt' ?_ a d ?_
  · intro hf
    obtain ⟨E, hEb, ⟨t, htf, ht⟩, ρ, hρf, hρ⟩ :=
      full_source_sampled_before_freeze_of_service hv hnc hh.healthy hnet hb hC hQg
        hL hf hc hjz hlt hq hqe hWt hWr
    obtain ⟨u, hu, huB⟩ := block_entry_of_early_cut hv (emittedAt_lt_length hv hc) hkj hWk
    have huA : (eraseBlock W, u) ∈ A.blocks := by
      rcases hKeep _ huB with h | h
      · exact h
      · rwa [blocks_erased hv _ j _ huB] at h
    have htA := hEnv _ ht
    have hρA := hObs _ hρ
    have huf := hu.trans_lt hkt'
    have htf' := htf.trans_eq hfreeze.symm
    refine ⟨⟨E, ⟨t, htA⟩, hEb, ρ, hρA⟩, ?_, ?_⟩
    · simp only [State.targetStamp, ↓reduceIte, max_lt_iff]
      exact ⟨stamp_lt_of_entry huA rfl huf,
        stamp_lt_of_entry htA ⟨_, u, huA, rfl, hEb⟩ htf'⟩
    · intro B hB _ hEq
      obtain ⟨-, -, -, -, -, hinj, -⟩ := walkInput_of_head_cast r hv hq hqe
      have hBW : B = eraseBlock W := hinj hB hWt (congrArg Node.root hEq).symm
      subst B
      have hId : (⟨E.slot, E.root, E.payload⟩ : PayloadId) = payloadId (eraseBlock W) := by
        obtain ⟨-, h1, h2, h3⟩ := hEb
        simp only [payloadId, h1, h2, ← h3, id]
      exact Or.inr ⟨⟨(eraseBlock W, u), huA, rfl, huf⟩, (E, t), htA, hEb, htf',
        (⟨E.slot, E.root, E.payload⟩, ρ), hρA, hId, hρf.trans_eq hfreeze.symm⟩
  · unfold WalkInput at hWalk
    rw [hWalk]; exact hd

open Goldilocks Family in
/-- I3 for a resolved effective target: its root is still present or the finalized floor
lies above the effective target. -/
theorem statusFinalCase_warmFloor_eff {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {L : Lock} {n : Nat} (hL : WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) L n)
    (hst : (effTarget r L).status ≠ .pending)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC) (hlt : L.slot < c.slot)
    (hab : BallotAbove r (effTarget r L).root c)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqe : q.emittedHead = some c) :
    (∃ B ∈ q.frame.tree, B.root = (effTarget r L).root) ∨
      RunExtends r (effTarget r L) ⟨q.frame.F.root, .pending⟩ := by
  classical
  by_cases hmem : ∃ P ∈ q.frame.tree, P.root = (effTarget r L).root
  · exact Or.inl hmem
  obtain ⟨P, hP, hPr, T, hT, hTr, hPT⟩ := ballotAbove_iff.mp hab
  obtain ⟨W, hH, -, ⟨k, hkj, hWk, -⟩, hrel⟩ :=
    warmHeldWitnessEff_of_window hh hnet hb hW hg L n hL hst c j hc hjz hlt
  refine Or.inr ?_
  have hs : s₀ ≤ c.slot := by have := hL.2.1; omega
  have hv := hh.clean.1
  have hcoh := honestBlocks_coherent hh.clean
  have hj := emittedAt_lt_length hv hc
  obtain ⟨qc, hqc, hqce, hch⟩ := emittedAt_iff.mp hc
  have hy := (head_cast_sends hv hqc hqce).2.1 ▸ hch
  have hlo : slotStart r s₀ ≤ evtTime r j :=
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hs)
      (by linarith only [r.1.ΔAC_pos])).trans (head_cast_sends hv hq hqe).2.2.1
  obtain ⟨p, -, hfr, hV⟩ := fgAtCast_of_frameWindow hv hW hh.clean hH
    hh.healthy.certsAgree hq hqe hy hlo hjz
  let st := fgBeforeCall r (r.2.key c.signer) j p
  have hr := reachable_fgBeforeCall (r := r) (r.2.key c.signer) j p
  have hsub : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hj hy
  have hWs : W ∈ st.tree := (fgBeforeCall_tree_bounds _ j p).1 (fg_blocks_mono hv _ hkj hWk)
  have hFW := (hV hWs).2.1
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, ⟨self, em, hem, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hqe
  obtain ⟨D, hD, hDr⟩ := tryHead_target_root A q.frame q.time self
    (cast_frame_F_mem r hv hq hqe) em hem c hm
  rw [hfr] at hD
  obtain ⟨D₀, ⟨hD₀, hFD⟩, hD₀r⟩ := hD
  have hTD : T = D₀ := hcoh.1 hT (hsub hD₀)
    (hTr.trans ((congrArg (fun X : Beacon _ => X.root) hD₀r).trans hDr).symm)
  subst T
  have hPD : st.Anc P D₀ := ProtocolBlocks.anc_of_anc_universe hr hcoh hsub hPT hD₀
  have hPs : P ∈ st.tree := anc_mem_left hPD hD₀
  have hnotFP : ¬ st.Anc st.F P := fun hFP =>
    hmem ⟨eraseBlock P, hfr ▸ ⟨P, ⟨hPs, hFP⟩, rfl⟩, hPr⟩
  have hPF := (Goldilocks.Anc.total (Store.accepted_tree _ _ _ _ hr).2.1 hPD hFD).resolve_right
    hnotFP
  have hltPF : P.slot < st.F.slot := (hPF.mono hsub).slot_le hcoh |>.2
    (fun he => hnotFP (he ▸ .refl))
  rcases hrel.symm with hWr | hline
  · have hWP := hcoh.1 (hsub hWs) hP (hWr.trans hPr.symm)
    exact (hltPF.not_ge (hWP ▸ (hFW.slot_le hcoh).1)).elim
  rw [hfr]
  change RunExtends r (effTarget r L) ⟨st.F.root, .pending⟩
  exact olderFast_statusThroughFloor hh.clean hP hPr (hsub hWs) hltPF hFW
    (nodesComparable_iff.mpr (Or.inl hline))

end Consensus.EpbsGoldilocks

end
