module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowPendingAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowProposerSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Later honest ballots extend every written lock of a warm window**, slow only if held: the
joint induction of the beacon line and the target (`runExtends_of_writtenAnyIH`), with the PENDING
walk anchor from the holding evidence of the individual source and the status step from the
window. -/
theorem writtenAnyHeld_carry_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) :
    ∀ l n, WrittenAnyHeld r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n → ∀ a j,
      EmittedAt r a j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC → l.slot < a.slot →
      BallotAbove r l.target.root a ∧ RunExtends r l.target a.target := by
  intro l n hl a j ha hjz hs
  let _ : Nonempty V := ⟨r.2.key a.signer⟩
  let σ := s₀ + ep.k
  let z := slotStart r N + 2 * r.1.ΔAC
  obtain ⟨hσ1, hgσ, -, hCH⟩ := windowFloor_at hh hg (Nat.le_add_right s₀ ep.k)
  have hlo : slotStart r s₀ ≤ slotStart r σ := mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr (Nat.le_add_right s₀ ep.k)) (by have := r.1.ΔAC_pos; positivity)
  have hQ : ∀ l n, WrittenAnyHeld r σ z l n → WrittenAny r σ z l n := fun _ _ h => h.1
  have hAnc : ConfAnchorPendingNode r z (WrittenAnyHeld r σ z) := by
    rw [confAnchorPendingNode_iff]
    rintro L m hL P hP hPr b i he hi hlt - hprior - q hq hqa aq dq hd hF
    exact pendingAnchor_of_writtenAnyHeld hh hnet hb hg hL hP hPr he hi hlt hprior hq hqa hd hF
  exact runExtends_of_writtenAnyIH hh.clean.1 hh.clean.2 hnet hb hh.healthy hCH hσ1 hgσ hQ
    (fgAtCast_of_writtenAny hh.clean.1 hh.clean.2 hW hh.clean
      hh.healthy.certsAgree hnet hb hh.healthy hCH hσ1 hgσ hlo le_rfl hQ)
    (confWalkDomainPending_of_writtenAny_warm hh hnet hb hW hCH hσ1 hgσ hlo le_rfl hQ) hAnc
    (statusCarryStepIH_of_writtenAny_warm hh hnet hb hW hg hQ
      (statusAnchorInputIH_writtenAnyHeld hh hnet hb hW hg)) l n hl a j ha hjz hs

/-- Fast lock carry from an honest logged pre-state in a served warm window, without a seed. -/
theorem windowFastCarry_of_window_warm {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} : WindowFastCarry r g b s₀ N M top J := by
  apply windowFastCarry_of_proposerCover
  apply windowProposerCoverSupply_of_ballotAncestry
  intro hh hn _ hb hW hg hNb y j p e hy he hjw hjhi l hl hf hs
    P hP hPr w k q e' ℓ hw he' hcut hcall hk hkN _ hviable s hslot
  let z := slotStart r N + 2 * r.1.ΔAC
  let sj := (Family.params (Reads.atCut r y j)).slot (evtTime r j)
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have hjlen := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hj0 : 0 ≤ evtTime r j := by
    rw [evtTime_of_getElem (List.getElem?_eq_getElem hjlen)]
    exact (hv.in_horizon _ (List.getElem_mem hjlen)).1
  have hsj : s₀ + 2 * ep.k ≤ sj := by
    exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j))
      hj0 (↑(s₀ + 2 * ep.k) : Int)).mp hjw
  obtain ⟨_, ht0, _, _, _⟩ := proposal_call_read he' hcut hcall
  have hsk : sj + 2 ≤ s + 1 := by
    rw [← hslot]
    exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r w k))
      ht0.le (↑(sj + 2) : Int)).mp hk
  obtain ⟨v, i, t, x, hwr, _⟩ := entry_fastLock_writer hv hy he hl hf
  have hlts := slotStart_le_of_writtenBy hv hwr
  have hij := (writtenBy_iff.mp hwr).1
  have hlj : l.slot ≤ sj := by
    exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j))
      hj0 (l.slot : Int)).mp (hlts.trans (cutTime_le hv (by omega) hjlen))
  change sj ≤ l.slot + 2 at hs
  have hKz : evtTime r k ≤ z := by dsimp [z]; linarith only [hkN, hΔ]
  have hn' : NetService r g z :=
    ⟨fun x i m hx hm y j hy hc hj => hn.message x i m hx hm y j hy hc (hj.trans hNb),
      fun x i B hx hB y j hy hc hj => hn.block x i B hx hB y j hy hc (hj.trans hNb),
      fun x i a hx ha y j hy hc hj => hn.signedRow x i a hx ha y j hy hc (hj.trans hNb)⟩
  have hWritten : WrittenAnyHeld r (s₀ + ep.k) z l (j + 1) :=
    ⟨writtenAny_of_writtenLock (writtenLock_of_entry hv hy he hl hf (by omega) hjhi),
      fun h => by simp [hf] at h⟩
  have hAbove : ∀ a i, EmittedAt r a i → a.slot = s → r.2.cutTime (i + 1) ≤ z →
      RunExtends r ⟨P.root, .pending⟩ a.target := by
    intro a i ha has hi
    rw [hPr]
    exact runExtends_pending_of_ballotAbove hv hnc
      (writtenAnyHeld_carry_warm hh hn' (hNb.trans hb) hW hg l (j + 1) hWritten
        a i ha hi (by omega)).1
  refine ⟨fun a i ha has hi => hAbove a i ha has (hi.trans hKz), ?_⟩
  intro a i ha has _ D hD hDr
  have hti : evtTime r i ≤ z := by
    have ht := (emittedAt_time hv ha).2
    rw [has] at ht
    have hstart : slotStart r (s + 1) ≤ evtTime r k :=
      (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r w k)) ht0.le
        (↑(s + 1) : Int)).mpr (by exact_mod_cast hslot.ge)
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hstart
    change evtTime r i ≤ 4 * r.1.ΔAC * s + r.1.ΔAC at ht
    linarith only [hstart, ht, hKz, hΔ]
  have hcoh := honestBlocks_coherent hh.1
  obtain ⟨B, -, hE⟩ := runExtends_iff.mp (hAbove a i ha has hti)
  obtain ⟨D', hD', hr, hPD⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B, ∅⟩) hcoh.1 hP hE
  obtain rfl : D' = D := hcoh.1 hD' hD (hr.trans hDr.symm)
  have hframe := acCall_frame_eq_replay he' hcut
  have hq := (List.getElem?_eq_some_iff.mp he').1
  have hsub := fgBeforeCall_honestBlocks hv (isCall_of_log_index hq).1 hw (p := q)
  have hFP := hframe ▸ hviable.2.1
  have hF := (fgBeforeCall_mono (r := r) w k (Nat.zero_le q)).2
  have hF' : Anc (HonestBlocks r) (Reads.atCut r w k).node.fg.F (fgBeforeCall r w k q).F :=
    Anc.mono hsub hF
  exact hF'.trans ((Anc.mono (fun _ h => hsub h.1) hFP).trans hPD)

end Consensus.EpbsGoldilocks

end
