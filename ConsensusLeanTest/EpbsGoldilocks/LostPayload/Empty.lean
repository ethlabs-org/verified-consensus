module
public import ConsensusLeanTest.EpbsGoldilocks.LostPayload.Count
import ConsensusLeanTest.EpbsGoldilocks.LostPayload.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadHeadReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticBase
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RelayDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A late payload: the next block binds EMPTY

`lost_payload`: an honest builder releases its payload in a synchronous run without faulty
validators, the next proposer holds it when it proposes, and its block binds the parent EMPTY.

The builder of the run waits for votes before it releases (`eager` is false, `builderDelay` is `Δ`),
as the release rule for the bid of another validator allows. That costs one more message delay. A
builder that releases on receipt of the block (`eager`), or a proposer that builds its own payload,
sends the envelope at least one delay earlier, and then it would arrive before the payload vote. No
theorem here shows that case.

Nobody submits a transaction in this run, so the payload is empty and no transaction is lost: what
is lost is the payload's place in the chain. The only member of the payload committee is also the
proposer. Nothing is said about what nodes read after slot 2. -/

namespace Consensus.EpbsGoldilocks.LostPayload
open Family Model

variable {Δ d : Time} {hΔ : 0 < Δ} {i j : Nat} {B C : Beacon 4}

/-- **The proposal of slot 2 binds its parent, the block of slot 1, EMPTY.** -/
theorem SlotOne.empty (h : SlotOne hΔ d i B) (hd : 0 ≤ d) (hdΔ : d < Δ) (h1 : 1 < Δ)
    (h2 : 2 * Δ ≤ 3 * d) (hC : HonestProposal (R hΔ d) j C) (hp : C.proposer = 0)
    (hCs : C.slot = 2) (hpar : C.parent = some B.root) : C.acPayload.parentPayload = none := by
  classical
  have hv : (epbsSystem (par Δ) (Fin 4)).Valid (R hΔ d) := valid hd
  obtain ⟨-, qp, hqp, -, hk, -, -⟩ := proposed_walk_read hC.1 (by omega)
  have hw := proposed_read_walk (R hΔ d) (s := 1) hCs hC.1 hqp hk
  have hkey : (R hΔ d).2.key C.proposer = 0 := by
    change (run hΔ d).key _ = _; rw [run_key, hp]; rfl
  rw [hkey] at hw
  have hj : (R hΔ d).2.events[j]? =
      some (.tick 0 (4 * (R hΔ d).1.ΔAC * ((1 + 1 : Nat) : Time))) := by
    have := hC.1.1
    rwa [hkey, hCs] at this
  have hjl := (List.getElem?_eq_some_iff.1 hj).1
  have ht8 : 4 * (R hΔ d).1.ΔAC * ((1 + 1 : Nat) : Time) = 8 * Δ := by
    change 4 * Δ * _ = _; push_cast; ring
  obtain ⟨hls, hch⟩ := Family.lockSlot_proposalRead (R hΔ d) hv rfl hj
  have hfg := proposalRead_fg_eq_atCut (R hΔ d) 0 j 1
  have hslot := Family.slot_slotStart (proposalRead (par Δ) (R hΔ d) j 0
    (4 * (R hΔ d).1.ΔAC * ((1 + 1 : Nat) : Time))) 1
  have hptc := Family.proposalRead_sub_ptc hv hj
  have hheads := proposalRead_heads_sub_next hv hj
  obtain ⟨-, -, -, -, hpar', hpp⟩ := hw
  change (proposalRead (par Δ) (R hΔ d) j 0
    (4 * (R hΔ d).1.ΔAC * ((1 + 1 : Nat) : Time))).node.fg = _ at hfg
  generalize proposalRead (par Δ) (R hΔ d) j 0
    (4 * (R hΔ d).1.ΔAC * ((1 + 1 : Nat) : Time)) = L at *
  have hH : ∀ D ∈ L.node.fg.tree, eraseBlock D ∈ HonestBlocks (R hΔ d) := fun D hD =>
    (store_honest_erased hv (v := 0) ⟨hjl.le, honest _ _⟩ (hfg ▸ hD)).1
  have hinj := honestBlocks_root_inj (cleanRun (hΔ := hΔ) hd)
  have hBH := honestProposal_mem_honestBlocks hv clean h.proposal
    (by rw [h.slot]; exact Nat.one_pos)
  obtain ⟨hT, hlock⟩ := AC.lockSlot_iff.1 hls
  rw [hpp]
  refine ite_eq_right ?_
  obtain ⟨-, -, -, hFm⟩ := blockCorrespondence_iff.1 (blockCorrespondence_atCut (R hΔ d) 0 j)
  rw [← hfg] at hFm
  have hF : (eraseFrame (Goldilocks.Node.frame L.node)).F ∈
      (eraseFrame (Goldilocks.Node.frame L.node)).tree := ⟨_, ⟨hFm, .refl⟩, rfl⟩
  have hsub : (eraseFrame (Goldilocks.Node.frame L.node)).tree ⊆ eraseBlock '' L.node.fg.tree :=
    Set.image_mono fun D hD => hD.1
  -- the walk ends at the block of slot 1
  obtain ⟨X, hX, hXr⟩ := walk_root_mem (eraseState L.node.ac)
    (eraseFrame (Goldilocks.Node.frame L.node))
    (4 * (R hΔ d).1.ΔAC * ((1 + 1 : Nat) : Time)) hF true (sp := Family.params L)
  have hbr := (AC.beacon_spec (sp := Family.params L) _ ⟨X, hX, hXr⟩).2
  have hwB : (AC.walk (Family.params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node))
      (4 * (R hΔ d).1.ΔAC * ((1 + 1 : Nat) : Time)) true).2.1.root = B.root :=
    hbr.symm.trans (Option.some.inj (hpar'.symm.trans hpar))
  have hXB : X = B := by
    obtain ⟨D, hD, rfl⟩ := hX
    exact hinj (hH D hD.1) hBH (hXr.trans hwB)
  subst hXB
  -- the votes in the pool are the votes of slot 1, for the block
  have hvotes : ∀ a ∈ ((eraseState L.node.ac).headView
      (eraseFrame (Goldilocks.Node.frame L.node)) X.slot ⊤).held,
      ∃ k, EmittedAt (R hΔ d) a k ∧ a.slot = 1 := by
    intro a ha
    obtain ⟨u, hu, hs⟩ := held_top_iff.1 ha
    obtain ⟨k, -, hk⟩ := pool_ballot_emitted hv hjl (hheads _ hu) (honest _ _)
    exact ⟨k, hk, hs.trans h.slot⟩
  refine walk_not_full hsub ?_ hF hX (hslot.trans (by rw [h.slot])) ?_ ?_ ?_ ?_ ?_ hwB
  · rintro _ ⟨D, hD, rfl⟩ _ ⟨E, hE, rfl⟩ he
    exact hinj (hH D hD) (hH E hE) he
  · rintro _ ⟨D, hD, rfl⟩
    exact (hT D hD).trans h.slot.ge
  · intro l hl hs
    obtain ⟨Y, hY, hYr, hYs⟩ := (hlock l hl).2 hs
    exact ⟨_, ⟨Y, hY, rfl⟩, hYr, hYs.trans_le h.slot.ge⟩
  · intro v hv' w hw' hvw
    obtain ⟨k, hk, hs⟩ := hvotes v hv'
    obtain ⟨k', hk', hs'⟩ := hvotes w hw'
    exact honestEmitsOnce_iff.1 (honestEmitsOnce_of_run hv) v w k k' hk hk' hvw
      (hs.trans hs'.symm)
  · intro v hv'
    obtain ⟨k, hk, hs⟩ := hvotes v hv'
    exact h.votes v k hk hs
  · intro a u ha hy
    refine h.no_yes hd hdΔ h1 h2 (k := j + 1) (fun n hn => ?_) (hptc _ ha) hy
    exact (evtTime_mono hv (Nat.le_of_lt_succ hn) hjl).trans ((evt hj).trans ht8).le

/-- **An honest builder releases its payload, and the next block still binds its parent EMPTY**, in
a synchronous run without faulty validators.

Every message takes `d < Δ`. The votes for the block of slot 1 start `d` after the slot, when the
block arrives, and reach the builder `d` later. The envelope reaches the proposer of slot 2 at the
earliest `3d` after the start of slot 1. With `2Δ ≤ 3d` that is after the payload committee has
voted NO. The proposer of slot 2 holds the envelope when it proposes, and it follows the committee.
`lost_payload_example` is the case `Δ = 9`, `d = 6`. -/
theorem lost_payload (hdΔ : d < Δ) (h2 : 2 * Δ ≤ 3 * d) :
    (epbsSystem (par Δ) (Fin 4)).Valid (R hΔ d) ∧
    ¬ (epbsSystem (par Δ) (Fin 4)).Excuse (R hΔ d) ∧
    (∀ t, (R hΔ d).2.point.faultyAt t = ∅) ∧ (∀ v t, (R hΔ d).1.awake v t = true) ∧
    (R hΔ d).2.log.PSync (R hΔ d).2.point 0 ∧
    ∃ (i j k : Nat) (B C : Beacon 4) (P : Envelope 4),
      HonestProposal (R hΔ d) i B ∧ B.slot = 1 ∧ HonestProposal (R hΔ d) j C ∧ C.slot = 2 ∧
      -- the builder of `B` is not its proposer, and releases the payload in time
      B.acPayload.bid.builder ≠ B.proposer ∧ P.Binds B id ∧
      (∃ o ∈ (R hΔ d).2.releasesAt k, o.msg = .data (.ac (.envelope P))) ∧
      (R hΔ d).2.SendsAt ((R hΔ d).2.key P.signer) k (evtTime (R hΔ d) k) ∧
      evtTime (R hΔ d) k ≤ 6 * Δ ∧
      -- the proposer of `C` holds it, and `C` builds on `B` without its payload
      (Reads.atCut (R hΔ d) ((R hΔ d).2.key C.proposer) j).node.ac.holds P ∧
      C.parent = some B.root ∧ C.acPayload.parentPayload = none := by
  have hd : 0 ≤ d := by linarith
  have h1 : 1 < Δ := by have := Int.add_one_le_of_lt hdΔ; linarith
  have hv : (epbsSystem (par Δ) (Fin 4)).Valid (R hΔ d) := valid hd
  have hkey : ∀ v : Fin 4, (R hΔ d).2.key v = v := fun v => by
    change (run hΔ d).key _ = _; rw [run_key]; rfl
  obtain ⟨i, B, h⟩ := slotOne (hΔ := hΔ) hd hdΔ h1
  obtain ⟨j, C, hC, hCp, hCs⟩ := proposes (hΔ := hΔ) hd Nat.two_pos (by decide)
  have hpar := (chain hd hdΔ h1 h.proposal h.slot hC hCs).2
  obtain ⟨hu0, -, -⟩ := external hd hdΔ h1 h.proposal h.proposer h.slot
  obtain ⟨k, P, hk6, hse, hPs, ho, hok⟩ := h.released hd hdΔ h1
  have hkl : k < (run hΔ d).events.length := by
    obtain ⟨e, he, -⟩ := hse.exists_event
    exact (List.getElem?_eq_some_iff.1 he).1
  have hroot : P.root = B.root := by
    obtain ⟨-, B', t, hB', hsl, hr, -⟩ := hok
    obtain ⟨D, hD, hDe⟩ := (blockCorrespondence_iff.1
      (blockCorrespondence_atCut (R hΔ d) B.acPayload.bid.builder (k + 1))).2.1 B' t hB'
    have hDB := (slot_one hd h.proposal h.slot hkl hD
      ((congrArg Goldilocks.Block.slot hDe).trans (hsl.trans hPs))).1
    rw [← hr, ← hDe, hDB]; rfl
  obtain ⟨hbind, -, hlate⟩ := h.envelope_late hd hdΔ h1 hkl hok hroot
  have hsig : P.signer = B.acPayload.bid.builder := hbind.1
  obtain ⟨n, hn, hcall⟩ := called hd hdΔ h1 (w := 0) (u := B.acPayload.bid.builder) hu0
    (Or.inr ⟨P, rfl⟩) (hkey _) ⟨k, hse, ho⟩ (by change _ = Auth.signed P.signer _; rw [hsig]; rfl)
    (by linarith) (by linarith)
  refine ⟨hv, clean, run_faulty, fun _ _ => rfl, sync hd hdΔ h1, i, j, k, B, C, P, h.proposal,
    h.slot, hC, hCs,
    by rw [h.proposer]; exact hu0, hbind, ⟨_, ho, rfl⟩, by rw [hkey, hsig]; exact hse, hk6, ?_,
    hpar, h.empty hd hdΔ h1 h2 hC hCp hCs hpar⟩
  rw [hkey, hCp]
  obtain ⟨ℓ, ⟨hnl, e, he, hc⟩, hcase⟩ := hcall
  have hE : EnvEntry P e := envEntry_iff.2 ⟨ℓ, hc, hcase⟩
  have hjC := hC.1.1
  have hjl := (List.getElem?_eq_some_iff.1 hjC).1
  have hnj : n < j := lt_of_evt hd hnl (by
    rw [proposed_time hC.1, hCs]
    change _ < 4 * Δ * ((2 : Nat) : Time)
    push_cast; linarith)
  obtain ⟨u, hu⟩ := (((sends_of_entry he fun h => h.env P hE).frame hv).ehit P e he
    hE).resolve_right (by
      obtain ⟨⟨-, o, -, it, -, -, hBi⟩, -⟩ := h.proposal
      have hr : B.root = Wire.taggedRoot (par Δ).genesisRoot ((R hΔ d).2.hash it) :=
        congrArg Goldilocks.Block.root hBi
      rw [hroot, hr]
      exact taggedRoot_ne _ _)
  exact ⟨u, envelope_mono (run hΔ d) (valid hd) 0 hnj hjl.le hu⟩

/-- The run for `Δ = 9` and `d = 6`. -/
theorem lost_payload_example :
    let r := R (Δ := 9) (by decide) 6
    (epbsSystem (par 9) (Fin 4)).Valid r ∧ ¬ (epbsSystem (par 9) (Fin 4)).Excuse r ∧
    (∀ t, r.2.point.faultyAt t = ∅) ∧ (∀ v t, r.1.awake v t = true) ∧
    r.2.log.PSync r.2.point 0 ∧
    ∃ (i j k : Nat) (B C : Beacon 4) (P : Envelope 4),
      HonestProposal r i B ∧ B.slot = 1 ∧ HonestProposal r j C ∧ C.slot = 2 ∧
      B.acPayload.bid.builder ≠ B.proposer ∧ P.Binds B id ∧
      (∃ o ∈ r.2.releasesAt k, o.msg = .data (.ac (.envelope P))) ∧
      r.2.SendsAt (r.2.key P.signer) k (evtTime r k) ∧ evtTime r k ≤ 54 ∧
      (Reads.atCut r (r.2.key C.proposer) j).node.ac.holds P ∧
      C.parent = some B.root ∧ C.acPayload.parentPayload = none :=
  lost_payload (Δ := 9) (hΔ := by decide) (d := 6) (by decide) (by decide)

end Consensus.EpbsGoldilocks.LostPayload
end
