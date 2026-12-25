module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Majority
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Voter
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Ballots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PoolTrace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # What a voter of the next slot holds about the payload

The YES votes of the honest members leave at `t + 2Δ`, so every voter of the next slot that the
network serves has them before the freeze at `t + 3Δ` (`yes_in_pool`), and an honest member has no
other vote for the slot there. A seat with a vote in the pool is faulty or sent one
(`voter_of_pool`). -/

namespace Consensus.EpbsGoldilocks
open Family AC Model

section Kept

variable {ep : EpbsParams}

/-- `P0`'s PTC pool is kept, and every other entry is stamped `T`. -/
private def PtcKept {p : Public} (P0 : Local ep p) (T : Time) (L : Local ep p) : Prop :=
  (∀ x ∈ P0.node.ac.ptc, x ∈ L.node.ac.ptc) ∧ ∀ x ∈ L.node.ac.ptc, x ∈ P0.node.ac.ptc ∨ x.2 = T

/-- **`PtcKept` lifts through node steps whose calls are at `T`.** -/
private theorem ptcKept_step {p : Public} (P0 : Local ep p) (T : Time)
    (ok : Wire.Object p.n → Prop) :
    NodeStepOn ok (fun τ => τ = T) (PtcKept P0 T) := by
  have acStep : ∀ (L : Local ep p) (nd : Goldilocks.NodeState (epbsAC (params L))) (τ : Time)
      (c : (epbsAC (params L)).Call), c ≠ .restart → τ = T →
      PtcKept P0 T {L with node := nd} →
      PtcKept P0 T {L with node := (Goldilocks.Node.acCall L.key nd τ c).1} := by
    intro L nd τ c hc hτ hq
    obtain ⟨hg, hn⟩ := ptc_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
    refine ⟨fun x hx => hg x (hq.1 x hx), fun x hx => ?_⟩
    by_cases hx' : x ∈ nd.ac.ptc
    · exact hq.2 x hx'
    · exact Or.inr ((hn x hx hx').1.trans hτ)
  refine ⟨fun L U _ _ hq _ hn => ?_, fun L U _ _ hq _ _ hac => ?_,
    fun L m _ _ hq hG _ => acStep L L.node L.time (.message m) nofun hG hq,
    fun L B _ _ hq hG _ => ?_,
    fun L a _ _ hq _ => hq,
    fun L t _ _ hq hG => acStep L L.node t .tick nofun hG hq⟩
  · unfold PtcKept; rw [hn]; exact hq
  · obtain ⟨tal, dec, rcp, inp, blk, ha⟩ := hac
    unfold PtcKept; rw [ha]; exact hq
  · unfold Goldilocks.Node.onBlock
    split
    · exact hq
    split
    · exact hq
    rename_i fg' _
    exact acStep L {L.node with fg := fg'} L.time (.block B) nofun hG hq


end Kept

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A payload vote stamped before an event was in the pool before it. -/
private theorem ptc_old (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {x : PtcVote (Fintype.card V) × Time} (hx : x ∈ (Reads.atCut r y (j + 1)).node.ac.ptc)
    (ht : x.2 < evtTime r j) : x ∈ (Reads.atCut r y j).node.ac.ptc := by
  by_contra hxn
  rcases event_cases r y j with ⟨h, -⟩ | hs | ⟨w, he⟩
  · exact hxn (h ▸ hx)
  · have := ((Family.nodeStepOn_succ_exact r hv (ptcKept_step (Reads.atCut r y j) (evtTime r j) _) y
      j (fun _ he _ => (evtTime_of_getElem he).symm) hs.not_restart
      ⟨fun _ h => h, fun _ h => .inl h⟩).2 x hx).resolve_left hxn
    exact absurd this ht.ne
  · rw [show (Reads.atCut r y (j + 1)).node.ac.ptc = (Reads.atCut r y j).node.ac.ptc by
      rw [(Compat.atCut_succ_restart he).2]; rfl] at hx
    exact hxn hx

/-- **An honest member has only its YES in the pool of a next-slot voter.** -/
theorem yes_only (hv : (epbsSystem ep V).Valid r) {B : Beacon (Fintype.card V)} {y : V} {j : Nat}
    (hj : j < r.2.events.length)
    (ht : evtTime r j ≤ 4 * r.1.ΔAC * B.slot + 5 * r.1.ΔAC) {k : Fin (Fintype.card V)}
    (hk : k ∈ payloadYes r B) :
    ∀ e ∈ (Reads.atCut r y (j + 1)).node.ac.ptc, e.1.slot = B.slot → e.1.signer = k →
      e.1 = yesBallot B k := by
  classical
  rintro ⟨w, u⟩ he hs rfl
  obtain ⟨-, hh, i, hi, hsa⟩ := mem_payloadYes.1 hk
  have hΔ := r.1.ΔAC_pos
  obtain ⟨n, -, h1⟩ := votesAt_of_pool hv he hj fun hf => hh (r.2.point.faultyAt_mono ht hf)
  obtain ⟨m, -, h2⟩ := votesAt_of_call hv (msgCallAt_of_sendOrAdmit hv hsa)
    fun hf => hh (r.2.point.faultyAt_mono (by rw [hi]; linarith) hf)
  exact h1.unique hv h2 hs

/-- **The YES of an honest member is in the pool of a next-slot voter before the freeze.** -/
theorem yes_in_pool (hv : (epbsSystem ep V).Valid r) {g b : Time} (svc : ACService r g b)
    {B : Beacon (Fintype.card V)} (hg : g ≤ 4 * r.1.ΔAC * B.slot)
    {a : HeadVote (Fintype.card V)} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j) (ha : q.emittedHead = some a)
    (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j)) (hs : a.slot = B.slot + 1)
    (hjb : evtTime r j ≤ b) {k : Fin (Fintype.card V)} (hk : k ∈ payloadYes r B) :
    ∃ u < 4 * r.1.ΔAC * B.slot + 3 * r.1.ΔAC,
      (yesBallot B k, u) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.ptc := by
  classical
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hsend, hjt, hlo, hhi⟩ := head_cast_sends hv hq ha
  have hjl := hsend.2.1
  have hcast : EmittedAt r a j := emittedAt_iff.2 ⟨q, hq, ha, hjt ▸ hy⟩
  have hsB : (a.slot : Time) = B.slot + 1 := by rw [hs]; push_cast; ring
  rw [hsB] at hlo hhi
  obtain ⟨-, hh, i, hi, hsa⟩ := mem_payloadYes.1 hk
  have hhi' : r.2.point.HonestAt (r.2.key k) (evtTime r i) :=
    fun hf => hh (r.2.point.faultyAt_mono (by rw [hi]; linarith) hf)
  obtain ⟨W, -, -, -, -, p, e, ℓ, he, hcut, -, hjoin, hdelta, -⟩ :=
    nextSlot_voter_pool hv svc hq ha (hjt ▸ hy)
  have hem := List.mem_of_getElem? he
  -- the network has served the vote before the freeze
  have hdl : ∀ n ≤ j, deadline r (r.2.key a.signer) n (max (evtTime r i) g) r.1.ΔAC ≤
      4 * r.1.ΔAC * B.slot + 3 * r.1.ΔAC := by
    intro n hn
    have hrs := head_cast_restarts hv hq ha
    rw [hs, Nat.add_sub_cancel] at hrs
    have h1 := Family.deadline_le (τ := max (evtTime r i) g) (δ := r.1.ΔAC)
      fun m hm => hrs m (hm.trans hn)
    have h2 : max (max (evtTime r i) g) (4 * r.1.ΔAC * B.slot) ≤
        4 * r.1.ΔAC * B.slot + 2 * r.1.ΔAC :=
      max_le (max_le hi.le (by linarith)) (by linarith)
    linarith
  have hd := hdl j le_rfl
  have hdj : 4 * r.1.ΔAC * B.slot + 3 * r.1.ΔAC < evtTime r j := by linarith
  obtain ⟨use, huse, k', p', e', hearl, he', -, hlt, hkeep⟩ := svc.message _ i _ hhi' hsa _ j p e ℓ
    hy he hcut ((hd.trans hdj.le).trans hjb) (hd.trans hdj.le)
  obtain rfl : use = e := Option.some.inj (huse.symm.trans he)
  obtain ⟨A, hkind, hslot, -, -, -, hWI, -⟩ := walkInput_of_head_cast r hv hq ha
  have hqs : q.slot = B.slot := by
    have h : (Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time - 1 = q.slot :=
      congrArg Tally.slot (List.cons.inj hWI).1
    rw [← h, ← hslot, hs, Nat.add_sub_cancel]
  have hret := hkeep ⟨ℓ, hcut, hjoin, q, tallyDelta_eq use ▸ hdelta, Or.inr hkind, hqs, by
    rw [hjt, ← hslot, hs]⟩
  set d := deadline r (r.2.key a.signer) k' (max (evtTime r i) g) r.1.ΔAC
  have hdf : d ≤ 4 * r.1.ΔAC * B.slot + 3 * r.1.ΔAC :=
    hdl k' (hearl.elim (fun h => h.le) fun h => h.1.le)
  -- an entry of the pool of the call is one of the cut before the event
  have hsub : ∀ x ∈ use.acPre.ptc, x ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.ac.ptc := by
    intro x hx
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hem hcut
    have hnr : ℓ.call ≠ .restart := by
      intro h
      rw [h] at hstep
      have ht : use.acPost.tallies = use.acPre.tallies :=
        (congrArg (fun z => z.1.tallies) hstep).symm
      rw [tallyDelta_eq, ht, Nat.sub_self, List.take_zero] at hdelta
      cases hdelta
    have := (ptc_step use.acPre ℓ.frame (evtTime r j) self ℓ.call hnr).1 x hx
    rw [hstep] at this
    exact (entry_pools_cut hv _ hem).2.1 x this
  have only {w : PtcVote (Fintype.card V)}
      (hw : w ∈ (use.acPre.ptc.filter fun e => e.2 < d).map Prod.fst) (hws : w.slot = B.slot)
      (hwk : w.signer = k) : w = yesBallot B k ∧ ∃ u < d, (w, u) ∈ use.acPre.ptc := by
    obtain ⟨⟨w', u⟩, hx, rfl⟩ := List.mem_map.1 hw
    obtain ⟨hx, hu⟩ := List.mem_filter.1 hx
    exact ⟨yes_only hv hjl (by linarith) hk _ (hsub _ hx) hws hwk, u, of_decide_eq_true hu, hx⟩
  have hmem : ∃ u < d, (yesBallot B k, u) ∈ use.acPre.ptc := by
    rcases hret with h | ⟨w, hw, w', hw', hne, h1, h2, h3, h4⟩
    · exact (only h rfl rfl).2
    · exact absurd ((only hw h1 h3).1.trans (only hw' h2 h4).1.symm) hne
  obtain ⟨u, hu, hx⟩ := hmem
  exact ⟨u, hu.trans_le hdf, ptc_old hv (hsub _ hx) ((hu.trans_le hdf).trans hdj)⟩

/-- **A seat with a payload vote in the pool of a next-slot voter is one that votes.** -/
theorem voter_of_pool (hv : (epbsSystem ep V).Valid r) {B : Beacon (Fintype.card V)} {y : V}
    {j : Nat} (hj : j < r.2.events.length)
    (ht : evtTime r j ≤ 4 * r.1.ΔAC * B.slot + 5 * r.1.ΔAC) :
    ∀ e ∈ (Reads.atCut r y (j + 1)).node.ac.ptc, e.1.slot = B.slot →
      e.1.signer ∈ payloadVoters r B := by
  classical
  rintro ⟨w, u⟩ he hs
  by_cases hh : r.2.point.HonestAt (r.2.key w.signer) (evtTime r j)
  · obtain ⟨i, -, h⟩ := votesAt_of_pool hv he hj hh
    have hsel := h.selected
    rw [show r.2.ownKey (r.2.key w.signer) = w.signer from r.2.key.symm_apply_apply _] at hsel
    exact mem_payloadVoters.2 ⟨hs ▸ hsel, Or.inr ⟨i, w, h.sent hv, rfl, hs⟩⟩
  · refine mem_payloadVoters.2 ⟨?_, Or.inl fun h => hh fun hf => h (r.2.point.faultyAt_mono ht hf)⟩
    exact hs ▸ selected_of_pool hv he

end Consensus.EpbsGoldilocks

end
