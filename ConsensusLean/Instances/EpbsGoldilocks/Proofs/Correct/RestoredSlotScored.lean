module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

/-! # The previous slot's ballots and the restored caster's voter pool -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

section Cast

variable {r : (epbsSystem ep V).Run}

open Classical in
theorem restored_cast_prev_retained (hv : (epbsSystem ep V).Valid r) {b₁ : Time}
    (post : PostStopService r b₁) {y x : V} {i p j : Nat} {v a : HeadVote (Fintype.card V)}
    (cast : HonestHeadAt r y i p v) (slot : v.slot = a.slot + 1)
    (restore : b₁ ≤ 4 * r.1.ΔAC * a.slot + r.1.ΔAC)
    (honest : r.2.point.HonestAt x (evtTime r j)) (sent : SendOrAdmitAt r x j (.head a))
    (timeout : evtTime r j ≤ 4 * r.1.ΔAC * a.slot + r.1.ΔAC)
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    (he : (eventLog r y i)[p]? = some e) (huse : Consumes e (evtTime r i) (.head a)) :
    RetainedBefore e.acPre (.head a) (4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC) := by
  obtain ⟨use, huse', k, _, _, hki, _, _, _, keep⟩ :=
    restored_cast_prev_served hv post cast slot restore honest sent timeout
  obtain rfl := Option.some.inj (huse'.symm.trans he)
  have hki' : k ≤ i := hki.elim Nat.le_of_lt (fun h => h.1.le)
  obtain ⟨q, hq, hvq, _⟩ := tally_of_honestHeadAt hv cast
  have hr := head_cast_restarts hv hq hvq
  rw [slot, Nat.add_sub_cancel] at hr
  have hd := Family.deadline_le (τ := max (evtTime r j) b₁) (δ := r.1.ΔAC)
    (fun l hl hR => hr l (hl.trans hki') hR)
  have hm : max (max (evtTime r j) b₁) (4 * r.1.ΔAC * a.slot) ≤
      4 * r.1.ΔAC * a.slot + r.1.ΔAC :=
    max_le (max_le timeout restore) (le_add_of_nonneg_right r.1.ΔAC_pos.le)
  have hf : deadline r y k (max (evtTime r j) b₁) r.1.ΔAC <
      4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := by linarith [r.1.ΔAC_pos]
  have hh := keep huse
  change Pool.counts (use.acPre.heads.filter fun z => decide
    (z.2 < deadline r y k (max (evtTime r j) b₁) r.1.ΔAC)) a at hh
  change Pool.counts (use.acPre.heads.filter fun z => decide
    (z.2 < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)) a
  exact AC.counts_mono hh fun z hz =>
    let hm := List.mem_filter.mp hz
    List.mem_filter.mpr ⟨hm.1, decide_eq_true ((of_decide_eq_true hm.2).trans hf)⟩

open Classical in
theorem restored_cast_prev_holder (hv : (epbsSystem ep V).Valid r)
    {v : HeadVote (Fintype.card V)} {i s : Nat} (cast : EmittedAt r v i)
    (slot : v.slot = s + 1) (hs : 1 ≤ s) {k : Fin (Fintype.card V)}
    (hk : k ∈ r.2.sel (.c1 s)) :
    let d := evtTime r i
    let η := (8 * (ep.k : Time) + 6) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    r.2.key k ∈ (r.2.point.retain d).readyAt c d →
    ∃ j a, j < i ∧ a.signer = k ∧ a.slot = s ∧ EmittedAt r a j ∧
      evtTime r j ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := by
  intro d η c ready
  let Δ := r.1.ΔAC
  let u := 4 * Δ * s + Δ
  obtain ⟨lo, hi⟩ := emittedAt_time hv cast
  change 4 * Δ * v.slot ≤ d at lo
  change d ≤ 4 * Δ * v.slot + Δ at hi
  rw [slot] at lo hi
  push_cast at lo hi
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hud : u < d := by dsimp only [u]; linarith
  obtain ⟨q, hq, hvq, _⟩ := emittedAt_iff.mp cast
  have len := (head_cast_sends hv hq hvq).1.2.1
  let laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have horizon : d ≤ r.2.horizon := laws.cutTime_le_horizon (i + 1) len
  obtain ⟨hon, awake⟩ := (Finset.mem_filter.mp ready).2
  have huh : r.2.point.HonestAt (r.2.key k) u :=
    fun hf => hon (r.2.point.faultyAt_mono hud.le hf)
  have hs' : ((s - 1 : Nat) : Time) = (s : Time) - 1 := by
    exact_mod_cast (Int.natCast_sub hs : ((s - 1 : Nat) : Int) = (s : Int) - 1)
  have look : max 0 (d - c - 1) ≤ 4 * Δ * (s - 1 : Nat) := by
    have hc : η - 1 ≤ c := le_max_right _ _
    have hep : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    have hη : 10 * Δ ≤ η := by
      change 10 * Δ ≤ (8 * (ep.k : Time) + 6) * Δ
      nlinarith [mul_nonneg (sub_nonneg.mpr hep) hΔ.le]
    apply max_le (by positivity)
    rw [hs']
    linarith
  have haw : r.2.point.AwakeOnClosed (r.2.key k) (4 * Δ * (s - 1 : Nat)) u :=
    fun t ht htu => awake t (look.trans ht) (htu.trans hud.le)
  obtain ⟨m, _, _, hm, -⟩ := outage_holder_timeout_logged hv hs (hud.le.trans horizon) huh haw
  have hrestart := restart_le_of_awake_tick hv hm haw
  rw [hs'] at hrestart
  have hseat : r.2.ownKey (r.2.key k) ∈ r.2.sel (.c1 s) := by
    simpa [Model.Run.ownKey] using hk
  obtain ⟨a, j, _, hem, hak, has⟩ := seat_casts_by_deadline hv hm hseat hrestart huh
  have hjtime : evtTime r j ≤ u := by
    have ht := (emittedAt_time hv hem).2
    rw [has] at ht
    exact ht
  have hj : j < i := by
    by_contra! h
    obtain ⟨Q, hQ, hQa, _⟩ := emittedAt_iff.mp hem
    have hjlen := (head_cast_sends hv hQ hQa).1.2.1
    exact (not_lt_of_ge ((evtTime_mono hv h hjlen).trans hjtime)) hud
  exact ⟨j, a, hj, by simpa [Model.Run.ownKey] using hak, has, hem, hjtime⟩

open Classical in
theorem restored_cast_voter_pool (hv : (epbsSystem ep V).Valid r)
    {v : HeadVote (Fintype.card V)} {i : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i) (hqv : q.emittedHead = some v)
    (honest : r.2.point.HonestAt (r.2.key v.signer) (evtTime r i)) :
    let y := r.2.key v.signer
    let sp := Family.params (Reads.atCut r y i)
    ∃ (p : Nat) (e : LogEntry sp) (ℓ : ACLabel (epbsAC sp)) (W : State sp.n),
      (eventLog r y i)[p]? = some e ∧ e.cut = .ac ℓ ∧ HonestHeadAt r y i p v ∧
      q.frame = eraseFrame ℓ.frame ∧ AC.joined sp e.acPre (evtTime r i) ∧
      q ∈ tallyDelta e ∧ q.slot = sp.slot q.time - 1 ∧
      q.heads = AC.views sp W q.frame q.time false ∧
      e.acPre.heads ⊆ W.heads ∧ W.heads ⊆ (Reads.atCut r y (i + 1)).node.ac.heads ∧
      (Reads.atCut r y i).node.ac.blocks ⊆ W.blocks ∧ e.acPre.envelopes ⊆ W.envelopes := by
  intro y sp
  obtain ⟨p, e, he, hdelta⟩ := (mem_talliesAt_iff hv).mp hq
  obtain ⟨ℓ, hc⟩ := tallyDelta_ac he hdelta
  have hem := List.mem_of_getElem? he
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv hem hc
  have hnr : ℓ.call ≠ .restart := by
    intro h
    rw [h] at hr
    have ht : e.acPost.tallies = e.acPre.tallies := (congrArg (fun z => z.1.tallies) hr).symm
    rw [tallyDelta_eq, ht, Nat.sub_self, List.take_zero] at hdelta
    cases hdelta
  obtain ⟨_, hk, _, _, _⟩ := walkInput_of_head_cast r hv hq hqv
  obtain ⟨qs, hqs, hV⟩ := AC.voter_step e.acPre ℓ.frame (evtTime r i) self ℓ.call hnr
  rw [congrArg Prod.fst hr] at hqs hV
  have hq' := hdelta
  rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hq'
  obtain ⟨hf, ht, W, hW, hrestart, hin, hout, henv, hblocks⟩ := hV q hq' hk
  have hj : AC.joined sp e.acPre (evtTime r i) := by
    have hj := (AC.voterTally_iff.mp hW).2.2
    unfold AC.joined at hj ⊢
    rwa [hrestart, ht] at hj
  obtain ⟨_, xs, hxs, hcast⟩ := AC.tallies_step e.acPre ℓ.frame (evtTime r i) self ℓ.call hnr
  rw [congrArg Prod.fst hr] at hxs
  have hq'' := hdelta
  rw [tallyDelta_eq, hxs, List.length_append, Nat.add_sub_cancel, List.take_left] at hq''
  have hEmit := (hcast q hq'' v hqv).1
  rw [hr] at hEmit
  have hi := (head_cast_sends hv hq hqv).1.2.1
  exact ⟨p, e, ℓ, W, he, hc, honestHeadAt_iff.mpr ⟨hi, honest, e, he, ℓ, hc, hEmit⟩,
    hf, hj, hdelta, (AC.voterTally_iff.mp hW).2.1, (AC.voterTally_iff.mp hW).1, hin,
    fun _ hx => entry_heads_cut hv y hem _ (hout _ hx),
    fun _ hx => hblocks _ (blocks_before_entry hv hem hx), fun _ hx => henv _ hx⟩

end Cast

end Consensus.EpbsGoldilocks.Correct

end
