module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadHeadReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net

/-! # The reader's slot-`(m+1)` view at a read after the slot-`m` update holds an honest majority

A reader ready at `u ∈ [t_m + 6Δ, t_m + 10Δ)` scores its output walk with its slot-`(m+1)` HEAD
view. The slot's committee members ready at its HEAD duty and honest through the read outnumber
the members compromised by then (`honest_participants_majority`, the committee clause of Sleepy
with `θ = ½`, its look-ahead capped by the horizon); every honest participant holds one ballot, its
own emission, resolved before the read. Stock counterpart: `proposal_majority_at_update_from`
(`Goldilocks/Lemmas/Growing/Sleepy/Service/Adopt.lean:101`), at the update rather than the
read. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- **An honest HEAD of every slot from the start on exists**, when its HEAD duty is within the
horizon. -/
theorem vote_exists (hrun : SleepyFrom r s₀) (y : V) {m : Nat} (hσ : s₀.slot ≤ m)
    (hth : 4 * r.1.ΔAC * (m : Int) + r.1.ΔAC ≤ r.2.horizon) :
    ∃ a j, EmittedAt r a j ∧ a.slot = m := by
  classical
  obtain ⟨S, -, hcard, hS⟩ := sleepy_counted_casts hrun y hσ hth
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  obtain ⟨-, a, j, hE, -, ham⟩ := hS k hk
  exact ⟨a, j, hE, ham⟩

/-- **A read cut `K` in the update window of slot `m`**: the reader is ready at a time
`u ∈ [t_m + 6Δ, t_m + 10Δ]` at or after the cut, and its joined update tick of slot `m` is the event
`g` before the cut. -/
structure UpdateWindow (r : (epbsSystem ep V).Run) (y : V) (g m K : Nat) (u : Time) : Prop where
  tick : r.2.events[g]? = some (.tick y (updateTime r m))
  ready : ReadyRead ep r y u
  le : updateTime r m ≤ u
  upper : u ≤ updateTime r m + 4 * r.1.ΔAC
  joined : AC.joined (Family.params (Reads.atCut r y g)) (eraseState (Reads.atCut r y g).node.ac)
    (updateTime r m)
  lt : g < K
  cut_le_length : K ≤ r.2.events.length
  cut_le : r.2.cutTime K ≤ u

/-- The reader is honest at a cut of an update window. -/
theorem UpdateWindow.cut {y : V} {g m K : Nat} {u : Time} (W : UpdateWindow r y g m K u) :
    HonestCut r y K := ⟨W.cut_le_length, honestAt_of_le W.cut_le W.ready.2.2.1⟩

/-- **At its slot-`m` update tick, `t_m + 6Δ`, the reader reads the votes of slot `m + 1`**: the
tick is that slot's cutoff, and the reader's restarts are before its awake window, hence before
`t_m`. -/
private theorem next_reader (hclean : CleanRun r) {γ : Time} (hsvc : ACService r γ r.2.horizon)
    {y : V} {g m K : Nat} {u : Time} (W : UpdateWindow r y g m K u)
    (hγ : γ ≤ 4 * r.1.ΔAC * m + 5 * r.1.ΔAC) : SlotReader r γ y g (m + 1) := by
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hgl := (List.getElem?_eq_some_iff.mp W.tick).1
  have htg := time_of_tick W.tick
  have hgu : evtTime r g ≤ u := htg.le.trans W.le
  have hud := W.upper
  obtain ⟨e, he, -, -, hcons, -⟩ := tick_consumes r hv W.tick W.joined
  obtain ⟨ℓ, hℓ, -⟩ := hcons ⟨r.2.key.symm y, m, ⟨0, .pending⟩⟩ rfl
  refine ⟨hclean, hsvc, by push_cast; linarith, honestAt_of_le hgu W.ready.2.2.1,
    by rw [htg]; unfold cutoff updateTime; push_cast; linarith, fun i hi hR => ?_, 0, e, ℓ, he, hℓ⟩
  refine (ready_restart_le hv W.ready hR ((evtTime_mono hv hi hgl).trans hgu)).trans
    (max_le (by positivity) ?_)
  unfold updateTime at hud; push_cast; linarith

/-- The reader does not restart between its slot-`m` update tick and the read cut. -/
private theorem no_restart_after_update (hv : (epbsSystem ep V).Valid r) {y : V} {g m K : Nat}
    {u : Time} (W : UpdateWindow r y g m K u) :
    ∀ j, g ≤ j → j < K → ∀ w, r.2.events[j]? ≠ some (.restart y w) := by
  intro j hgj hjK w hj
  have hΔ := r.1.ΔAC_pos
  have hud := W.upper
  have hgj' := time_of_tick W.tick ▸ evtTime_mono hv hgj (List.getElem?_eq_some_iff.mp hj).1
  have h := ready_restart_le hv W.ready (Family.atCut_succ_restart (r := r) y hj).2.1
    ((cutTime_le hv hjK W.cut_le_length).trans W.cut_le)
  have : max 0 (u - 19 * r.1.ΔAC) < updateTime r m :=
    max_lt (by unfold updateTime; positivity) (by unfold updateTime at hud ⊢; linarith)
  linarith

/-- **An honest slot-`(m+1)` HEAD above `b` is resolved in the reader's view at a read cut `K`
after its slot-`m` update tick**, and its target block is in the reader's frame there. The
ballot, its target block and, for a FULL target, the envelope reach the reader by the tick
(`next_reader`, `SlotReader.vote_supported`) and stay until `K`; the
target is above the finalized roots at both cuts because `b` is. -/
theorem next_head_resolved (hclean : CleanRun r) {γ : Time}
    (hsvc : ACService r γ r.2.horizon)
    {y : V} {g m K : Nat} {u : Time}
    (hγ : γ ≤ 4 * r.1.ΔAC * m + 5 * r.1.ΔAC) (hk : r.2.events[g]? = some (.tick y (updateTime r m)))
    (hy : ReadyRead ep r y u) (hdu : updateTime r m ≤ u) (hud : u ≤ updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y g)) (eraseState (Reads.atCut r y g).node.ac)
      (updateTime r m))
    (hgK : g < K) (hKl : K ≤ r.2.events.length) (hKu : r.2.cutTime K ≤ u) {b : Node}
    (hFg : RunExtends r ⟨(Reads.atCut r y g).node.fg.F.root, .pending⟩ b)
    (hFK : RunExtends r ⟨(Reads.atCut r y K).node.fg.F.root, .pending⟩ b)
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (ham : a.slot = m + 1)
    (hhd : r.2.point.HonestAt (r.2.key a.signer) (updateTime r m))
    (hba : RunExtends r b a.target) :
    a ∈ ((Reads.atCut r y K).node.ac.headView (Goldilocks.Node.frame (Reads.atCut r y K).node)
        (m + 1) ⊤).support ∧
      ∃ T ∈ (Goldilocks.Node.frame (Reads.atCut r y K).node).tree, T.root = a.target.root := by
  have hv := hclean.1
  have W : UpdateWindow r y g m K u := ⟨hk, hy, hdu, hud, hjoin, hgK, hKl, hKu⟩
  have R := next_reader hclean hsvc W hγ
  have htg : r.2.cutTime g ≤ updateTime r m :=
    (cutTime_le hv (Nat.le_succ g) R.lt_length).trans_eq (evtTime_of_getElem W.tick)
  obtain ⟨hs, hT⟩ := R.vote_supported hE ham (honestAt_of_le htg hhd) (hFg.trans hba)
    (fun x hx _ => Family.heads_persist hv y hgK.le
      (no_restart_after_update hv W) x hx)
    (fun _ hx _ => Family.blocks_persist hv y hgK.le hx)
    (fun _ hx => envelope_mono r.2 hv y hgK.le W.cut_le_length hx)
    (fun T hT _ hTr => target_frame hclean W.cut (held_atCut_mono y hgK.le hT.1) hTr
      (hFK.trans hba))
  exact ⟨support_top hs, hT⟩

open Classical in
/-- **The reader's slot-`(m+1)` view at a read cut `K` after its slot-`m` update tick has an
honest majority above `b`**: the participants honest through `d = min (t_{m+1} + 6Δ) horizon`
outnumber the others, and each holds one ballot, resolved and above `b` in the reader's frame.
The others are committee members compromised by `d`; every member ready at the slot's HEAD duty
and honest through `d` participates (`honest_participants_majority`). -/
theorem read_majority (hrun : SleepyFrom r s₀) (hsvc : ACService r s₀.gst r.2.horizon)
    {y : V} {g m K : Nat} {u : Time} (hσ : s₀.slot ≤ m + 1) (W : UpdateWindow r y g m K u)
    {b : Node}
    (hFg : RunExtends r ⟨(Reads.atCut r y g).node.fg.F.root, .pending⟩ b)
    (hbΦ : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y K).node).tree, X.root = b.root)
    (hheads : ∀ (a : HeadVote (Fintype.card V)) (j : Nat), EmittedAt r a j → a.slot = m + 1 →
      RunExtends r b a.target) :
    let L := Reads.atCut r y K
    let Φ := Goldilocks.Node.frame L.node
    let D := L.node.ac.headView Φ (m + 1) ⊤
    ∃ Hs ⊆ D.participants, (D.participants \ Hs).card < Hs.card ∧
      ∀ i ∈ Hs, ∃ v ∈ D.held, v.signer = i ∧ (∀ v' ∈ D.held, v'.signer = i → v' = v) ∧
        v ∈ D.support ∧ Extends Φ b v.target := by
  intro L Φ D
  have hclean := hrun.clean
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hcutK := W.cut
  have hud := W.upper
  let d := min (updateTime r (m + 1)) r.2.horizon
  have hud' : u ≤ d := le_min (by unfold updateTime at hud ⊢; push_cast; linarith) W.ready.2.1
  have hmd : updateTime r m ≤ d := W.le.trans hud'
  have hγ : s₀.gst ≤ 4 * r.1.ΔAC * m + 5 * r.1.ΔAC := by
    have h := hrun.gst_le_deadline hσ
    push_cast at h; linarith
  -- `b` is above the finalized root at `K`
  obtain ⟨-, -, -, hanch⟩ := rawFrame_wellFormed r y K
  have hFK : RunExtends r ⟨(Reads.atCut r y K).node.fg.F.root, .pending⟩ b :=
    runExtends_of_honestCut hv hcutK (hanch b hbΦ)
  have erased {x : Node} (hx : ∃ X ∈ Φ.tree, X.root = x.root) :
      ∃ X ∈ (eraseFrame Φ).tree, X.root = x.root := by
    obtain ⟨X, hX, hXr⟩ := hx
    exact ⟨eraseBlock X, ⟨X, hX, rfl⟩, (eraseBlock_root X).trans hXr⟩
  have resolved (v) (j) (hj : EmittedAt r v j) (hvs : v.slot = m + 1)
      (hh : r.2.point.HonestAt (r.2.key v.signer) d) :=
    next_head_resolved hclean hsvc hγ W.tick W.ready W.le W.upper W.joined W.lt W.cut_le_length
      W.cut_le hFg hFK hj hvs
      (honestAt_of_le hmd hh) (hheads v j hj hvs)
  refine ⟨_, Finset.filter_subset _ _, honest_participants_majority hrun y hσ
    (le_trans (by unfold updateTime; push_cast; linarith) (W.le.trans W.ready.2.1)) (fun k hk => ?_)
    (fun a j hE ham hh => Finset.mem_image.mpr
      ⟨a, held_of_support (resolved a j hE ham hh).1, rfl⟩), fun i hi => ?_⟩
  · obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨t, hm, hs⟩ := held_top_iff.mp hwW
    exact hs ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv y K)).2 (w, t) hm
  · obtain ⟨hiP, hih⟩ := Finset.mem_filter.mp hi
    obtain ⟨v, hvW, rfl⟩ := Finset.mem_image.mp hiP
    obtain ⟨t, hm, hvs⟩ := held_top_iff.mp hvW
    have hhK := honestAt_of_le (W.cut_le.trans hud') hih
    obtain ⟨j, -, hj⟩ := pool_ballot_emitted hv hcutK.1 hm hhK
    obtain ⟨hsup, T, hTΦ, hTr⟩ := resolved v j hj hvs hih
    refine ⟨v, hvW, rfl, fun v' hv' hs => ?_, hsup, extends_of_eraseFrame
      (extends_frame_of_run hclean hcutK (erased hbΦ) (erased ⟨T, hTΦ, hTr⟩) (hheads v j hj hvs))⟩
    obtain ⟨t', hm', hvs'⟩ := held_top_iff.mp hv'
    exact (pool_ballot_unique hv hcutK.1 hm hm' hs.symm (hvs.trans hvs'.symm) hhK).symm

/-- A proposer's view in slot `m + 1` holds the HEADs of slot `m`, unfrozen. -/
theorem proposer_view_eq {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n) {t : Time}
    {m : Nat} (ht : sp.slot t = m + 1) : AC.views sp A Φ t true = A.headView Φ m ⊤ := by
  unfold AC.views
  simp only [ht, Nat.succ_ne_zero, Nat.add_sub_cancel, dite_false, dite_true, ite_true]

/-- **The output walk's score view in `[t_{m+1} + 2Δ, t_{m+2} + 2Δ)` is the slot-`(m+1)` HEAD
view**: in slot `m+1` after its `2Δ` mark the walk reads the current slot's HEADs; in slot `m+2`
before its `2Δ` mark it reads the proposer view of the previous slot. The walk's slot is at least
`m + 1`. -/
theorem scoreView_eq {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n) {t : Time}
    {m : Nat} (ht0 : sp.ts ((m + 1 : Nat) : Int) + 2 * sp.Δ ≤ t)
    (ht1 : t < sp.ts ((m + 2 : Nat) : Int) + 2 * sp.Δ) :
    (if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
      else AC.views sp A Φ t true) = A.headView Φ (m + 1) ⊤ ∧ m + 1 ≤ sp.slot t := by
  have hd := ProtocolBlocks.four_delta_pos sp
  have hΔ : 0 < sp.Δ := by linarith
  have hts : ∀ a : Int, sp.ts a = 4 * sp.Δ * a := fun _ => rfl
  rw [hts] at ht0 ht1
  push_cast at ht0 ht1
  have ht0' : 0 ≤ t := le_trans (by positivity) ht0
  have hlo : ((m + 1 : Nat) : Int) ≤ sp.slot t :=
    (ProtocolBlocks.ts_le_iff_le_slot sp ht0' _).mp (by rw [hts]; push_cast; linarith)
  have hhi : ¬ ((m + 3 : Nat) : Int) ≤ sp.slot t := fun h => by
    have := (ProtocolBlocks.ts_le_iff_le_slot sp ht0' _).mpr h
    rw [hts] at this; push_cast at this; linarith
  refine ⟨?_, by omega⟩
  by_cases h1 : sp.slot t = m + 1
  · rw [h1, ite_eq_left (by rw [hts]; push_cast; linarith)]
  · have h2 : sp.slot t = m + 2 := by omega
    rw [h2, ite_eq_right (by rw [hts]; push_cast; intro h; linarith), proposer_view_eq A Φ h2]

/-- **The output walk of a read whose clock is in the update window of slot `m` scores the
slot-`(m + 1)` HEAD view.** -/
theorem updateWindow_score_view {y : V} {m K : Nat}
    (h1 : updateTime r m ≤ (Reads.atCut r y K).time)
    (h2 : (Reads.atCut r y K).time < updateTime r m + 4 * r.1.ΔAC) :
    let L := Reads.atCut r y K
    let sp := Family.params L
    let Φ := Goldilocks.Node.frame L.node
    (if sp.ts (sp.slot L.time) + 2 * sp.Δ ≤ L.time then L.node.ac.headView Φ (sp.slot L.time) ⊤
      else AC.views sp L.node.ac Φ L.time true) = L.node.ac.headView Φ (m + 1) ⊤ := by
  intro L sp Φ
  unfold updateTime at h1 h2
  exact (scoreView_eq (sp := sp) L.node.ac Φ (t := L.time) (m := m)
    (by change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC ≤ L.time; push_cast; linarith)
    (by change L.time < 4 * r.1.ΔAC * ((m + 2 : Nat) : Int) + 2 * r.1.ΔAC; push_cast; linarith)).1

end Consensus.EpbsGoldilocks

end
