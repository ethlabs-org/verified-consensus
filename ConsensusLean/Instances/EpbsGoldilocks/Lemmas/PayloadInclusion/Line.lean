module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastRoot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A node that every honest vote of one slot extends

`VotedLine r st σ x`: in a run that is sleepy from `st`, every honest HEAD of slot `σ` is at or
above `x`. Then so is every honest HEAD of a later slot (`VotedLine.le_vote`), and every node
confirmed from the start on is comparable with `x` (`VotedLine.compatible`). For the block of the
start this is `SleepyFrom.start_le_vote`; `x` may also be a FULL or an EMPTY node, which no start
can name. -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {st : Start} {σ : Nat} {x : Node}

/-- Every honest HEAD of slot `σ` is at or above `x`. -/
structure VotedLine (r : (epbsSystem ep V).Run) (st : Start) (σ : Nat) (x : Node) : Prop where
  run : SleepyFrom r st
  service : ACService r st.gst r.2.horizon
  start_le : st.slot ≤ σ
  votes : ∀ a j, EmittedAt r a j → a.slot = σ → RunExtends r x a.target

namespace VotedLine

/-- **Some honest node casts a HEAD of slot `σ`**, if its deadline is within the run. -/
theorem vote_exists (h : VotedLine r st σ x) (y : V)
    (hH : 4 * r.1.ΔAC * σ + r.1.ΔAC ≤ r.2.horizon) : ∃ a j, EmittedAt r a j ∧ a.slot = σ := by
  have hsel := (show r.2.ExecutionValid from h.run.clean.1).selValid (.c1 σ)
  change (r.2.sel (.c1 σ)).card = min ep.headSeats (Fintype.card V) at hsel
  have hne : (r.2.sel (.c1 σ)).Nonempty := Finset.card_pos.mp (by
    rw [hsel]; exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  obtain ⟨S, -, hcard, hS⟩ := sleepy_counted_casts h.run σ h.start_le hH hne
  obtain ⟨k, hk⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hcard)
  obtain ⟨-, b, n, hb, -, hbs⟩ := hS k hk
  exact ⟨b, n, hb, hbs⟩

/-- A node confirmed before a cut is comparable with `x`, if the votes before the cut are above
`x`. -/
private theorem events (h : VotedLine r st σ x) {u : HeadVote (Fintype.card V)} {n : Nat}
    (hu : EmittedAt r u n) (hus : u.slot = σ) {j : Nat}
    (ih : ∀ a i, i < j → EmittedAt r a i → σ ≤ a.slot → RunExtends r x a.target) :
    ∀ c, EventFrom r st j c → CompatibleNodes r x c := by
  intro c hc
  have hxu := h.votes u n hu hus
  rcases eventFrom_iff.mp hc with rfl | ⟨w, k, p, s, hk, hw, hσ, hc⟩
  · exact run_extends_total h.run.clean hxu
      (h.run.start_le_vote h.service hu (h.start_le.trans hus.ge))
  have hH := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r
    h.run.clean.1).cutTime_le_horizon (k + 1) hc.event_lt_length
  rcases Nat.lt_or_ge s σ with hs | hs
  · exact run_extends_total h.run.clean hxu
      (h.run.confirmed_le_vote h.service hw hσ hc hu (hus ▸ hs))
  · obtain ⟨-, i, -, v, -, hv, hik, hvs, hcv⟩ := hc.sleepy_supporter_index h.run h.service hσ hw hH
    exact run_extends_total h.run.clean (ih v i (hik.trans_lt hk) hv (hvs ▸ hs)) hcv

/-- **Every honest HEAD from slot `σ` on is at or above `x`.** -/
theorem le_vote (h : VotedLine r st σ x) :
    ∀ {a j}, EmittedAt r a j → σ ≤ a.slot → RunExtends r x a.target := by
  suffices ∀ j a, EmittedAt r a j → σ ≤ a.slot → RunExtends r x a.target from
    fun {a j} ha hs => this j a ha hs
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro a ha hs
  rcases hs.eq_or_lt with hs | hs
  · exact h.votes a j ha hs.symm
  classical
  have hv := h.run.clean.1
  have hΔ := r.1.ΔAC_pos
  have hjl := emittedAt_lt_length hv ha
  have hjb := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    (j + 1) hjl
  change evtTime r j ≤ r.2.horizon at hjb
  obtain ⟨u, n, hu, hus⟩ : ∃ u n, EmittedAt r u n ∧ u.slot = σ := h.vote_exists (r.2.key a.signer)
    (by
      have h1 := (emittedAt_time hv ha).1
      have h2 := slotStart_le (E := r.1) (Nat.succ_le_of_lt hs)
      push_cast at h2
      change _ ≤ evtTime r j at h1
      linarith)
  have hxu := h.votes u n hu hus
  have hEv := h.events hu hus (j := j) fun b i hi hb hbs => ih i hi b hb hbs
  obtain ⟨q, hq, hqa, hh⟩ := emittedAt_iff.1 ha
  have hjt := (head_cast_sends hv hq hqa).2.1
  have hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := hjt ▸ hh
  rcases cast_root_compatible_with_origin h.run hjl hy hq hqa hEv with hF | hF
  · exact cast_extends_below_root hv hjl hy hq hqa hF
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hcut : HonestCut r (r.2.key a.signer) j := ⟨hjl.le, fun hf =>
    hy (r.2.point.faultyAt_mono (laws.cutTime_mono j (j + 1) (Nat.le_succ j) hjl) hf)⟩
  have hσ : st.slot < a.slot := h.start_le.trans_lt hs
  -- the locks that the cast reads
  obtain ⟨A, hA, hem, hlocks, hKeep, hEnv, hObs⟩ := castLocks_compatible (x := x) h.run.clean hjl hy
    hq hqa
    (fun l hl hlive => by
      have h1 := Family.lockExpiry_atCut r _ j l hl
      have h2 := (cast_times hv hq hqa (by omega)).1
      obtain ⟨c, hc, hlc⟩ := lock_from hv h.run.start hcut hl (by
        change l.expiry ≤ l.slot + ep.k at h1
        omega)
      exact ⟨c, hEv c hc, hlc⟩)
    (fun i i' Q z hqi hQi hlt hz => by
      have hQ := List.mem_of_getElem? hQi
      rcases Compat.confirms_iff.mp hz with ⟨hk, hreg⟩ | ⟨hk, -⟩
      · obtain ⟨p, e, he, hqe⟩ := (mem_talliesAt_iff hv).mp hQ
        obtain ⟨ℓ, hℓ⟩ := tallyDelta_ac he hqe
        have hsel := SlottedConfirmation.of_regular he hℓ (tallyDelta_eq e ▸ hqe) hk rfl hreg
        have h1 := logged_regular_time hv he hℓ (tallyDelta_eq e ▸ hqe) hk
        have h2 := (emittedAt_time hv ha)
        change _ ≤ evtTime r j ∧ evtTime r j ≤ _ at h2
        have hQa : Q.slot < a.slot := by
          by_contra! hge
          have h3 := slotStart_le (E := r.1) (Nat.succ_le_succ hge)
          push_cast at h1 h3
          linarith
        rcases Nat.lt_or_ge Q.slot σ with hlow | hge
        · have hst : st.slot ≤ Q.slot := by
            by_contra! hlt'
            have h3 := slotStart_le (E := r.1) (show Q.slot + 2 ≤ a.slot by omega)
            push_cast at h1 h3
            linarith [h2.1]
          exact run_extends_total h.run.clean hxu
            (h.run.confirmed_le_vote h.service hy hst hsel hu (hus ▸ hlow))
        · obtain ⟨-, i, -, v, -, hv', -, hvs, hzv⟩ :=
            hsel.sleepy_supporter_index h.run h.service (h.start_le.trans hge) hy hjb
          exact run_extends_total h.run.clean
            (ih i (emitted_lt_of_slot_lt hv hv' ha (hvs ▸ hQa)) v hv' (hvs ▸ hge)) hzv
      · have hqt : Q.time = evtTime r j := (tally_frame_retained r.2 hv _ j hjl Q hQ).1
        have hqs := (AC.optTally_iff.mp (Family.optimistic_event hv _ hQ hk)).1
        obtain ⟨_, _, hAs, _, _⟩ := walkInput_of_head_cast r hv hq hqa
        rw [hqt, hjt, ← hAs] at hqs
        obtain ⟨b, k, hkj, hb, hbs, hzb⟩ := sleepy_optimistic_supporter_before_cast h.run
          (by rw [hqs]; exact hσ.le) hQ hk hy hz ha le_rfl
          (fun _ => own_head_absent_of_tally_lt hv hy hqi hqa hQi hlt hk)
        exact run_extends_total h.run.clean (ih k hkj b hb (by omega)) hzb)
  obtain ⟨_, _, _, c₀, _, _, hc₀, hcs₀, hbc₀⟩ := OriginFrom.supporter_before_later_cast h.run
    h.service (OriginFrom.start (r := r) (st := st)) ha hσ
  have hg : st.gst ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) :=
    h.run.start.gst.trans (slotStart_le (by omega))
  obtain ⟨hS, hSS⟩ := relayed_of_valid hv
  have hRec := origin_full_receipts h.run.clean hS hSS h.service hu (hus ▸ hs) hxu hq hqa hy hjb hg
    hF hKeep hEnv hObs
  obtain ⟨S, hr, _, hfr, _, _, _, _, _⟩ := Family.castStore_in_cut hq hqa
  have hRoot := hfr ▸ AC.erase_injOn hr
  have hCover := origin_view_cover h.run.clean h.service hg hq hqa hy hjb hF
    (.inl (older_origin_view_certificate h.run h.service hσ (fun c i hc hcs =>
      ih i (emitted_lt_of_slot_lt hv hc ha (by omega)) c hc (by omega)) hq hqa hy hF))
    (sleepy_committee_faults h.run (a.slot - 1) (by omega))
  refine cast_above_origin_of_domain h.run.clean hq hqa hy hCover hA hem hlocks
    (origin_domain_of_full_checks h.run.clean h.service hu (hus ▸ hs) hxu hq hqa hy hjb hg hF
      h.run.fail h.run.start (hEv _ .start) ⟨c₀, _, hc₀, hcs₀.trans_lt hσ, hbc₀⟩ hKeep
      (fun Y hY att hatt hh hah hn =>
        origin_row_cast_carrier h.run.clean h.service h.run.start
          (sleepy_optimistic_committee_budget h.run) (by omega) hq hqa hy hjb hg
          ⟨c₀, _, hc₀, hcs₀.trans_lt hσ, hbc₀⟩ hEv (by
            intro w n p s z hnk hw hs' hz
            have ht := (evtTime_mono hv hnk.le hjl).trans hjb
            obtain ⟨_, i, _, b, _, hb, hin, hbs, hzb⟩ :=
              hz.sleepy_supporter_index h.run h.service hs' hw ht
            exact ⟨b, i, hb, hin, hbs, hzb⟩) hF hY hatt hh hah hn hKeep) hA ?_) ?_
  · intro B hB hBx
    obtain ⟨⟨w, hwt, hw⟩, P, u, τ, hP, hu, hut, hτ, hτt⟩ := hRec B hB hBx
    refine ⟨⟨P, ⟨u, hu⟩, hP, τ, hτ⟩, Or.inl ?_, ?_⟩
    · simp only [State.targetStamp, ↓reduceIte, max_lt_iff]
      exact ⟨stamp_lt_of_entry hw rfl hwt,
        stamp_lt_of_entry hu ⟨B, w, hw, rfl, hP⟩ hut⟩
    · intro D hD _ he
      have hDB := hRoot hD hB (congrArg Node.root he).symm
      subst D
      exact Or.inr ⟨⟨(B, w), hw, rfl, hwt⟩, (P, u), hu, hP, hut,
        (⟨P.slot, P.root, P.payload⟩, τ), hτ,
        (envelopePayload_eq P).symm.trans (payloadId_of_binds hP).symm, hτt⟩
  · intro sp B hB hBx
    obtain ⟨_, P, u, τ, hP, hu, _, hτ, hτt⟩ := hRec B hB hBx
    exact ⟨P, ⟨u, hu⟩, hP, τ, hτt.trans (cast_times hv hq hqa (by omega)).2.2, hτ⟩

/-- **Every node confirmed from the start on is comparable with `x`**, if the HEAD deadline of slot
`σ` is within the run. -/
theorem compatible (h : VotedLine r st σ x) (y : V)
    (hH : 4 * r.1.ΔAC * σ + r.1.ΔAC ≤ r.2.horizon) {j : Nat} {c : Node}
    (hc : EventFrom r st j c) : CompatibleNodes r x c := by
  obtain ⟨u, n, hu, hus⟩ := h.vote_exists y hH
  exact h.events hu hus (fun a i _ ha hs => h.le_vote ha hs) c hc

end VotedLine

end Consensus.EpbsGoldilocks

end
