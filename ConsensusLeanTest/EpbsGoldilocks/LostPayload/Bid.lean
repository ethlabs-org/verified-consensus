module
public import ConsensusLeanTest.EpbsGoldilocks.LostPayload.Chain
import ConsensusLeanTest.EpbsGoldilocks.RunKit.Offers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgAdmit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PoolTrace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ServedCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Trace
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A late payload: the bid

Validator `1` bids for slot 1, and the bid reaches the proposer in time (`bids`, `called`). So the
block of slot 1 takes the bid of another validator than its proposer (`external`). -/

namespace Consensus.EpbsGoldilocks.LostPayload
open Model

variable {Δ d : Time} {hΔ : 0 < Δ}

theorem four_pos : 0 < (pubOf (env hΔ)).n := by change 0 < Fintype.card (Fin 4); decide

/-- Validator `v` has key `v`. -/
theorem own {v : Fin 4} : (run hΔ d).ownKey v = v := by
  unfold Run.ownKey; rw [run_key]; rfl

theorem no_restart (hd : 0 ≤ d) (k : Nat) (v : Fin 4) (t : Time) :
    (run hΔ d).events[k]? ≠ some (.restart v t) := fun h => by
  have := ((valid (hΔ := hΔ) hd).restart_at_wake v t (List.mem_of_getElem? h)).2.2
  cases this

theorem evt {k : Nat} {e} (h : (run hΔ d).events[k]? = some e) :
    evtTime (R hΔ d) k = e.time := by
  unfold evtTime Run.cutTime; simp only [h]

/-- What a node releases under a signature, it signs. -/
theorem release_signer {u w : Fin 4} {o : (protoOf (epbsFamily (par Δ)) (env hΔ)).Object} {t : Time}
    (h : (run hΔ d).releases w o t) (hs : (run hΔ d).signerOf o = some u) : u = w := by
  obtain ⟨k, hse, ho⟩ := h
  have : (run hΔ d).signerOf o = none ∨ (run hΔ d).signerOf o = some w := by
    rcases hse with he | ⟨p, he⟩ <;> simp only [Run.releasesAt, he] at ho
    · exact (run hΔ d).tick_signerOf _ w t ho
    · exact (run hΔ d).deliver_signerOf _ w p t ho
  rcases this with h | h
  · rw [h] at hs; cases hs
  · rw [h] at hs; exact (Option.some.inj hs).symm

/-- **A bid or an envelope that is sent reaches every other node's AC within `Δ`.** -/
theorem called (hd : 0 ≤ d) (hdΔ : d < Δ) (h1 : 1 < Δ) {u w : Fin 4} (hw : u ≠ w)
    {m : Message 4} (hm : (∃ b, m = .bid b) ∨ ∃ P, m = .envelope P) {k : Fin 4}
    (hk : (run hΔ d).key k = u) {t : Time}
    (hr : (run hΔ d).releases u (.mk (.signed k .builder) (.data (.ac m)) []) t)
    (ha : Wire.authentic (.mk (.signed k .builder) (.data (.ac m)) []) m)
    (h0 : 0 ≤ t) (hh : t + Δ ≤ 16 * Δ) :
    ∃ j, evtTime (R hΔ d) j < t + Δ ∧ MsgCallAt (R hΔ d) w j m := by
  have hv := valid (hΔ := hΔ) hd
  have hle : max t 0 + Δ - 1 < t + Δ := by rw [max_eq_left h0]; linarith
  obtain ⟨s, hs, hs', -⟩ := (sync hd hdΔ h1).msgs u _ t hr (honest _ _)
    (by rintro ⟨a, h, -⟩; cases h) w t le_rfl
    (by change _ ≤ (run hΔ d).horizon; rw [run_horizon]; exact hle.le.trans hh)
    (by change _ ≤ (run hΔ d).horizon; rw [run_horizon]; exact hle.le.trans hh)
    (honest _ _) fun _ _ _ => rfl
  change s ≤ max t 0 + Δ - 1 at hs
  rcases hs' with hs' | hs'
  · exact absurd (release_signer hs' (congrArg some hk)) hw
  obtain ⟨j, hj⟩ : ∃ j : Nat, (run hΔ d).events[j]? = some (.deliver w _ s) := hs'
  have hfut : ¬ Family.futureSlot {Reads.atCut (R hΔ d) w j with time := s}
      (.mk (.signed k .builder) (.data (.ac m)) []) := by
    rintro (⟨v, h, -⟩ | ⟨v, h, -⟩ | ⟨v, h, -⟩) <;> rcases hm with ⟨b, rfl⟩ | ⟨P, rfl⟩ <;> cases h
  obtain ⟨j', hj', hc⟩ := (msgCallAt_of_deliver (r := R hΔ d) hv hj (Obj.Contains.refl _) rfl ha
    rfl).resolve_right hfut
  refine ⟨j', ?_, hc⟩
  have hl := (List.getElem?_eq_some_iff.1 hj).1
  have := ((sysOf_laws epbsSchema (epbsFamily (par Δ)) (Fin 4)).trace (R hΔ d) hv).cutTime_mono
    (j' + 1) (j + 1) (by omega) hl
  change evtTime (R hΔ d) j' ≤ evtTime (R hΔ d) j at this
  rw [evt hj] at this
  exact (this.trans hs).trans_lt hle

/-- **Validator `1` bids for slot 1** at the middle of slot 0. -/
theorem bids (hd : 0 ≤ d) : ∃ b : Bid 4, b.slot = 1 ∧ b.builder = 1 ∧
    (run hΔ d).releases 1 (.mk (.signed 1 .builder) (.data (.ac (.bid b))) []) (2 * Δ) := by
  have hv := valid (hΔ := hΔ) hd
  have hh : 2 * Δ ≤ (run hΔ d).horizon := by rw [run_horizon]; linarith
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1
    (hv.tick_total 1 (2 * Δ) (by linarith) hh (honest _ _) rfl)
  let P := protoOf (epbsFamily (par Δ)) (env hΔ)
  have hdut : P.duties (2 * Δ) =
      [.tick (2 * Δ), .offer 1, .receive (2 * Δ), .release, .attest, .retry] := by
    have h1 : 2 * Δ % (4 * Δ) = 2 * Δ := Int.emod_eq_of_lt (by linarith) (by linarith)
    have h2 : 2 * Δ / (4 * Δ) = 0 := Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
    change [Duty.tick (2 * Δ)] ++
      (if 2 * Δ > 0 ∧ 2 * Δ % (4 * Δ) = 0 then [Duty.propose (2 * Δ / (4 * Δ)).toNat] else []) ++
      (if 2 * Δ % (4 * Δ) = 2 * Δ then [Duty.offer ((2 * Δ / (4 * Δ)).toNat + 1)] else []) ++
      _ = _
    rw [h1, h2, ite_eq_right (by intro h; have := h.2; linarith), ite_eq_left rfl]
    rfl
  let nd := (run hΔ d).stateBefore i 1
  let mid := ((run hΔ d).dutyStep 1
    ⟨P.clock nd.st (2 * Δ) (mempool (run hΔ d).inbox 1 (2 * Δ)), nd.seen⟩ (.tick (2 * Δ))).1
  have hkey : mid.st.key = 1 :=
    (run hΔ d).runDuties_invariant (fun L => L.key = (1 : Fin 4)) 1 [.tick (2 * Δ)] _
      (fun L u _ hL => (congrArg Prod.fst (Family.act_key_time L u)).trans hL)
      (fun L o ds _ hL => (congrArg Prod.fst (Family.recordOwn_key_time L o ds)).trans hL)
      ((FGProjection.RunCuts.key_stateBefore (run hΔ d) four_pos i 1).trans own)
  let b : Bid 4 := ⟨1, mid.st.key, mid.st.node.ac.input, 1⟩
  refine ⟨b, rfl, hkey, i, Or.inl hi, ?_⟩
  have hact : (Family.act mid.st (.offer 1)).2 = [(.data (.ac (.bid b)), [])] := by
    simp only [Family.act]
    split
    · rfl
    · rename_i h; exact absurd le_rfl h
  have hown : (run hΔ d).ownKey 1 ∈ (run hΔ d).sel Role.builder := by
    rw [run_sel]; exact Finset.mem_univ _
  have hstep : (.mk (.signed 1 .builder) (.data (.ac (.bid b))) [] : Wire.Object 4) ∈
      ((run hΔ d).dutyStep 1 mid (.offer 1)).2 := by
    have hc : (run hΔ d).signedCandidate 1 (.offer 1)
        ((Family.act mid.st (.offer 1)).2.map Wire.withRole) =
          [.mk (.signed 1 .builder) (.data (.ac (.bid b))) []] := by
      rw [hact]
      change (if (run hΔ d).ownKey 1 ∈ (run hΔ d).sel Role.builder then
        (if (run hΔ d).ownKey 1 ∈ (run hΔ d).sel Role.builder then
          some (.mk (.signed ((run hΔ d).ownKey 1) .builder) (.data (.ac (.bid b))) [])
          else none : Option (Wire.Object 4)).toList else []) = _
      rw [ite_eq_left hown, ite_eq_left hown, own]
      rfl
    rw (config := {transparency := .default}) [(run hΔ d).dutyStep_eq, ite_eq_left hown, hc]
    exact List.mem_cons_self
  change _ ∈ (run hΔ d).releasesAt i
  simp only [Run.releasesAt, hi]
  rw (config := {transparency := .default}) [(run hΔ d).tick_of_awake _ _ _ rfl, hdut,
    (run hΔ d).runDuties_cons, (run hΔ d).runDuties_cons]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hstep))

theorem lt_of_evt (hd : 0 ≤ d) {i j : Nat} (hi : i < (run hΔ d).events.length)
    (h : evtTime (R hΔ d) i < evtTime (R hΔ d) j) : i < j := by
  by_contra hj
  have := ((sysOf_laws epbsSchema (epbsFamily (par Δ)) (Fin 4)).trace (R hΔ d)
    (valid hd)).cutTime_mono (j + 1) (i + 1) (by omega) hi
  exact absurd h (not_lt.2 this)

/-- The bid of another validator is held after its call. -/
theorem offer_held (hd : 0 ≤ d) {w : Fin 4} {j i : Nat} {b : Bid 4}
    (hc : MsgCallAt (R hΔ d) w j (.bid b)) (hj : j < i) :
    b ∈ (Reads.atCut (R hΔ d) w i).node.ac.offers := by
  have hv : (epbsSystem (par Δ) (Fin 4)).Valid (R hΔ d) := valid hd
  obtain ⟨ℓ, ⟨-, e, he, hce⟩, hcase⟩ := hc
  obtain ⟨self, hstep⟩ := eventLog_ac_step (R hΔ d) hv he hce
  have hm : ℓ.call = .message (.bid b) := hcase.resolve_right fun ⟨em, hem, hm⟩ => by
    rcases AC.step_emits_self _ self e.acPre ℓ.frame (evtTime (R hΔ d) j) ℓ.call em
      (by rw [hstep]; exact hem) with ⟨a, ha, -⟩ | ⟨a, ha, -⟩ <;> rw [hm] at ha <;> cases ha
  have hb := AC.bid_mem_step self e.acPre ℓ.frame (evtTime (R hΔ d) j) b
  rw [← hm, hstep] at hb
  exact (pools_cut_mono hv w (Nat.succ_le_of_lt hj)).1 _ ((entry_pools_cut hv w he).2.2 _ hb)

/-- A proposer that holds a bid of another validator for the slot takes such a bid. -/
theorem proposal_external {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}
    {x} (h : (AC.proposal sp A Φ t).2 = some x) {b : Bid sp.n} (hb : b ∈ A.offers)
    (hs : b.slot = sp.slot t) (hk : b.builder ≠ A.proposerKey) :
    (x.2.bid.builder ≠ A.proposerKey ∧ x.2.bid.slot = sp.slot t) ∧ x.2.bid ∈ A.offers := by
  classical
  unfold AC.proposal at h
  dsimp only at h
  split at h
  · cases h
  obtain rfl := Option.some.inj h
  dsimp only
  have hm : b ∈ A.offers.filter fun b =>
      decide (b.slot = sp.slot t ∧ b.builder ≠ A.proposerKey) :=
    List.mem_filter.2 ⟨hb, decide_eq_true ⟨hs, hk⟩⟩
  have hall : ∀ y ∈ A.offers.filter fun b =>
      decide (b.slot = sp.slot t ∧ b.builder ≠ A.proposerKey),
      (y.builder ≠ A.proposerKey ∧ y.slot = sp.slot t) ∧ y ∈ A.offers := fun y hy =>
    ⟨(of_decide_eq_true (List.mem_filter.1 hy).2).symm, (List.mem_filter.1 hy).1⟩
  generalize A.offers.filter (fun b =>
    decide (b.slot = sp.slot t ∧ b.builder ≠ A.proposerKey)) = l at hm hall
  cases l with
  | nil => cases hm
  | cons y l => exact hall y List.mem_cons_self

/-- **The block of slot 1 takes the bid of another validator.** -/
theorem external (hd : 0 ≤ d) (hdΔ : d < Δ) (h1 : 1 < Δ) {i : Nat} {B : Beacon 4}
    (hB : HonestProposal (R hΔ d) i B) (hp : B.proposer = 0) (hBs : B.slot = 1) :
    B.acPayload.bid.builder ≠ 0 ∧ B.acPayload.bid.slot = 1 ∧
      B.acPayload.bid ∈ (Reads.atCut (R hΔ d) 0 i).node.ac.offers := by
  have hv : (epbsSystem (par Δ) (Fin 4)).Valid (R hΔ d) := valid hd
  obtain ⟨⟨he, o, ho, it, hm, -, hBi⟩, -⟩ := hB
  have hkey0 : (R hΔ d).2.key B.proposer = 0 := by
    change (run hΔ d).key _ = _; rw [run_key, hp]; rfl
  rw [hkey0, hBs] at he
  change (run hΔ d).events[i]? = some (.tick 0 (4 * Δ * ((1 : Nat) : Time))) at he
  -- the proposer holds the bid of validator 1
  obtain ⟨b, hbs, hbb, hbr⟩ := bids (hΔ := hΔ) hd
  obtain ⟨j, hjt, hj⟩ := called hd hdΔ h1 (w := 0) (u := 1) (by decide) (Or.inl ⟨b, rfl⟩) (k := 1)
    (by rw [run_key]; rfl) hbr (by change _ = Auth.signed b.builder _; rw [hbb]; rfl) (by linarith)
    (by linarith)
  have hji : j < i := lt_of_evt hd (by obtain ⟨_, ⟨h, -⟩, -⟩ := hj; exact h) (by
    rw [evt he]; change _ < 4 * Δ * ((1 : Nat) : Time); push_cast; linarith)
  have hoff := offer_held hd hj hji
  -- its proposal duty
  obtain ⟨-, hdut, -⟩ := released_item_propose_selected (r := R hΔ d) Nat.one_pos he ho hm
  obtain ⟨-, ⟨args, hact, -⟩, -⟩ :=
    released_item_propose_read (r := R hΔ d) Nat.one_pos he ho hm
  obtain ⟨-, -, -, -, -, hof, hpk, hsl, -⟩ := Family.proposal_read_fields hv he (ds₁ := [_]) hdut
  let T : Time := 4 * Δ * ((1 : Nat) : Time)
  let L : Family.Local (par Δ) (pubOf (env hΔ)) := ((run hΔ d).runDuties 0
    ⟨(protoOf (epbsFamily (par Δ)) (env hΔ)).clock ((run hΔ d).stateBefore i 0).st T
      (mempool (run hΔ d).inbox 0 T), ((run hΔ d).stateBefore i 0).seen⟩ [Duty.tick T]).1.st
  replace hact : (Msg.item it, args) ∈ (Family.act L (.propose 1)).2 := hact
  replace hof : L.node.ac.offers = (Reads.atCut (R hΔ d) 0 i).node.ac.offers := hof
  replace hpk : L.node.ac.proposerKey = (Reads.atCut (R hΔ d) 0 i).node.ac.proposerKey := hpk
  replace hsl : (Family.params L).slot L.time = 1 := hsl
  clear_value L
  have hk0 : L.node.ac.proposerKey = (0 : Fin 4) :=
    hpk.trans ((((Family.offersOk_iff _).1 (Family.offersOk_atCut (R hΔ d) 0 i)).1).trans
      ((FGProjection.RunCuts.key_stateBefore (run hΔ d) four_pos i 0).trans own))
  rw [← hof] at hoff
  simp only [Family.act] at hact
  split at hact
  · cases hact
  rename_i x hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := proposal_external hx hoff (hbs.trans hsl.symm)
    (by change b.builder ≠ L.node.ac.proposerKey; rw [hk0, hbb]; decide)
  have hit := congrArg Prod.fst (List.mem_singleton.1 hact)
  cases hit
  rw [hBi]
  exact ⟨fun h => h1 (h.trans hk0.symm), h2.trans hsl, hof ▸ h3⟩

end Consensus.EpbsGoldilocks.LostPayload
end
