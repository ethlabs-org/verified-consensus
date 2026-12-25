module
public import ConsensusLeanTest.EpbsGoldilocks.LostPayload.Release
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Lemmas.Model.Accepted
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # A late payload: the payload votes

`SlotOne.no_yes`: up to the start of slot 2 the pool of the proposer has no YES for the block of
slot 1, because the only member of the payload committee votes before the envelope arrives. -/

namespace Consensus.EpbsGoldilocks.LostPayload
open Family Wire CallLog Model

variable {ep : EpbsParams} {p : Public}

/-- Every message call is for a message of a seen object. -/
theorem backed_inv (L₀ : Local ep p) (D : Duty → Prop) :
    LogDutyInv L₀ D AnyObj fun L ℓ => ∀ e ∈ ℓ, ∀ c, e.cut = .ac c → ∀ m, c.call = .message m →
      Wire.backed L.seen m where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := h
  start _ _ h := h
  step {L U ℓ ℓ'} s h := by
    have sub : L.seen ⊆ U.seen := by
      cases s with
      | take o => exact fun _ hx => List.mem_cons_of_mem _ hx
      | _ => exact fun _ hx => hx
    intro e he c hc m hm
    rcases List.mem_append.1 he with he | he
    · obtain ⟨o, ho, h⟩ := h e he c hc m hm
      exact ⟨o, sub ho, h⟩
    refine (?_ : ∃ o ∈ L.seen, _).imp fun o h => ⟨sub h.1, h.2⟩
    cases s with
    | message o m' h' =>
      obtain ⟨x, _, hx, h1, h2, -⟩ := h'.object
      rcases List.mem_singleton.1 he with rfl
      cases hc
      cases hm
      exact ⟨x, h'.seen x hx, h1, h2⟩
    | block o ds B d =>
      exfalso
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
      unfold Goldilocks.Node.onBlock at hq
      split at hq
      · cases hq
      split at hq
      · cases List.mem_singleton.1 hq; cases hc
      rcases List.mem_cons.1 hq with hq | hq
      · cases hq; cases hc
      cases List.mem_singleton.1 hq
      cases hc
      cases hm
    | attestation => rcases List.mem_singleton.1 he with rfl; cases hc
    | _ => cases he
  own {L U d ℓ ℓ'} s _ h := by
    have sub : L.seen = U.seen := by cases s <;> rfl
    intro e he c hc m hm
    rcases List.mem_append.1 he with he | he
    · exact sub ▸ h e he c hc m hm
    exfalso
    cases s with
    | offer => cases he
    | tick | proposal | toFG => rcases List.mem_singleton.1 he with rfl; cases hc; cases hm
    | _ => rcases List.mem_singleton.1 he with rfl; cases hc

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A logged message call is for a message of an object that the node has seen.** -/
theorem logged_backed (hv : (epbsSystem ep V).Valid r) (y : V) (k : Nat) :
    ∀ e ∈ eventLog r y k, ∀ c, e.cut = .ac c → ∀ m, c.call = .message m →
      Wire.backed (Reads.atCut r y (k + 1)).seen m :=
  (backed_inv (Reads.atCut r y k) _).next_cut_valid hv
    ((digestsOk_iff _ _).mpr fun _ _ _ => trivial)
    (Q := fun L ℓ => ∀ e ∈ ℓ, ∀ c, e.cut = .ac c → ∀ m, c.call = .message m →
      Wire.backed L.seen m)
    (fun h => h) (List.forall_mem_nil _) (fun _ => List.forall_mem_nil _)
    (fun _ => List.forall_mem_nil _) (fun _ _ _ _ _ => trivial) fun e he c hc m hm => by
      rcases List.mem_singleton.1 he with rfl
      cases hc; cases hm

section Slot
variable {Δ d : Time} {hΔ : 0 < Δ} {i : Nat} {B : Beacon 4}

/-- A payload vote of slot 1 comes before the envelope. -/
theorem SlotOne.vote_early (h : SlotOne hΔ d i B) (hd : 0 ≤ d) (hdΔ : d < Δ) (h1 : 1 < Δ)
    (h2 : 2 * Δ ≤ 3 * d) {j : Nat} {t : Time}
    (hj : (run hΔ d).events[j]? = some (.tick 0 t)) (ht8 : t ≤ 8 * Δ) {s : Nat}
    (hts : t = 4 * Δ * s + 2 * Δ) {P : Envelope 4}
    (hP : (Reads.atCut (R hΔ d) 0 j).node.ac.holds P) : P.root ≠ B.root := by
  intro hroot
  have h3 := h.hold_late hd hdΔ h1 (T := t - 1) (fun k hk o t' he =>
    Int.le_sub_one_of_lt (deliver_lt hd hj k hk _ o t' he)) hP hroot
  have hs : (s : Time) ≤ 1 := by
    by_contra hs
    have : (2 : Time) ≤ s := Int.add_one_le_of_lt (not_le.1 hs)
    nlinarith
  nlinarith

/-- **No YES for the block is in the proposer's pool** up to the start of slot 2. -/
theorem SlotOne.no_yes (h : SlotOne hΔ d i B) (hd : 0 ≤ d) (hdΔ : d < Δ) (h1 : 1 < Δ)
    (h2 : 2 * Δ ≤ 3 * d) {k : Nat}
    (hk : ∀ j < k, evtTime (R hΔ d) j ≤ 8 * Δ) {a : PtcVote 4} {u : Time}
    (ha : (a, u) ∈ (Reads.atCut (R hΔ d) 0 k).node.ac.ptc) (hy : a.target.yes = true) :
    a.target.root ≠ B.root := by
  have hv : (epbsSystem (par Δ) (Fin 4)).Valid (R hΔ d) := valid hd
  obtain ⟨j, hj, hsa, -⟩ := pool_ptc_admitted hv ha
  obtain ⟨ℓ, ⟨hjl, e, he, hc⟩, hcase⟩ := msgCallAt_of_sendOrAdmit hv hsa
  rcases hcase with hm | ⟨em, hem, hm⟩
  · -- the vote was received
    obtain ⟨o, ho, hmo, hauth⟩ := logged_backed hv 0 j e he ℓ hc _ hm
    replace hauth : o.auth = .signed a.signer (.ptc a.slot) := hauth
    have hkey : ∀ v : Fin 4, (run hΔ d).key v = v := fun v => by rw [run_key]; rfl
    obtain ⟨j', hj', t, hse, hor⟩ : ∃ j' ≤ j, ∃ t, (run hΔ d).SendsAt 0 j' t ∧
        o ∈ (run hΔ d).releasesAt j' := by
      rcases (FGProjection.RunCuts.src_iff (run hΔ d)).1 ((FGProjection.Calls.held_iff.mp
        (FGProjection.RunCuts.held_stateBefore (run hΔ d) (j + 1) 0)).1 _ ho).self with
        ⟨n, hn, O, τ, hev, hpart⟩ | ⟨n, hn, τ, hsend, hrel⟩
      · have hsel := (run hΔ d).credentials n 0 O τ hev o hpart _ _ hauth
        rw [run_sel] at hsel
        have h0 : a.signer = (0 : Fin 4) := Finset.mem_singleton.1 hsel
        obtain ⟨k', hk', t, h3, h4⟩ := FGProjection.RunCuts.signed_part_released (run hΔ d)
          (valid hd) (Or.inr hev) hpart hauth (honest _ _)
        rw [h0, hkey] at h3
        exact ⟨k', by omega, t, h3, h4⟩
      · exact ⟨n, by omega, τ, hsend, hrel⟩
    obtain ⟨hev, ht, hyes⟩ := released_vote hv hse hor hmo
    obtain ⟨P, hP, hPr⟩ := hyes hy
    have h8 := hk j' (by omega)
    rw [evt hev] at h8
    exact hPr ▸ h.vote_early hd hdΔ h1 h2 hev h8 ht hP
  · -- the vote is the node's own
    obtain ⟨self, hstep⟩ := eventLog_ac_step (R hΔ d) hv he hc
    obtain ⟨htick, ht, hyes⟩ := step_ptc self e.acPre ℓ.frame (evtTime (R hΔ d) j) ℓ.call em
      (by rw [hstep]; exact hem) a hm
    obtain ⟨P, hP, hPr⟩ := hyes hy
    obtain ⟨t, hev, hpre, -⟩ := tick_entry_native he hc htick
    rw [hpre] at hP
    have h8 := hk j hj
    have hte := evt hev
    rw [hte] at h8 ht
    exact hPr ▸ h.vote_early hd hdΔ h1 h2 hev h8 ht hP

end Slot

end Consensus.EpbsGoldilocks.LostPayload
end
