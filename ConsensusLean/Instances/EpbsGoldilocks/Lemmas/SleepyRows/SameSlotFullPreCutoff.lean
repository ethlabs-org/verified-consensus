module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.RecordLockSeedProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReselectCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadHeadCoverProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LiveStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ArmedLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PreBaseTip
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry

/-! # A same-slot FULL record before the slot's support cutoff

The pre-cutoff case of `SameSlotFullCover`: the reader's clock at the read cut is before
`ts(s) + 2Δ`. The record `c = ⟨X, FULL⟩` was selected optimistically before the reader held its
payload sample, so the selection's lock may have been clipped below `c`. At the first call whose
received state makes `c` ready (a message call: no other call adds envelopes or samples), the
optimistic step selects again at or above `c` and pushes a fast lock of the slot, which the HEAD
attempt keeps since `c` is now in the walk domain; later calls keep it (adv6 §43a). -/

public section

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- **Only a message call adds envelopes or samples**: the call's payload pools are those of its
received state for a message, and of its erased pre-state otherwise. -/
theorem step_payload (self : Fin sp.n) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) :
    let P := ((epbsAC sp).step self A Ψ t c).1
    let U := match c with
      | .message m => receive sp (eraseState A) t m
      | _ => eraseState A
    P.envelopes = U.envelopes ∧ P.observations = U.observations := by
  classical
  cases c with
  | tick =>
    exact ⟨tick_envelopes sp (eraseState A) (eraseFrame Ψ) t self,
      tick_observations _ (eraseState A) (eraseFrame Ψ) t self⟩
  | proposal =>
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.envelopes = _ ∧
      (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.observations = _
    unfold AC.proposal
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  | toFG => exact ⟨rfl, rfl⟩
  | message m =>
    exact ⟨(tryHead_envelopes ..).trans (optimistic_envelopes ..),
      (tryHead_observations _ ..).trans (optimistic_observations _ ..)⟩
  | block B =>
    refine ⟨(tryHead_envelopes ..).trans ((optimistic_envelopes ..).trans ?_),
      (tryHead_observations _ ..).trans ((optimistic_observations _ ..).trans ?_)⟩ <;>
      (dsimp only; split <;> rfl)
  | restart => exact ⟨rfl, rfl⟩

/-- **The optimistic step of a call, on the received state `U` at time `t`, selects a node at or
above `x`.** -/
def SelectsAbove (Φ : Frame sp.n) (t : Time) (U : State sp.n) (x : Node) : Prop :=
  ∃ y, Confirmation.optimisticSelect sp Φ t (joined sp U t) (veto sp U Φ t)
    (U.headView Φ (sp.slot t) ⊤) = some y ∧ Extends Φ x y

/-- **A selection at or above a domain node leaves a fast lock at or above it**: an inbound
optimistic step selecting `y` above `a` pushes a fast lock of the slot on `y`, and the HEAD
attempt that follows keeps it at or above `a` when `a` is in the walk domain. -/
theorem inbound_select_lock (self : Fin sp.n) {A : State sp.n} {Ψ : Frame sp.n} {t : Time}
    (c : (epbsAC sp).Call) (U : State sp.n) {a : Node}
    (hstep : ((epbsAC sp).step self A Ψ t c).1 =
      (tryHead sp (optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1)
    (hTree : (eraseFrame Ψ).tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame Ψ).tree)
    (hF : (eraseFrame Ψ).F ∈ (eraseFrame Ψ).tree)
    (hFa : Extends (eraseFrame Ψ) ⟨(eraseFrame Ψ).F.root, .pending⟩ a)
    (hdom : domain sp U (eraseFrame Ψ) (eraseFrame Ψ).tree a)
    (hsel : SelectsAbove (eraseFrame Ψ) t U a) :
    ∃ l ∈ ((epbsAC sp).step self A Ψ t c).1.locks, l.fast = true ∧ l.slot = sp.slot t ∧
      sp.slot t + 2 ≤ l.expiry ∧ Extends (eraseFrame Ψ) a l.target := by
  obtain ⟨y, hsel, hay⟩ := hsel
  obtain ⟨l₁, hl₁, hy, hf, hs, he⟩ := lockP_optimistic_of_select
    (P := fun l => l.target = y ∧ l.fast = true ∧ l.slot = sp.slot t ∧ sp.slot t + 2 ≤ l.expiry)
    hsel fun e he => ⟨rfl, rfl, rfl, he⟩
  have hdom₁ : domain sp (optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ)
      (eraseFrame Ψ).tree a := by
    obtain ⟨hh, hsm⟩ := optimistic_holds (Φ := eraseFrame Ψ) (t := t) U
    unfold domain at hdom ⊢
    rw [hh, hsm]
    exact hdom
  obtain ⟨x, hax, hx⟩ := tryHead_keeps_armed_lock (t := t) hTree hRoot hF hFa hdom₁ hl₁
    (by omega) (hy ▸ hay) (fun h => absurd h (by omega)) self
  rw [hstep]
  exact ⟨{l₁ with target := x}, hx, hf, hs, he, hax⟩

end AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}
  {s₀ : Start}

open Classical in
/-- **The pre-cutoff lock, given the re-selection at the first ready call.** Let the earlier read be
the record, a node `⟨X, FULL⟩`, and every call of the reader from the selection to the later cut be
in slot `s`. Then every state of the reader from the selection on in which the record is ready holds
a fast lock of slot `s`, expiring no earlier than `s + 2`, above it. The selection's own call pushes
it (`inbound_select_lock`, or the emitted HEAD's optimistic step); a later call first making the
record ready is a message call (`AC.step_payload`) whose selection `hre` re-pushes it; every other
call keeps it (`LaterRead.call_keeps_lock`). -/
private theorem preCutoff_lock_of_reselect {y : V} {i k j₀ q s : Nat}
    (h : LaterRead r s₀ y i k j₀ q s)
    (hcall_s : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))), j₀ ≤ j → j < k →
      (eventLog r y j)[p]? = some e → (Family.params (Reads.atCut r y j)).slot (evtTime r j) = s)
    {X : Beacon (Fintype.card V)} (hXH : X ∈ HonestBlocks r)
    (hXr : X.root = (confirmedReadAtCut r y i).root)
    (hXk : ReadyPayload X (Reads.atCut r y k).node.ac.holds (Reads.atCut r y k).node.ac.sampled id)
    (hsel₀ : ∀ e ℓ, (eventLog r y j₀)[q]? = some e → e.cut = .ac ℓ →
      ∃ U, OptimisticInput e ℓ (evtTime r j₀) U ∧
        AC.SelectsAbove (sp := Family.params (Reads.atCut r y j₀)) (eraseFrame ℓ.frame)
          (evtTime r j₀) U (confirmedReadAtCut r y i))
    (hre : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))) ℓ m, j₀ ≤ j → j < k →
      (j = j₀ → q < p) → (eventLog r y j)[p]? = some e → e.cut = .ac ℓ → ℓ.call = .message m →
      let U := AC.receive (Family.params (Reads.atCut r y j)) (eraseState e.acPre) (evtTime r j) m
      ReadyPayload X U.holds U.sampled id →
      AC.SelectsAbove (sp := Family.params (Reads.atCut r y j)) (eraseFrame ℓ.frame) (evtTime r j) U
        (confirmedReadAtCut r y i)) :
    ∃ l ∈ (Reads.atCut r y k).node.ac.locks, l.fast = true ∧ l.slot = s ∧ s + 2 ≤ l.expiry ∧
      RunExtends r (confirmedReadAtCut r y i) l.target := by
  classical
  have hv := h.run.clean.1
  have hjk := h.lt_later
  -- a call's store holds honest blocks
  have honest {j p : Nat} (hjk' : j < k) : (fgBeforeCall r y j p).tree ⊆ HonestBlocks r :=
    have hj1 : HonestCut r y (j + 1) := honestCut_of_le hv (by omega) h.cut
    fgBeforeCall_honestBlocks hv hj1.1 hj1.2
  -- the walk domain at a call where the record's payload is ready
  have hdomAt : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))) ℓ, j₀ ≤ j → j < k →
      (j = j₀ → q ≤ p) → (eventLog r y j)[p]? = some e → e.cut = .ac ℓ →
      ∀ A' : State (Fintype.card V), AC.GrowsPayload (eraseState e.acPre) A' →
      ReadyPayload X A'.holds A'.sampled id →
      Extends (eraseFrame ℓ.frame) ⟨(eraseFrame ℓ.frame).F.root, .pending⟩
        (confirmedReadAtCut r y i) ∧
      AC.domain (Family.params (Reads.atCut r y j)) A' (eraseFrame ℓ.frame)
        (eraseFrame ℓ.frame).tree (confirmedReadAtCut r y i) := by
    intro j p e ℓ h1 h2 h3 he hc A' hA' hR
    refine h.domain_at_call h1 h2 he h3 hc hA' fun _ _ B hB hBr => ?_
    rw [acCall_frame_eq_replay he hc] at hB
    obtain ⟨X', ⟨hX', -⟩, rfl⟩ := hB
    obtain rfl := honestBlocks_root_inj h.run.clean (honest h2 hX') hXH (hBr.trans hXr.symm)
    exact hR
  -- a call frame's ancestry, in the run
  have toRun : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))) ℓ, j < k →
      (eventLog r y j)[p]? = some e → e.cut = .ac ℓ → ∀ w,
      Extends (eraseFrame ℓ.frame) (confirmedReadAtCut r y i) w →
      RunExtends r (confirmedReadAtCut r y i) w := by
    intro j p e ℓ hjk' he hc w hxw
    rw [acCall_frame_eq_replay he hc] at hxw
    have hF := (Goldilocks.Store.cache_invariants _ _ _ _
      (reachable_fgBeforeCall (r := r) y j p)).1
    exact ⟨_, honest hjk' hF, extends_of_erase (Ψ := (fgBeforeCall r y j p).toFrame)
      (fun _ hB => honest hjk' hB.1) hxw⟩
  let ok (ls : List Lock) : Prop := ∃ l ∈ ls, l.fast = true ∧ l.slot = s ∧ s + 2 ≤ l.expiry ∧
    RunExtends r (confirmedReadAtCut r y i) l.target
  -- an inbound selection at or above the record leaves the lock
  have inbound : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))) ℓ, j₀ ≤ j →
      j < k → (j = j₀ → q ≤ p) → (eventLog r y j)[p]? = some e → e.cut = .ac ℓ →
      ∀ U, AC.GrowsPayload (eraseState e.acPre) U → ReadyPayload X U.holds U.sampled id →
      (∀ self, ((epbsAC (Family.params (Reads.atCut r y j))).step self e.acPre ℓ.frame
        (evtTime r j) ℓ.call).1 = (AC.tryHead (Family.params (Reads.atCut r y j))
          (AC.optimistic (Family.params (Reads.atCut r y j)) U (eraseFrame ℓ.frame) (evtTime r j))
          (eraseFrame ℓ.frame) (evtTime r j) self).1) →
      AC.SelectsAbove (sp := Family.params (Reads.atCut r y j)) (eraseFrame ℓ.frame) (evtTime r j) U
        (confirmedReadAtCut r y i) → ok e.acPost.locks := by
    intro j p e ℓ h1 h2 h3 he hc U hU hR hst hsel
    have hs := hcall_s j p e h1 h2 he
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
    obtain ⟨hFa, hD⟩ := hdomAt j p e ℓ h1 h2 h3 he hc U hU hR
    have hframe := acCall_frame_eq_replay he hc
    have hr := reachable_fgBeforeCall (r := r) y j p
    obtain ⟨l, hl, hf, hls, hle, hxl⟩ := AC.inbound_select_lock self ℓ.call U (hst self)
      (hframe ▸ AC.erase_finite hr) (hframe ▸ AC.erase_injOn hr) (hframe ▸ AC.erase_F_mem hr)
      hFa hD hsel
    rw [hstep] at hl
    exact ⟨l, hl, hf, hls.trans hs, hs ▸ hle, toRun j p e ℓ h2 he hc _ hxl⟩
  -- a call with the record ready before it keeps the lock
  have keep : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))) ℓ, j₀ ≤ j → j < k →
      (j = j₀ → q ≤ p) → (eventLog r y j)[p]? = some e → e.cut = .ac ℓ →
      ReadyPayload X (eraseState e.acPre).holds (eraseState e.acPre).sampled id →
      ok e.acPre.locks → ok e.acPost.locks := by
    intro j p e ℓ h1 h2 h3 he hc hR ⟨l, hl, hf, hs, hex, hxl⟩
    have hslot := hcall_s j p e h1 h2 he
    obtain ⟨w, hw, hxw⟩ := h.call_keeps_lock h2 he hc
      (hdomAt j p e ℓ h1 h2 h3 he hc _ (AC.GrowsPayload.refl _) hR) hl hxl (by omega) (by omega)
    exact ⟨_, hw, hf, hs, hex, toRun j p e ℓ h2 he hc w hxw⟩
  have rdyEq : ∀ {A B : State (Fintype.card V)}, B.envelopes = A.envelopes →
      B.observations = A.observations → ReadyPayload X A.holds A.sampled id →
      ReadyPayload X B.holds B.sampled id := fun henv hobs h =>
    readyPayload_mono h (fun _ hx => henv ▸ hx) (fun _ hx => hobs ▸ hx)
  -- the selection's own call
  have selCall : ∀ (e : LogEntry (Family.params (Reads.atCut r y j₀))) ℓ,
      (eventLog r y j₀)[q]? = some e → e.cut = .ac ℓ →
      ReadyPayload X e.acPost.holds e.acPost.sampled id → ok e.acPost.locks := by
    intro e ℓ he hc hR
    obtain ⟨U, hU, hsel⟩ := hsel₀ e ℓ he hc
    have hs := hcall_s j₀ q e le_rfl hjk he
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
    have hpay := AC.step_payload self e.acPre ℓ.frame (evtTime r j₀) ℓ.call
    rw [hstep] at hpay
    rcases hU with ⟨h, hh, b, hb, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨B, hB, rfl⟩
    · -- the selection of the emitted HEAD's optimistic step: its lock is in the result
      obtain ⟨y', hsel, hxy⟩ := hsel
      have ht : evtTime r j₀ < (Family.params (Reads.atCut r y j₀)).ts
          ((Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀)) +
          2 * (Family.params (Reads.atCut r y j₀)).Δ := by
        have h' := hsel
        unfold Confirmation.optimisticSelect at h'
        dsimp only at h'
        split at h'
        · rename_i hg; exact hg.2.2
        · cases h'
      have hpost := AC.step_head_emit (A := e.acPre) (Ψ := ℓ.frame) self ht ℓ.call h
        (by rw [hstep]; exact hh)
      rw [hstep] at hpost
      obtain ⟨l, hl, hy, hf, hls, hle⟩ := AC.lockP_optimistic_of_select
        (P := fun l => l.target = y' ∧ l.fast = true ∧
          l.slot = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) ∧
          (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) + 2 ≤ l.expiry)
        hsel fun ex hex => ⟨rfl, rfl, rfl, hex⟩
      rw [← hpost] at hl
      exact ⟨l, hl, hf, hls.trans hs, hs ▸ hle, hy ▸ toRun j₀ q e ℓ hjk he hc y' hxy⟩
    · rw [hm] at hpay
      exact inbound j₀ q e ℓ le_rfl hjk (fun _ => le_rfl) he hc _
        (AC.receive_growsPayload m) (rdyEq hpay.1.symm hpay.2.symm hR)
        (fun self' => by rw [hm]; rfl) hsel
    · rw [hB] at hpay
      refine inbound j₀ q e ℓ le_rfl hjk (fun _ => le_rfl) he hc _ ?_ ?_
        (fun self' => by rw [hB]; rfl) hsel
      · split <;> exact AC.growsPayload_iff.mpr ⟨fun _ h => h, fun _ h => h⟩
      · refine rdyEq ?_ ?_ hR
        · split <;> exact hpay.1.symm
        · split <;> exact hpay.2.symm
  -- a later call first making the record ready re-pushes the lock
  have readyCall : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))) ℓ, j₀ ≤ j →
      j < k → (j = j₀ → q < p) → (eventLog r y j)[p]? = some e → e.cut = .ac ℓ →
      ¬ ReadyPayload X (eraseState e.acPre).holds (eraseState e.acPre).sampled id →
      ReadyPayload X e.acPost.holds e.acPost.sampled id → ok e.acPost.locks := by
    intro j p e ℓ h1 h2 h3 he hc hnR hR
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
    have hpay := AC.step_payload self e.acPre ℓ.frame (evtTime r j) ℓ.call
    rw [hstep] at hpay
    by_cases hm : ∃ m, ℓ.call = .message m
    · obtain ⟨m, hcall⟩ := hm
      rw [hcall] at hpay
      have hRU := rdyEq hpay.1.symm hpay.2.symm hR
      exact inbound j p e ℓ h1 h2 (fun h => (h3 h).le) he hc _ (AC.receive_growsPayload m)
        hRU (fun self' => by rw [hcall]; rfl) (hre j p e ℓ m h1 h2 h3 he hc hcall hRU)
    · cases hcall : ℓ.call <;> rw [hcall] at hpay hm
      case message m => exact (hm ⟨m, rfl⟩).elim
      all_goals exact absurd (rdyEq hpay.1.symm hpay.2.symm hR) hnR
  -- one event of the reader, along the entries of its log
  have event : ∀ j, j₀ ≤ j → j < k →
      (j ≠ j₀ → ReadyPayload X (Reads.atCut r y j).node.ac.holds
        (Reads.atCut r y j).node.ac.sampled id → ok (Reads.atCut r y j).node.ac.locks) →
      ReadyPayload X (Reads.atCut r y (j + 1)).node.ac.holds
        (Reads.atCut r y (j + 1)).node.ac.sampled id →
      ok (Reads.atCut r y (j + 1)).node.ac.locks := by
    intro j h1 h2 hbase
    let good (p : Nat) (A : State (Fintype.card V)) : Prop :=
      (j = j₀ → q < p) → ReadyPayload X A.holds A.sampled id → ok A.locks
    -- `good` reads only the fields that link the log's entries
    have link {p : Nat} {A B : State (Fintype.card V)} (h : bare A = bare B) (hA : good p A) :
        good p B := fun hp hR => by
      simp only [bare, Prod.mk.injEq] at h
      obtain ⟨-, -, -, -, hl, -, -, henv, hobs, -⟩ := h
      exact hl ▸ hA hp (rdyEq henv hobs hR)
    refine ((logChain_atCut y j).forward (P := fun p b => ∀ A, bare A = b → good p A) 0
      (fun A hA => link hA.symm fun hq => hbase fun hj => Nat.not_lt_zero _ (hq hj))
      fun p e he hP A hA => link hA.symm fun hq hR => ?_).1 _ rfl (fun hj => ?_)
    · rw [Nat.zero_add] at hP hq
      have hP := hP e.acPre rfl
      cases hc : e.cut with
      | fg f =>
        have hpq : j = j₀ → q < p := by
          rintro rfl
          refine lt_of_le_of_ne (Nat.lt_succ_iff.mp (hq rfl)) ?_
          rintro rfl
          obtain ⟨e₀, he₀, ℓ₀, hℓ₀, -⟩ := slottedConfirmation_iff.mp h.selected
          cases he.symm.trans he₀
          cases hc.symm.trans hℓ₀
        exact link ((logChain_atCut y j).fg_eq (List.mem_of_getElem? he) hc).symm hP hpq hR
      | ac ℓ =>
        by_cases hsq : j = j₀ ∧ p = q
        · obtain ⟨rfl, rfl⟩ := hsq
          exact selCall e ℓ he hc hR
        have hpq : j = j₀ → q < p := fun hj => by
          have := hq hj
          have : p ≠ q := fun h => hsq ⟨hj, h⟩
          omega
        by_cases hRpre : ReadyPayload X (eraseState e.acPre).holds (eraseState e.acPre).sampled id
        · exact keep j p e ℓ h1 h2 (fun h => (hpq h).le) he hc hRpre (hP hpq hRpre)
        · exact readyCall j p e ℓ h1 h2 hpq he hc hRpre hR
    · subst hj
      obtain ⟨e₀, he₀, -⟩ := slottedConfirmation_iff.mp h.selected
      rw [Nat.zero_add]
      exact (List.getElem?_eq_some_iff.mp he₀).1
  have claim : ∀ n, j₀ + 1 ≤ n → n ≤ k → ReadyPayload X (Reads.atCut r y n).node.ac.holds
      (Reads.atCut r y n).node.ac.sampled id → ok (Reads.atCut r y n).node.ac.locks := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun h => event j₀ le_rfl h fun h => absurd rfl h
    | succ n hn ih => exact fun h => event n (by omega) h fun _ => ih (by omega)
  exact claim k (by omega) le_rfl hXk

/-- **A joined reader does not restart between a time `lo ≤ evtTime j₀` and a ready cut `k` whose
clock is before `lo + 18Δ`**: a restart needs the catch-up `19Δ` before a ready cut, so the reader
would tick, awake, just before the cut. -/
private theorem no_restart_before_cutoff (hv : (epbsSystem ep V).Valid r) {y : V} {j₀ k : Nat}
    (hk : ReadyCut r y k) {lo : Time} (hlo₀ : lo ≤ evtTime r j₀)
    (hpre : (Reads.atCut r y k).time < lo + 18 * r.1.ΔAC) :
    ∀ j, j₀ < j → j < k → ∀ w, r.2.events[j]? ≠ some (.restart y w) := by
  intro j hj hjk w hw
  have hΔ := r.1.ΔAC_pos
  have hwt : evtTime r j = w := evtTime_of_getElem hw
  have hjl := (List.getElem?_eq_some_iff.mp hw).1
  have hH := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon k hk.1
  have hready : ReadyRead ep r y (r.2.cutTime k) :=
    ⟨(evtTime_nonneg hv j).trans (cutTime_le hv hjk hk.1), hH, hk.2⟩
  have hw0 : 0 < w := (hv.restart_at_wake y w (List.mem_of_getElem? hw)).1
  have hwlo : lo ≤ w := hwt ▸ hlo₀.trans (evtTime_mono hv hj.le hjl)
  have hcut : w + 19 * r.1.ΔAC ≤ r.2.cutTime k := by
    rcases le_max_iff.mp (ready_restart_event_le hv hready hw (hwt ▸ cutTime_le hv hjk hk.1)) with
      h | h <;> linarith
  -- a tick just before the ready cut, while awake, puts the reader's clock past the bound
  have h1 : (1 : Time) ≤ r.1.ΔAC := hΔ
  have hle : r.2.cutTime k - 1 ≤ r.2.cutTime k := Int.sub_le_self _ (by decide)
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp (hv.tick_total y (r.2.cutTime k - 1) (by linarith)
    (hle.trans hH) (honestAt_of_le hle hk.2.1) (hk.2.2 _ (show max 0 (r.2.cutTime k -
      19 * r.1.ΔAC - 1) ≤ _ from max_le (by linarith) (by linarith)) hle))
  have hgk : g < k := by
    by_contra hgk
    have := cutTime_le hv (show k ≤ g + 1 by omega) (List.getElem?_eq_some_iff.mp hg).1
    change r.2.cutTime k ≤ evtTime r g at this
    rw [evtTime_of_getElem hg] at this
    change r.2.cutTime k ≤ r.2.cutTime k - 1 at this
    linarith
  have hclk := clock_ge_of_event hv hg rfl hgk
  change r.2.cutTime k - 1 ≤ (Reads.atCut r y k).time at hclk
  linarith

open Classical in
/-- **A same-slot FULL record that is itself the earlier read is covered by its lock** at a read cut
before the slot's support cutoff (`L.time < ts(s) + 2Δ`). Every call of the reader from the
selection to the read cut is in slot `s`, and the record's payload, ready at the read cut, was first
ready at one of them. The re-selection there is `reselect_of_select`: the reader stays honest and
joined (no restart since the selection, `no_restart_before_cutoff`), the call is in slot `s` before
its cutoff, the record's beacon is in the call frame, and fewer than half of the committee is
compromised (`committee_half_at`). -/
theorem LaterRead.coveringLock_before_cutoff {y : V} {i k j₀ q s : Nat}
    (h : LaterRead r s₀ y i k j₀ q s)
    (hopt : s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀))
    (hx : confirmedReadAtCut r y i = (Reads.atCut r y i).node.ac.latestConfirmed)
    (hfull : (confirmedReadAtCut r y i).status = .full)
    (hpre : (Reads.atCut r y k).time < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    CoveringLock r y k (confirmedReadAtCut r y i) := by
  have ⟨hv, hnc⟩ := h.run.clean
  have hΔ := r.1.ΔAC_pos
  have hck := h.cut
  -- the record's payload is ready at the read cut
  obtain ⟨X, hXv, hXr, hcase⟩ := h.domain
  have hXk := (hcase.resolve_left (by rw [hfull]; exact nofun)).1 hfull
  have hXH : X ∈ HonestBlocks r := honestBlocks_of_cut hv hck hXv.1.1
  -- the reader's calls are in slot `s`, before its cutoff
  have slot_ge (j : Nat) (z : Int) : 4 * r.1.ΔAC * z ≤ evtTime r j ↔
      z ≤ (Family.params (Reads.atCut r y j)).slot (evtTime r j) :=
    ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j)) (evtTime_nonneg hv j) z
  have hlo₀ := (slot_evtTime hv hopt).1
  have hbefore : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))), j < k →
      (eventLog r y j)[p]? = some e → evtTime r j < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    intro j p e h2 he
    obtain ⟨ev, hev, hn⟩ := eventLog_node he
    exact (evtTime_of_getElem hev ▸ clock_ge_of_event hv hev hn h2).trans_lt hpre
  have hcall_s : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))), j₀ ≤ j →
      j < k → (eventLog r y j)[p]? = some e →
      (Family.params (Reads.atCut r y j)).slot (evtTime r j) = s := by
    intro j p e h1 h2 he
    have hlo := (slot_ge j s).mp (hlo₀.trans (evtTime_mono hv h1 (h2.trans_le hck.1)))
    have hhi : ¬ ((s : Int) + 1 ≤ (Family.params (Reads.atCut r y j)).slot (evtTime r j)) :=
      fun h => by linarith [(slot_ge j _).mpr h, hbefore j p e h2 he]
    omega
  -- the selection's own call: a regular selection would be in the next slot
  obtain ⟨e₀, he₀, ℓ₀, hℓ₀, ⟨qt, hqt, hkd, hqs, -⟩ | ⟨-, U₀, hU₀, hsel₀⟩⟩ :=
    slottedConfirmation_iff.mp h.selected
  · linarith [hqs ▸ logged_regular_time hv he₀ hℓ₀ hqt hkd, (slot_evtTime hv hopt).2]
  obtain ⟨l, hl, -, hls, hle, hxl⟩ := preCutoff_lock_of_reselect h hcall_s hXH hXr hXk
    (fun e ℓ he hc => by
      cases he.symm.trans he₀
      cases hc.symm.trans hℓ₀
      exact ⟨U₀, hU₀, _, hx ▸ hsel₀, .refl⟩) fun j p e ℓ m h1 h2 h3 he hc hcall hRU => by
    -- the re-selection at the first call that makes the record ready
    have hj1 : HonestCut r y (j + 1) := honestCut_of_le hv (by omega) hck
    have hG : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = (confirmedReadAtCut r y i).root := by
      refine root_of_extends ⟨_, acCall_frame_eq_replay he hc ▸ AC.erase_F_mem
        (reachable_fgBeforeCall (r := r) y j p), rfl⟩
        (h.domain_at_call h1 h2 he (fun hj => (h3 hj).le) hc
          (AC.receive_growsPayload (t := evtTime r j) m) fun _ _ B hB hBr => ?_).1
      rw [acCall_frame_eq_replay he hc] at hB
      obtain ⟨X', ⟨hX', -⟩, rfl⟩ := hB
      obtain rfl := honestBlocks_root_inj h.run.clean
        (fgBeforeCall_honestBlocks hv hj1.1 hj1.2 hX') hXH (hBr.trans hXr.symm)
      exact hRU
    have hhj := hbefore j p e h2 he
    have hHalf := committee_half_at h.run y h.slot_le hlo₀ (slot_evtTime hv hopt).2
      (evtTime_bounds hv (h.lt_later.trans_le hck.1)).2
    have hd : evtTime r j ≤ evtTime r j₀ + 5 * r.1.ΔAC := by linarith
    rw [hopt] at hHalf hhj
    exact (reselect_of_select hv hnc he₀ hℓ₀ hU₀ hsel₀ (x := confirmedReadAtCut r y i)
      (by rw [hx]) h1 h3 he hc hj1.2 ((hcall_s j p e h1 h2 he).trans hopt) hhj
      (fun j' h1' h2' => no_restart_before_cutoff hv h.later hlo₀ (by linarith) j' h1' (by omega))
      hG (le_min hd (evtTime_bounds hv (h2.trans_le hck.1)).2) hHalf
      _ (Or.inr (Or.inl ⟨m, hcall, rfl⟩))).2
  exact h.coveringLock hl ((clock_slot_le hv hck.1 (by linarith)).trans (by omega)) hxl

end Consensus.EpbsGoldilocks

end
