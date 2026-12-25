module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenCall

/-! # Earlier HEAD transport at a deadline cast

The HEAD relay row: a HEAD ballot sent or admitted by an honest node reaches every honest node
whose relay deadline for it is not after its call, before that deadline (`HeadRelayRow`). It is
the HEAD part of the message rows of both `ACServiceBefore` and `PostStopService`, bounded by a
time `b` and relaying from a time `g`; `ACServiceBefore` supplies it from `0`
(`headRelayRow_of_service`), and so does `PostStopService` (`PostStopService.toService`).

With it, a ballot the proposer of slot `s + 1` admitted before its proposal is pooled, or capped by
two other ballots of its signer, at a voter's deadline cast `ts(s+1) + Δ` (`head_held_of_row`, the
relay argument of `head_held_before_of_max` from the row): so the proposer's held names are backed
at the voter's cast input. -/

public section

namespace Consensus.EpbsGoldilocks

open Family Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The HEAD relay row through `b`, relaying from `g`**: a HEAD ballot sent or admitted by an
honest node reaches every honest AC call whose relay deadline for it (from the later of the
send and `g`) is not after the call nor after `b`: by an AC call at an event before that
deadline, or held after such an event. -/
def HeadRelayRow (r : (epbsSystem ep V).Run) (b g : Time) : Prop :=
  ∀ (x : V) (i : Nat) (a : HeadVote (Fintype.card V)), r.2.point.HonestAt x (evtTime r i) →
    SendOrAdmitAt r x i (.head a) → 0 ≤ evtTime r i →
    ∀ (y : V) (j : Nat), r.2.point.HonestAt y (evtTime r j) →
      (∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
        (eventLog r y j)[q]? = some e ∧ e.cut = .ac ℓ) →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ b →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
      ∃ k ≤ j, (MsgCallAt r y k (.head a) ∨
        (epbsAC (Family.params (Reads.atCut r y (k + 1)))).holdsMsg
          (Reads.atCut r y (k + 1)).node.ac (.head a)) ∧
        evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC

variable {r : (epbsSystem ep V).Run}

/-- A HEAD relay at one receiver event. A receipt can be held either before or after
the serving event, depending on the service contract. -/
def HeadRelayed (r : (epbsSystem ep V).Run) (g : Time) (y : V) (j i : Nat)
    (a : HeadVote (Fintype.card V)) : Prop :=
  ∃ k ≤ j, (MsgCallAt r y k (.head a) ∨ ∃ c ≤ k + 1,
    ∃ u, (a, u) ∈ (Reads.atCut r y c).node.ac.heads) ∧
    evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC

def HeadRelayAt (r : (epbsSystem ep V).Run) (g : Time) (y : V) (j : Nat) : Prop :=
  ∀ x i a, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i (.head a) →
    0 ≤ evtTime r i → deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
    HeadRelayed r g y j i a

theorem headRelayAt_iff {g : Time} {y : V} {j : Nat} : HeadRelayAt r g y j ↔
    ∀ x i a, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i (.head a) →
      0 ≤ evtTime r i → deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
      HeadRelayed r g y j i a := Iff.rfl

theorem headRelayed_iff {g : Time} {y : V} {j i : Nat} {a : HeadVote (Fintype.card V)} :
    HeadRelayed r g y j i a ↔ ∃ k ≤ j, (MsgCallAt r y k (.head a) ∨ ∃ c ≤ k + 1,
      ∃ u, (a, u) ∈ (Reads.atCut r y c).node.ac.heads) ∧
      evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC := Iff.rfl

theorem HeadRelayAt.relay {g : Time} {y : V} {j : Nat} (h : HeadRelayAt r g y j)
    {x : V} {i : Nat} {a : HeadVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.head a))
    (h0 : 0 ≤ evtTime r i) (hd : deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j) :
    HeadRelayed r g y j i a := h x i a hx hs h0 hd

theorem headRelayAt_of_row {b g : Time} (hrow : HeadRelayRow r b g) {y : V} {j : Nat}
    (hy : r.2.point.HonestAt y (evtTime r j))
    (hc : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
        (eventLog r y j)[q]? = some e ∧ e.cut = .ac ℓ)
    (hb : evtTime r j ≤ b) : HeadRelayAt r g y j := by
  intro x i a hx ha h0 hd
  obtain ⟨k, hk, hcall | hheld, ht⟩ := hrow x i a hx ha h0 y j hy hc (hd.trans hb) hd
  · exact ⟨k, hk, Or.inl hcall, ht⟩
  · exact ⟨k, hk, Or.inr ⟨k + 1, le_rfl, hheld⟩, ht⟩

theorem headRelayAt_of_net {g z : Time} (hnet : NetService r g z) {y : V} {j : Nat}
    (hy : r.2.point.HonestAt y (evtTime r j)) (hc : IsCall r y j)
    (hz : evtTime r j ≤ z) : HeadRelayAt r g y j := by
  intro x i a hx ha _ hd
  obtain ⟨k, hk, hcall | hheld, ht⟩ := hnet.message x i (.head a) hx ha y j hy hc hz hd
  · exact ⟨k, hk, Or.inl hcall, ht⟩
  · exact ⟨k, hk, Or.inr ⟨k, Nat.le_succ _, hheld⟩, ht⟩

/-- Envelope relay at the receiver event, after the GST-adjusted deadline. -/
def EnvelopeRelayAt (r : (epbsSystem ep V).Run) (g : Time) (y : V) (j : Nat) : Prop :=
  ∀ x i P, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i (.envelope P) →
    0 ≤ evtTime r i → deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
    (Reads.atCut r y j).node.ac.holds P

theorem envelopeRelayAt_of_net (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {y : V} {j : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    (hc : IsCall r y j) (hz : evtTime r j ≤ z) : EnvelopeRelayAt r g y j := by
  intro x i P hx hs _ hd
  obtain ⟨u, -, hu⟩ := envelope_held_before_of_max hv hnet hx hs hy hc hz hd le_rfl
  exact ⟨u, hu⟩

/-- **The AC service supplies the HEAD relay row**: its message row serves the ballot at an
earlier entry before the deadline, by an AC call of it or held after that entry, hence held
after its event (`entry_heads_cut`). -/
theorem headRelayRow_of_service (hv : (epbsSystem ep V).Valid r) {g b : Time}
    (hsvc : ACService r g b) : HeadRelayRow r b g := by
  intro x i a hx hs _ y j hy ⟨q, e, ℓ, he, hℓ⟩ hdb hdj
  obtain ⟨use, -, k, p, e', hearl, he', hcase, hlt, -⟩ :=
    hsvc.message x i (.head a) hx hs y j q e ℓ hy he hℓ hdb hdj
  have hkj : k ≤ j := by rcases hearl with h | ⟨h, -⟩ <;> omega
  have hmem := List.mem_of_getElem? he'
  have hkl := lt_length_of_mem_eventLog hmem
  refine ⟨k, hkj, ?_, hlt⟩
  rcases hcase with ⟨-, ℓ', hℓ', hcall⟩ | hhold | ⟨-, ⟨ℓ', hℓ', hcall⟩, -⟩
  · exact Or.inl ⟨ℓ', ⟨hkl, e', hmem, hℓ'⟩, Or.inl hcall⟩
  · obtain ⟨t, ht⟩ : ∃ t, (a, t) ∈ e'.acPost.heads := hhold
    exact Or.inr ⟨t, entry_heads_cut hv y hmem _ ht⟩
  · exact Or.inl ⟨ℓ', ⟨hkl, e', hmem, hℓ'⟩, hcall⟩

/-- Post-stop service is service with the relay deadlines counted from the stop. -/
theorem PostStopService.toService {g : Time} (post : PostStopService r g) (b : Time) :
    ACService r g b where
  message x i m hx hs y j q _ _ hy he _ _ hd :=
    post.message x i m hx hs y j q hy (List.getElem?_eq_some_iff.mp he).1 hd
  relay x i B hx hB y j q hy hq _ hd := post.relay x i B hx hB y j q hy hq hd

/-- **A relayed HEAD ballot is held at a later call** of a node that did not restart after the
ballot's slot started: pooled, or capped by two other ballots of its signer, stamped before
`T`. The relay argument of `head_held_before_of_max`, from the row; the call is before the end
of the slot after the ballot's. -/
theorem head_held_of_relayAt (hv : (epbsSystem ep V).Valid r) {g : Time}
    {i : Nat} {a : HeadVote (Fintype.card V)}
    {T : Time} (hT : max (max (evtTime r i) g) (4 * r.1.ΔAC * a.slot) + r.1.ΔAC ≤ T)
    (hT8 : T ≤ 4 * r.1.ΔAC * a.slot + 8 * r.1.ΔAC)
    {y : V} {k : Nat} (hrow : HeadRelayed r g y k i a) (hkl : k < r.2.events.length)
    (hf : T ≤ evtTime r k)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    let H := (Reads.atCut r y k).node.ac.heads
    (∃ u < T, (a, u) ∈ H) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < T, (a₁, u) ∈ H) ∧
        ∃ u < T, (a₂, u) ∈ H := by
  intro H
  obtain ⟨k', hk'k, hcase, hlt⟩ := hrow
  have hk'S : evtTime r k' < T := hlt.trans_le ((deadline_le (S := 4 * r.1.ΔAC * a.slot)
    fun j hj => hrs j (hj.trans hk'k)).trans hT)
  have hk'lt : k' < k := lt_of_le_of_ne hk'k (by rintro rfl; exact hf.not_gt hk'S)
  have hk'l := hk'lt.trans hkl
  have hP := poolInv hv y k'
  -- the ballot is pooled or capped at a cut `j₀ ≤ k`, stamped by event `k'`
  obtain ⟨j₀, hj₀k, hIn⟩ : ∃ j₀ ≤ k, AC.HeadIn a (evtTime r k') (Reads.atCut r y j₀).node.ac := by
    rcases hcase with ⟨ℓ, ⟨-, e, he, hecut⟩, hℓ⟩ | ⟨c, hc, u, hu⟩
    · have hE : HeadEntry a e := headEntry_iff.mpr ⟨ℓ, hecut, hℓ⟩
      have hS := sends_of_entry he fun h => h.head a hE
      refine ⟨k' + 1, hk'lt, (hS.frame hv).hit (poolBound_atCut hv y hk'l hP)
        (poolInv_iff.mp hP).1 a ?_ e he hE⟩
      by_contra hw
      have h := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y k'))
        (show 0 ≤ evtTime r k' from (cutTime_succ_mem hv hk'l).1) ((a.slot : Int) + 2)).2 (by omega)
      change 4 * r.1.ΔAC * ((a.slot : Int) + 2) ≤ evtTime r k' at h
      linarith
    · obtain ⟨e, he, -, hue⟩ := (poolInv_iff.mp (poolInv hv y c)).2.2 _ hu
      exact ⟨c, hc.trans hk'lt, AC.headIn_iff.mpr
        (Or.inl ⟨u, hue.trans (evtTime_mono hv (by omega) hk'l), hu⟩)⟩
  -- a ballot of slot `s` pooled at `j₀`, stamped by a tick or delivery of `y` before `j₀`
  obtain ⟨x₀, hx₀, hx₀s⟩ : ∃ x₀ ∈ (Reads.atCut r y j₀).node.ac.heads, x₀.1.slot = a.slot := by
    rcases AC.headIn_iff.mp hIn with ⟨u, -, hm⟩ | ⟨a₁, -, -, -, -, -, -, h₁, -, ⟨u₁, -, hm₁⟩, -⟩
    exacts [⟨_, hm, rfl⟩, ⟨_, hm₁, h₁⟩]
  obtain ⟨-, hsl, hst⟩ := poolInv_iff.mp (poolInv hv y j₀)
  obtain ⟨h0, hsl⟩ := slotOk_iff.mp hsl x₀ hx₀
  obtain ⟨e, hej, hse, hxe⟩ := hst x₀ hx₀
  have hS : (4 * r.1.ΔAC * a.slot : Int) ≤ x₀.2 :=
    (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y j₀)) h0 a.slot).2
      (by rw [← hx₀s]; exact_mod_cast hsl)
  -- so `y` did not restart in `[j₀, k)`
  have hgrow := heads_persist hv y hj₀k fun j h1 h2 =>
    hse.no_restart hv (hS.trans hxe) hrs (hej.trans_le h1) h2
  exact (AC.headIn_iff.mp hIn).imp (fun ⟨u, hu, hm⟩ => ⟨u, hu.trans_lt hk'S, hgrow _ hm⟩)
    fun ⟨a₁, a₂, h1, h2, h3, h4, h5, h6, h7, ⟨u₁, hu₁, hm₁⟩, u₂, hu₂, hm₂⟩ =>
      ⟨a₁, a₂, h1, h2, h3, h4, h5, h6, h7, ⟨u₁, hu₁.trans_lt hk'S, hgrow _ hm₁⟩,
        u₂, hu₂.trans_lt hk'S, hgrow _ hm₂⟩

theorem head_held_of_row (hv : (epbsSystem ep V).Valid r) {b g : Time}
    (hrow : HeadRelayRow r b g)
    {x : V} {i : Nat} {a : HeadVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.head a))
    (hi0 : 0 ≤ evtTime r i)
    {T : Time} (hT : max (max (evtTime r i) g) (4 * r.1.ΔAC * a.slot) + r.1.ΔAC ≤ T)
    (hT8 : T ≤ 4 * r.1.ΔAC * a.slot + 8 * r.1.ΔAC)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k))
    (hc : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y k)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y k)))),
        (eventLog r y k)[q]? = some e ∧ e.cut = .ac ℓ)
    (hb : T ≤ b) (hf : T ≤ evtTime r k)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    let H := (Reads.atCut r y k).node.ac.heads
    (∃ u < T, (a, u) ∈ H) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < T, (a₁, u) ∈ H) ∧
        ∃ u < T, (a₂, u) ∈ H := by
  have hkl : k < r.2.events.length := by
    obtain ⟨q, e, -, he, -⟩ := hc
    exact lt_length_of_mem_eventLog (List.mem_of_getElem? he)
  -- Restrict the row to this ballot: the relay deadline, not the event, is bounded by `b`.
  have hdk := (deadline_le (r := r) (y := y) (k := k) (τ := max (evtTime r i) g)
    (δ := r.1.ΔAC) hrs).trans hT
  obtain ⟨j, hj, hcase, ht⟩ := hrow x i a hx hs hi0 y k hy hc (hdk.trans hb) (hdk.trans hf)
  exact head_held_of_relayAt hv hT hT8
    ⟨j, hj, hcase.imp id (fun h => ⟨j + 1, le_rfl, h⟩), ht⟩ hkl hf hrs

/-- **An admission by the proposal's proposer up to its proposal is due before a deadline cast** of
the proposal's slot `s + 1`: the proposer was honest at it, and the voter, not restarted since the
start of slot `s`, has the relay deadline for it at or before the cast. -/
private theorem proposer_admission_due (hv : (epbsSystem ep V).Valid r) {g : Time} {s i j k : Nat}
    {Q : Beacon (Fintype.card V)} (hQ : Proposed ep r i Q) (hs : Q.slot = s + 1) (hki : k ≤ i)
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hhs : h.slot = s + 1)
    (hhon : r.2.point.HonestAt (r.2.key Q.proposer) q.time)
    (hdl : q.time = 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC) (hg : g ≤ 4 * r.1.ΔAC * s) :
    r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r k) ∧ 0 ≤ evtTime r k ∧
      max (max (evtTime r k) g) (4 * r.1.ΔAC * s) + r.1.ΔAC ≤ q.time ∧
      (∀ j' ≤ j, RestartAt r y j' → evtTime r j' ≤ 4 * r.1.ΔAC * s) ∧
      deadline r y j (max (evtTime r k) g) r.1.ΔAC ≤ evtTime r j := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hQ.1).1
  have hki' := (evtTime_mono hv hki hil).trans_eq (evtTime_of_getElem hQ.1)
  change _ ≤ 4 * r.1.ΔAC * (Q.slot : Time) at hki'
  rw [hs] at hki'
  push_cast at hdl hki'
  have hT : max (max (evtTime r k) g) (4 * r.1.ΔAC * s) + r.1.ΔAC ≤ q.time := by
    have : max (max (evtTime r k) g) (4 * r.1.ΔAC * (s : Time)) ≤
        4 * r.1.ΔAC * s + 4 * r.1.ΔAC :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hrs := head_cast_restarts hv hq hh
  rw [hhs, Nat.add_sub_cancel] at hrs
  exact ⟨fun hf => hhon (r.2.point.faultyAt_mono (by linarith) hf),
    (cutTime_succ_mem hv (hki.trans_lt hil)).1, hT, hrs,
    ((deadline_le hrs).trans hT).trans_eq (head_cast_sends hv hq hh).2.1.symm⟩

/-- **The proposer's held names are backed at a deadline cast.** Let the proposer of slot
`s + 1`, honest through a voter's cast at the deadline `ts(s+1) + Δ`, have admitted each held
name of its proposal tally `p` (all of slot `s`) by its proposal event. Then each is
pooled at the voter's cut before the cast, or capped by two other ballots of its signer
(`head_held_of_row`), so it counts in any cast input `A` holding that pool. -/
theorem transport_backed_of_relayAt (hv : (epbsSystem ep V).Valid r) {g : Time}
    {s i j : Nat} {Q : Beacon (Fintype.card V)} (hQ : Proposed ep r i Q) (hs : Q.slot = s + 1)
    {p : Tally (Fintype.card V)}
    (hrecv : ∀ v ∈ p.heads.held, v.slot = s ∧
      ∃ k ≤ i, SendOrAdmitAt r (r.2.key Q.proposer) k (.head v))
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hhs : h.slot = s + 1)
    (hhon : r.2.point.HonestAt (r.2.key Q.proposer) q.time)
    (hdl : q.time = 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC)
    (hrow : HeadRelayAt r g y j)
    (hg : g ≤ 4 * r.1.ΔAC * s)
    {A : State (Fintype.card V)} (hA : (Reads.atCut r y j).node.ac.heads ⊆ A.heads) :
    ∀ v ∈ p.heads.held, A.heads.counts v := by
  intro v hv'
  obtain ⟨hvs, k, hki, hsend⟩ := hrecv v hv'
  obtain ⟨hx, hk0, hT, hrs, hd⟩ := proposer_admission_due hv hQ hs hki hq hh hhs hhon hdl hg
  obtain ⟨hsa, hjt, -, -⟩ := head_cast_sends hv hq hh
  rw [← hvs] at hT hrs
  have hheld := head_held_of_relayAt hv hT (by rw [hdl, hvs]; push_cast; linarith [r.1.ΔAC_pos])
    (hrow _ _ _ hx hsend hk0 hd) hsa.2.1 hjt.ge hrs
  rcases hheld with ⟨u, -, hu⟩ | ⟨a₁, a₂, h12, -, -, h1s, h2s, h1l, h2l, ⟨u₁, -, hu₁⟩, u₂, -, hu₂⟩
  · exact Or.inl (List.mem_map.mpr ⟨(v, u), hA hu, rfl⟩)
  · exact Or.inr ⟨a₁, List.mem_map.mpr ⟨(a₁, u₁), hA hu₁, rfl⟩, a₂,
      List.mem_map.mpr ⟨(a₂, u₂), hA hu₂, rfl⟩, h12, h1l, h2l, h1s, h2s⟩

/-! ### Envelope relay -/

/-- Envelope receipts persist from cut to cut. -/
theorem envelopes_persist (hv : (epbsSystem ep V).Valid r) (y : V) {i j : Nat} (hij : i ≤ j)
    (hj : j ≤ r.2.events.length) :
    ∀ x ∈ (Reads.atCut r y i).node.ac.envelopes, x ∈ (Reads.atCut r y j).node.ac.envelopes :=
  fun _ h => envelope_mono r.2 hv y hij hj h

/-- **An envelope sent or admitted by an honest node is held at a later honest AC call** whose
relay deadline for it is not after the call nor after `b` (`ACService`'s message row;
envelopes survive restarts). -/
theorem envelope_held_of_service (hv : (epbsSystem ep V).Valid r) {g b : Time}
    (hsvc : ACService r g b) {x : V} {i : Nat} {P : Envelope (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.envelope P))
    {y : V} {j : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    (hc : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
        (eventLog r y j)[q]? = some e ∧ e.cut = .ac ℓ)
    (hdb : deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ b)
    (hdj : deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j) :
    (Reads.atCut r y j).node.ac.holds P := by
  obtain ⟨q, e, ℓ, he, hℓ⟩ := hc
  have hjl := lt_length_of_mem_eventLog (List.mem_of_getElem? he)
  obtain ⟨use, -, k, p, e', hearl, he', hcase, hlt, -⟩ :=
    hsvc.message x i (.envelope P) hx hs y j q e ℓ hy he hℓ hdb hdj
  -- the serving event is before the call
  have hkj : k < j := by
    rcases hearl with h | ⟨rfl, -⟩
    · exact h
    · exact absurd (hlt.trans_le hdj) (lt_irrefl _)
  have hmem := List.mem_of_getElem? he'
  obtain ⟨u, hu⟩ : (Reads.atCut r y (k + 1)).node.ac.holds P := by
    rcases hcase with ⟨-, ℓ', hℓ', hcall⟩ | ⟨u, hu⟩ | ⟨hm, -⟩
    · have hE : EnvEntry P e' := envEntry_iff.mpr ⟨ℓ', hℓ', Or.inl hcall⟩
      exact (((sends_of_entry hmem fun h => h.env P hE).frame hv).ehit P e' hmem hE).resolve_right
        (envelope_root_ne_of_sendOrAdmit hv hs)
    · exact ⟨u, entry_envelopes_cut hv y hmem _ hu⟩
    · exact hm.elim
  exact ⟨u, envelopes_persist hv y hkj hjl.le _ hu⟩

theorem envelopeRelayAt_of_service (hv : (epbsSystem ep V).Valid r) {g b : Time}
    (hsvc : ACService r g b) {y : V} {j : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    (hc : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
        (eventLog r y j)[q]? = some e ∧ e.cut = .ac ℓ)
    (hb : evtTime r j ≤ b) : EnvelopeRelayAt r g y j := by
  intro x i P hx hs _ hd
  exact envelope_held_of_service hv hsvc hx hs hy hc (hd.trans hb) hd

/-- **The proposer's envelopes reach a deadline cast.** Let the proposer of slot `s + 1`, honest
through a voter's deadline cast, have admitted each of a list of envelopes at an event up to its
proposal. Then the voter holds each in any cast input holding its pre-cast receipts. -/
theorem transport_envelopes_of_relayAt (hv : (epbsSystem ep V).Valid r) {g : Time}
    {s i j : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : Proposed ep r i Q) (hs : Q.slot = s + 1) {P : Envelope (Fintype.card V)}
    (hrecv : ∃ k ≤ i, SendOrAdmitAt r (r.2.key Q.proposer) k (.envelope P))
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hhs : h.slot = s + 1)
    (hhon : r.2.point.HonestAt (r.2.key Q.proposer) q.time)
    (hdl : q.time = 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC)
    (hrelay : EnvelopeRelayAt r g y j) (hg : g ≤ 4 * r.1.ΔAC * s)
    {A : State (Fintype.card V)}
    (hA : ∀ x ∈ (Reads.atCut r y j).node.ac.envelopes, x ∈ A.envelopes) : A.holds P := by
  obtain ⟨k, hki, hsend⟩ := hrecv
  obtain ⟨hx, hk0, -, -, hd⟩ := proposer_admission_due hv hQ hs hki hq hh hhs hhon hdl hg
  obtain ⟨u, hu⟩ := hrelay _ _ _ hx hsend hk0 hd
  exact ⟨u, hA _ hu⟩

/-! ### The resolution fields from a shared earlier tree -/

section Resolve

variable {n : Nat}

/-- **A resolved HEAD stays resolved in another state and frame**, once the target's block of the
first frame is in the second, the state holds the second frame's blocks and, for a FULL target,
the binding envelope. -/
theorem headStamp_transport_of_mem {A U : State n} {Φ Ψ : Frame n} {s : Nat}
    {v : HeadVote n} {cut : Goldilocks.AC.ETime} (hvs : v.slot = s) (h : A.headStamp Φ v < cut)
    (hmem : ∀ B ∈ Φ.tree, B.root = v.target.root → B.slot ≤ s → B ∈ Ψ.tree)
    (hroot : ∀ B u, (B, u) ∈ A.blocks → B.root = v.target.root →
      ∀ C ∈ Φ.tree, C.root = v.target.root → C = B)
    (hBlocks : ∀ B ∈ Ψ.tree, ∃ t, (B, t) ∈ U.blocks)
    (hEnvelope : v.target.status = .full → ∀ E u, (E, u) ∈ A.envelopes →
      Goldilocks.AC.ETime.of u < cut → U.holds E) : U.headStamp Ψ v < ⊤ := by
  obtain ⟨⟨B,hB,hr,hs,hShape⟩,_,hFull⟩ := AC.headStamp_lt_iff.mp h
  have hBΨ : B ∈ Ψ.tree := hmem B hB hr (hs.trans_eq hvs)
  obtain ⟨t,ht⟩ := hBlocks B hBΨ
  have finite (u : Time) : Goldilocks.AC.ETime.of u < ⊤ :=
    WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
  refine AC.headStamp_lt_iff.mpr ⟨⟨B,hBΨ,hr,hs,hShape⟩,⟨B,t,ht,hr,finite t⟩,?_⟩
  intro hf
  obtain ⟨E,u,he,hcut,C,w,hC,hCr,hBind⟩ := hFull hf
  obtain ⟨z,hz⟩ := hEnvelope hf E u he hcut
  have heq := hroot C w hC hCr B hB hr
  exact ⟨E,z,hz,finite z,B,t,ht,hr,heq.symm ▸ hBind⟩

/-- **Supported names stay resolved at the cast, from the targets' blocks.** The proposer's
declaration is its unbounded slot-`s` view; each supported name whose target block is in the cast
frame stays resolved at the cast input. -/
theorem resolvedAtCast_of_shared {P U : State n} {Φ Ψ : Frame n} {s : Nat}
    {d : Declaration n Node} (hd : d = P.headView Φ s ⊤) {v : HeadVote n} (hv : v ∈ d.support)
    (hmem : ∀ B ∈ Φ.tree, B.root = v.target.root → B.slot ≤ s → B ∈ Ψ.tree)
    (hroot : ∀ v ∈ d.support, ∀ B u, (B, u) ∈ P.blocks → B.root = v.target.root →
      ∀ C ∈ Φ.tree, C.root = v.target.root → C = B)
    (hBlocks : ∀ B ∈ Ψ.tree, ∃ t, (B, t) ∈ U.blocks)
    (hEnvelope : ∀ v ∈ d.support, v.target.status = .full → ∀ E u, (E, u) ∈ P.envelopes →
      U.holds E) : U.headStamp Ψ v < ⊤ := by
  have hv' := hv
  rw [hd] at hv'
  obtain ⟨hheld, hst⟩ := AC.mem_read_support.mp hv'
  obtain ⟨-, -, hvs, -⟩ := AC.mem_read_held.mp hheld
  exact headStamp_transport_of_mem hvs hst hmem (hroot v hv) hBlocks
    (fun hf E u he _ => hEnvelope v hv hf E u he)

/-- **Frozen names are supported at the proposal, from the targets' blocks.** A name in the cast
input's frozen slot-`s` support that the proposer holds, with its target block in the proposer's
frame, is supported in the proposer's unbounded view, once the proposer holds its frame's blocks
and, for a FULL target, the envelope stamped before the freeze. -/
theorem resolvedAtProposal_of_shared {P U : State n} {Φ Ψ : Frame n} {s : Nat}
    {d : Declaration n Node} {freeze : Goldilocks.AC.ETime} (hd : d = P.headView Φ s ⊤)
    {v : HeadVote n} (hv : v ∈ (U.headView Ψ s freeze).support) (hheld : v ∈ d.held)
    (hmem : ∀ B ∈ Ψ.tree, B.root = v.target.root → B.slot ≤ s → B ∈ Φ.tree)
    (hroot : ∀ v ∈ (U.headView Ψ s freeze).support, ∀ B u, (B, u) ∈ U.blocks →
      B.root = v.target.root → ∀ C ∈ Ψ.tree, C.root = v.target.root → C = B)
    (hBlocks : ∀ B ∈ Φ.tree, ∃ t, (B, t) ∈ P.blocks)
    (hEnvelope : ∀ v ∈ (U.headView Ψ s freeze).support, v.target.status = .full →
      ∀ E u, (E, u) ∈ U.envelopes → Goldilocks.AC.ETime.of u < freeze → P.holds E) :
    v ∈ d.support := by
  obtain ⟨hUheld, hst⟩ := AC.mem_read_support.mp hv
  obtain ⟨-, -, hvs, -⟩ := AC.mem_read_held.mp hUheld
  rw [hd] at hheld ⊢
  exact AC.mem_read_support.mpr ⟨hheld, headStamp_transport_of_mem hvs hst hmem (hroot v hv)
    hBlocks (hEnvelope v hv)⟩

end Resolve

/-- **A held envelope receipt was sent or admitted by the node at an event no later than its
stamp**: a new receipt carries its event's time (`envelope_step`). -/
theorem envelope_admitted_stamped (hv : (epbsSystem ep V).Valid r) (y : V) {m : Nat}
    {P : Envelope (Fintype.card V)} {u : Time}
    (h : (P, u) ∈ (Reads.atCut r y m).node.ac.envelopes) :
    ∃ i < m, SendOrAdmitAt r y i (.envelope P) ∧ evtTime r i ≤ u := by
  induction m with
  | zero => cases h
  | succ m ih =>
    by_cases hm : (P, u) ∈ (Reads.atCut r y m).node.ac.envelopes
    · obtain ⟨i, hi, h⟩ := ih hm
      exact ⟨i, hi.trans m.lt_succ_self, h⟩
    have hml : m < r.2.events.length := by
      by_contra hc
      rw [(atCut_succ_other (r := r) y (i := m) fun ev he => by
        simp [List.getElem?_eq_none (not_lt.mp hc)] at he).1] at h
      exact hm h
    obtain ⟨i, hi, hs⟩ := envelope_admitted hv y (m := m + 1) ⟨u, h⟩
    have hu : u = evtTime r m := ((envelope_step r.2 hv y m hml).2 _ h).resolve_left hm
    exact ⟨i, hi, hs, hu ▸ evtTime_mono hv (Nat.lt_succ_iff.mp hi) hml⟩

/-- **Frozen names are supported at the proposal, from the AC service.** A FULL name the cast
input's frozen view supports has its binding envelope stamped before the freeze; the voter
admitted it by then (`envelope_admitted_stamped`), so it reached the proposer, ready at its
proposal, before the proposal (`envelope_held_of_service`), and the proposal's read state
keeps it (`proposalRead_receipts`). The rest is the shared earlier tree
(`resolvedAtProposal_of_shared`). -/
theorem resolvedAtProposal_of_relayAt (hv : (epbsSystem ep V).Valid r) {g : Time}
    {s i j : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : Proposed ep r i Q) (hs : Q.slot = s + 1)
    (hready : ReadyRead ep r (r.2.key Q.proposer) (evtTime r i))
    (hrelay : EnvelopeRelayAt r g (r.2.key Q.proposer) i) (hg : g ≤ 4 * r.1.ΔAC * s)
    {p : Tally (Fintype.card V)}
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hy : r.2.point.HonestAt y q.time)
    {A : State (Fintype.card V)}
    (hAenv : ∀ x ∈ A.envelopes, x ∈ (Reads.atCut r y (j + 1)).node.ac.envelopes)
    (hroot : ∀ B t, (B, t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B)
    {Φ : Frame (Fintype.card V)}
    (hd : p.heads = (eraseState (proposalRead ep r i (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac).headView Φ s ⊤)
    {F : Time} {v : HeadVote (Fintype.card V)}
    (hv' : v ∈ (A.headView q.frame s (Goldilocks.AC.ETime.of F)).support)
    (hheld : v ∈ p.heads.held)
    (hmem : ∀ B ∈ q.frame.tree, B.root = v.target.root → B.slot ≤ s → B ∈ Φ.tree)
    (hBlocks : ∀ B ∈ Φ.tree, ∃ t, (B, t) ∈ (eraseState (proposalRead ep r i (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac).blocks)
    (hF : F ≤ 4 * r.1.ΔAC * s + 3 * r.1.ΔAC) : v ∈ p.heads.support := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hQ.1).1
  have hit : evtTime r i = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    refine (evtTime_of_getElem hQ.1).trans ?_
    change 4 * r.1.ΔAC * (Q.slot : Time) = _
    rw [hs]; push_cast; ring
  have hP0 : (0 : Time) ≤ 4 * r.1.ΔAC * s := by positivity
  obtain ⟨hsa, hjt, -, -⟩ := head_cast_sends hv hq hh
  refine resolvedAtProposal_of_shared hd hv' hheld hmem
    (fun v _ B u hB hBr C hC hCr => hroot B u hB C hC (hCr.trans hBr.symm)) hBlocks ?_
  intro _ _ _ E u hEu hu
  have hu' : u < F := by simpa [Goldilocks.AC.ETime.of] using hu
  obtain ⟨k, hk, hsend, hku⟩ := envelope_admitted_stamped hv y (hAenv _ hEu)
  have hkj := (evtTime_mono hv (Nat.lt_succ_iff.mp hk) hsa.2.1).trans_eq hjt
  -- the proposer's restarts are before its awake window
  have hdk := deadline_le (r := r) (y := r.2.key Q.proposer) (k := i) (τ := max (evtTime r k) g)
    (δ := r.1.ΔAC) fun k hk hR => ready_restart_le hv hready hR (evtTime_mono hv hk hil)
  obtain ⟨w, hw⟩ := hrelay _ _ _ (fun hf => hy (r.2.point.faultyAt_mono hkj hf)) hsend
    (cutTime_succ_mem hv (hk.trans_le hsa.2.1)).1 (hdk.trans (by
      have : max (max (evtTime r k) g) (max 0 (evtTime r i - 19 * r.1.ΔAC)) ≤
          4 * r.1.ΔAC * s + 3 * r.1.ΔAC :=
        max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
      linarith))
  exact ⟨w, (proposalRead_receipts hv _ i (by positivity)).2 _ hw⟩

end Consensus.EpbsGoldilocks

end
