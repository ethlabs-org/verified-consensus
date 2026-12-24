module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Calls
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Blocked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

public section

/-! # Relay of a HEAD ballot before the next slot's freeze

A HEAD ballot sent or admitted by an honest node before `ts(s) + 2Δ` reaches every honest node
whose relay deadline falls before the freeze `ts(s+1) − Δ = ts(s) + 3Δ` of the next slot; when the
receiver did not restart after `ts(s)`, its pool still holds the ballot, stamped before the
freeze, or two other slot-`s` ballots of the same signer (the equivocation cap of the pool)
(`head_held_before_freeze`). This is stock Goldilocks' `CarryAt.holds` under its `joined` premise
(`Milestones/Spec/AC/Premises.lean`), at the event cut of the receiver.

The AC pool only grows, with fixed stamps, except at a restart (`HeadStep`); an AC receipt of
the ballot, or the node's own emission of it, leaves it pooled or capped (`HeadIn`).

At a cast the premises of the head relay hold: a HEAD in a tally is the caster's send in its
slot's voting window (`head_cast_sends`), and the caster did not restart after the previous
slot's start (`head_cast_restarts`, the cast's `joined`). So the previous slot's honest casts are
held at every later cast (`heads_relayed_at_cast`).

Every pooled HEAD was admitted, or emitted, by its node at its stamp (`pool_head_admitted`), and a
regular tally reads the whole pre-call pool of its slot at `ts(s+1) + 2Δ`, supporting only entries
stamped before `ts(s) + 2Δ` (`AC.RegTally`). So two regular reads of one slot hold each other's
resolved support, or an equivocation of its signer. -/

namespace Consensus.EpbsGoldilocks
open Family in
/-- **A pooled HEAD was admitted, or emitted, by the node at its stamp.** Every entry `(a, u)` of
`y`'s HEAD pool at cut `i` was sent or admitted by `y` at an event `j < i` at time `u`. -/
theorem pool_head_admitted {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {a : HeadVote (Fintype.card V)} {u : Time} (h : (a, u) ∈ (Reads.atCut r y i).node.ac.heads) :
    ∃ j < i, SendOrAdmitAt r y j (.head a) ∧ evtTime r j = u := by
  induction i with
  | zero => cases h
  | succ i ih =>
    by_cases hi : (a, u) ∈ (Reads.atCut r y i).node.ac.heads
    · obtain ⟨j, hj, hs⟩ := ih hi
      exact ⟨j, by omega, hs⟩
    · obtain ⟨hs, hu⟩ := admitted_event hv y i h hi
      exact ⟨i, by omega, hs, hu.symm⟩

open Family Model in
/-- `head_held_before_freeze` for a sender or admitter at any time, with the relay row's start
`max τ g` in place of `τ` (an admission before the GST relays from the GST), the stamps
bounded by any `T` between the relay deadline `max (max τ g) ts(s) + Δ` and the regular read at
`ts(s) + 6Δ`, and a call of `y` at or after `T` (not only after the freeze). -/
theorem head_held_before_call {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {a : HeadVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.head a))
    {T : Time} (hT : max (max (evtTime r i) g) (4 * r.1.ΔAC * a.slot) + r.1.ΔAC ≤ T)
    (hT6 : T ≤ 4 * r.1.ΔAC * a.slot + 6 * r.1.ΔAC)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k)
    (hz : evtTime r k ≤ z) (hf : T ≤ evtTime r k)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    let H := (Reads.atCut r y k).node.ac.heads
    (∃ u < T, (a, u) ∈ H) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < T, (a₁, u) ∈ H) ∧
        ∃ u < T, (a₂, u) ∈ H := by
  intro H
  have hd := (deadline_le (r := r) (τ := max (evtTime r i) g) (δ := r.1.ΔAC) hrs).trans hT
  obtain ⟨k', hk'k, hcase, hlt⟩ := hnet.message x i (.head a) hx hs y k hy hc hz (hd.trans hf)
  have hk'S : evtTime r k' < T := hlt.trans_le ((deadline_mono hv hk'k _ _).trans hd)
  have hk'lt : k' < k := lt_of_le_of_ne hk'k (by rintro rfl; exact hf.not_gt hk'S)
  have hk'l := hk'lt.trans hc.1
  have hP := poolInv hv y k'
  -- the ballot is pooled or capped at a cut `j₀ ≤ k`, stamped by event `k'`
  obtain ⟨j₀, hj₀k, hIn⟩ : ∃ j₀ ≤ k, AC.HeadIn a (evtTime r k') (Reads.atCut r y j₀).node.ac := by
    rcases hcase with ⟨ℓ, ⟨-, e, he, hecut⟩, hℓ⟩ | ⟨u, hu⟩
    · have hE : HeadEntry a e := headEntry_iff.mpr ⟨ℓ, hecut, hℓ⟩
      have hS := sends_of_entry he fun h => h.head a hE
      refine ⟨k' + 1, hk'lt, (hS.frame hv).hit (poolBound_atCut hv y hk'l hP)
        (poolInv_iff.mp hP).1 a ?_ e he hE⟩
      by_contra hw
      have h := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y k'))
        (show 0 ≤ evtTime r k' from (cutTime_succ_mem hv hk'l).1) ((a.slot : Int) + 2)).2 (by omega)
      change 4 * r.1.ΔAC * ((a.slot : Int) + 2) ≤ evtTime r k' at h
      linarith [r.1.ΔAC_pos]
    · obtain ⟨e, he, -, hue⟩ := (poolInv_iff.mp hP).2.2 _ hu
      exact ⟨k', hk'k, AC.headIn_iff.mpr (.inl ⟨u, hue.trans (evtTime_mono hv he.le hk'l), hu⟩)⟩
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

open Family Model in
/-- `head_held_before_call` at a call after the freeze. -/
theorem head_held_before_of_max {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {a : HeadVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.head a))
    {T : Time} (hT : max (max (evtTime r i) g) (4 * r.1.ΔAC * a.slot) + r.1.ΔAC ≤ T)
    (hT3 : T ≤ 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k)
    (hz : evtTime r k ≤ z)
    (_hd : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)
    (hf : 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ≤ evtTime r k)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    let H := (Reads.atCut r y k).node.ac.heads
    (∃ u < T, (a, u) ∈ H) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < T, (a₁, u) ∈ H) ∧
        ∃ u < T, (a₂, u) ∈ H :=
  head_held_before_call hv hnet hx hs hT (hT3.trans (by linarith [r.1.ΔAC_pos])) hy hc hz
    (hT3.trans hf) hrs

open Family Model in
/-- `head_held_before_freeze` for a sender or admitter at any time, with the relay row's start
`max τ g` in place of `τ`: an admission before the GST relays from the GST. -/
theorem head_held_before_freeze_of_max {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {a : HeadVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.head a))
    (hτ : max (evtTime r i) g < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k)
    (hz : evtTime r k ≤ z)
    (hd : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)
    (hf : 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ≤ evtTime r k)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    let H := (Reads.atCut r y k).node.ac.heads
    (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a, u) ∈ H) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a₁, u) ∈ H) ∧
        ∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a₂, u) ∈ H := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have h1 : max (max (evtTime r i) g) (4 * r.1.ΔAC * a.slot) <
      4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC := max_lt hτ (by linarith)
  exact head_held_before_of_max hv hnet hx hs (by linarith) le_rfl hy hc hz hd hf hrs

open Family Model in
/-- **A HEAD ballot is held before the next slot's freeze.** Let an honest `x` send or admit,
after the GST `g` and before `ts(s) + 2Δ`, a HEAD ballot `a` of slot `s`. At an honest call of `y`
whose relay deadline for it, and the freeze `ts(s) + 3Δ` of slot `s + 1`, are not after the call,
and with `y` not restarted after `ts(s)` (stock Goldilocks' `joined`), `y`'s pool before the call
holds `a`, or two other slot-`s` ballots of its signer (the pool's equivocation cap), stamped
before the freeze. -/
theorem head_held_before_freeze {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {a : HeadVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.head a))
    (hg : g ≤ evtTime r i) (hτ : evtTime r i < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k)
    (hz : evtTime r k ≤ z)
    (hd : deadline r y k (evtTime r i) r.1.ΔAC ≤ 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)
    (hf : 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ≤ evtTime r k)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    let H := (Reads.atCut r y k).node.ac.heads
    (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a, u) ∈ H) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a₁, u) ∈ H) ∧
        ∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a₂, u) ∈ H :=
  head_held_before_freeze_of_max hv hnet hx hs (by rwa [max_eq_left hg]) hy hc hz
    (by rwa [max_eq_left hg]) hf hrs

open Family in
/-- **A sent or admitted envelope is not rooted at genesis.** No AC call emits an envelope, and
a call adds only envelopes rooted away from genesis (`AC.envelopes_step_new`). -/
theorem envelope_root_ne_of_sendOrAdmit {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat}
    {P : Envelope (Fintype.card V)} (hs : SendOrAdmitAt r x i (.envelope P)) :
    P.root ≠ ep.genesisRoot := by
  obtain ⟨-, -, e, he, ℓ, hℓ, hcase⟩ := hs
  obtain ⟨self, hst⟩ := eventLog_ac_step r hv he hℓ
  rcases hcase with ⟨em, hem, hm⟩ | ⟨-, hpre, u, hu⟩
  · by_cases hc : ℓ.call = .restart
    · rw [hc] at hst
      have h2 : [] = ℓ.emits := congrArg Prod.snd hst
      rw [← h2] at hem
      cases hem
    · exact absurd hm ((AC.envelopes_step e.acPre ℓ.frame (evtTime r i) self ℓ.call hc).2.2 em
        (by rw [hst]; exact hem) P)
  · exact (AC.envelopes_step_new e.acPre ℓ.frame (evtTime r i) self ℓ.call (P, u)
      (by rw [hst]; exact hu)).resolve_left fun h => hpre ⟨u, h⟩

open Family in
/-- **An envelope is held by a time `T`.** Let an honest `x` send or admit the envelope `P` after
the GST `g`. At an honest call of `y` whose relay deadline for it is at most `T`, itself not after
the call, `y` holds `P` before the call, stamped before `T`. Envelopes survive restarts, so unlike
`head_held_before_freeze` no restart premise is needed; `T = ts(s) + 3Δ` is the freeze of slot
`s + 1`. -/
theorem envelope_held_before_of_max {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {P : Envelope (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.envelope P))
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k))
    (hc : IsCall r y k) (hz : evtTime r k ≤ z) {T : Time}
    (hd : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ T) (hf : T ≤ evtTime r k) :
    ∃ u < T, (P, u) ∈ (Reads.atCut r y k).node.ac.envelopes := by
  obtain ⟨k', hk'k, hcase, hlt⟩ := hnet.message x i (.envelope P) hx hs y k hy hc hz (hd.trans hf)
  have hk'T : evtTime r k' < T := hlt.trans_le ((deadline_mono hv hk'k _ _).trans hd)
  have hk'lt : k' < k := lt_of_le_of_ne hk'k (by rintro rfl; exact hf.not_gt hk'T)
  have hk'l := hk'lt.trans hc.1
  -- `P` is held at a cut `j₀ ≤ k' + 1`
  obtain ⟨j₀, hj₀, u, hu⟩ : ∃ j₀ ≤ k' + 1, ∃ u,
      (P, u) ∈ (Reads.atCut r y j₀).node.ac.envelopes := by
    rcases hcase with ⟨ℓ, ⟨-, e, he, hecut⟩, hℓ⟩ | hhold
    · have hE : EnvEntry P e := envEntry_iff.mpr ⟨ℓ, hecut, hℓ⟩
      exact ⟨k' + 1, le_rfl, (((sends_of_entry he fun h => h.env P hE).frame hv).ehit P e he
        hE).resolve_right (envelope_root_ne_of_sendOrAdmit hv hs)⟩
    · exact ⟨k', Nat.le_succ k', hhold⟩
  obtain ⟨i₀, hi₀, rfl, -⟩ := envelope_receipt_cut r.2 hv y (by omega) hu
  exact ⟨_, (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono i₀ (k' + 1)
    (hi₀.trans hj₀) hk'l).trans_lt hk'T, envelope_mono r.2 hv y (hj₀.trans hk'lt) hc.1.le hu⟩

open Family in
/-- **A cast is a send at a time in its slot's voting window.** An emitted HEAD `a` in a tally
of `v` at event `j` is sent by `v` at `j`, at the tally's time, which lies in
`[ts(a.slot), ts(a.slot) + Δ]`. -/
theorem head_cast_sends {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) :
    SendOrAdmitAt r v j (.head a) ∧ evtTime r j = q.time ∧
      4 * r.1.ΔAC * a.slot ≤ evtTime r j ∧ evtTime r j ≤ 4 * r.1.ΔAC * a.slot + r.1.ΔAC := by
  obtain ⟨e, he, het⟩ := cast_event r hv hq ha
  have ht : evtTime r j = q.time := (evtTime_of_getElem he).trans het
  obtain ⟨⟨c, hc, ℓ, hℓ, em, hem, hm⟩, -⟩ := mem_talliesAt hv hq ha
  obtain ⟨A, -, hs, hd, -⟩ := walkInput_of_head_cast r hv hq ha
  have hts := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r v j))
    (het ▸ (hv.in_horizon e (List.mem_of_getElem? he)).1) _).2 le_rfl
  rw [← hs] at hts hd
  exact ⟨⟨trivial, (List.getElem?_eq_some_iff.mp he).1, c, hc, ℓ, hℓ, .inl ⟨em, hem, hm⟩⟩, ht,
    ht ▸ hts, ht ▸ hd⟩

open Family in
/-- **A joined read bounds the restarts of its node.** When a state with the restart time of the cut
`i` is joined at `t`, every restart of `y` up to `i` is at or before the start of the slot before
`t`'s. -/
theorem restart_le_of_joined {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {A : State (Fintype.card V)} {t : Time} (hnr : ∀ w, r.2.events[i]? ≠ some (.restart y w))
    (hA : A.restartTime = (Reads.atCut r y i).node.ac.restartTime)
    (hj : AC.joined (params (Reads.atCut r y i)) A t) :
    ∀ j ≤ i, RestartAt r y j →
      evtTime r j ≤ 4 * r.1.ΔAC * (((params (Reads.atCut r y i)).slot t : Int) - 1) := by
  intro j hji hR
  obtain ⟨w, hw⟩ := restart_event hv hR
  unfold AC.joined at hj
  rw [hA] at hj
  rw [evtTime_of_getElem hw]
  exact WithBot.coe_le_coe.mp ((restart_le_atCut r hv y
    (lt_of_le_of_ne hji (by rintro rfl; exact hnr w hw)) hw).trans hj)

open Family in
/-- **A reader ticks at the freeze before its read.** When `y` makes a call `i` after the freeze
`ts(s) + 3Δ` and did not restart after `ts(s)`, it ticks at the freeze, honestly, and its pool there
persists to the call. -/
theorem freeze_tick {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {y : V} {i s : Nat}
    (hc : IsCall r y i) (hnr : ∀ w, r.2.events[i]? ≠ some (.restart y w))
    (hf : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC < evtTime r i) (hy : r.2.point.HonestAt y (evtTime r i))
    (hrs : ∀ j ≤ i, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * s) :
    ∃ k < i, r.2.events[k]? = some (.tick y (4 * r.1.ΔAC * s + 3 * r.1.ΔAC)) ∧
      evtTime r k = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧ r.2.point.HonestAt y (evtTime r k) ∧
      ∀ x ∈ (Reads.atCut r y k).node.ac.heads, x ∈ (Reads.atCut r y i).node.ac.heads := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨k, hk⟩ := tick_before hv hc hnr (by positivity) hf.le hy
    fun j hj hR => (hrs j hj hR).trans_lt (by linarith)
  have hkt : evtTime r k = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := evtTime_of_getElem hk
  have hki : k < i := by
    by_contra hn
    exact (evtTime_mono hv (not_lt.mp hn) (List.getElem?_eq_some_iff.mp hk).1).not_gt (hkt ▸ hf)
  refine ⟨k, hki, hk, hkt, fun h => hy (r.2.point.faultyAt_mono (evtTime_mono hv hki.le hc.1) h),
    heads_persist hv y hki.le fun j h1 h2 w hw => ?_⟩
  have := hrs j h2.le (atCut_succ_restart y hw).2.1
  linarith [evtTime_mono hv h1 (h2.trans hc.1)]

open Family in
/-- **A caster did not restart after the previous slot started.** With an emitted HEAD `a` in
a tally of `v` at event `j`, every restart of `v` up to `j` is at or before `ts(a.slot − 1)`
(the cast's `joined`). -/
theorem head_cast_restarts {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) :
    ∀ j' ≤ j, RestartAt r v j' → evtTime r j' ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := by
  intro j' hj' hR
  obtain ⟨A, -, hs, -⟩ := walkInput_of_head_cast r hv hq ha
  have hle : (((params (Reads.atCut r v j)).slot q.time : Int) - 1) ≤ (a.slot - 1 : Nat) := by
    rw [show a.slot = (params (Reads.atCut r v j)).slot q.time from hs]
    omega
  exact (restart_le_of_joined hv (sends_of_talliesAt hv hq).not_restart rfl
    (mem_talliesAt hv hq ha).2.1 j' hj' hR).trans
    (mul_le_mul_of_nonneg_left hle (by linarith [r.1.ΔAC_pos]))

/-- The start of a slot, from the start of the one before. -/
private theorem slot_start_pred (Δ : Time) {s : Nat} (hs : 1 ≤ s) :
    4 * Δ * s = 4 * Δ * (s - 1 : Nat) + 4 * Δ := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  push_cast [Nat.add_sub_cancel]
  ring

open Family in
/-- **The previous slot's honest ballots are held at a cast.** Let `v` cast a HEAD `a` of slot
`s + 1 ≥ 1` at event `j`, honestly, with the GST `g` at or before `ts(s)` and `j` before `z`.
Then at the cut before `j`, `v` holds every honest slot-`s` cast, stamped before the freeze
`ts(s) + 3Δ`, or two other slot-`s` ballots of its signer so stamped. This discharges the head
relay from `NetService` (`head_held_before_freeze` with `head_cast_sends` and
`head_cast_restarts`). -/
theorem heads_relayed_at_cast {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hav : r.2.point.HonestAt v q.time) (h1 : 1 ≤ a.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) (hz : evtTime r j ≤ z) :
    ∀ (x : V) (c : HeadVote (Fintype.card V)) (jc : Nat) (qc : Tally (Fintype.card V)),
      qc ∈ Reads.talliesAt r x jc → qc.emittedHead = some c → r.2.point.HonestAt x qc.time →
      c.slot = a.slot - 1 →
      let H := (Reads.atCut r v j).node.ac.heads
      let F := 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC
      (∃ u, u < F ∧ (c, u) ∈ H) ∨
      ∃ c₁ c₂ : HeadVote (Fintype.card V), c₁ ≠ c₂ ∧ c₁ ≠ c ∧ c₂ ≠ c ∧
        c₁.signer = c.signer ∧ c₂.signer = c.signer ∧ c₁.slot = a.slot - 1 ∧
        c₂.slot = a.slot - 1 ∧ (∃ u, u < F ∧ (c₁, u) ∈ H) ∧ ∃ u, u < F ∧ (c₂, u) ∈ H := by
  intro x c jc qc hqc hc hxc hcs
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨hsa, hta, hla, -⟩ := head_cast_sends hv hq ha
  obtain ⟨hsc, htc, hlc, hrc⟩ := head_cast_sends hv hqc hc
  have hrs := head_cast_restarts hv hq ha
  rw [slot_start_pred _ h1] at hla
  rw [← hcs] at hg hrs hla ⊢
  have hd := deadline_le (r := r) (y := v) (k := j) (τ := evtTime r jc) (δ := r.1.ΔAC) hrs
  have hm : max (evtTime r jc) (4 * r.1.ΔAC * c.slot) ≤ 4 * r.1.ΔAC * c.slot + r.1.ΔAC :=
    max_le hrc (by linarith)
  obtain ⟨-, hjl, e, he, -⟩ := hsa
  exact head_held_before_freeze hv hnet (htc ▸ hxc) hsc (hg.trans hlc) (by linarith) (hta ▸ hav)
    ⟨hjl, List.ne_nil_of_mem he⟩ hz (by linarith) (by linarith) hrs

open Family in
/-- The reader of a regular tally of slot `s` did not restart after `ts(s)`. -/
theorem regular_read_restarts {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {A : State (Fintype.card V)} {q : Tally (Fintype.card V)}
    (hnr : ∀ w, r.2.events[i]? ≠ some (.restart y w))
    (hA : A.restartTime = (Reads.atCut r y i).node.ac.restartTime)
    (hR : AC.RegTally (sp := params (Reads.atCut r y i)) A q) :
    ∀ j ≤ i, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * q.slot := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨htime, hjoin, -⟩ := AC.regTally_iff.mp hR
  have hs : (params (Reads.atCut r y i)).slot q.time = q.slot + 1 := by
    refine ProtocolBlocks.slot_of_mem _ (q.slot + 1) ?_ ?_ <;> rw [htime]
    · change 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) ≤
        4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC
      linarith
    · change 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC <
        4 * r.1.ΔAC * ((q.slot + 1 + 1 : Nat) : Int)
      push_cast
      linarith
  have h := restart_le_of_joined hv hnr hA hjoin
  rw [hs] at h
  push_cast at h
  rwa [add_sub_cancel_right] at h

open Family in
/-- The reader half of the regular-read relay: a slot-`s` HEAD `a` that an honest `v₁` pooled by its
event `i₁`, stamped before `ts(s) + 2Δ`, is held, or equivocated, by an honest regular read of slot
`s` when the service horizon covers the freeze `ts(s) + 3Δ`. -/
private theorem regular_read_holds {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {v₁ v₂ : V} {i₁ i₂ : Nat} (hl₁ : i₁ < r.2.events.length)
    (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (i₁ + 1))) {a : HeadVote (Fintype.card V)} {u : Time}
    (hau : (a, u) ∈ (Reads.atCut r v₁ (i₁ + 1)).node.ac.heads) {s : Nat}
    (hu : u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) (has : a.slot = s)
    {q₂ : Tally (Fintype.card V)} (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .regular)
    (hs₂ : q₂.slot = s) (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1)))
    (hg : g ≤ 4 * r.1.ΔAC * s) (hz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z) :
    a ∈ q₂.heads.held ∨ ∃ a₁ ∈ q₂.heads.held, ∃ a₂ ∈ q₂.heads.held,
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = a.slot ∧ a₂.slot = a.slot := by
  subst has
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨j, hj, hsj, rfl⟩ := pool_head_admitted hv hau
  have hx : r.2.point.HonestAt v₁ (evtTime r j) := fun hf =>
    hh₁ (r.2.point.faultyAt_mono (evtTime_mono hv (Nat.le_of_lt_succ hj) hl₁) hf)
  -- the reader: its tick at `ts(s) + 6Δ`, joined
  obtain ⟨hl₂, hne₂, hnr₂, hqt₂, A₂, hR₂, hA₂L, -, hA₂r, -⟩ := regular_event hv v₂ hq₂ hk₂
  have hrs := regular_read_restarts hv hnr₂ hA₂r hR₂
  obtain ⟨htime, -, hheld, -⟩ := AC.regTally_iff.mp hR₂
  rw [hs₂] at htime hrs
  change q₂.time = 4 * r.1.ΔAC * ((a.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at htime
  push_cast at htime
  obtain ⟨k, hki, hk, hkt, hyk, hpers⟩ :=
    freeze_tick hv ⟨hl₂, hne₂⟩ hnr₂ (by linarith) hh₂ hrs
  have hrsk := fun j' (hj' : j' ≤ k) => hrs j' (hj'.trans hki.le)
  have hm : max (evtTime r j) g < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC := max_lt hu (by linarith)
  have hm' := max_lt hm (show 4 * r.1.ΔAC * (a.slot : Time) < _ by linarith)
  have inHeld {c : HeadVote (Fintype.card V)} (hcs : c.slot = a.slot) {u}
      (hu : (c, u) ∈ (Reads.atCut r v₂ k).node.ac.heads) : c ∈ q₂.heads.held :=
    hheld c u (hA₂L _ (hpers _ hu)) (hcs.trans hs₂.symm)
  exact (head_held_before_freeze_of_max hv hnet hx hsj hm hyk (tick_isCall hv hk) (hkt ▸ hz)
    ((deadline_le hrsk).trans (by linarith)) hkt.ge hrsk).imp
    (fun ⟨_, _, hm⟩ => inHeld rfl hm)
    fun ⟨a₁, a₂, h12, h1, h2, hs1, hs2, hl1, hl2, ⟨_, _, hm₁⟩, _, _, hm₂⟩ =>
      ⟨a₁, inHeld hl1 hm₁, a₂, inHeld hl2 hm₂, h12, h1, h2, hs1, hs2, hl1, hl2⟩

open Family in
/-- Every HEAD that a regular read of slot `s` at an honest node supports is held, or
equivocated, by an honest regular read of slot `s`. The service horizon `z` need only cover the
freeze `ts(s) + 3Δ`, at which the reader ticks before its read (it did not restart after `ts(s)`, so
it was awake, `tick_before`). -/
theorem regular_supporters_relayed' {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {v₁ v₂ : V} {i₁ i₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {s : Nat} (hq₁ : q₁ ∈ Reads.talliesAt r v₁ i₁) (hk₁ : q₁.kind = .regular)
    (hs₁ : q₁.slot = s) (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (i₁ + 1)))
    (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .regular) (hs₂ : q₂.slot = s)
    (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1))) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z) :
    ∀ a ∈ q₁.heads.support, a ∈ q₂.heads.held ∨ ∃ a₁ ∈ q₂.heads.held, ∃ a₂ ∈ q₂.heads.held,
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = a.slot ∧ a₂.slot = a.slot := by
  intro a ha
  obtain ⟨hl₁, -, -, -, A₁, hR₁, -, hA₁, -⟩ := regular_event hv v₁ hq₁ hk₁
  obtain ⟨u, hu, hau, has⟩ := (AC.regTally_iff.mp hR₁).2.2.2.1 a ha
  rw [hs₁] at hu has
  exact regular_read_holds hv hnet hl₁ hh₁ (hA₁ _ hau) hu has hq₂ hk₂ hs₂ hh₂ hg hdz

open Family in
/-- Every HEAD that an optimistic read of slot `s` at an honest node supports is held, or
equivocated, by an honest regular read of slot `s`. The service horizon `z` need only cover the
freeze `ts(s) + 3Δ`, at which the reader ticks before its read (it did not restart after `ts(s)`, so
it was awake, `tick_before`). -/
theorem optimistic_supporters_relayed' {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {v₁ v₂ : V} {i₁ i₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {s : Nat} (hl₁ : i₁ < r.2.events.length) (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (i₁ + 1)))
    (hq₁ : q₁ ∈ Reads.talliesAt r v₁ i₁) (hk₁ : q₁.kind = .optimistic) (hs₁ : q₁.slot = s)
    (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .regular) (hs₂ : q₂.slot = s)
    (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1))) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z) :
    ∀ a ∈ q₁.heads.support, a ∈ q₂.heads.held ∨ ∃ a₁ ∈ q₂.heads.held, ∃ a₂ ∈ q₂.heads.held,
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = a.slot ∧ a₂.slot = a.slot := by
  intro a ha
  obtain ⟨-, hlt, hsup⟩ := AC.optTally_iff.mp (optimistic_event hv v₁ hq₁ hk₁)
  obtain ⟨u, hau, has⟩ := hsup a ha
  rw [hs₁] at has hlt
  -- the stamp is at most the read's event time
  obtain ⟨e, he, -, hue⟩ := (poolInv_iff.mp (poolInv hv v₁ (i₁ + 1))).2.2 _ hau
  have hue := hue.trans (evtTime_mono hv (Nat.le_of_lt_succ he) hl₁)
  rw [← show q₁.time = evtTime r i₁ from (tally_frame_retained r.2 hv v₁ i₁ hl₁ q₁ hq₁).1] at hue
  exact regular_read_holds hv hnet hl₁ hh₁ hau (hue.trans_lt hlt) has hq₂ hk₂ hs₂ hh₂ hg hdz

open Family in
/-- **An honest cast's target reaches a reader by a time `T`.** Let an honest `x` cast a HEAD `a`
at event `j` and hold a block `D` of its target root at the next cut. At an honest call `k` of `y`
at or after `T`, when `y` restarts only up to `S`, the relay from the cast is over by `T`, and `D`
is above `y`'s finalized block, `y` holds `D`, with an AC block entry stamped before `T`, and for a
FULL target an envelope binding it, also so stamped. -/
theorem cast_target_relayed {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z S T : Time}
    (hnet : NetService r g z) {x : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r x j) {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hax : r.2.point.HonestAt x q.time) {D : Beacon (Fintype.card V)}
    (hD : D ∈ (Reads.atCut r x (j + 1)).node.fg.tree) (hDr : D.root = a.target.root)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k)
    (hz : evtTime r k ≤ z) (hT0 : 0 < T) (hTk : T ≤ evtTime r k)
    (hrs : ∀ j' ≤ k, RestartAt r y j' → evtTime r j' ≤ S)
    (hT : max (max (evtTime r j) g) S + r.1.ΔAC ≤ T)
    (hanc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F D) :
    D ∈ (Reads.atCut r y k).node.fg.tree ∧
      (∃ u < T, (eraseBlock D, u) ∈ (Reads.atCut r y k).node.ac.blocks) ∧
      (a.target.status = .full → ∃ E, ∃ u < T, (E, u) ∈ (Reads.atCut r y k).node.ac.envelopes ∧
        E.Binds (eraseBlock D) id) := by
  obtain ⟨hsa, hta, -⟩ := head_cast_sends hv hq ha
  have hjl := hsa.2.1
  -- an event of `x` up to `j` is honest and its relay deadline at `y` is at most `T`
  have hxi {i : Nat} (hi : i < j + 1) : r.2.point.HonestAt x (evtTime r i) := fun hf =>
    hax (r.2.point.faultyAt_mono (hta ▸ evtTime_mono hv (Nat.le_of_lt_succ hi) hjl) hf)
  have hdl {i : Nat} (hi : i < j + 1) : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ T := by
    refine (deadline_le hrs).trans (le_trans ?_ hT)
    gcongr
    exact evtTime_mono hv (Nat.le_of_lt_succ hi) hjl
  have hent : D ∈ (Reads.atCut r y k).node.fg.tree ∧
      ∃ u < T, (eraseBlock D, u) ∈ (Reads.atCut r y k).node.ac.blocks := by
    rcases tree_first x hD with h0 | ⟨i, hi, hn, hD1⟩
    · have h0 : D ∈ (Reads.atCut r y 0).node.fg.tree := h0
      obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).1 D h0
      obtain rfl : u = 0 := (Prod.mk.inj (List.mem_singleton.mp hu)).2
      exact ⟨fg_blocks_mono hv y (Nat.zero_le k) h0, 0, hT0, blocks_persist hv y (Nat.zero_le k) hu⟩
    · obtain ⟨k', hk'k, hA, hlt⟩ := hnet.block _ i D (hxi hi) (.inl (new_block hv x hn hD1).1) y k
        hy hc hz ((hdl hi).trans hTk) hanc
      have hk'T := hlt.trans_le ((deadline_mono hv hk'k _ _).trans (hdl hi))
      have hk'lt : k' < k := lt_of_le_of_ne hk'k (by rintro rfl; exact hTk.not_gt hk'T)
      obtain ⟨u, hu, hut⟩ := stored_block_entry hv y hA.1 hk'lt (accept_tree hv hA)
      exact ⟨fg_blocks_mono hv y hk'lt (accept_tree hv hA), u, hut.trans_lt hk'T, hu⟩
  refine ⟨hent.1, hent.2, fun hfull => ?_⟩
  -- the caster's frame block of the target is `D`, bound by an envelope it held
  obtain ⟨-, -, hfr, -⟩ := mem_talliesAt hv hq ha
  obtain ⟨B, hB, hBr, p, hp, hpb⟩ := AC.fullReady_iff.mp hfr (cast_frame_F_mem r hv hq ha) hfull
  obtain ⟨D', hD', rfl⟩ := (tally_frame_retained r.2 hv x j hjl q hq).2 hB
  obtain rfl : D' = D := Option.some.inj ((show (Reads.atCut r x (j + 1)).node.fg.blocks D'.root =
    some D' from hD').symm.trans ((congrArg _ (hBr.trans hDr.symm)).trans hD))
  obtain ⟨i, hi, hs⟩ := envelope_admitted hv x hp
  obtain ⟨u, huT, hu⟩ := envelope_held_before_of_max hv hnet (hxi hi) hs hy hc hz (hdl hi) hTk
  exact ⟨p, u, huT, hu, hpb⟩

open Family in
/-- **The previous slot's honest targets are resolved at a cast.** Let `v` cast a HEAD `a` of slot
`s + 1 ≥ 1` at event `j`, honestly, with the GST `g` at or before `ts(s)` and `j` before `z`, and
let an honest `x` cast a slot-`s` HEAD `c` at event `jc`, holding a block `Bc` of `c`'s target root
at the next cut, with `Bc` above `v`'s finalized block. Then at the cut before `j`, `v` holds an AC
block entry of `c`'s target root stamped before the freeze `ts(s) + 3Δ`, and for a FULL target an
envelope binding it, also so stamped. It comes from `NetService`'s block row; the envelope is the
one `x`'s cast readiness held (`AC.FullReady`), relayed by the message row. -/
theorem resolved_relayed {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {a : HeadVote (Fintype.card V)} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (ha : q.emittedHead = some a) (hav : r.2.point.HonestAt (r.2.key a.signer) q.time)
    (h1 : 1 ≤ a.slot) (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) (hz : r.2.cutTime (j + 1) ≤ z)
    {c : HeadVote (Fintype.card V)} {jc : Nat} {qc : Tally (Fintype.card V)}
    (hqc : qc ∈ Reads.talliesAt r (r.2.key c.signer) jc) (hc : qc.emittedHead = some c)
    (hcv : r.2.point.HonestAt (r.2.key c.signer) qc.time) (hcs : c.slot = a.slot - 1)
    {Bc : Beacon (Fintype.card V)}
    (hBc : Bc ∈ (Reads.atCut r (r.2.key c.signer) (jc + 1)).node.fg.tree)
    (hBr : Bc.root = c.target.root)
    (hanc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F Bc) :
    let y := r.2.key a.signer
    let F := 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC
    (∃ B u, (B, u) ∈ (Reads.atCut r y j).node.ac.blocks ∧ B.root = c.target.root ∧ u < F) ∧
    (c.target.status = .full → ∃ B e u, (B, u) ∈ (Reads.atCut r y j).node.ac.blocks ∧
      B.root = c.target.root ∧ e.Binds B id ∧
      ∃ u', u' < F ∧ (e, u') ∈ (Reads.atCut r y j).node.ac.envelopes) := by
  intro y F
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨hsa, hta, hla, -⟩ := head_cast_sends hv hq ha
  obtain ⟨-, -, -, hrc⟩ := head_cast_sends hv hqc hc
  rw [slot_start_pred _ h1] at hla
  rw [hcs] at hrc
  have hc0 : (0 : Time) ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := by positivity
  obtain ⟨-, hjl, e, he, -⟩ := hsa
  obtain ⟨-, ⟨u, hu, hent⟩, henv⟩ := cast_target_relayed hv hnet hqc hc hcv hBc hBr (hta ▸ hav)
    ⟨hjl, List.ne_nil_of_mem he⟩ hz (T := F) (by simp only [F]; linarith)
    (by simp only [F]; linarith) (head_cast_restarts hv hq ha)
    ((add_le_add_left (max_le (max_le hrc (hg.trans (by linarith))) (by linarith)) _).trans
      (by simp only [F]; linarith)) hanc
  exact ⟨⟨_, u, hent, hBr, hu⟩, fun hfull => let ⟨E, u', hu', hE, hb⟩ := henv hfull
    ⟨_, E, u, hent, hBr, hb, u', hu', hE⟩⟩

open Family in
/-- **A stored block's FULL-bound parent has its payload ready.** A block `D` in `y`'s store at
a cut `m ≤ length` whose header binds its stored parent `C` FULL: `y` holds an envelope binding
`C` and a sample of its payload at that cut. `D` was admitted only with that payload ready
(`missingDependency`), and envelopes and samples persist. Stock Goldilocks has no payload and
no analogue. -/
theorem full_parent_ready {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {y : V} {m : Nat}
    (hm : m ≤ r.2.events.length) {D C : Beacon (Fintype.card V)} {ρ : Nat}
    (hD : D ∈ (Reads.atCut r y m).node.fg.tree) (hp : D.parent = some ρ)
    (hC : (Reads.atCut r y m).node.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) :
    ReadyPayload C (Reads.atCut r y m).node.ac.holds (Reads.atCut r y m).node.ac.sampled id := by
  rcases tree_first y hD with h0 | ⟨i, hi, hn, hD1⟩
  · cases (tree_zero_parent h0).symm.trans hp
  obtain ⟨-, ρ', C', hp', hC', hr⟩ := new_block hv y hn hD1
  obtain rfl : ρ' = ρ := Option.some.inj (hp'.symm.trans hp)
  obtain rfl : C' = C := Option.some.inj ((fg_blocks_mono hv y hi hC').symm.trans hC)
  exact readyPayload_mono (hr hf) (fun _ h => envelope_mono r.2 hv y hi hm h)
    fun _ h => samples_mono r.2 y hi h

open Family in
/-- `full_parent_ready` at the cut after `y` accepts `D`. -/
theorem full_parent_ready_of_accept {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {D C : Beacon (Fintype.card V)} {ρ : Nat} (hA : AcceptAt r y i D) (hp : D.parent = some ρ)
    (hC : (Reads.atCut r y (i + 1)).node.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) :
    ReadyPayload C (Reads.atCut r y (i + 1)).node.ac.holds
      (Reads.atCut r y (i + 1)).node.ac.sampled id :=
  full_parent_ready hv hA.1 (accept_tree hv hA) hp hC hf

end Consensus.EpbsGoldilocks

end
