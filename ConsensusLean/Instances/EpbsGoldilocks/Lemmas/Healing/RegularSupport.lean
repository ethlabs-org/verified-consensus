module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

/-! # An honest regular read supports the honest casts of its slot

A regular read of slot `s` happens at the reader's tick at `ts(s+1) + 2Δ`; it holds the whole
slot-`s` pool and supports the entries stamped before the early cut `ts(s) + 2Δ` whose target
resolves before it (`AC.RegTally`). An honest cast of slot `s` is sent by `ts(s) + Δ`, so after
the GST it reaches the reader before the early cut (`head_held_before_call`); with its target
block stored, above the reader's finalized block, and its block entry (and envelope, when FULL)
stamped before the early cut, the read supports it (`AC.headStamp_lt_iff`). Stock
Goldilocks' analogue is the honest vote count of a regular read
(Goldilocks/Lemmas/Growing/Healing/Clean/ResetSuppliers.lean, `honest_votes_carry_reset_at`);
the target-resolution premises exist because ePBS targets carry a payload status. -/

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A block stored at the cut before a read, above the finalized block after it, is in the read's
frame. -/
private theorem read_frame_mem (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {i : Nat} {A : State (Fintype.card V)}
    {q : Tally (Fintype.card V)}
    (hRF : RegFrame (Reads.atCut r v i) (Reads.atCut r v (i + 1)) A q)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v i).node.fg.tree)
    (hF : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (i + 1)).node.fg.F B) :
    eraseBlock B ∈ q.frame.tree := by
  obtain ⟨-, -, st, hst, hLst, hFst⟩ := regFrame_iff.mp hRF
  have hFB := hFst.trans (store_anc_of_held_anc (heldBlocks_coherent hv hnc)
    (hF.mono honestBlocks_subset_held) (fg_blocks_mono hv v (Nat.le_succ i) hB))
  have restrict : Goldilocks.Anc (Reads.atCut r v i).node.fg.tree st.F B := by
    clear hF
    induction hFB with
    | refl => exact .refl
    | tail _ hPY ih =>
      have hPm := anc_stored hv v (Nat.le_succ i) hB (Relation.ReflTransGen.single hPY)
      exact (ih hPm).tail ⟨hPm, hB, hPY.2.2⟩
  rw [hst]
  exact ⟨B, ⟨hLst B hB, restrict.mono hLst⟩, rfl⟩

/-- The relay of a slot-`s` cast from a GST at most `ts(s)` is over at `ts(s) + 2Δ`. -/
private theorem cast_relay_le {Δ t g : Time} {s : Nat} (hΔ : 0 < Δ) (ht : t ≤ 4 * Δ * s + Δ)
    (hg : g ≤ 4 * Δ * s) :
    max (max t g) (4 * Δ * s) + Δ ≤ 4 * Δ * s + 2 * Δ := by
  have := max_le (max_le ht (hg.trans (by linarith)))
    (show 4 * Δ * (s : Time) ≤ 4 * Δ * s + Δ by linarith)
  linarith

/-- **An honest cast's target reaches a reader before the early cut.** Let an honest `x` cast a
HEAD `a` of slot `s` at event `j`, with the GST `g` at or before `ts(s)`, and let `y` be honest at
a call `k` at or after `ts(s) + 2Δ` within the service horizon `z`, not restarted after `ts(s)`,
with every block of `x`'s store after the cast with `a`'s target root above `y`'s finalized block.
Then such a block `D` is in `y`'s store at `k`, with an AC block entry stamped before
`ts(s) + 2Δ`, and, for a FULL target, an envelope binding it, also so stamped. As
`resolved_relayed`, with the caster's own target and the early cut. -/
theorem cast_target_relayed_early (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {j : Nat} {q₁ : Tally (Fintype.card V)}
    (hq₁ : q₁ ∈ Reads.talliesAt r x j) {a : HeadVote (Fintype.card V)}
    (ha : q₁.emittedHead = some a) (hax : r.2.point.HonestAt x q₁.time) {s : Nat}
    (has : a.slot = s) (hg : g ≤ 4 * r.1.ΔAC * s) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k) (hz : evtTime r k ≤ z)
    (hk : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ evtTime r k)
    (hrs : ∀ j' ≤ k, RestartAt r y j' → evtTime r j' ≤ 4 * r.1.ΔAC * s)
    (hanc : ∀ D ∈ (Reads.atCut r x (j + 1)).node.fg.tree, D.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F D) :
    ∃ D ∈ (Reads.atCut r x (j + 1)).node.fg.tree, D.root = a.target.root ∧
      D ∈ (Reads.atCut r y k).node.fg.tree ∧
      (∃ u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC,
        (eraseBlock D, u) ∈ (Reads.atCut r y k).node.ac.blocks) ∧
      (a.target.status = .full → ∃ E u, u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ∧
        (E, u) ∈ (Reads.atCut r y k).node.ac.envelopes ∧ E.Binds (eraseBlock D) id) := by
  subst has
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨-, -, -, hra⟩ := head_cast_sends hv hq₁ ha
  obtain ⟨D, hD, hDr⟩ := emitted_target_held hv hq₁ ha
  obtain ⟨hDk, hent, henv⟩ := cast_target_relayed hv hnet hq₁ ha hax hD hDr hy hc hz
    (by positivity) hk hrs (cast_relay_le hΔ hra hg) (hanc D hD hDr)
  exact ⟨D, hD, hDr, hDk, hent, fun hf => let ⟨E, u, hu, h⟩ := henv hf; ⟨E, u, hu, h⟩⟩

/-- **An honest regular read supports an honest cast of its slot**, with the target premises
over the honest blocks: every honest block of `a`'s target root is above the reader's finalized
block after the read (stock's `hFB`, ResetSuppliers.lean:304-312) and of at most `a`'s slot,
`a` PENDING when equal. The cast and its target are relayed to the reader's tick at the freeze
(`head_held_before_call`, `cast_target_relayed_early`) and read there (`AC.RegTally`); otherwise the
read holds two other slot-`s` ballots of its signer. -/
theorem regular_read_supports_honest_cast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z) {x : V}
    {j : Nat} {q₁ : Tally (Fintype.card V)} (hq₁ : q₁ ∈ Reads.talliesAt r x j)
    {a : HeadVote (Fintype.card V)} (ha : q₁.emittedHead = some a)
    (hax : r.2.point.HonestAt x q₁.time) {s : Nat} (has : a.slot = s)
    (hg : g ≤ 4 * r.1.ΔAC * s) {v₂ : V} {i₂ : Nat} {q₂ : Tally (Fintype.card V)}
    (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .regular) (hs₂ : q₂.slot = s)
    (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1)))
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z)
    (hFB : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v₂ (i₂ + 1)).node.fg.F B)
    (hShape : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) :
    (a ∈ q₂.heads.held ∧ a ∈ q₂.heads.support) ∨ ∃ a₁ ∈ q₂.heads.held, ∃ a₂ ∈ q₂.heads.held,
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = a.slot ∧ a₂.slot = a.slot := by
  subst has
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨hsa, hta, -, hra⟩ := head_cast_sends hv hq₁ ha
  have hxt : r.2.point.HonestAt _ (evtTime r j) := hta ▸ hax
  have hxH := store_subset_honestBlocks hv (z := x) (k := j + 1) hsa.2.1 hxt
  -- the reader: its tick at `ts(s) + 6Δ`, joined, and before it the one at the freeze
  obtain ⟨hl₂, hne₂, hnr₂, hqt₂, A₂, hR₂, hA₂L, -, hA₂r, hRF⟩ := regular_event hv v₂ hq₂ hk₂
  have hrs := regular_read_restarts hv hnr₂ hA₂r hR₂
  obtain ⟨htime, -, hheld, -, -, hsupp⟩ := AC.regTally_iff.mp hR₂
  rw [hs₂] at htime hrs hsupp
  change q₂.time = 4 * r.1.ΔAC * ((a.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at htime
  push_cast at htime
  obtain ⟨k, hki, hk, hkt, hyk, hpers⟩ :=
    freeze_tick hv ⟨hl₂, hne₂⟩ hnr₂ (by linarith) hh₂ hrs
  have hrsk := fun j' (hj' : j' ≤ k) => hrs j' (hj'.trans hki.le)
  have hkT : 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC ≤ evtTime r k := by linarith
  have inHeld {c : HeadVote (Fintype.card V)} (hcs : c.slot = a.slot) {u}
      (hu : (c, u) ∈ (Reads.atCut r v₂ k).node.ac.heads) : c ∈ q₂.heads.held :=
    hheld c u (hA₂L _ (hpers _ hu)) (hcs.trans hs₂.symm)
  rcases head_held_before_call hv hnet hxt hsa (cast_relay_le hΔ hra hg) (by linarith) hyk
      (tick_isCall hv hk) (hkt ▸ hdz) hkT hrsk with
    ⟨u, hu, hm⟩ | ⟨a₁, a₂, h12, h1, h2, hs1, hs2, hl1, hl2, ⟨u₁, -, hm₁⟩, u₂, -, hm₂⟩
  swap
  · exact .inr ⟨a₁, inHeld hl1 hm₁, a₂, inHeld hl2 hm₂, h12, h1, h2, hs1, hs2, hl1, hl2⟩
  refine .inl ⟨inHeld rfl hm, hsupp a u (hA₂L _ (hpers _ hm)) rfl hu ?_⟩
  -- the target is in the read's frame, resolved before the early cut
  have hFk := (F_anc_le hv v₂ (hki.le.trans (Nat.le_succ i₂))).mono
    (store_subset_honestBlocks hv (z := v₂) (k := i₂ + 1) hl₂ hh₂)
  obtain ⟨D, hD, hDr, hDk, ⟨ub, hub, hbk⟩, henv⟩ := cast_target_relayed_early hv hnet hq₁ ha hax rfl
    hg hyk (tick_isCall hv hk) (hkt ▸ hdz) hkT hrsk fun D hD hDr => hFk.trans (hFB D (hxH hD) hDr)
  have hDF := read_frame_mem hv hnc hRF (fg_blocks_mono hv v₂ hki.le hDk) (hFB D (hxH hD) hDr)
  obtain ⟨hRFe, hRFb, -⟩ := regFrame_iff.mp hRF
  have hbA : (eraseBlock (eraseBlock D), ub) ∈ (eraseState A₂).blocks := List.mem_map.mpr
    ⟨_, hRFb (blocks_erased hv v₂ i₂) _ (blocks_persist hv v₂ hki.le hbk), rfl⟩
  have hcut {w : Time} (h : w < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC) : Goldilocks.AC.ETime.of w <
      Goldilocks.AC.ETime.of (4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC) :=
    WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr h)
  exact AC.headStamp_lt_iff.mpr ⟨⟨_, hDF, hDr, hShape D (hxH hD) hDr⟩, ⟨_, ub, hbA, hDr, hcut hub⟩,
    fun hf => let ⟨E, w, hw, hE, hb⟩ := henv hf.1
      ⟨E, w, hRFe _ (envelope_mono r.2 hv v₂ hki.le hl₂.le hE), hcut hw, _, ub, hbA, hDr, hb⟩⟩

/-- **A voter walk's views hold and support an honest cast whose target is in its frame.** Let an
honest `x` cast a HEAD `a` of slot `s ≥ 1` at event `j`, its signer honest at the horizon, with
the GST `g` at or before `ts(s)`, and let an honest `v₂` record a voter tally `q₂` of slot `s` at
event `i₂` (a walk of slot `s + 1`, emitting or not), with the freeze `ts(s) + 3Δ` within the
service horizon `z`. Let every honest block of `a`'s target root be above `v₂`'s finalized block
before the event, be in the walk's frame once `v₂` stores it, and have at most `a`'s slot (`a`
PENDING when equal). Then the walk's views hold and support `a`, with a frame block of its target
root. The cast reaches `v₂`'s pool before the freeze (`head_held_before_call`; two other ballots
of its honest signer cannot, since it emits once per slot), and its target before the early cut
(`cast_target_relayed_early`); the views read the pool frozen at the freeze
(`AC.views_mem_of_pool`). -/
theorem voter_view_supports_cast_in_frame (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z)
    {a : HeadVote (Fintype.card V)} {j : Nat} (haE : EmittedAt r a j)
    (haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon) {s : Nat} (hs1 : 1 ≤ s)
    (has : a.slot = s) (hg : g ≤ 4 * r.1.ΔAC * s) {v₂ : V} {i₂ : Nat}
    {q₂ : Tally (Fintype.card V)} (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .voter)
    (hs₂ : q₂.slot = s) (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1)))
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z)
    (hFB : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v₂ i₂).node.fg.F B)
    (hFrame : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      B ∈ (Reads.atCut r v₂ i₂).node.fg.tree → eraseBlock B ∈ q₂.frame.tree)
    (hShape : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) :
    a ∈ q₂.heads.held ∧ a ∈ q₂.heads.support ∧ ∃ X ∈ q₂.frame.tree, X.root = a.target.root := by
  subst has
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨q₁, hq₁, ha, hax⟩ := emittedAt_iff.mp haE
  obtain ⟨hsa, hta, -, hra⟩ := head_cast_sends hv hq₁ ha
  have hxt : r.2.point.HonestAt _ (evtTime r j) := hta ▸ hax
  have hxH := store_subset_honestBlocks hv (z := r.2.key a.signer) (k := j + 1) hsa.2.1 hxt
  -- the reader: a walk of slot `s + 1` on `W`, joined, and before it the tick at the freeze
  obtain ⟨hl₂, hne₂, hnr₂, hqt₂, W, hV, hWL, -, hWr, hRF⟩ := voter_event hv v₂ hq₂ hk₂
  obtain ⟨hheads, hslq, hjoin⟩ := AC.voterTally_iff.mp hV
  have hsl : (params (Reads.atCut r v₂ i₂)).slot q₂.time = a.slot + 1 := by omega
  have hts := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r v₂ i₂))
    (show 0 ≤ q₂.time by
      rw [(tally_frame_retained r.2 hv v₂ i₂ hl₂ q₂ hq₂).1]
      exact (evtTime_bounds hv hl₂).1) ((a.slot + 1 : Nat) : Int)).mpr (by rw [hsl])
  change 4 * r.1.ΔAC * ((a.slot + 1 : Nat) : Int) ≤ q₂.time at hts
  have hrs := restart_le_of_joined hv hnr₂ hWr hjoin
  rw [hsl] at hrs
  push_cast at hts hrs
  rw [add_sub_cancel_right] at hrs
  obtain ⟨k, hki, hk, hkt, hyk, hpers⟩ :=
    freeze_tick hv ⟨hl₂, hne₂⟩ hnr₂ (by linarith) hh₂ hrs
  have hrsk := fun j' (hj' : j' ≤ k) => hrs j' (hj'.trans hki.le)
  have hkT : 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC ≤ evtTime r k := by linarith
  -- the cast is pooled before the freeze: two other ballots of its honest signer cannot be
  have emitted {c : HeadVote (Fintype.card V)} (hcs : c.signer = a.signer) (hcl : c.slot = a.slot)
      {u} (hu : (c, u) ∈ (Reads.atCut r v₂ k).node.ac.heads) : c = a := by
    obtain ⟨j', -, he'⟩ := pool_ballot_emitted hv (hki.trans hl₂).le hu (hcs ▸ fun hf =>
      haH (r.2.point.faultyAt_mono ((cutTime_le hv (hki.le.trans (Nat.le_succ i₂)) hl₂).trans
        (evtTime_bounds hv hl₂).2) hf))
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c a j' j he' haE hcs hcl
  obtain ⟨u, hu, hm⟩ : ∃ u < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC,
      (a, u) ∈ (Reads.atCut r v₂ k).node.ac.heads := by
    rcases head_held_before_call hv hnet hxt hsa (cast_relay_le hΔ hra hg) (by linarith) hyk
        (tick_isCall hv hk) (hkt ▸ hdz) hkT hrsk with
      h | ⟨a₁, a₂, h12, -, -, hs1', hs2', hl1, hl2, ⟨u₁, -, hm₁⟩, u₂, -, hm₂⟩
    · exact h
    · exact absurd ((emitted hs1' hl1 hm₁).trans (emitted hs2' hl2 hm₂).symm) h12
  -- the target: relayed to the tick at the freeze, in the read's frame
  have hFk := (F_anc_le hv v₂ hki.le).mono (store_subset_honestBlocks hv hl₂.le
    fun hf => hh₂ (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ i₂) hl₂) hf))
  obtain ⟨D, hD, hDr, hDk, ⟨ub, hub, hbk⟩, henv⟩ := cast_target_relayed_early hv hnet hq₁ ha hax rfl
    hg hyk (tick_isCall hv hk) (hkt ▸ hdz) hkT hrsk fun D hD hDr => hFk.trans (hFB D (hxH hD) hDr)
  obtain ⟨hRFe, hRFb, -⟩ := regFrame_iff.mp hRF
  have hXq := hFrame D (hxH hD) hDr (fg_blocks_mono hv v₂ hki.le hDk)
  have hbW := hRFb (blocks_erased hv v₂ i₂) _ (blocks_persist hv v₂ hki.le hbk)
  have hfz {w : Time} (h : w < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC) :
      w < Goldilocks.AC.freeze (params (Reads.atCut r v₂ i₂))
        ((params (Reads.atCut r v₂ i₂)).slot q₂.time) := by
    rw [hsl]
    change w < 4 * r.1.ΔAC * (((a.slot + 1 : Nat) : Int) - 1) + 3 * r.1.ΔAC
    push_cast
    linarith
  have hview := AC.views_mem_of_pool (sp := params (Reads.atCut r v₂ i₂)) (A := W)
    (Φ := q₂.frame) (t := q₂.time) (c := a) (by omega) (by omega) ⟨u, hfz hu, hWL _ (hpers _ hm)⟩
    ⟨eraseBlock D, hXq, hDr, hShape D (hxH hD) hDr⟩ ⟨_, ub, hbW, hDr, hfz hub⟩
    (fun hf => let ⟨E, w, hw, hE, hb⟩ := henv hf.1
      ⟨E, w, _, ub, hRFe _ (envelope_mono r.2 hv v₂ hki.le hl₂.le hE), hfz hw, hbW, hDr, hb⟩)
  rw [hheads]
  exact ⟨hview.1, hview.2, eraseBlock D, hXq, hDr⟩

/-- **An honest voter walk's views hold and support an honest cast of their slot**
(`voter_view_supports_cast_in_frame`), when every honest block of the cast's target root is above
the walker's finalized block after the event: the walk's frame then has the block. -/
theorem voter_view_supports_honest_cast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {a : HeadVote (Fintype.card V)} {j : Nat} (haE : EmittedAt r a j)
    (haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon) {s : Nat} (hs1 : 1 ≤ s)
    (has : a.slot = s) (hg : g ≤ 4 * r.1.ΔAC * s) {v₂ : V} {i₂ : Nat}
    {q₂ : Tally (Fintype.card V)} (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .voter)
    (hs₂ : q₂.slot = s) (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1)))
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z)
    (hFB : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v₂ (i₂ + 1)).node.fg.F B)
    (hShape : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) :
    a ∈ q₂.heads.held ∧ a ∈ q₂.heads.support ∧ ∃ X ∈ q₂.frame.tree, X.root = a.target.root := by
  obtain ⟨hl₂, -, -, -, W, -, -, -, -, hRF⟩ := voter_event hv v₂ hq₂ hk₂
  exact voter_view_supports_cast_in_frame hv hnet haE haH hs1 has hg hq₂ hk₂ hs₂ hh₂ hdz
    (fun B hB hr => ((F_anc_le hv v₂ (Nat.le_succ i₂)).mono
      (store_subset_honestBlocks hv hl₂ hh₂)).trans (hFB B hB hr))
    (fun B hB hr hBL => read_frame_mem hv hnc hRF hBL (hFB B hB hr)) hShape

end Consensus.EpbsGoldilocks

end
