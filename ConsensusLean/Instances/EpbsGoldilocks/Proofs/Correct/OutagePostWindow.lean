module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastBeacon
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReselectCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredFirstLate
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.PrefixSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Settlement
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.EarlierFullReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageInteriorSlow
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutagePreStopRow
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutagePreTallyLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderObligations
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderRegular
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderTiming
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredNamedEntryHeld
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredSlotScored
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkReady
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkStamps
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkTiming
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The lines around an outage, proved together

`outage_post_window_carry_and_lines` proves `OutageLines` for the source read `a`. It first proves
the lines for the origin `P` of `a`, by one induction on the event index `n`, and then passes from
`P` down to `a`. At each step the lines before event `n` make the locks stored at cut `n`, and the
live fast locks, compatible with `P`. From this the step proves three things about event `n`:
* **Restored casts are above `P`** (`RestoredCasts`). For a cast of a later slot than the first
  restored one, the holders of the preceding slot voted above `P`, their votes reach the caster
  before its freeze, and they outnumber all other votes in its view (`restored_cast_extends`). A
  cast of the first restored slot counts only when its caster was awake since the arming window
  began. By the stop it is on the pre-stop vote line of `P`; after it, a lock that the caster wrote
  in the window, or a cover of it, is still live and carries the cast
  (`outage_holder_cast_of_window`).
* **Casts of holders in the arming window are above `P`** (`OutageHolderLine`), by the same cases.
* **A lock written at event `n` is compatible with `P`.** A fast lock written in the window has a
  supporting holder, and a later one an honest supporter of a later slot. A slow lock lies below
  each regular result of its creation window. A restored regular result is comparable with `P`;
  either way the lock is compatible with `P`. An interior slow lock is compared through a row of its
  creation window that was served before the stop (`outage_interior_slow_writer_compatible`).

The lines about locks cover every honest validator, also one that restarted after the stop. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

section RestoredCast

variable {r : (epbsSystem ep V).Run}

open Classical in
/-- If each counted holder of the preceding slot has a unique resolved vote above `P` in the cast's
view, the holders cover the view: they outnumber all other participants and equivocators. -/
private theorem restored_cast_cover_of_supported (hv : (epbsSystem ep V).Valid r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁)
    {v : HeadVote (Fintype.card V)} {i s : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i) (hqv : q.emittedHead = some v)
    (slot : v.slot = s + 1) (W : State (Fintype.card V))
    (hview : q.heads = AC.views (Family.params (Reads.atCut r (r.2.key v.signer) i))
      W q.frame q.time false)
    (hpool : W.heads ⊆ (Reads.atCut r (r.2.key v.signer) (i + 1)).node.ac.heads) {P : Node} :
    let d := evtTime r i
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let H := (r.2.sel (.c1 s)).filter (fun k => r.2.key k ∈ (r.2.point.retain d).readyAt c d)
    (∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
      Extends q.frame P a.target ∧ (∀ b ∈ q.heads.held, b.signer = k → b = a)) →
    H.Nonempty ∧ ∃ S : Finset (Fin (Fintype.card V)),
      (∀ k ∈ S, k ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun b => b.signer = k).card ∨
          ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧ Extends q.frame P a.target)) ∧
      (q.heads.participants.filter fun k => k ∉ S ∨
        1 < (q.heads.held.filter fun b => b.signer = k).card).card < S.card := by
  intro d η c H support
  obtain ⟨send, _, lo, hi⟩ := head_cast_sends hv hq hqv
  have hl := send.2.1
  change 4 * r.1.ΔAC * v.slot ≤ d at lo
  change d ≤ 4 * r.1.ΔAC * v.slot + r.1.ΔAC at hi
  rw [slot] at lo hi
  push_cast at lo hi
  have hΔ := r.1.ΔAC_pos
  have lower : max 0 (d - η) ≤ 4 * r.1.ΔAC * s := by
    apply max_le (by positivity)
    have hη : 5 * r.1.ΔAC ≤ η := by
      dsimp only [η]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := Time) ep.k) hΔ.le]
    linarith
  let K := r.2.sel (.c1 s)
  let B := K.filter fun k => r.2.key k ∈ ((r.2.point.retain d).awakeIn (max 0 (d - η)) d \
    (r.2.point.retain d).readyAt c d) ∪ r.2.point.faultyAt d
  have hne : K.Nonempty := by
    rw [← Finset.card_pos, Compat.headCommittee_card hv]
    exact lt_min (Fintype.card_pos_iff.mpr ⟨r.2.key v.signer⟩) ep.headSeats_pos
  have count : B.card < H.card := (outage_vote_signer_counts hout s d (evtTime_bounds hv hl).2 hne
    ⟨lower.trans (by linarith), by linarith⟩).1
  have hs : (Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time = s + 1 :=
    (cast_times hv hq hqv (by omega)).1.trans slot
  have backed a (ha : a ∈ q.heads.held) :
      a.slot = s ∧ (Reads.atCut r (r.2.key v.signer) (i + 1)).node.ac.heads.counts a := by
    rw [hview] at ha
    obtain ⟨haS, haP⟩ := AC.views_held_counts ha
    rw [hs, Nat.add_sub_cancel] at haS
    exact ⟨haS, AC.counts_mono haP hpool⟩
  have parts : q.heads.participants ⊆ H ∪ B :=
    (outage_declaration_signers hv (Nat.succ_le_of_lt hl) backed lower le_rfl).1
  refine ⟨Finset.card_pos.mp ((Nat.zero_le _).trans_lt count), H,
    fun k hk => ?_, (Finset.card_le_card ?_).trans_lt count⟩
  · obtain ⟨a, ha, hak, hsup, hP, _⟩ := support k hk
    exact ⟨Finset.mem_image.mpr ⟨a, ha, hak⟩, Or.inr ⟨a, ha, hak, hsup, hP⟩⟩
  · intro k hk
    obtain ⟨hp, hb⟩ := Finset.mem_filter.mp hk
    rcases (Finset.mem_union.mp (parts hp)) with hH | hB
    · obtain ⟨a, _, _, _, _, unique⟩ := support k hH
      refine (hb.elim (fun h => h hH) ?_).elim
      intro hc
      obtain ⟨u, hu, w, hw, hne⟩ := Finset.one_lt_card.mp hc
      have hu' := Finset.mem_filter.mp hu
      have hw' := Finset.mem_filter.mp hw
      exact hne ((unique u hu'.1 hu'.2).trans (unique w hw'.1 hw'.2).symm)
    · exact hB

/-- A send by the timeout of slot `s` is due at any receiver before `ts s + 3Δ`, at every event up
to a cast of slot `s + 1`: that cast's joined walk rules out a restart after `ts s`. -/
private theorem restored_cast_prev_early (hv : (epbsSystem ep V).Valid r) {b₁ : Time} {y : V}
    {i k p s : Nat} {v : HeadVote (Fintype.card V)} (cast : HonestHeadAt r y i p v)
    (slot : v.slot = s + 1) (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) {sent : Time}
    (timeout : sent ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) (hk : k ≤ i) :
    deadline r y k (max sent b₁) r.1.ΔAC < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨q, hq, hvq, _⟩ := tally_of_honestHeadAt hv cast
  have hr := head_cast_restarts hv hq hvq
  rw [slot, Nat.add_sub_cancel] at hr
  have hd := Family.deadline_le (τ := max sent b₁) (δ := r.1.ΔAC)
    fun l hl hR => hr l (hl.trans hk) hR
  have hm : max (max sent b₁) (4 * r.1.ΔAC * s) ≤ 4 * r.1.ΔAC * s + r.1.ΔAC :=
    max_le (max_le timeout restore) (le_add_of_nonneg_right hΔ.le)
  linarith

/-- The target of an honest vote of slot `s` is held, and stamped in the AC pool, before
`ts s + 3Δ` by an honest caster of slot `s + 1` whose finalized tip is below it. -/
private theorem restored_cast_prior_target (clean : CleanRun r) {b₁ : Time}
    (post : PostStopService r b₁) {y : V} {i p j : Nat} {v a : HeadVote (Fintype.card V)}
    (cast : HonestHeadAt r y i p v) (slot : v.slot = a.slot + 1)
    (restore : b₁ ≤ 4 * r.1.ΔAC * a.slot + r.1.ΔAC) (prior : EmittedAt r a j)
    (above : RunExtends r ⟨(fgBeforeCall r y i p).F.root, .pending⟩ a.target) :
    ∃ B ∈ HonestBlocks r, B.root = a.target.root ∧ ∃ t < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC,
      (eraseBlock B, t) ∈ (Reads.atCut r y i).node.ac.blocks ∧
      ∃ c ≤ i, B ∈ (Reads.atCut r y c).node.fg.tree ∧
        r.2.cutTime c < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := by
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨len, hy, e, he, -⟩ := honestHeadAt_iff.mp cast
  obtain ⟨Q, hQ, hQa, hhon⟩ := emittedAt_iff.mp prior
  obtain ⟨_, time, _, hdeadline⟩ := head_cast_sends hv hQ hQa
  obtain ⟨B, _, hB, _, hBr, source⟩ := head_tally_target_source hv hQ hQa (time ▸ hhon)
  refine ⟨B, hB, hBr, ?_⟩
  rcases source with hg | ⟨m, _, hm, haccept, _, hmj⟩
  · exact ⟨0, by positivity, (initialBlock_at_cut hv hg).2, 0, Nat.zero_le i, hg, by
      change (0 : Time) < _
      positivity⟩
  have sub := fgBeforeCall_honestBlocks hv len hy (p := p)
  have anc := honest_anc_of_runExtends hv clean.2 above
    (sub (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y i p)).1) rfl hB hBr
  have timeout := hmj.trans hdeadline
  obtain ⟨k, l, f, hki, hf, hc, htime⟩ := post.relay _ _ _ hm haccept y i p hy
    (List.getElem?_eq_some_iff.mp he).1
    (restored_cast_prev_deadline hv cast slot restore timeout) anc
  have hk : k ≤ i := hki.elim Nat.le_of_lt (fun h => h.1.le)
  have early := htime.trans (restored_cast_prev_early hv cast slot restore timeout hk)
  have lo := (emittedAt_time hv (emittedAt_of_honestHeadAt hv cast)).1
  rw [slot] at lo
  push_cast at lo
  have hlt : k < i := hk.lt_of_ne fun heq => by
    subst k
    change 4 * r.1.ΔAC * ((a.slot : Time) + 1) ≤ evtTime r i at lo
    linarith
  have tree := Family.accept_tree hv ⟨hlt.trans len, f, List.mem_of_getElem? hf, hc⟩
  obtain ⟨t, ht, hstamp⟩ := Family.stored_block_entry hv y (hlt.trans len) hlt tree
  exact ⟨t, hstamp.trans_lt early, ht, k + 1, hlt, tree, early⟩

open Classical ProtocolBlocks in
/-- The casts before event `n` that the outage lines place above `P`: those of a slot after the
first restored one, and those of that slot whose caster was awake since the arming window began. -/
private def RestoredCasts (r : (epbsSystem ep V).Run) (hn : 0 < (Model.pubOf r.1).n)
    (b₀ b₁ : Time) (P : Node) (n : Nat) : Prop :=
  ∀ i < n, ∀ v : HeadVote (Fintype.card V), EmittedAt r v i →
    (outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot ∨
      v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ∧
        r.2.point.AwakeOnClosed (r.2.key v.signer)
          (outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon) (evtTime r i)) →
    RunExtends r P v.target

open Classical in
/-- A restored cast of a caster counted as a holder at a later time `d`, no later than the slot's
regular gate, is among the protected casts. -/
private theorem RestoredCasts.holder {T b₀ b₁ : Time} {hn : 0 < (Model.pubOf r.1).n} {P : Node}
    {n : Nat} (casts : RestoredCasts r hn b₀ b₁ P n) (hv : (epbsSystem ep V).Valid r)
    (hout : OutagePolicy r T b₀ b₁) {c : HeadVote (Fintype.card V)} {m : Nat} {d : Time}
    (hc : EmittedAt r c m) (hm : m < n)
    (hs : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ≤ c.slot) (hmd : evtTime r m ≤ d)
    (gate : d ≤ 4 * r.1.ΔAC * c.slot + 6 * r.1.ΔAC) (hd : d ≤ r.2.horizon)
    (ready : r.2.key c.signer ∈ (r.2.point.retain d).readyAt
      (max ((epbsSystem ep V).cDur (epbsContract ep) r) ((12 * (ep.k : Time) + 7) * r.1.ΔAC - 1))
      d) : RunExtends r P c.target := by
  refine casts m hm c hc (hs.lt_or_eq.imp_right fun h => ⟨h.symm, fun u hu hum => ?_⟩)
  exact (outage_holder_awake_at_endpoint hn (first_restored_cast_arming_lookback hout hn
    hv.horizon_nonneg (h ▸ gate) hd) ready).1 u hu (hum.trans hmd)

open Classical in
/-- **Each counted holder of the preceding slot votes above `P` in the cast's own view.** The
holder's vote and what it rests on arrive before the freeze: its ballot is the only one the view
holds for the seat, it is resolved, and its path to the origin is in the emitting frame. -/
private theorem restored_cast_supported_paths (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    (hn : 0 < (Model.pubOf r.1).n) {i : Nat} {v : HeadVote (Fintype.card V)}
    (he : EmittedAt r v i) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i) (hqv : q.emittedHead = some v)
    (honest : HonestCut r (r.2.key v.signer) (i + 1)) {P : Node} {s : Nat} (slot : v.slot = s + 1)
    (hs : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ≤ s)
    (casts : RestoredCasts r hn b₀ b₁ P i) :
    let y := r.2.key v.signer
    let sp := Family.params (Reads.atCut r y i)
    let d := evtTime r i
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let H := (r.2.sel (.c1 s)).filter (fun k => r.2.key k ∈ (r.2.point.retain d).readyAt c d)
    ∀ (p : Nat) (e : LogEntry sp) (ℓ : ACLabel (epbsAC sp)) (W : State sp.n),
      (eventLog r y i)[p]? = some e → e.cut = .ac ℓ → HonestHeadAt r y i p v →
      q.frame = eraseFrame ℓ.frame → AC.joined sp e.acPre d →
      q ∈ tallyDelta e → q.slot = sp.slot q.time - 1 →
      q.heads = AC.views sp W q.frame q.time false →
      e.acPre.heads ⊆ W.heads → W.heads ⊆ (Reads.atCut r y (i + 1)).node.ac.heads →
      (Reads.atCut r y i).node.ac.blocks ⊆ W.blocks → e.acPre.envelopes ⊆ W.envelopes →
      RunExtends r ⟨ℓ.frame.F.root, .pending⟩ P →
      ∀ k ∈ H, ∃ j a, j < i ∧ a.signer = k ∧ a.slot = s ∧ EmittedAt r a j ∧
        RunExtends r P a.target ∧ Extends q.frame ⟨q.frame.F.root, .pending⟩ P ∧
        a ∈ q.heads.held ∧ a ∈ q.heads.support ∧ Extends q.frame P a.target ∧
        (∀ b ∈ q.heads.held, b.signer = k → b = a) ∧
        ∃ (B : Beacon (Fintype.card V)) (c : Nat), c ≤ i ∧
          B ∈ (Reads.atCut r y c).node.fg.tree ∧ B.root = a.target.root ∧
          r.2.cutTime c < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧
          (a.target.status = .full → ∃ E t, (E, t) ∈ e.acPre.envelopes ∧
            t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧ E.Binds (eraseBlock B) id) := by
  intro y sp d η c H p e ℓ W log cut cast hf joined delta qs views pre pool blocks env floor k hk
  have hv := clean.1
  obtain ⟨hseat, hready⟩ := Finset.mem_filter.mp hk
  obtain ⟨hpos, restore⟩ := outage_restored_slot hout hn hs
  obtain ⟨j, a, ji, rfl, rfl, emitted, timeout⟩ :=
    restored_cast_prev_holder hv he slot hpos hseat hready
  have hi := honest.1
  have hbounds := evtTime_bounds hv hi
  have hend := (emittedAt_time hv he).2
  rw [slot] at hend
  push_cast at hend
  have path := casts.holder hv hout emitted ji hs (evtTime_mono hv ji.le hi)
    (show evtTime r i ≤ _ from hend.trans (by linarith [r.1.ΔAC_pos])) hbounds.2 hready
  obtain ⟨Q, hQ, hQa, hhon⟩ := emittedAt_iff.mp emitted
  obtain ⟨send, time, _, _⟩ := head_cast_sends hv hQ hQa
  have hx := time ▸ hhon
  obtain ⟨hcastSlot, hfreeze, _⟩ := cast_times hv hq hqv (by omega)
  rw [slot, Nat.add_sub_cancel] at hfreeze
  have hqslot : q.slot = a.slot := by rwa [hcastSlot, slot, Nat.add_sub_cancel] at qs
  have consume : Consumes e (evtTime r i) (.head a) :=
    ⟨ℓ, cut, joined, Or.inl ⟨q, (tallyDelta_eq e) ▸ delta, hqslot⟩⟩
  have retained := restored_cast_prev_retained hv post cast slot restore hx send timeout
    log consume
  have floor' := acCall_frame_eq_replay log cut ▸ floor
  obtain ⟨B, hB, hBr, t, ht, htB, c', hci, hcB, hctime⟩ := restored_cast_prior_target clean post
    cast slot restore emitted (floor'.trans path)
  -- the target, and with it the path to the origin, is in the emitting frame
  have htree := (fgBeforeCall_tree_bounds y i p).1 (atCut_tree_mono y hci hcB)
  have local' {u w : Node} := outage_call_extends clean log cut honest (a := u) (b := w)
  have hPa := local' ⟨B, htree, hBr⟩ path (Or.inr floor)
  have hFa := local' ⟨B, htree, hBr⟩ (floor.trans path) (Or.inr ⟨_, floor.choose_spec.1, .refl⟩)
  have hroot : ∃ D ∈ (eraseFrame ℓ.frame).tree, D.root = a.target.root :=
    root_of_extends ⟨(eraseFrame ℓ.frame).F, by
      rw [acCall_frame_eq_replay log cut]
      exact AC.erase_F_mem (reachable_fgBeforeCall (r := r) y i p), rfl⟩ hFa
  have hFP := local' (held_of_frame_root log cut (root_of_extends_left hroot hPa)) floor
    (Or.inr ⟨_, floor.choose_spec.1, .refl⟩)
  have frameB : B ∈ ℓ.frame.tree := by
    obtain ⟨_, ⟨D, hD, rfl⟩, hDr⟩ := hroot
    have hDst := acCall_frame_eq_replay log cut ▸ hD
    have sub := fgBeforeCall_honestBlocks hv hi honest.2 (p := p)
    exact honestBlocks_root_inj clean (sub hDst.1) hB (hDr.trans hBr.symm) ▸ hD
  obtain ⟨hbs, pend⟩ := emitted_target_shape hv clean.2 emitted hB hBr
  have fullReceipt : a.target.status = .full → ∃ E u, (E, u) ∈ e.acPre.envelopes ∧
      u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ∧ E.Binds (eraseBlock B) id := by
    intro full
    have eq : a.target = ⟨B.root, .full⟩ := by
      rw [hBr, ← full]
    obtain ⟨E, k, bind, _, hHon, hSend, _, htime⟩ := full_source_of_head_tally hv clean.2
      hQ hQa hx le_rfl (evtTime_bounds hv send.2.1).2 hB (eq ▸ .refl)
    have huse : Consumes e (evtTime r i) (.envelope E) :=
      ⟨ℓ, cut, joined, Or.inl (List.ne_nil_of_mem ((tallyDelta_eq e) ▸ delta)), B, frameB, bind⟩
    obtain ⟨use, huse', k, _, _, hki, _, _, _, keep⟩ :=
      restored_cast_prev_served hv post cast slot restore hHon hSend (htime.trans timeout)
    obtain rfl := Option.some.inj (huse'.symm.trans log)
    obtain ⟨u, hu, hE⟩ := keep huse
    exact ⟨E, u, hE, hu.trans (restored_cast_prev_early hv cast slot restore (htime.trans timeout)
      (hki.elim Nat.le_of_lt fun h => h.1.le)), bind⟩
  have hFrame : eraseBlock B ∈ q.frame.tree := hf ▸ ⟨B, frameB, rfl⟩
  obtain ⟨held, sup, unique⟩ := nextSlot_supported_unique hv hi W views pool ⟨j, emitted⟩
    (Finset.mem_filter.mp hready).2.1 (slot.symm.trans hcastSlot.symm) (by
      rw [hfreeze]
      exact AC.counts_mono retained fun x hx =>
        let hm := List.mem_filter.mp hx
        List.mem_filter.mpr ⟨pre hm.1, hm.2⟩)
    ⟨eraseBlock B, hFrame, hBr, hbs, pend⟩ ⟨eraseBlock B, t, blocks htB, hBr, hfreeze.symm ▸ ht⟩
    (fun full => by
      obtain ⟨E, u, hE, hu, bind⟩ := fullReceipt full
      exact ⟨E, u, eraseBlock B, t, env hE, hfreeze.symm ▸ hu, blocks htB, hBr, bind⟩)
  exact ⟨j, a, ji, rfl, rfl, emitted, path, hf.symm ▸ hFP, held, sup, hf.symm ▸ hPa, unique, B, c',
    hci, hcB, hBr, hctime, fullReceipt⟩

/-- **A cast after the first restored slot is above the origin `P`**, given the lines before its
event: the holders' votes cover the emitting view, the walk's locks are compatible with `P`, and
the restored predecessor supplies the domain and FULL readiness of the line to `P`. -/
private theorem restored_cast_extends (clean : CleanRun r) (hfail : FaultyShort r) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    (hn : 0 < (Model.pubOf r.1).n) {σ : Nat} {P : Node} (origin : OriginBy r b₀ σ P)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ P) {n : Nat}
    (casts : RestoredCasts r hn b₀ b₁ P n) (fast : OutageLiveFastCompatible r P n)
    (atCut : ∀ y, HonestCut r y n → ∀ l ∈ (Reads.atCut r y n).node.ac.locks,
      CompatibleNodes r P l.target)
    {v : HeadVote (Fintype.card V)} (he : EmittedAt r v n)
    (slot : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot) :
    RunExtends r P v.target := by
  have hv := clean.1
  have hl := emittedAt_lt_length hv he
  obtain ⟨q, hq, hqv, _⟩ := emittedAt_iff.mp he
  obtain ⟨_, htime, _, _⟩ := head_cast_sends hv hq hqv
  have honest := honestCut_of_emittedAt hv he
  obtain ⟨p, e, ℓ, W, log, cut, cast, frame, joined, delta, qs, views, preH, pool, blocks, env⟩ :=
    restored_cast_voter_pool hv hq hqv honest.2
  rcases outage_finalized_compatible clean hfail log cut honest genesis fast with h | floor
  · exact cast_extends_below_root hv hl honest.2 hq hqv (frame.symm ▸ h)
  obtain ⟨s, succession⟩ : ∃ s, v.slot = s + 1 := ⟨v.slot - 1, by omega⟩
  have hs : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ≤ s := by omega
  have support := restored_cast_supported_paths clean hout post hn he hq hqv honest succession
    hs casts p e ℓ W log cut cast frame joined delta qs views preH pool blocks env floor
  obtain ⟨readySeat, cover⟩ := restored_cast_cover_of_supported hv hout hq hqv succession W views
    pool (P := P) (fun k hk => by
      obtain ⟨_, u, _, huk, _, _, _, _, held, sup, path, unique, _⟩ := support k hk
      exact ⟨u, held, huk, sup, path, unique⟩)
  obtain ⟨k, hk⟩ := readySeat
  obtain ⟨j, u, hj, _, rfl, prior, path, above, _, _, pathF, _, B, c, hcn, tree, root, early,
    fullReceipt⟩ := support k hk
  have restore := (outage_restored_slot hout hn hs).2
  let y := r.2.key v.signer
  let sp := Family.params (Reads.atCut r y n)
  obtain ⟨A, idx, hidx, walk, emits, lockWriters, _, _, _, guard, provenance, keep, hEnv, hObs⟩ :=
    walkInput_of_head_cast_emit_order_retained r hv hq hqv
  obtain ⟨castSlot, freeze, _⟩ := cast_times hv hq hqv (by omega)
  rw [succession, Nat.add_sub_cancel] at freeze
  have heldEarly : r.2.cutTime c < Goldilocks.AC.freeze sp (sp.slot q.time) := freeze.symm ▸ early
  have fullStamp (full : u.target.status = .full) : A.targetStamp u.target <
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) := by
    obtain ⟨t, htc, hB⟩ := block_entry_of_early_cut hv hl hcn tree
    have hB' : (eraseBlock B, t) ∈ A.blocks := by
      rcases keep _ hB with h | h
      · exact h
      · change (eraseBlock (eraseBlock B), t) ∈ A.blocks at h
        rwa [eraseBlock_idem] at h
    obtain ⟨E, w, hwE, hw, binds⟩ := fullReceipt full
    have hwCast : w < evtTime r n := by
      have hStart : 4 * r.1.ΔAC * (v.slot : Time) ≤ evtTime r n := (emittedAt_time hv he).1
      rw [succession] at hStart
      push_cast at hStart
      linarith only [hStart, hw, r.1.ΔAC_pos]
    have hm := List.mem_of_getElem? log
    have hpost := entry_envelopes_cut hv y hm _ ((entry_payload_step hv y hm).1 _ hwE)
    -- A receipt older than the emitting event was already present at its starting cut.
    have hEA : (E, w) ∈ A.envelopes := by
      rcases (envelope_step r.2 hv y n hl).2 _ hpost with h | h
      · exact hEnv _ h
      · exact (hwCast.ne h).elim
    unfold State.targetStamp
    simp only [full, ↓reduceIte, max_lt_iff]
    exact ⟨AC.stamp_lt_iff.mpr ⟨_, hB', root, by
        simpa only [Goldilocks.AC.ETime.of, WithBot.coe_lt_coe, WithTop.coe_lt_coe] using
          htc.trans_lt heldEarly⟩,
      AC.stamp_lt_iff.mpr ⟨_, hEA, ⟨_, t, hB', root, binds⟩,
        by simpa only [Goldilocks.AC.ETime.of, WithBot.coe_lt_coe, WithTop.coe_lt_coe] using
          (show w < Goldilocks.AC.freeze sp (sp.slot q.time) from freeze.symm ▸ hw)⟩⟩
  have hsub := store_subset_honestBlocks hv honest.1 honest.2
  have locks : ∀ l ∈ A.locks, CompatibleNodes r P l.target := by
    intro l hl
    rcases lockWriters l hl with ⟨k, hk, _, _, _, path⟩ |
      ⟨idx', q', hq', _, _, _, ⟨u, confirms, path⟩, _, ballotPool⟩
    · exact CompatibleNodes.below clean (atCut y (honestCut_of_le hv (by omega) honest) k hk)
        (runExtends_of_local hsub (hsub (Store.cache_invariants _ _ _ _
          (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (n + 1))).1).1) path)
    · refine restored_pre_tally_writer_compatible clean hout hn honest.2 hq hqv
        (List.mem_of_getElem? hq') slot (fun j hj u hu hs => casts j hj u hu (Or.inl hs))
        (fun b hb => ?_) confirms path
      obtain ⟨hbs, t, ht⟩ := ballotPool b hb
      refine ⟨hbs, ?_⟩
      rcases provenance (b, t) ht with h | h | h
      · exact Or.inl ⟨t, h⟩
      · exact Or.inr (Or.inl (htime.symm ▸ h))
      · change (b.slot : Int) ≤ A.voted at h
        change A.voted < (sp.slot q.time : Int) at guard
        rw [castSlot] at guard
        exact Or.inr (Or.inr (by omega))
  -- the domain and readiness of the line to `P`, from the restored predecessor
  have awake := cast_awakeOnClosed hv hq hqv honest.2
  rw [succession, Nat.add_sub_cancel] at awake
  have floor' := acCall_frame_eq_replay log cut ▸ floor
  have carry (w c : HeadVote (Fintype.card V)) (k m : Nat) (hw : EmittedAt r w k)
      (hws : w.slot = u.slot + 1) (hc : EmittedAt r c m) (hcs : c.slot = u.slot) :
      let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
      let cc := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
      r.2.key c.signer ∈ (r.2.point.retain (evtTime r k)).readyAt cc (evtTime r k) →
      RunExtends r P c.target := by
    intro η cc ready
    have hcl := emittedAt_lt_length hv hc
    have hwl := emittedAt_lt_length hv hw
    have hend := (emittedAt_time hv hw).2
    rw [hws, ← hcs] at hend
    push_cast at hend
    exact casts.holder hv hout hc
      (lt_of_evtTime_lt hv hcl (emittedAt_time_lt hv hc he (by omega))) (hcs ▸ hs)
      (emittedAt_time_lt hv hc hw (by omega)).le
      (show evtTime r k ≤ _ from hend.trans (by linarith [r.1.ΔAC_pos]))
      (evtTime_bounds hv hwl).2 ready
  have scored := restored_slot_scored clean hout post restore carry
  obtain ⟨domain, ready⟩ := restored_cast_walk_domain_ready_of clean post hq hqv cast prior
    succession restore path above log cut frame walk keep hEnv hObs hcn tree root heldEarly pathF
    (restored_cast_origin_line_before_freeze clean hout pre post hq hqv cast succession
      restore origin floor' keep)
    (restored_cast_named_line_before_freeze clean hfail hout post hq hqv cast succession awake
      restore fast floor' keep fun hearly _ hBx hBxr hBxv =>
        restored_early_timing clean hfail hout pre post
          { store := rfl, tally := hq, emitted := hqv, cast := cast, slot := succession
            restore := restore, early := by rw [← succession]; exact hearly
            rows := fun _ => outage_honest_row_compatible clean fast, scored := scored
            floor := floor', mem := hBx, root := hBxr, notViable := hBxv } keep)
    fullStamp
  exact cast_above_origin_of_domain clean hq hqv honest.2 cover walk emits
    (fun l hl _ => locks l hl) domain ready

end RestoredCast

open Classical in
/-- The restored cast line and the three strict-cut lines are proved together at the
origin, and then restricted to the source read below that origin. -/
theorem outage_post_window_carry_and_lines {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time} {x : V}
    (clean : CleanRun r) (hfail : FaultyShort r) (hout : OutagePolicy r T b₀ b₁)
    (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    (kernel : PrefixKernel r b₀) {σ : Nat} {P : Node}
    (origin : OriginBy r b₀ σ P) (sourceStart : 4 * r.1.ΔAC * σ ≤ T)
    (below : RunExtends r (confirmedRead r x T) P) :
    OutageLines r (Fintype.card_pos_iff.mpr ⟨x⟩) T b₀ b₁ (confirmedRead r x T) := by
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
  let sp := clock ep (Model.pubOf r.1) hn
  let j₁ := outageRestoredLabel sp b₁
  let a := confirmedRead r x T
  let w := outageWinStart sp b₀ r.2.horizon
  let z := outageWinEnd sp b₁ r.2.horizon
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨_, _, _, _, hp, _, _, hPv⟩ := outage_origin_supporter hv hout pre origin
  have genesis := genesis_le_of_emitted_target hv (emittedAt_of_honestHeadAt hv hp) hPv
  have self : RunExtends r P P := ⟨_, genesis.choose_spec.1, .refl⟩
  obtain ⟨hT, lag, stopOrder, budget⟩ := outage_times hout
  have hb₀ : 0 ≤ b₀ := hT.trans ((le_add_of_nonneg_right (by positivity)).trans lag)
  obtain ⟨hσ, cover, expires, _⟩ := outage_restored_window hout hn
  have gate := outage_restored_gate_le_winEnd hout hn
  have prefixCast {v : HeadVote (Fintype.card V)} {i : Nat} (hem : EmittedAt r v i)
      (stop : evtTime r i ≤ b₀) (hs : σ < v.slot) : RunExtends r P v.target := by
    obtain ⟨q, hq, hvq, hh⟩ := emittedAt_iff.mp hem
    obtain ⟨p, hp⟩ := honestHeadAt_of_recorded hv hq hvq hh
    exact kernel.voteLine σ P origin _ i p v hp stop hs
  have arm {v : HeadVote (Fintype.card V)} {i : Nat} (hem : EmittedAt r v i)
      (hs : v.slot ≤ j₁) (stop : b₀ < evtTime r i) (hz : evtTime r i ≤ z)
      (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) w (evtTime r i))
      (honest : ∀ u ≤ evtTime r i, r.2.point.HonestAt (r.2.key v.signer) u)
      (line : OutageHolderLine (r := r) hn T b₀ b₁ P i)
      (fast : OutageLiveFastCompatible r P i) : RunExtends r P v.target := by
    by_cases hP : P = ⟨ep.genesisRoot, .pending⟩
    · rw [hP]
      exact genesis_le_of_emitted_target hv hem ⟨_, genesis.choose_spec.1, .refl⟩
    exact outage_holder_cast_of_window clean hfail hout hn pre kernel origin self sourceStart
      genesis hP line fast hem stop (hs.trans expires) hz awake honest
  let writers (n : Nat) : Prop :=
    ∀ {y i l q u}, b₀ < evtTime r i → WrittenBy r l n y i q u → FastWriter r l y i q →
      (q.kind = .optimistic → l.fast = true) → True →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i)))
        (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))),
        (eventLog r y i)[p]? = some e → e.cut = .ac ℓ → q ∈ tallyDelta e →
        q.frame = eraseFrame ℓ.frame → l ∈ e.acPost.locks →
        (∀ k ∈ e.acPre.locks, True → CompatibleNodes r P k.target) → CompatibleNodes r P l.target
  have all (n : Nat) : RestoredCasts r hn b₀ b₁ P n ∧
      OutageHolderLine (r := r) hn T b₀ b₁ P n ∧ writers n := by
    induction n with
    | zero =>
      refine ⟨fun i hi => (Nat.not_lt_zero i hi).elim,
        outageHolderLine_iff.mpr (fun i hi => (Nat.not_lt_zero i hi).elim), ?_⟩
      intro y i l q u _ hw
      exact (Nat.not_lt_zero i (writtenBy_iff.mp hw).1).elim
    | succ n ih =>
      obtain ⟨prev, holder, prevWriters⟩ := ih
      obtain ⟨atCut, stored⟩ := outage_stored_of_writers clean kernel origin self genesis hb₀
        (fun _ => True) prevWriters
      have fast := outage_live_fast_of_entry_locks (a := P) (cut := n) clean
        (fun y i hi hy p e he l hl _ => stored y i hi hy p e he l hl trivial)
      have late {v : HeadVote (Fintype.card V)} (hem : EmittedAt r v n) (h : j₁ < v.slot) :=
        restored_cast_extends clean hfail hout pre post hn origin genesis prev fast
          (fun y hy l hl => atCut y n le_rfl hy l hl trivial) hem h
      have casts : RestoredCasts r hn b₀ b₁ P (n + 1) := by
        intro i hi v hem hg
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
        · exact prev i h v hem hg
        rcases hg with h | ⟨hslot, awake⟩
        · exact late hem h
        rcases le_or_gt (evtTime r i) b₀ with stop | stop
        · refine prefixCast hem stop ?_
          have h := hσ σ sourceStart
          change v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ at hslot
          omega
        obtain ⟨q, hq, hvq, hh⟩ := emittedAt_iff.mp hem
        obtain ⟨_, ht, _, hend⟩ := head_cast_sends hv hq hvq
        have hz : evtTime r i ≤ z := by
          rw [show z = outageWinEnd sp b₁ r.2.horizon from rfl, outageWinEnd_eq]
          refine le_min ?_ (evtTime_bounds hv (emittedAt_lt_length hv hem)).2
          rw [hslot] at hend
          exact (hend.trans (by linarith)).trans gate
        exact arm hem hslot.le stop hz awake
          (fun u hu hf => (ht ▸ hh) (r.2.point.faultyAt_mono hu hf)) holder fast
      have holders : OutageHolderLine (r := r) hn T b₀ b₁ P (n + 1) := by
        refine outageHolderLine_iff.mpr fun i hi v hem hR later hw hz => ?_
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
        · exact holder.cast_extends h hem hR later hw hz
        by_cases hvslot : j₁ < v.slot
        · exact late hem hvslot
        rcases le_or_gt (evtTime r i) b₀ with stop | stop
        · exact prefixCast hem stop
            (by exact_mod_cast (ts_lt_iff sp).1 (sourceStart.trans_lt later))
        obtain ⟨awake, honest⟩ := outage_holder_window hout hn hv.horizon_nonneg hR
        exact arm hem (Nat.le_of_not_gt hvslot) stop hz
          (fun u hu hi => awake u hu (hi.trans hz)) (fun u hu => honest u (hu.trans hz)) holder fast
      refine ⟨casts, holders, ?_⟩
      intro y i l q u stop written wf opt _ p e ℓ he hc hq hfr hl ihCall
      obtain ⟨hi, hil, hy, qmem, qslot, hp, hconf, hpath⟩ := writtenBy_iff.mp written
      by_cases hf : l.fast = true
      · rcases le_or_gt (evtTime r i) z with inWindow | late
        · refine outage_window_fast_writer_compatible clean hout stop written wf hf inWindow ?_
          intro later hw k hki b hbs hR hem
          exact holders.cast_extends (hki.trans_lt hi) hem hR (hbs ▸ later) (hbs ▸ hw)
            ((evtTime_mono hv hki hil).trans inWindow)
        · exact outage_late_fast_writer_compatible clean hout hn written wf hf stop gate late
            (fun k hk b hem hslot => casts k (hk.trans_lt hi) b hem (Or.inl hslot))
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
      · exact prevWriters stop (writtenBy_iff.mpr ⟨hi', hil, hy, qmem, qslot, hp, hconf, hpath⟩)
          wf opt trivial p e ℓ he hc hq hfr hl ihCall
      -- a slow lock written at this event: its writer is the event's regular gate
      have reg : q.kind = .regular := ((Compat.confirms_iff.mp hconf).resolve_right
        (fun h => hf (opt h.1))).1
      obtain ⟨f, κ, G, _⟩ := regular_gate_of_tally hv qmem reg
      have hd : evtTime r i = 4 * r.1.ΔAC * q.slot + 6 * r.1.ΔAC := evtTime_of_getElem G.tick
      rcases le_or_gt b₁ (4 * r.1.ΔAC * q.slot + r.1.ΔAC) with restored | interior
      · have hs : j₁ ≤ q.slot := (outageRestoredLabel_spec (sp := sp) hT lag stopOrder budget).2 _
          restored
        have hPu := restored_regular_writer_of_casts (a := P) clean hout post
          (outage_restored_slot hout hn hs).1 hy qmem reg hconf restored
          fun b m hem hslot hm hR => by
            have hend := (emittedAt_time hv hem).2
            rw [hslot] at hend
            exact casts.holder hv hout hem ((lt_of_evtTime_lt hv (emittedAt_lt_length hv hem)
              (show evtTime r m < evtTime r i by
                rw [hd]; exact hend.trans_lt (by linarith))).trans hi) (hslot ▸ hs) hm
              (by rw [hslot, hd]) (evtTime_bounds hv hil).2 hR
        exact hPu.elim (fun h => run_extends_total clean h hpath) fun h => Or.inr (hpath.trans h)
      obtain ⟨self', replay⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ e = f := by
        have hnr : ℓ.call ≠ .restart := by
          intro h
          rw [h] at replay
          have eq := (congrArg (fun z => z.1.tallies) replay).symm
          change e.acPost.tallies = e.acPre.tallies at eq
          rw [tallyDelta_eq, eq, Nat.sub_self, List.take_zero] at hq
          cases hq
        obtain ⟨qs, hqs, hreg⟩ := AC.regular_step e.acPre ℓ.frame (evtTime r i) self' ℓ.call hnr
        rw [replay] at hqs
        rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hq
        obtain ⟨rfl, _⟩ := eventLog_tick_index he hc (hreg q hq reg).1
        exact ⟨rfl, Option.some.inj (he.symm.trans G.log)⟩
      obtain rfl : ℓ = κ := by
        have h := hc.symm.trans G.cut
        cases h
        rfl
      have run {u w : Node} (h : Extends (eraseFrame ℓ.frame) u w) : RunExtends r u w :=
        runExtends_of_tally hv hil hy qmem (hfr ▸ h)
      rcases AC.slow_regular_saved (G.locks ▸ hl) (Bool.eq_false_iff.mpr hf) with h | h | h
      · exact ihCall l h trivial
      · obtain ⟨k, hk, _, _, _, _, _, _, path⟩ := AC.mem_live h
        exact (ihCall k hk trivial).elim (fun h => run_extends_total clean h (run path))
          fun h => Or.inr ((run path).trans h)
      have floor := outage_finalized_compatible clean hfail he hc ⟨hil, hy⟩ genesis fast
      rw [G.frame] at floor
      refine outage_interior_slow_writer_compatible clean hout hn pre kernel origin self
        sourceStart written reg hd stop interior floor fun m hlo hhi => ?_
      obtain ⟨v, hsave, hvPath⟩ := h.2.2.2 m hlo (by exact_mod_cast hhi)
      obtain ⟨_, _, hpre, _⟩ := tick_entry_native (List.mem_of_getElem? he) hc G.call
      rw [hpre] at hsave
      exact ⟨v, hsave, hfr ▸ hvPath⟩
  have weaken {u : Node} (h : CompatibleNodes r P u) : CompatibleNodes r a u :=
    h.elim (fun h => Or.inl (below.trans h)) (fun h => run_extends_total clean below h)
  have stored (n : Nat) := outage_stored_of_writers clean kernel origin self genesis hb₀
    (fun _ => True) (all n).2.2
  refine ⟨fun v i hem hg => below.trans ((all (i + 1)).1 i (Nat.lt_succ_self i) v hem hg),
    fun n _ => outageHolderLine_iff.mpr fun i hi v he hR later hw hz =>
      below.trans ((all n).2.1.cast_extends hi he hR later hw hz), fun n _ => ?_,
    fun n _ y hy l hl => weaken ((stored n).1 y n le_rfl hy l hl trivial)⟩
  exact outage_live_fast_of_entry_locks clean
    fun y i hi hy p e he l hl _ => weaken ((stored n).2 y i hi hy p e he l hl trivial)

end Consensus.EpbsGoldilocks.Correct

end
