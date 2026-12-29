module
public import ConsensusLeanLayers.Slots.TodayRunShown
public import ConsensusLeanLayers.Slots.TodayRunShownHead
import ConsensusLeanLayers.Slots.TodayBlocks
import ConsensusLeanLayers.Slots.TodayProof
import ConsensusLeanLayers.Slots.TodayRunCalls
import ConsensusLeanLayers.Slots.TodayRunGood
import ConsensusLeanLayers.Slots.TodayRunOutput
import ConsensusLeanLayers.Slots.TodayRunRecoveryProof
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Highest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Inv
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Events
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Sleepy
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts

public section

/-! # What today's node shows, whatever the run is like

The output is the common part of two blocks: the head, and the record, or the root if the record is
not in the tree (`shown_iff`). A user can ask in any state between two events, and gets the head for
the votes of some slot `j` (`Asks`). A user who is ready can always ask (`asks_end` at the end of a
time, `asks_cut` after any event).

This file is about one such state, or two of one node. It asks nothing of the slots before:

* **The head** extends what everybody voted for in slot `j`, if it fits the node (`Asks.head`).
* **The record that counts** extends what the node confirmed when it counted slot `j - 1`
  (`Asks.kept`), and it is the root, or was confirmed itself in an earlier slot (`Asks.source`).

`Sure` says what a run has to give from some slot on. If everybody then votes for what nodes show
(`Followed`), outputs are on one chain and only grow. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V}

/-! ## The record -/

section Record

variable [Ordered S rho hn] {c W η : Time} {v : V}

/-- **A node that is up counts the slot.** -/
private theorem counted (hc : Faithful S rho) (hf : (run S rho hn c W η).Follows) {s : Nat}
    (hu : v ∈ (run S rho hn c W η).upTo s 6) :
    ∃ k ℓ, (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ) ∧ ℓ.call = .tick ∧
      (simTraceAt S rho hn).time k = time E (4 * s + 6) ∧
        AC.joined (par E S hn) ((simTraceAt S rho hn).state (rho.ownKey v) k).ac
          ((simTraceAt S rho hn).time k) := by
  obtain ⟨h1, h2, h3⟩ := hu.1 (4 * s + 6) (by omega) le_rfl
  obtain ⟨k, ℓ, hℓ, hcall, ht⟩ := exists_tick (S := S) (hn := hn) hc h1 h2 h3
  refine ⟨k, ℓ, hℓ, hcall, ht, ?_⟩
  have hbef := fun {i} => before_of_lt_tick (j := i) hc hℓ hcall ht
  have h := agree_pre (c := c) (W := W) (η := η) (v := v) hc (startAgrees S rho hn)
    (callsAgree S rho hn) (4 * s + 6) k (fun i hi hci => (hbef hci).2 hi)
    fun i hi hci hb => absurd ((hbef hci).1 hb) hi.not_gt
  refine (joined_iff ⟨h.seen.votes, h.seen.came, h.seen.since⟩ (s := s) (by
    rw [ht, slot_time S hn]
    omega) (by omega : (4 * s + 6) / 4 = s + 1)).1 ?_
  have := TodayCalls.up_joined hf (t := 4 * s + 5) (s := s) (d := 6) rfl (by omega) (by omega) hu
  unfold TodayCalls.Run.within TodayCalls.len at this
  rwa [List.take_length] at this

omit [Ordered S rho hn] in
/-- Between two counts the record stays. -/
private theorem record_eq (hc : Faithful S rho) {y : Fin (Fintype.card V)} {k k' : Nat}
    (hk : k ≤ k')
    (h : ∀ j, k ≤ j → j < k' → ∀ s R, ¬ Counts S rho hn y j s R) :
    ((simTraceAt S rho hn).state y k').ac.latestConfirmed =
      ((simTraceAt S rho hn).state y k).ac.latestConfirmed := by
  induction k', hk using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [← ih fun i h1 h2 => h i h1 (h2.trans j.lt_succ_self)]
    exact (record_step hc y j).resolve_right fun ⟨s, R, h1, _⟩ => h j hj j.lt_succ_self s R h1

/-- **Every lock is part of the record.** -/
private theorem lock_record (hc : Faithful S rho) {y : Fin (Fintype.card V)} {k : Nat} {t : Time}
    (h0 : 0 ≤ t) (hbe : ∀ i < k, (simTraceAt S rho hn).time i ≤ t) (hy : y ∈ honestKeysAt S rho t)
    {l : AC.Lock} (hl : l ∈ ((simTraceAt S rho hn).state y k).ac.locks) {X : TBlock E S hn}
    (hX : X ∈ ((simTraceAt S rho hn).state y k).fg.toFrame.tree) (hXl : X.root = l.block) :
    (⟨X.root⟩ : Name S rho hn) ≤ ⟨((simTraceAt S rho hn).state y k).ac.latestConfirmed⟩ := by
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have hr := Compose.Growing.acRun_upTo hrun (noCollRun_simTraceAt S rho hn hc.valid hc.digests) h0
  have hst : ((simTraceAt S rho hn).projAC.upTo t).state y k =
      ((simTraceAt S rho hn).state y k).ac := by
    have h1 := Compose.projAC_state (hrun.upTo h0).toLocalRun hy k
    rwa [Trace.upTo_state _ _ hbe, RunTrace.upTo_projAC] at h1
  have hU : ((simTraceAt S rho hn).upTo t).HonestBlocks (honestKeysAt S rho t) ⊆ held S rho hn :=
    Compose.Growing.upTo_subset hrun h0
  have hXU : X ∈ ((simTraceAt S rho hn).upTo t).HonestBlocks (honestKeysAt S rho t) :=
    ⟨y, hy, k, by rw [Trace.upTo_state _ _ hbe]; exact hX.1⟩
  rcases AC.state_reachable _ hr.localRun hy k with h | ⟨Φ, τ, h, -⟩
  · obtain ⟨m, hm⟩ := AC.voteStart_iff.1 (hr.vstart y)
    rw [← hst, h, hm] at hl
    exact absurd hl (Set.notMem_empty l)
  · obtain ⟨-, -, hi⟩ := AC.lockInv_of_reachable hr.localRun.coherent (hr.vstart y) h
    rw [hst] at hi
    obtain ⟨D, hD, e, -, h3⟩ := AC.lockInv_iff.1 hi
    exact .inr (.inr ⟨X, D, ⟨hU hXU, rfl⟩, ⟨hU hD, e⟩, (h3 l hl X hXU hXl).mono hU⟩)

/-- **What the record extends counts**, if it is on one chain with the root. -/
private theorem le_kept {Φ : TFrame E S hn} {K : Framed.Known (Name S rho hn)}
    (hs : Sees S rho hn Φ K) {A : AC.ACState (par E S hn).n} {X : Name S rho hn}
    (hE : (⟨A.latestConfirmed⟩ : Name S rho hn) ∈ K.chains)
    (hX : X ≤ ⟨A.latestConfirmed⟩) (hr : OneChain X K.root) : X ≤ keptOf S rho hn A Φ := by
  rcases hr with hr | hr
  · exact hr.trans (root_le_kept hs A)
  obtain ⟨B, hB, e⟩ := (hs.chains _).1 ⟨hE, hr.trans hX⟩
  cases h : AC.lookup Φ A.latestConfirmed with
  | none => exact absurd ⟨B, hB, e⟩ (AC.lookup_eq_none h)
  | some D =>
    unfold keptOf
    rw [h]
    exact hX.trans_eq (Name.ext (AC.lookup_eq_some h).2.symm)

end Record

/-! ## What a user reads -/

/-- **What node `v` shows** at cut `k`, when its clock says `τ`. -/
noncomputable def tip (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (v : V) (k : Nat) (τ : Time) : Name S rho hn :=
  let n := (simTraceAt S rho hn).state (rho.ownKey v) k
  ⟨(AC.acConfirmed (par E S hn) n.ac n.fg.toFrame τ).root⟩

theorem tip_le_iff [Ordered S rho hn] {on : Bool} {c W η : Time} (hc : Faithful S rho on) {v : V}
    {t k i : Nat} (hR : ReadAt (S := S) (rho := rho) (hn := hn) c W η v t k i on) (τ : Time)
    (C : Name S rho hn) :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k
    C ≤ tip S rho hn v k τ ↔
      C ≤ keptOf S rho hn n.ac n.fg.toFrame ∧ C ≤ headOf S rho hn n.ac n.fg.toFrame τ :=
  shown_iff (hR.sees hc) C

/-- After event `i` of the run this is today's output for the state of the node. -/
theorem tip_eq {on : Bool} (hc : Faithful S rho on) {v : V} {i : Nat}
    (hi : i ≤ rho.events.length) (τ : Time) :
    tip S rho hn v (cutMap S rho hn i) τ =
      let n := (Simulation.stateAt S rho hn v i).node
      ⟨((goldilocksNode (params (E := E) S hn)).confirmed n.ac (Node.frame n) τ).root⟩ := by
  unfold tip
  rw [simTraceAt_state_all S rho hn hc.valid v i hi]
  rfl

/-- **A user asks node `v`** between two calls, at cut `k`, when the clock of the node says `τ`.
This is in slot `j`: from 2 delays after its start until its count. The node is up since slot
`j - 1` began. -/
structure Asks (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (c W η : Time) (v : V) (τ : Time) (t j k i : Nat)
    (on : Bool := false) : Prop where
  low : time E t ≤ τ
  high : τ < time E (t + 1)
  reached : τ ≤ rho.horizon
  read : ReadAt (S := S) (rho := rho) (hn := hn) c W η v t k i on
  reader : TodayCalls.Reader (run S rho hn c W η on) v t i j

/-- **The runs of nodes that this is about.** -/
structure Based (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (c W η : Time) : Prop where
  clean : Faithful S rho
  valid : (text S rho hn).Valid (counts S rho hn)
  follows : (run S rho hn c W η).Follows
  backed : ∃ honest, (run S rho hn c W η).Backed honest (counts S rho hn)

/-- A later state of the node is not of an earlier step. -/
theorem Asks.step_le [Ordered S rho hn] {on : Bool} {c W η : Time} {v : V} {τ : Time}
    {t j k i : Nat} (R : Asks S rho hn c W η v τ t j k i on) (hc : Faithful S rho on) {τ' : Time}
    {t' j' k' i' : Nat} (hkk : k ≤ k') (R' : Asks S rho hn c W η v τ' t' j' k' i' on) :
    t ≤ t' := by
  have := R.reader.slot
  obtain ⟨h1, h2, h3⟩ := R.reader.up.1 t (by omega) (by omega)
  obtain ⟨q, ℓ, hℓ, hcall, ht⟩ := exists_tick (S := S) (hn := hn) hc h1 h2 h3
  exact (R'.read.ticks q ℓ _ hℓ hcall ht).1
    (((R.read.ticks q ℓ _ hℓ hcall ht).2 le_rfl).trans_le hkk)

/-- **What the run gives for the output** in slot `p` and later: outputs are on one chain and only
grow. Without optimistic confirmation this follows from `Sure` and `Followed`. -/
structure Steady (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (c W η : Time) (p : Nat) (on : Bool) : Prop where
  clean : Faithful S rho on
  /-- Two outputs are on one chain. -/
  compatible : ∀ {v u τ τ' t j k i t' j' k' i'}, Asks S rho hn c W η v τ t j k i on → p ≤ j →
    Asks S rho hn c W η u τ' t' j' k' i' on → p ≤ j' →
      OneChain (tip S rho hn v k τ) (tip S rho hn u k' τ')
  /-- The output of a node only grows. -/
  grows : ∀ {v τ τ' t j k i t' j' k' i'}, Asks S rho hn c W η v τ t j k i on → p ≤ j → k ≤ k' →
    Asks S rho hn c W η v τ' t' j' k' i' on → tip S rho hn v k τ ≤ tip S rho hn v k' τ'
  /-- And all others show it once they have counted the next slot, by the clock with optimistic
  confirmation. -/
  spreads : ∀ {v u τ τ' t j k i t' j' k' i'}, Asks S rho hn c W η v τ t j k i on → p ≤ j →
    Asks S rho hn c W η u τ' t' j' k' i' on → (if on then t / 4 + 1 else j) < j' →
      tip S rho hn v k τ ≤ tip S rho hn u k' τ'

/-- **What the run gives for the blocks of leaders** in slot `a` and later: all nodes show the block
of a sole leader once they have counted the next slot. -/
structure Served (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (c W η : Time) (a : Nat) (on : Bool) : Prop where
  clean : Faithful S rho on
  led : ∀ {v τ t j k i}, Asks S rho hn c W η v τ t j k i on → ∀ n ≥ a, n + 1 < j → ∀ p Q,
    (run S rho hn c W η on).outcome.onlyLeader n p Q → Q.block ≤ tip S rho hn v k τ

namespace Asks

variable [Ordered S rho hn] {c W η : Time} {v : V} {τ : Time} {t j k i : Nat}
  (R : Asks S rho hn c W η v τ t j k i) (H : Based S rho hn c W η)
include R H

private theorem sees : Sees S rho hn
    ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame
      ((run S rho hn c W η).within v t i).known :=
  R.read.sees H.clean

/-- **The head** extends what everybody voted for, if it fits the node. -/
theorem head {C : Name S rho hn} (hon : (run S rho hn c W η).outcome.onTime j)
    (hC : (run S rho hn c W η).outcome.AllVoteFor j C)
    (hf : TodayCalls.Fits (run S rho hn c W η) v t i C) :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k
    C ≤ headOf S rho hn n.ac n.fg.toFrame τ :=
  head_has H.clean H.valid H.follows R.low R.high R.read R.reader hon hC hf

omit R H in
/-- What the node knows at the end of an earlier step, it knows when the user asks. -/
private theorem grows_at {T : Nat} (hT : T ≤ t) :
    TodayCalls.Grows ((run S rho hn c W η).state v T).known
      ((run S rho hn c W η).within v t i).known :=
  ((TodayCalls.later_state (r := run S rho hn c W η) v hT).1.trans hT
    (TodayCalls.later_within (r := run S rho hn c W η) v t (Nat.zero_le i)).1).grows

/-- Until the next count the record that counts keeps what is not against the root. -/
theorem kept_later {τ' : Time} {t' k' i' : Nat} (hkk : k ≤ k')
    (R' : Asks S rho hn c W η v τ' t' j k' i') {X : Name S rho hn}
    (hX : OneChain X ((run S rho hn c W η).within v t' i').known.root)
    (h : let n := (simTraceAt S rho hn).state (rho.ownKey v) k
      X ≤ keptOf S rho hn n.ac n.fg.toFrame) :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k'
    X ≤ keptOf S rho hn n.ac n.fg.toFrame := by
  dsimp only at h ⊢
  obtain ⟨t1, t2⟩ := R.reader.slot
  obtain ⟨t3, t4⟩ := R'.reader.slot
  have htt := R.step_le H.clean hkk R'
  have hg : TodayCalls.Grows ((run S rho hn c W η).within v t i).known
      ((run S rho hn c W η).within v t' i').known := by
    rcases htt.lt_or_eq with h1 | rfl
    · have h2 := (TodayCalls.later_within (r := run S rho hn c W η) v t
        (Nat.le_add_right i (TodayCalls.len (run S rho hn c W η) v t))).1
      rw [TodayCalls.within_len (Nat.le_add_left _ i)] at h2
      exact (h2.trans le_rfl ((TodayCalls.succ_view (r := run S rho hn c W η) v t).later t)).grows
        |>.trans (grows_at h1)
    · refine (TodayCalls.later_within (r := run S rho hn c W η) v t ?_).1.grows
      obtain ⟨l, hl⟩ := upToCut_prefix (S := S) (rho := rho) (hn := hn) (v := v) (T := t + 1) hkk
      rw [R.read.calls, R'.read.calls, hl, List.length_append]
      exact Nat.le_add_right _ _
  have hrec := record_eq H.clean (y := rho.ownKey v) hkk fun j₀ h1 h2 s B hB => by
    obtain ⟨ℓ, hℓ, hcall⟩ := hB.tick
    have h3 := mt (R.read.ticks j₀ ℓ _ hℓ hcall hB.time).2 h1.not_gt
    have h4 := (R'.read.ticks j₀ ℓ _ hℓ hcall hB.time).1 h2
    omega
  have hs := R.sees H
  have hs' := R'.sees H
  cases hl : AC.lookup ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame
      ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed with
  | none =>
    unfold keptOf at h
    rw [hl] at h
    exact ((h.trans_eq hs.root.symm).trans hg.2).trans (root_le_kept hs' _)
  | some D =>
    unfold keptOf at h
    rw [hl] at h
    obtain ⟨hD, e⟩ := AC.lookup_eq_some hl
    have e : (⟨D.root⟩ : Name S rho hn) =
        ⟨((simTraceAt S rho hn).state (rho.ownKey v) k').ac.latestConfirmed⟩ :=
      Name.ext (e.trans hrec.symm)
    refine le_kept hs' ?_ (h.trans_eq e) hX
    rw [← e]
    exact hg.1 ((hs.chains _).2 ⟨D, hD, rfl⟩).1

/-- The node has the block of its record. -/
private theorem record_in :
    (⟨((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed⟩ : Name S rho hn) ∈
      ((run S rho hn c W η).within v t i).known.chains := by
  rcases recorded H.clean (rho.ownKey v) k with h | ⟨j₀, h1, s, B, hB, e⟩
  · rw [h]
    exact ((TodayCalls.fine (r := run S rho hn c W η) v t).2 i).sane.genesis
  obtain ⟨ℓ, hℓ, hcall⟩ := id hB.tick
  have h4 := (R.read.ticks j₀ ℓ _ hℓ hcall hB.time).1 h1
  obtain ⟨-, -, hkn, -⟩ := count_at (c := c) (W := W) (η := η) H.clean hℓ hcall hB.time hB.joined
  exact (grows_at h4).1 ((hkn.chains _).2 ⟨B, (AC.deepest_mem hB.result).1.1.1, e⟩)

/-- **The record that counts** has all that the node confirmed in the last count, if it is not
against the root. A lock can stop the result of the count. But every lock is part of the record. -/
theorem kept (hj : 0 < j) {X : Name S rho hn}
    (hX : (run S rho hn c W η).outcome.confirms v (j - 1) X)
    (hone : OneChain X ((run S rho hn c W η).within v t i).known.root) :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k
    X ≤ keptOf S rho hn n.ac n.fg.toFrame := by
  intro n
  have hc := H.clean
  obtain ⟨t1, t2⟩ := R.reader.slot
  obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
  have hup := R.reader.last hj
  rw [Nat.add_sub_cancel] at hX hup
  have hs := R.sees H
  obtain ⟨k₀, ℓ, hℓ, hcall, ht, hjn⟩ := counted hc H.follows hup
  have hk : k₀ < k := (R.read.ticks k₀ ℓ _ hℓ hcall ht).2 (by omega)
  obtain ⟨-, hres, hkn, hconf⟩ := count_at (c := c) (W := W) (η := η) hc hℓ hcall ht hjn
  have hgr := grows_at (S := S) (rho := rho) (hn := hn) (c := c) (W := W) (η := η) (v := v)
    (i := i) (T := 4 * q + 6) (t := t) (by omega)
  rcases hX.2 with ⟨Rn, hRn, hXR, hXL⟩ | ⟨-, hle⟩
  swap
  · exact (hle.trans hgr.2).trans (root_le_kept hs _)
  obtain ⟨B, hG, rfl⟩ := Option.map_eq_some_iff.1 (hres.symm.trans hRn)
  -- no count since then has changed the record
  have hrec := record_eq hc (y := rho.ownKey v) hk fun j₀ h1 h2 s B' hB => by
    have h3 := simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt h1)
    rw [ht, hB.time] at h3
    have h3 := time_lt (h3.trans_lt (time_lt_succ _))
    obtain ⟨ℓ', hℓ', hcall'⟩ := hB.tick
    have h4 := (R.read.ticks j₀ ℓ' _ hℓ' hcall' hB.time).1 h2
    obtain rfl : s = q := by omega
    have := tick_unique hc hℓ hcall hℓ' hcall' (ht.trans hB.time.symm)
    omega
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k₀
  have hbe : ∀ i < k₀, (simTraceAt S rho hn).time i ≤ (simTraceAt S rho hn).time k₀ :=
    fun i hi => simTraceAt_time_mono S rho hn hc.valid hi.le
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hs₀ := TodayRun.sees hc h0 hbe hy hkn
  have hBt := (AC.deepest_mem hG).1.1
  have hstay : (⟨n.ac.latestConfirmed⟩ : Name S rho hn) =
      ⟨((simTraceAt S rho hn).state (rho.ownKey v) (k₀ + 1)).ac.latestConfirmed⟩ := Name.ext hrec
  have hin := R.record_in H
  rcases hone with hone | hone
  · exact hone.trans (root_le_kept hs _)
  suffices h : X ≤ (⟨n.ac.latestConfirmed⟩ : Name S rho hn) from le_kept hs hin h (.inr hone)
  by_cases hnv : AC.conflictsWithLock (par E S hn)
      ((simTraceAt S rho hn).state (rho.ownKey v) k₀).ac.locks
        ((simTraceAt S rho hn).state (rho.ownKey v) k₀).fg.toFrame
          ((simTraceAt S rho hn).time k₀) B
  · -- the lock against the result is above `X`, and part of the record
    obtain ⟨L, hL, hBL⟩ := hnv
    obtain ⟨hLt, l', ⟨l, hl, B₀, hB₀, e₀, hlive, rfl⟩, e'⟩ := (AC.deepest_mem hL).1
    have hLB := AC.anc_viableAncestor ((simTraceAt S rho hn).state (rho.ownKey v) k₀).fg.toFrame B₀
    obtain rfl := hs₀.ok.coherent.1 hLt (AC.mem_of_anc hLB hB₀) e'.symm
    obtain ⟨Y, hY, e⟩ := hs₀.below hBt (hgr.2.trans hone) hXR
    obtain rfl : (⟨Y.root⟩ : Name S rho hn) = X := Name.ext e
    have hYL : Goldilocks.Compatible _ Y _ :=
      not_not.1 fun hn => (hconf B hG Y hY).1 hXL ⟨_, hL, hn⟩
    have hYL := hYL.resolve_right fun h => hBL (.inr (h.trans ((hs₀.le Y hY B hBt).1 hXR)))
    have h1 := (hs₀.le Y hY B₀ hB₀).2 (hYL.trans hLB)
    refine (h1.trans (lock_record hc h0 hbe hy hl hB₀ e₀)).trans_eq ?_
    rw [hstay]
    refine Name.ext ((record_step hc _ k₀).resolve_right ?_).symm
    rintro ⟨s, B', hB', -⟩
    obtain rfl : s = q := by
      have := (time_lt (hB'.time.symm.trans ht |>.trans_lt (time_lt_succ _)))
      have := (time_lt (ht.symm.trans hB'.time |>.trans_lt (time_lt_succ _)))
      omega
    obtain rfl := Option.some.inj (hB'.result.symm.trans hG)
    exact hB'.free ⟨_, hL, hBL⟩
  · have hct : Counts S rho hn (rho.ownKey v) k₀ q B := ⟨⟨ℓ, hℓ, hcall⟩, ht, hjn, hG, hnv⟩
    rw [hstay]
    rcases record_count hc hct with ⟨D, hD, e, h⟩ | e
    · exact (hXR.trans ((hs₀.le B hBt D hD).2 h)).trans_eq (Name.ext e)
    · exact hXR.trans_eq (Name.ext e.symm)

/-- **The record that counts is the root, or the node confirmed it.** -/
theorem source :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k
    let m := (run S rho hn c W η).within v t i
    keptOf S rho hn n.ac n.fg.toFrame ≤ m.known.root ∨
      ∃ s < j, (run S rho hn c W η).outcome.confirms v s (keptOf S rho hn n.ac n.fg.toFrame) ∧
        keptOf S rho hn n.ac n.fg.toFrame ∈
          ((run S rho hn c W η).state v (4 * s + 6)).known.chains := by
  intro n m
  have hs := R.sees H
  cases hl : AC.lookup n.fg.toFrame n.ac.latestConfirmed with
  | none =>
    unfold keptOf
    rw [hl]
    exact .inl hs.root.ge
  | some D =>
    unfold keptOf
    rw [hl]
    obtain ⟨-, e⟩ := AC.lookup_eq_some hl
    rcases recorded H.clean (rho.ownKey v) k with h | ⟨j₀, h1, s, B, hB, e'⟩
    · exact .inl ((Name.ext (e.trans h) : (⟨D.root⟩ : Name S rho hn) = ⊥).trans_le bot_le)
    have e : (⟨D.root⟩ : Name S rho hn) = ⟨B.root⟩ := Name.ext (e.trans e'.symm)
    have := R.reader.slot
    obtain ⟨ℓ, hℓ, hcall⟩ := id hB.tick
    have h4 := (R.read.ticks j₀ ℓ _ hℓ hcall hB.time).1 h1
    obtain ⟨-, -, hkn, -⟩ := count_at (c := c) (W := W) (η := η) H.clean hℓ hcall hB.time hB.joined
    refine .inr ⟨s, by omega, ?_⟩
    change _ ∧ (⟨D.root⟩ : Name S rho hn) ∈ _
    rw [e]
    exact ⟨e ▸ confirms_count H.clean hB,
      (hkn.chains _).2 ⟨B, (AC.deepest_mem hB.result).1.1.1, rfl⟩⟩

/-- What the output is made of. -/
theorem tip_iff (C : Name S rho hn) :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k
    C ≤ tip S rho hn v k τ ↔
      C ≤ keptOf S rho hn n.ac n.fg.toFrame ∧ C ≤ headOf S rho hn n.ac n.fg.toFrame τ :=
  shown_iff (R.sees H) C

/-- **The output has what all vote for** and the node confirmed in its last count. -/
theorem shows (hj : 0 < j) {C : Name S rho hn} (hon : (run S rho hn c W η).outcome.onTime j)
    (hC : (run S rho hn c W η).outcome.AllVoteFor j C)
    (hf : TodayCalls.Fits (run S rho hn c W η) v t i C)
    (h : (run S rho hn c W η).outcome.confirms v (j - 1) C) : C ≤ tip S rho hn v k τ :=
  (R.tip_iff H C).2 ⟨R.kept H hj h hf.root, R.head H hon hC hf⟩

/-- **Everybody votes for what the node shows**, if everybody voted for its root and for its record
once the node had confirmed it. -/
theorem followed (hr : (run S rho hn c W η).outcome.AllVoteFor j
      ((run S rho hn c W η).within v t i).known.root)
    (h : ∀ s < j, ∀ C, (run S rho hn c W η).outcome.confirms v s C →
      C = keptOf S rho hn ((simTraceAt S rho hn).state (rho.ownKey v) k).ac
        ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame →
      C ∈ ((run S rho hn c W η).state v (4 * s + 6)).known.chains →
        (run S rho hn c W η).outcome.AllVoteFor j C) :
    (run S rho hn c W η).outcome.AllVoteFor j (tip S rho hn v k τ) := by
  have hle := ((R.tip_iff H _).1 le_rfl).1
  rcases R.source H with h' | ⟨s, hs, hc, hin⟩
  · exact fun y hy => (hle.trans h').trans (hr y hy)
  · exact fun y hy => hle.trans (h s hs _ hc rfl hin y hy)

end Asks

/-! ## Two outputs -/

/-- **What a run gives** for all that everybody votes for in slot `a` or later, to all who ask in
slot `b` or later. -/
structure Sure (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (c W η : Time) (a b : Nat) : Prop
    extends Based S rho hn c W η where
  near : a ≤ b ∧ b ≤ a + 1
  onTime : ∀ j ≥ b, time E (4 * j + 2) ≤ rho.horizon → (run S rho hn c W η).outcome.onTime j
  /-- Everybody voted for the root of the node. -/
  roots : ∀ {v τ t j k i}, Asks S rho hn c W η v τ t j k i → b ≤ j →
    (run S rho hn c W η).outcome.AllVoteFor j ((run S rho hn c W η).within v t i).known.root
  /-- Nothing that the node knows is against what everybody voted for. -/
  fits : ∀ {v τ t j k i}, Asks S rho hn c W η v τ t j k i → b ≤ j → ∀ C,
    (run S rho hn c W η).outcome.AllVoteFor j C → TodayCalls.Fits (run S rho hn c W η) v t i C
  /-- The node has confirmed what everybody voted for in an earlier slot. -/
  counts : ∀ {v τ t j k i}, Asks S rho hn c W η v τ t j k i → ∀ s ≥ a, s < j → ∀ C,
    (run S rho hn c W η).outcome.AllVoteFor s C → (run S rho hn c W η).outcome.confirms v (j - 1) C
  /-- Everybody votes for what somebody confirmed in an earlier slot. -/
  votes : ∀ {v τ t j k i}, Asks S rho hn c W η v τ t j k i → ∀ u, ∀ s ≥ a, s < j → ∀ C,
    (run S rho hn c W η).outcome.confirms u s C → (run S rho hn c W η).outcome.AllVoteFor j C
  /-- The node has confirmed the block of a sole leader. -/
  live : ∀ {v τ t j k i}, Asks S rho hn c W η v τ t j k i → ∀ n ≥ a, n + 1 < j → ∀ p Q,
    (run S rho hn c W η).outcome.onlyLeader n p Q →
      (run S rho hn c W η).outcome.confirms v (j - 1) Q.block

/-- **From slot `p` on everybody votes for what a node shows.** -/
@[expose] def Followed (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (c W η : Time) (p : Nat) : Prop :=
  ∀ {v τ t j k i}, Asks S rho hn c W η v τ t j k i → p ≤ j →
    (run S rho hn c W η).outcome.AllVoteFor j (tip S rho hn v k τ)

namespace Sure

variable [Ordered S rho hn] {c W η : Time} {a b p : Nat} (H : Sure S rho hn c W η a b) {v u : V}
  {τ τ' : Time} {t j k i t' j' k' i' : Nat}
include H

private theorem on (R : Asks S rho hn c W η v τ t j k i) (hj : b ≤ j) :
    (run S rho hn c W η).outcome.onTime j :=
  H.onTime j hj (((time_le R.reader.slot.1).trans R.low).trans R.reached)

/-- What a node confirmed in its last count, it shows. -/
theorem shows_confirmed (R : Asks S rho hn c W η v τ t j k i) (hj : a < j) {C : Name S rho hn}
    (h : (run S rho hn c W η).outcome.confirms v (j - 1) C) : C ≤ tip S rho hn v k τ := by
  have := H.near
  have hC := H.votes R v (j - 1) (by omega) (by omega) C h
  exact R.shows H.toBased (by omega) (H.on R (by omega)) hC (H.fits R (by omega) C hC) h

/-- What everybody votes for in some slot, everybody shows later. -/
theorem shows (R' : Asks S rho hn c W η u τ' t' j' k' i') (hj : a ≤ j) (hjj : j < j')
    {C : Name S rho hn} (hC : (run S rho hn c W η).outcome.AllVoteFor j C) :
    C ≤ tip S rho hn u k' τ' :=
  H.shows_confirmed R' (by omega) (H.counts R' j hj hjj C hC)

/-- **Everybody votes for what a node shows**, if its record is not from before slot `a`. -/
theorem followed (R : Asks S rho hn c W η v τ t j k i) (hj : b ≤ j)
    (h : let n := (simTraceAt S rho hn).state (rho.ownKey v) k
      ∀ s < j, (run S rho hn c W η).outcome.confirms v s (keptOf S rho hn n.ac n.fg.toFrame) →
        keptOf S rho hn n.ac n.fg.toFrame ∈
          ((run S rho hn c W η).state v (4 * s + 6)).known.chains → a ≤ s) :
    (run S rho hn c W η).outcome.AllVoteFor j (tip S rho hn v k τ) :=
  R.followed H.toBased (H.roots R hj) fun s hs C hC h' hin => by
    subst h'
    exact H.votes R v s (h s hs hC hin) hs _ hC

variable (F : Followed S rho hn c W η p) (hp : b ≤ p)
include F hp

/-- **Two outputs are on one chain.** -/
theorem compatible (R : Asks S rho hn c W η v τ t j k i) (hj : p ≤ j)
    (R' : Asks S rho hn c W η u τ' t' j' k' i') (hj' : p ≤ j') :
    OneChain (tip S rho hn v k τ) (tip S rho hn u k' τ') := by
  have := H.near
  rcases Nat.lt_trichotomy j j' with h | rfl | h
  · exact .inl (H.shows R' (by omega) h (F R hj))
  · have on := H.on R (by omega)
    obtain ⟨y, hy⟩ : ((run S rho hn c W η).voters j).Nonempty := by
      rw [← Set.ncard_pos]
      exact (Nat.zero_le _).trans_lt on.majority
    exact H.valid.rules.tree _ _ _ (F R hj y hy) (F R' hj y hy)
  · exact .inr (H.shows R (by omega) h (F R' hj'))

/-- **The output of a node only grows.** -/
theorem grows (R : Asks S rho hn c W η v τ t j k i) (hj : p ≤ j) (hkk : k ≤ k')
    (R' : Asks S rho hn c W η v τ' t' j' k' i') : tip S rho hn v k τ ≤ tip S rho hn v k' τ' := by
  have := H.near
  have := R.step_le H.clean hkk R'
  have := R.reader.slot
  have := R'.reader.slot
  rcases (by omega : j ≤ j').lt_or_eq with h | rfl
  · exact H.shows R' (by omega) h (F R hj)
  · have hC := F R hj
    have hf := H.fits R' (by omega) _ hC
    exact (R'.tip_iff H.toBased _).2 ⟨R.kept_later H.toBased hkk R' hf.root
      ((R.tip_iff H.toBased _).1 le_rfl).1, R'.head H.toBased (H.on R' (by omega)) hC hf⟩

/-- The two facts about outputs. -/
theorem steady : Steady S rho hn c W η p false where
  clean := H.clean
  compatible R hj R' hj' := H.compatible F hp R hj R' hj'
  grows R hj hkk R' := H.grows F hp R hj hkk R'
  spreads R hj R' h := H.shows R' (hp.trans hj |>.trans' H.near.1) h (F R hj)

omit F hp in
theorem served : Served S rho hn c W η a false where
  clean := H.clean
  led R n h1 h2 p Q hQ := H.shows_confirmed R (by omega) (H.live R n h1 h2 p Q hQ)

end Sure

/-! ## Who can ask -/

variable {on : Bool}

/-- A node that is ready did not restart while it was awake. -/
private theorem ready_calm (hc : Faithful S rho on) {v : V} {σ c' : Time}
    (hv : rho.point.Ready c' v σ)
    {q : Nat} (hq : (simTraceAt S rho hn).RestartAt (rho.ownKey v) q)
    (hle : (simTraceAt S rho hn).time q ≤ σ) :
    (simTraceAt S rho hn).time q ≤ max 0 (σ - c' - 1) := by
  by_contra h
  exact no_restart hc hq (le_max_left _ _) (not_le.1 h) fun u h1 h2 =>
    hv.2 u h1 (h2.le.trans hle)

/-- So it did not restart at the time of the last tick. -/
private theorem ready_tick (hc : Faithful S rho on) {v : V} {σ c' : Time} {T : Nat} (hT : 0 < T)
    (h1 : time E T ≤ σ) (h2 : σ - c' - 1 < time E T) (hv : rho.point.Ready c' v σ) {q : Nat}
    (hq : (simTraceAt S rho hn).RestartAt (rho.ownKey v) q) :
    (simTraceAt S rho hn).time q ≠ time E T := fun e => by
  have h3 := ready_calm hc hv hq (e.trans_le h1)
  rw [e] at h3
  exact absurd h3 (not_le.2 (max_lt
    ((time_nonneg (E := E) 0).trans_lt ((time_lt_succ 0).trans_le (time_le hT))) h2))

/-- **A user who is ready can ask** in any state between two events. -/
private theorem reader_at [Ordered S rho hn] (hc : Faithful S rho on) (c W η : Time) {v : V}
    {σ c' : Time} {T k : Nat} (h1 : time E T ≤ σ) (h2 : σ < time E (T + 1))
    (hv : rho.point.Ready c' v σ) (hc' : 11 * E.ΔAC ≤ c') (hz : σ ≤ rho.horizon)
    (hbe : ∀ j < k, (simTraceAt S rho hn).time j ≤ σ)
    (haf : ∀ j ≥ k, (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
      σ ≤ (simTraceAt S rho hn).time j)
    (hpos : (simTraceAt S rho hn).IsCall (rho.ownKey v) k → (simTraceAt S rho hn).pos k = 0)
    (hT : 0 < T) :
    ∃ t i, (t = T ∨ T = t + 1 ∧ σ = time E T) ∧
      ReadAt (S := S) (rho := rho) (hn := hn) c W η v t k i on ∧
        (2 ≤ t → TodayCalls.Reader (run S rho hn c W η on) v t i ((t - 2) / 4)) := by
  have hΔ := E.ΔAC_pos
  have hs : σ < time E T + E.ΔAC := by
    refine h2.trans_eq ?_
    unfold time
    push_cast
    ring
  have hlt : max 0 (σ - c' - 1) ≤ time E T := max_le (time_nonneg T) (by linarith)
  have calm := fun q hq => ready_tick (hn := hn) hc hT h1 (by linarith) hv (q := q) hq
  obtain ⟨t, i, ht, hR⟩ := readAt (hn := hn) hc c W η h1 h2 hv.1 hz (hv.2 _ hlt h1) calm hbe haf
    hpos hT
  refine ⟨t, i, ht, hR, fun h2t => ?_⟩
  have htT : t ≤ T := by omega
  have hle := (time_le (E := E) htT).trans h1
  -- the node is up from the start of each slot that began late enough
  have up : ∀ s d, 4 * s + d ≤ t → t ≤ 4 * s + 9 → v ∈ (run S rho hn c W η on).upTo s d := by
    intro s d h3 h4
    have h5 := (time_le (E := E) h3).trans hle
    refine (upTo_eq c W η hc (s := s) (d := d) (h5.trans hz)).ge
      ⟨fun hf => hv.1 (rho.point.faultyAt_mono h5 hf), fun u h6 h7 => hv.2 u ?_ (h7.trans h5)⟩
    change time E (4 * s + 0) ≤ u at h6
    refine (max_le (time_nonneg _) ?_).trans h6
    have h8 : time E T ≤ time E (4 * s + 0) + 10 * E.ΔAC := by
      refine (time_le (by omega : T ≤ 4 * s + 0 + 10)).trans_eq ?_
      unfold time
      push_cast
      ring
    linarith
  refine ⟨by omega, up _ _ (by omega) (by omega), fun h => up _ _ (by omega) (by omega), ?_⟩
  intro l hl hr
  -- a restart among the calls of the step would be in the time that the node was awake
  have hmem : TodayCalls.Call.restart ∈ upToCut S rho hn v (t + 1) k := by
    obtain ⟨l', e⟩ := step_prefix (c := c) (W := W) (η := η) (v := v) (t := t) (i := k) hc
    change ((run S rho hn c W η on).step v t)[l]? = _ at hr
    rw [e, List.getElem?_append_left (hR.calls ▸ hl)] at hr
    exact List.mem_of_getElem? hr
  obtain ⟨q, hq, hr⟩ := List.mem_flatMap.1 hmem
  classical
  obtain ⟨hqk, hin⟩ := List.mem_filter.1 hq
  have hin := of_decide_eq_true hin
  have hr : (simTraceAt S rho hn).RestartAt (rho.ownKey v) q := by
    refine restart_of_callsOf hin.1 ?_
    rwa [took_other fun B hB => ?_] at hr
    rw [took_accept hB] at hr
    cases List.mem_singleton.1 hr
  have h3 := ready_calm hc hv hr (hbe q (List.mem_range.1 hqk))
  have h4 := hin.2
  rw [ite_eq_left hr, time_step] at h4
  refine absurd (h4.1.trans_le h3) (not_lt.2 (max_le (time_nonneg t) ?_))
  have h5 : time E T ≤ time E t + E.ΔAC := by
    refine (time_le (by omega : T ≤ t + 1)).trans_eq ?_
    unfold time
    push_cast
    ring
  linarith

/-- **At the end of a time**, users ask in this state. -/
theorem asks_end [Ordered S rho hn] (hc : Faithful S rho on) (c W η : Time) {v : V} {τ c' : Time}
    {T : Nat} (hT : 2 ≤ T) (h1 : time E T ≤ τ) (h2 : τ < time E (T + 1))
    (hv : rho.point.Ready c' v τ) (hc' : 11 * E.ΔAC ≤ c') (hz : τ ≤ rho.horizon) :
    ∃ i, Asks S rho hn c W η v τ T ((T - 2) / 4)
      (cutMap S rho hn ((Consensus.reads rho).endCut τ)) i on := by
  have h0 := (time_nonneg (E := E) T).trans h1
  have hI : (Consensus.reads rho).endCut τ ≤ rho.events.length := Nat.findGreatest_le _
  have haf : ∀ j ≥ cutMap S rho hn ((Consensus.reads rho).endCut τ),
      (simTraceAt S rho hn).IsCall (rho.ownKey v) j → τ < (simTraceAt S rho hn).time j := by
    rintro j hj ⟨l, hl⟩
    by_contra h
    exact absurd (lt_cutMap_endCut S rho hn (by rw [← simTraceAt_eq, hl.2]; exact nofun)
      (not_lt.1 h)) (not_lt.2 hj)
  obtain ⟨t, i, ht, hR, hr⟩ := reader_at (hn := hn) hc c W η h1 h2 hv hc' hz
    (fun j hj => (time_le_of_lt_cutMap S rho hn hc.valid hI hj).trans (cutTime_endCut_le S rho h0))
    (fun j hj hcj => (haf j hj hcj).le)
    (Goldilocks.Obligations.Growing.cutMap_boundary S rho hn _ _) (by omega)
  have hΔ := E.ΔAC_pos
  have hs : τ < time E T + E.ΔAC := by
    refine h2.trans_eq ?_
    unfold time
    push_cast
    ring
  -- the node has ticked
  obtain rfl : t = T := ht.resolve_right fun ⟨h3, h4⟩ => by
    obtain ⟨q, ℓ, hℓ, hcall, hq⟩ := exists_tick (S := S) (hn := hn) hc
      (fun hf => hv.1 (rho.point.faultyAt_mono h1 hf))
      (hv.2 _ (max_le (time_nonneg T) (by linarith)) h1) (h1.trans hz)
    have h5 := mt (hR.ticks q ℓ _ hℓ hcall hq).1 (by omega)
    exact absurd (haf q (not_lt.1 h5) ⟨_, hℓ⟩) (not_lt.2 (hq.trans h4.symm).le)
  exact ⟨i, h1, h2, hz, hR, hr hT⟩

/-- What a node shows at the end of a time. -/
theorem shown_eq (hc : Faithful S rho on) (v : V) (τ : Time) : shown S rho hn v τ =
    tip S rho hn v (cutMap S rho hn ((Consensus.reads rho).endCut τ)) τ := by
  have hI : (Consensus.reads rho).endCut τ ≤ rho.events.length := Nat.findGreatest_le _
  unfold shown
  rw [today_stateAt, tip_eq hc hI]

/-- **The event of a tick**: the node's first call in it is at the cut of the event. -/
private theorem tick_event (hc : Faithful S rho on) {v : V} {T : Nat}
    (hu : rho.point.HonestAt v (time E T)) (ha : E.awake v (time E T) = true)
    (hz : time E T ≤ rho.horizon) :
    ∃ q ℓ, rho.events[q]? = some (.tick v (time E T)) ∧
      (simTraceAt S rho hn).CallAt (rho.ownKey v) (cutMap S rho hn q) (.ac ℓ) ∧ ℓ.call = .tick ∧
        (simTraceAt S rho hn).time (cutMap S rho hn q) = time E T ∧
          cutMap S rho hn q < cutMap S rho hn (q + 1) := by
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 (hc.valid.tick_total v _ (time_nonneg T) hz hu ha)
  obtain ⟨hg, he⟩ := simTraceAt_tick_public_group S rho hn hc.valid hq ⟨(T : Int), mul_comm _ _⟩
  obtain ⟨ℓ, h1, h2, h3⟩ := Compose.tick_first_cut _ _ _ hg
  have := List.length_pos_iff.2 hg.1
  exact ⟨q, ℓ, hq, h2, h1, h3, by omega⟩

/-- **After any event** users ask in this state, by the clock of the node. -/
theorem asks_cut [Ordered S rho hn] (hc : Faithful S rho on) (c W η : Time) {v : V} {n T : Nat}
    {c' : Time} (hT : 2 < T) (hi : n + 1 ≤ rho.events.length) (h1 : time E T ≤ rho.cutTime (n + 1))
    (h2 : rho.cutTime (n + 1) < time E (T + 1)) (hv : rho.point.Ready c' v (rho.cutTime (n + 1)))
    (hc' : 11 * E.ΔAC ≤ c') :
    ∃ t i', T ≤ t + 1 ∧ t ≤ T ∧ Asks S rho hn c W η v (Simulation.stateAt S rho hn v (n + 1)).now t
      ((t - 2) / 4) (cutMap S rho hn (n + 1)) i' on := by
  have hev : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hΔ := E.ΔAC_pos
  obtain ⟨e, he⟩ : ∃ e, rho.events[n]? = some e := ⟨_, List.getElem?_eq_getElem hi⟩
  have hσ : rho.cutTime (n + 1) = e.time := by simp only [Model.Run.cutTime, he]
  have hz := (hc.valid.in_horizon e (List.mem_of_getElem? he)).2
  rw [← hσ] at hz
  have hlt : rho.cutTime (n + 1) < time E T + E.ΔAC := by
    refine h2.trans_eq ?_
    unfold time
    push_cast
    ring
  have hu : rho.point.HonestAt v (time E T) := fun hf => hv.1 (rho.point.faultyAt_mono h1 hf)
  have ha : E.awake v (time E T) = true :=
    hv.2 _ (max_le (time_nonneg T) (by linarith)) h1
  obtain ⟨t, i', ht, hR, hr⟩ := reader_at (hn := hn) (k := cutMap S rho hn (n + 1)) hc c W η h1 h2
    hv hc' hz (fun j hj => time_le_of_lt_cutMap S rho hn hc.valid hi hj) (fun j hj _ => by
      have h1 := (Goldilocks.Obligations.readPoint_after_event S rho hn hev he).2
      rw [← simTraceAt_eq, ← hσ] at h1
      exact h1.trans (simTraceAt_time_mono S rho hn hc.valid hj))
    (Goldilocks.Obligations.Growing.cutMap_boundary S rho hn _ _) (by omega)
  have htT : t ≤ T := by omega
  have hle := time_le (E := E) htT
  obtain ⟨q, ℓ, hq, hℓ, hcall, hqt, hlen⟩ := tick_event (hn := hn) hc hu ha (h1.trans hz)
  have hnow := Goldilocks.Obligations.now_mono S rho hn hev v
  have hclock := (Goldilocks.Obligations.now_bounds_cut S rho hn hev v hi).2
  -- the clock is not before the last tick
  have h3 : time E t ≤ (Simulation.stateAt S rho hn v (n + 1)).now := by
    have ha' : E.awake v (time E t) = true := by
      rcases ht with rfl | ⟨rfl, h⟩
      · exact ha
      refine hv.2 _ (max_le (time_nonneg t) ?_) (hle.trans h1)
      have : time E (t + 1) = time E t + E.ΔAC := by
        unfold time
        push_cast
        ring
      linarith
    obtain ⟨q, ℓ, hq, hℓ, hcall, hqt, -⟩ := tick_event (hn := hn) hc
      (fun hf => hu (rho.point.faultyAt_mono hle hf)) ha' ((hle.trans h1).trans hz)
    have h2 : q < n + 1 := by
      by_contra h
      exact absurd ((hR.ticks _ ℓ _ hℓ hcall hqt).2 le_rfl)
        (cutMap_mono S rho hn (not_lt.1 h)).not_gt
    exact (Goldilocks.Obligations.now_after_local_event S rho hn hev hq rfl).ge.trans (hnow h2)
  -- and it is not at the next one
  have h4 : (Simulation.stateAt S rho hn v (n + 1)).now < time E (t + 1) := by
    rcases ht with rfl | ⟨rfl, -⟩
    · exact hclock.trans_lt h2
    by_contra h4
    have h5 := Goldilocks.Obligations.tick_before_stored_clock S rho hn hev hq
      ((time_nonneg t).trans_lt (time_lt_succ t)) (not_lt.1 h4) fun q' _ hq' => by
        obtain ⟨hg, -⟩ := simTraceAt_restart S rho hn hc.valid hq'
        obtain ⟨l, hl, e⟩ := Goldilocks.Node.restart_cuts (rho.ownKey v)
          ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn q')) (time E (t + 1))
        obtain ⟨h6, h7⟩ := Compose.group_cut hg (k := 0) (c := .ac l) (by
          change (Goldilocks.Node.restart _ _ _).2[0]? = _
          rw [e]
          rfl)
        exact ready_tick hc (by omega) h1 (by linarith) hv ⟨l, h6, hl⟩ h7
    have h6 := (hR.ticks _ ℓ _ hℓ hcall hqt).1
      (hlen.trans_le (cutMap_mono S rho hn (Nat.succ_le_of_lt h5)))
    omega
  exact ⟨t, i', by omega, htT, h3, h4, hclock.trans hz, hR, hr (by omega)⟩

end Consensus.Layers.Slots.TodayRun
end
