module
public import ConsensusLeanLayers.Check.TodayCallsReads
public import ConsensusLeanLayers.Slots.TodayRunHeads
public import ConsensusLeanLayers.Slots.TodayRunSteps
import ConsensusLeanLayers.Slots.TodayBlocks
import ConsensusLeanLayers.Slots.TodayRunCalls
import ConsensusLeanLayers.Slots.TodayRunGood
import ConsensusLeanLayers.Slots.TodayRunRecoveryProof
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.MergedOpponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Core
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.HeadLock
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The head of today's node when a user asks

A user can ask at any time, also between two delays, and between two events of one time. Today's
node then walks from its highest live lock along the votes of the last slot whose votes are due
(`latestView`), in its whole tree.

* `head_extends` is about the walk alone: it goes to a block with a majority if finality does not
  rule out the block, and no live lock is against it. It asks nothing about the votes' slot or about
  what else is in the lock store.
* `readAt` gives the state that a user reads as one of the run of nodes, between two calls.
* `locks_fit` is about the live locks in such a state: none is against a block that fits the node.
* `head_has` puts them together: today's head extends all that everybody voted for in the slot
  whose votes give it, if it fits the node (`TodayCalls.Fits`).
* `shown_iff` says what the output is made of. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} [Ordered S rho hn] {on : Bool}

/-! ## The walk -/

section Walk

variable {Φ : TFrame E S hn} {K : Framed.Known (Name S rho hn)} {A : AC.ACState (par E S hn).n}
  {t : Time} {s : Nat} {L : Look V (Name S rho hn)} {W : AC.View (par E S hn).n}
  {C : TBlock E S hn}

/-- **Today's head extends a block with a majority**, if finality does not rule out the block and no
live lock is against it. -/
theorem head_extends (hs : Sees S rho hn Φ K) (hv : SameView s L W) (hr : Resolved Φ W)
    (hsub : W.support ⊆ W.votes) (hC : C ∈ Φ.tree)
    (hm : Majority (fun _ A => A.ncard) s L.resolved L.all (⟨C.root⟩ : Name S rho hn))
    (hfit : (K.limits (text S rho hn).record).Fits ⟨C.root⟩)
    (hl : ∀ l ∈ A.locks, l.LiveAt (par E S hn) t → ∀ B ∈ Φ.tree, B.root = l.block →
      OneChain (⟨C.root⟩ : Name S rho hn) ⟨B.root⟩) :
    Φ.Anc C (AC.getHead (par E S hn) A Φ t (Φ.viableTree Φ.tree) W s) := by
  have hF := hs.ok.rooted.1
  have hT : Φ.viableTree Φ.tree ⊆ Φ.tree := fun _ h => h.1
  refine AC.anc_getHead hs.ok.coherent hs.ok subset_rfl A t W s subset_rfl
    (fun B hB X h => AC.mem_of_anc h hB) ?_ (fun X hX => ?_) fun X Cx hCx hp hCxC =>
      AC.isBest_of_majority hs.ok hsub hT (C := C) subset_rfl subset_rfl ?_ hCx hp hCxC
  · refine hfit.imp (fun h => ?_) fun h => (hs.le C hC _ hF).1 (hs.root ▸ h)
    obtain ⟨B, hB, e⟩ := ((limits_same hs).cross _).1 h
    exact hs.ok.coherent.1 hB.1 hC e ▸ hB
  · obtain ⟨hXt, _, ⟨l, hl', B, hB, e, hlive, rfl⟩, e'⟩ := hX
    have hBX := ((movesTo_viable hs).back B hB).1
    obtain rfl := hs.ok.coherent.1 hXt (AC.mem_of_anc hBX hB) e'.symm
    have hBX := (hs.le _ hXt B hB).2 hBX
    refine (hs.oneChain hXt hC).1 ((hl l hl' hlive B hB e).elim (fun h => ?_) fun h =>
      .inl (hBX.trans h))
    exact hs.total _ ((hs.chains _).2 ⟨B, hB, rfl⟩).1 _ hBX _ h
  · change (heard L.all).ncard < 2 * (support L.resolved L.all _).ncard at hm
    rw [hv.heard_card] at hm
    refine hm.trans_eq (congrArg (2 * ·) ?_)
    refine (ncard_keys (rho := rho) _).symm.trans
      (congrArg _ (Set.ext fun i => ?_))
    obtain ⟨x, rfl⟩ : ∃ x, rho.ownKey x = i := ⟨_, ownKey_key ..⟩
    exact (rho.key.symm.injective.mem_set_image).trans (hv.supports hs hr hC x)

end Walk

/-! ## The output -/

section Output

variable {Φ : TFrame E S hn} {K : Framed.Known (Name S rho hn)} {A : AC.ACState (par E S hn).n}
  {t : Time}

/-- The record that counts: the block of the record, or the root if this block is not in the
tree. -/
noncomputable abbrev keptOf (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (A : AC.ACState (par E S hn).n) (Φ : TFrame E S hn) :
    Name S rho hn :=
  ⟨((AC.lookup Φ A.latestConfirmed).getD Φ.F).root⟩

/-- The head, by name. -/
noncomputable abbrev headOf (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (A : AC.ACState (par E S hn).n) (Φ : TFrame E S hn) (t : Time) :
    Name S rho hn :=
  ⟨(AC.acHead (par E S hn) A Φ t).root⟩

theorem kept_mem (hs : Sees S rho hn Φ K) (A : AC.ACState (par E S hn).n) :
    (AC.lookup Φ A.latestConfirmed).getD Φ.F ∈ Φ.tree := by
  cases h : AC.lookup Φ A.latestConfirmed with
  | none => exact hs.ok.rooted.1
  | some B => exact (AC.lookup_eq_some h).1

/-- The record that counts is not below the root. -/
theorem root_le_kept (hs : Sees S rho hn Φ K) (A : AC.ACState (par E S hn).n) :
    K.root ≤ keptOf S rho hn A Φ :=
  ((hs.chains _).2 ⟨_, kept_mem hs A, rfl⟩).2

/-- Nor is the head. -/
theorem root_le_head (hs : Sees S rho hn Φ K) (A : AC.ACState (par E S hn).n) (t : Time) :
    K.root ≤ headOf S rho hn A Φ t :=
  ((hs.chains _).2 ⟨_, AC.getHead_mem hs.ok (fun _ h => h.1) _ _ _ _, rfl⟩).2

/-- **The output is the common part of the record that counts and the head.** -/
theorem shown_iff (hs : Sees S rho hn Φ K) (a : Name S rho hn) :
    a ≤ ⟨(AC.acConfirmed (par E S hn) A Φ t).root⟩ ↔
      a ≤ keptOf S rho hn A Φ ∧ a ≤ headOf S rho hn A Φ t := by
  obtain ⟨h1, h2, h3⟩ := AC.acConfirmed_lower hs.ok A t
  have hk := kept_mem hs A
  have hh : AC.acHead (par E S hn) A Φ t ∈ Φ.tree :=
    AC.getHead_mem hs.ok (fun _ h => h.1) _ _ _ _
  constructor
  · exact fun h => ⟨h.trans ((hs.le _ h1 _ hk).2 h2), h.trans ((hs.le _ h1 _ hh).2 h3)⟩
  rintro ⟨ha, ha'⟩
  have root {B} (hB : B ∈ Φ.tree) : K.root ≤ ⟨B.root⟩ := ((hs.chains ⟨B.root⟩).2 ⟨B, hB, rfl⟩).2
  rcases hs.total _ ((hs.chains _).2 ⟨_, hh, rfl⟩).1 _ (root hh) _ ha' with hr | hr
  swap
  · exact hr.trans (root h1)
  obtain ⟨B, hB, e⟩ := hs.below hh hr ha'
  obtain rfl : (⟨B.root⟩ : Name S rho hn) = a := Name.ext e
  have hBk := (hs.le B hB _ hk).1 ha
  have hBh := (hs.le B hB _ hh).1 ha'
  refine (hs.le B hB _ h1).2 ?_
  unfold AC.acConfirmed
  dsimp only
  obtain ⟨X, hX⟩ := AC.exists_deepest hs.ok (S := {X | X ∈ Φ.tree ∧
    Φ.Anc X ((AC.lookup Φ A.latestConfirmed).getD Φ.F) ∧ Φ.Anc X (AC.acHead (par E S hn) A Φ t)})
    (fun _ h => h.1) ⟨B, hB, hBk, hBh⟩
  rw [hX]
  obtain ⟨hXm, hmax⟩ := AC.deepest_mem hX
  refine (Goldilocks.Anc.total hs.ok.coherent hBh hXm.2.2).elim id fun h => ?_
  by_cases hne : X = B
  · exact hne ▸ .refl
  have := AC.depth_lt_of_anc hs.ok h hne hB
  rcases hmax B ⟨hB, hBk, hBh⟩ (Ne.symm hne) with h | ⟨h, -⟩ <;> omega

end Output

/-! ## The state that a user reads -/

/-- **A state between two calls**: that of today's trace at cut `k`, which is the one of the node
here after `i` calls of step `t + 1`. The node has ticked at time `t` and not at time `t + 1`. A
user can read it also just before a tick, when other nodes act first at that time. -/
structure ReadAt (c Y η : Time) (v : V) (t k i : Nat) (on : Bool := false) : Prop where
  calls : i = (upToCut S rho hn v (t + 1) k).length
  ticks : ∀ j ℓ T, (simTraceAt S rho hn).CallAt (rho.ownKey v) j (.ac ℓ) → ℓ.call = .tick →
    (simTraceAt S rho hn).time j = time E T → (j < k ↔ T ≤ t)
  early : ∀ j < k, (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
    (simTraceAt S rho hn).time j < time E (t + 1)
  after : ∀ j ≥ k, (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
    ¬ Before S rho hn (rho.ownKey v) t j
  apart : ¬ Between S rho hn (rho.ownKey v) k
  honest : ∃ σ, 0 ≤ σ ∧ (∀ j < k, (simTraceAt S rho hn).time j ≤ σ) ∧ rho.point.HonestAt v σ
  agree : Agree c Y η ((simTraceAt S rho hn).state (rho.ownKey v) k) (t + 1)
    ((run S rho hn c Y η on).within v t i)

/-- What the node knows of blocks and of finality is what its frame says. -/
theorem ReadAt.sees (hc : Faithful S rho on) {c Y η : Time} {v : V} {t k i : Nat}
    (h : ReadAt (S := S) (rho := rho) (hn := hn) c Y η v t k i on) :
    Sees S rho hn ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame
      ((run S rho hn c Y η on).within v t i).known :=
  let ⟨_, h0, h1, h2⟩ := h.honest
  TodayRun.sees hc h0 h1 (mem_honest S rho h2) h.agree.known

omit [Ordered S rho hn] in
/-- A call for a block comes after another cut of the same event. -/
private theorem not_between (hc : Faithful S rho on) {y : Fin (Fintype.card V)} {k : Nat}
    (hk : (simTraceAt S rho hn).IsCall y k → (simTraceAt S rho hn).pos k = 0) :
    ¬ Between S rho hn y k := by
  rintro ⟨j, B, rfl, hj⟩
  obtain ⟨ℓ, hℓ, hb, -⟩ := accept_next hc hj
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid (j + 1)
  have hrun := ((simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩).upTo h0).toLocalRun
  obtain ⟨q, e, d, hg, hq, hd⟩ := Compose.call_in_group hrun
    (simTraceAt_call_honest S rho hn hc.valid hℓ) ((Trace.upTo_callAt _).2 ⟨le_rfl, hℓ⟩)
  obtain ⟨d', rfl, -⟩ := (Compose.stock_eventPairing (tr := (simTraceAt S rho hn).upTo _)
    (proposer := _) (dg := _)).block_prev _ q _ e d ℓ B hd hb
  have h1 := (hg.2.1 _ (List.getElem?_eq_some_iff.1 hd).1).2.2.2.1
  rw [← hq] at h1
  exact absurd (h1.symm.trans (hk ⟨_, hℓ⟩)) (Nat.succ_ne_zero _)

/-- **Every state between two events of the run is such a state**, if the node was awake at the last
time of a tick, `T`, and did not restart then. It is of step `T + 1` once the node has ticked, and
of the step before until then. -/
theorem readAt (hc : Faithful S rho on) (c Y η : Time) {v : V} {σ : Time} {T k : Nat}
    (h1 : time E T ≤ σ) (h2 : σ < time E (T + 1)) (hh : rho.point.HonestAt v σ)
    (hz : σ ≤ rho.horizon) (ha : E.awake v (time E T) = true)
    (hr : ∀ j, (simTraceAt S rho hn).RestartAt (rho.ownKey v) j →
      (simTraceAt S rho hn).time j ≠ time E T)
    (hbe : ∀ j < k, (simTraceAt S rho hn).time j ≤ σ)
    (haf : ∀ j ≥ k, (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
      σ ≤ (simTraceAt S rho hn).time j)
    (hpos : (simTraceAt S rho hn).IsCall (rho.ownKey v) k → (simTraceAt S rho hn).pos k = 0)
    (hT : 0 < T) :
    ∃ t i, (t = T ∨ T = t + 1 ∧ σ = time E T) ∧
      ReadAt (S := S) (rho := rho) (hn := hn) c Y η v t k i on := by
  have hap := not_between hc hpos
  have h0 := (time_nonneg (E := E) T).trans h1
  obtain ⟨j₀, ℓ₀, hℓ₀, hc₀, ht₀⟩ := exists_tick (S := S) (hn := hn) hc
    (fun hf => hh (rho.point.faultyAt_mono h1 hf)) ha (h1.trans hz)
  have hbef := fun {j} => before_of_lt_tick (j := j) hc hℓ₀ hc₀ ht₀
  -- the last tick was at time `t`, and nothing has happened at time `t + 1`
  obtain ⟨t, hct, hlast, hnext⟩ : ∃ t, (t = T ∨ T = t + 1 ∧ σ = time E T) ∧
      (∀ j ℓ T, (simTraceAt S rho hn).CallAt (rho.ownKey v) j (.ac ℓ) → ℓ.call = .tick →
        (simTraceAt S rho hn).time j = time E T → (j < k ↔ T ≤ t)) ∧
      (∀ j < k, (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
        (simTraceAt S rho hn).time j < time E (t + 1)) ∧
      ∀ j ≥ k, (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
        ¬ Before S rho hn (rho.ownKey v) t j := by
    by_cases hj : j₀ < k
    · refine ⟨T, .inl rfl, fun j ℓ T' hℓ hcall ht => ⟨fun h => ?_, fun h => ?_⟩,
        fun j hj' _ => (hbe j hj').trans_lt h2, fun j hj' hcj hb => ?_⟩
      · exact Nat.lt_succ_iff.1 (time_lt ((ht.symm.trans_le (hbe j h)).trans_lt h2))
      · rcases h.lt_or_eq with h | rfl
        · by_contra hn
          have h3 := (h1.trans (haf j (not_lt.1 hn) ⟨_, hℓ⟩)).trans_eq ht
          have := time_lt (h3.trans_lt (time_lt_succ T'))
          omega
        · exact tick_unique hc hℓ hcall hℓ₀ hc₀ (ht.trans ht₀.symm) ▸ hj
      · have := (hbef hcj).1 hb
        omega
    · have hσ : σ = time E T := le_antisymm (ht₀ ▸ haf j₀ (not_lt.1 hj) ⟨_, hℓ₀⟩) h1
      obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
      have hlt : ∀ j < k, (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
          (simTraceAt S rho hn).time j < time E (t + 1) := fun j hj' hcj =>
        ((hbe j hj').trans_eq hσ).lt_of_ne fun he =>
          hr j (restart_of_tick hc hℓ₀ hc₀ (by omega) hcj (he.trans ht₀.symm)) he
      refine ⟨t, .inr ⟨rfl, hσ⟩, fun j ℓ T' hℓ hcall ht => ⟨fun h => ?_, fun h => ?_⟩, hlt,
        fun j hj' hcj hb => ?_⟩
      · exact Nat.lt_succ_iff.1 (time_lt (ht ▸ hlt j h ⟨_, hℓ⟩))
      · by_contra hn
        have h3 := (hσ.symm.trans_le (haf j (not_lt.1 hn) ⟨_, hℓ⟩)).trans_eq ht
        have := time_lt (h3.trans_lt (time_lt_succ T'))
        omega
      · have h3 := hσ.symm.trans_le (haf j hj' hcj)
        have h4 := time_lt_succ (E := E) t
        rcases hb with hb | ⟨hb, -⟩ <;> linarith
  have h := agree_within (c := c) (W := Y) (η := η) (b := k) hc (callsAgree S rho hn)
    (agree_pre hc (startAgrees S rho hn) (callsAgree S rho hn) t)
    (fun j hj hcj => .inl (hnext.1 j hj hcj)) hnext.2
    (fun j ℓ hℓ hcall he => (hlast j ℓ t hℓ hcall he).2 le_rfl) hap
  rw [fold_within hc] at h
  exact ⟨t, _, hct, rfl, hlast, hnext.1, hnext.2, hap, ⟨σ, h0, hbe, hh⟩, h⟩

/-! ## Locks -/

/-- **No live lock is against a block that fits the node.** This is all that the head needs of the
locks. -/
theorem locks_fit (hc : Faithful S rho on) {c Y η : Time} {v : V} {t k i : Nat} {C : Name S rho hn}
    (hR : ReadAt (S := S) (rho := rho) (hn := hn) c Y η v t k i on)
    (hf : TodayCalls.Fits (run S rho hn c Y η on) v t i C) :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k
    ∀ l ∈ n.ac.locks, t / 4 ≤ l.expiry → ∀ B ∈ n.fg.toFrame.tree, B.root = l.block →
      OneChain C ⟨B.root⟩ := by
  intro n l hl he B hB e
  have hs := hR.sees hc
  have hV := textValid (hn := hn) hc
  rw [e]
  by_cases hb : (⟨l.block⟩ : Name S rho hn) = ⊥
  · rw [hb]
    exact .inr bot_le
  obtain ⟨j, L, h3, h4, h5⟩ := lock_of hR.agree hl (by rwa [Nat.add_sub_cancel]) hb
    (e ▸ (hs.le _ hs.ok.rooted.1 B hB).2 (hs.ok.rooted.2 B hB))
  exact (hf.locks L ⟨j, h3, h4 ▸ he⟩).elim (fun h => hV.rules.tree _ _ _ h h5)
    fun h => .inr (h5.trans h)

/-! ## The head -/

omit [Ordered S rho hn] [DecidableEq V] in
/-- The votes that give the head are those of slot `slotAt t`. -/
private theorem latest_eq {A : AC.ACState (par E S hn).n} {Φ : TFrame E S hn} {τ : Time}
    {t : Nat} (h1 : time E t ≤ τ) (h2 : τ < time E (t + 1)) (ht : 2 ≤ t) :
    AC.latestView (par E S hn) A Φ τ =
      (AC.voteView A Φ ((slotAt t : Nat) : Int) ⊤, ((slotAt t : Nat) : Int)) := by
  have hw : Within E (t + 1) τ := ⟨time_step (E := E) t ▸ h1, h2⟩
  have hsl := hw.slot (S := S) (hn := hn) ((time_nonneg t).trans h1)
  rw [Nat.add_sub_cancel] at hsl
  have hd : (par E S hn).ts ((par E S hn).slot τ : Nat) + 2 * (par E S hn).Δ ≤ τ ↔
      4 * (t / 4) + 2 ≤ t := by
    have := ts_time (E := E) S hn (t / 4) 2
    rw [hsl, show (par E S hn).ts ((t / 4 : Nat) : Int) + 2 * (par E S hn).Δ = _ from this]
    exact ⟨fun h => Nat.lt_succ_iff.1 (time_lt (h.trans_lt h2)), fun h => (time_le h).trans h1⟩
  unfold AC.latestView
  dsimp only
  by_cases h : 4 * (t / 4) + 2 ≤ t
  · rw [ite_eq_left (hd.2 h), hsl, show slotAt t = t / 4 by unfold slotAt; omega]
  · rw [ite_eq_right (mt hd.1 h), hsl,
      show ((t / 4 : Nat) : Int) - 1 = ((slotAt t : Nat) : Int) by unfold slotAt; omega]

omit [Ordered S rho hn] [DecidableEq V] in
/-- A vote in a pool has a time. -/
private theorem voteStamp_lt {A : AC.ACState (par E S hn).n} {τ : Time} (hp : Pools A τ) {s : Nat}
    {y : AC.Vote (par E S hn).n} (hy : y ∈ A.pool s) : A.voteStamp y < ⊤ := by
  obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hy
  unfold AC.ACState.voteStamp
  rw [(hp.1 s p hp').1]
  cases hl : (A.entries s).lookup p.1 with
  | none => exact absurd rfl (bne_iff_ne.1 (List.lookup_eq_none_iff.1 hl p hp'))
  | some u => exact WithBot.coe_lt_coe.2 (WithTop.coe_lt_top u)

/-- **All votes of a slot that today's node has**, as a look: if its pool is `all`, and the votes
`supp` of it are for blocks of its tree that are not of a later slot, a majority among these is one
in its view. -/
private theorem latest_majority {A : AC.ACState (par E S hn).n} {Φ : TFrame E S hn}
    {K : Framed.Known (Name S rho hn)} (hs : Sees S rho hn Φ K) {τ : Time} (hp : Pools A τ)
    (hst : ∀ B ∈ Φ.tree, A.blockStamp B.root < ⊤) {s : Nat}
    {supp all : Votes V (Name S rho hn)} (hall : ∀ x X, (x, X) ∈ all ↔
      (⟨rho.ownKey x, s, X.root⟩ : AC.Vote (Fintype.card V)) ∈ A.pool s)
    (hsupp : ∀ y ∈ supp, y ∈ all ∧ ∃ H ∈ Φ.tree, H.root = y.2.root ∧ H.slot ≤ s)
    {C : Name S rho hn} (hm : Majority (fun _ A => A.ncard) s supp all C) :
    ∃ L : Look V (Name S rho hn), SameView s L (AC.voteView A Φ (s : Int) ⊤) ∧
      (AC.voteView A Φ (s : Int) ⊤).support ⊆ (AC.voteView A Φ (s : Int) ⊤).votes ∧
        Majority (fun _ A => A.ncard) s L.resolved L.all C := by
  have mv : ∀ y, y ∈ (AC.voteView A Φ (s : Int) ⊤).votes ↔ y ∈ A.pool s :=
    fun y => AC.mem_voteViewList_fst.trans (and_iff_left_of_imp (voteStamp_lt hp))
  have ms : ∀ y, y ∈ (AC.voteView A Φ (s : Int) ⊤).support ↔ _ :=
    fun y => AC.mem_voteViewList_snd
  have hslot : ∀ y ∈ A.pool s, y.slot = s := fun y hy => by
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hy
    exact (hp.1 s p hp').1
  refine ⟨⟨all, {y | (⟨rho.ownKey y.1, s, y.2.root⟩ : AC.Vote (Fintype.card V)) ∈
    (AC.voteView A Φ (s : Int) ⊤).support}, 0⟩, ⟨fun x X => (hall x X).trans (mv _).symm,
      fun _ _ => Iff.rfl, fun y hy => hslot y ((mv y).1 hy),
        fun y hy => hslot y ((ms y).1 hy).1.1⟩, fun y hy => (mv y).2 ((ms y).1 hy).1.1, ?_⟩
  refine lt_of_lt_of_le hm (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard ?_ (Set.toFinite _)))
  rintro x ⟨⟨X, hX, hCX⟩, h1⟩
  refine ⟨⟨X, (ms _).2 ?_, hCX⟩, h1⟩
  obtain ⟨h2, H, hH, e, hle⟩ := hsupp _ hX
  have h2 := (hall x X).1 h2
  have h3 := voteStamp_lt hp h2
  exact ⟨⟨h2, h3⟩, (AC.resolutionTime_lt_iff hs.ok).2 ⟨⟨H, hH, e, hle⟩, h3,
    (congrArg A.blockStamp e) ▸ hst H hH⟩⟩

/-- **A block that a node has is not of a later slot.** -/
theorem slot_le_of_has (hc : Faithful S rho on) (hV : (text S rho hn).Valid (counts S rho hn))
    {c Y η : Time} {v : V}
    {t : Nat} {b : Name S rho hn} (hb : b ∈ ((run S rho hn c Y η on).state v t).known.chains) :
    4 * (text S rho hn).slot b ≤ t := by
  obtain ⟨ht, rfl | ⟨t', e, hstep⟩⟩ :=
    (TodayCalls.fine (r := run S rho hn c Y η on) v t).1.came b hb
  · rw [hV.genesis.2]
    exact Nat.zero_le _
  obtain ⟨B, q, hB, hBb, hq⟩ := block_accepted hstep
  obtain rfl : (⟨B.root⟩ : Name S rho hn) = b := Name.ext hBb
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hh := (call_up S rho hn hv ⟨_, hB⟩).1
  have hBh : B ∈ held S rho hn := by
    unfold held
    rw [← blocks_eq S rho hn hv]
    exact ⟨v, _, simTraceAt_time_nonneg S rho hn hc.valid q, hh,
      (accepted_tree S rho hn hv hh hB le_rfl).2⟩
  rw [(proposal_eq hc hBh).1]
  have h := time_lt (((start_le hc hB).trans hq).trans_lt (time_lt_succ (t' + 1)))
  omega

/-- **Today's head extends a block with more than half of the votes** of the slot whose votes give
it, in every state between two calls. The clock `τ` of the node is in the step. Of the locks it only
matters that no live one is against the block (`locks_fit`). -/
theorem head_backed (hc : Faithful S rho on) (hV : (text S rho hn).Valid (counts S rho hn))
    {c Y η : Time} {v : V}
    {τ : Time} {t k i j : Nat} {C : Name S rho hn} (h1 : time E t ≤ τ) (h2 : τ < time E (t + 1))
    (hR : ReadAt (S := S) (rho := rho) (hn := hn) c Y η v t k i on)
    (hj : 4 * j + 2 ≤ t ∧ t ≤ 4 * j + 5)
    (hin : C ∈ ((run S rho hn c Y η on).within v t i).known.chains)
    (hr : ((run S rho hn c Y η on).within v t i).known.root ≤ C)
    (hm : TodayCalls.Backs (run S rho hn c Y η on) v t i j C)
    (hf : TodayCalls.Fits (run S rho hn c Y η on) v t i C) :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k
    C ≤ headOf S rho hn n.ac n.fg.toFrame τ := by
  obtain ⟨t1, t2⟩ := hj
  obtain rfl : j = slotAt t := by unfold slotAt; omega
  have h0 := (time_nonneg (E := E) t).trans h1
  have hw : Within E (t + 1) τ := ⟨time_step (E := E) t ▸ h1, h2⟩
  have hsl := hw.slot (S := S) (hn := hn) h0
  rw [Nat.add_sub_cancel] at hsl
  have hs := hR.sees hc
  have hag := hR.agree
  -- all calls came before the end of the step
  have hlt : ∀ j < k, (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
      (simTraceAt S rho hn).time j ≤ time E (t + 1) - 1 := fun j hj hcj =>
    Int.le_sub_one_of_lt (hR.early j hj hcj)
  have hw' : Within E (t + 1) (time E (t + 1) - 1) :=
    ⟨by rw [time_step]; exact Int.le_sub_one_of_lt (time_lt_succ t),
      Int.sub_one_lt_of_le le_rfl⟩
  have hpool := SameVotes.pool (T := t + 1) hag.seen.votes (pools hc k hlt) hw'
  have hstamp := stamps hc k (y := rho.ownKey v) hlt
  have hl := locks_fit hc hR hf
  have hF : ∀ l ∈ ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.locks,
      AC.Lock.LiveAt (par E S hn) l τ → ∀ B ∈ ((simTraceAt S rho hn).state (rho.ownKey v)
        k).fg.toFrame.tree, B.root = l.block → OneChain C ⟨B.root⟩ :=
    fun l h3 hlive B hB e => hl l h3 (hsl.symm.trans_le hlive) B hB e
  have hhd : AC.acHead (par E S hn) ((simTraceAt S rho hn).state (rho.ownKey v) k).ac
      ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame τ ∈ _ :=
    AC.getHead_mem hs.ok (fun _ h => h.1) _ _ _ _
  have hfit := hf.limits hin
  obtain ⟨B, hB, e⟩ := (hs.chains C).1 ⟨hin, hr⟩
  obtain rfl : (⟨B.root⟩ : Name S rho hn) = C := Name.ext e
  refine (hs.le B hB _ hhd).2 ?_
  unfold AC.acHead
  rw [latest_eq h1 h2 (by omega)]
  dsimp only
  obtain ⟨L, hL, hsub, hmL⟩ := by
    refine latest_majority hs (pools hc k hlt)
      (fun B hB => ((hstamp B hB).resolve_right fun ⟨j, e, hj⟩ =>
        hR.apart ⟨j, B, e, hj⟩).1.trans_lt
        (WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _))) (s := slotAt t) (fun x X => ?_) ?_ hm
    · refine Iff.trans ⟨fun ⟨a, ha⟩ => ⟨a, ?_, ha⟩, fun ⟨a, _, ha⟩ => ⟨a, ha⟩⟩ (hpool _ x X)
      exact (((TodayCalls.fine (r := run S rho hn c Y η on) v t).2 i).votes _ _ ha).1
    · rintro ⟨x, X⟩ ⟨⟨a, ha, -⟩, h4, h5⟩
      have h6 := ((TodayCalls.later_state (r := run S rho hn c Y η on) v t1).1.trans t1
        (TodayCalls.later_within (r := run S rho hn c Y η on) v t (Nat.zero_le i)).1).grows.1 h4
      obtain ⟨H', hH, e⟩ := (hs.chains X).1 ⟨h6, h5⟩
      obtain rfl : (⟨H'.root⟩ : Name S rho hn) = X := Name.ext e
      have := slot_le_of_has hc hV h4
      rw [(proposal_eq hc (hs.held hH)).1] at this
      exact ⟨⟨a, ha⟩, H', hH, rfl, by omega⟩
  exact head_extends hs hL (resolved_voteView _ _ _ _) hsub hB hmL hfit hF

/-- **Today's head extends a block that fits and has a live fast lock**: the walk starts at the
highest live lock. -/
theorem head_locked (hc : Faithful S rho on) {c Y η : Time} {v : V} {τ : Time} {t k i : Nat}
    {L : Chain.Lock (Name S rho hn)} (h1 : time E t ≤ τ) (h2 : τ < time E (t + 1))
    (hR : ReadAt (S := S) (rho := rho) (hn := hn) c Y η v t k i on)
    (hr : ((run S rho hn c Y η on).within v t i).known.root ≤ L.block)
    (hL : L ∈ (protocol S rho hn c Y η on).keeper.holds
      ((run S rho hn c Y η on).within v t i).locks (t / 4)) (hk : L.kind = "fast")
    (hf : TodayCalls.Fits (run S rho hn c Y η on) v t i L.block) :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k
    L.block ≤ headOf S rho hn n.ac n.fg.toFrame τ := by
  intro n
  have h0 := (time_nonneg (E := E) t).trans h1
  have hw : Within E (t + 1) τ := ⟨time_step (E := E) t ▸ h1, h2⟩
  have hsl := hw.slot (S := S) (hn := hn) h0
  rw [Nat.add_sub_cancel] at hsl
  have hs := hR.sees hc
  have hF := hs.ok.rooted.1
  obtain ⟨j, hj, hl⟩ := hL
  have hin := (hR.agree.locks.passed j L hj).2
  have hlock := (hR.agree.locks.fast j L hr (by rwa [Nat.add_sub_cancel]) hk).1 hj
  obtain ⟨B, hB, e⟩ := (hs.chains _).1 ⟨hin, hr⟩
  have hhd : AC.acHead (par E S hn) n.ac n.fg.toFrame τ ∈ n.fg.toFrame.tree :=
    AC.getHead_mem hs.ok (fun _ h => h.1) _ _ _ _
  rw [← (Name.ext e : (⟨B.root⟩ : Name S rho hn) = L.block)]
  refine (hs.le B hB _ hhd).2 ?_
  -- the block is one to which today's node goes back from its live locks
  have hv : B ∈ n.fg.toFrame.viableTree n.fg.toFrame.tree ∨ n.fg.toFrame.Anc B n.fg.toFrame.F := by
    refine (hf.limits hin).imp (fun h => ?_) fun h => ?_
    · obtain ⟨B', hB', e'⟩ := ((limits_same hs).cross _).1 h
      exact hs.ok.coherent.1 hB'.1 hB (e'.trans e.symm) ▸ hB'
    · refine (hs.le B hB _ hF).1 ?_
      rw [(Name.ext e : (⟨B.root⟩ : Name S rho hn) = L.block)]
      exact h.trans_eq hs.root
  have hself : n.fg.toFrame.viableAncestor B = B := by
    have M := movesTo_viable hs
    have h1 := M.highest B hB B hB .refl hv.symm
    have h2 := (M.back B hB).1
    have hB' := AC.mem_of_anc h2 hB
    exact hs.ok.coherent.1 hB' hB (congrArg Name.root (le_antisymm ((hs.le _ hB' B hB).2 h2)
      ((hs.le B hB _ hB').2 h1)))
  have hlive : B ∈ AC.liveLockBlocks (par E S hn) n.ac.locks n.fg.toFrame τ :=
    ⟨hB, _, ⟨_, hlock, B, hB, e, hsl.trans_le hl, rfl⟩, by rw [hself]⟩
  refine AC.anc_getHead_of_compat hs.ok (.inl hlive) (fun X hX => ?_) (fun _ h => h.1) _ _ .refl
  -- no other live lock is against it
  obtain ⟨hXt, _, ⟨l, hl', B', hB', e₁, hlive', rfl⟩, e₂⟩ := hX
  have hBX := ((movesTo_viable hs).back B' hB').1
  obtain rfl := hs.ok.coherent.1 hXt (AC.mem_of_anc hBX hB') e₂.symm
  have h3 := locks_fit hc hR hf l hl' (hsl.symm.trans_le hlive') B' hB' e₁
  rw [← (Name.ext e : (⟨B.root⟩ : Name S rho hn) = L.block)] at h3
  have hBX := (hs.le _ hXt B' hB').2 hBX
  refine (hs.oneChain hXt hB).1 (h3.elim (fun h => ?_) fun h => .inl (hBX.trans h))
  exact hs.total _ ((hs.chains _).2 ⟨B', hB', rfl⟩).1 _ hBX _ h

/-- **Today's head has what the claims about nodes ask of a head** (`TodayCalls.Leads`). -/
theorem head_leads (hc : Faithful S rho on) (hV : (text S rho hn).Valid (counts S rho hn))
    {c Y η : Time} {v : V}
    {τ : Time} {t k i j : Nat} (h1 : time E t ≤ τ) (h2 : τ < time E (t + 1))
    (hR : ReadAt (S := S) (rho := rho) (hn := hn) c Y η v t k i on)
    (hj : 4 * j + 2 ≤ t ∧ t ≤ 4 * j + 5) :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k
    TodayCalls.Leads (run S rho hn c Y η on) v t i j (headOf S rho hn n.ac n.fg.toFrame τ) := by
  have hr := root_le_head (hR.sees hc) ((simTraceAt S rho hn).state (rho.ownKey v) k).ac τ
  refine ⟨hr, fun C hC hf h => hf.root.elim (·.trans hr) fun h3 => ?_⟩
  rcases h with h | ⟨L, hL, hk, rfl⟩
  · exact head_backed hc hV h1 h2 hR hj hC h3 h hf
  · exact head_locked hc h1 h2 hR h3 hL hk hf

/-- **Today's head extends what everybody voted for** in this slot, if it fits the node. -/
theorem head_has (hc : Faithful S rho) (hV : (text S rho hn).Valid (counts S rho hn))
    {c Y η : Time} {v : V}
    (hfol : (run S rho hn c Y η).Follows) {τ : Time} {t k i j : Nat} {C : Name S rho hn}
    (h1 : time E t ≤ τ) (h2 : τ < time E (t + 1))
    (hR : ReadAt (S := S) (rho := rho) (hn := hn) c Y η v t k i)
    (R : TodayCalls.Reader (run S rho hn c Y η) v t i j)
    (hon : (run S rho hn c Y η).outcome.onTime j)
    (hC : (run S rho hn c Y η).outcome.AllVoteFor j C)
    (hf : TodayCalls.Fits (run S rho hn c Y η) v t i C) :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k
    C ≤ headOf S rho hn n.ac n.fg.toFrame τ := by
  rcases hf.root with hr | hr
  · exact hr.trans (root_le_head (hR.sees hc) _ _)
  obtain ⟨hin, hm⟩ := R.majority hfol hon hC hr
  exact head_backed hc hV h1 h2 hR R.slot hin hr hm hf

end Consensus.Layers.Slots.TodayRun
end
