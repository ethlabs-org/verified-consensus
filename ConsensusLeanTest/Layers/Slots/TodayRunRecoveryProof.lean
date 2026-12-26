module
public import ConsensusLeanTest.Layers.Slots.TodayRunRecovery
import ConsensusLeanTest.Layers.Check.TodayCallsStep
import ConsensusLeanTest.Layers.Combined.TodayCallsRecoveryProof
import ConsensusLeanTest.Layers.Slots.MapProof
import ConsensusLeanTest.Layers.Slots.TodayRenewalProof
import ConsensusLeanTest.Layers.Slots.TodayRunCalls
import ConsensusLeanTest.Layers.Slots.TodayRunEngine
import ConsensusLeanTest.Layers.Slots.TodayRunGood
public import ConsensusLeanTest.Layers.Slots.TodayRunSteps
import ConsensusLeanTest.Layers.Slots.TodayVoting
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A healthy run of today's engine recovers: the proof

* **The slots are good** (`healthyGood`), by `World.HealthyGood` and `goodRead`.
* **Few offend** (`fewOffend`). What offends in the text is slashable today, and two votes that an
  honest validator signed never are.
* **The run of nodes is renewed** (`renews`). `todayRenews` gives a lock of the engine's node at
  some cut. The node here holds a lock on the same block or above in the same step, or at the end of
  the one before (`lock_here`). `Agree` holds at each cut but one, that between a block that the
  node accepts and the call for it. The locks there are still those before the block. If the cut is
  at the time of a tick and before it, the proof needs that the node does not restart then, and in a
  healthy run nobody honest does. What a node has, also a faulty one, it got while it was honest
  (`old_blocks`).

`TodayCalls.recovers` does the rest (`engineRecovers`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ## The slots are good -/

omit [DecidableEq V] in
/-- No committee is empty. -/
theorem committee_pos : 0 < (params (E := E) S hn).committeeSize := by
  have h0 : 0 < (pubOf E).n := hn
  change 0 < S.vote.committeeSize (pubOf E)
  unfold VoteBinding.committeeSize
  cases h : S.vote.participationKind with
  | none => exact h0
  | some k =>
    have := S.vote.committeeSize_pos (pubOf E) k h0
    cases h' : S.vote.kindSel (pubOf E) k <;> rw [h'] at this <;> dsimp only at this ⊢ <;>
      rw [h']
    · exact Finset.card_pos.2 this
    · exact lt_min this h0

omit [DecidableEq V] in
/-- The committee of today's regimes is the one that the world watches. -/
theorem watched_eq : committee (shapeLeaders S) rho = Today.watched S rho := by
  funext t
  unfold committee Today.watched
  rw [show (shapeLeaders S).committee (pubOf E) t = S.vote.participationKind.map fun k =>
    ShapeRole.duty (t / (4 * E.ΔAC)).toNat k from shapeLeaders_observes S _ _]
  cases S.vote.participationKind <;> rfl

/-- **The slots of a healthy run are good.** -/
theorem healthyGood : HealthyGood S rho hn on := by
  intro _ A X gst W s₀ hc hW h s hs hz
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hΔ := E.ΔAC_pos
  have hcat : 6 * E.ΔAC ≤ delays rho (goldilocksAdvert A).params.catchUp := by
    change 6 * E.ΔAC ≤ ((19 : Nat) : Time) * E.ΔAC
    push_cast
    linarith
  refine (goodReadWith _ W 0 hc s hz).2.2 (World.healthyGood (w := today S rho _ W 0)
    (goldilocksAdvert A).params.β (goldilocksAdvert A).params.βK gst
    (le_refl ((1 : ℚ) / 2)) le_rfl (by
      change 0 ≤ W
      linarith) (by change 0 ≤ delays rho _; linarith)
    (todaySends V E S rho _ W 0 hc.valid hc.signed hc.digests (by linarith) hcat)
    (todayUnforged V E S rho _ W 0 hc.valid hc.signed hc.digests)
    (todayVoting V E S rho _ W 0 hc.valid hc.signed hc.digests) h.healthy.1 h.healthy.2.1 ?_ s ?_ hz
      ?_)
  · have := h.healthy.2.2.2
    rw [watched_eq] at this
    exact this
  · exact h.ready.trans (time_le (E := E) (by omega : 4 * s₀ ≤ 4 * s + 0))
  · refine Finset.card_pos.1 ?_
    rw [← committee_size (hn := hn) _ _ _ hc s]
    exact committee_pos

/-! ## Few offend -/

/-- **An honest validator does not offend.** -/
private theorem offends_faulty [Ordered S rho hn] (hc : Clean S rho on) {v : V}
    (h : (text S rho hn).record.Offends v) : v ∈ rho.faultyAt rho.horizon := by
  by_contra hh
  obtain ⟨b, b', e, T, T', hne, ⟨x, ⟨-, B, -, ⟨hB, -⟩, hx⟩, p, hp, h1⟩,
    ⟨x', ⟨-, B', -, ⟨hB', -⟩, hx'⟩, h2⟩⟩ := h
  obtain ⟨y, i, t, h0, hle, hy, hB⟩ := hB
  obtain ⟨y', i', t', h0', hle', hy', hB'⟩ := hB'
  cases h1
  injection h2 with h2 h3
  injection h3 with h3 h4
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  refine Goldilocks.Growing.LocalRun.held_atts_safe_at hrun.toLocalRun h0 hle hy h0' hle' hy'
    ((le_max_left t t').trans (le_max_left _ rho.horizon))
    ((le_max_right t t').trans (le_max_left _ rho.horizon)) x x' ⟨B, hB, hx⟩ ⟨B', hB', hx'⟩ ?_
    ⟨rho.key.injective h2, .inl ⟨p, by rw [hp]; exact List.mem_singleton_self _, h3.symm, ?_⟩⟩
  · rw [mem_honestKeysAt_iff, min_eq_right (le_max_right _ _)]
    exact hh
  · rintro e
    exact hne (h4 ▸ e ▸ rfl)

/-- **Few validators offend in a healthy run.** -/
theorem fewOffend : FewOffend S rho hn on := by
  intro _ A gst W hc h
  have hf : 3 * (rho.faultyAt rho.horizon).card < Fintype.card V := by
    have h1 : ((rho.faultyAt rho.horizon).card : ℚ) < 1 / 3 * (Fintype.card V : ℚ) := h.2.1.1
    have h2 : 3 * ((rho.faultyAt rho.horizon).card : ℚ) < Fintype.card V := by linarith
    exact_mod_cast h2
  rw [Nat.card_eq_fintype_card]
  constructor
  · refine lt_of_le_of_lt (Nat.mul_le_mul_left 3 ?_) hf
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard fun v hv => offends_faulty hc hv
  · have e : (healthyRun S rho hn A W on).honestᶜ = ↑(rho.faultyAt rho.horizon) :=
      Set.ext fun v => not_not
    rw [e, Set.ncard_coe_finset]
    omega

/-! ## Heights -/

section Heights

variable [Ordered S rho hn] {c W η : Time}

omit [Ordered S rho hn] in
/-- The height of a block that a node has is the one that the node reads. -/
private theorem height_eq (hc : Clean S rho on) {y : Fin (Fintype.card V)} {i : Nat} {t : Time}
    (h0 : 0 ≤ t) (hle : ∀ k < i, (simTraceAt S rho hn).time k ≤ t)
    (hy : y ∈ honestKeysAt S rho t) {A : Blk (params (E := E) S hn)}
    (hA : A ∈ ((simTraceAt S rho hn).state y i).fg.tree) :
    (text S rho hn).record.height ⟨A.root⟩ = Today.height (simTraceAt S rho hn) y i A :=
  congrArg FG.ChainState.h (chain_eq hc h0 hle hy hA)

variable {H s₀ : Nat} (hold : ∀ y i t, 0 ≤ t → y ∈ honestKeysAt S rho t →
  (∀ j < i, (simTraceAt S rho hn).time j ≤ t) → (params (E := E) S hn).slot t ≤ s₀ →
    ∀ D ∈ ((simTraceAt S rho hn).state y i).fg.tree,
      Today.height (simTraceAt S rho hn) y i D ≤ H)
include hold

/-- Genesis is not above height `H`. -/
private theorem height_bot (hc : Clean S rho on) {y : Fin (Fintype.card V)} {t : Time} (h0 : 0 ≤ t)
    (hy : y ∈ honestKeysAt S rho t) : (text S rho hn).record.height ⊥ ≤ H := by
  have hy := (simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩).antitone h0 hy
  have hB := (tree_zero S rho hn y _).2 rfl
  have h := hold y 0 0 le_rfl hy (fun _ h => absurd h (Nat.not_lt_zero _)) (by
    rw [show (0 : Time) = time E 0 by unfold time; simp, slot_time S hn]
    exact Nat.zero_le _) _ hB
  rwa [← height_eq hc le_rfl (fun _ h => absurd h (Nat.not_lt_zero _)) hy hB] at h

/-- **No node has a block above height `H` until slot `s₀` is over**, also a faulty one: it got all
that it has while it was honest. -/
private theorem old_blocks (hc : Clean S rho on) {y : Fin (Fintype.card V)} {t : Time} (h0 : 0 ≤ t)
    (hy : y ∈ honestKeysAt S rho t) (v : V) :
    ∀ b ∈ ((run S rho hn c W η on).state v (4 * s₀ + 2)).known.chains,
      (text S rho hn).record.height b ≤ H := by
  intro b hb
  have hf := (TodayCalls.fine (r := run S rho hn c W η on) v (4 * s₀ + 2)).1.came b hb
  rcases hf with ⟨hτ, rfl | ⟨τ, e, h⟩⟩
  · exact height_bot hold hc h0 hy
  obtain ⟨B, k, hB, hb, hk⟩ := block_accepted h
  obtain rfl : (⟨B.root⟩ : Name S rho hn) = b := Name.ext hb
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hk0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hh := (call_up S rho hn hv ⟨_, hB⟩).1
  have hle : ∀ j < k + 1, (simTraceAt S rho hn).time j ≤ (simTraceAt S rho hn).time k :=
    fun j hj => simTraceAt_time_mono S rho hn hc.valid (Nat.lt_succ_iff.1 hj)
  have hBt := (accepted_tree S rho hn hv hh hB le_rfl).1
  rw [height_eq hc hk0 hle (mem_honest S rho hh) hBt]
  refine hold _ _ _ hk0 (mem_honest S rho hh) hle ?_ _ hBt
  have := ProtocolBlocks.slot_mono (params (E := E) S hn) hk0 hk
  rw [slot_time S hn] at this
  omega

end Heights

/-! ## A lock of the engine's node is one of the node here -/

section Lock

variable [Ordered S rho hn] {c W η : Time} {v : V} {t i : Nat} {l : AC.Lock}

/-- If the two nodes agree, a lock that matters has one here on the same block or above. -/
theorem lock_of {n : NodeState (goldilocksNode (params (E := E) S hn))} {T : Nat}
    {m : TodayCalls.State (protocol S rho hn c W η on)} (h : Agree c W η n T m)
    (hl : l ∈ n.ac.locks) (he : (T - 1) / 4 ≤ l.expiry) (hne : (⟨l.block⟩ : Name S rho hn) ≠ ⊥)
    (hF : (⟨n.fg.F.root⟩ : Name S rho hn) ≤ ⟨l.block⟩) :
    ∃ j L, (j, L) ∈ Node.LockState.locks m.locks ∧ L.last = l.expiry ∧
      (⟨l.block⟩ : Name S rho hn) ≤ L.block := by
  have hr : m.known.root ≤ ⟨l.block⟩ := h.known.root ▸ hF
  obtain ⟨b, j, f, x⟩ := l
  cases f with
  | true =>
    exact ⟨j, ⟨"fast", ⟨b⟩, x⟩, (h.locks.fast j ⟨"fast", ⟨b⟩, x⟩ hr he rfl).2 hl, rfl, le_rfl⟩
  | false =>
    obtain ⟨L, h1, -, h2, h3⟩ := (h.locks.slow j x ⟨b⟩ hne hr he).2 ⟨⟨b⟩, le_rfl, hl⟩
    exact ⟨j, L, h1, h2, h3⟩

omit [Ordered S rho hn] in
/-- The calls before a cut come first. -/
theorem upToCut_prefix {T a b : Nat} (hab : a ≤ b) :
    ∃ l, upToCut S rho hn v T b = upToCut S rho hn v T a ++ l := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨[], (List.append_nil _).symm⟩
  | succ b _ ih =>
    obtain ⟨l, hl⟩ := ih
    by_cases h : InStep S rho hn v T b
    · exact ⟨l ++ took S rho hn b, by rw [upToCut_in h, hl, List.append_assoc]⟩
    · exact ⟨l, by rw [upToCut_out h, hl]⟩

/-- The calls of a step before a cut are the first calls of the step. -/
theorem step_prefix (hc : Clean S rho on) :
    ∃ l, (run S rho hn c W η on).step v t = upToCut S rho hn v (t + 1) i ++ l := by
  obtain ⟨l, hl⟩ := upToCut_prefix (S := S) (rho := rho) (hn := hn) (v := v) (T := t + 1)
    (le_max_left i (cutMap S rho hn rho.events.length))
  have hstep := step_eq (c := c) (W := W) (η := η) (T := t) (v := v) hc
    (b := max i (cutMap S rho hn rho.events.length)) fun j h1 ⟨l, hl⟩ =>
      absurd (lt_cuts S rho hn (by rw [hl.2]; exact nofun))
        (not_lt.2 ((le_max_right _ _).trans h1))
  exact ⟨l, hstep.trans hl⟩

/-- The state here at a cut within a step is one between two calls. -/
theorem fold_within (hc : Clean S rho on) :
    (upToCut S rho hn v (t + 1) i).foldl (TodayCalls.State.take (t + 1))
        ((run S rho hn c W η on).state v t) =
      (run S rho hn c W η on).within v t (upToCut S rho hn v (t + 1) i).length := by
  obtain ⟨l, hl⟩ := step_prefix (c := c) (W := W) (η := η) (v := v) (t := t) (i := i) hc
  unfold TodayCalls.Run.within
  rw [hl, List.take_left]

/-- **A lock that the engine's node has stored at some cut** is one that the node here holds in the
same step or the one before, on the same block or above. -/
private theorem lock_here (hc : Clean S rho on)
    (h1 : time E t ≤ (simTraceAt S rho hn).time i)
    (h2 : (simTraceAt S rho hn).time i < time E (t + 1))
    (hr : ∀ k, (simTraceAt S rho hn).RestartAt (rho.ownKey v) k →
      (simTraceAt S rho hn).time k ≠ time E t)
    (hl : l ∈ ((simTraceAt S rho hn).state (rho.ownKey v) i).ac.locks) (he : t / 4 ≤ l.expiry)
    (hne : (⟨l.block⟩ : Name S rho hn) ≠ ⊥)
    (hF : (⟨((simTraceAt S rho hn).state (rho.ownKey v) i).fg.F.root⟩ : Name S rho hn) ≤ ⟨l.block⟩)
    (hb : ¬ Between S rho hn (rho.ownKey v) i) :
    ∃ t' ≤ t, ∃ j, ∃ L ∈ (protocol S rho hn c W η on).keeper.holds
      ((run S rho hn c W η on).within v t' j).locks (t' / 4),
        (⟨l.block⟩ : Name S rho hn) ≤ L.block := by
  have mono {j k : Nat} (h : j ≤ k) := simTraceAt_time_mono S rho hn hc.valid h
  have hpre := agree_pre (c := c) (W := W) (η := η) (v := v) hc (startAgrees S rho hn)
    (callsAgree S rho hn) t
  have after : ∀ j, i ≤ j → (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
      ¬ Before S rho hn (rho.ownKey v) t j := by
    rintro j hj - (h | ⟨h, h'⟩)
    · exact absurd (h1.trans (mono hj)) (not_le.2 h)
    · exact hr j h' h
  by_cases hti : ∀ j ℓ, (simTraceAt S rho hn).CallAt (rho.ownKey v) j (.ac ℓ) → ℓ.call = .tick →
      (simTraceAt S rho hn).time j = time E t → j < i
  · have h := agree_within hc (callsAgree S rho hn) hpre
      (fun j hj _ => .inl ((mono hj.le).trans_lt h2)) after hti hb
    rw [fold_within hc] at h
    obtain ⟨j, L, h3, h4, h5⟩ := lock_of h hl he hne hF
    exact ⟨t, le_rfl, _, L, ⟨j, h3, h4 ▸ he⟩, h5⟩
  · push Not at hti
    obtain ⟨j₀, ℓ, hℓ, ht, h3, h4⟩ := hti
    have h := hpre i (fun j hj hci => (before_of_lt_tick hc hℓ ht h3 hci).2 (hj.trans_le h4)) after
    obtain ⟨j, L, h5, h6, h7⟩ := lock_of h hl (by omega) hne hF
    cases t with
    | zero => exact ⟨0, le_rfl, 0, L, ⟨j, h5, h6 ▸ he⟩, h7⟩
    | succ t =>
      refine ⟨t, t.le_succ, ((run S rho hn c W η on).step v t).length, L, ⟨j, ?_, by omega⟩, h7⟩
      unfold TodayCalls.Run.within
      rw [List.take_length]
      exact h5

end Lock

/-! ## The renewal -/

omit [Fintype V] [DecidableEq V] in
private theorem time_add (m n : Nat) : time E (m + n) = time E m + (n : Time) * E.ΔAC := by
  unfold time
  push_cast
  ring

/-- **Slots up to the bound of `TodayRenews`, and `X` more, are over by the heal point.** -/
theorem by_heal {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst : Time}
    {s₀ n : Nat} (h : LedRun S rho A X gst s₀)
    (hle : n ≤ 32 * S.k + 44 * (X.1 : Nat) + 24 * S.δt + 5 * A.signGap + 68) :
    time E (4 * s₀ + n) ≤ healFrom (goldilocksAdvert A) rho .available X gst := by
  have hk := S.two_le_k
  have hΔ := E.ΔAC_pos
  have h1 : time E (4 * s₀) < max gst 0 + ((19 : Nat) : Time) * E.ΔAC + 1 + 4 * E.ΔAC := h.first
  have h2 : healFrom (goldilocksAdvert A) rho .available X gst = max gst 0 + ((19 + (16 * (2 * S.k +
      (X.1 : Nat)) + 8 * S.k + 28 * S.δt + 28 * (X.1 : Nat) + 56 + 5 * A.signGap) : Nat) : Time) *
        E.ΔAC := rfl
  have h3 : ((23 + n : Nat) : Time) * E.ΔAC ≤ ((19 + (16 * (2 * S.k + (X.1 : Nat)) + 8 * S.k +
      28 * S.δt + 28 * (X.1 : Nat) + 56 + 5 * A.signGap) : Nat) : Time) * E.ΔAC :=
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 (by omega)) hΔ.le
  rw [h2, time_add]
  refine le_trans ?_ (Int.add_le_add_left h3 _)
  push_cast at h1 ⊢
  linarith [Int.lt_add_one_iff.1 (show time E (4 * s₀) < max gst 0 + 23 * E.ΔAC + 1 by linarith)]

/-- The slot in which a lock that is held at time `t` renews the chain. -/
private theorem renewal_slot (on : Bool) {s₀ t N : Nat} (h1 : s₀ < t / 4)
    (h2 : t ≤ 4 * s₀ + (N + 51) + 1) : ∃ a, s₀ ≤ a ∧ t ≤ 4 * a + (if on then 3 else 5) ∧
      4 * a ≤ 4 * s₀ + N + slack on ∧ 4 * a + 6 ≤ 4 * s₀ + N + 58 := by
  cases on with
  | false => exact ⟨(t - 2) / 4, by omega, show t ≤ 4 * ((t - 2) / 4) + 5 by omega,
      show 4 * ((t - 2) / 4) ≤ 4 * s₀ + N + 50 by omega, by omega⟩
  | true => exact ⟨t / 4, by omega, show t ≤ 4 * (t / 4) + 3 by omega,
      show 4 * (t / 4) ≤ 4 * s₀ + N + 52 by omega, by omega⟩

/-- The run is renewed in time, not before slot `s₀`. -/
theorem renews [Ordered S rho hn] {A : ContractAssumptions S}
    {X : (goldilocksAdvert A).Idx} {gst W : Time} {s₀ : Nat} (hc : Clean S rho on)
    (hW : 4 * E.ΔAC ≤ W) (h : LedRun S rho A X gst s₀) :
    ∃ H a, s₀ ≤ a ∧ InTime S rho A X gst s₀ a on ∧
      RenewedIn on (healthyRun S rho hn A W on) s₀ H a := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hΔ : 1 ≤ E.ΔAC := E.ΔAC_pos
  obtain ⟨_, hV, -, -⟩ := engineRuns (S := S) (rho := rho) (hn := hn)
    (delays rho (goldilocksAdvert A).params.catchUp) W 0 hc hW (.inl le_rfl)
  have hstart : time E (4 * s₀) = 4 * E.ΔAC * s₀ := by
    unfold time
    push_cast
    ring
  obtain ⟨H, a, ⟨hold, y, i, hy, rfl, D, ⟨hD, l', ⟨l, hl, B, hB, hBl, hlive, rfl⟩, hlD⟩, hH⟩, -,
      hle⟩ := todayRenews V E S A rho hn X gst s₀ hc.quorum.quorum_eq hv hc.digests h.healthy h.led
    h.reached (hstart ▸ h.ready) (hstart ▸ h.first)
  rw [← hstart, ← time_add] at hle
  obtain ⟨v, rfl⟩ : ∃ v, y = rho.ownKey v := ⟨rho.key y, (rho.key.symm_apply_apply y).symm⟩
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid i
  have hlei : ∀ k < i, (simTraceAt S rho hn).time k ≤ (simTraceAt S rho hn).time i :=
    fun k hk => simTraceAt_time_mono S rho hn hc.valid hk.le
  -- the lock is on a block above height `H`
  obtain ⟨K, hK⟩ := exists_known (hn := hn) hc h0 hlei hy
  have hs := sees hc h0 hlei hy hK
  have hanc := ((movesTo_viable hs).back B hB).1
  have hDB : (⟨D.root⟩ : Name S rho hn) ≤ ⟨B.root⟩ := by
    refine (hs.le D hD B hB).2 ?_
    rwa [hs.ok.coherent.1 hD (AC.mem_of_anc hanc hB) hlD.symm]
  have hHB : H < (text S rho hn).record.height ⟨l.block⟩ := by
    rw [← hBl]
    refine lt_of_lt_of_le ?_ (hV.grows _ _ hDB)
    rwa [height_eq hc h0 hlei hy hD.1]
  have hne : (⟨l.block⟩ : Name S rho hn) ≠ ⊥ := fun e => by
    rw [e] at hHB
    exact absurd (height_bot hold hc h0 hy) (not_le.2 hHB)
  have hF : (⟨((simTraceAt S rho hn).state (rho.ownKey v) i).fg.F.root⟩ : Name S rho hn) ≤
      ⟨l.block⟩ := by
    rw [← hBl]
    exact (hs.le _ hs.ok.rooted.1 B hB).2 (hs.ok.rooted.2 B hB)
  -- its step
  obtain ⟨T, hT⟩ := exists_within (E := E) h0
  have hslot := hT.slot (S := S) (hn := hn) h0
  have hs₀ : s₀ < (params (E := E) S hn).slot ((simTraceAt S rho hn).time i) := by
    by_contra hlt
    exact absurd (hold _ i _ h0 hy hlei (not_lt.1 hlt) D hD.1) (not_le.2 hH)
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  have ht1 : time E t ≤ (simTraceAt S rho hn).time i := time_step (E := E) t ▸ hT.1
  rw [hslot, Nat.add_sub_cancel] at hs₀
  have hexp : t / 4 ≤ l.expiry := by
    have : (params (E := E) S hn).slot ((simTraceAt S rho hn).time i) ≤ l.expiry := hlive
    rwa [hslot, Nat.add_sub_cancel] at this
  have htN : t ≤ 4 * s₀ + (32 * S.k + 40 * (X.1 : Nat) + 24 * S.δt + 5 * A.signGap + 51) + 1 := by
    by_contra hlt
    have h1 := time_le (E := E) (Nat.succ_le_of_lt (not_le.1 hlt))
    rw [Nat.succ_eq_add_one, time_succ, time_succ] at h1
    linarith
  have hhor : time E (t + 5) ≤ rho.horizon := by
    refine le_trans ?_ h.reached
    refine (time_le (E := E) ?_).trans (by_heal h le_rfl)
    omega
  have hh : rho.point.HonestAt v (time E t) := by
    have hy' := (simTraceAt_goldilocksRun S rho hn hv).antitone ht1 hy
    rw [mem_honestKeysAt_iff, min_eq_left ((time_le (by omega)).trans hhor)] at hy'
    rwa [show rho.key (rho.ownKey v) = v from rho.key.apply_symm_apply v] at hy'
  -- who is honest stays awake
  have hawake : ∀ {u t : Time} {v : V}, max gst 0 ≤ t → t ≤ u → u ≤ rho.horizon →
      rho.point.HonestAt v u → rho.point.HonestAt v t ∧ E.awake v t = true :=
    fun h1 h2 h3 hv => ⟨fun hf => hv (rho.point.faultyAt_mono h2 hf),
      h.healthy.2.1.2 _ _ h1 (h2.trans h3) fun hf => hv (rho.point.faultyAt_mono h2 hf)⟩
  have hready : ∀ {n}, 4 * s₀ ≤ n → max gst 0 ≤ time E n := fun hn => by
    have h1 : max gst 0 + ((19 : Nat) : Time) * E.ΔAC + 1 ≤ time E (4 * s₀) := h.ready
    push_cast at h1
    linarith [time_le (E := E) hn]
  have hr : ∀ k, (simTraceAt S rho hn).RestartAt (rho.ownKey v) k →
      (simTraceAt S rho hn).time k ≠ time E t := by
    intro k hk he
    have hup : v ∈ (today S rho (delays rho (goldilocksAdvert A).params.catchUp) W 0).up
        ((t - 1) / 4) (t - 4 * ((t - 1) / 4)) := by
      have e : 4 * ((t - 1) / 4) + (t - 4 * ((t - 1) / 4)) = t := by omega
      have e : (today S rho (delays rho (goldilocksAdvert A).params.catchUp) W 0).time
          ((t - 1) / 4) (t - 4 * ((t - 1) / 4)) = time E t := congrArg (time E) e
      unfold World.up
      rw [e]
      exact ⟨hh, fun u h1 h2 => (hawake ((hready (by omega)).trans h1) h2
        ((time_le (by omega)).trans hhor) hh).2⟩
    have hrun := (upTo_eq _ W 0 hc ((time_le (E := E) (by omega)).trans hhor)).ge hup
    obtain ⟨ℓ, hℓ, -⟩ := id hk
    obtain ⟨x, hx⟩ := callsOf_restart S rho hn hk
    refine hrun.2 t (by omega) (by omega) ((mem_calls S rho hn).2
      ⟨k, lt_cuts S rho hn (by rw [hℓ.2]; exact nofun), ⟨hℓ.1, ?_⟩, by rw [hx]; exact .head _⟩)
    rw [ite_eq_left hk, he]
    exact ⟨by linarith, le_rfl⟩
  -- the node here holds it too
  obtain ⟨t', ht', j, L, hL, hBL⟩ : ∃ t' ≤ t, ∃ j, ∃ L ∈ (protocol S rho hn
      (delays rho (goldilocksAdvert A).params.catchUp) W 0 on).keeper.holds
        ((healthyRun S rho hn A W on).within v t' j).locks (t' / 4),
          (⟨l.block⟩ : Name S rho hn) ≤ L.block := by
    by_cases hb : Between S rho hn (rho.ownKey v) i
    swap
    · exact lock_here hc ht1 hT.2 hr hl hexp hne hF hb
    obtain ⟨j, C, rfl, hj⟩ := hb
    obtain ⟨-, -, -, htj⟩ := accept_next hc hj
    have hnac : ∀ ℓ, ¬ (simTraceAt S rho hn).CallAt (rho.ownKey v) j (.ac ℓ) :=
      fun ℓ hℓ => absurd (hj.2.symm.trans hℓ.2) (by simp)
    rw [htj] at ht1 hT h0 hy hlei
    rw [ac_same hc hnac] at hl
    obtain ⟨K, hK⟩ := exists_known (hn := hn) hc h0
      (fun k hk => simTraceAt_time_mono S rho hn hc.valid hk.le) hy
    refine lock_here hc ht1 hT.2 hr hl hexp hne (le_trans ?_ hF) ?_
    · rw [← hK.root, ← (known_learn hc hj hK).root]
      exact (learn_grows _ _ _).2
    · rintro ⟨k, C', rfl, hk⟩
      obtain ⟨ℓ, hℓ, -⟩ := accept_next hc hk
      exact hnac ℓ hℓ
  obtain ⟨a, a1, a2, a3, a4⟩ := renewal_slot on (N := 32 * S.k + 40 * (X.1 : Nat) + 24 * S.δt +
    5 * A.signGap) hs₀ (by omega)
  have hX := X.1.pos
  have hfin : time E (4 * a + 6) ≤ healFrom (goldilocksAdvert A) rho .available X gst :=
    (time_le (E := E) (by omega)).trans (by_heal h le_rfl)
  have good : ∀ s, s₀ ≤ s → s ≤ a → (outcomeOf on (healthyRun S rho hn A W on)).good s :=
    fun s h1 h2 => healthyGood A X gst W s₀ hc hW h s h1
      ((time_le (by omega)).trans (hfin.trans h.reached))
  -- nobody honest sleeps
  have stayed : ∀ s, ∀ u ∈ (healthyRun S rho hn A W on).upTo s 4, ∀ s', s₀ ≤ s' → s' < s →
      u ∈ (healthyRun S rho hn A W on).upTo s' 5 := by
    intro s u hu s' h1 h2
    obtain ⟨hu, -, hz⟩ := hu.1 (4 * s + 4) (by omega) le_rfl
    refine (upTo_eq _ W 0 hc ((time_le (E := E) (by omega)).trans hz)).ge ?_
    have h5 : time E (4 * s' + 5) ≤ time E (4 * s + 4) := time_le (by omega)
    exact ⟨(hawake (hready (by omega)) h5 hz hu).1, fun t h3 h4 =>
      (hawake ((hready (by omega : 4 * s₀ ≤ 4 * s' + 0)).trans h3) (h4.trans h5) hz hu).2⟩
  have old := old_blocks (c := delays rho (goldilocksAdvert A).params.catchUp) (W := W) (η := 0)
    hold hc h0 hy
  refine ⟨H, a, a1, ⟨by omega, hfin⟩, ?_⟩
  cases on with
  | false =>
    have a2 : t ≤ 4 * a + 5 := a2
    exact ⟨good, fun s _ u hu s' h1 h2 => .inl (stayed s u hu s' h1 h2), old, v, t', by omega, j, L,
      hL, hHB.trans_le (hV.grows _ _ hBL)⟩
  | true =>
    have a2 : t ≤ 4 * a + 3 := a2
    exact ⟨good, fun s _ u hu s' h1 h2 => .inl (stayed s u hu s' h1 h2), old, v, t', by omega, j, L,
      hL, hHB.trans_le (hV.grows _ _ hBL)⟩

/-- **A healthy run of today's engine is renewed in time.** -/
theorem engineRenews : EngineRenews S rho hn on := fun _ _ _ _ _ hc hW h =>
  let ⟨H, a, _, h⟩ := renews hc hW h
  ⟨H, a, h⟩

/-- Without a look-back only committee members vote or count among the others. -/
theorem members_in [Ordered S rho hn] {c W : Time} (s : Nat) :
    (run S rho hn c W 0 on).voters s ∪ (run S rho hn c W 0 on).others s ⊆
      ↑((today S rho c W 0).committee s) := by
  rintro x (hx | hx)
  · exact ((World.mem_voters _).1 hx).1
  · have hx : x ∈ World.others (today S rho c W 0) s := hx
    unfold World.others at hx
    rw [ite_eq_left (show World.back (today S rho c W 0) ≤ 0 from le_rfl)] at hx
    exact (Finset.mem_inter.1 hx).2

/-- **A healthy run of today's engine recovers in time**, in a slot that is not before `s₀`. -/
theorem recovers_from {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst W : Time}
    {s₀ : Nat} (hc : Clean S rho) (hW : 4 * E.ΔAC ≤ W) (h : LedRun S rho A X gst s₀) :
    ∃ _ : Ordered S rho hn, let r := healthyRun S rho hn A W
      ∃ a ≥ s₀, InTime S rho A X gst s₀ a ∧ r.Recovered a ∧
        ∀ s ≥ a, time E (4 * s + 2) ≤ rho.horizon → r.outcome.good s := by
  obtain ⟨o, hv, hf, -⟩ := engineRuns (S := S) (rho := rho) (hn := hn) _ W 0 hc hW (.inl le_rfl)
  obtain ⟨H, a, hs, ha, hren⟩ := renews (hn := hn) hc hW h
  obtain ⟨h1, h2⟩ := fewOffend A gst W hc h.healthy
  exact ⟨o, a, hs, ha, TodayCalls.recovers _ _ _ s₀ H a (params (E := E) S hn).two_le_k
    (params (E := E) S hn).two_le_c hv hf h2 members_in h1 hren,
      fun s hs' hz => healthyGood A X gst W s₀ hc hW h s (hs.trans hs') hz⟩

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.healthyGood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.healthyGood

/-- info: 'Consensus.Layers.Slots.TodayRun.fewOffend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.fewOffend

/-- info: 'Consensus.Layers.Slots.TodayRun.engineRenews' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineRenews
end
