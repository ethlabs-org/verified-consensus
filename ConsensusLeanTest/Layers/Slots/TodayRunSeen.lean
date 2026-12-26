module
public import ConsensusLeanTest.Layers.Slots.TodayRunKnown
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.Claims
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.StatementsBundle
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Groups
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Trace
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Groups
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # The votes and times of a node, in the engine and here

`SameTimes` says that the nodes have the same votes, that each came in the same step, that each
block came in the same step, and that both last restarted in the same step. It holds at the start
(`times_start`) and survives every call: a block that the engine accepts (`times_block`), the tick
(`times_tick`) and any other call (`times_other`). The three have the form of the clauses of
`CallsAgree`, but need only `SameKnown` and `SameTimes`.

* Both sides drop a third vote of a validator, since they have the same two before (`twice`).
* A vote that a node casts at a tick has the time of the tick. So it belongs to the next step, and
  comes to the node here as the first call of that step.
* A restart of today's node gives a new time to all blocks at or above its root and no time to the
  others. A node here keeps its times. Both come before any later step (`stamps`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Goldilocks.AC

/-! ## Today's handlers, for votes and times -/

section Handlers

variable {sp : ACParams} {FGP : Type}

/-- The votes that a call offers to the pools: the one that comes in, and those that it casts. -/
@[expose] def votesOf (c : (goldilocksNode sp).Call) (l : List (goldilocksNode sp).Em) :
    List (Vote sp.n) :=
  (match c with | .message x => [x] | _ => []) ++ l.map (·.msg)

private theorem admit_congr {A A' : ACState sp.n} (h : A.entries = A'.entries) (t : Time)
    (v : Vote sp.n) : (admitVote sp A t v).entries = (admitVote sp A' t v).entries := by
  unfold admitVote ACState.pool ACState.append
  rw [h]
  split_ifs <;> first | exact h | rfl

private theorem tryVote_votes (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (tryVote sp self A Φ t).1.entries =
      (((tryVote sp self A Φ t).2.map (·.msg)).foldl (admitVote sp · t ·) A).entries := by
  refine tryVote_ind (P := fun r => r.1.entries =
    ((r.2.map (·.msg)).foldl (admitVote sp · t ·) A).entries) rfl
    (fun L _ _ _ => votePoint_entries ..) fun L _ _ _ => ?_
  rw [optimisticConfirmation_state]
  exact admit_congr (votePoint_entries ..) t _

private theorem foldl_congr (t : Time) (l : List (Vote sp.n)) :
    ∀ {A A' : ACState sp.n}, A.entries = A'.entries →
      (l.foldl (admitVote sp · t ·) A).entries = (l.foldl (admitVote sp · t ·) A').entries := by
  induction l with
  | nil => exact fun h => h
  | cons v l ih => exact fun h => ih (admit_congr h t v)

/-- **What a call does to votes and times**, if it is not a restart. -/
theorem step_votes (self : Fin sp.n) (A : ACState sp.n) (Φ : (goldilocksNode sp).Frm)
    (t : Time) (c : (goldilocksNode sp).Call) (hc : c ≠ .restart) :
    let r := (goldilocksNode sp).step self A Φ t c
    r.1.entries = ((votesOf c r.2).foldl (admitVote sp · t ·) A).entries ∧
      r.1.restartTime = A.restartTime ∧
      (∀ B, c = .block B → r.1.blockStamp = Function.update A.blockStamp B.root (ETime.of t)) ∧
      ((∀ B, c ≠ .block B) → r.1.blockStamp = A.blockStamp) := by
  cases c with
  | restart => exact absurd rfl hc
  | proposal =>
    change (acProposal sp A Φ t).1.entries = A.entries ∧ (acProposal sp A Φ t).1.restartTime = _ ∧
      _ ∧ (_ → (acProposal sp A Φ t).1.blockStamp = _)
    rw [acProposal_state]
    exact ⟨rfl, rfl, fun _ h => (nomatch h), fun _ => rfl⟩
  | toFG =>
    change (acToFG sp A Φ t).1.entries = A.entries ∧ (acToFG sp A Φ t).1.restartTime = _ ∧
      _ ∧ (_ → (acToFG sp A Φ t).1.blockStamp = _)
    rw [acToFG_state]
    exact ⟨rfl, rfl, fun _ h => (nomatch h), fun _ => rfl⟩
  | message m =>
    change (tryVote sp self (optimisticConfirmation sp (admitVote sp A t m) Φ t) Φ t).1.entries =
      (((tryVote sp self (optimisticConfirmation sp (admitVote sp A t m) Φ t) Φ t).2.map
        (·.msg)).foldl (admitVote sp · t ·) (admitVote sp A t m)).entries ∧ _ ∧ _ ∧ _
    refine ⟨(tryVote_votes ..).trans (foldl_congr t _ ?_), ?_, fun _ h => (nomatch h), fun _ => ?_⟩
    · rw [optimisticConfirmation_state]
    · change (tryVote sp self _ Φ t).1.restartTime = _
      rw [tryVote_state, optimisticConfirmation_state, admitVote_state]
    · change (tryVote sp self _ Φ t).1.blockStamp = _
      rw [tryVote_state, optimisticConfirmation_state, admitVote_state]
  | block B =>
    change (tryVote sp self (optimisticConfirmation sp (blockReceipt sp A t B) Φ t) Φ t).1.entries =
      (((tryVote sp self (optimisticConfirmation sp (blockReceipt sp A t B) Φ t) Φ t).2.map
        (·.msg)).foldl (admitVote sp · t ·) A).entries ∧ _ ∧ _ ∧ _
    refine ⟨(tryVote_votes ..).trans (foldl_congr t _ ?_), ?_, ?_, fun h => absurd rfl (h B)⟩
    · rw [optimisticConfirmation_state]
      rfl
    · change (tryVote sp self _ Φ t).1.restartTime = _
      rw [tryVote_state, optimisticConfirmation_state]
      rfl
    · rintro _ ⟨⟩
      change (tryVote sp self _ Φ t).1.blockStamp = _
      rw [tryVote_state, optimisticConfirmation_state]
      rfl
  | tick =>
    change (acOnTick sp self A Φ t).1.entries =
      (((acOnTick sp self A Φ t).2.map (·.msg)).foldl (admitVote sp · t ·) A).entries ∧
      (acOnTick sp self A Φ t).1.restartTime = _ ∧
      _ ∧ (_ → (acOnTick sp self A Φ t).1.blockStamp = _)
    refine ⟨?_, by rw [acOnTick_state], fun _ h => (nomatch h), fun _ => by rw [acOnTick_state]⟩
    unfold acOnTick
    dsimp only
    split_ifs <;> (try rw [updateConfirmation_state]) <;> first | rfl | exact tryVote_votes ..

/-- What admission adds to the pools. -/
private theorem admit_mem {A : ACState sp.n} {t : Time} {v : Vote sp.n} {s : Nat}
    {p : Vote sp.n × Time} (h : p ∈ (admitVote sp A t v).entries s) :
    p ∈ A.entries s ∨ p = (v, t) ∧ v.slot = s := by
  unfold admitVote at h
  split_ifs at h
  · exact .inl h
  · exact .inl h
  · change p ∈ Function.update A.entries v.slot _ s at h
    rw [Function.update_apply] at h
    split_ifs at h with hs
    · rcases List.mem_append.1 h with h | h
      · exact .inl (hs ▸ h)
      · exact .inr ⟨List.mem_singleton.1 h, hs.symm⟩
    · exact .inl h

/-- The pools have each vote once, in the pool of its slot, and it came at a time up to `t`. -/
@[expose] def Pools (A : ACState sp.n) (t : Time) : Prop :=
  (∀ s, ∀ p ∈ A.entries s, p.1.slot = s ∧ 0 ≤ p.2 ∧ p.2 ≤ t) ∧ ∀ s, (A.pool s).Nodup

theorem Pools.admit {A : ACState sp.n} {t₀ t : Time} (h : Pools A t) (h0 : 0 ≤ t₀) (ht : t₀ ≤ t)
    (v : Vote sp.n) : Pools (admitVote sp A t₀ v) t := by
  refine ⟨fun s p hp => ?_, fun s => ?_⟩
  · rcases admit_mem hp with hp | ⟨rfl, hs⟩
    exacts [h.1 s p hp, ⟨hs, h0, ht⟩]
  · unfold admitVote
    split_ifs with h1 h2
    · exact h.2 s
    · exact h.2 s
    · change ((Function.update A.entries v.slot (A.entries v.slot ++ [(v, t₀)]) s).map _).Nodup
      rw [Function.update_apply]
      split_ifs with hs
      · rw [List.map_append]
        exact (h.2 v.slot).append (List.nodup_singleton v) fun x hx hx' =>
          h1 (.inr (.inr ((show x = v from List.mem_singleton.1 hx') ▸ hx)))
      · exact h.2 s

private theorem Pools.foldl {t₀ t : Time} (h0 : 0 ≤ t₀) (ht : t₀ ≤ t) (l : List (Vote sp.n)) :
    ∀ {A : ACState sp.n}, Pools A t → Pools (l.foldl (admitVote sp · t₀ ·) A) t := by
  induction l with
  | nil => exact fun h => h
  | cons v l ih => exact fun h => ih (h.admit h0 ht v)

private theorem Pools.congr {A A' : ACState sp.n} {t : Time} (h : Pools A t)
    (e : A'.entries = A.entries) : Pools A' t := by
  unfold Pools ACState.pool
  rw [e]
  exact h

end Handlers

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ## Steps -/

theorem etime_lt {s t : Time} : ETime.of s < ETime.of t ↔ s < t := by
  unfold ETime.of
  rw [WithBot.coe_lt_coe, WithTop.coe_lt_coe]

theorem etime_le {s t : Time} : ETime.of s ≤ ETime.of t ↔ s ≤ t := by
  unfold ETime.of
  rw [WithBot.coe_le_coe, WithTop.coe_le_coe]

/-- The time lies in step `T`: after the tick before, and before the tick of `T`. -/
@[expose] def Within (E : Env V) (T : Nat) (t : Time) : Prop :=
  time E T - E.ΔAC ≤ t ∧ t < time E T

omit [Fintype V] [DecidableEq V] in
theorem time_step (T : Nat) : time E (T + 1) - E.ΔAC = time E T := by
  unfold time
  push_cast
  ring

omit [Fintype V] [DecidableEq V] in
theorem time_lt {T T' : Nat} (h : time E T < time E T') : T < T' := by
  have h : (T : Time) < T' := lt_of_mul_lt_mul_right h E.ΔAC_pos.le
  exact_mod_cast h

omit [Fintype V] [DecidableEq V] in
theorem time_le {T T' : Nat} (h : T ≤ T') : time E T ≤ time E T' :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) E.ΔAC_pos.le

omit [Fintype V] [DecidableEq V] in
/-- A time before the tick of `T'` is in a step up to `T'`. -/
theorem Within.le_iff {T T' : Nat} {t : Time} (h : Within E T t) :
    T ≤ T' ↔ t < time E T' := by
  refine ⟨fun hT => h.2.trans_le (time_le hT), fun ht => ?_⟩
  have h1 : time E T < time E (T' + 1) := by
    have := time_step (E := E) T'
    linarith [h.1]
  exact Nat.lt_succ_iff.1 (time_lt h1)

omit [Fintype V] [DecidableEq V] in
theorem Within.unique {T T' : Nat} {t : Time} (h : Within E T t) (h' : Within E T' t) :
    T = T' :=
  le_antisymm (h.le_iff.2 h'.2) (h'.le_iff.2 h.2)

omit [Fintype V] [DecidableEq V] in
theorem exists_within {t : Time} (h0 : 0 ≤ t) : ∃ T, Within E T t := by
  have hd := E.ΔAC_pos
  have h1 := Int.emod_add_mul_ediv t E.ΔAC
  have h2 := Int.emod_nonneg t hd.ne'
  have h3 := Int.emod_lt_of_pos t hd
  have h4 : 0 ≤ t / E.ΔAC := Int.ediv_nonneg h0 hd.le
  refine ⟨(t / E.ΔAC).toNat + 1, ?_, ?_⟩
  · rw [time_step, time, Int.toNat_of_nonneg h4]
    linarith [mul_comm (t / E.ΔAC) E.ΔAC]
  · rw [time]
    push_cast
    rw [Int.toNat_of_nonneg h4]
    linarith [mul_comm (t / E.ΔAC) E.ΔAC]

omit [DecidableEq V] in
/-- The slot of a time in step `T`. -/
theorem Within.slot {T : Nat} {t : Time} (h0 : 0 ≤ t) (h : Within E T t) :
    (params (E := E) S hn).slot t = (T - 1) / 4 := by
  obtain ⟨h1, h2⟩ := slotOfSpec_iff.1 slotOf_spec (params (E := E) S hn).toParams t h0
  change 4 * E.ΔAC * ((params (E := E) S hn).slot t : Time) ≤ t at h1
  change t < 4 * E.ΔAC * (((params (E := E) S hn).slot t + 1 : Nat) : Time) at h2
  generalize (params (E := E) S hn).slot t = s at h1 h2 ⊢
  have e : ∀ s : Nat, 4 * E.ΔAC * (s : Time) = time E (4 * s) := fun s => by
    unfold time
    push_cast
    ring
  rw [e] at h1 h2
  have h3 := time_lt (h1.trans_lt h.2)
  have h4 := h.le_iff.2 h2
  omega

/-! ## Taking votes -/

section Votes

/-- **The same votes, which came in the same steps**: the field `votes` of `SameSeen`. -/
@[expose] def SameVotes (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (e : Nat → List (Vote (Fintype.card V) × Time))
    (votes : Nat → Set ((V × Name S rho hn) × Nat)) : Prop :=
  ∀ s x X T, ((x, X), T) ∈ votes s ↔ ∃ t : Time,
    ((⟨rho.ownKey x, s, X.root⟩ : AC.Vote (Fintype.card V)), t) ∈ e s ∧
      time E T - E.ΔAC ≤ t ∧ t < time E T

variable {A : ACState (params (E := E) S hn).n} {t : Time} {T : Nat}
  {votes : Nat → Set ((V × Name S rho hn) × Nat)}

omit [DecidableEq V] in
/-- Up to now the two sides have the same votes. -/
theorem SameVotes.pool (h : SameVotes rho hn A.entries votes) (hp : Pools A t)
    (hT : Within E T t) (s : Nat) (x : V) (X : Name S rho hn) :
    (x, X) ∈ Layers.Node.by' (votes s) T ↔
      (⟨rho.ownKey x, s, X.root⟩ : Vote (Fintype.card V)) ∈ A.pool s := by
  constructor
  · rintro ⟨T', -, hT'⟩
    obtain ⟨t', ht', -⟩ := (h s x X T').1 hT'
    exact List.mem_map_of_mem (f := Prod.fst) ht'
  · intro hx
    obtain ⟨⟨_, t'⟩, ht', rfl⟩ := List.mem_map.1 hx
    obtain ⟨-, h0, hle⟩ := hp.1 s _ ht'
    obtain ⟨T', hT'⟩ := exists_within (E := E) h0
    exact ⟨T', hT'.le_iff.2 (hle.trans_lt hT.2), (h s x X T').2 ⟨t', ht', hT'⟩⟩

omit [DecidableEq V] in
/-- So they drop a third vote of a validator at the same time. -/
theorem SameVotes.twice (h : SameVotes rho hn A.entries votes) (hp : Pools A t)
    (hT : Within E T t) (s : Nat) (x : V) :
    x ∈ Chain.votedTwice (Layers.Node.by' (votes s) T) ↔
      2 ≤ ((A.pool s).filter (fun y => y.val = rho.ownKey x)).dedup.length := by
  rw [← List.card_toFinset, ← Nat.lt_iff_add_one_le, Finset.one_lt_card_iff]
  constructor
  · rintro ⟨X, Y, hX, hY, hne⟩
    refine ⟨⟨rho.ownKey x, s, X.root⟩, ⟨rho.ownKey x, s, Y.root⟩, ?_, ?_, ?_⟩
    · simpa using (h.pool hp hT s x X).1 hX
    · simpa using (h.pool hp hT s x Y).1 hY
    · exact fun e => hne (Name.ext (congrArg Vote.head e))
  · rintro ⟨y, z, hy, hz, hne⟩
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy hz
    have hs : ∀ y ∈ A.pool s, y.val = rho.ownKey x → y = ⟨rho.ownKey x, s, y.head⟩ := by
      intro y hy e
      obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hy
      have := (hp.1 s p hp').1
      rw [← e, ← this]
    refine ⟨⟨y.head⟩, ⟨z.head⟩, (h.pool hp hT s x _).2 (hs y hy.1 hy.2 ▸ hy.1),
      (h.pool hp hT s x _).2 (hs z hz.1 hz.2 ▸ hz.1), fun e => hne ?_⟩
    rw [hs y hy.1 hy.2, hs z hz.1 hz.2, show y.head = z.head from congrArg Name.root e]

variable [Ordered S rho hn] {c W η : Time} (m : TodayCalls.State (protocol S rho hn c W η on))

theorem tryEarly_eq {P : TodayCalls.Parts V (Name S rho hn)} (m : TodayCalls.State P)
    (T : Nat) : ∃ v l, m.tryEarly T = { m with voted := v, locks := l } := by
  obtain ⟨l, e⟩ := TodayCalls.confirm_eq m T
  unfold TodayCalls.State.tryEarly
  rw [e]
  dsimp only
  split_ifs
  exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩]

open Classical in
/-- What taking a vote changes, but for the vote that it may set off. -/
private theorem take_vote {P : TodayCalls.Parts V (Name S rho hn)} (m : TodayCalls.State P)
    (T s : Nat) (x : V) (X : Name S rho hn) :
    ∃ v l, m.take T (.vote s x X) = { m with
      voted := v
      locks := l
      votes := if (s = (T - 1) / 4 ∨ s + 1 = (T - 1) / 4) ∧ (x, X) ∉ Layers.Node.by' (m.votes s) T ∧
        x ∉ Chain.votedTwice (Layers.Node.by' (m.votes s) T)
        then Function.update m.votes s (insert ((x, X), T) (m.votes s)) else m.votes } := by
  unfold TodayCalls.State.take
  dsimp only
  split_ifs
  · exact tryEarly_eq _ T
  · exact tryEarly_eq _ T

variable {m}

/-- **One vote.** Both sides take it, or both drop it. -/
theorem SameVotes.admit (h0 : 0 ≤ t) (hT : Within E T t) (hp : Pools A t)
    (h : SameVotes rho hn A.entries m.votes) (v : Vote (Fintype.card V)) :
    SameVotes rho hn (admitVote (params (E := E) S hn) A t v).entries
      (m.take T (voteCall S rho hn v)).votes := by
  classical
  obtain ⟨u, l, e⟩ := take_vote m T v.slot (rho.key v.val) ⟨v.head⟩
  have hk : rho.ownKey (rho.key v.val) = v.val := rho.key.symm_apply_apply _
  have h1 := h.pool hp hT v.slot (rho.key v.val) ⟨v.head⟩
  have h2 := h.twice hp hT v.slot (rho.key v.val)
  have h3 : (params (E := E) S hn).slot t = (T - 1) / 4 := hT.slot h0
  rw [hk] at h1 h2
  change SameVotes rho hn _ (m.take T (.vote v.slot (rho.key v.val) ⟨v.head⟩)).votes
  rw [e]
  dsimp only
  unfold admitVote
  by_cases hc : (v.slot = (T - 1) / 4 ∨ v.slot + 1 = (T - 1) / 4) ∧
      (rho.key v.val, (⟨v.head⟩ : Name S rho hn)) ∉ Layers.Node.by' (m.votes v.slot) T ∧
      rho.key v.val ∉ Chain.votedTwice (Layers.Node.by' (m.votes v.slot) T)
  · rw [ite_eq_left hc]
    obtain ⟨c1, c2, c3⟩ := hc
    rw [ite_eq_right (by
      rintro (h | h | h)
      · omega
      · omega
      · exact c2 (h1.2 h)), ite_eq_right (mt h2.2 c3)]
    intro s x X T'
    change _ ↔ ∃ t', _ ∈ Function.update A.entries v.slot (A.entries v.slot ++ [(v, t)]) s ∧ _
    by_cases hs : s = v.slot
    · subst hs
      rw [Function.update_self, Function.update_self, Set.mem_insert_iff, h]
      constructor
      · rintro (hx | ⟨t', ht', hw⟩)
        · obtain ⟨hx1, rfl⟩ := Prod.mk.inj hx
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx1
          exact ⟨t, List.mem_append_right _ (by rw [hk]; exact List.mem_singleton_self _), hT⟩
        · exact ⟨t', List.mem_append_left _ ht', hw⟩
      · rintro ⟨t', ht', hw⟩
        rcases List.mem_append.1 ht' with ht' | ht'
        · exact .inr ⟨t', ht', hw⟩
        · obtain ⟨hv, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 ht')
          left
          rw [Within.unique (E := E) hT hw]
          have hx : x = rho.key v.val := by
            rw [← congrArg Vote.val hv]
            exact (rho.key.apply_symm_apply x).symm
          rw [hx, show X = ⟨v.head⟩ from Name.ext (congrArg Vote.head hv)]
    · rw [Function.update_of_ne hs, Function.update_of_ne hs]
      exact h s x X T'
  · rw [ite_eq_right hc]
    split_ifs with d1 d2
    · exact h
    · exact h
    · refine absurd ⟨?_, fun h => d1 (.inr (.inr (h1.1 h))), mt h2.1 d2⟩ hc
      omega

/-- **All votes of a call**, and what they leave as it is. -/
private theorem SameVotes.foldl (h0 : 0 ≤ t) (hT : Within E T t)
    (l : List (Vote (Fintype.card V))) :
    ∀ {A : ACState (params (E := E) S hn).n} {m : TodayCalls.State (protocol S rho hn c W η on)},
      Pools A t → SameVotes rho hn A.entries m.votes →
        let m' := (l.map (voteCall S rho hn)).foldl (TodayCalls.State.take T) m
        SameVotes rho hn (l.foldl (admitVote (params (E := E) S hn) · t ·) A).entries m'.votes ∧
          m'.known = m.known ∧ m'.came = m.came ∧ m'.since = m.since := by
  induction l with
  | nil => exact fun _ h => ⟨h, rfl, rfl, rfl⟩
  | cons v l ih =>
    intro A m hp h
    obtain ⟨h1, h2, h3, h4⟩ := ih (hp.admit h0 le_rfl v) (h.admit h0 hT hp v)
    obtain ⟨u, l', e⟩ := take_vote m T v.slot (rho.key v.val) ⟨v.head⟩
    have e : m.take T (voteCall S rho hn v) = _ := e
    refine ⟨h1, h2.trans ?_, h3.trans ?_, h4.trans ?_⟩ <;> rw [e]

end Votes

/-! ## The engine's run -/

section Run

variable {y : Fin (Fintype.card V)} {k : Nat}

/-- A call of the chain part. -/
theorem ac_cut (hc : Clean S rho on) {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) :
    ℓ.frame = ((simTraceAt S rho hn).state y k).fg.toFrame ∧
      (goldilocksNode (params (E := E) S hn)).step y ((simTraceAt S rho hn).state y k).ac ℓ.frame
        ((simTraceAt S rho hn).time k) ℓ.call =
          (((simTraceAt S rho hn).state y (k + 1)).ac, ℓ.emits) ∧
      ((simTraceAt S rho hn).state y (k + 1)).fg = ((simTraceAt S rho hn).state y k).fg := by
  have h := simTraceAt_cutLaw S rho hn hc.valid _ _ _ hℓ
  rw [← Trace.state_succ_of_call _ hℓ] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Any other cut leaves the chain part as it is. -/
theorem ac_same (hc : Clean S rho on)
    (hno : ∀ ℓ, ¬ (simTraceAt S rho hn).CallAt y k (.ac ℓ)) :
    ((simTraceAt S rho hn).state y (k + 1)).ac = ((simTraceAt S rho hn).state y k).ac := by
  by_cases hx : ∃ c, (simTraceAt S rho hn).CallAt y k c
  swap
  · rw [Trace.state_succ_of_not _ fun c hc => hx ⟨c, hc⟩]
  obtain ⟨x, hx⟩ := hx
  have h := simTraceAt_cutLaw S rho hn hc.valid _ _ _ hx
  rw [← Trace.state_succ_of_call _ hx] at h
  cases x with
  | ac ℓ => exact absurd hx (hno ℓ)
  | fg ℓ =>
    cases ℓ with
    | block B acc =>
      cases acc
      · exact congrArg _ h.2
      · exact h.2.2.1
    | attestation a => exact h.2.1
    | attest C r =>
      cases r
      · exact congrArg _ h.2
      · exact h.2.2

/-- A cut that accepts no block leaves the blocks and the root as they are. -/
theorem fg_same (hc : Clean S rho on)
    (hno : ∀ B, ¬ (simTraceAt S rho hn).AcceptAt y k B) :
    ((simTraceAt S rho hn).state y (k + 1)).fg.toFrame =
      ((simTraceAt S rho hn).state y k).fg.toFrame := by
  by_cases hx : ∃ c, (simTraceAt S rho hn).CallAt y k c
  swap
  · rw [Trace.state_succ_of_not _ fun c hc => hx ⟨c, hc⟩]
  obtain ⟨x, hx⟩ := hx
  have h := simTraceAt_cutLaw S rho hn hc.valid _ _ _ hx
  rw [← Trace.state_succ_of_call _ hx] at h
  cases x with
  | ac ℓ => rw [h.2.2.1]
  | fg ℓ =>
    cases ℓ with
    | block B acc =>
      cases acc
      · rw [h.2]
      · exact absurd hx (hno B)
    | attestation a =>
      obtain ⟨atts, e⟩ := Store.onAttestation_eq ((simTraceAt S rho hn).state y k).fg a
      rw [h.1, e]
      rfl
    | attest C r =>
      cases r
      · rw [h.2]
      · rw [h.2.1]

/-- The start of the chain part. -/
theorem ac_start : ∃ f, ((simTraceAt S rho hn).state y 0).ac =
    { (ACState.initial S.genesisRoot : ACState (params (E := E) S hn).n) with mayVote := f } := by
  refine ⟨(S.vote.installVote (fun r => decide (y ∈ rho.sel r))
    (goldilocksNode (params (E := E) S hn)).initial).mayVote, ?_⟩
  change ((simTraceAt S rho hn).init y).ac = _
  rw [simTraceAt_eq, simTrace_init_eq]
  change S.vote.installVote (fun r => decide (y ∈ rho.sel r)) _ = _
  exact S.vote.installVote_eq_mayVote _ _

/-- **The pools of a node** hold votes of their slot, which came before now. -/
theorem pools (hc : Clean S rho on) (i : Nat) {t : Time}
    (h1 : ∀ j < i, (simTraceAt S rho hn).IsCall y j → (simTraceAt S rho hn).time j ≤ t) :
    Pools ((simTraceAt S rho hn).state y i).ac t := by
  induction i with
  | zero =>
    obtain ⟨f, e⟩ := ac_start (S := S) (rho := rho) (hn := hn) (y := y)
    rw [e]
    exact ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => List.nodup_nil⟩
  | succ i ih =>
    have ih := ih fun j hj => h1 j (hj.trans i.lt_succ_self)
    by_cases hx : ∃ ℓ, (simTraceAt S rho hn).CallAt y i (.ac ℓ)
    swap
    · rwa [ac_same hc fun ℓ hℓ => hx ⟨ℓ, hℓ⟩]
    obtain ⟨ℓ, hℓ⟩ := hx
    obtain ⟨-, h2, -⟩ := ac_cut hc hℓ
    by_cases hr : ℓ.call = .restart
    · rw [hr] at h2
      obtain ⟨e, -⟩ := Prod.mk.inj h2
      rw [← e]
      exact ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => List.nodup_nil⟩
    · have hs := (step_votes y ((simTraceAt S rho hn).state y i).ac ℓ.frame
        ((simTraceAt S rho hn).time i) ℓ.call hr).1
      rw [h2] at hs
      exact (ih.foldl (simTraceAt_time_nonneg S rho hn hc.valid i)
        (h1 i i.lt_succ_self ⟨_, hℓ⟩) _).congr hs

/-- The last restart was before now. -/
theorem restart_le (hc : Clean S rho on) (i : Nat) {t : Time}
    (h1 : ∀ j < i, (simTraceAt S rho hn).IsCall y j → (simTraceAt S rho hn).time j ≤ t) :
    ((simTraceAt S rho hn).state y i).ac.restartTime ≤ (t : WithBot Time) := by
  induction i with
  | zero =>
    obtain ⟨f, e⟩ := ac_start (S := S) (rho := rho) (hn := hn) (y := y)
    rw [e]
    exact bot_le
  | succ i ih =>
    have ih := ih fun j hj => h1 j (hj.trans i.lt_succ_self)
    by_cases hx : ∃ ℓ, (simTraceAt S rho hn).CallAt y i (.ac ℓ)
    swap
    · rwa [ac_same hc fun ℓ hℓ => hx ⟨ℓ, hℓ⟩]
    obtain ⟨ℓ, hℓ⟩ := hx
    obtain ⟨-, h2, -⟩ := ac_cut hc hℓ
    have e : ((simTraceAt S rho hn).state y (i + 1)).ac = _ := (congrArg Prod.fst h2).symm
    rw [e]
    by_cases hr : ℓ.call = .restart
    · rw [hr]
      exact WithBot.coe_le_coe.2 (h1 i i.lt_succ_self ⟨_, hℓ⟩)
    · rwa [(step_votes y _ ℓ.frame _ ℓ.call hr).2.1]

/-- After a restart, the last restart is not before it. -/
theorem restart_ge (hc : Clean S rho on) {j i : Nat} (hj : (simTraceAt S rho hn).RestartAt y j)
    (hji : j < i) : ((simTraceAt S rho hn).time j : WithBot Time) ≤
      ((simTraceAt S rho hn).state y i).ac.restartTime := by
  have key : ∀ {k ℓ}, (simTraceAt S rho hn).CallAt y k (.ac ℓ) → ℓ.call = .restart →
      ((simTraceAt S rho hn).state y (k + 1)).ac.restartTime =
        ((simTraceAt S rho hn).time k : WithBot Time) := by
    intro k ℓ hℓ hr
    obtain ⟨-, h2, -⟩ := ac_cut hc hℓ
    rw [hr] at h2
    obtain ⟨e, -⟩ := Prod.mk.inj h2
    rw [← e]
  induction i, hji using Nat.le_induction with
  | base =>
    obtain ⟨ℓ, hℓ, hr⟩ := hj
    exact (key hℓ hr).ge
  | succ i hi ih =>
    by_cases hx : ∃ ℓ, (simTraceAt S rho hn).CallAt y i (.ac ℓ)
    swap
    · rwa [ac_same hc fun ℓ hℓ => hx ⟨ℓ, hℓ⟩]
    obtain ⟨ℓ, hℓ⟩ := hx
    by_cases hr : ℓ.call = .restart
    · rw [key hℓ hr]
      exact WithBot.coe_le_coe.2 (simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_succ_le hi))
    · have hs := (step_votes y ((simTraceAt S rho hn).state y i).ac ℓ.frame
        ((simTraceAt S rho hn).time i) ℓ.call hr).2.1
      rw [(ac_cut hc hℓ).2.1] at hs
      exact ih.trans_eq hs.symm

/-- The cut after one that accepts a block hands the block to the chain part. -/
theorem accept_next (hc : Clean S rho on) {B : Blk (params (E := E) S hn)}
    (ha : (simTraceAt S rho hn).AcceptAt y k B) :
    ∃ ℓ, (simTraceAt S rho hn).CallAt y (k + 1) (.ac ℓ) ∧ ℓ.call = .block B ∧
      (simTraceAt S rho hn).time (k + 1) = (simTraceAt S rho hn).time k := by
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  obtain ⟨ℓ, hℓ, h1, h2⟩ := Compose.accept_next (hrun.upTo h0).toLocalRun
    (simTraceAt_call_honest S rho hn hc.valid ha) ((Trace.upTo_callAt _).2 ⟨le_rfl, ha⟩)
  exact ⟨ℓ, ((Trace.upTo_callAt _).1 hℓ).2, h1, h2⟩

/-- Accepting a block adds only this block to the frame. -/
private theorem frame_accept {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st st' : Store P ACP} (hr : st.Reachable acp₀) {B : NodeBlock P ACP}
    (hB : st.onBlock B = some st') {A : NodeBlock P ACP} (hA : A ∈ st'.toFrame.tree) :
    A = B ∨ A ∈ st.toFrame.tree := by
  have hr' : st'.Reachable acp₀ := hr.tail (.inl ⟨B, hB⟩)
  have ht := (Store.tree_grows P ACP acp₀ st hr).1 B st' hB
  obtain ⟨hA, hF⟩ := hA
  rcases ht ▸ hA with rfl | hA
  · exact .inl rfl
  refine .inr ⟨hA, ProtocolBlocks.anc_of_anc_universe hr (Store.accepted_tree _ _ _ _ hr').2.1
    (ht ▸ Set.subset_insert _ _) (.trans ?_ hF) hA⟩
  obtain ⟨pr, σ', -, -, -, -, -, e⟩ := Store.onBlock_eq_some hB
  generalize hs : ({ st with
    blocks := Function.update st.blocks B.root (some B)
    σ := Function.update st.σ B.root σ' } : Store P ACP) = s at e
  obtain ⟨atts, he⟩ := Store.addAtts_eq (s.updateFinality σ') B.fgPayload
  obtain ⟨hb, -, -, -, -, hF'⟩ := s.updateFinality_spec σ'
  rw [he] at e
  have hb' : st'.blocks = s.blocks := by rw [e]; exact hb
  have hA' : s.Anc = st'.Anc := by unfold Store.Anc Store.tree; rw [hb']
  have hsF : s.F = st.F := by rw [← hs]
  have heF : st'.F = (s.updateFinality σ').F := by rw [e]
  rw [heF, ← hsF]
  rcases hF' with h | h
  · rw [h]
  · exact (congrFun (congrFun hA' _) _).mp h.2.1

/-- A block is accepted when its slot has started. -/
theorem start_le (hc : Clean S rho on) {A : Blk (params (E := E) S hn)}
    (ha : (simTraceAt S rho hn).AcceptAt y k A) :
    time E (4 * A.slot) ≤ (simTraceAt S rho hn).time k := by
  have h := (simTraceAt_cutLaw S rho hn hc.valid _ _ _ ha).1
  have h1 := (slotOfSpec_iff.1 slotOf_spec (params (E := E) S hn).toParams _
    (simTraceAt_time_nonneg S rho hn hc.valid k)).1
  refine le_trans ?_ (((params (E := E) S hn).toParams.slotTime_strictMono.monotone h).trans h1)
  change ((4 * A.slot : Nat) : Time) * E.ΔAC ≤ 4 * E.ΔAC * (A.slot : Time)
  push_cast
  exact (mul_right_comm 4 (A.slot : Time) E.ΔAC).le

/-- **A block of the frame has a time before now, and after the start of its slot**, unless the node
has just accepted it, and the chain part gets it next. -/
theorem stamps (hc : Clean S rho on) (i : Nat) {t : Time}
    (h1 : ∀ j < i, (simTraceAt S rho hn).IsCall y j → (simTraceAt S rho hn).time j ≤ t) :
    ∀ A ∈ ((simTraceAt S rho hn).state y i).fg.toFrame.tree,
      (((simTraceAt S rho hn).state y i).ac.blockStamp A.root ≤ ETime.of t ∧
        (A.root = S.genesisRoot ∨ ETime.of (time E (4 * A.slot)) ≤
          ((simTraceAt S rho hn).state y i).ac.blockStamp A.root)) ∨
        ∃ j, i = j + 1 ∧ (simTraceAt S rho hn).AcceptAt y j A := by
  induction i generalizing t with
  | zero =>
    obtain ⟨f, e⟩ := ac_start (S := S) (rho := rho) (hn := hn) (y := y)
    rw [e]
    rintro A ⟨hA, -⟩
    left
    have hg : A.root = S.genesisRoot := by
      have e' : ((simTraceAt S rho hn).state y 0).fg =
          Store.init (goldilocksNode (params (E := E) S hn)).genesisPayload := by
        change ((simTraceAt S rho hn).init y).fg = _
        rw [simTraceAt_eq, simTrace_init_eq]
        rfl
      rw [e'] at hA
      change (if A.root = _ then some _ else none) = some A at hA
      split_ifs at hA with hr
      exact hr
    refine ⟨?_, .inl hg⟩
    change (if A.root = S.genesisRoot then (⊥ : ETime) else ⊤) ≤ _
    rw [ite_eq_left hg]
    exact bot_le
  | succ i ih =>
    have ih' := ih (t := (simTraceAt S rho hn).time i) fun j hj _ =>
      simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hj)
    have ih := ih fun j hj => h1 j (hj.trans i.lt_succ_self)
    by_cases ha : ∃ B, (simTraceAt S rho hn).AcceptAt y i B
    · obtain ⟨B, ha⟩ := ha
      have hno : ∀ ℓ, ¬ (simTraceAt S rho hn).CallAt y i (.ac ℓ) := fun ℓ hℓ =>
        absurd (hℓ.2.symm.trans ha.2) (by simp)
      rw [ac_same hc hno]
      have h := simTraceAt_cutLaw S rho hn hc.valid _ _ _ ha
      rw [← Trace.state_succ_of_call _ ha] at h
      have hr := reachable hc (simTraceAt_time_nonneg S rho hn hc.valid i)
        (fun j hj => simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hj))
        (simTraceAt_call_honest S rho hn hc.valid ha)
      intro A hA
      rcases frame_accept hr h.2.1 hA with rfl | hA
      · exact .inr ⟨i, rfl, ha⟩
      · refine (ih A hA).imp id ?_
        rintro ⟨j, rfl, hj⟩
        obtain ⟨ℓ, hℓ, -⟩ := accept_next hc hj
        exact absurd hℓ (hno ℓ)
    have ha : ∀ B, ¬ (simTraceAt S rho hn).AcceptAt y i B := fun B h => ha ⟨B, h⟩
    rw [fg_same hc ha]
    intro A hA
    left
    by_cases hx : ∃ ℓ, (simTraceAt S rho hn).CallAt y i (.ac ℓ)
    swap
    · rw [ac_same hc fun ℓ hℓ => hx ⟨ℓ, hℓ⟩]
      refine (ih A hA).resolve_right ?_
      rintro ⟨j, rfl, hj⟩
      exact hx ((accept_next hc hj).imp fun _ h => h.1)
    obtain ⟨ℓ, hℓ⟩ := hx
    obtain ⟨hf, h2, -⟩ := ac_cut hc hℓ
    have e : ((simTraceAt S rho hn).state y (i + 1)).ac = _ := (congrArg Prod.fst h2).symm
    have pend : (∀ B, ℓ.call = .block B → A ≠ B) →
        ¬ ∃ j, i = j + 1 ∧ (simTraceAt S rho hn).AcceptAt y j A := by
      rintro hne ⟨j, rfl, hj⟩
      obtain ⟨ℓ', hℓ', hb, -⟩ := accept_next hc hj
      cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
      exact hne A hb rfl
    have hti : ETime.of ((simTraceAt S rho hn).time i) ≤ ETime.of t :=
      etime_le.2 (h1 i i.lt_succ_self ⟨_, hℓ⟩)
    have hstart : A.root = S.genesisRoot ∨ ETime.of (time E (4 * A.slot)) ≤
        ETime.of ((simTraceAt S rho hn).time i) := by
      rcases ih' A hA with ⟨q1, q2⟩ | ⟨j, rfl, hj⟩
      · exact q2.imp_right fun h => h.trans q1
      · obtain ⟨-, -, -, ht⟩ := accept_next hc hj
        exact .inr (etime_le.2 ((start_le hc hj).trans ht.ge))
    rw [e]
    by_cases hr : ℓ.call = .restart
    · rw [hr]
      change (acRestart _ y _ ℓ.frame _).1.blockStamp A.root ≤ _ ∧
        (_ ∨ _ ≤ (acRestart _ y _ ℓ.frame _).1.blockStamp A.root)
      unfold acRestart
      dsimp only
      split_ifs with q1 q2
      · exact ⟨bot_le, .inl q1⟩
      · exact ⟨hti, hstart⟩
      · exact absurd ⟨A, hf ▸ hA, rfl⟩ q2
    obtain ⟨-, -, s1, s2⟩ := step_votes y ((simTraceAt S rho hn).state y i).ac ℓ.frame
      ((simTraceAt S rho hn).time i) ℓ.call hr
    by_cases hb : ∃ B, ℓ.call = .block B
    · obtain ⟨B, hb⟩ := hb
      rw [s1 B hb, Function.update_apply]
      split_ifs with q
      · exact ⟨hti, hstart⟩
      · exact (ih A hA).resolve_right
          (pend fun B' hB' hAB => q (by rw [hAB]; cases hb.symm.trans hB'; rfl))
    · rw [s2 fun B h => hb ⟨B, h⟩]
      exact (ih A hA).resolve_right (pend fun B h => absurd ⟨B, h⟩ hb)

end Run

/-! ## The two nodes -/

variable [Ordered S rho hn]

/-- **The nodes have the same votes and times**: what `SameSeen` says, but for the last slot in
which they voted. Of the blocks, only those at or above the root have the same time: a restart of
today's node gives the others no time. No rule reads these. -/
structure SameTimes (c W η : Time) (n : NodeState (goldilocksNode (params (E := E) S hn)))
    (m : TodayCalls.State (protocol S rho hn c W η on)) : Prop where
  votes : SameVotes rho hn n.ac.entries m.votes
  came : ∀ a ∈ m.known.chains, m.known.root ≤ a → ∀ T > m.since,
    m.came a ≤ T ↔ n.ac.blockStamp a.root < AC.ETime.of (time E T)
  since : m.since = 0 ∧ n.ac.restartTime = ⊥ ∨ ∃ t : Time, n.ac.restartTime = (t : WithBot Time) ∧
    time E m.since - E.ΔAC < t ∧ t ≤ time E m.since ∧ 0 < t

/-- With the switch off there is no rule for confirming early. -/
instance {c W η : Time} : Fact ((protocol S rho hn c W η).early = none) := ⟨rfl⟩

variable {c W η : Time} {v : V} {T k : Nat} {B : Blk (params (E := E) S hn)}
  {m : TodayCalls.State (protocol S rho hn c W η on)}

theorem act_eq {P : TodayCalls.Parts V (Name S rho hn)} (m : TodayCalls.State P) (T : Nat) :
    ∃ v l r, m.act T = { m with voted := v, locks := l, result := r } := by
  unfold TodayCalls.State.act
  split_ifs
  exacts [⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩]

omit [Ordered S rho hn] in
/-- The calls of a cut of the chain part, but for a restart, are its votes. -/
theorem callsOf_ac {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).label k = some (.ac ℓ)) (hr : ℓ.call ≠ .restart) :
    callsOf S rho hn k = (votesOf ℓ.call ℓ.emits).map (voteCall S rho hn) := by
  unfold callsOf votesOf
  rw [hℓ, List.map_append, List.map_map]
  dsimp only
  cases h : ℓ.call <;> first | rfl | exact absurd h hr

/-- **The nodes start with the same votes and times.** -/
theorem times_start (c W η : Time) (v : V) :
    SameTimes c W η ((simTraceAt S rho hn).state (rho.ownKey v) 0)
      ((run S rho hn c W η on).state v 0) := by
  obtain ⟨f, e⟩ := ac_start (S := S) (rho := rho) (hn := hn) (y := rho.ownKey v)
  refine ⟨?_, ?_, ?_⟩ <;> rw [e]
  · exact fun s x X T => ⟨fun h => h.elim, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  · rintro a rfl - T -
    refine ⟨fun _ => ?_, fun _ => Nat.zero_le _⟩
    change (if S.genesisRoot = S.genesisRoot then (⊥ : ETime) else ⊤) < _
    rw [ite_eq_left rfl]
    exact WithBot.bot_lt_coe _
  · exact .inl ⟨rfl, rfl⟩

/-- A call of the chain part that is no restart. -/
private theorem times_call (hc : Clean S rho on)
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ)) (hr : ℓ.call ≠ .restart)
    (hT : Within E T ((simTraceAt S rho hn).time k))
    (hv : SameVotes rho hn ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.entries m.votes) :
    let n := ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac
    let m' := (callsOf S rho hn k).foldl (TodayCalls.State.take T) m
    SameVotes rho hn n.entries m'.votes ∧ m'.known = m.known ∧ m'.came = m.came ∧
      m'.since = m.since ∧
      n.restartTime = ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.restartTime ∧
      (∀ B, ℓ.call = .block B → n.blockStamp =
        Function.update ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.blockStamp B.root
          (ETime.of ((simTraceAt S rho hn).time k))) ∧
      ((∀ B, ℓ.call ≠ .block B) →
        n.blockStamp = ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.blockStamp) := by
  obtain ⟨-, h2, -⟩ := ac_cut hc hℓ
  have hp := pools hc k (y := rho.ownKey v) (hn := hn)
    fun j hj _ => simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hj)
  obtain ⟨s1, s2, s3, s4⟩ := step_votes (rho.ownKey v)
    ((simTraceAt S rho hn).state (rho.ownKey v) k).ac ℓ.frame
      ((simTraceAt S rho hn).time k) ℓ.call hr
  rw [h2] at s1 s2 s3 s4
  obtain ⟨g1, g2, g3, g4⟩ := SameVotes.foldl (simTraceAt_time_nonneg S rho hn hc.valid k) hT
    (votesOf ℓ.call ℓ.emits) hp hv
  rw [callsOf_ac hℓ.2 hr]
  exact ⟨s1 ▸ g1, g2, g3, g4, s2, s3, s4⟩

/-- **The tick keeps votes and times**, as in `CallsAgree.tick`. A vote that it casts has the time
of the tick, and so it is the first call of the next step. -/
theorem times_tick (hc : Clean S rho on) {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ)) (ht : ℓ.call = .tick)
    (he : (simTraceAt S rho hn).time k = time E T)
    (h : SameTimes c W η ((simTraceAt S rho hn).state (rho.ownKey v) k) m) :
    SameTimes c W η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1))
      ((callsOf S rho hn k).foldl (TodayCalls.State.take (T + 1)) (m.act T)) := by
  obtain ⟨u, l, r, e⟩ := act_eq m T
  have hT : Within E (T + 1) ((simTraceAt S rho hn).time k) := by
    refine ⟨(time_step T).le.trans he.ge, he.trans_lt ?_⟩
    have := time_step (E := E) T
    linarith [E.ΔAC_pos]
  obtain ⟨g1, g2, g3, g4, s2, -, s4⟩ := times_call hc hℓ (by rw [ht]; exact nofun) hT
    (m := m.act T) (by rw [e]; exact h.votes)
  have s4 := s4 (by rw [ht]; exact nofun)
  refine ⟨g1, ?_, ?_⟩
  · rw [g2, g3, g4, s4, e]
    exact h.came
  · rw [g4, s2, e]
    exact h.since

omit [Ordered S rho hn] in
theorem InStep.within (hT : InStep S rho hn v T k)
    (hr : ¬ (simTraceAt S rho hn).RestartAt (rho.ownKey v) k) :
    Within E T ((simTraceAt S rho hn).time k) := by
  have := hT.2
  rwa [ite_eq_right hr] at this

/-- **Any call without a block keeps votes and times**, as in `CallsAgree.other`. A restart leaves
no votes, and gives the time of the restart to each block at or above the root. -/
theorem times_other (hc : Clean S rho on) (hT : InStep S rho hn v T k)
    (hno : ∀ B, ¬ (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B)
    (hl : ∀ ℓ, (simTraceAt S rho hn).label k = some (.ac ℓ) →
      ℓ.call ≠ .tick ∧ ∀ B, ℓ.call ≠ .block B)
    (hk : SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) k) m.known)
    (h : SameTimes c W η ((simTraceAt S rho hn).state (rho.ownKey v) k) m) :
    SameTimes c W η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1))
      ((callsOf S rho hn k).foldl (TodayCalls.State.take T) m) := by
  by_cases hx : ∃ ℓ, (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ)
  swap
  · have e : callsOf S rho hn k = [] := by
      unfold callsOf
      split
      · next B hB => exact absurd ⟨hT.1, hB⟩ (hno B)
      · next ℓ hℓ => exact absurd ⟨ℓ, hT.1, hℓ⟩ hx
      · rfl
    have e' := ac_same hc fun ℓ hℓ => hx ⟨ℓ, hℓ⟩
    rw [e]
    exact ⟨e' ▸ h.votes, e' ▸ h.came, e' ▸ h.since⟩
  obtain ⟨ℓ, hℓ⟩ := hx
  have hb := (hl ℓ hℓ.2).2
  by_cases hr : ℓ.call = .restart
  swap
  · have hw := hT.within fun ⟨ℓ', hℓ', hr'⟩ => hr (by
      cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
      exact hr')
    obtain ⟨g1, g2, g3, g4, s2, -, s4⟩ := times_call hc hℓ hr hw h.votes
    refine ⟨g1, ?_, ?_⟩
    · rw [g2, g3, g4, s4 hb]
      exact h.came
    · rw [g4, s2]
      exact h.since
  -- a restart
  have hw := hT.2
  rw [ite_eq_left ⟨ℓ, hℓ, hr⟩] at hw
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hle : ∀ j < k, (simTraceAt S rho hn).time j ≤ (simTraceAt S rho hn).time k :=
    fun j hj => simTraceAt_time_mono S rho hn hc.valid hj.le
  obtain ⟨hf, h2, -⟩ := ac_cut hc hℓ
  rw [hr] at h2
  obtain ⟨e1, e2⟩ := Prod.mk.inj h2
  have ec : callsOf S rho hn k = [.restart] := by
    unfold callsOf
    rw [hℓ.2]
    dsimp only
    rw [← e2, hr]
    rfl
  rw [ec]
  refine ⟨?_, ?_, ?_⟩ <;> rw [← e1]
  · exact fun s x X T' => ⟨fun h => h.elim, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  · intro a ha hra T' hT'
    change T' > T at hT'
    have hk' := hk.root ▸ hra
    obtain ⟨A, hA, eA⟩ := (hk.chains a).1 ha
    obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext eA
    have hFA : ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.Anc
        ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.F A := by
      obtain ⟨F, hF, eF, hFA⟩ := (below_iff hc h0 hle hy hA).1 hk'
      have hr' := reachable hc h0 hle hy
      exact (Store.accepted_tree _ _ _ _ hr').2.1.1 hF
        (Store.cache_invariants _ _ _ _ hr').1 eF ▸ hFA
    have ht : ETime.of ((simTraceAt S rho hn).time k) < ETime.of (time E T') :=
      etime_lt.2 (hw.2.trans_lt (lt_of_not_ge fun hh => by
        have : time E T' < time E (T + 1) := hh.trans_lt (by
          have := time_step (E := E) T
          linarith [E.ΔAC_pos])
        have := time_lt this
        omega))
    refine iff_of_true ?_ ?_
    · refine (h.came _ ha hra T' ?_).2 (lt_of_le_of_lt ?_ ht)
      · rcases h.since with ⟨e, -⟩ | ⟨t, e, h1, -⟩
        · omega
        · have h3 := e ▸ restart_le (y := rho.ownKey v) hc k fun j hj _ => hle j hj
          have h4 := WithBot.coe_le_coe.1 h3
          have h5 := time_step (E := E) T
          have := time_lt (E := E) (T := m.since) (T' := T + 1) (by linarith)
          omega
      · refine ((stamps hc k (fun j hj _ => hle j hj) A ⟨hA, hFA⟩).resolve_right ?_).1
        rintro ⟨j, rfl, hj⟩
        obtain ⟨ℓ', hℓ', hb', -⟩ := accept_next hc hj
        cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
        exact hb A hb'
    · change (acRestart _ (rho.ownKey v) _ ℓ.frame _).1.blockStamp A.root < _
      unfold acRestart
      dsimp only
      split_ifs with q1 q2
      · exact WithBot.bot_lt_coe _
      · exact ht
      · exact absurd ⟨A, hf ▸ ⟨hA, hFA⟩, rfl⟩ q2
  · obtain ⟨u, hu, hu', -⟩ := (simTraceAt_goldilocksRun S rho hn
      ⟨hc.valid, hc.signed⟩).sleep_of_restart _ k hy ⟨ℓ, hℓ, hr⟩
    exact .inr ⟨_, rfl, hw.1, hw.2, hu.trans_lt hu'⟩

omit [Fintype V] [DecidableEq V] [Ordered S rho hn] in
/-- What a node knows after a block: this block too, and a root that is not lower. -/
theorem learn_grows {B : Type} [PartialOrder B] [OrderBot B] (x : TodayCalls.Text V B)
    (K : Framed.Known B) (b : B) : (TodayCalls.learn x K b).chains = insert b K.chains ∧
      K.root ≤ (TodayCalls.learn x K b).root := by
  classical
  have key : ∀ {c : Prop} [Decidable c] {J : Option (Nat × B)} {r : B}, (c → K.root ≤ r) →
      let K' : Framed.Known B := if c then ⟨insert b K.chains, r, J⟩
        else ⟨insert b K.chains, K.root, J⟩
      K'.chains = insert b K.chains ∧ K.root ≤ K'.root := by
    intro c _ J r h
    dsimp only
    split_ifs with hc
    exacts [⟨rfl, h hc⟩, ⟨rfl, le_rfl⟩]
  unfold TodayCalls.learn
  dsimp only
  split
  · exact ⟨rfl, le_rfl⟩
  · exact key fun h => h.1.le

/-- **Taking a block keeps votes and times**, as in `CallsAgree.block`. -/
theorem times_block (hc : Clean S rho on) (hT : InStep S rho hn v T k)
    (ha : (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B)
    (hk : SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) k) m.known)
    (h : SameTimes c W η ((simTraceAt S rho hn).state (rho.ownKey v) k) m) :
    SameTimes c W η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 2))
      ((.block ⟨B.root⟩ :: callsOf S rho hn (k + 1)).foldl (TodayCalls.State.take T) m) := by
  classical
  have hw := hT.within fun ⟨ℓ, hℓ, _⟩ => absurd (ha.2.symm.trans hℓ.2) (by simp)
  obtain ⟨ℓ, hℓ, hb, ht⟩ := accept_next hc ha
  have hac : ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac = _ :=
    ac_same hc fun ℓ hℓ => absurd (ha.2.symm.trans hℓ.2) (by simp)
  obtain ⟨u, l, e⟩ : ∃ u l, m.take T (.block ⟨B.root⟩) = { m with
      known := TodayCalls.learn (text S rho hn) m.known ⟨B.root⟩
      came := Function.update m.came ⟨B.root⟩ T, voted := u, locks := l } := by
    unfold TodayCalls.State.take
    dsimp only
    rw [ite_eq_right (show ¬ TodayCalls.Refuses (protocol S rho hn c W η on).text m.known _ _ from
      not_refuses hc hT ha hk)]
    exact tryEarly_eq (P := protocol S rho hn c W η on) _ T
  obtain ⟨g1, g2, g3, g4, s2, s3, -⟩ := times_call (T := T) hc hℓ (by rw [hb]; exact nofun)
    (ht ▸ hw) (m := m.take T (.block ⟨B.root⟩)) (by rw [e, hac]; exact h.votes)
  rw [List.foldl_cons]
  refine ⟨g1, ?_, ?_⟩
  · obtain ⟨l1, l2⟩ := learn_grows (text S rho hn) m.known ⟨B.root⟩
    rw [g2, g3, g4, s3 B hb, e, hac, ht]
    intro a ha' hra T' hT'
    change a ∈ (TodayCalls.learn (text S rho hn) m.known ⟨B.root⟩).chains at ha'
    rw [l1] at ha'
    change Function.update m.came _ T a ≤ T' ↔ _
    by_cases hab : a = ⟨B.root⟩
    · subst hab
      rw [Function.update_self, Function.update_self, etime_lt]
      exact hw.le_iff
    · rw [Function.update_of_ne hab, Function.update_of_ne fun h => hab (Name.ext h)]
      exact h.came a (ha'.resolve_left hab) (l2.trans hra) T' hT'
  · rw [g4, s2, e, hac]
    exact h.since

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.times_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.times_other

/-- info: 'Consensus.Layers.Slots.TodayRun.times_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.times_block
end
