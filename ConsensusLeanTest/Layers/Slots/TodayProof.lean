module
public import ConsensusLeanTest.Layers.Slots.Today
import ConsensusLean.Lemmas.Model.Accepted
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Invented
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.VoteForwardRelease
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Outputs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Release
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Unforgeable
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
public import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Simulates
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.VoteForwardQueue
import ConsensusLeanTest.Layers.Slots.MapProof
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Today's nodes owe what the map asks: the proofs so far

Clause by clause, what `TodaySends` and `TodayUnforged` ask of a run of today's engine.

Proved here, of `Sends`: no message of today's forms is slow (`today_fastVotes`,
`today_fastBlocks`, `today_fastProposals`), a proposer is honest and sends a wrapper at the start of
its slot (`today_proposes`), what is in a pool was sent on (`today_forwards`), and no node sends a
vote of a slot before the slot starts (`today_timely`).

All of `Unforged` (`todayUnforged`): nobody receives a message of an honest node before it is sent
(`today_received`), which holds for any protocol of the execution model (`releases_before`), and an
honest validator is seen only with its vote (`today_genuine`). The second goes through today's
trace of the run: a vote of an honest validator in an honest pool was cast by it
(`pool_vote_cast`), a released vote object was cast (`released_vote_cast`), and an honest validator
casts one vote in a slot.

`TodayAdmits` proves `admits`, `TodayCasts` proves `casts`, and `TodayBlocks` proves `takes` and
`hands` and puts `Sends` together (`todaySends`). `TodayProposes` proves that a leader
proposes. -/

namespace Consensus.Layers.Slots

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

section Model

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {O : OutputSchema}
  {F : ProtocolFamily O} {rho : Run F E}

omit [DecidableEq V] in
/-- An event sends at one node and at one time. -/
theorem sendsAt_node {v u : V} {i : Nat} {t t' : Time} (h : rho.SendsAt v i t)
    (h' : rho.SendsAt u i t') : v = u ∧ t = t' := by
  rcases h with h | ⟨o, h⟩ <;> rcases h' with h' | ⟨o', h'⟩ <;> rw [h] at h' <;> cases h' <;>
    exact ⟨rfl, rfl⟩

omit [DecidableEq V] in
/-- An event that sends is an event at that time. -/
theorem sendsAt_event {v : V} {i : Nat} {t : Time} (h : rho.SendsAt v i t) :
    ∃ e, rho.events[i]? = some e ∧ e.time = t := by
  rcases h with h | ⟨o, h⟩ <;> exact ⟨_, h, rfl⟩

/-- A signed object that a node releases bears the signature of that node. -/
theorem signer_of_releases {v : V} {m : (protoOf F E).Object} {t : Time}
    {k : Fin (Fintype.card V)} {r : (protoOf F E).Role} (hm : m.auth = .signed k r)
    (h : rho.releases v m t) : rho.signerOf m = some v := by
  obtain ⟨i, hs, hmem⟩ := h
  obtain ⟨t', hs'⟩ := rho.signed_release_sender hmem hm
  obtain rfl := (sendsAt_node hs hs').1
  simp [Run.signerOf, Obj.signer?, hm]

/-- **Nobody receives a signed object of an honest node before the node released it**, on a run
that follows the rules and has no forged signature. -/
theorem releases_before (hv : rho.ExecutionValid) {m : (protoOf F E).Object}
    {k : Fin (Fintype.card V)} {r : (protoOf F E).Role} (hm : m.auth = .signed k r) {v u : V}
    {t t' : Time} (hsent : rho.releases v m t) (hrecv : rho.receives u m t')
    (hh : v ∉ rho.faultyAt t') : ∃ t₀ ≤ t', rho.releases v m t₀ := by
  obtain ⟨i, he⟩ := hrecv
  obtain ⟨j, t₀, hji, hs, hmem⟩ := hv.unforgeable i u m t' he m (Obj.Contains.refl m) v
    (signer_of_releases hm hsent) hh
  refine ⟨t₀, ?_, j, hs, hmem⟩
  obtain ⟨e, hej, rfl⟩ := sendsAt_event hs
  obtain ⟨hil, hei⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hej
  have hk := List.pairwise_iff_getElem.mp hv.sorted j i hjl hil hji
  rw [hei] at hk
  rcases hk with h | ⟨h, -⟩ <;> exact h.le

end Model

section Today

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E) (c W η : Time)

/-- A message that today's nodes pass on is signed. -/
theorem today_signed {m : Today.Message S E} (h : (today S rho c W η).Passes m) :
    ∃ k r, m.auth = .signed k r := by
  rcases h with ⟨s, x, X, h | ⟨k, τ, h⟩⟩ | ⟨b, hn, k, τ, parent, B, -, h⟩
  · exact ⟨_, _, by rw [h]; rfl⟩
  · exact ⟨k, .poll, by rw [h]; rfl⟩
  · exact ⟨k, .poll, by rw [forwardObj_of_decodeForward _ _ _ _ _ _ h]; rfl⟩

/-- **`Unforged.received` today.** -/
theorem today_received (hv : rho.ExecutionValid) (m : Today.Message S E) (v : V) (t : Time)
    (u : V) (t' : Time) (hm : (today S rho c W η).Passes m)
    (hsent : (today S rho c W η).log.sent v m t) (_ : (today S rho c W η).point.HonestAt v t)
    (hrecv : (today S rho c W η).log.recv u m t')
    (_ : (today S rho c W η).point.HonestAt u t')
    (hvt : (today S rho c W η).point.HonestAt v t') :
    ∃ t₀ ≤ t', (today S rho c W η).log.sent v m t₀ := by
  obtain ⟨k, r, ha⟩ := today_signed S rho c W η hm
  exact releases_before hv ha hsent hrecv hvt

/-- **`Sends.fastVotes` today.** -/
theorem today_fastVotes (m : Today.Message S E) (s : Nat) (x : V) (X : Nat)
    (h : (today S rho c W η).carries m s x X) : ¬ (today S rho c W η).log.slow m := by
  change ¬ isFGAtt m
  rcases h with h | ⟨k, τ, h⟩ <;> rw [h] <;> simp [Today.ballot, voteObj, isFGAtt, IsAttObj]

/-- **`Sends.fastBlocks` today.** -/
theorem today_fastBlocks (m : Today.Message S E) (b : Nat)
    (h : (today S rho c W η).brings m b) : ¬ (today S rho c W η).log.slow m := by
  change ¬ isFGAtt m
  obtain ⟨hn, k, τ, parent, B, -, h⟩ := h
  rw [forwardObj_of_decodeForward _ _ _ _ _ _ h]
  simp [forwardObj, isFGAtt, IsAttObj]

/-- **`Sends.proposes` today.** -/
theorem today_proposes (s : Nat) (x : V × Today.Message S E)
    (hx : x ∈ (today S rho c W η).proposed s) :
    (today S rho c W η).point.HonestAt x.1 ((today S rho c W η).time s 0) ∧
      (today S rho c W η).log.sent x.1 x.2 ((today S rho c W η).time s 0) ∧
      ∃ b, (today S rho c W η).brings x.2 b := by
  obtain ⟨-, hh, hr, hn, τ, parent, B, -, hB⟩ := hx
  exact ⟨hh, hr, B.root, hn, _, τ, parent, B, rfl, hB⟩

/-- **`Sends.fastProposals` today.** -/
theorem today_fastProposals (s : Nat) (x : V × Today.Message S E)
    (hx : x ∈ (today S rho c W η).proposed s) : ¬ (today S rho c W η).log.slow x.2 := by
  obtain ⟨-, -, b, hb⟩ := today_proposes S rho c W η s x hx
  exact today_fastBlocks S rho c W η x.2 b hb

/-! ## What is in a pool was sent on -/

variable (hn : 1 ≤ Fintype.card V)

/-- Today's state at a time is the engine's state at the last cut of that time. -/
theorem today_stateAt (v : V) (t : Time) :
    Today.stateAt S rho v t hn = Simulation.stateAt S rho hn v ((reads rho).endCut t) :=
  (stateAt_eq S rho hn v _).symm

/-- A node starts with empty pools. -/
theorem pool_zero (v : V) (σ : Nat) : (Simulation.stateAt S rho hn v 0).node.ac.pool σ = [] := by
  rw [stateAt_zero]
  change (S.vote.installVote (rho.holds v) (AC.ACState.initial _)).pool σ = []
  unfold VoteBinding.installVote
  cases S.vote.participationKind <;> rfl

omit [DecidableEq V] in
/-- A restart empties the pools. -/
theorem pool_restart (k : Fin (Fintype.card V)) (st : State (S.params (pubOf E) hn) S.vote)
    (t : Time) (σ : Nat) : (restore k st t).node.ac.pool σ = [] := by
  change (AC.acRestart _ k st.node.ac _ t).1.pool σ = []
  rfl

/-- A vote in a pool entered it at some event. -/
theorem pool_entered (v : V) (m : AC.Vote (Fintype.card V)) :
    ∀ i, m ∈ (Simulation.stateAt S rho hn v i).node.ac.pool m.slot →
      ∃ j < i, m ∉ (Simulation.stateAt S rho hn v j).node.ac.pool m.slot ∧
        m ∈ (Simulation.stateAt S rho hn v (j + 1)).node.ac.pool m.slot
  | 0, h => by
    rw [pool_zero] at h
    exact absurd h List.not_mem_nil
  | i + 1, h => by
    by_cases hi : m ∈ (Simulation.stateAt S rho hn v i).node.ac.pool m.slot
    · obtain ⟨j, hj, h'⟩ := pool_entered v m i hi
      exact ⟨j, by omega, h'⟩
    · exact ⟨i, by omega, hi, h⟩

/-- **A vote enters a pool at a tick or a delivery of the node, and that event releases an
envelope around the vote**, signed by the node and stamped with the time. -/
theorem pool_entry_released (hv : rho.ExecutionValid) {v : V} {m : AC.Vote (Fintype.card V)}
    {j : Nat} (hold : m ∉ (Simulation.stateAt S rho hn v j).node.ac.pool m.slot)
    (hnew : m ∈ (Simulation.stateAt S rho hn v (j + 1)).node.ac.pool m.slot) :
    ∃ t, rho.SendsAt v j t ∧ (.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward t (encodeVote m))) [voteObj m] : Today.Message S E) ∈
        rho.releasesAt j := by
  cases he : rho.events[j]? with
  | none =>
    rw [stateAt_succ_none S rho hn v he] at hnew
    exact absurd hnew hold
  | some e =>
    by_cases hne : e.node = v
    · cases e with
      | tick u t =>
        obtain rfl : u = v := hne
        exact ⟨t, Or.inl he, tick_pool_insertion_released_at S rho hn hv he m hold hnew⟩
      | deliver u o t =>
        obtain rfl : u = v := hne
        exact ⟨t, Or.inr ⟨o, he⟩, delivery_pool_insertion_released_at S rho hn hv he m hold hnew⟩
      | restart u t =>
        obtain rfl : u = v := hne
        rw [Simulation.stateAt_restart S rho hn u he, pool_restart] at hnew
        exact absurd hnew List.not_mem_nil
    · rw [state_of_other S rho hn v j e he hne] at hnew
      exact absurd hnew hold

omit hn in
/-- An event before the last cut of a time is at that time or earlier. -/
theorem time_le_of_lt_endCut (hs : rho.StructuralValid) {t : Time} {j : Nat}
    (hj : j < (reads rho).endCut t) {e : Event V (Today.Message S E)}
    (he : rho.events[j]? = some e) : e.time ≤ t := by
  have hcut : rho.cutTime ((reads rho).endCut t) ≤ t :=
    Nat.findGreatest_of_ne_zero (P := fun i => rho.cutTime i ≤ t) rfl (by omega)
  exact (Run.time_le_cutTime hs (Nat.findGreatest_le _) hj he).trans hcut

omit hn in
/-- **`Sends.forwards` today**: what is in a pool, the node sent on in an envelope when it entered.
It holds of every node, awake or not. -/
theorem today_forwards (hv : rho.ExecutionValid) (s : Nat) (v : V) (d : Nat) (x : V × Nat)
    (hx : x ∈ (today S rho c W η).seen v s d) :
    ∃ m t, (today S rho c W η).carries m s x.1 x.2 ∧ t ≤ (today S rho c W η).time s d ∧
      (today S rho c W η).log.sent v m t := by
  obtain ⟨hn, hx⟩ := hx
  rw [today_stateAt] at hx
  obtain ⟨j, hj, hold, hnew⟩ := pool_entered S rho hn v ⟨rho.ownKey x.1, s, x.2⟩ _ hx
  obtain ⟨t, hs, hrel⟩ := pool_entry_released S rho hn hv hold hnew
  obtain ⟨e, he, rfl⟩ := sendsAt_event hs
  refine ⟨_, e.time, Or.inr ⟨rho.ownKey v, e.time, rfl⟩, ?_, j, hs, hrel⟩
  exact (time_le_of_lt_endCut S rho hv.toStructuralValid hj he).trans
    (Int.sub_le_self _ (by norm_num))

/-! ## A voter is seen only with its vote -/

omit [DecidableEq V] in
/-- A validator that is honest at a time has an honest key then. -/
theorem mem_honest {x : V} {t : Time} (hx : x ∉ rho.faultyAt t) :
    rho.ownKey x ∈ honestKeysAt S rho t := by
  rw [mem_honestKeysAt_iff]
  have e : rho.key (rho.ownKey x) = x := rho.key.apply_symm_apply x
  rw [e]
  exact fun h => hx (rho.faultyAt_mono (min_le_left _ _) h)

omit hn in
/-- The last cut of a time that is not negative is at that time or earlier. -/
theorem cutTime_endCut_le {t : Time} (ht : 0 ≤ t) : rho.cutTime ((reads rho).endCut t) ≤ t :=
  Nat.findGreatest_spec (P := fun i => rho.cutTime i ≤ t) (Nat.zero_le _) ht

omit hn [DecidableEq V] in
/-- No cut is at a negative time. -/
theorem cutTime_nonneg (hs : rho.StructuralValid) (i : Nat) : 0 ≤ rho.cutTime i := by
  cases i with
  | zero => exact le_rfl
  | succ k =>
    cases he : rho.events[k]? with
    | none => simp only [Run.cutTime, he, le_refl]
    | some e =>
      simp only [Run.cutTime, he]
      exact (hs.in_horizon e (List.mem_of_getElem? he)).1

/-- **A vote of an honest validator in the pool of an honest node was cast by the validator**, at
a cut of today's trace at which it was honest, and not later. -/
theorem pool_vote_cast (hv : rho.ExecutionValid) {v x : V} {I : Nat}
    (hI : I ≤ rho.events.length) (hvh : v ∉ rho.faultyAt (rho.cutTime I))
    (hxh : x ∉ rho.faultyAt (rho.cutTime I)) {s X : Nat}
    (hm : (⟨rho.ownKey x, s, X⟩ : AC.Vote (Fintype.card V)) ∈
      (Simulation.stateAt S rho hn v I).node.ac.pool s) :
    ∃ k e, Compose.Growing.HVoteAt (simTraceAt S rho hn) (honestKeysAt S rho) (rho.ownKey x) k e ∧
      e.msg = ⟨rho.ownKey x, s, X⟩ ∧ (simTraceAt S rho hn).time k ≤ rho.cutTime I := by
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hpref := hrun.upTo (cutTime_nonneg S rho hv.toStructuralValid I)
  have hy := mem_honest S rho hvh
  have hx := mem_honest S rho hxh
  have hst := upTo_state_cutMap S rho hn hv (le_refl I) hI (rho.ownKey v)
  have hmem : (⟨rho.ownKey x, s, X⟩ : AC.Vote (Fintype.card V)) ∈
      (((simTraceAt S rho hn).upTo (rho.cutTime I)).projAC.state (rho.ownKey v)
        (cutMap S rho hn I)).pool s := by
    rw [Compose.projAC_state hpref.toLocalRun hy, hst,
      ← simTraceAt_state_all S rho hn hv.toStructuralValid v I hI]
    exact hm
  obtain ⟨j, -, e, hvote, he⟩ := Compose.pool_vote_emitted hpref hy _ s _ hmem hx
  rw [RunTrace.upTo_projAC] at hvote
  obtain ⟨ℓ, hcall, hemit⟩ := hvote
  obtain ⟨hle, hcall⟩ := (Trace.upTo_callAt _).1 hcall
  exact ⟨j, e, Compose.Growing.hVoteAt_iff.2 ⟨honestKeysAt_antitone S rho hle hx, ℓ, hcall, hemit⟩,
    he, hle⟩

/-- **A vote object that a validator released, it cast**, at a cut of today's trace at which it was
honest, and not later than it released it. The cut belongs to an event of the validator. -/
theorem released_vote_cast (hv : rho.ExecutionValid) {x : V} {t : Time}
    {m : AC.Vote (Fintype.card V)}
    (h : rho.releases x (voteObj m : Today.Message S E) t) :
    ∃ k e, Compose.Growing.HVoteAt (simTraceAt S rho hn) (honestKeysAt S rho) (rho.ownKey x) k e ∧
      e.msg = m ∧ (simTraceAt S rho hn).time k ≤ t ∧
      ∃ a ev, rho.events[a]? = some ev ∧ ev.node = x ∧ cutMap S rho hn a ≤ k ∧
        k < cutMap S rho hn (a + 1) ∧ (simTraceAt S rho hn).time k = ev.time := by
  rw [simTraceAt_eq]
  obtain ⟨i, hs, hb⟩ := h
  obtain ⟨k, hk, ℓ, hcall, e, he, hem⟩ := released_vote_cut_of S rho hn hv hs
    (fun he => event_honest_zero S rho hv.toStructuralValid he)
    (preNode_releasable_at S rho hn hv.toStructuralValid) hb
  have hl : (simTrace S rho hn).label k ≠ none := by
    rw [hcall.2]
    exact Option.some_ne_none _
  obtain ⟨r, a, ev, -, hev, hlo, hhi, -, hnode, htime, -, -⟩ := simTrace_cut_origin S rho hn hl
  have hxe : ev.node = x := rho.key.symm.injective (hnode.symm.trans hcall.1)
  have hh : x ∉ rho.faultyAt ((simTrace S rho hn).time k) := by
    rw [htime, ← hxe]
    exact hv.honest_only ev (List.mem_of_getElem? hev)
  refine ⟨k, e, Compose.Growing.hVoteAt_iff.2
    ⟨mem_honest S rho hh, ℓ, Compose.projAC_callAt.2 hcall, he⟩, hem, ?_,
    a, ev, hev, hxe, hlo, hhi, htime⟩
  obtain ⟨ei, hei, rfl⟩ := sendsAt_event hs
  have hai : a ≤ i := by
    by_contra h
    have := cutMap_mono S rho hn (show i + 1 ≤ a by omega)
    omega
  rw [htime]
  rcases Nat.lt_or_eq_of_le hai with h | rfl
  · rcases Simulation.keyLe_of_lt S rho hv.toStructuralValid hev hei h with h | ⟨h, -⟩ <;>
      exact h.le
  · cases Option.some.inj (hev.symm.trans hei)
    exact le_rfl

omit hn in
/-- **`Unforged.genuine` today**: of a validator that is honest 2 delays into the slot, an honest
node has admitted only its vote by then. -/
theorem today_genuine (hv : rho.ExecutionValid) (hcoll : ¬ rho.HashCollision) (s : Nat) (x : V)
    (hx : (today S rho c W η).point.HonestAt x ((today S rho c W η).time s 2)) (v : V)
    (hva : v ∈ (today S rho c W η).up s 2) (X : Nat)
    (hX : (x, X) ∈ (today S rho c W η).seen v s 2) : X = (today S rho c W η).vote s x := by
  obtain ⟨hn, hm⟩ := hX
  rw [today_stateAt] at hm
  have h26 := (today S rho c W η).time_mono s (show 2 ≤ 6 by omega)
  have hpos : (0 : Time) ≤ (today S rho c W η).time s 2 - 1 := by
    have h1 : (1 : Time) ≤ ((4 * s + 2 : Nat) : Time) := by
      exact_mod_cast (by omega : 1 ≤ 4 * s + 2)
    have h2 : (1 : Time) ≤ ((4 * s + 2 : Nat) : Time) * E.ΔAC :=
      one_le_mul_of_one_le_of_one_le h1 E.ΔAC_pos
    exact Int.sub_nonneg_of_le h2
  have hcut := cutTime_endCut_le S rho hpos
  set I := (reads rho).endCut ((today S rho c W η).time s 2 - 1)
  have hxh : x ∉ rho.faultyAt (rho.cutTime I) := fun h => hx (rho.faultyAt_mono (by linarith) h)
  have hvh : v ∉ rho.faultyAt (rho.cutTime I) :=
    fun h => hva.1 (rho.faultyAt_mono (by linarith) h)
  obtain ⟨k, e, hk, he, -⟩ := pool_vote_cast S rho hn hv (Nat.findGreatest_le _) hvh hxh hm
  obtain ⟨hhon, ℓ, hcall, hemit⟩ := Compose.Growing.hVoteAt_iff.1 hk
  have hrel : ∃ X' t, rho.releases x (Today.ballot S rho s x X') t := by
    have h := (releasedFrom_iff S rho _ _ _).1 (simTraceAt_vote_released S rho hn hv (rho.ownKey x)
      k _ hhon ⟨ℓ, Compose.projAC_callAt.1 hcall, e, hemit, he⟩)
    have e' : rho.key (rho.ownKey x) = x := rho.key.apply_symm_apply x
    rw [e'] at h
    exact ⟨X, _, h⟩
  obtain ⟨t', hr'⟩ := Classical.epsilon_spec hrel
  obtain ⟨k', e', hk', he', -⟩ := released_vote_cast S rho hn hv hr'
  have heq := (Compose.Growing.one_vote_per_slot_at (simTraceAt_goldilocksRun S rho hn hv)
    (noCollRun_simTraceAt S rho hn hv.toStructuralValid hcoll) hk hk' (by rw [he, he'])).2
  exact congrArg AC.Vote.head (he.symm.trans (heq ▸ he'))

/-! ## No vote is sent before its slot -/

/-- At a state that is reachable from a start with empty pools, every vote of a pool is of a slot
that has begun. Today's library has this for the stock start only, and keeps it private
(`pool_slot_le` in `Lemmas/AC/PoolFacts`). -/
theorem pool_slot_le_from {sp : AC.ACParams} {FGP : Type} {s₀ : AC.ACState sp.n}
    (h₀ : ∀ σ, s₀.pool σ = []) {self : Fin sp.n} {U : Set (AC.Blk sp.n FGP)}
    {A : (AC.goldilocksAC sp FGP).State} {Φ : (AC.goldilocksAC sp FGP).Frm} {t₀ : Time}
    (h : (AC.goldilocksAC sp FGP).ReachableAtFrom s₀ self U A Φ t₀) :
    0 ≤ t₀ ∧ ∀ σ, ∀ x ∈ (A : AC.ACState sp.n).pool σ, x.slot ≤ sp.slot t₀ := by
  induction h with
  | init =>
    refine ⟨le_rfl, fun σ x hx => ?_⟩
    rw [h₀] at hx
    exact (List.not_mem_nil hx).elim
  | @step A Φ Φ' t t' c hr ht hok ih =>
    refine ⟨ih.1.trans ht, fun σ x hx => ?_⟩
    rcases AC.admission_slots sp FGP self A Φ' t' c σ x hx with ⟨hx, -⟩ | hx | hx
    · exact (ih.2 σ x hx).trans (ProtocolBlocks.slot_mono sp ih.1 ht)
    · omega
    · omega

/-- **A vote in the pool of an honest node is of a slot that has begun.** -/
theorem pool_slot_begun (hv : rho.ExecutionValid) (hcoll : ¬ rho.HashCollision) {v : V} {I : Nat}
    (hI : I ≤ rho.events.length) (hvh : v ∉ rho.faultyAt (rho.cutTime I)) {σ : Nat}
    {m : AC.Vote (Fintype.card V)} (hm : m ∈ (Simulation.stateAt S rho hn v I).node.ac.pool σ) :
    (S.params (pubOf E) hn).ts m.slot ≤ rho.cutTime I := by
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hd := cutTime_nonneg S rho hv.toStructuralValid I
  have hacr := Compose.Growing.acRun_upTo hrun
    (noCollRun_simTraceAt S rho hn hv.toStructuralValid hcoll) hd
  have hy := mem_honest S rho hvh
  have hpref := hrun.upTo hd
  have hst : ((simTraceAt S rho hn).projAC.upTo (rho.cutTime I)).state (rho.ownKey v)
      (cutMap S rho hn I) = (Simulation.stateAt S rho hn v I).node.ac := by
    rw [← RunTrace.upTo_projAC, Compose.projAC_state hpref.toLocalRun hy,
      upTo_state_cutMap S rho hn hv (le_refl I) hI,
      ← simTraceAt_state_all S rho hn hv.toStructuralValid v I hI]
  rw [← hst] at hm
  rcases ACTrace.noCall_or_lastCall ((simTraceAt S rho hn).projAC.upTo (rho.cutTime I))
    (rho.ownKey v) (cutMap S rho hn I) with hnone | ⟨j, hj, ℓ, hcj, hnb⟩
  · rw [ACTrace.state_of_noCall _ hnone, hacr.localRun.init _ hy, (hacr.vstart _).pool] at hm
    exact (List.not_mem_nil hm).elim
  · rw [ACTrace.state_of_lastCall _ hcj hj hnb] at hm
    obtain ⟨h0, hslot⟩ := pool_slot_le_from (fun σ => (hacr.vstart _).pool σ)
      (Goldilocks.localRun_reachable hacr.localRun _ hy j ℓ hcj)
    exact ((ProtocolBlocks.ts_le_iff_le_slot _ h0 (m.slot : Int)).2
      (by exact_mod_cast hslot σ m hm)).trans ((Trace.upTo_callAt _).1 hcj).1

/-- The start of a slot, in the words of today's nodes. -/
theorem ts_eq_time (s : Nat) :
    (S.params (pubOf E) hn).ts s = (today S rho c W η).time s 0 := by
  change 4 * E.ΔAC * (s : Int) = ((4 * s + 0 : Nat) : Int) * E.ΔAC
  push_cast
  ring

omit hn in
/-- **`Sends.timely` today**: no honest node sends a vote of a slot before the slot starts. -/
theorem today_timely (hv : rho.ExecutionValid) (hcoll : ¬ rho.HashCollision) (s : Nat)
    (m : Today.Message S E) (x : V) (X : Nat) (v : V) (t : Time)
    (hc : (today S rho c W η).carries m s x X) (hsent : (today S rho c W η).log.sent v m t) :
    (today S rho c W η).time s 0 ≤ t := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc := noCollRun_simTraceAt S rho hn hv.toStructuralValid hcoll
  rw [← ts_eq_time S rho c W η hn]
  rcases hc with rfl | ⟨k, τ, rfl⟩
  · have hsig : rho.signerOf (Today.ballot S rho s x X) = some v :=
      signer_of_releases (k := rho.ownKey x) (r := S.vote.voteRole s) rfl hsent
    have hxv : x = v := by
      have e : rho.signerOf (Today.ballot S rho s x X) = some (rho.key (rho.ownKey x)) := rfl
      have e2 : rho.key (rho.ownKey x) = x := rho.key.apply_symm_apply x
      rw [e, e2] at hsig
      exact Option.some.inj hsig
    subst hxv
    obtain ⟨k, e, hk, he, hkt, -⟩ := released_vote_cast S rho hn hv hsent
    obtain ⟨hhon, ℓ, hcall, hemit⟩ := Compose.Growing.hVoteAt_iff.1 hk
    have hspec := (Compose.Growing.castAt_spec_at hrun hnc hhon ⟨hcall, hemit⟩).2.1
    rw [he] at hspec
    exact ((ProtocolBlocks.ts_le_iff_le_slot _ (hrun.time_nonneg k) (s : Int)).2
      (by exact_mod_cast hspec.le)).trans hkt
  · obtain ⟨i, hs, hrel⟩ := hsent
    obtain ⟨u, hs'⟩ := rho.signed_release_sender hrel rfl
    obtain ⟨hkv, -⟩ := sendsAt_node hs hs'
    have hk : k = rho.ownKey v := by
      rw [hkv]
      exact (rho.key.symm_apply_apply k).symm
    subst hk
    have hpool := released_voteForward_pool S rho hn hv.toStructuralValid hs
      ⟨rho.ownKey x, s, X⟩ hrel
    obtain ⟨ei, hei, rfl⟩ := sendsAt_event hs
    have hi := (List.getElem?_eq_some_iff.mp hei).1
    have hct : rho.cutTime (i + 1) = ei.time := by simp only [Run.cutTime, hei]
    have hvh : v ∉ rho.faultyAt (rho.cutTime (i + 1)) := by
      rw [hct]
      have hnode : ei.node = v := by
        rcases hs with h | ⟨o, h⟩ <;> rw [hei] at h <;>
          exact congrArg Event.node (Option.some.inj h)
      exact hnode ▸ hv.honest_only ei (List.mem_of_getElem? hei)
    exact hct ▸ pool_slot_begun S rho hn hv hcoll (Nat.succ_le_of_lt hi) hvh hpool

/-! ## A vote that arrives is admitted -/

omit [Fintype V] [DecidableEq V] in
/-- A delivery replays every vote that it visits as a call of the node, at the delivery's time. -/
theorem deliverSeq_message {sp : AC.ACParams} {binding : VoteBinding} {pr : Nat → Fin sp.n}
    {tr : GoldilocksTrace sp} {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
    {hs : List (Header Info × Nat)} {y : Fin sp.n} {t : Time} {m : AC.Vote sp.n}
    {os : List (Wire sp.n binding)} {j j' : Nat} (h : DeliverSeq pr tr dg hs y t os j j') :
    j ≤ j' ∧ ∀ o ∈ os, canonEvent sp hs o = some (.message m) →
      ∃ k, j ≤ k ∧ k < j' ∧ tr.projAC.ProcessAt y k m ∧ tr.time k = t := by
  induction h with
  | nil j => exact ⟨le_rfl, fun o ho => (List.not_mem_nil ho).elim⟩
  | @event o₀ os j j' e hce hg hrest ih =>
    obtain ⟨hle, ih⟩ := ih
    refine ⟨(Nat.le_add_right _ _).trans hle, fun o ho hcan => ?_⟩
    rcases List.mem_cons.1 ho with rfl | ho
    · obtain rfl : e = .message m := Option.some.inj (hce.symm.trans hcan)
      have hcs : (Node.exec pr dg y (tr.state y j) t (.message m)).2 =
          [(Node.acCall y (tr.state y j) t (.message m)).2] := rfl
      obtain ⟨-, hk, -⟩ := hg
      have h0 := hk 0 (by rw [hcs]; exact Nat.one_pos)
      rw [hcs] at hle
      refine ⟨j, le_rfl, hle, ⟨⟨.message m, _, _⟩, Compose.projAC_callAt.2 ⟨h0.1, h0.2.2.2.2⟩,
        Or.inl rfl⟩, h0.2.1⟩
    · obtain ⟨k, hk1, hk2, hp, ht⟩ := ih o ho hcan
      exact ⟨k, (Nat.le_add_right _ _).trans hk1, hk2, hp, ht⟩
  | @drop o₀ os j j' hce hrest ih =>
    refine ⟨ih.1, fun o ho hcan => ?_⟩
    rcases List.mem_cons.1 ho with rfl | ho
    · rw [hce] at hcan
      cases hcan
    · exact ih.2 o ho hcan
  | @noCut o₀ os j j' e hce hnil hrest ih =>
    refine ⟨ih.1, fun o ho hcan => ?_⟩
    rcases List.mem_cons.1 ho with rfl | ho
    · obtain rfl : e = .message m := Option.some.inj (hce.symm.trans hcan)
      cases hnil
    · exact ih.2 o ho hcan

/-- **A node that gets a vote, as it is or in an envelope, calls its handler for it**, at a cut of
today's trace within that delivery. -/
theorem received_vote_processAt (hv : rho.ExecutionValid) {i : Nat} {v : V}
    {o : Today.Message S E} {u : Time} (he : rho.events[i]? = some (.deliver v o u))
    {m : AC.Vote (Fintype.card V)}
    (ho : o = voteObj m ∨ ∃ (k : Fin (Fintype.card V)) (τ : Time),
      o = .mk (.signed k .poll) (.data (.voteForward τ (encodeVote m))) [voteObj m]) :
    ∃ k, cutMap S rho hn i ≤ k ∧ k < cutMap S rho hn (i + 1) ∧
      (simTraceAt S rho hn).projAC.ProcessAt (rho.ownKey v) k m ∧
      (simTraceAt S rho hn).time k = u := by
  have hseq := (simTraceAt_simulates S rho hn hv).deliver v i o u he
  have hmem : (voteObj m : Today.Message S E) ∈
      delivered (Model.digests rho.hash o) (Simulation.stateAt S rho hn v i) o := by
    rcases ho with rfl | ⟨k, τ, rfl⟩
    · have h : delivered (sp := S.params (pubOf E) hn) (binding := S.vote)
          (Model.digests rho.hash (voteObj m : Today.Message S E))
          (Simulation.stateAt S rho hn v i) (voteObj m) = [voteObj m] :=
        delivered_of_carried_eq_nil _ _ rfl
      exact h.symm ▸ List.mem_singleton_self _
    · exact carried_subset_delivered_self _ (not_refuses_of_data _ rfl)
        (List.mem_singleton_self _)
  obtain ⟨k, h1, h2, h3, h4⟩ := (deliverSeq_message hseq).2 _ hmem
    (canonEvent_voteObj (sp := S.params (pubOf E) hn) (binding := S.vote) _ m)
  exact ⟨k, h1, h2, h3, h4⟩

end Today

/-- **Nobody speaks for an honest validator today.** -/
theorem todayUnforged : TodayUnforged := by
  intro V _ _ E S rho c W η hs hf hc
  have hv : rho.ExecutionValid := ⟨hs, hf⟩
  exact ⟨today_received S rho c W η hv, today_genuine S rho c W η hv hc⟩

end Consensus.Layers.Slots
end
