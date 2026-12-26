module
public import ConsensusLeanTest.Layers.Slots.Today
import ConsensusLean.Lemmas.Model.Accepted
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Invented
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.VoteForwardRelease

public section

/-! # Today's nodes owe what the map asks: the proofs so far

Clause by clause, what `TodaySends` and `TodayUnforged` ask of a run of today's engine.

Proved here, of `Sends`: no message of today's forms is slow (`today_fastVotes`,
`today_fastBlocks`, `today_fastProposals`), a proposer is honest and sends a wrapper at the start of
its slot (`today_proposes`), and what is in a pool was sent on (`today_forwards`). Of `Unforged`:
nobody receives a message of an honest node before it is sent (`today_received`), which holds for
any protocol of the execution model (`releases_before`).

Open: `casts`, `admits`, `timely`, `takes` and `hands` of `Sends`, `genuine` of `Unforged`, and
`TodayProposes`. -/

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
  · exact ⟨k, .poll, by rw [h]; rfl⟩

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
  obtain ⟨hn, k, τ, parent, B, -, rfl⟩ := h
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

end Today

end Consensus.Layers.Slots
end
