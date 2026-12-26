module
public import ConsensusLeanTest.Layers.Slots.Today
import ConsensusLean.Lemmas.Model.Accepted
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # Today's nodes owe what the map asks: the proofs so far

Clause by clause, what `TodaySends` and `TodayUnforged` ask of a run of today's engine.

Proved here: no message of today's forms is slow (`today_fastVotes`, `today_fastBlocks`,
`today_fastProposals`), a proposer is honest and sends a wrapper at the start of its slot
(`today_proposes`), and nobody receives a message of an honest node before it is sent
(`today_received`). The last one holds for any protocol of the execution model
(`releases_before`): it is what the absence of forged signatures says of an object that its sender
signed. -/

namespace Consensus.Layers.Slots

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape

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

end Today

end Consensus.Layers.Slots
end
