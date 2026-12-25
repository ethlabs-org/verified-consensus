module
public import ConsensusLean.Lemmas.Model.Causal
public import ConsensusLean.Lemmas.Model.View
public import ConsensusLean.Spec.Correct

public section

/-! # What the outage runs use of a protocol

The runs of `Proofs/RegimesRealizable/LateOutage` have one committee and one leader (`CanLead`).
They need two facts of a protocol: a ready leader releases a message of its own at the start of its
slot (`LeadersSend`), and a node reads only transactions of leaders' messages that it has seen
(`ReadsLeaders`). -/

namespace Consensus.Outages

open Model Blocks

variable {O : OutputSchema} {F : ProtocolFamily O}

/-- A leader that is ready at the start of its slot releases an ordinary signed message of its own
then, and at no other time. -/
abbrev LeadersSend (L : Leaders F) (K : Advert) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ {E : Env V} (rho : Model.Run F E), rho.ExecutionValid → ¬ rho.HashCollision →
    ∀ (n : Slot) (k : Fin (Fintype.card V)), 0 < n → rho.sel (L.role (pubOf E) n) = {k} →
      let t := (L.grid (pubOf E)).slotTime n
      0 ≤ t → t ≤ rho.horizon → rho.point.Ready (delays rho K.params.catchUp) (rho.key k) t →
        ∃ o, rho.releases (rho.key k) o t ∧ rho.signerOf o = some (rho.key k) ∧
          ¬ (protoOf F E).slow o ∧ ∀ s, rho.releases (rho.key k) o s → s = t

/-- Every transaction in an honest read comes from a leader's message that the reader has seen, and
some node had it when the leader released that message. -/
abbrev ReadsLeaders (L : Leaders F) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ {E : Env V} (rho : Model.Run F E), rho.ExecutionValid → rho.Causal → ∀ g v i,
    i ≤ rho.events.length → rho.point.HonestAt v (rho.cutTime i) → ∀ x ∈ rho.readIdx g v i,
      ∃ o ∈ rho.ViewIdx v i, ∃ n, ∃ k ∈ rho.sel (L.role (pubOf E) n),
        rho.signerOf o = some (rho.key k) ∧ ∀ t, rho.releases (rho.key k) o t →
          ∃ u s, 0 ≤ s ∧ s ≤ t ∧ x ∈ rho.inbox u s

/-- One committee at all times, and for every validator a selection in which it leads all slots. -/
abbrev CanLead (L : Leaders F) (pub : Public) : Prop :=
  ∃ D : Finset (Fin pub.n), ∀ q, ∃ sel, (F pub).SelAdmits sel ∧
    (∀ n, sel (L.role pub n) = {q}) ∧ ∀ t, ((F pub).participationRole t).elim Finset.univ sel = D

/-- What is in a mempool arrived in time. -/
theorem mem_mempool {V : Type} {inbox : V → Time → List Tx} {v : V} {t : Time} {x : Tx}
    (h : x ∈ mempool inbox v t) : ∃ s, 0 ≤ s ∧ s ≤ t ∧ x ∈ inbox v s := by
  unfold mempool at h
  split at h
  · cases h
  obtain ⟨s, hs, hx⟩ := List.mem_flatMap.1 h
  obtain ⟨m, hm, rfl⟩ : ∃ m ∈ List.range (t.toNat + 1), s = (m : Time) := by simpa using hs
  refine ⟨m, Int.natCast_nonneg m, ?_, hx⟩
  have := List.mem_range.1 hm
  dsimp only [Time] at *
  omega

end Consensus.Outages
end
