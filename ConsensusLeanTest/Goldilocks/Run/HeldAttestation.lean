module
public import ConsensusLean.Instances.Goldilocks.Spec.Engine.Node
@[expose] public section

/-! # A finality attestation whose release is delayed

A run's release schedule may refuse to publish an attestation at the time a Goldilocks node signs
it. These theorems say, for every state of the node (`AsChainShape.State`), what then happens:

* `signing_held`: the attestation waits in `held`. It is in neither the node's own pool nor the
  published batch.
* `held_before_tick`, `held_released`: a later poll publishes it only after the node's tick step
  of that time and when the schedule allows it. That poll adds it to the pool and empties `held`.
* `propose_ignores_held`: a proposal made meanwhile does not carry it.
* `signing_released`: with the release allowed, the signing poll publishes it at once. -/

namespace Consensus.Goldilocks.AsChainShape.Test.HeldAttestation

open AC (ACParams)

variable {sp : ACParams} {binding : VoteBinding} {st : State sp binding} {t : Time}
  {release : Fin sp.n → Time → Bool}

/-- The poll of `st` signs `a`, with `Λ` the new record. -/
def Signs (st : State sp binding) (a : FG.Att sp.n) (Λ : FG.Record) : Prop :=
  st.fgDue = true ∧ ∃ C, (Node.acToFG st.node st.now).2.2 = some C ∧
    st.node.fg.attest st.node.record st.self C = some (a, Λ)

/-- Release refused at the signing poll: the attestation is held, the pool is unchanged, and the
batch is the one of a poll that signs nothing. -/
theorem signing_held {a : FG.Att sp.n} {Λ : FG.Record} (hs : Signs st a Λ)
    (hr : release st.self st.now = false) :
    let r := pollBatch st t release
    r.1.held = st.held ++ [a] ∧ r.1.node.fg = st.node.fg ∧
      r.2 = (pollBatch { st with fgDue := false } t release).2 := by
  obtain ⟨hd, C, hC, ha⟩ := hs
  have hu : fgUpdate st release = { st with
      node := { (Node.acToFG st.node st.now).1 with record := Λ }
      fgDue := false
      held := st.held ++ [a] } := by
    unfold fgUpdate NodeAsChainShape.fgUpdate
    simp only [nodeAdapter, hC]
    erw [ha]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
  unfold pollBatch
  simp only [hr, Bool.false_and, Bool.false_eq_true, ↓reduceIte, poll, hd, hu]
  cases st.outbox <;> exact ⟨rfl, rfl, rfl⟩

/-- Release allowed at the signing poll of a node with an empty outbox: the attestation is
published at once and nothing more is held. -/
theorem signing_released {a : FG.Att sp.n} {Λ : FG.Record} (hs : Signs st a Λ)
    (hr : release st.self st.now = true) (ht : st.ticked = false) (ho : st.outbox = []) :
    let r := pollBatch st t release
    r.1.held = st.held ∧ a ∈ r.1.node.fg.atts ∧ (.att (encodeAtt a), []) ∈ r.2 := by
  obtain ⟨hd, C, hC, ha⟩ := hs
  have hu : fgUpdate st release = { st with
      node := (Node.onAttestation { (Node.acToFG st.node st.now).1 with record := Λ } a).1
      fgDue := false
      outbox := [.att (encodeAtt a)] } := by
    unfold fgUpdate NodeAsChainShape.fgUpdate
    simp only [nodeAdapter, hC]
    erw [ha]
    simp only [hr, ↓reduceIte, ho, List.nil_append]
  unfold pollBatch
  simp only [hr, ht, Bool.and_false, Bool.false_eq_true, ↓reduceIte, poll, hd, hu]
  refine ⟨trivial, ?_, by simp⟩
  change a ∈ (Store.onAttestation _ a).atts
  unfold Store.onAttestation
  split_ifs with h <;> simp [h]

/-- Before the node's tick step of the current time, no poll publishes a held attestation. -/
theorem held_before_tick (hd : st.fgDue = false) (ht : st.ticked = false) :
    let r := pollBatch st t release
    r.1.held = st.held ∧ r.1.node = st.node ∧
      r.2 = (pollBatch { st with held := [] } t release).2 := by
  unfold pollBatch
  simp only [ht, Bool.and_false, Bool.false_eq_true, ↓reduceIte, poll, hd]
  cases st.outbox <;> exact ⟨rfl, rfl, rfl⟩

/-- After the tick step, the first poll at which the schedule allows it publishes every held
attestation, adds each to the pool and holds none. -/
theorem held_released (hd : st.fgDue = false) (ht : st.ticked = true)
    (hr : release st.self st.now = true) :
    let r := pollBatch st t release
    r.1.held = [] ∧ ∀ a ∈ st.held,
      a ∈ r.1.node.fg.atts ∧ (.att (encodeAtt a), []) ∈ r.2 := by
  have hn : (pollBatch st t release).1.node =
      st.held.foldl (fun n a => (Node.onAttestation n a).1) st.node := by
    unfold pollBatch
    simp only [hr, ht, Bool.and_self, ↓reduceIte, poll, hd, Bool.false_eq_true]
    cases st.outbox <;> rfl
  have hmem : ∀ (l : List (FG.Att sp.n)) (n : NodeState (goldilocksNode sp)) (a : FG.Att sp.n),
      a ∈ l ∨ a ∈ n.fg.atts →
        a ∈ (l.foldl (fun n a => (Node.onAttestation n a).1) n).fg.atts := by
    intro l
    induction l with
    | nil => intro n a h; simpa using h
    | cons b l ih =>
      intro n a h
      refine ih _ a ?_
      have hon : b ∈ (n.fg.onAttestation b).atts ∧
          (a ∈ n.fg.atts → a ∈ (n.fg.onAttestation b).atts) := by
        unfold Store.onAttestation
        split_ifs with hb <;> simp_all
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inr hon.1
        · exact Or.inl h
      · exact Or.inr (hon.2 h)
  refine ⟨?_, fun a ha => ⟨?_, ?_⟩⟩
  · unfold pollBatch
    simp only [hr, ht, Bool.and_self, ↓reduceIte, poll, hd, Bool.false_eq_true]
    cases st.outbox <;> rfl
  · dsimp only
    rw [hn]
    exact hmem _ _ _ (Or.inl ha)
  · unfold pollBatch
    simp only [hr, ht, Bool.and_self, ↓reduceIte, List.mem_append, List.mem_map]
    exact Or.inr ⟨a, ha, rfl⟩

/-- What a node proposes does not depend on the attestations it holds. -/
theorem propose_ignores_held (s : Nat) (l : List (FG.Att sp.n)) :
    (propose { st with held := l } s).2 = (propose st s).2 := by
  unfold propose NodeAsChainShape.propose
  cases h : (Node.acProposal st.node st.now).2.2 <;> simp only [nodeAdapter, h]

end Consensus.Goldilocks.AsChainShape.Test.HeldAttestation

end
