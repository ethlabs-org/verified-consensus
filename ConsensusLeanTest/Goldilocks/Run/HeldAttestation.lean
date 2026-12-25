module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Reach
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
public import ConsensusLean.Instances.Goldilocks.Milestones.AsChainShape
@[expose] public section

/-! # A finality attestation whose release is delayed

A run's release schedule may refuse to publish an attestation at the time a Goldilocks node signs
it. These theorems say, for every state of the node (`AsChainShape.State`), what then happens:

* `signing_held`: the attestation waits in `held`. It is in neither the node's own pool nor the
  published batch.
* `held_kept`, `held_released`: a later poll publishes it only after the node's tick step of that
  time and when the schedule allows it. That poll adds it to the pool and empties `held`.
* `propose_ignores_held`: a proposal made meanwhile does not carry it.
* `signing_released`: with the release allowed, the signing poll publishes it at once.

A node signs only in the poll after its tick step, so `ticked` is true there. `signer_signs` gives
a state in which it does. -/

namespace Consensus.Goldilocks.AsChainShape.Test.HeldAttestation

open AC (ACParams ACState)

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

/-- Before the node's tick step of the current time, or when the schedule refuses, a poll that
signs nothing keeps every held attestation: the pool is unchanged and the batch is the one of a
node that holds none. -/
theorem held_kept (hd : st.fgDue = false) (h : (release st.self st.now && st.ticked) = false) :
    let r := pollBatch st t release
    r.1.held = st.held ∧ r.1.node = st.node ∧
      r.2 = (pollBatch { st with held := [] } t release).2 := by
  unfold pollBatch
  simp only [h, Bool.false_eq_true, ↓reduceIte, poll, hd]
  cases st.outbox <;> exact ⟨rfl, rfl, rfl⟩

private theorem mem_onAttestation (n : NodeState (goldilocksNode sp)) (a b : FG.Att sp.n) :
    b ∈ (Node.onAttestation n a).1.fg.atts ↔ b = a ∨ b ∈ n.fg.atts := by
  change b ∈ (n.fg.onAttestation a).atts ↔ _
  unfold Store.onAttestation
  split_ifs with h
  · exact ⟨Or.inr, fun h' => h'.elim (fun e => e ▸ h) id⟩
  · simp [or_comm]

private theorem fold_eq (l : List (FG.Att sp.n)) (n : NodeState (goldilocksNode sp)) :
    ∃ L, l.foldl (fun n a => (Node.onAttestation n a).1) n =
      { n with fg := { n.fg with atts := L } } ∧ ∀ a, a ∈ l ∨ a ∈ n.fg.atts → a ∈ L := by
  induction l generalizing n with
  | nil => exact ⟨n.fg.atts, rfl, fun a h => by simpa using h⟩
  | cons b l ih =>
    obtain ⟨L, h, hL⟩ := ih (Node.onAttestation n b).1
    refine ⟨L, ?_, fun a ha => hL a ?_⟩
    · rw [List.foldl_cons, h]
      change { n with fg := { n.fg.onAttestation b with atts := L } } = _
      unfold Store.onAttestation
      split_ifs <;> rfl
    · rw [mem_onAttestation]
      rcases ha with ha | ha
      · rcases List.mem_cons.1 ha with rfl | ha
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ha
      · exact Or.inr (Or.inr ha)

/-- With the release allowed, the FG update holds nothing more and keeps the pool. -/
private theorem fgUpdate_released (st : State sp binding)
    (hr : release st.self st.now = true) : (fgUpdate st release).held = st.held ∧
      ∀ a ∈ st.node.fg.atts, a ∈ (fgUpdate st release).node.fg.atts := by
  rw [fgUpdate_eq st release]
  dsimp only
  split
  · exact ⟨rfl, fun _ h => h⟩
  · split
    · exact ⟨rfl, fun _ h => h⟩
    · rw [ite_eq_left hr]
      exact ⟨rfl, fun a h => (mem_onAttestation _ _ _).2 (Or.inr h)⟩

/-- A poll keeps the queue, the node and the first body of the state after its FG update. -/
private theorem poll_spec (st : State sp binding) (st₁ : State sp binding)
    (h : st₁ = if st.fgDue then fgUpdate st release else st) :
    (poll st t release).1.held = st₁.held ∧ (poll st t release).1.node = st₁.node ∧
      ∀ b, st₁.outbox = [b] → (b, []) ∈ (poll st t release).2.toList := by
  unfold poll
  dsimp only
  rw [← h]
  split
  · next h => exact ⟨rfl, rfl, fun b hb => by rw [h] at hb; cases hb⟩
  · next h => exact ⟨rfl, rfl, fun b hb => by rw [h] at hb; cases hb; simp⟩

/-- The state that a releasing poll starts from. -/
private noncomputable def flushed (st : State sp binding) : State sp binding :=
  { st with held := [], node := st.held.foldl (fun n a => (Node.onAttestation n a).1) st.node }

private theorem pollBatch_flush (ht : st.ticked = true) (hr : release st.self st.now = true) :
    pollBatch st t release = ((poll (flushed st) t release).1,
      (poll (flushed st) t release).2.toList ++ (st.forwards.map fun p => (.forward p.1, p.2)) ++
        (st.voteForwards.map fun p => (.voteForward p.1 (encodeVote p.2.1), [p.2.2])) ++
        (st.held.map fun a => (.att (encodeAtt a), []))) := by
  unfold pollBatch flushed
  simp only [hr, ht, Bool.and_self, ↓reduceIte]

/-- After the tick step, the first poll at which the schedule allows it publishes every held
attestation, adds each to the pool and holds none, also if it signs a new one. -/
theorem held_released (ht : st.ticked = true) (hr : release st.self st.now = true) :
    let r := pollBatch st t release
    r.1.held = [] ∧ ∀ a ∈ st.held,
      a ∈ r.1.node.fg.atts ∧ (.att (encodeAtt a), []) ∈ r.2 := by
  dsimp only
  rw [pollBatch_flush ht hr]
  obtain ⟨L, hL, hm⟩ := fold_eq st.held st.node
  have hf : ∀ a ∈ st.held, a ∈ (flushed st).node.fg.atts := fun a ha => by
    unfold flushed
    dsimp only
    rw [hL]
    exact hm a (Or.inl ha)
  obtain ⟨h1, h2, -⟩ := poll_spec (t := t) (release := release) (flushed st) _ rfl
  obtain ⟨u1, u2⟩ := fgUpdate_released (release := release) (flushed st) hr
  refine ⟨?_, fun a ha => ⟨?_, List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩)⟩⟩
  · dsimp only
    rw [h1]
    split
    · exact u1
    · rfl
  · dsimp only
    rw [h2]
    split
    · exact u2 a (hf a ha)
    · exact hf a ha

/-- Release allowed at the signing poll of a node with an empty outbox: the attestation is
published at once, is in the pool, and nothing is held. -/
theorem signing_released {a : FG.Att sp.n} {Λ : FG.Record} (hs : Signs st a Λ)
    (hr : release st.self st.now = true) (ht : st.ticked = true) (ho : st.outbox = []) :
    let r := pollBatch st t release
    r.1.held = [] ∧ a ∈ r.1.node.fg.atts ∧ (.att (encodeAtt a), []) ∈ r.2 := by
  refine ⟨(held_released ht hr).1, ?_⟩
  obtain ⟨hd, C, hC, ha⟩ := hs
  obtain ⟨L, hL, -⟩ := fold_eq st.held st.node
  have hC' : (Node.acToFG (flushed st).node (flushed st).now).2.2 = some C := by
    unfold flushed
    dsimp only
    rw [hL]
    exact hC
  have ha' : (Node.acToFG (flushed st).node (flushed st).now).1.fg.attest
      (Node.acToFG (flushed st).node (flushed st).now).1.record (flushed st).self C =
        some (a, Λ) := by
    unfold flushed
    dsimp only
    rw [hL]
    exact ha
  have hr' : release (flushed st).self (flushed st).now = true := hr
  have ho' : (flushed st).outbox = [] := ho
  have hu := fgUpdate_eq (flushed st) release
  simp only [hC', ha', hr', ho', ↓reduceIte, List.nil_append] at hu
  dsimp only
  rw [pollBatch_flush ht hr]
  obtain ⟨-, h2, h3⟩ := poll_spec (t := t) (release := release) (flushed st) _
    (ite_eq_left (show (flushed st).fgDue = true from hd)).symm
  refine ⟨?_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (h3 _ (by rw [hu]))))⟩
  dsimp only
  rw [h2, hu]
  exact (mem_onAttestation _ _ _).2 (Or.inl rfl)

/-- What a node proposes does not depend on the attestations it holds. -/
theorem propose_ignores_held (s : Nat) (l : List (FG.Att sp.n)) :
    (propose { st with held := l } s).2 = (propose st s).2 := by
  unfold propose NodeAsChainShape.propose
  cases h : (Node.acProposal st.node st.now).2.2 <;> simp only [nodeAdapter, h]

/-! ## A state in which the node signs -/

/-- Validator `y` after its tick step of time `0`, with a fast lock on genesis and nothing
signed yet. -/
noncomputable def signer (sp : ACParams) (binding : VoteBinding) (y : Fin sp.n) :
    State sp binding where
  self := y
  node := Node.initWith (goldilocksNode sp)
    { ACState.initial sp.genesisRoot with locks := {⟨sp.genesisRoot, 0, true, 0⟩} }
  now := 0
  outbox := []
  relayBuf := []
  fgDue := true
  ticked := true

/-- The premise `Signs` can be met: `signer` attests to genesis. -/
theorem signer_signs (y : Fin sp.n) : ∃ a Λ, Signs (signer sp binding y) a Λ := by
  classical
  set N := Node.initWith (goldilocksNode sp)
    { ACState.initial sp.genesisRoot with locks := {⟨sp.genesisRoot, 0, true, 0⟩} } with hN
  set G := sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload with hG
  have hT : (Node.frame N).tree = {G} := Compose.init_initialFrame.1
  have hΦ : FrameOK (Node.frame N) := Store.frame_realization _ _ _ _ .refl
  have hGm : G ∈ (Node.frame N).tree := by rw [hT]; rfl
  have hv : G ∈ (Node.frame N).viableTree (Node.frame N).tree :=
    ⟨hGm, .refl, G, hGm, ⟨hGm.1, .refl, Or.inl le_rfl⟩, .refl⟩
  have hs : sp.slot 0 = 0 := by simpa using ProtocolBlocks.slot_eq sp (le_refl (0 : Time))
  have hc : (Node.acToFG N 0).2.2 = some G := by
    change (AC.acToFG sp N.ac (Node.frame N) 0).2 = some G
    have hva := AC.viableAncestor_self hΦ hGm (Or.inl hv)
    have hS : AC.toFGCandidates sp N.ac (Node.frame N) 0 = {G} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hv, ⟨sp.genesisRoot, 0, true, 0⟩,
        ⟨_, rfl, G, hGm, rfl, hs.le, by rw [hva]; rfl⟩, rfl, rfl,
        by rw [hs]; exact Nat.zero_le _⟩, ?_⟩
      exact fun B hB => by simpa [hT] using hB.1.1
    obtain ⟨D, hD⟩ := AC.exists_deepest (S := {G}) hΦ (Set.singleton_subset_iff.2 hGm) ⟨G, rfl⟩
    obtain rfl : D = G := (AC.deepest_mem hD).1
    unfold AC.acToFG
    rw [ite_eq_right (not_not.2 (show AC.joined sp N.ac 0 from bot_le))]
    exact AC.fgSource_of_fast hΦ (hS ▸ hD)
  exact ⟨_, _, rfl, G, hc, rfl⟩

end Consensus.Goldilocks.AsChainShape.Test.HeldAttestation

end
