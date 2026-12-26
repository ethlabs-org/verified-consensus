module
public import ConsensusLeanTest.Layers.Slots.TodayRunObligations
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Trees

public section

/-! # The blocks of a run of today's engine

The store of a node that is honest is one that today's handlers reach (`reachable`), and among the
blocks of all these stores a root names one block (`coherent`). So `Below` is an order (`ordered`),
which is ancestry in any store that has the upper block (`below_iff`), and all stores agree on the
chain state of a block (`chain_eq`).

A name of a block that no honest node held has only itself and genesis below it, and the chain state
of genesis (`Unknown`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Goldilocks.Store ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V}

/-! ## Stores of honest nodes -/

/-- The store of an honest node is one that today's handlers reach. -/
theorem reachable (hc : Clean S rho) {y : Fin (Fintype.card V)} {i : Nat} {t : Time} (h0 : 0 ≤ t)
    (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t) (h2 : y ∈ honestKeysAt S rho t) :
    ((simTraceAt S rho hn).state y i).fg.Reachable
      (goldilocksNode (params (E := E) S hn)).genesisPayload :=
  Goldilocks.Healing.Growing.fg_reachable_at
    (simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩) h0 h1 h2

/-- Among the blocks that honest nodes held, a root names one block, and slots grow. -/
theorem coherent (hc : Clean S rho) : Coherent (held S rho hn) :=
  Compose.Growing.honest_blocks_coherent_local
    (simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩).toLocalRun
    (noCollRun_simTraceAt S rho hn hc.valid hc.digests)

/-- A store that today's handlers reach, with blocks of the run only. -/
private structure Good (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (st : Store (params (E := E) S hn).toParams (AC.Payload _)) :
    Prop where
  reachable : st.Reachable (goldilocksNode (params (E := E) S hn)).genesisPayload
  sub : st.tree ⊆ held S rho hn

private theorem good (hc : Clean S rho) {y : Fin (Fintype.card V)} {i : Nat} {t : Time}
    (h0 : 0 ≤ t) (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t)
    (h2 : y ∈ honestKeysAt S rho t) : Good S rho hn ((simTraceAt S rho hn).state y i).fg :=
  ⟨reachable hc h0 h1 h2, fun _ hB => ⟨y, i, t, h0, h1, h2, hB⟩⟩

/-- Every block of the run is in such a store. -/
private theorem store (hc : Clean S rho) {A : Blk (params (E := E) S hn)}
    (hA : A ∈ held S rho hn) : ∃ st, Good S rho hn st ∧ A ∈ st.tree := by
  obtain ⟨y, i, t, h0, h1, h2, hB⟩ := hA
  exact ⟨_, good hc h0 h1 h2, hB⟩

private theorem Good.state (hc : Clean S rho)
    {st : Store (params (E := E) S hn).toParams (AC.Payload _)} (hs : Good S rho hn st)
    {a : Name S rho hn} {A : Blk (params (E := E) S hn)} (hA : A ∈ st.tree)
    (e : A.root = a.root) : chain S rho hn a = st.σ A.root := by
  have hex : ∃ st : Store (params (E := E) S hn).toParams (AC.Payload _), (∃ y i t, 0 ≤ t ∧
      (∀ k < i, (simTraceAt S rho hn).time k ≤ t) ∧ y ∈ honestKeysAt S rho t ∧
        st = ((simTraceAt S rho hn).state y i).fg) ∧ ∃ A ∈ st.tree, A.root = a.root := by
    obtain ⟨y, i, t, h0, h1, h2, hB⟩ := hs.sub hA
    exact ⟨_, ⟨y, i, t, h0, h1, h2, rfl⟩, A, hB, e⟩
  refine (dite_eq_left hex).trans ?_
  obtain ⟨⟨y, i, t, h0, h1, h2, hst⟩, B, hB, hr⟩ := hex.choose_spec
  have g : Good S rho hn hex.choose := hst ▸ good hc h0 h1 h2
  obtain rfl : B = A := (coherent hc).1 (g.sub hB) (hs.sub hA) (hr.trans e.symm)
  exact (congrArg hex.choose.σ hr.symm).trans
    (σ_eq_of_mem g.reachable hs.reachable (coherent hc).1 g.sub hs.sub hB hA)

/-- **All honest nodes that have a block agree on its chain state.** -/
theorem chain_eq (hc : Clean S rho) {y : Fin (Fintype.card V)} {i : Nat} {t : Time} (h0 : 0 ≤ t)
    (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t) (h2 : y ∈ honestKeysAt S rho t)
    {A : Blk (params (E := E) S hn)} (hA : A ∈ ((simTraceAt S rho hn).state y i).fg.tree) :
    chain S rho hn ⟨A.root⟩ = ((simTraceAt S rho hn).state y i).fg.σ A.root :=
  (good hc h0 h1 h2).state hc hA rfl

/-! ## The order -/

private theorem Good.below (hc : Clean S rho)
    {st : Store (params (E := E) S hn).toParams (AC.Payload _)} (hs : Good S rho hn st)
    {a b : Name S rho hn} {B : Blk (params (E := E) S hn)} (hB : B ∈ st.tree)
    (e : B.root = b.root) :
    Below S rho hn a b ↔ ∃ A ∈ st.tree, A.root = a.root ∧ st.Anc A B := by
  obtain ⟨-, -, hg, hall⟩ := accepted_tree _ _ _ _ hs.reachable
  refine ⟨?_, fun ⟨A, hA, hr, h⟩ => .inr (.inr ⟨A, B, ⟨hs.sub hA, hr⟩, ⟨hs.sub hB, e⟩,
    h.mono hs.sub⟩)⟩
  rintro (rfl | h | ⟨A, B', ⟨-, hr⟩, ⟨hB', e'⟩, h⟩)
  · exact ⟨B, hB, e, .refl⟩
  · exact ⟨_, hg, h.symm, hall B hB⟩
  · obtain rfl : B' = B := (coherent hc).1 hB' (hs.sub hB) (e'.trans e.symm)
    have h := anc_of_anc_universe hs.reachable (coherent hc) hs.sub h hB
    refine ⟨A, ?_, hr, h⟩
    by_cases hAB : A = B'
    · exact hAB ▸ hB
    · exact (h.mem hAB).1

/-- **Below a block that an honest node has, the order is ancestry in its store.** -/
theorem below_iff (hc : Clean S rho) {y : Fin (Fintype.card V)} {i : Nat} {t : Time} (h0 : 0 ≤ t)
    (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t) (h2 : y ∈ honestKeysAt S rho t)
    {a : Name S rho hn} {B : Blk (params (E := E) S hn)}
    (hB : B ∈ ((simTraceAt S rho hn).state y i).fg.tree) :
    Below S rho hn a ⟨B.root⟩ ↔ ∃ A ∈ ((simTraceAt S rho hn).state y i).fg.tree,
      A.root = a.root ∧ ((simTraceAt S rho hn).state y i).fg.Anc A B :=
  (good hc h0 h1 h2).below hc hB rfl

/-- No honest node held a block of this name. -/
private def Unknown (a : Name S rho hn) : Prop := ¬ ∃ A, Is S rho hn a A

private theorem known_or (hc : Clean S rho) (a : Name S rho hn) :
    (∃ st, Good S rho hn st ∧ ∃ A ∈ st.tree, A.root = a.root) ∨ Unknown a := by
  by_cases h : ∃ A, Is S rho hn a A
  · obtain ⟨A, hA, e⟩ := h
    obtain ⟨st, hs, hA⟩ := store hc hA
    exact .inl ⟨st, hs, A, hA, e⟩
  · exact .inr h

private theorem Unknown.below {a b : Name S rho hn} (hb : Unknown b)
    (h : Below S rho hn a b) : a = b ∨ a = ⟨S.genesisRoot⟩ := by
  rcases h with h | h | ⟨_, B, _, hB, _⟩
  · exact .inl h
  · exact .inr (Name.ext h)
  · exact absurd ⟨B, hB⟩ hb

private theorem Unknown.chain {a : Name S rho hn} (ha : Unknown a) :
    chain S rho hn a = FG.ChainState.init (params (E := E) S hn).toParams.fg := by
  refine dite_eq_right ?_
  rintro ⟨_, ⟨y, i, t, h0, h1, h2, rfl⟩, A, hA, e⟩
  exact ha ⟨A, ⟨y, i, t, h0, h1, h2, hA⟩, e⟩

/-- A block of a store with the root of genesis is genesis. -/
private theorem Good.genesis (hc : Clean S rho)
    {st : Store (params (E := E) S hn).toParams (AC.Payload _)} (hs : Good S rho hn st)
    {A : Blk (params (E := E) S hn)} (hA : A ∈ st.tree) (e : A.root = S.genesisRoot) :
    A = (params (E := E) S hn).toParams.genesisBlock
      (goldilocksNode (params (E := E) S hn)).genesisPayload :=
  (coherent hc).1 (hs.sub hA) (hs.sub (accepted_tree _ _ _ _ hs.reachable).2.2.1) e

private theorem below_genesis (hc : Clean S rho) {a : Name S rho hn}
    (h : Below S rho hn a ⟨S.genesisRoot⟩) : a = ⟨S.genesisRoot⟩ := by
  rcases known_or hc (⟨S.genesisRoot⟩ : Name S rho hn) with ⟨st, hs, G, hG, e⟩ | hu
  · obtain ⟨A, hA, hr, h⟩ := (hs.below hc hG e).1 h
    have hg := (accepted_tree _ _ _ _ hs.reachable).2.2.2 A hA
    rw [← hs.genesis hc hG e] at hg
    obtain rfl := Anc.antisymm (accepted_tree _ _ _ _ hs.reachable).2.1 h hg
    exact Name.ext (hr.symm.trans e)
  · exact (hu.below h).elim id id

/-- **The names of blocks are ordered by ancestry.** -/
theorem ordered (hc : Clean S rho) : Ordered S rho hn where
  trans a b c hab hbc := by
    rcases known_or hc c with ⟨st, hs, C, hC, e⟩ | hu
    · obtain ⟨B, hB, eB, h2⟩ := (hs.below hc hC e).1 hbc
      obtain ⟨A, hA, eA, h1⟩ := (hs.below hc hB eB).1 hab
      exact (hs.below hc hC e).2 ⟨A, hA, eA, h1.trans h2⟩
    · rcases hu.below hbc with rfl | rfl
      · exact hab
      · exact .inr (.inl (congrArg Name.root (below_genesis hc hab)))
  antisymm a b hab hba := by
    rcases known_or hc b with ⟨st, hs, B, hB, e⟩ | hu
    · obtain ⟨A, hA, eA, h1⟩ := (hs.below hc hB e).1 hab
      obtain ⟨B', hB', eB', h2⟩ := (hs.below hc hA eA).1 hba
      have ht := (accepted_tree _ _ _ _ hs.reachable).2.1
      obtain rfl : B' = B := ht.1 hB' hB (eB'.trans e.symm)
      exact Name.ext (eA.symm.trans ((congrArg _ (Anc.antisymm ht h1 h2)).trans e))
    · rcases hu.below hab with h | rfl
      · exact h
      · exact (below_genesis hc hba).symm

end Consensus.Layers.Slots.TodayRun
end
