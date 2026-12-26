module
public import ConsensusLeanTest.Layers.Slots.TodayRunObligations
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Trees

public section

/-! # The blocks of a run of today's engine

The store of a node that is honest is one that today's handlers reach (`reachable`), and among the
blocks of all these stores a root names one block (`coherent`). So `Below` is an order (`ordered`),
which is ancestry in any store that has the upper block (`below_iff`), and all stores agree on the
chain state of a block (`chain_eq`).

In such a store today's library gives the quorums behind each height that a chain left, justified or
finalized (`FGParams.Certified`), and says that a prefix of a held chain is held (`held_prefix`).
`blocksValid` reads this as facts about names.

A name of a block that no honest node held has only itself and genesis below it, and the chain state
of genesis (`Unknown`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Goldilocks.Store ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ## Stores of honest nodes -/

/-- The store of an honest node is one that today's handlers reach. -/
theorem reachable (hc : Clean S rho on) {y : Fin (Fintype.card V)} {i : Nat} {t : Time} (h0 : 0 ≤ t)
    (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t) (h2 : y ∈ honestKeysAt S rho t) :
    ((simTraceAt S rho hn).state y i).fg.Reachable
      (goldilocksNode (params (E := E) S hn)).genesisPayload :=
  Goldilocks.Healing.Growing.fg_reachable_at
    (simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩) h0 h1 h2

/-- Among the blocks that honest nodes held, a root names one block, and slots grow. -/
theorem coherent (hc : Clean S rho on) : Coherent (held S rho hn) :=
  Compose.Growing.honest_blocks_coherent_local
    (simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩).toLocalRun
    (noCollRun_simTraceAt S rho hn hc.valid hc.digests)

/-- A store that today's handlers reach, with blocks of the run only. -/
private structure Good (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (st : Store (params (E := E) S hn).toParams (AC.Payload _)) :
    Prop where
  reachable : st.Reachable (goldilocksNode (params (E := E) S hn)).genesisPayload
  sub : st.tree ⊆ held S rho hn

private theorem good (hc : Clean S rho on) {y : Fin (Fintype.card V)} {i : Nat} {t : Time}
    (h0 : 0 ≤ t) (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t)
    (h2 : y ∈ honestKeysAt S rho t) : Good S rho hn ((simTraceAt S rho hn).state y i).fg :=
  ⟨reachable hc h0 h1 h2, fun _ hB => ⟨y, i, t, h0, h1, h2, hB⟩⟩

/-- Every block of the run is in such a store. -/
private theorem store (hc : Clean S rho on) {A : Blk (params (E := E) S hn)}
    (hA : A ∈ held S rho hn) : ∃ st, Good S rho hn st ∧ A ∈ st.tree := by
  obtain ⟨y, i, t, h0, h1, h2, hB⟩ := hA
  exact ⟨_, good hc h0 h1 h2, hB⟩

private theorem Good.state (hc : Clean S rho on)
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
theorem chain_eq (hc : Clean S rho on) {y : Fin (Fintype.card V)} {i : Nat} {t : Time} (h0 : 0 ≤ t)
    (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t) (h2 : y ∈ honestKeysAt S rho t)
    {A : Blk (params (E := E) S hn)} (hA : A ∈ ((simTraceAt S rho hn).state y i).fg.tree) :
    chain S rho hn ⟨A.root⟩ = ((simTraceAt S rho hn).state y i).fg.σ A.root :=
  (good hc h0 h1 h2).state hc hA rfl

/-! ## The order -/

private theorem Good.below (hc : Clean S rho on)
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
theorem below_iff (hc : Clean S rho on) {y : Fin (Fintype.card V)} {i : Nat} {t : Time} (h0 : 0 ≤ t)
    (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t) (h2 : y ∈ honestKeysAt S rho t)
    {a : Name S rho hn} {B : Blk (params (E := E) S hn)}
    (hB : B ∈ ((simTraceAt S rho hn).state y i).fg.tree) :
    Below S rho hn a ⟨B.root⟩ ↔ ∃ A ∈ ((simTraceAt S rho hn).state y i).fg.tree,
      A.root = a.root ∧ ((simTraceAt S rho hn).state y i).fg.Anc A B :=
  (good hc h0 h1 h2).below hc hB rfl

/-- No honest node held a block of this name. -/
private def Unknown (a : Name S rho hn) : Prop := ¬ ∃ A, Is S rho hn a A

private theorem known_or (hc : Clean S rho on) (a : Name S rho hn) :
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
private theorem Good.genesis (hc : Clean S rho on)
    {st : Store (params (E := E) S hn).toParams (AC.Payload _)} (hs : Good S rho hn st)
    {A : Blk (params (E := E) S hn)} (hA : A ∈ st.tree) (e : A.root = S.genesisRoot) :
    A = (params (E := E) S hn).toParams.genesisBlock
      (goldilocksNode (params (E := E) S hn)).genesisPayload :=
  (coherent hc).1 (hs.sub hA) (hs.sub (accepted_tree _ _ _ _ hs.reachable).2.2.1) e

private theorem below_genesis (hc : Clean S rho on) {a : Name S rho hn}
    (h : Below S rho hn a ⟨S.genesisRoot⟩) : a = ⟨S.genesisRoot⟩ := by
  rcases known_or hc (⟨S.genesisRoot⟩ : Name S rho hn) with ⟨st, hs, G, hG, e⟩ | hu
  · obtain ⟨A, hA, hr, h⟩ := (hs.below hc hG e).1 h
    have hg := (accepted_tree _ _ _ _ hs.reachable).2.2.2 A hA
    rw [← hs.genesis hc hG e] at hg
    obtain rfl := Anc.antisymm (accepted_tree _ _ _ _ hs.reachable).2.1 h hg
    exact Name.ext (hr.symm.trans e)
  · exact (hu.below h).elim id id

/-- **The names of blocks are ordered by ancestry.** -/
theorem ordered (hc : Clean S rho on) : Ordered S rho hn where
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

/-! ## Votes on a chain -/

section Votes

variable {st : Store (params (E := E) S hn).toParams (AC.Payload _)} {b : Name S rho hn}
  {B : Blk (params (E := E) S hn)}

private theorem Good.onChain (hc : Clean S rho on) (hs : Good S rho hn st) (hB : B ∈ st.tree)
    (e : B.root = b.root) {c : List (FG.FGBlock (params (E := E) S hn).n)}
    (hp : c <+: (st.σ B.root).chain) {x : FG.Att (Fintype.card V)}
    (hx : x ∈ (params (E := E) S hn).toParams.fg.chainAtts c) : x ∈ onChain S rho hn b := by
  obtain ⟨Y, hY, hYB, hx⟩ := held_prefixAtts hs.reachable hB hp hx
  exact ⟨⟨Y.root⟩, Y, (hs.below hc hB e).2 ⟨Y, hY, rfl, hYB⟩, ⟨hs.sub hY, rfl⟩, hx⟩

/-- Today's quorum is two thirds of all validators. -/
private theorem passes (hc : Clean S rho on) {c : List (FG.FGBlock (params (E := E) S hn).n)}
    {Q : Finset (Fin (Fintype.card V))} (hQ : (params (E := E) S hn).toParams.fg.quorum.On c Q)
    {votes : Set (V × Nat × Name S rho hn)} {p : Nat × Name S rho hn}
    (hv : ∀ v ∈ Q, (rho.key v, p) ∈ votes) :
    Finality.Record.Passed (Finality.twoThirds V (Name S rho hn)) votes p := by
  have hq : (params (E := E) S hn).toParams.fg.quorum = .stock _ _ := hc.quorum.quorum_eq _
  rw [hq] at hQ
  have h1 : (2 * Fintype.card V + 2) / 3 ≤ Q.card := of_decide_eq_true hQ
  have h2 : Q.card ≤ {v | (v, p) ∈ votes}.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn rho.key hv rho.key.injective.injOn (Set.toFinite _)
  change 2 * Nat.card V ≤ 3 * _
  rw [Nat.card_eq_fintype_card]
  omega

/-- If signers `Q` made the chain of `b` leave height `j` with root `x`, then `x` names a block
below `b` of this height, and two thirds voted to leave the height with it. -/
private theorem Good.left (hc : Clean S rho on) (hs : Good S rho hn st) (hB : B ∈ st.tree)
    (e : B.root = b.root) {d : List (FG.FGBlock (params (E := E) S hn).n)}
    {D : FG.FGBlock (params (E := E) S hn).n} {j x : Nat} {Q : Finset (Fin (Fintype.card V))}
    (hd : d ++ [D] <+: (st.σ B.root).chain)
    (hQ : (params (E := E) S hn).toParams.fg.LeavesBy d D j x Q)
    (hv : ∀ v ∈ Q, ∃ a ∈ (params (E := E) S hn).toParams.fg.chainAtts (d ++ [D]),
      a.val = v ∧ a.h = j ∧ a.T = x) :
    Below S rho hn ⟨x⟩ b ∧ (text S rho hn).record.height ⟨x⟩ = j ∧
      Finality.Record.Passed (Finality.twoThirds V (Name S rho hn))
        ((text S rho hn).record.leaving b) (j, ⟨x⟩) := by
  obtain ⟨τ, hτ, hq, rfl, rfl⟩ : ∃ τ, (params (E := E) S hn).toParams.fg.chainState d = some τ ∧
      (params (E := E) S hn).toParams.fg.quorum.On (d ++ [D]) Q ∧ τ.h = j ∧ τ.Th = x := by
    rcases hQ with ⟨τ, _, h, _, hQ, e₁, e₂, _⟩ | ⟨τ, _, h, _, hQ, e₁, e₂, _⟩ <;>
      exact ⟨τ, h, hQ, e₁, e₂⟩
  obtain ⟨A, hA, C, hC, hp, -, hCB, rfl⟩ := held_prefix hs.reachable hB hd
  obtain rfl := Option.some.inj ((held_certified hs.reachable hA).1.symm.trans hτ)
  obtain ⟨⟨T, hT, hTr, hTA, hTh, -⟩, -⟩ := entry_state_of_source _ _ _ _ hs.reachable _ hA
  refine ⟨(hs.below hc hB e).2 ⟨T, hT, hTr, (hTA.tail ⟨hA, hC, hp⟩).trans hCB⟩,
    (congrArg _ (hs.state hc hT hTr)).trans hTh, passes hc hq fun v hvQ => ?_⟩
  obtain ⟨a, ha, rfl, h2, h3⟩ := hv v hvQ
  exact ⟨a, hs.onChain hc hB e hd ha, by rw [h2, h3]⟩

private theorem Good.certified (hs : Good S rho hn st) (hB : B ∈ st.tree) :
    (params (E := E) S hn).toParams.fg.Certified (st.σ B.root).chain (st.σ B.root) :=
  (held_certified hs.reachable hB).2

end Votes

/-! ## All together -/

/-- **There is no attestation on genesis.** -/
theorem onChain_genesis (hc : Clean S rho on) : onChain S rho hn ⟨S.genesisRoot⟩ = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro x ⟨a, A, ha, ⟨hA, e⟩, hx⟩
  obtain ⟨st, hs, hA⟩ := store hc hA
  rw [below_genesis hc ha] at e
  rw [hs.genesis hc hA e] at hx
  cases hx

/-- **No block is between a block and its parent.** -/
theorem parent_next (hc : Clean S rho on) {b a : Name S rho hn}
    (h1 : Below S rho hn (proposal S rho hn b).parent a) (h2 : Below S rho hn a b) :
    a = (proposal S rho hn b).parent ∨ a = b := by
  have hpar : ∀ {A P : Blk (params (E := E) S hn)}, A.parent = some P.root →
      (⟨A.parent.getD S.genesisRoot⟩ : Name S rho hn) = ⟨P.root⟩ := fun h => by rw [h]; rfl
  unfold proposal at h1 ⊢
  split_ifs at h1 ⊢ with h
  · obtain ⟨hA, e⟩ := h.choose_spec
    generalize h.choose = A at hA e h1 ⊢
    obtain ⟨st, hs, hA⟩ := store hc hA
    obtain ⟨C, hC, eC, hCA⟩ := (hs.below hc hA e).1 h2
    rcases hCA.cases_tail with hg | ⟨P, hCP, hPA⟩
    · exact .inr (Name.ext (eC.symm.trans ((congrArg Block.root hg).symm.trans e)))
    · left
      have eP := hpar hPA.2.2
      dsimp only at h1 ⊢
      rw [eP] at h1 ⊢
      exact (ordered hc).antisymm _ _ ((hs.below hc hPA.1 rfl).2 ⟨C, hC, eC, hCP⟩) h1
  · exact ((show Unknown b from h).below h2).symm

omit [DecidableEq V] in
private theorem pair_eq {n k r : Nat} {T : Name S rho hn}
    (h : (if 0 < n then some (n, (⟨r⟩ : Name S rho hn)) else none) = some (k, T)) :
    0 < n ∧ n = k ∧ ⟨r⟩ = T := by
  split_ifs at h with h0
  cases h
  exact ⟨h0, rfl, rfl⟩

/-- **Names form a valid tree.** -/
theorem blocksValid : BlocksValid S rho hn on := by
  intro hc
  let o := ordered (hn := hn) hc
  refine ⟨o, ⟨?_, ?_, ?_⟩, ?_, ?_, fun _ _ => Name.ext, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- one chain
    intro a b c hac hbc
    rcases known_or hc c with ⟨st, hs, C, hC, e⟩ | hu
    · obtain ⟨A, hA, eA, h1⟩ := (hs.below hc hC e).1 hac
      obtain ⟨B, hB, eB, h2⟩ := (hs.below hc hC e).1 hbc
      exact (Anc.total (accepted_tree _ _ _ _ hs.reachable).2.1 h1 h2).imp
        (fun h => (hs.below hc hB eB).2 ⟨A, hA, eA, h⟩)
        (fun h => (hs.below hc hA eA).2 ⟨B, hB, eB, h⟩)
    · rcases hu.below hac with rfl | rfl
      · exact .inr hbc
      · exact .inl (.inr (.inl rfl))
  · -- leaving a height
    intro b j h1 h2
    change j < (chain S rho hn b).h at h2
    rcases known_or hc b with ⟨st, hs, B, hB, e⟩ | hu
    · rw [hs.state hc hB e] at h2
      obtain ⟨d, D, x, Q, hd, hQ, -, hv⟩ := (hs.certified hB).leaves j h1 h2
      exact ⟨⟨x⟩, hs.left hc hB e hd hQ hv⟩
    · rw [hu.chain] at h2
      exact absurd (h1.trans_lt h2) (lt_irrefl 1)
  · -- finalizing
    intro b j T hp
    obtain ⟨h0, rfl, rfl⟩ := pair_eq hp
    rcases known_or hc b with ⟨st, hs, B, hB, e⟩ | hu
    · have hσ := hs.state hc hB e
      change 1 ≤ _ ∧ _ < (chain S rho hn b).h ∧ _
      rw [hσ] at h0 ⊢
      obtain ⟨d, D, Q, hd, hQ, hv⟩ := (hs.certified hB).final_justified h0
      obtain ⟨h1, -, h2⟩ := hs.left hc hB e hd (Or.inl hQ) fun v hvQ =>
        (hv v hvQ).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      obtain ⟨-, i1, i2, -⟩ := FG.chain_invariants _ _ _ (held_certified hs.reachable hB).1
      obtain ⟨d', D', Q', hd', ⟨_, _, _, _, hQ', _⟩, hv'⟩ := (hs.certified hB).final h0
      refine ⟨h0, i1.trans_lt i2, h1, h2, passes hc hQ' fun v hvQ => ?_⟩
      obtain ⟨a, ha, rfl, h5⟩ := hv' v hvQ
      exact ⟨a, hs.onChain hc hB e hd' ha, _, h5, rfl⟩
    · rw [hu.chain] at h0
      exact absurd h0 (lt_irrefl 0)
  · -- heights grow
    intro a b hab
    change (chain S rho hn a).h ≤ (chain S rho hn b).h
    rcases known_or hc b with ⟨st, hs, B, hB, e⟩ | hu
    · obtain ⟨A, hA, eA, h⟩ := (hs.below hc hB e).1 hab
      rw [hs.state hc hA eA, hs.state hc hB e]
      exact Goldilocks.Healing.h_le_of_store_anc hs.reachable h
    · rcases hu.below hab with rfl | rfl
      · exact le_rfl
      · rw [hu.chain]
        rcases known_or hc (⟨S.genesisRoot⟩ : Name S rho hn) with ⟨st, hs, G, hG, e⟩ | hg
        · rw [hs.state hc hG e, e]
          exact (congrArg FG.ChainState.h hs.reachable.σ_genesis).le
        · rw [hg.chain]
  · -- justified pairs
    intro b j T hp
    obtain ⟨h0, rfl, rfl⟩ := pair_eq hp
    rcases known_or hc b with ⟨st, hs, B, hB, e⟩ | hu
    · rw [hs.state hc hB e] at h0 ⊢
      obtain ⟨d, D, Q, hd, hQ, hv⟩ := (hs.certified hB).justified h0
      exact hs.left hc hB e hd (Or.inl hQ) fun v hvQ =>
        (hv v hvQ).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · rw [hu.chain] at h0
      exact absurd h0 (lt_irrefl 0)
  · -- finitely many ancestors
    intro b
    rcases known_or hc b with ⟨st, hs, B, hB, e⟩ | hu
    · refine ((accepted_tree _ _ _ _ hs.reachable).1.image
        fun A => (⟨A.root⟩ : Name S rho hn)).subset fun a ha => ?_
      obtain ⟨A, hA, eA, -⟩ := (hs.below hc hB e).1 ha
      exact ⟨A, hA, Name.ext eA⟩
    · exact (Set.toFinite {b, ⟨S.genesisRoot⟩}).subset fun a ha => hu.below ha
  · -- no votes on genesis
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨x, hx, -⟩
    exact absurd (onChain_genesis hc ▸ hx) (Set.notMem_empty x)
  · -- the slot of genesis
    classical
    change (if h : _ then _ else _) = 0
    split_ifs with h
    · obtain ⟨st, hs, hA⟩ := store hc h.choose_spec.1
      rw [hs.genesis hc hA h.choose_spec.2]
      rfl
    · rfl
  · -- parents
    intro b hb
    have hne : b.root ≠ S.genesisRoot := fun e => hb (Name.ext e)
    change (proposal S rho hn b).block = b ∧ (proposal S rho hn b).parent < b
    unfold proposal
    split_ifs with h
    · refine ⟨rfl, ?_⟩
      obtain ⟨hA, e⟩ := h.choose_spec
      generalize h.choose = A at hA e ⊢
      obtain ⟨st, hs, hA⟩ := store hc hA
      obtain ⟨-, ht, -, hall⟩ := accepted_tree _ _ _ _ hs.reachable
      rcases (hall A hA).cases_tail with hg | ⟨P, -, hPA⟩
      · exact absurd (e.symm.trans (congrArg Block.root hg)) hne
      refine lt_of_le_of_ne ((hs.below hc hA e).2 ⟨P, hPA.1, ?_, .single hPA⟩) fun he => ?_
      · change _ = A.parent.getD _
        rw [hPA.2.2]
        rfl
      · have he : P.root = A.root := by
          have := congrArg Name.root he
          change A.parent.getD _ = _ at this
          rw [hPA.2.2] at this
          exact this.trans e.symm
        obtain rfl := ht.1 hPA.1 hA he
        exact lt_irrefl _ (ht.2 _ hA _ hA hPA.2.2)
    · exact ⟨rfl, lt_of_le_of_ne (.inr (.inl rfl)) fun he => hne (congrArg Name.root he).symm⟩

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.blocksValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.blocksValid
end
