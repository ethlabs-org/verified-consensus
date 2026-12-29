module
public import ConsensusLeanLayers.Finality.ByChain
public import ConsensusLeanLayers.Framed.Backed
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Certificates
public import ConsensusLeanLayers.Slots.Names
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Client
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # Names form a valid tree with finality data

Among the blocks of a run a root names one block. So `Below` is an order (`ordered`), which is
ancestry in any store that has the upper block (`below_iff`), and all stores agree on the chain
state of a block (`chain_eq`).

In a store today's library gives the quorums behind each height that a chain left, justified or
finalized (`FGParams.Certified`), and says that a prefix of a held chain is held (`held_prefix`).
`rules` and `justifies` read this as facts about names.

A name of a block that no honest node held has only itself and genesis below it, and the chain state
of genesis (`Unknown`).

The last two sections are about one node: where its head may stop, and what it signs. -/

namespace Consensus.Layers.Slots.Reading

open Goldilocks Goldilocks.Store ProtocolBlocks Chain

variable {V : Type} {x : Reading V} {st : Store x.P x.Payload} {a b : Name x}
  {A B : NodeBlock x.P x.Payload}

/-! ## Stores -/

theorem Sound.isStore (hx : x.Sound) (h : st ∈ x.stores) : x.IsStore st :=
  ⟨hx.reachable st h, fun B hB => (hx.held B).2 ⟨st, h, hB⟩⟩

/-- Every block of the run is in a store. -/
theorem Sound.store (hx : x.Sound) (hA : A ∈ x.held) : ∃ st, x.IsStore st ∧ A ∈ st.tree :=
  let ⟨st, h, hA⟩ := (hx.held A).1 hA
  ⟨st, hx.isStore h, hA⟩

namespace IsStore

/-- A store has finitely many blocks. -/
theorem finite (hs : x.IsStore st) : st.tree.Finite := (accepted_tree _ _ _ _ hs.reachable).1

theorem tree (hs : x.IsStore st) : Coherent st.tree := (accepted_tree _ _ _ _ hs.reachable).2.1

/-- A store has genesis. -/
theorem genesis_mem (hs : x.IsStore st) : x.P.genesisBlock x.genesisPayload ∈ st.tree :=
  (accepted_tree _ _ _ _ hs.reachable).2.2.1

theorem inj (hs : x.IsStore st) (hA : A ∈ st.tree) (hB : B ∈ st.tree) (e : A.root = B.root) :
    A = B := hs.tree.1 hA hB e

theorem genesis_le (hs : x.IsStore st) (hA : A ∈ st.tree) :
    st.Anc (x.P.genesisBlock x.genesisPayload) A :=
  (accepted_tree _ _ _ _ hs.reachable).2.2.2 A hA

/-- A block of a store with the root of genesis is genesis. -/
theorem eq_genesis (hs : x.IsStore st) (hA : A ∈ st.tree) (e : A.root = x.P.genesisRoot) :
    A = x.P.genesisBlock x.genesisPayload := hs.inj hA hs.genesis_mem e

private theorem state (hx : x.Sound) (hs : x.IsStore st) (hA : A ∈ st.tree)
    (e : A.root = a.root) : chain a = st.σ A.root := by
  have hex : ∃ st : Store x.P x.Payload, st ∈ x.stores ∧ ∃ A ∈ st.tree, A.root = a.root :=
    let ⟨st, h, hA⟩ := (hx.held A).1 (hs.sub hA)
    ⟨st, h, A, hA, e⟩
  refine (dite_eq_left hex).trans ?_
  obtain ⟨h, B, hB, hr⟩ := hex.choose_spec
  have g := hx.isStore h
  obtain rfl : B = A := hx.coherent.1 (g.sub hB) (hs.sub hA) (hr.trans e.symm)
  exact (congrArg hex.choose.σ hr.symm).trans
    (σ_eq_of_mem g.reachable hs.reachable hx.coherent.1 g.sub hs.sub hB hA)

/-- **All stores that have a block agree on its chain state.** -/
theorem chain_eq (hx : x.Sound) (hs : x.IsStore st) (hA : A ∈ st.tree) :
    chain (⟨A.root⟩ : Name x) = st.σ A.root := hs.state hx hA rfl

theorem height (hx : x.Sound) (hs : x.IsStore st) (hA : A ∈ st.tree) :
    x.record.height ⟨A.root⟩ = (st.σ A.root).h := congrArg FG.ChainState.h (hs.chain_eq hx hA)

private theorem below (hx : x.Sound) (hs : x.IsStore st) (hB : B ∈ st.tree)
    (e : B.root = b.root) : Below a b ↔ ∃ A ∈ st.tree, A.root = a.root ∧ st.Anc A B := by
  refine ⟨?_, fun ⟨A, hA, hr, h⟩ => .inr (.inr ⟨A, B, ⟨hs.sub hA, hr⟩, ⟨hs.sub hB, e⟩,
    h.mono hs.sub⟩)⟩
  rintro (rfl | h | ⟨A, B', ⟨-, hr⟩, ⟨hB', e'⟩, h⟩)
  · exact ⟨B, hB, e, .refl⟩
  · exact ⟨_, hs.genesis_mem, h.symm, hs.genesis_le hB⟩
  · obtain rfl : B' = B := hx.coherent.1 hB' (hs.sub hB) (e'.trans e.symm)
    have h := anc_of_anc_universe hs.reachable hx.coherent hs.sub h hB
    refine ⟨A, ?_, hr, h⟩
    by_cases hAB : A = B'
    · exact hAB ▸ hB
    · exact (h.mem hAB).1

/-- **Below a block that a store has, the order is ancestry in the store.** So what a store has is
closed below. -/
theorem below_iff (hx : x.Sound) (hs : x.IsStore st) (hB : B ∈ st.tree) :
    Below a ⟨B.root⟩ ↔ ∃ A ∈ st.tree, A.root = a.root ∧ st.Anc A B := hs.below hx hB rfl

end IsStore

/-! ## The order -/

/-- No honest node held a block of this name. -/
private def Unknown (a : Name x) : Prop := ¬ ∃ A, Is a A

private theorem known_or (hx : x.Sound) (a : Name x) :
    (∃ st, x.IsStore st ∧ ∃ A ∈ st.tree, A.root = a.root) ∨ Unknown a := by
  by_cases h : ∃ A, Is a A
  · obtain ⟨A, hA, e⟩ := h
    obtain ⟨st, hs, hA⟩ := hx.store hA
    exact .inl ⟨st, hs, A, hA, e⟩
  · exact .inr h

private theorem Unknown.below (hb : Unknown b) (h : Below a b) :
    a = b ∨ a = ⟨x.P.genesisRoot⟩ := by
  rcases h with h | h | ⟨_, B, _, hB, _⟩
  · exact .inl h
  · exact .inr (Name.ext h)
  · exact absurd ⟨B, hB⟩ hb

private theorem Unknown.chain (hx : x.Sound) (ha : Unknown a) :
    chain a = FG.ChainState.init x.P.fg := by
  refine dite_eq_right ?_
  rintro ⟨st, h, A, hA, e⟩
  exact ha ⟨A, (hx.isStore h).sub hA, e⟩

/-- Genesis has the initial chain state, also if no honest node held a block. -/
theorem chain_genesis (hx : x.Sound) :
    chain (⟨x.P.genesisRoot⟩ : Name x) = FG.ChainState.init x.P.fg := by
  rcases known_or hx (⟨x.P.genesisRoot⟩ : Name x) with ⟨st, hs, G, hG, e⟩ | hg
  · exact (hs.state hx hG e).trans ((congrArg st.σ e).trans hs.reachable.σ_genesis)
  · exact hg.chain hx

private theorem below_genesis (hx : x.Sound) (h : Below a ⟨x.P.genesisRoot⟩) :
    a = ⟨x.P.genesisRoot⟩ := by
  rcases known_or hx (⟨x.P.genesisRoot⟩ : Name x) with ⟨st, hs, G, hG, e⟩ | hu
  · obtain ⟨A, hA, hr, h⟩ := (hs.below hx hG e).1 h
    have hg := hs.genesis_le hA
    rw [← hs.eq_genesis hG e] at hg
    obtain rfl := Anc.antisymm hs.tree h hg
    exact Name.ext (hr.symm.trans e)
  · exact (hu.below h).elim id id

/-- **The names of blocks are ordered by ancestry.** -/
theorem ordered (hx : x.Sound) : Ordered x where
  trans a b c hab hbc := by
    rcases known_or hx c with ⟨st, hs, C, hC, e⟩ | hu
    · obtain ⟨B, hB, eB, h2⟩ := (hs.below hx hC e).1 hbc
      obtain ⟨A, hA, eA, h1⟩ := (hs.below hx hB eB).1 hab
      exact (hs.below hx hC e).2 ⟨A, hA, eA, h1.trans h2⟩
    · rcases hu.below hbc with rfl | rfl
      · exact hab
      · exact .inr (.inl (congrArg Name.root (below_genesis hx hab)))
  antisymm a b hab hba := by
    rcases known_or hx b with ⟨st, hs, B, hB, e⟩ | hu
    · obtain ⟨A, hA, eA, h1⟩ := (hs.below hx hB e).1 hab
      obtain ⟨B', hB', eB', h2⟩ := (hs.below hx hA eA).1 hba
      obtain rfl : B' = B := hs.inj hB' hB (eB'.trans e.symm)
      exact Name.ext (eA.symm.trans ((congrArg _ (Anc.antisymm hs.tree h1 h2)).trans e))
    · rcases hu.below hab with h | rfl
      · exact h
      · exact (below_genesis hx hba).symm

/-- **Names form a tree**: what is below a block is one chain. -/
theorem tree [Ordered x] (hx : x.Sound) : Tree (Name x) := by
  intro a b c hac hbc
  rcases known_or hx c with ⟨st, hs, C, hC, e⟩ | hu
  · obtain ⟨A, hA, eA, h1⟩ := (hs.below hx hC e).1 hac
    obtain ⟨B, hB, eB, h2⟩ := (hs.below hx hC e).1 hbc
    exact (Anc.total hs.tree h1 h2).imp (fun h => (hs.below hx hB eB).2 ⟨A, hA, eA, h⟩)
      (fun h => (hs.below hx hA eA).2 ⟨B, hB, eB, h⟩)
  · rcases hu.below hac with rfl | rfl
    · exact .inr hbc
    · exact .inl (.inr (.inl rfl))

/-- A block has finitely many ancestors. -/
theorem finite_below [Ordered x] (hx : x.Sound) (b : Name x) : {a | a ≤ b}.Finite := by
  rcases known_or hx b with ⟨st, hs, B, hB, e⟩ | hu
  · refine (hs.finite.image fun A => (⟨A.root⟩ : Name x)).subset fun a ha => ?_
    obtain ⟨A, hA, eA, -⟩ := (hs.below hx hB e).1 ha
    exact ⟨A, hA, Name.ext eA⟩
  · exact (Set.toFinite {b, ⟨x.P.genesisRoot⟩}).subset fun a ha => hu.below ha

theorem parent_eq (hx : x.Sound) (hA : A ∈ x.held) :
    parent (⟨A.root⟩ : Name x) = ⟨A.parent.getD x.P.genesisRoot⟩ := by
  have hex : ∃ B, Is (⟨A.root⟩ : Name x) B := ⟨A, hA, rfl⟩
  refine (dite_eq_left hex).trans ?_
  rw [hx.coherent.1 hex.choose_spec.1 hA hex.choose_spec.2]

/-- **No block is between a block and its parent.** -/
theorem parent_next (hx : x.Sound) (h1 : Below (parent b) a) (h2 : Below a b) :
    a = parent b ∨ a = b := by
  rcases known_or hx b with ⟨st, hs, B, hB, e⟩ | hu
  · obtain rfl : (⟨B.root⟩ : Name x) = b := Name.ext e
    rw [parent_eq hx (hs.sub hB)] at h1 ⊢
    obtain ⟨C, hC, eC, hCB⟩ := (hs.below_iff hx hB).1 h2
    rcases hCB.cases_tail with hg | ⟨P, hCP, hPB⟩
    · exact .inr (Name.ext (eC.symm.trans (congrArg Block.root hg).symm))
    · left
      rw [hPB.2.2] at h1 ⊢
      exact (ordered hx).antisymm _ _ ((hs.below hx hPB.1 rfl).2 ⟨C, hC, eC, hCP⟩) h1
  · rw [show parent b = _ from dite_eq_right hu]
    exact (hu.below h2).symm

/-- The parent of a block is below it, and not the block itself. -/
theorem parent_lt [Ordered x] (hx : x.Sound) (hb : b ≠ ⊥) : parent b < b := by
  rcases known_or hx b with ⟨st, hs, B, hB, e⟩ | hu
  · obtain rfl : (⟨B.root⟩ : Name x) = b := Name.ext e
    rw [parent_eq hx (hs.sub hB)]
    rcases (hs.genesis_le hB).cases_tail with hg | ⟨P, -, hPB⟩
    · exact absurd (Name.ext (congrArg Block.root hg)) hb
    rw [hPB.2.2]
    refine lt_of_le_of_ne ((hs.below_iff hx hB).2 ⟨P, hPB.1, rfl, .single hPB⟩) fun he => ?_
    obtain rfl := hs.inj hPB.1 hB (congrArg Name.root he)
    exact lt_irrefl _ (hs.tree.2 _ hB _ hB hPB.2.2)
  · rw [show parent b = _ from dite_eq_right hu]
    exact lt_of_le_of_ne (.inr (.inl rfl)) (Ne.symm hb)

/-- **A block is directly above the one that it names as its parent**, and above no other. -/
theorem covBy_iff [Ordered x] (hx : x.Sound) (hB : B ∈ x.held) :
    a ⋖ ⟨B.root⟩ ↔ B.parent = some a.root := by
  have key : B.parent = some a.root ↔ (⟨B.root⟩ : Name x) ≠ ⊥ ∧ a = parent ⟨B.root⟩ := by
    rw [parent_eq hx hB]
    obtain ⟨st, hs, hB⟩ := hx.store hB
    rcases (hs.genesis_le hB).cases_tail with hg | ⟨P, -, hPB⟩
    · subst hg
      refine ⟨fun h => ?_, fun h => absurd rfl h.1⟩
      cases h
    · rw [hPB.2.2]
      refine ⟨fun h => ⟨fun e => ?_, Name.ext (Option.some.inj h).symm⟩,
        fun h => congrArg some (congrArg Name.root h.2).symm⟩
      rw [hs.eq_genesis hB (congrArg Name.root e)] at hPB
      cases hPB.2.2
  rw [key]
  constructor
  · intro h
    have hb : (⟨B.root⟩ : Name x) ≠ ⊥ := fun e => not_lt_bot (e ▸ h.lt)
    refine ⟨hb, ?_⟩
    rcases tree hx _ _ _ h.le (parent_lt hx hb).le with h' | h'
    · exact h'.eq_or_lt.resolve_right fun h' => h.2 h' (parent_lt hx hb)
    · exact (parent_next hx h' h.le).resolve_right h.ne
  · rintro ⟨hb, rfl⟩
    exact ⟨parent_lt hx hb, fun c h1 h2 =>
      (parent_next hx h1.le h2.le).elim (fun e => h1.ne e.symm) h2.ne⟩

/-- **Slots grow along a chain.** -/
theorem slot_lt [Ordered x] (hx : x.Sound) (hA : A ∈ x.held) (hB : B ∈ x.held)
    (h : (⟨A.root⟩ : Name x) < ⟨B.root⟩) : A.slot < B.slot := by
  obtain ⟨st, hs, hB⟩ := hx.store hB
  obtain ⟨A', hA', e, h'⟩ := (hs.below_iff hx hB).1 h.le
  obtain rfl := hx.coherent.1 (hs.sub hA') hA e
  refine (h'.slot_le hs.tree).2 fun e => h.ne ?_
  rw [e]

/-! ## Votes on a chain -/

/-- There is no attestation on genesis. -/
theorem onChain_genesis (hx : x.Sound) : onChain (⟨x.P.genesisRoot⟩ : Name x) = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro y ⟨a, A, ha, ⟨hA, e⟩, hy⟩
  obtain ⟨st, hs, hA⟩ := hx.store hA
  rw [below_genesis hx ha] at e
  rw [hs.eq_genesis hA e] at hy
  cases hy

private theorem IsStore.onChain (hx : x.Sound) (hs : x.IsStore st) (hB : B ∈ st.tree)
    (e : B.root = b.root) {c : List (FG.FGBlock x.P.n)} (hp : c <+: (st.σ B.root).chain)
    {y : FG.Att x.P.n} (hy : y ∈ x.P.fg.chainAtts c) : y ∈ onChain b := by
  obtain ⟨Y, hY, hYB, hy⟩ := held_prefixAtts hs.reachable hB hp hy
  exact ⟨⟨Y.root⟩, Y, (hs.below hx hB e).2 ⟨Y, hY, rfl, hYB⟩, ⟨hs.sub hY, rfl⟩, hy⟩

/-- **The block with which a chain came to its height** is the first of this height on the chain. -/
private theorem IsStore.entry [Ordered x] (hx : x.Sound) (hs : x.IsStore st)
    {T : NodeBlock x.P x.Payload} (hT : T ∈ st.tree) (e : T.root = (st.σ A.root).Th)
    (hTA : st.Anc T A) (hh : (st.σ T.root).h = (st.σ A.root).h) :
    ∀ a < (⟨T.root⟩ : Name x), x.record.height a < x.record.height ⟨T.root⟩ := by
  intro a ha
  obtain ⟨C, hC, hr, hCT⟩ := (hs.below_iff hx hT).1 ha.le
  obtain rfl : (⟨C.root⟩ : Name x) = a := Name.ext hr
  rw [hs.height hx hT, hs.height hx hC]
  refine lt_of_le_of_ne (Goldilocks.Healing.h_le_of_store_anc hs.reachable hCT) fun he =>
    ha.not_ge ?_
  -- a block of the same height has the same entry, and this is not above it
  obtain ⟨⟨T', hT', hTr, hTA', -⟩, -⟩ := entry_state_of_source _ _ _ _ hs.reachable C hC
  have h1 := Goldilocks.Healing.Th_eq_of_anc hs.reachable hTA hh.symm
  have h2 := Goldilocks.Healing.Th_eq_of_anc hs.reachable hCT he.symm
  obtain rfl : T' = T := hs.inj hT' hT (hTr.trans (h2.symm.trans (h1.symm.trans e.symm)))
  exact (hs.below_iff hx hC).2 ⟨T', hT', rfl, hTA'⟩

/-- A quorum for a chain `a` above `T` is enough for `T`, if `T` is the first of its height. -/
private theorem passes [Ordered x] {T : Name x} (hTa : T ≤ a)
    (first : ∀ c < T, x.record.height c < x.record.height T) {Q : Finset (Fin x.P.n)}
    (hQ : x.P.fg.quorum.On (chain a).chain Q) {votes : Set (V × Nat × Name x)} {j : Nat}
    (hv : ∀ v ∈ Q, (x.key v, j, T) ∈ votes) :
    Finality.Record.Passed (x.record.byChain tested) votes (j, T) :=
  ⟨first, a, hTa, Q, hQ, hv⟩

/-- If signers `Q` made the chain of `b` leave height `j` with root `r`, then `r` names a block
below `b` of this height, and enough voted to leave the height with it. -/
private theorem IsStore.left [Ordered x] (hx : x.Sound) (hs : x.IsStore st) (hB : B ∈ st.tree)
    (e : B.root = b.root) {d : List (FG.FGBlock x.P.n)} {D : FG.FGBlock x.P.n} {j r : Nat}
    {Q : Finset (Fin x.P.n)} (hd : d ++ [D] <+: (st.σ B.root).chain)
    (hQ : x.P.fg.LeavesBy d D j r Q)
    (hv : ∀ v ∈ Q, ∃ a ∈ x.P.fg.chainAtts (d ++ [D]), a.val = v ∧ a.h = j ∧ a.T = r) :
    Below ⟨r⟩ b ∧ x.record.height ⟨r⟩ = j ∧
      Finality.Record.Passed (x.record.byChain tested) (x.record.leaving b) (j, ⟨r⟩) := by
  obtain ⟨τ, hτ, hq, rfl, rfl⟩ : ∃ τ, x.P.fg.chainState d = some τ ∧
      x.P.fg.quorum.On d Q ∧ τ.h = j ∧ τ.Th = r := by
    rcases hQ with ⟨τ, _, h, _, hQ, e₁, e₂, _⟩ | ⟨τ, _, h, _, hQ, e₁, e₂, _⟩ <;>
      exact ⟨τ, h, hQ, e₁, e₂⟩
  obtain ⟨A, hA, C, hC, hp, -, hCB, rfl⟩ := held_prefix hs.reachable hB hd
  obtain rfl := Option.some.inj ((held_certified hs.reachable hA).1.symm.trans hτ)
  obtain ⟨⟨T, hT, hTr, hTA, hTh, -⟩, -⟩ := entry_state_of_source _ _ _ _ hs.reachable _ hA
  have first := hs.entry hx hT hTr hTA hTh
  rw [show (⟨T.root⟩ : Name x) = ⟨(st.σ A.root).Th⟩ from Name.ext hTr] at first
  rw [← hs.chain_eq hx hA] at hq
  refine ⟨(hs.below hx hB e).2 ⟨T, hT, hTr, (hTA.tail ⟨hA, hC, hp⟩).trans hCB⟩,
    (congrArg _ (hs.state hx hT hTr)).trans hTh,
    passes ((hs.below hx hA rfl).2 ⟨T, hT, hTr, hTA⟩) first hq fun v hvQ => ?_⟩
  obtain ⟨a, ha, rfl, h2, h3⟩ := hv v hvQ
  exact ⟨a, hs.onChain hx hB e hd ha, by rw [h2, h3]⟩

private theorem IsStore.certified (hs : x.IsStore st) (hB : B ∈ st.tree) :
    x.P.fg.Certified (st.σ B.root).chain (st.σ B.root) := (held_certified hs.reachable hB).2

private theorem pair_eq {n k r : Nat} {T : Name x}
    (h : (if 0 < n then some (n, (⟨r⟩ : Name x)) else none) = some (k, T)) :
    0 < n ∧ n = k ∧ ⟨r⟩ = T := by
  split_ifs at h with h0
  cases h
  exact ⟨h0, rfl, rfl⟩

/-- **The rules of finality hold**, for the quorum rule of the engine. -/
theorem rules [Ordered x] (hx : x.Sound) : x.record.Rules (x.record.byChain tested) := by
  refine ⟨tree hx, ?_, ?_⟩
  · -- leaving a height
    intro b j h1 h2
    change j < (chain b).h at h2
    rcases known_or hx b with ⟨st, hs, B, hB, e⟩ | hu
    · rw [hs.state hx hB e] at h2
      obtain ⟨d, D, r, Q, hd, hQ, -, hv⟩ := (hs.certified hB).leaves j h1 h2
      exact ⟨⟨r⟩, hs.left hx hB e hd hQ hv⟩
    · rw [hu.chain hx] at h2
      exact absurd (h1.trans_lt h2) (lt_irrefl 1)
  · -- finalizing
    intro b j T hp
    obtain ⟨h0, rfl, rfl⟩ := pair_eq hp
    rcases known_or hx b with ⟨st, hs, B, hB, e⟩ | hu
    · have hσ := hs.state hx hB e
      change 1 ≤ _ ∧ _ < (chain b).h ∧ _
      rw [hσ] at h0 ⊢
      obtain ⟨d, D, Q, hd, hQ, hv⟩ := (hs.certified hB).final_justified h0
      obtain ⟨h1, -, h2⟩ := hs.left hx hB e hd (Or.inl hQ) fun v hvQ =>
        (hv v hvQ).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      obtain ⟨-, i1, i2, -⟩ := FG.chain_invariants _ _ _ (held_certified hs.reachable hB).1
      obtain ⟨d', D', Q', hd', ⟨τ, _, hτ, _, hQ', hp', _⟩, hv'⟩ := (hs.certified hB).final h0
      obtain ⟨A, hA, -, -, -, -, -, rfl⟩ := held_prefix hs.reachable hB hd'
      obtain rfl := Option.some.inj ((held_certified hs.reachable hA).1.symm.trans hτ)
      have h3 := (Prod.mk.inj (FG.ChainState.mem_pending.1 hp').2).2
      obtain ⟨-, -, J, hJ, hJr, hJC⟩ := entry_state_of_source _ _ _ _ hs.reachable A hA
      rw [← hs.chain_eq hx hA] at hQ'
      refine ⟨h0, i1.trans_lt i2, h1, h2, passes ((hs.below hx hA rfl).2
        ⟨J, hJ, hJr.trans h3.symm, hJC⟩) h2.1 hQ' fun v hvQ => ?_⟩
      obtain ⟨a, ha, rfl, h5⟩ := hv' v hvQ
      exact ⟨a, hs.onChain hx hB e hd' ha, _, h5, rfl⟩
    · rw [hu.chain hx] at h0
      exact absurd h0 (lt_irrefl 0)

/-- Heights grow along a chain. -/
theorem grows [Ordered x] (hx : x.Sound) (h : a ≤ b) : x.record.height a ≤ x.record.height b := by
  change (chain a).h ≤ (chain b).h
  rcases known_or hx b with ⟨st, hs, B, hB, e⟩ | hu
  · obtain ⟨A, hA, eA, h⟩ := (hs.below hx hB e).1 h
    rw [hs.state hx hA eA, hs.state hx hB e]
    exact Goldilocks.Healing.h_le_of_store_anc hs.reachable h
  · rcases hu.below h with rfl | rfl
    · exact le_rfl
    · rw [hu.chain hx, chain_genesis hx]

/-- **A chain justifies one of its blocks**, at the height of this block, with enough votes. -/
theorem justifies [Ordered x] (hx : x.Sound) {j : Nat} {T : Name x}
    (h : justified b = some (j, T)) : T ≤ b ∧ x.record.height T = j ∧
      Finality.Record.Passed (x.record.byChain tested) (x.record.leaving b) (j, T) := by
  obtain ⟨h0, rfl, rfl⟩ := pair_eq h
  rcases known_or hx b with ⟨st, hs, B, hB, e⟩ | hu
  · rw [hs.state hx hB e] at h0 ⊢
    obtain ⟨d, D, Q, hd, hQ, hv⟩ := (hs.certified hB).justified h0
    exact hs.left hx hB e hd (Or.inl hQ) fun v hvQ =>
      (hv v hvQ).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · rw [hu.chain hx] at h0
    exact absurd h0 (lt_irrefl 0)

/-- **If the quorum rule is the stock one**, enough is two thirds of all validators. -/
theorem Stock.enough [Ordered x] (hq : x.Stock) (hx : x.Sound) (T : Name x) (S : Set V)
    (h : x.record.byChain tested T S) : Finality.twoThirds V (Name x) T S :=
  let ⟨_, _, _, h⟩ := h
  (quorumOn_stock hq.quorum hx.keys hq.all).1 h

/-- `rules` for the stock quorum rule. -/
theorem Stock.rules [Ordered x] (hq : x.Stock) (hx : x.Sound) :
    x.record.Rules (Finality.twoThirds V (Name x)) := (Reading.rules hx).weaker (hq.enough hx)

/-- `justifies` for the stock quorum rule. -/
theorem Stock.justifies [Ordered x] (hq : x.Stock) (hx : x.Sound) {j : Nat} {T : Name x}
    (h : justified b = some (j, T)) : T ≤ b ∧ x.record.height T = j ∧
      Finality.Record.Passed (Finality.twoThirds V (Name x)) (x.record.leaving b) (j, T) :=
  let ⟨h1, h2, h3⟩ := Reading.justifies hx h
  ⟨h1, h2, hq.enough hx _ _ h3⟩

/-- **Where enough votes decided, a store has the certificate**: a quorum of signers for the block
of the chain that counted them, each with an attestation up to it for this height and block. -/
theorem IsStore.certificate [Ordered x] (hx : x.Sound) (hs : x.IsStore st) (hB : B ∈ st.tree)
    {j : Nat} {T : Name x}
    (h : x.record.Decided justified (x.record.byChain tested) ⟨B.root⟩ (j, T)) :
    ∃ d D Q, d ++ [D] <+: (st.σ B.root).chain ∧ x.P.fg.LeavesBy d D j T.root Q ∧
      ∀ v ∈ Q, ∃ a ∈ x.P.fg.chainAtts (d ++ [D]), a.val = v ∧ a.h = j ∧ a.T = T.root := by
  obtain ⟨hT, hp, ⟨h1, h2⟩ | h | h⟩ := h
  · have h1 : x.record.height T = j := h1
    have h2 : j < x.record.height ⟨B.root⟩ := h2
    obtain ⟨A, hA, eA, -⟩ := (hs.below hx hB rfl).1 hT
    obtain rfl : (⟨A.root⟩ : Name x) = T := Name.ext eA
    have h0 : 1 ≤ j := by
      rw [← h1, hs.height hx hA]
      exact (FG.chain_invariants _ _ _ (held_certified hs.reachable hA).1).1
    rw [hs.height hx hB] at h2
    obtain ⟨d, D, r, Q, hd, hQ, -, hv⟩ := (hs.certified hB).leaves j h0 h2
    obtain ⟨h3, h4, h5⟩ := hs.left (b := ⟨B.root⟩) hx hB rfl hd hQ hv
    -- both are the first block of this height on the chain
    obtain rfl : r = A.root := by
      refine congrArg Name.root (?_ : (⟨r⟩ : Name x) = ⟨A.root⟩)
      have h6 : ∀ c < (⟨r⟩ : Name x), x.record.height c < x.record.height ⟨r⟩ := h5.1
      have h7 : ∀ c < (⟨A.root⟩ : Name x), x.record.height c < x.record.height ⟨A.root⟩ := hp.1
      rcases Reading.tree hx _ _ _ h3 hT with h | h
      · exact h.eq_or_lt.resolve_right fun h => (h7 _ h).ne (h4.trans h1.symm)
      · exact (h.eq_or_lt.resolve_right fun h => (h6 _ h).ne (h1.trans h4.symm)).symm
    exact ⟨d, D, Q, hd, hQ, hv⟩
  · obtain ⟨h0, rfl, rfl⟩ := pair_eq h
    rw [hs.chain_eq hx hB] at h0 ⊢
    obtain ⟨d, D, Q, hd, hQ, hv⟩ := (hs.certified hB).justified h0
    exact ⟨d, D, Q, hd, .inl hQ, fun v hvQ =>
      (hv v hvQ).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩
  · obtain ⟨h0, rfl, rfl⟩ := pair_eq h
    rw [hs.chain_eq hx hB] at h0 ⊢
    obtain ⟨d, D, Q, hd, hQ, hv⟩ := (hs.certified hB).final_justified h0
    exact ⟨d, D, Q, hd, .inl hQ, fun v hvQ =>
      (hv v hvQ).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩

/-- Nothing is decided on the chain of a name without a block. -/
private theorem Unknown.undecided [Ordered x] (hx : x.Sound) (hu : Unknown b) {p : Nat × Name x}
    {enough : Name x → Set V → Prop} : ¬ x.record.Decided justified enough b p := by
  rintro ⟨hT, -, ⟨h1, h2⟩ | h | h⟩
  · have e : x.record.height p.2 = x.record.height b := by
      change (Reading.chain _).h = (Reading.chain _).h
      rcases hu.below hT with h | h
      · rw [h]
      · rw [h, chain_genesis hx, hu.chain hx]
    omega
  · have h0 := (pair_eq h).1
    rw [hu.chain hx] at h0
    exact lt_irrefl 0 h0
  · have h0 := (pair_eq h).1
    rw [hu.chain hx] at h0
    exact lt_irrefl 0 h0

/-- **Nothing is decided on the chain of genesis.** -/
theorem undecided_genesis [Ordered x] (hx : x.Sound) {p : Nat × Name x}
    {enough : Name x → Set V → Prop} : ¬ x.record.Decided justified enough ⊥ p := by
  have hc : chain (⊥ : Name x) = FG.ChainState.init x.P.fg := chain_genesis hx
  rintro ⟨hT, -, ⟨h1, h2⟩ | h | h⟩
  · rw [le_bot_iff.1 hT] at h1
    omega
  · have h0 := (pair_eq h).1
    rw [hc] at h0
    exact lt_irrefl 0 h0
  · have h0 := (pair_eq h).1
    rw [hc] at h0
    exact lt_irrefl 0 h0

section Rows

variable {G : FG.Att x.P.n → Prop}

/-- **Among the votes that decided is a good one**, if one is good in each quorum that a chain of
this store counted (`CertRows`). -/
theorem IsStore.decided_row [Ordered x] (hx : x.Sound) (hs : x.IsStore st) (hG : st.CertRows G)
    (hB : B ∈ st.tree) {j : Nat} {T : Name x}
    (h : x.record.Decided justified (x.record.byChain tested) ⟨B.root⟩ (j, T)) :
    ∃ a ∈ onChain (⟨B.root⟩ : Name x), (a.h = j ∧ a.T = T.root) ∧ G a := by
  obtain ⟨d, D, Q, hd, hQ, hv⟩ := hs.certificate hx hB h
  have hq : x.P.fg.quorum.On d Q := by
    rcases hQ with ⟨τ, _, _, _, hQ, _⟩ | ⟨τ, _, _, _, hQ, _⟩ <;> exact hQ
  obtain ⟨Z, hZ, hZB, a, ha, h1, h2⟩ := hG hB hd hq hv
  exact ⟨a, ⟨⟨Z.root⟩, Z, (hs.below hx hB rfl).2 ⟨Z, hZ, rfl, hZB⟩, ⟨hs.sub hZ, rfl⟩, ha⟩, h1, h2⟩

/-- **Among the votes that finalized is a good one**, likewise. -/
theorem IsStore.final_row [Ordered x] (hx : x.Sound) (hs : x.IsStore st) (hG : st.CertRows G)
    (hB : B ∈ st.tree) {j : Nat} {T : Name x} (h : x.record.final ⟨B.root⟩ = some (j, T)) :
    ∃ a ∈ onChain (⟨B.root⟩ : Name x), a.fin = some (j, T.root) ∧ G a := by
  obtain ⟨h0, rfl, rfl⟩ := pair_eq h
  rw [hs.chain_eq hx hB] at h0 ⊢
  obtain ⟨d, D, Q, hd, ⟨τ, _, _, _, hQ, _⟩, hv⟩ := (hs.certified hB).final h0
  obtain ⟨Z, hZ, hZB, a, ha, h1, h2⟩ := hG hB hd hQ hv
  exact ⟨a, ⟨⟨Z.root⟩, Z, (hs.below hx hB rfl).2 ⟨Z, hZ, rfl, hZB⟩, ⟨hs.sub hZ, rfl⟩, ha⟩, h1, h2⟩

end Rows

/-- **Finality does not rule itself out**, if the certificates in any two stores agree: where a
block is finalized, no chain decided on another block of its height. -/
theorem sole [Ordered x] (hx : x.Sound)
    (agree : ∀ st ∈ x.stores, ∀ st' ∈ x.stores, st.CertsAgreeWith st') :
    x.record.Sole justified (x.record.byChain tested) := by
  intro b b' j T T' hT hT'
  by_cases hb : Unknown b
  · exact absurd ((Reading.rules hx).decided (justified := justified) hT) (hb.undecided hx)
  by_cases hb' : Unknown b'
  · exact absurd hT' (hb'.undecided hx)
  obtain ⟨B, hB, e⟩ := not_not.1 hb
  obtain ⟨B', hB', e'⟩ := not_not.1 hb'
  obtain rfl : (⟨B.root⟩ : Name x) = b := Name.ext e
  obtain rfl : (⟨B'.root⟩ : Name x) = b' := Name.ext e'
  obtain ⟨st, h1, hB⟩ := (hx.held B).1 hB
  obtain ⟨st', h1', hB'⟩ := (hx.held B').1 hB'
  have hs := hx.isStore h1
  obtain ⟨d', D', Q', hd', hQ', -⟩ := (hx.isStore h1').certificate hx hB' hT'
  obtain ⟨h0, rfl, rfl⟩ := pair_eq hT
  rw [hs.chain_eq hx hB] at h0 hQ' ⊢
  obtain ⟨d, D, Q, hd, hQ, -⟩ := (hs.certified hB).final h0
  exact Name.ext ((agree st h1 st' h1').final hB hB' hd hd' hQ hQ')

/-- **No two blocks are justified at one height**, if the certificates in any two stores agree. -/
theorem pairs_sole [Ordered x] (hx : x.Sound)
    (agree : ∀ st ∈ x.stores, ∀ st' ∈ x.stores, st.CertsAgreeWith st') {b b' : Name x} {j : Nat}
    {J J' : Name x} (hJ : justified b = some (j, J)) (hJ' : justified b' = some (j, J')) :
    J = J' := by
  by_cases hb : Unknown b
  · have h0 := (pair_eq hJ).1
    rw [hb.chain hx] at h0
    exact absurd h0 (lt_irrefl 0)
  by_cases hb' : Unknown b'
  · have h0 := (pair_eq hJ').1
    rw [hb'.chain hx] at h0
    exact absurd h0 (lt_irrefl 0)
  obtain ⟨B, hB, e⟩ := not_not.1 hb
  obtain ⟨B', hB', e'⟩ := not_not.1 hb'
  obtain rfl : (⟨B.root⟩ : Name x) = b := Name.ext e
  obtain rfl : (⟨B'.root⟩ : Name x) = b' := Name.ext e'
  obtain ⟨st, h1, hB⟩ := (hx.held B).1 hB
  obtain ⟨st', h1', hB'⟩ := (hx.held B').1 hB'
  have hs := hx.isStore h1
  have hs' := hx.isStore h1'
  obtain ⟨h0, rfl, rfl⟩ := pair_eq hJ
  obtain ⟨h0', h2, rfl⟩ := pair_eq hJ'
  rw [hs.chain_eq hx hB] at h0 h2 ⊢
  rw [hs'.chain_eq hx hB'] at h0' h2 ⊢
  obtain ⟨d, D, Q, hd, hQ, -⟩ := (hs.certified hB).justified h0
  obtain ⟨d', D', Q', hd', hQ', -⟩ := (hs'.certified hB').justified h0'
  have e := congrArg (fun j => x.P.fg.JustifiesBy d' D' j (st'.σ B'.root).J Q') h2
  exact Name.ext ((agree st h1 st' h1').justified hB hB' hd hd' hQ (e.mp hQ'))

theorem leaving_genesis (hx : x.Sound) : x.record.leaving ⟨x.P.genesisRoot⟩ = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨y, hy, -⟩
  exact absurd (onChain_genesis hx ▸ hy) (Set.notMem_empty y)

/-! ## What a node knows of finality -/

namespace IsStore

theorem hj_lt (hs : x.IsStore st) : st.hj < st.hmax := by
  obtain ⟨-, -, -, ⟨A, hA, -, hj⟩, hmax, -⟩ := cache_invariants _ _ _ _ hs.reachable
  obtain ⟨-, -, h, -⟩ := FG.chain_invariants _ _ _ (held_certified hs.reachable hA).1
  exact hj ▸ h.trans_le (hmax A hA)

/-- **The greatest height** of a store is that of one of its blocks, and no block is higher. -/
theorem greatest (hx : x.Sound) (hs : x.IsStore st) :
    (∀ A ∈ st.tree, x.record.height ⟨A.root⟩ ≤ st.hmax) ∧
      ∃ A ∈ st.tree, x.record.height ⟨A.root⟩ = st.hmax := by
  obtain ⟨-, -, -, -, h1, ⟨B, hB, h2⟩, -⟩ := cache_invariants _ _ _ _ hs.reachable
  exact ⟨fun A hA => (hs.height hx hA).trans_le (h1 A hA), B, hB, (hs.height hx hB).trans h2⟩

/-- **The root of a store** is genesis, or a chain in the store has finalized it last. -/
theorem root_final (hx : x.Sound) (hs : x.IsStore st) : st.F.root = x.P.genesisRoot ∨
    ∃ A ∈ st.tree, ∃ h, x.record.final ⟨A.root⟩ = some (h, ⟨st.F.root⟩) := by
  obtain ⟨-, -, -, -, -, -, A, hA, e⟩ := cache_invariants _ _ _ _ hs.reachable
  by_cases h0 : 0 < (st.σ A.root).hF
  · refine .inr ⟨A, hA, (st.σ A.root).hF, ?_⟩
    change (if 0 < (chain _).hF then some ((chain _).hF, (⟨(chain _).F⟩ : Name x)) else none) = _
    rw [hs.chain_eq hx hA, ite_eq_left h0, e]
  · left
    obtain ⟨-, -, -, -, h, -⟩ := FG.chain_invariants _ _ _ (held_certified hs.reachable hA).1
    exact e.symm.trans (h (Nat.eq_zero_of_not_pos h0))

/-- **The justified pair of a store** is the one that some chain in it has justified last. -/
theorem pair_justified (hx : x.Sound) (hs : x.IsStore st) {p : Nat × Name x}
    (hp : x.pairOf st = some p) : ∃ A ∈ st.tree, justified ⟨A.root⟩ = some p := by
  obtain ⟨-, -, -, ⟨A, hA, e, hj⟩, -⟩ := cache_invariants _ _ _ _ hs.reachable
  refine ⟨A, hA, Eq.trans ?_ hp⟩
  unfold justified pairOf
  rw [hs.chain_eq hx hA, hj, e]

variable [Ordered x]

theorem le_iff (hx : x.Sound) (hs : x.IsStore st) (hA : A ∈ st.tree) (hB : B ∈ st.tree) :
    (⟨A.root⟩ : Name x) ≤ ⟨B.root⟩ ↔ st.Anc A B := by
  refine (hs.below_iff hx hB).trans ⟨?_, fun hAB => ⟨A, hA, rfl, hAB⟩⟩
  rintro ⟨A', hA', e, hAB⟩
  exact hs.inj hA' hA e ▸ hAB

/-- **The limits of a node** with the blocks and the justified pair of a store stop the head at the
viable blocks of the store, at or above the root. The root can be another. -/
theorem stop_iff (hx : x.Sound) (hs : x.IsStore st) {K : Framed.Known (Name x)}
    (chains : ∀ a, a ∈ K.chains ↔ ∃ A ∈ st.tree, A.root = a.root)
    (justified : K.justified = x.pairOf st) (a : Name x) : a ∈ (K.limits x.record).stop ↔
      K.root ≤ a ∧ ∃ A ∈ st.tree, A.root = a.root ∧ st.IsViable A := by
  have hJ := (cache_invariants _ _ _ _ hs.reachable).2.1
  have hlt := hs.hj_lt
  obtain ⟨h1, B, hB, h2⟩ := hs.greatest hx
  have max : ∀ m, (∀ c ∈ K.chains, x.record.height c ≤ m) ↔ st.hmax ≤ m := by
    refine fun m => ⟨fun hm => h2 ▸ hm _ ((chains _).2 ⟨B, hB, rfl⟩), fun hm c hc => ?_⟩
    obtain ⟨A, hA, e⟩ := (chains c).1 hc
    obtain rfl : (⟨A.root⟩ : Name x) = c := Name.ext e
    exact (h1 A hA).trans hm
  change (a ∈ K.chains ∧ K.root ≤ a ∧ (_ ∨ _ ∧ _)) ↔ _
  rw [chains, max, max, justified]
  constructor
  · rintro ⟨⟨A, hA, e⟩, hK, hv⟩
    obtain rfl : (⟨A.root⟩ : Name x) = a := Name.ext e
    refine ⟨hK, A, hA, rfl, ?_⟩
    rw [hs.height hx hA] at hv
    rcases hv with hv | ⟨hv, hj⟩
    · exact .inl hv
    by_cases hm : st.hmax ≤ (st.σ A.root).h
    · exact .inl hm
    refine .inr ⟨by omega, ?_⟩
    by_cases hj1 : st.hj + 1 < st.hmax
    · exact .inl hj1
    have hj2 : st.hj = (st.σ A.root).h := by omega
    refine .inr ((hs.le_iff hx hJ hA).1 (hj _ ?_))
    have hpos := (FG.chain_invariants _ _ _ (held_certified hs.reachable hA).1).1
    rw [pairOf, ite_eq_left (by omega), hj2]
  · rintro ⟨hK, A, hA, e, hv⟩
    obtain rfl : (⟨A.root⟩ : Name x) = a := Name.ext e
    refine ⟨⟨A, hA, rfl⟩, hK, ?_⟩
    rw [hs.height hx hA]
    rcases hv with hv | ⟨hv, hj⟩
    · exact .inl hv
    refine .inr ⟨by omega, fun J hJ' => ?_⟩
    unfold pairOf at hJ'
    split_ifs at hJ' with h0
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hJ')
    have := (Prod.mk.inj (Option.some.inj hJ')).1
    rcases hj with hj | hj
    · omega
    · exact (hs.le_iff hx hJ hA).2 hj

/-! ## What a validator signs -/

/-- **The block that an attestation names** is the lowest one of its height on the chain that it is
for. -/
theorem signs_lowest (hx : x.Sound) (hs : x.IsStore st) (hB : B ∈ st.tree) {Λ Λ' : FG.Record}
    {v : Fin x.P.n} {y : FG.Att x.P.n}
    (h : Λ.createAtt v (st.σ (st.σ B.root).Th) = some (y, Λ')) :
    y.h = x.record.height ⟨B.root⟩ ∧ (⟨y.T⟩ : Name x) ≤ ⟨B.root⟩ ∧ x.record.height ⟨y.T⟩ = y.h ∧
      ∀ a < (⟨y.T⟩ : Name x), x.record.height a < y.h := by
  obtain ⟨E, hE, hr, hEB, -, hT, hh, hh'⟩ := entry_of_createAtt hs.reachable hB h
  rw [← hr, hs.height hx hB, hs.height hx hE]
  refine ⟨hh'.symm, (hs.le_iff hx hE hB).2 hEB, hh.trans hh', fun a ha => ?_⟩
  exact (hs.entry hx hE hT.symm .refl rfl a ha).trans_eq
    ((hs.height hx hE).trans (hh.trans hh'))

/-- **An entry state has not finalized the predecessor that it justified**: the pair that a
validator may vote for is still open there. -/
theorem _root_.Consensus.Layers.Slots.entry_open {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP} (hr : st.Reachable acp₀) {C : NodeBlock P ACP} (hC : C ∈ st.tree) :
    let σ := st.σ (st.σ C.root).Th
    σ.previousHeightJustified → σ.hF < σ.hj := by
  obtain ⟨⟨E, hE, hEr, -, -, hEe⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hr C hC
  dsimp only
  rw [← hEr]
  exact (hr.entry_facts hE (hEe.trans hEr.symm)).2

omit [Ordered x] in
/-- **A validator votes to finalize only what the chain that it signs for has justified**, with
enough votes to leave the height. -/
theorem signs_justified (hx : x.Sound) (hs : x.IsStore st) (hB : B ∈ st.tree) {Λ Λ' : FG.Record}
    {v : Fin x.P.n} {y : FG.Att x.P.n}
    (h : Λ.createAtt v (st.σ (st.σ B.root).Th) = some (y, Λ')) {q : Nat × Nat}
    (hq : y.fin = some q) : ∃ A ∈ st.tree, st.Anc A B ∧
      justified (⟨A.root⟩ : Name x) = some (q.1, ⟨q.2⟩) := by
  obtain ⟨E, hE, -, hEB, hTh, -⟩ := entry_of_createAtt hs.reachable hB h
  have hpair := ((FG.Record.createAtt_some h).2.2.2.2.1.symm.trans hq)
  rw [hTh] at hpair
  obtain ⟨h1, -, rfl⟩ := FG.Record.finalityPair_eq_some.1 hpair
  refine ⟨E, hE, hEB, ?_⟩
  unfold justified
  rw [hs.chain_eq hx hE, ite_eq_left (Nat.zero_lt_of_lt h1)]

end IsStore

end Consensus.Layers.Slots.Reading
end
