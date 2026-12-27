module
public import ConsensusLeanTest.Layers.Combined.TodayFinality
public import ConsensusLeanTest.Layers.Slots.TodayRunObligations
import ConsensusLeanTest.Layers.Check.TodayFinalityProof
import ConsensusLeanTest.Layers.Slots.TodayRunBlocks
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Steps

public section

/-! # Today's state transition moves finality as the paper level asks

`Today.Moves` for the blocks of a run of today's engine. A block that an honest node has is one step
of today's state transition above its parent (`Up`). The chain state counts the votes for its own
height and entry: every such vote on the chain has set its bits (`counted`), since a chain has no
vote for a height that it has not reached. So the quorums of `Moves.enough` and `Moves.timesOut` are
quorums of the state, and today's library says that they move the chain. -/

namespace Consensus.Goldilocks.FG

/-! ## Bits -/

namespace ChainState

variable {n : Nat}

/-- Counting a vote sets its bits and keeps the others. -/
private theorem process_bits (σ : ChainState n) (a : Att n) :
    σ.prog ⊆ (σ.processAtt a).prog ∧ σ.target ⊆ (σ.processAtt a).target ∧
      (∀ j, σ.fin j ⊆ (σ.processAtt a).fin j) ∧
      (a.h = σ.h → a.T = σ.Th → a.val ∈ (σ.processAtt a).prog ∧
        (a.timeout = false → a.val ∈ (σ.processAtt a).target)) ∧
      ∀ p ∈ σ.pending, a.fin = some p → a.val ∈ (σ.processAtt a).fin p.1 := by
  unfold processAtt
  refine ⟨?_, ?_, fun j => ?_, fun h1 h2 => ?_, fun p hp hf => ?_⟩
  · dsimp only; repeat' split
    all_goals first | exact subset_rfl | exact Finset.subset_insert _ _
  · dsimp only; repeat' split
    all_goals first | exact subset_rfl | exact Finset.subset_insert _ _
  · have key : ∀ p : Nat × Nat, σ.fin j ⊆
        Function.update σ.fin p.1 (insert a.val (σ.fin p.1)) j := fun p => by
      rw [Function.update_apply]
      split_ifs with h
      · exact h ▸ Finset.subset_insert _ _
      · exact subset_rfl
    dsimp only; repeat' split
    all_goals first | exact subset_rfl | exact key _
  · dsimp only
    rw [ite_eq_left ⟨h1, h2⟩]
    exact ⟨Finset.mem_insert_self _ _, fun h => by simp [h]⟩
  · rw [hf]
    dsimp only
    rw [ite_eq_left hp]
    split_ifs <;> simp

/-- Counting votes keeps the height, the entry and the pending pairs. -/
private theorem fold_same (σ : ChainState n) (atts : List (Att n)) :
    (atts.foldl processAtt σ).h = σ.h ∧ (atts.foldl processAtt σ).Th = σ.Th ∧
      (atts.foldl processAtt σ).pending = σ.pending := by
  obtain ⟨f, p, t, he⟩ := foldl_processAtt_eq σ atts
  rw [he]
  exact ⟨rfl, rfl, rfl⟩

/-- And so does counting the votes of a block. -/
private theorem fold_bits (atts : List (Att n)) : ∀ σ : ChainState n,
    σ.prog ⊆ (atts.foldl processAtt σ).prog ∧ σ.target ⊆ (atts.foldl processAtt σ).target ∧
      (∀ j, σ.fin j ⊆ (atts.foldl processAtt σ).fin j) ∧ ∀ a ∈ atts,
        (a.h = σ.h → a.T = σ.Th → a.val ∈ (atts.foldl processAtt σ).prog ∧
          (a.timeout = false → a.val ∈ (atts.foldl processAtt σ).target)) ∧
        ∀ p ∈ σ.pending, a.fin = some p → a.val ∈ (atts.foldl processAtt σ).fin p.1 := by
  induction atts with
  | nil => exact fun σ => ⟨subset_rfl, subset_rfl, fun _ => subset_rfl, by simp⟩
  | cons b atts ih =>
    intro σ
    obtain ⟨h1, h2, h3, h4, h5⟩ := process_bits σ b
    obtain ⟨g1, g2, g3, g4⟩ := ih (σ.processAtt b)
    obtain ⟨e1, e2, e3⟩ : (σ.processAtt b).h = σ.h ∧ (σ.processAtt b).Th = σ.Th ∧
      (σ.processAtt b).pending = σ.pending := fold_same σ [b]
    refine ⟨h1.trans g1, h2.trans g2, fun j => (h3 j).trans (g3 j), fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨fun e1 e2 => ⟨g1 (h4 e1 e2).1, fun h => g2 ((h4 e1 e2).2 h)⟩,
        fun p hp hf => g3 _ (h5 p hp hf)⟩
    · have := g4 a ha
      rw [e1, e2, e3] at this
      exact this

end ChainState

/-- What a chain state counts: `atts` are the votes on the chain. -/
private structure Counted {n : Nat} (σ : ChainState n) (atts : Set (Att n)) : Prop where
  reached : ∀ a ∈ atts, a.h ≤ σ.h
  bits : ∀ a ∈ atts, a.h = σ.h → a.T = σ.Th → a.val ∈ σ.prog ∧
    (a.timeout = false → a.val ∈ σ.target) ∧
      ∀ p ∈ σ.pending, a.fin = some p → a.val ∈ σ.fin p.1

namespace FGParams

variable (gp : FGParams) {σ σ' : ChainState gp.n} {B : FGBlock gp.n} {atts : Set (Att gp.n)}

/-- The state in which a block has counted its votes, before the height events. -/
private abbrev tally (σ : ChainState gp.n) (B : FGBlock gp.n) : ChainState gp.n :=
  B.atts.foldl ChainState.processAtt { σ with s := B.slot }

/-- **The votes of a block are counted with those before.** -/
private theorem tally_bits (h : gp.stateTransition σ B = some σ') (hσ : Counted σ atts)
    {a : Att gp.n} (ha : a ∈ atts ∨ a ∈ B.atts) : a.h ≤ σ.h ∧ (a.h = σ.h → a.T = σ.Th →
      a.val ∈ (gp.tally σ B).prog ∧ (a.timeout = false → a.val ∈ (gp.tally σ B).target) ∧
        ∀ p ∈ σ.pending, a.fin = some p → a.val ∈ (gp.tally σ B).fin p.1) := by
  obtain ⟨g1, g2, g3, g4⟩ := ChainState.fold_bits B.atts { σ with s := B.slot }
  rcases ha with ha | ha
  · refine ⟨hσ.reached a ha, fun e1 e2 => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hσ.bits a ha e1 e2
    exact ⟨g1 h1, fun h => g2 (h2 h), fun p hp hf => g3 _ (h3 p hp hf)⟩
  · refine ⟨?_, fun e1 e2 => ⟨((g4 a ha).1 e1 e2).1, ((g4 a ha).1 e1 e2).2, (g4 a ha).2⟩⟩
    rcases ((gp.stateTransition_eq_some.1 h).1.2 a ha).2 with h | ⟨_, _, _, _, h⟩
    exacts [h.1.le, h.le]

private theorem counted_step (h : gp.stateTransition σ B = some σ') (hσ : Counted σ atts) :
    Counted σ' (atts ∪ {a | a ∈ B.atts}) := by
  obtain ⟨F, hF, σ₁, rfl, -, hc⟩ := QuorumStep.heightEvents_cases (gp.quorum.On (σ.chain ++ [B]))
    gp.δt { gp.tally σ B with L := B.root, chain := σ.chain ++ [B] }
  rw [(gp.stateTransition_eq_some.1 h).2] at hc
  obtain ⟨hh, hT, hp⟩ : (gp.tally σ B).h = σ.h ∧ (gp.tally σ B).Th = σ.Th ∧
    (gp.tally σ B).pending = σ.pending := ChainState.fold_same { σ with s := B.slot } B.atts
  have key := fun a ha => gp.tally_bits h hσ (a := a) ha
  rcases hc with ⟨-, hc⟩ | ⟨-, -, hc⟩ | ⟨-, -, hc⟩ <;> rw [hc]
  · refine ⟨fun a ha => ?_, fun a ha e => ?_⟩ <;> have := (key a ha).1
    · change a.h ≤ (gp.tally σ B).h + 1; omega
    · have e : a.h = (gp.tally σ B).h + 1 := e
      omega
  · refine ⟨fun a ha => ?_, fun a ha e => ?_⟩ <;> have := (key a ha).1
    · change a.h ≤ (gp.tally σ B).h + 1; omega
    · have e : a.h = (gp.tally σ B).h + 1 := e
      omega
  · refine ⟨fun a ha => (key a ha).1.trans_eq hh.symm, fun a ha e1 e2 => ?_⟩
    obtain ⟨h1, h2, h3⟩ := (key a ha).2 (e1.trans hh) (e2.trans hT)
    exact ⟨h1, h2, fun p hp' => h3 p (hp ▸ List.mem_of_mem_filter hp')⟩

end FGParams

end Consensus.Goldilocks.FG

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Goldilocks.Store ProtocolBlocks Finality Layers.Today

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ## The votes and slots of the run -/

/-- An attestation as a vote for finality. -/
@[expose] def voteOf (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (a : FG.Att (Fintype.card V)) : FinalityVote (Name S rho hn) :=
  ⟨a.h, ⟨a.T⟩, a.timeout, a.fin.map fun p => (p.1, ⟨p.2⟩)⟩

/-- The votes on the chain of a block. -/
@[expose] def votesOn (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (b : Name S rho hn) : Set (V × FinalityVote (Name S rho hn)) :=
  {x | ∃ a ∈ onChain S rho hn b, x = (rho.key a.val, voteOf S rho hn a)}

open Classical in
/-- The slot of a block. A name that no honest node has a block for has no votes, and gets a slot
after genesis. -/
@[expose] noncomputable def slotOf (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (a : Name S rho hn) : Nat :=
  if a.root = S.genesisRoot then 0
  else if h : ∃ A, Is S rho hn a A then h.choose.slot else 1

theorem slotOf_eq (hc : Clean S rho on) {A : Blk (params (E := E) S hn)} (hA : A ∈ held S rho hn)
    (h0 : A.root ≠ S.genesisRoot) : slotOf S rho hn ⟨A.root⟩ = A.slot := by
  have h : ∃ B, Is S rho hn (⟨A.root⟩ : Name S rho hn) B := ⟨A, hA, rfl⟩
  unfold slotOf
  rw [ite_eq_right h0, dite_eq_left h, (coherent hc).1 h.choose_spec.1 hA h.choose_spec.2]

/-! ## A block above its parent -/

/-- **A block is one step above its parent.** `A` is the parent of `B`. -/
private structure Up [Ordered S rho hn] (A B : Blk (params (E := E) S hn)) : Prop where
  lower : A ∈ held S rho hn
  upper : B ∈ held S rho hn
  other : B.root ≠ S.genesisRoot
  below : ∀ x : Name S rho hn, x ≤ ⟨B.root⟩ ↔ x = ⟨B.root⟩ ∨ x ≤ ⟨A.root⟩
  slot : A.slot < B.slot
  state : (params (E := E) S hn).toParams.fg.chainState (chain S rho hn ⟨A.root⟩).chain =
    some (chain S rho hn ⟨A.root⟩)
  step : (params (E := E) S hn).toParams.fg.stateTransition (chain S rho hn ⟨A.root⟩) B.fgView =
    some (chain S rho hn ⟨B.root⟩)

variable [Ordered S rho hn]

private theorem up_of (hc : Clean S rho on) {B : Blk (params (E := E) S hn)}
    (hB : B ∈ held S rho hn) (h0 : B.root ≠ S.genesisRoot) :
    ∃ A, Up (S := S) (rho := rho) (hn := hn) A B := by
  obtain ⟨y, i, t, ht, h1, h2, hBt⟩ := id hB
  have hr := reachable hc ht h1 h2
  obtain ⟨-, htr, -, hall⟩ := accepted_tree _ _ _ _ hr
  rcases (hall B hBt).cases_tail with hg | ⟨A, -, hAB⟩
  · exact absurd (congrArg Block.root hg) h0
  obtain ⟨X, hX, eX, hst⟩ := hr.step_σ hBt hAB.2.2
  obtain rfl : X = A := htr.1 hX hAB.1 eX
  have eA := chain_eq hc ht h1 h2 hX
  have eB := chain_eq hc ht h1 h2 hBt
  refine ⟨X, ⟨y, i, t, ht, h1, h2, hX⟩, hB, h0, fun x => ?_, htr.2 _ hX _ hBt hAB.2.2, ?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨Z, hZ, eZ, hZB⟩ := (below_iff hc ht h1 h2 hBt).1 h
      rcases anc_parent hX hAB.2.2 hZB with rfl | h
      · exact .inl (Name.ext eZ.symm)
      · exact .inr ((below_iff hc ht h1 h2 hX).2 ⟨Z, hZ, eZ, h⟩)
    · rintro (rfl | h)
      · exact le_rfl
      · exact h.trans ((below_iff hc ht h1 h2 hBt).2 ⟨X, hX, rfl, .single hAB⟩)
  · rw [eA]
    exact (held_certified hr hX).1
  · rw [eA, eB]
    exact hst

private theorem Up.lt {A B : Blk (params (E := E) S hn)}
    (h : Up (S := S) (rho := rho) (hn := hn) A B) (hc : Clean S rho on) :
    (⟨A.root⟩ : Name S rho hn) < ⟨B.root⟩ :=
  lt_of_le_of_ne ((h.below _).2 (.inr le_rfl)) fun e =>
    h.slot.ne (congrArg Block.slot ((coherent hc).1 h.lower h.upper (congrArg Name.root e)))

/-- A name that no honest node has a block for lies right above genesis, and has its state. -/
private theorem unknown {b : Name S rho hn} (h : ¬ ∃ B, Is S rho hn b B) :
    (∀ a ≤ b, a = b ∨ a = ⊥) ∧ onChain S rho hn b = onChain S rho hn ⊥ ∧
      chain S rho hn b = FG.ChainState.init (params (E := E) S hn).toParams.fg := by
  have h1 : ∀ a ≤ b, a = b ∨ a = ⊥ := by
    rintro a (h' | h' | ⟨_, B, _, hB, _⟩)
    exacts [.inl h', .inr (Name.ext h'), absurd ⟨B, hB⟩ h]
  refine ⟨h1, Set.ext fun x => ?_, dite_eq_right ?_⟩
  · constructor
    · rintro ⟨y, Y, hy, hY, ha⟩
      rcases h1 y hy with rfl | rfl
      · exact absurd ⟨Y, hY⟩ h
      · exact ⟨⊥, Y, .inl rfl, hY, ha⟩
    · rintro ⟨y, Y, hy, hY, ha⟩
      exact ⟨y, Y, le_trans (show y ≤ ⊥ from hy) bot_le, hY, ha⟩
  · rintro ⟨_, ⟨y, i, t, h0, h1, h2, rfl⟩, A, hA, e⟩
    exact h ⟨A, ⟨y, i, t, h0, h1, h2, hA⟩, e⟩

/-- Genesis has the initial state. -/
private theorem chain_bot (hc : Clean S rho on) : chain S rho hn ⊥ =
    FG.ChainState.init (params (E := E) S hn).toParams.fg := by
  by_cases h : ∃ B, Is S rho hn (⊥ : Name S rho hn) B
  · obtain ⟨B, hB, e⟩ := h
    obtain ⟨y, i, t, ht, h1, h2, hBt⟩ := id hB
    have := chain_eq hc ht h1 h2 hBt
    rw [show (⟨B.root⟩ : Name S rho hn) = ⊥ from Name.ext e,
      show B.root = (params (E := E) S hn).toParams.genesisRoot from e] at this
    exact this.trans (reachable hc ht h1 h2).σ_genesis
  · exact (unknown h).2.2

/-- No votes lie on genesis. -/
private theorem on_bot (hV : (text S rho hn).Valid) : onChain S rho hn ⊥ = ∅ :=
  Set.eq_empty_of_forall_notMem fun a ha => by
    have : (rho.key a.val, a.h, (⟨a.T⟩ : Name S rho hn)) ∈ (text S rho hn).record.leaving ⊥ :=
      ⟨a, ha, rfl⟩
    rw [hV.genesis.1] at this
    exact this

/-- The votes on a block are its own and those on its parent. -/
private theorem Up.onChain {A B : Blk (params (E := E) S hn)}
    (h : Up (S := S) (rho := rho) (hn := hn) A B) (hc : Clean S rho on) :
    onChain S rho hn ⟨B.root⟩ = onChain S rho hn ⟨A.root⟩ ∪ {a | a ∈ B.fgView.atts} := by
  ext x
  constructor
  · rintro ⟨y, Y, hy, hY, hx⟩
    rcases (h.below y).1 hy with rfl | hy
    · obtain rfl := (coherent hc).1 hY.1 h.upper hY.2
      exact .inr hx
    · exact .inl ⟨y, Y, hy, hY, hx⟩
  · rintro (⟨y, Y, hy, hY, hx⟩ | hx)
    · exact ⟨y, Y, (h.below y).2 (.inr hy), hY, hx⟩
    · exact ⟨⟨B.root⟩, B, .inl rfl, ⟨h.upper, rfl⟩, hx⟩

/-- Induction over the blocks that honest nodes had, from genesis. -/
private theorem climb (hc : Clean S rho on) {P : Name S rho hn → Prop} (h0 : P ⊥)
    (step : ∀ A B, Up (S := S) (rho := rho) (hn := hn) A B → P ⟨A.root⟩ → P ⟨B.root⟩) :
    ∀ n, ∀ B ∈ held S rho hn, B.slot ≤ n → P ⟨B.root⟩ := by
  intro n
  induction n with
  | zero =>
    intro B hB hs
    by_cases e : B.root = S.genesisRoot
    · rwa [show (⟨B.root⟩ : Name S rho hn) = ⊥ from Name.ext e]
    · obtain ⟨A, h⟩ := up_of hc hB e
      exact absurd h.slot (by omega)
  | succ n ih =>
    intro B hB hs
    by_cases e : B.root = S.genesisRoot
    · rwa [show (⟨B.root⟩ : Name S rho hn) = ⊥ from Name.ext e]
    · obtain ⟨A, h⟩ := up_of hc hB e
      exact step A B h (ih A h.lower (by have := h.slot; omega))

/-- **The state of a block counts the votes on its chain.** -/
private theorem counted (hc : Clean S rho on) (hV : (text S rho hn).Valid)
    {B : Blk (params (E := E) S hn)} (hB : B ∈ held S rho hn) :
    FG.Counted (chain S rho hn ⟨B.root⟩) (onChain S rho hn ⟨B.root⟩) := by
  refine climb hc (P := fun b => FG.Counted (chain S rho hn b) (onChain S rho hn b)) ?_
    (fun A B h hA => ?_) _ B hB le_rfl
  · rw [on_bot hV]
    exact ⟨fun _ h => h.elim, fun _ h => h.elim⟩
  · rw [h.onChain hc]
    exact FG.FGParams.counted_step _ h.step hA

/-- **The entry in the state is the block with which the chain came to its height**, at its
slot. -/
theorem entry (hc : Clean S rho on) (hV : (text S rho hn).Valid) (b : Name S rho hn) :
    (text S rho hn).record.Enters b ⟨(chain S rho hn b).Th⟩ ∧
      slotOf S rho hn ⟨(chain S rho hn b).Th⟩ = (chain S rho hn b).ThSlot := by
  have h0 : (text S rho hn).record.Enters ⊥ ⟨(chain S rho hn ⊥).Th⟩ ∧
      slotOf S rho hn ⟨(chain S rho hn ⊥).Th⟩ = (chain S rho hn ⊥).ThSlot := by
    rw [chain_bot hc]
    exact ⟨⟨le_rfl, rfl, fun a ha => absurd ha not_lt_bot⟩, ite_eq_left rfl⟩
  by_cases hk : ∃ B, Is S rho hn b B
  · obtain ⟨B, hB, e⟩ := hk
    obtain rfl : (⟨B.root⟩ : Name S rho hn) = b := Name.ext e
    refine climb hc (P := fun b => (text S rho hn).record.Enters b ⟨(chain S rho hn b).Th⟩ ∧
      slotOf S rho hn ⟨(chain S rho hn b).Th⟩ = (chain S rho hn b).ThSlot) h0
      (fun A B h ⟨h1, h2⟩ => ?_) _ B hB le_rfl
    rcases FG.FGParams.stateTransition_ThSlot _ h.step with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · rw [e3, e2]
      exact ⟨enters_up (h.lt hc).le e1.symm h1, h2⟩
    · rw [e3, e2]
      refine ⟨⟨le_rfl, rfl, fun a ha => ?_⟩, slotOf_eq hc h.upper h.other⟩
      refine (hV.grows _ _ (((h.below a).1 ha.le).resolve_left ha.ne)).trans_lt ?_
      change (chain S rho hn _).h < (chain S rho hn _).h
      omega
  · obtain ⟨h1, -, h3⟩ := unknown hk
    rw [h3]
    rw [chain_bot hc] at h0
    refine ⟨⟨bot_le, ?_, fun a ha => absurd ha not_lt_bot⟩, h0.2⟩
    change (chain S rho hn ⊥).h = (chain S rho hn b).h
    rw [h3, chain_bot hc]

/-! ## Quorums -/

omit [Ordered S rho hn] in
/-- Two thirds of the validators are a quorum today. -/
private theorem quorum (hc : Clean S rho on) {c : List (FG.FGBlock (params (E := E) S hn).n)}
    {T : Name S rho hn} {A : Set V} (hA : twoThirds V (Name S rho hn) T A)
    {Q : Finset (Fin (Fintype.card V))} (hQ : ∀ u ∈ A, rho.ownKey u ∈ Q) :
    (params (E := E) S hn).toParams.fg.quorum.On c Q := by
  have hq : (params (E := E) S hn).toParams.fg.quorum = .stock _ _ := hc.quorum.quorum_eq _
  have h1 : A.ncard ≤ Q.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn rho.ownKey hQ rho.key.symm.injective.injOn (Set.toFinite _)
  have h2 : 2 * Nat.card V ≤ 3 * A.ncard := hA
  rw [Nat.card_eq_fintype_card] at h2
  rw [hq]
  refine decide_eq_true (?_ : (2 * Fintype.card V + 2) / 3 ≤ Q.card)
  omega

omit [Ordered S rho hn] in
private theorem no_quorum {T : Name S rho hn} {A : Set V} (hA : ∀ u, u ∉ A) :
    ¬ twoThirds V (Name S rho hn) T A := by
  rw [Set.eq_empty_of_forall_notMem hA]
  unfold twoThirds
  rw [Set.ncard_empty, Nat.card_eq_fintype_card]
  omega

omit [Ordered S rho hn] in
private theorem pair_iff {n k r : Nat} {T : Name S rho hn} :
    (if 0 < n then some (n, (⟨r⟩ : Name S rho hn)) else none) = some (k, T) ↔
      0 < n ∧ n = k ∧ ⟨r⟩ = T := by
  split_ifs with h <;> simp [h]

omit [Ordered S rho hn] in
private theorem justified_iff {b T : Name S rho hn} {k : Nat} :
    (text S rho hn).justified b = some (k, T) ↔ 0 < (chain S rho hn b).hj ∧
      (chain S rho hn b).hj = k ∧ ⟨(chain S rho hn b).J⟩ = T := pair_iff

omit [Ordered S rho hn] in
private theorem final_iff {b T : Name S rho hn} {k : Nat} :
    (text S rho hn).record.final b = some (k, T) ↔ 0 < (chain S rho hn b).hF ∧
      (chain S rho hn b).hF = k ∧ ⟨(chain S rho hn b).F⟩ = T := pair_iff

/-- What a covering says: the upper block is one step above the lower, or no honest node had it. -/
private theorem covers (hc : Clean S rho on) {a b : Name S rho hn} (h : a ⋖ b) :
    (∃ A B, Up (S := S) (rho := rho) (hn := hn) A B ∧ a = ⟨A.root⟩ ∧ b = ⟨B.root⟩) ∨
      a = ⊥ ∧ ¬ ∃ B, Is S rho hn b B := by
  by_cases hk : ∃ B, Is S rho hn b B
  · obtain ⟨B, hB, e⟩ := hk
    obtain rfl : (⟨B.root⟩ : Name S rho hn) = b := Name.ext e
    obtain ⟨A, hA⟩ := up_of hc hB fun e => not_lt_bot (h.1.trans_eq (Name.ext e))
    refine .inl ⟨A, B, hA, ?_, rfl⟩
    exact (((hA.below a).1 h.1.le).resolve_left h.1.ne).lt_or_eq.resolve_left
      fun hl => h.2 hl (hA.lt hc)
  · exact .inr ⟨((unknown hk).1 a h.1.le).resolve_left h.1.ne, hk⟩

/-- **What a chain finalized, it justified**, or something later. -/
theorem final_justified (hc : Clean S rho on) (b : Name S rho hn) (p : Nat × Name S rho hn)
    (h : (text S rho hn).record.final b = some p) :
    ∃ q, (text S rho hn).justified b = some q ∧ p.1 ≤ q.1 := by
  have key : (chain S rho hn b).hF ≤ (chain S rho hn b).hj := by
    by_cases hk : ∃ B, Is S rho hn b B
    · obtain ⟨B, ⟨y, i, t, h0, h1, h2, hB⟩, e⟩ := hk
      obtain rfl : (⟨B.root⟩ : Name S rho hn) = b := Name.ext e
      rw [chain_eq hc h0 h1 h2 hB]
      exact (FG.chain_invariants _ _ _
        (ProtocolBlocks.held_certified (reachable hc h0 h1 h2) hB).1).2.1
    · rw [(unknown hk).2.2]
      exact le_rfl
  change (if 0 < (chain S rho hn b).hF then some _ else none) = some p at h
  split_ifs at h with h0
  cases h
  exact ⟨_, ite_eq_left (h0.trans_le key), key⟩

/-- **Today's state transition moves finality** as the paper level asks. -/
theorem moves (hc : Clean S rho on) (hV : (text S rho hn).Valid)
    {e : FinalityRun V (Name S rho hn)} (hs : e.slot = slotOf S rho hn)
    (hv : e.votes = votesOn S rho hn) (hδ : e.timeout = S.δt) :
    Moves (text S rho hn).record (text S rho hn).justified e := by
  have hg := hV.grows
  have the {a T : Name S rho hn} (h : (text S rho hn).record.Enters a T) :
      T = ⟨(chain S rho hn a).Th⟩ :=
    have h' := (entry hc hV a).1
    first_one h.first h'.first (h.2.1.trans h'.2.1.symm) (hV.rules.tree _ _ _ h.1 h'.1)
  have novotes {b : Name S rho hn} (hk : ¬ ∃ B, Is S rho hn b B) {y} :
      y ∉ onChain S rho hn b := by
    rw [(unknown hk).2.1, on_bot hV]
    exact id
  -- one step of the slots
  have slots : ∀ a b : Name S rho hn, a ⋖ b → slotOf S rho hn a < slotOf S rho hn b := by
    intro a b h
    rcases covers hc h with ⟨A, B, hU, rfl, rfl⟩ | ⟨rfl, hk⟩
    · rw [slotOf_eq hc hU.upper hU.other]
      by_cases h0 : A.root = S.genesisRoot
      · exact (ite_eq_left h0).trans_lt ((Nat.zero_le _).trans_lt hU.slot)
      · rw [slotOf_eq hc hU.lower h0]
        exact hU.slot
    · refine (ite_eq_left rfl).trans_lt ?_
      unfold slotOf
      rw [ite_eq_right (show ¬ b.root = S.genesisRoot from fun h' => h.1.ne (Name.ext h').symm),
        dite_eq_right hk]
      exact Nat.one_pos
  -- facts about one step give facts about chains
  have along : ∀ {P : Name S rho hn → Name S rho hn → Prop}, (∀ a, P a a) →
      (∀ a b c, P a b → b ⋖ c → P a c) → ∀ a b, a ≤ b → P a b := by
    intro P h0 h1 a b hab
    have hf : ({x | a ≤ x ∧ x ≤ b} : Set (Name S rho hn)).Finite :=
      (hV.finite b).subset fun x hx => hx.2
    by_contra hab'
    have hf' : ({c | (a ≤ c ∧ c ≤ b) ∧ ¬ P a c} : Set (Name S rho hn)).Finite :=
      hf.subset fun x hx => hx.1
    obtain ⟨c, hc⟩ := hf'.exists_minimal ⟨b, ⟨hab, le_rfl⟩, hab'⟩
    obtain ⟨⟨h2, h3⟩, h4⟩ := hc.prop
    have hlt : a < c := lt_of_le_of_ne h2 fun e => h4 (e ▸ h0 a)
    have hf'' : ({x | a ≤ x ∧ x < c} : Set (Name S rho hn)).Finite :=
      hf.subset fun x hx => ⟨hx.1, hx.2.le.trans h3⟩
    obtain ⟨d, hd⟩ := hf''.exists_maximal ⟨a, le_rfl, hlt⟩
    refine h4 (h1 a d c (by_contra fun hn' => ?_) ⟨hd.prop.2, fun x h5 h6 => ?_⟩)
    · exact hd.prop.2.not_ge (hc.2 ⟨⟨hd.prop.1, hd.prop.2.le.trans h3⟩, hn'⟩ hd.prop.2.le)
    · exact h5.not_ge (hd.2 ⟨hd.prop.1.trans h5.le, h6⟩ h5.le)
  constructor
  · exact hV.finite
  · intro a b h
    rw [hs]
    exact (along (P := fun a b => a = b ∨ slotOf S rho hn a < slotOf S rho hn b)
      (fun _ => .inl rfl) (fun a b c h h' => .inr (h.elim (fun h => h ▸ slots b c h')
        fun h => h.trans (slots b c h'))) a b h.le).resolve_left h.ne
  · intro b u h T
    rw [hv]
    constructor
    · rintro ⟨y, hy, e⟩
      cases e
      exact ⟨_, ⟨y, hy, rfl⟩, rfl, rfl⟩
    · rintro ⟨_, ⟨y, hy, e⟩, rfl, rfl⟩
      cases e
      exact ⟨y, hy, rfl⟩
  · -- one step
    intro a b hab T hT
    rcases covers hc hab with ⟨A, B, hU, rfl, rfl⟩ | ⟨rfl, hk⟩
    swap
    · refine .inl ?_
      change (chain S rho hn b).h = (chain S rho hn ⊥).h ∧ (if 0 < (chain S rho hn b).hj then
        some ((chain S rho hn b).hj, (⟨(chain S rho hn b).J⟩ : Name S rho hn)) else none) =
          if 0 < (chain S rho hn ⊥).hj then some ((chain S rho hn ⊥).hj, ⟨_⟩) else none
      rw [(unknown hk).2.2, chain_bot hc]
      exact ⟨rfl, rfl⟩
    obtain ⟨g1, g2, g3, g4, -⟩ := FG.height_step _ _ _ _ _ hU.state hU.step
    obtain ⟨-, -, i3, -⟩ := FG.chain_invariants _ _ _ hU.state
    have eT := the hT
    have hsl := (entry hc hV (⟨A.root⟩ : Name S rho hn)).2
    rw [← eT] at hsl
    have just : (chain S rho hn ⟨B.root⟩).hj = (chain S rho hn ⟨A.root⟩).hj →
        (chain S rho hn ⟨B.root⟩).J = (chain S rho hn ⟨A.root⟩).J →
          (text S rho hn).justified ⟨B.root⟩ = (text S rho hn).justified ⟨A.root⟩ := fun e1 e2 => by
      change (if 0 < (chain S rho hn _).hj then some ((chain S rho hn _).hj, _) else none) = _
      rw [e1, e2]
      rfl
    rcases g1 with g1 | g1
    · obtain ⟨-, e1, e2⟩ := g4 g1
      exact .inl ⟨g1, just e2 e1⟩
    refine .inr ⟨g1, ?_⟩
    rcases (Goldilocks.Store.step_fields hU.step).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · refine .inr ⟨just e2 e1, ?_⟩
      rw [hs, hδ, hsl, slotOf_eq hc hU.upper hU.other]
      by_contra hlt
      have := (FG.FGParams.early_cross_justifies _ hU.step g1 (not_le.1 hlt)).1
      omega
    · refine .inl ⟨justified_iff.2 ⟨by omega, e2, ?_⟩, fun h J hJ hh => ?_⟩
      · rw [e1, eT]
      · obtain ⟨h1, h2, -⟩ := justified_iff.1 hJ
        have hh : h + 1 = (chain S rho hn ⟨A.root⟩).h := hh
        have := FG.FGParams.previousHeightJustified_justify_finalizes _ hU.step
          ⟨h1, by omega⟩ e2
        exact ⟨_, final_iff.2 ⟨by omega, this.trans h2, rfl⟩⟩
  · -- finality does not go back
    refine along (P := fun a b => ∀ p, (text S rho hn).record.final a = some p →
      ∃ q, (text S rho hn).record.final b = some q ∧ p.1 ≤ q.1) (fun a p hp => ⟨p, hp, le_rfl⟩)
      fun a b c h hbc p hp => ?_
    obtain ⟨⟨q, Q⟩, hq, hpq⟩ := h p hp
    obtain ⟨h1, h2, -⟩ := final_iff.1 hq
    rcases covers hc hbc with ⟨A, B, hU, rfl, rfl⟩ | ⟨rfl, hk⟩
    · obtain ⟨-, -, g3, -⟩ := FG.height_step _ _ _ _ _ hU.state hU.step
      exact ⟨((chain S rho hn ⟨B.root⟩).hF, ⟨(chain S rho hn ⟨B.root⟩).F⟩),
        final_iff.2 ⟨by omega, rfl, rfl⟩, by dsimp only at hpq ⊢; omega⟩
    · rw [chain_bot hc] at h1
      exact absurd h1 (lt_irrefl 0)
  · -- a quorum of votes that are no timeouts
    intro a b hab T hT hq
    rw [hv] at hq
    rcases covers hc hab with ⟨A, B, hU, rfl, rfl⟩ | ⟨rfl, hk⟩
    swap
    · exact absurd hq (no_quorum fun u ⟨_, ⟨_, hy, _⟩, _⟩ => novotes hk hy)
    obtain rfl := the hT
    have hA := counted hc hV hU.lower
    obtain ⟨-, -, i3, -⟩ := FG.chain_invariants _ _ _ hU.state
    have bits : ∀ {x}, x ∈ onChain S rho hn ⟨B.root⟩ → x ∈ onChain S rho hn ⟨A.root⟩ ∨
        x ∈ B.fgView.atts := fun hx => by rwa [hU.onChain hc] at hx
    have h0 : (chain S rho hn ⟨B.root⟩).hj = (chain S rho hn ⟨A.root⟩).h := by
      refine (FG.FGParams.justify_of_target_chain _ hU.state hU.step (quorum hc hq ?_)
        fun hb hp => quorum hc hq ?_).1
      · rintro _ ⟨_, ⟨y, hy, e⟩, h1, h2, h3, -⟩
        cases e
        rw [show rho.ownKey (rho.key y.val) = y.val from rho.key.symm_apply_apply _]
        exact ((FG.FGParams.tally_bits _ hU.step hA (bits hy)).2 h1
          (congrArg Name.root h2)).2.1 h3
      · rintro _ ⟨_, ⟨y, hy, e⟩, h1, h2, -, h4⟩
        cases e
        rw [show rho.ownKey (rho.key y.val) = y.val from rho.key.symm_apply_apply _]
        refine ((FG.FGParams.tally_bits _ hU.step hA (bits hy)).2 h1
          (congrArg Name.root h2)).2.2 _ hp ?_
        have h5 : y.fin.map _ = some _ := h4 _ _ (justified_iff.2 ⟨hb.1, rfl, rfl⟩) hb.2
        obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 h5
        injection e with e1 e2
        exact hq.trans (congrArg some (Prod.ext e1 (congrArg Name.root e2)))
    obtain ⟨g1, -, -, g4, -⟩ := FG.height_step _ _ _ _ _ hU.state hU.step
    change (chain S rho hn _).h < (chain S rho hn _).h
    rcases g1 with g1 | g1
    · have := (g4 g1).2.2
      omega
    · omega
  · -- after the timeout
    intro a b hab T hT hs' hq
    rcases covers hc hab with ⟨A, B, hU, rfl, rfl⟩ | ⟨rfl, hk⟩
    swap
    · exact absurd hq (no_quorum fun u ⟨_, hy, _⟩ => novotes hk hy)
    obtain rfl := the hT
    have hA := counted hc hV hU.lower
    rw [hs, hδ, (entry hc hV (⟨A.root⟩ : Name S rho hn)).2, slotOf_eq hc hU.upper hU.other] at hs'
    have : (chain S rho hn ⟨B.root⟩).h = (chain S rho hn ⟨A.root⟩).h + 1 := by
      refine FG.FGParams.cross_of_progress _ hU.step (quorum hc hq ?_) hs'
      rintro u ⟨y, hy, e⟩
      injection e with e1 e2
      injection e2 with e2 e3
      rw [e1, show rho.ownKey (rho.key y.val) = y.val from rho.key.symm_apply_apply _]
      have hy : y ∈ onChain S rho hn ⟨B.root⟩ := hy
      rw [hU.onChain hc] at hy
      exact ((FG.FGParams.tally_bits _ hU.step hA hy).2 e2.symm (congrArg Name.root e3).symm).1
    change (chain S rho hn _).h < (chain S rho hn _).h
    omega

end Consensus.Layers.Slots.TodayRun
end
