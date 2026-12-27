module
public import ConsensusLeanTest.Layers.Combined.TodayFinality
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Client
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
import ConsensusLeanTest.Layers.Check.TodayFinalityProof
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Steps

public section

/-! # Today's state transition moves finality as the paper level asks

`Today.Moves` for the chains of any engine with today's finality part. `Stepped` says how its blocks
have chain states: a block is one step of today's state transition above its parent, or it changes
nothing (a payload, or a block that no honest node had). The chain state counts the votes for its
own height and entry: every such vote on the chain has set its bits (`counted`), since a chain has
no vote for a height that it has not reached. So the quorums of `Moves.enough` and `Moves.timesOut`
are quorums of the state, and today's library says that they move the chain. -/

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

namespace Consensus.Layers.Slots

open Chain Goldilocks Finality Layers.Today

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {gp : FG.FGParams}
  {key : Fin gp.n → V} {name : Nat → B} {chain : B → FG.ChainState gp.n}
  {votes : B → Set (FG.Att gp.n)} {slot : B → Nat}

/-- **Each block has a chain state**, one step of today's state transition above that of its parent,
or the same. `votes` are the attestations on the chain of a block. -/
structure Stepped (gp : FG.FGParams) (key : Fin gp.n → V) (name : Nat → B)
    (chain : B → FG.ChainState gp.n) (votes : B → Set (FG.Att gp.n)) (slot : B → Nat) : Prop where
  tree : Tree B
  finite : ∀ b : B, ({a | a ≤ b} : Set B).Finite
  /-- Today's quorum is two thirds of all validators. -/
  quorum : gp.quorum = .stock _ gp.hn
  all : gp.n = Nat.card V
  names : name.Injective
  genesis : name (FG.ChainState.init gp).Th = ⊥
  start : chain ⊥ = FG.ChainState.init gp ∧ votes ⊥ = ∅ ∧ slot ⊥ = 0
  state : ∀ b, gp.chainState (chain b).chain = some (chain b)
  step : ∀ a b, a ⋖ b →
    (∃ D : FG.FGBlock gp.n, gp.stateTransition (chain a) D = some (chain b) ∧ b = name D.root ∧
      slot b = D.slot ∧ slot a < slot b ∧ votes b = votes a ∪ {y | y ∈ D.atts}) ∨
    chain b = chain a ∧ votes b = votes a ∧ (slot b = slot a ∨ votes b = ∅ ∧ slot a ≤ slot b)

/-- An attestation as a vote for finality. -/
@[expose] def readVote (name : Nat → B) (y : FG.Att gp.n) : FinalityVote B :=
  ⟨y.h, name y.T, y.timeout, y.fin.map fun p => (p.1, name p.2)⟩

/-- **What is read off the chain states.** -/
structure ReadsStates (name : Nat → B) (chain : B → FG.ChainState gp.n) (key : Fin gp.n → V)
    (votes : B → Set (FG.Att gp.n)) (f : Record V B) (justified : B → Option (Nat × B)) :
    Prop where
  height : ∀ b, f.height b = (chain b).h
  final : ∀ b, f.final b = if 0 < (chain b).hF then some ((chain b).hF, name (chain b).F) else none
  justified : ∀ b, justified b = if 0 < (chain b).hj then some ((chain b).hj, name (chain b).J)
    else none
  leaving : ∀ b, f.leaving b = {p | ∃ y ∈ votes b, p = (key y.val, y.h, name y.T)}

namespace Stepped

variable (H : Stepped gp key name chain votes slot) {f : Record V B}
  {justified : B → Option (Nat × B)} (F : ReadsStates name chain key votes f justified)
include H

omit [Finite V] in
/-- Facts about one step give facts about chains. -/
theorem along {P : B → B → Prop} (h0 : ∀ a, P a a) (h1 : ∀ a b c, P a b → b ⋖ c → P a c) :
    ∀ a b, a ≤ b → P a b := by
  intro a b hab
  have hf : ({x | a ≤ x ∧ x ≤ b} : Set B).Finite := (H.finite b).subset fun x hx => hx.2
  by_contra hab'
  have hf' : ({c | (a ≤ c ∧ c ≤ b) ∧ ¬ P a c} : Set B).Finite := hf.subset fun x hx => hx.1
  obtain ⟨c, hc⟩ := hf'.exists_minimal ⟨b, ⟨hab, le_rfl⟩, hab'⟩
  obtain ⟨⟨h2, h3⟩, h4⟩ := hc.prop
  have hlt : a < c := lt_of_le_of_ne h2 fun e => h4 (e ▸ h0 a)
  have hf'' : ({x | a ≤ x ∧ x < c} : Set B).Finite :=
    hf.subset fun x hx => ⟨hx.1, hx.2.le.trans h3⟩
  obtain ⟨d, hd⟩ := hf''.exists_maximal ⟨a, le_rfl, hlt⟩
  refine h4 (h1 a d c (by_contra fun hn' => ?_) ⟨hd.prop.2, fun x h5 h6 => ?_⟩)
  · exact hd.prop.2.not_ge (hc.2 ⟨⟨hd.prop.1, hd.prop.2.le.trans h3⟩, hn'⟩ hd.prop.2.le)
  · exact h5.not_ge (hd.2 ⟨hd.prop.1.trans h5.le, h6⟩ h5.le)

omit [Finite V] in
/-- The slot grows where the height grows. -/
theorem rises (a b : B) (h : a ≤ b) :
    slot a ≤ slot b ∧ (chain a).h ≤ (chain b).h ∧
      ((chain a).h < (chain b).h → slot a < slot b) := by
  refine H.along (P := fun a b => slot a ≤ slot b ∧ (chain a).h ≤ (chain b).h ∧
    ((chain a).h < (chain b).h → slot a < slot b)) (fun a => ⟨le_rfl, le_rfl, fun h =>
      absurd h (lt_irrefl _)⟩) (fun a b c ⟨h1, h2, h3⟩ hbc => ?_) a b h
  rcases H.step b c hbc with ⟨D, hD, -, -, hs, -⟩ | ⟨e, -, hs⟩
  · obtain ⟨g, -⟩ := FG.height_step _ _ _ _ _ (H.state b) hD
    exact ⟨h1.trans hs.le, by omega, fun _ => h1.trans_lt hs⟩
  · have hs : slot b ≤ slot c := hs.elim (·.ge) (·.2)
    rw [e]
    exact ⟨h1.trans hs, h2, fun h => (h3 h).trans_le hs⟩

omit [Finite V] in
/-- **The state of a block counts the votes on its chain.** -/
private theorem counted (b : B) : FG.Counted (chain b) (votes b) := by
  refine H.along (P := fun a b => FG.Counted (chain a) (votes a) → FG.Counted (chain b) (votes b))
    (fun _ h => h) (fun a b c h hbc h0 => ?_) ⊥ b bot_le ?_
  · rcases H.step b c hbc with ⟨D, hD, -, -, -, e⟩ | ⟨e1, e2, -⟩
    · rw [e]
      exact FG.FGParams.counted_step _ hD (h h0)
    · rw [e1, e2]
      exact h h0
  · rw [H.start.2.1]
    exact ⟨fun _ h => h.elim, fun _ h => h.elim⟩

include F

omit [Finite V] in
/-- **The entry in the state is the block with which the chain came to its height**, at its
slot. -/
theorem entry (b : B) : f.Enters b (name (chain b).Th) ∧
    slot (name (chain b).Th) = (chain b).ThSlot := by
  refine H.along (P := fun a b => (f.Enters a (name (chain a).Th) ∧
      slot (name (chain a).Th) = (chain a).ThSlot) → f.Enters b (name (chain b).Th) ∧
        slot (name (chain b).Th) = (chain b).ThSlot) (fun _ h => h) (fun a b c h hbc h0 => ?_) ⊥ b
    bot_le ?_
  · obtain ⟨h1, h2⟩ := h h0
    rcases H.step b c hbc with ⟨D, hD, e, hs, -⟩ | ⟨e, -⟩
    · rcases FG.FGParams.stateTransition_ThSlot _ hD with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · rw [e3, e2]
        exact ⟨enters_up hbc.le (by rw [F.height, F.height, e1]) h1, h2⟩
      · rw [e3, e2, ← e]
        refine ⟨⟨le_rfl, rfl, fun x hx => ?_⟩, hs⟩
        have hxb : x ≤ b := (H.tree _ _ _ hx.le hbc.le).elim id fun h =>
          (h.eq_or_lt.resolve_right fun h => hbc.2 h hx).ge
        rw [F.height, F.height]
        have := (H.rises x b hxb).2.1
        omega
    · rw [e]
      exact ⟨enters_up hbc.le (by rw [F.height, F.height, e]) h1, h2⟩
  · rw [H.start.1]
    rw [H.genesis]
    exact ⟨⟨le_rfl, rfl, fun a ha => absurd ha not_lt_bot⟩, H.start.2.2⟩

omit [Finite V] in
/-- **What a chain finalized, it justified**, or something later. -/
theorem final_justified (b : B) (p : Nat × B) (h : f.final b = some p) :
    ∃ q, justified b = some q ∧ p.1 ≤ q.1 := by
  have key := (FG.chain_invariants _ _ _ (H.state b)).2.1
  rw [F.final] at h
  split_ifs at h with h0
  cases h
  exact ⟨_, (F.justified b).trans (ite_eq_left (h0.trans_le key)), key⟩

omit H F [Finite V] [PartialOrder B] [OrderBot B] in
private theorem pair_iff {n k r : Nat} {T : B} :
    (if 0 < n then some (n, name r) else none) = some (k, T) ↔ 0 < n ∧ n = k ∧ name r = T := by
  split_ifs with h <;> simp [h]

omit H [Finite V] [PartialOrder B] [OrderBot B] in
private theorem justified_iff {b T : B} {k : Nat} : justified b = some (k, T) ↔
    0 < (chain b).hj ∧ (chain b).hj = k ∧ name (chain b).J = T := by
  rw [F.justified]
  exact pair_iff

omit H [Finite V] [PartialOrder B] [OrderBot B] in
private theorem final_iff {b T : B} {k : Nat} : f.final b = some (k, T) ↔
    0 < (chain b).hF ∧ (chain b).hF = k ∧ name (chain b).F = T := by
  rw [F.final]
  exact pair_iff

omit F in
/-- Two thirds of the validators are a quorum today. -/
private theorem isQuorum {c : List (FG.FGBlock gp.n)} {T : B} {A : Set V}
    (hA : twoThirds V B T A) {Q : Finset (Fin gp.n)} (hQ : ∀ u ∈ A, ∃ i ∈ Q, key i = u) :
    gp.quorum.On c Q := by
  classical
  have h1 : A.ncard ≤ Q.card := by
    refine le_trans (Set.ncard_le_ncard (t := ↑(Q.image key)) (fun u hu => ?_) (Set.toFinite _)) ?_
    · obtain ⟨i, hi, e⟩ := hQ u hu
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, e⟩)
    · rw [Set.ncard_coe_finset]
      exact Finset.card_image_le
  have h2 : 2 * Nat.card V ≤ 3 * A.ncard := hA
  rw [← H.all] at h2
  rw [H.quorum]
  refine decide_eq_true (?_ : (2 * gp.n + 2) / 3 ≤ Q.card)
  omega

omit F [Finite V] in
private theorem no_quorum {T : B} {A : Set V} (hA : ∀ u, u ∉ A) : ¬ twoThirds V B T A := by
  rw [Set.eq_empty_of_forall_notMem hA]
  unfold twoThirds
  have := gp.hn
  rw [Set.ncard_empty, ← H.all]
  omega

/-- **Today's state transition moves finality** as the paper level asks. -/
theorem moves {e : FinalityRun V B} (hs : e.slot = slot)
    (hv : ∀ b, e.votes b = {x | ∃ y ∈ votes b, x = (key y.val, readVote name y)})
    (hδ : e.timeout = gp.δt) : Moves f justified e := by
  have the {a T : B} (h : f.Enters a T) : T = name (chain a).Th :=
    have h' := (H.entry F a).1
    first_one h.first h'.first (h.2.1.trans h'.2.1.symm) (H.tree _ _ _ h.1 h'.1)
  constructor
  · exact H.finite
  · intro a b h
    rw [hs]
    exact (H.rises a b h.le).1
  · intro a b h h'
    rw [hs]
    rw [F.height, F.height] at h'
    exact (H.rises a b h.le).2.2 h'
  · intro b u h T
    rw [hv, F.leaving]
    constructor
    · rintro ⟨y, hy, e⟩
      cases e
      exact ⟨_, ⟨y, hy, rfl⟩, rfl, rfl⟩
    · rintro ⟨_, ⟨y, hy, e⟩, rfl, rfl⟩
      cases e
      exact ⟨y, hy, rfl⟩
  · -- one step
    intro a b hab T hT
    have same : (chain b).hj = (chain a).hj → (chain b).J = (chain a).J →
        justified b = justified a := fun e1 e2 => by rw [F.justified, F.justified, e1, e2]
    rcases H.step a b hab with ⟨D, hD, -, hslot, -⟩ | ⟨h1, -⟩
    swap
    · exact .inl ⟨by rw [F.height, F.height, h1], same (by rw [h1]) (by rw [h1])⟩
    obtain ⟨g1, g2, g3, g4, -⟩ := FG.height_step _ _ _ _ _ (H.state a) hD
    obtain ⟨-, -, i3, -⟩ := FG.chain_invariants _ _ _ (H.state a)
    have eT := the hT
    have hsl := (H.entry F a).2
    rw [← eT] at hsl
    rw [F.height, F.height]
    rcases g1 with g1 | g1
    · obtain ⟨-, e1, e2⟩ := g4 g1
      exact .inl ⟨g1, same e2 e1⟩
    refine .inr ⟨g1, ?_⟩
    rcases (Goldilocks.Store.step_fields hD).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · refine .inr ⟨same e2 e1, ?_⟩
      rw [hs, hδ, hsl, hslot]
      by_contra hlt
      have := (FG.FGParams.early_cross_justifies _ hD g1 (not_le.1 hlt)).1
      omega
    · refine .inl ⟨(justified_iff F).2 ⟨by omega, e2, ?_⟩, fun h J hJ hh => ?_⟩
      · rw [e1, eT]
      · obtain ⟨h1, h2, -⟩ := (justified_iff F).1 hJ
        have := FG.FGParams.previousHeightJustified_justify_finalizes _ hD ⟨h1, by omega⟩ e2
        exact ⟨_, (final_iff F).2 ⟨by omega, this.trans h2, rfl⟩⟩
  · -- finality does not go back
    refine H.along (P := fun a b => ∀ p, f.final a = some p → ∃ q, f.final b = some q ∧ p.1 ≤ q.1)
      (fun a p hp => ⟨p, hp, le_rfl⟩) fun a b c h hbc p hp => ?_
    obtain ⟨⟨q, Q⟩, hq, hpq⟩ := h p hp
    rcases H.step b c hbc with ⟨D, hD, -⟩ | ⟨e, -⟩
    · obtain ⟨h1, h2, -⟩ := (final_iff F).1 hq
      obtain ⟨-, -, g3, -⟩ := FG.height_step _ _ _ _ _ (H.state b) hD
      exact ⟨((chain c).hF, name (chain c).F), (final_iff F).2 ⟨by omega, rfl, rfl⟩,
        by dsimp only at hpq ⊢; omega⟩
    · exact ⟨_, by rw [F.final, e, ← F.final]; exact hq, hpq⟩
  · -- a quorum of votes that are no timeouts
    intro a b hab hsab T hT hq
    rw [hv] at hq
    rw [hs] at hsab
    rcases H.step a b hab with ⟨D, hD, -, -, -, hon⟩ | ⟨-, -, h⟩
    swap
    · rcases h with h | ⟨h, -⟩
      · omega
      · exact absurd hq (H.no_quorum fun u ⟨_, ⟨_, hy, _⟩, _⟩ => by rw [h] at hy; exact hy)
    obtain rfl := the hT
    have hA := H.counted a
    obtain ⟨-, -, i3, -⟩ := FG.chain_invariants _ _ _ (H.state a)
    have bits : ∀ {x}, x ∈ votes b → x ∈ votes a ∨ x ∈ D.atts := fun hx => by rwa [hon] at hx
    have h0 : (chain b).hj = (chain a).h := by
      refine (FG.FGParams.justify_of_target_chain _ (H.state a) hD (H.isQuorum hq ?_)
        fun hb hp => H.isQuorum hq ?_).1
      · rintro _ ⟨_, ⟨y, hy, e⟩, h1, h2, h3, -⟩
        cases e
        exact ⟨y.val, ((FG.FGParams.tally_bits _ hD hA (bits hy)).2 (h1.trans (F.height a))
          (H.names h2)).2.1 h3, rfl⟩
      · rintro _ ⟨_, ⟨y, hy, e⟩, h1, h2, -, h4⟩
        cases e
        refine ⟨y.val, ((FG.FGParams.tally_bits _ hD hA (bits hy)).2 (h1.trans (F.height a))
          (H.names h2)).2.2 _ hp ?_, rfl⟩
        have h5 : y.fin.map _ = some _ := h4 _ _ ((justified_iff F).2 ⟨hb.1, rfl, rfl⟩)
          (hb.2.trans (F.height a).symm)
        obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 h5
        injection e with e1 e2
        exact hq.trans (congrArg some (Prod.ext e1 (H.names e2)))
    obtain ⟨g1, -, -, g4, -⟩ := FG.height_step _ _ _ _ _ (H.state a) hD
    rw [F.height, F.height]
    rcases g1 with g1 | g1
    · have := (g4 g1).2.2
      omega
    · omega
  · -- after the timeout
    intro a b hab hsab T hT hs' hq
    rw [hs] at hsab
    rw [F.leaving] at hq
    rcases H.step a b hab with ⟨D, hD, -, hslot, -, hon⟩ | ⟨-, -, h⟩
    swap
    · rcases h with h | ⟨h, -⟩
      · omega
      · exact absurd hq (H.no_quorum fun u ⟨_, hy, _⟩ => by rw [h] at hy; exact hy)
    obtain rfl := the hT
    rw [hs, hδ, (H.entry F a).2, hslot] at hs'
    have : (chain b).h = (chain a).h + 1 := by
      refine FG.FGParams.cross_of_progress _ hD (H.isQuorum hq ?_) hs'
      rintro u ⟨y, hy, e⟩
      injection e with e1 e2
      injection e2 with e2 e3
      rw [hon] at hy
      exact ⟨y.val, ((FG.FGParams.tally_bits _ hD (H.counted a) hy).2
        (e2.symm.trans (F.height a)) (H.names e3.symm)).1, e1.symm⟩
    rw [F.height, F.height]
    omega

end Stepped

end Consensus.Layers.Slots
end
