module
public import ConsensusLeanTest.Layers.Slots.EpbsStock
import ConsensusLeanTest.Layers.Check.Chain
import ConsensusLeanTest.Layers.Check.Move
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

public section

/-! # One check of today's ePBS node, and one try to vote

After each message a node checks if it can confirm something early, and then if it can vote.

* `Stocked.check`: a check writes what the level writes, and this is allowed.
* `tries`: what a try to vote does. Either nothing, or the node moves its locks for good. If it is a
  member of the committee it then takes its own vote and checks again.
* `step_votes_once`: a call changes the last slot voted in only by such a vote. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRules

open Consensus EpbsGoldilocks Chain Epbs Framed Relation TodayEpbs

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop}
  {sp : Goldilocks.AC.ACParams} {name slot : B → Nat} {who : V ≃ Fin sp.n} {A : State sp.n}
  {Φ : Frame sp.n} {t : Time} {l : Limits (Place onPayload)} {W : Look V (Place onPayload)}
  {place : Node → Place onPayload} {committee : Nat → Set V}
  {has : Set B} {n : Nat} {S : Stock (Place onPayload)}

/-- What a check of the node finds. -/
noncomputable abbrev found (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time) : Option Node :=
  Confirmation.optimisticSelect sp Φ t (AC.joined sp A t) (AC.veto sp A Φ t) (A.headView Φ (sp.slot t) ⊤)

/-- **A check in slot `n + 1`** writes what the level writes, and this is allowed. `W` are the votes of
this slot that the node has, and `mk` makes a write of what it finds. -/
theorem Stocked.check (h : Sees name slot A.holds A.sampled Φ l) (hi : InFrame name Φ has l.root) (hv : l.root ∈ l.cross)
    (T : Stocked name has l.root A.locks n (sp.slot t) S) (one : Chained S) (ht : sp.slot t = n + 1)
    (v : SameVotes name who Φ W (A.headView Φ (sp.slot t) ⊤) place) (hc : ∀ x Y, (x, Y) ∈ W.resolved → x ∈ committee (n + 1))
    (hs : (committee (n + 1)).ncard = sp.committeeSize) {mk : Node → Write V (Place onPayload)}
    (hmk : ∀ X : Place onPayload, mk (node name X) = ⟨X, W, l⟩) :
    let e := Fresh.fast sp.k sp.c (moved := false)
    let ws := (found sp A Φ t).toList.map mk
    S.AllowsAll (fun _ A => A.ncard) committee e (n + 1) ws ∧ Stocked name has l.root (AC.optimistic sp A Φ t).locks n (sp.slot t) (ws.foldl (Stock.write e (n + 1)) S) ∧
      Chained (ws.foldl (Stock.write e (n + 1)) S) := by
  intro e ws
  have one' : Chained (S.stored l) := one.stored h.tree l
  rcases hf : found sp A Φ t with _ | x
  · have : ws = [] := by change (found sp A Φ t).toList.map mk = []; rw [hf]; rfl
    rw [this, optimistic_none hf]
    exact ⟨trivial, T, one⟩
  · obtain ⟨X, hX, hXi, eX⟩ := T.anchor h hi one'
    obtain ⟨-, -, -, C, rfl, h1, h2, h3⟩ := select_allowed h v ht hc hs hX hXi eX hf
    have : ws = [⟨C, W, l⟩] := by change (found sp A Φ t).toList.map mk = _; rw [hf, ← hmk C]; rfl
    rw [this]
    have h3' : ∀ M ∈ (S.stored l).all, OneChain C M.block := fun M hM => h3 _ ⟨M, hM, rfl⟩
    -- the node has the block, since somebody voted for one above it
    have hC : In name Φ C := by
      classical
      have hf' := hf
      unfold found Confirmation.optimisticSelect at hf'
      dsimp only at hf'
      split_ifs at hf'
      obtain ⟨⟨D, hD, -, e, -⟩, -⟩ := (Confirmation.deepest_spec hf').1
      exact ⟨D, hD, e⟩
    refine ⟨⟨⟨h1, h2, h3'⟩, trivial⟩, T.optimistic h hi hv ht ((hi C).1 hC).1 rfl hf, ?_⟩
    -- the new lock is on one chain with the others
    have sub : ∀ L ∈ (S.write e (n + 1) (⟨C, W, l⟩ : Write V (Place onPayload))).all, L ∈ (S.stored l).all ∨ L.block = C := by
      rintro L ((hL | hL) | hL | hL)
      · exact .inl (.inl (.inl hL))
      · exact .inl (.inl (.inr hL))
      · exact .inl (.inr hL)
      · exact .inr (congrArg Chain.Lock.block (hL : L = _))
    intro L hL M hM
    rcases sub L hL with hL | hL <;> rcases sub M hM with hM | hM
    · exact one' L hL M hM
    · exact hM ▸ (h3' L hL).symm
    · exact hL ▸ h3' M hM
    · exact .inl (hL.trans hM.symm).le

/-- **The check comes when it must**: if three quarters back `C` and no lock is against it, the node
finds `C` or a place above it, or one that is against `C`. -/
theorem Stocked.must (h : Sees name slot A.holds A.sampled Φ l) (hi : InFrame name Φ has l.root)
    (T : Stocked name has l.root A.locks n (sp.slot t) S) (one : Chained S) (ht : sp.slot t = n + 1)
    (v : SameVotes name who Φ W (A.headView Φ (sp.slot t) ⊤) place) (hf : Fit Φ (n + 1) (A.headView Φ (sp.slot t) ⊤)) (hc : ∀ x Y, (x, Y) ∈ W.resolved → x ∈ committee (n + 1))
    (hs : (committee (n + 1)).ncard = sp.committeeSize) (h0 : 0 < sp.committeeSize) (hj : AC.joined sp A t) (hl : t < sp.ts (n + 1 : Nat) + 2 * sp.Δ)
    {C : Place onPayload} (hr : l.root ≤ C) (h1 : ThreeQuarters (fun _ A => A.ncard) committee (n + 1) W C) (h2 : ∀ M ∈ S.all, OneChain C M.block) :
    ∃ Z, found sp A Φ t = some (node name Z) ∧ (OneChain C Z → C ≤ Z) := by
  obtain ⟨X, hX, hXi, eX⟩ := T.anchor h hi (one.stored h.tree l)
  refine select_must h v ht hf hc hs h0 hX hXi eX ⟨hj, Nat.succ_pos n, hl⟩ hr h1 ?_
  rintro _ ⟨_, (⟨M, hM, rfl⟩ | ⟨M, hM, rfl⟩) | ⟨M, hM, rfl⟩, rfl⟩
  all_goals refine (h2 M ?_).elim (fun h3 => tree h.tree _ _ _ h3 (highestUpTo_le _ _)) fun h3 => .inr ((highestUpTo_le _ _).trans h3)
  exacts [.inl (.inl hM), .inl (.inr hM), .inr hM]

/-- **The node settles its locks** for its vote in this slot, and changes nothing else that counts. -/
@[expose] def Settled (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time) (U : State sp.n) : Prop :=
  ∃ q, U = { A with locks := (AC.unlock sp A Φ t (AC.views sp A Φ t false) (sp.slot t - 1)).locks, tallies := q, voted := sp.slot t }

omit [Finite V] in
/-- **What a try to vote does.** -/
theorem tries (self : Fin sp.n) : AC.tryHead sp A Φ t self = (A, []) ∨
    (AC.joined sp A t ∧ A.voted ≠ sp.slot t ∧ t ≤ sp.ts (sp.slot t) + sp.Δ) ∧ ∃ U, Settled sp A Φ t U ∧
      (A.mayHead (sp.slot t) = false ∧ AC.tryHead sp A Φ t self = (U, []) ∨
        A.mayHead (sp.slot t) = true ∧ ∃ x d, AC.tryHead sp A Φ t self =
          (AC.optimistic sp (AC.receive sp U t (.head ⟨self, sp.slot t, x⟩)) Φ t, [⟨.head ⟨self, sp.slot t, x⟩, U, d⟩])) := by
  classical
  unfold AC.tryHead
  dsimp only
  split_ifs with h1 h2 h3 h4
  · exact .inl rfl
  · exact .inl rfl
  all_goals
    rw [not_or, not_or, not_not, not_lt] at h1
  · exact .inr ⟨h1, _, ⟨_, rfl⟩, .inr ⟨h3, _, _, rfl⟩⟩
  · exact .inr ⟨h1, _, ⟨_, rfl⟩, .inr ⟨h3, _, _, rfl⟩⟩
  · exact .inr ⟨h1, _, ⟨_, rfl⟩, .inl ⟨Bool.eq_false_iff.2 h3, rfl⟩⟩

/-! ## The last slot in which the node voted -/

theorem regular_voted (s : Nat) : (AC.regular sp A Φ t s).voted = A.voted := by
  classical
  unfold AC.regular AC.record
  dsimp only
  split
  · rfl
  · split_ifs <;> rfl

/-- The node did not vote, or it did now, for the slot that it is in. -/
@[expose] def Votes (sp : Goldilocks.AC.ACParams) (t : Time) (A A' : State sp.n) : Prop :=
  A'.voted = A.voted ∨ A.voted ≠ sp.slot t ∧ A'.voted = sp.slot t ∧ AC.joined sp A t ∧ t ≤ sp.ts (sp.slot t) + sp.Δ

theorem tryHead_votes (self : Fin sp.n) : Votes sp t A (AC.tryHead sp A Φ t self).1 := by
  rcases tries (A := A) (Φ := Φ) (t := t) self with h | ⟨⟨h1, h2, h3⟩, U, ⟨q, rfl⟩, ⟨-, h⟩ | ⟨-, x, d, h⟩⟩ <;> rw [h]
  · exact .inl rfl
  · exact .inr ⟨h2, rfl, h1, h3⟩
  · exact .inr ⟨h2, (AC.optimistic_voted ..).trans (AC.receive_voted ..), h1, h3⟩

/-- **A call changes the last slot voted in only by voting**, once in a slot and until 1 delay into it. -/
theorem step_votes_once (self : Fin sp.n) (c : (epbsAC sp).Call) : Votes sp t A ((epbsAC sp).step self A Φ t c).1 := by
  have joined : ∀ {A' A'' : State sp.n}, Votes sp t A' A'' → A'.restartTime = A.restartTime → A'.voted = A.voted → Votes sp t A A'' := by
    intro A' A'' h h1 h2
    unfold Votes AC.joined at h ⊢
    rwa [h1, h2] at h
  have opt : ∀ (A' : State sp.n) (Ψ : Frame sp.n), (AC.optimistic sp A' Ψ t).restartTime = A'.restartTime := fun _ _ => (AC.optimistic_voted_restartTime ..).2
  have recv : ∀ (A' : State sp.n) (m : Message sp.n), (AC.receive sp A' t m).restartTime = A'.restartTime := fun _ _ => (AC.receive_voted_restartTime ..).2
  cases c with
  | message m => exact joined (tryHead_votes self) ((opt _ _).trans (recv _ _)) ((AC.optimistic_voted ..).trans (AC.receive_voted ..))
  | block b =>
    refine joined (tryHead_votes self) ((opt _ _).trans ?_) ((AC.optimistic_voted ..).trans ?_)
    all_goals split <;> rfl
  | tick =>
    change Votes sp t A (AC.tick sp (eraseState A) (eraseFrame Φ) t self).1
    unfold AC.tick
    dsimp only
    split_ifs
    all_goals first
      | exact .inl rfl
      | exact joined (tryHead_votes self) rfl rfl
      | exact .inl (regular_voted _)
  | proposal =>
    change Votes sp t A (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1
    unfold AC.proposal
    split_ifs <;> exact .inl rfl
  | toFG => exact .inl rfl
  | restart => exact .inl rfl

/-- info: 'Consensus.Layers.Slots.EpbsRules.Stocked.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Stocked.check
/-- info: 'Consensus.Layers.Slots.EpbsRules.Stocked.must' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Stocked.must
/-- info: 'Consensus.Layers.Slots.EpbsRules.tries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tries
/-- info: 'Consensus.Layers.Slots.EpbsRules.step_votes_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_votes_once

end Consensus.Layers.Slots.EpbsRules
end
