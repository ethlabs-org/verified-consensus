module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # Locks on a candidate's line

The per-call state steps of obligation O1 of G4(b), in one frame. The invariant is that every rooted
stored lock of slot at least `lo` is comparable with the candidate node `b`. Every AC call keeps it,
when an optimistic step of a slot at least `lo` reads a pool whose honest ballots of that slot are
on `b`'s line, and an unlock against a batch supporting `b` extends it to every slot. The lift
through node events is separate.

An AC call but a restart is a sequence of three kinds of write (`CallWrite`): a voter walk, the PTC
walk, or a write that keeps the voting guard and appends no voter tally. A relation between the
states before and after a call follows from these cases alone (`callWrite_step`), without opening
the handlers again. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- The ballots of a slot in a pool are assigned, and the honest ones are on `b`'s line. -/
def PoolOnLine (Φ : Frame sp.n) (b : Node) (σ : Nat) (seats F : Finset (Fin sp.n))
    (pool : Pool sp.n Node) : Prop :=
  ∀ e ∈ pool, e.1.slot = σ → e.1.signer ∈ seats ∧
    (e.1.signer ∉ F → (∃ B ∈ Φ.tree, B.root = e.1.target.root) →
      Extends Φ b e.1.target ∨ Extends Φ e.1.target b)

theorem poolOnLine_iff {Φ : Frame sp.n} {b : Node} {σ : Nat} {seats F : Finset (Fin sp.n)}
    {pool : Pool sp.n Node} : PoolOnLine Φ b σ seats F pool ↔
      ∀ e ∈ pool, e.1.slot = σ → e.1.signer ∈ seats ∧
        (e.1.signer ∉ F → (∃ B ∈ Φ.tree, B.root = e.1.target.root) →
          Extends Φ b e.1.target ∨ Extends Φ e.1.target b) := Iff.rfl

/-- A held ballot of a pool view is a pool entry of that slot. -/
theorem mem_headView_held {s : Nat} {cut : ETime} {a : HeadVote sp.n}
    (h : a ∈ (A.headView Φ s cut).held) : ∃ u, (a, u) ∈ A.heads ∧ a.slot = s := by
  obtain ⟨u, hu, hs, -⟩ := mem_read_held.mp h
  exact ⟨u, hu, hs⟩

/-- A received ballot enters the pool or the pool is unchanged. -/
theorem pool_receive_sub {α : Type} (pool : Pool sp.n α) (τ : Time) (ok : Ballot sp.n α → Prop)
    (v : Ballot sp.n α) {e : Ballot sp.n α × Time} (he : e ∈ pool.receive sp τ ok v) :
    e ∈ pool ∨ e.1 = v := by
  classical
  unfold Pool.receive at he
  dsimp only at he
  split at he
  · rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr rfl
    · exact Or.inl he
  · exact Or.inl he

/-- The locks after a regular confirmation: old, live, or of the confirmed slot. -/
theorem regular_locks_mem {s : Nat} {l : Lock} (hl : l ∈ (regular sp A Φ t s).locks) :
    l ∈ A.locks ∨ l ∈ live sp A Φ t ∨ l.slot = s := by
  classical
  unfold regular at hl
  dsimp only at hl
  split at hl
  · exact Or.inl hl
  · simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hl
    rcases hl with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | hl
    exacts [Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), Or.inr (Or.inl hl)]

/-- **One write of an AC call** at time `t` in the frame `Φ`. -/
inductive CallWrite (sp : ACParams) (Φ : Frame sp.n) (t : Time) : State sp.n → State sp.n → Prop
  /-- A write other than a voter walk: every lock after it is old, live, a fast lock of the slot, or
  a lock of the previous slot written at its regular tick. -/
  | other {A A' : State sp.n} (qs : List (Tally sp.n)) (tallies : A'.tallies = qs ++ A.tallies)
      (reads : ∀ q ∈ qs, q.frame = Φ ∧ q.kind ≠ .voter)
      (locks : ∀ l ∈ A'.locks, l ∈ A.locks ∨ l ∈ live sp A Φ t ∨
        (l.slot = sp.slot t ∧ l.fast = true) ∨
        (l.slot + 1 = sp.slot t ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ))
      (voted : A'.voted = A.voted) : CallWrite sp Φ t A A'
  /-- A voter walk: its tally, the unlock against its views, and the voting guard. -/
  | walk {A A' : State sp.n} (q : Tally sp.n) (tallies : A'.tallies = q :: A.tallies)
      (kind : q.kind = .voter) (slot : q.slot = sp.slot t - 1) (frame : q.frame = Φ)
      (heads : q.heads = views sp A Φ t false)
      (locks : A'.locks = (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)).locks)
      (voted : A'.voted = (sp.slot t : Int)) : CallWrite sp Φ t A A'
  /-- The PTC walk at the regular tick, which keeps only its tally. -/
  | ptc {A A' : State sp.n} (q : Tally sp.n) (tallies : A'.tallies = q :: A.tallies)
      (frame : q.frame = Φ) (locks : A'.locks = A.locks) (voted : A'.voted = A.voted)
      (time : t = sp.ts (sp.slot t) + 2 * sp.Δ) : CallWrite sp Φ t A A'

/-- A write that keeps the tallies, the locks and the guard. -/
private theorem CallWrite.quiet {A A' : State sp.n} (ht : A'.tallies = A.tallies)
    (hl : A'.locks = A.locks) (hv : A'.voted = A.voted) : CallWrite sp Φ t A A' :=
  .other [] ht (List.forall_mem_nil _) (fun _ h => Or.inl (hl ▸ h)) hv

private theorem callWrite_receive (A : State sp.n) (m : Message sp.n) :
    CallWrite sp Φ t A (receive sp A t m) :=
  .quiet (receive_tallies ..) (receive_locks m).1 (receive_voted ..)

private theorem callWrite_optimistic (A : State sp.n) :
    CallWrite sp Φ t A (optimistic sp A Φ t) := by
  classical
  obtain ⟨qs, hqs, hr⟩ : ∃ qs, (optimistic sp A Φ t).tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.frame = Φ ∧ q.kind ≠ .voter := by
    unfold optimistic record
    dsimp only
    split_ifs <;> (try split) <;> (try split_ifs) <;>
      first
      | exact ⟨[_], rfl, by simp⟩
      | exact ⟨[], rfl, by simp⟩
  exact .other qs hqs hr (fun l hl => (optimistic_locks_sources hl).imp_right
    (.imp_right fun h => Or.inl ⟨h.1, h.2.1⟩)) (optimistic_voted ..)

private theorem callWrite_regular (A : State sp.n) (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ)
    (h0 : sp.slot t ≠ 0) : CallWrite sp Φ t A (regular sp A Φ t (sp.slot t - 1)) := by
  classical
  obtain ⟨⟨q, hq, hr⟩, hv⟩ : (∃ q, (regular sp A Φ t (sp.slot t - 1)).tallies = q :: A.tallies ∧
      q.frame = Φ ∧ q.kind ≠ .voter) ∧ (regular sp A Φ t (sp.slot t - 1)).voted = A.voted := by
    unfold regular record
    dsimp only
    split <;> (try split_ifs) <;> exact ⟨⟨_, rfl, rfl, nofun⟩, rfl⟩
  exact .other [q] hq (by simpa using hr) (fun l hl => (regular_locks_mem hl).imp_right
    (.imp_right fun h => Or.inr ⟨by omega, ht⟩)) hv

private theorem callWrite_tryHead (A : State sp.n) (self : Fin sp.n) :
    Relation.ReflTransGen (CallWrite sp Φ t) A (tryHead sp A Φ t self).1 := by
  unfold tryHead
  dsimp only
  split
  · exact .refl
  obtain ⟨q, hq, hk, hs, hf, hV⟩ : ∃ q, (walk sp A Φ t false).1.tallies = q :: A.tallies ∧
      q.kind = .voter ∧ q.slot = sp.slot t - 1 ∧ q.frame = Φ ∧ q.heads = views sp A Φ t false :=
    ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  have hl : (walk sp A Φ t false).1.locks =
      (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)).locks := rfl
  generalize walk sp A Φ t false = w at hq hl
  obtain ⟨U, H, d⟩ := w
  dsimp only at hq hl ⊢
  split
  · exact .refl
  split
  · exact .single (.walk q hq hk hs hf hV hl rfl)
  · refine .trans ?_ (.tail (.single (callWrite_receive _ _)) (callWrite_optimistic _))
    refine .single (.walk {q with emittedHead := ?_} ?_ hk hs hf hV hl rfl)
    rotate_left
    · change (U.tallies.modifyHead _) = _
      rw [hq]
      rfl

private theorem callWrite_tick (A : State sp.n) (self : Fin sp.n) :
    Relation.ReflTransGen (CallWrite sp Φ t) A (tick sp A Φ t self).1 := by
  classical
  unfold tick
  dsimp only
  split
  · exact .refl
  split
  · exact callWrite_tryHead A self
  split
  · rename_i ht
    have hU : Relation.ReflTransGen (CallWrite sp Φ t) A
        (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact .refl
      · exact .single (callWrite_regular A ht (by assumption))
    generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    split
    · refine hU.tail ?_
      obtain ⟨q, hq, hf⟩ : ∃ q, (walk sp U Φ t false true).1.tallies = q :: U.tallies ∧
        q.frame = Φ := ⟨_, rfl, rfl⟩
      generalize walk sp U Φ t false true = w at hq
      exact .ptc q ((receive_tallies ..).trans hq) hf (receive_locks _).1 (receive_voted ..) ht
    · exact hU
  · exact .refl

/-- **Every AC call but a restart is a sequence of writes** in the erased frame it is given. -/
theorem callWrite_step (A : State sp.n) (Ψ : Frame sp.n) (self : Fin sp.n) (c : (epbsAC sp).Call)
    (hc : c ≠ .restart) : Relation.ReflTransGen (CallWrite sp (eraseFrame Ψ) t) A
      ((epbsAC sp).step self A Ψ t c).1 := by
  refine .head (b := eraseState A) (.quiet rfl rfl rfl) ?_
  cases c with
  | tick => exact callWrite_tick _ self
  | proposal =>
    change Relation.ReflTransGen _ _ (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1
    unfold AC.proposal
    dsimp only
    split
    · exact .refl
    · exact .single (.other [_] rfl (by simp) (fun _ h => Or.inl h) rfl)
  | toFG => exact .refl
  | message m =>
    exact .head (callWrite_receive _ m) (.head (callWrite_optimistic _) (callWrite_tryHead _ self))
  | block B =>
    refine .trans ?_ (.head (callWrite_optimistic _) (callWrite_tryHead _ self))
    split
    · exact .refl
    · exact .single (.quiet rfl rfl rfl)
  | restart => exact absurd rfl hc

end Consensus.EpbsGoldilocks.AC

end
