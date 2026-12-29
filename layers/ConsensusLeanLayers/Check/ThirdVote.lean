module
public import ConsensusLeanLayers.Check.Guide
public import ConsensusLeanLayers.Paper.Core
import Mathlib.Data.Set.Card.Arithmetic

public section

/-! # A validator that votes three times in every slot

Not part of the design and not measured. Nodes keep two votes of a validator and pass on no third,
so two nodes can be left with different pairs. All slots of this run are good, and the chain goes
on. In slot 1 the proposal lists a vote that a voter does not have. The voter takes it, since it has
seen two others of the same sender. -/

set_option linter.style.longLine false

namespace Consensus.Layers.ThirdVote

open Chain Fork

/-- What the two honest nodes vote for. -/
def good (s : Nat) : Fork := if s = 0 then g else a

/-- The votes that node `v` has: one of each honest node, and two of the three votes of node 2. Node
1 has `a` and `b`, and node 0 has `g` and `a`. -/
def votes (v : Fin 3) (s : Nat) : Votes (Fin 3) Fork :=
  {x | x.1 ≠ 2 ∧ x.2 = good s ∨ x.1 = 2 ∧ (x.2 = a ∨ x.2 = if v = 1 then b else g)}

def run : Run (Fin 3) Fork where
  voters _ := {v | v ≠ 2}
  others _ := {2}
  up _ _ := {v | v ≠ 2}
  vote s _ := good s
  seen v s _ := votes v s
  has _ _ := Set.univ
  root _ _ := g
  early _ := ∅
  result v s := if v ≠ 2 then some (good s) else none
  received s _ := {Q | s = 1 ∧ Q = ⟨a, g, full (votes 0 0) 4⟩}
  leaders s := {x | s = 1 ∧ x = (0, ⟨a, g, full (votes 0 0) 4⟩)}

theorem twice (v : Fin 3) (s : Nat) : (2 : Fin 3) ∈ votedTwice (votes v s) :=
  ⟨a, if v = 1 then b else g, Or.inr ⟨rfl, Or.inl rfl⟩, Or.inr ⟨rfl, Or.inr rfl⟩, by split <;> decide⟩

theorem honest_two : ({v | v ≠ 2} : Set (Fin 3)).ncard = 2 := by
  have : ({v | v ≠ 2} : Set (Fin 3)) = {0, 1} := by ext v; revert v; decide
  rw [this, Set.ncard_pair (by decide)]

theorem majority_iff (v : Fin 3) (s : Nat) (C : Fork) : Majority (fun _ A => A.ncard) s (votes v s) (votes v s) C ↔ C ≤ good s := by
  have h3 : (heard (votes v s)).ncard ≤ 3 := (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by rw [Set.ncard_univ]; simp)
  constructor
  · intro h
    have hc : Counts (fun _ (A : Set (Fin 3)) => A.ncard) := ⟨fun _ => Set.ncard_empty _, fun _ _ _ h => Set.ncard_le_ncard h (Set.toFinite _), fun _ _ _ => Set.ncard_union_add_ncard_inter _ _⟩
    obtain ⟨x, X, ⟨_, hX⟩ | ⟨rfl, _⟩, hC, hx⟩ := (Majority.wins (S := full (votes v s) 0) h).supporter hc
    · exact hX ▸ hC
    · exact absurd (twice v s) hx
  · intro hC
    have hs : ({v | v ≠ 2} : Set (Fin 3)) ⊆ support (votes v s) (votes v s) C := fun x hx =>
      ⟨⟨good s, Or.inl ⟨hx, rfl⟩, hC⟩, fun X Y hX hY => (hX.resolve_right fun h => hx h.1).2.trans (hY.resolve_right fun h => hx h.1).2.symm⟩
    have := Set.ncard_le_ncard hs (Set.toFinite _)
    rw [honest_two] at this
    change (heard (votes v s)).ncard < 2 * (support (votes v s) (votes v s) C).ncard
    omega

theorem good_mono {i j : Nat} (h : i ≤ j) : good i ≤ good j := by
  unfold good
  split
  · exact bot_le
  · rw [ite_eq_right (by omega)]

theorem locks_le (k : Nat) {v s S X} (hX : X ∈ (Paper.inCore (Fin 3) Fork k).binds run v s S) : X ≤ good s := by
  obtain ⟨j, hj, L, hL, hl, rfl⟩ := (binds_still fun _ _ _ => rfl).1 hX
  have hl' : s < j + k := hL.2.2 ▸ hl
  obtain ⟨R, hR, hLR⟩ := hL.2.1.2 j le_rfl (by omega)
  have hR : (if v ≠ 2 then some (good j) else none) = some R := hR
  split at hR
  · exact hLR.trans (Option.some.inj hR ▸ good_mono hj.le)
  · exact absurd hR.symm (Option.some_ne_none R)

theorem head (k : Nat) {v s} {S : Look (Fin 3) Fork} {t : Nat} (hS : Alike Set.univ (full (votes v s) t) S) : run.Head (Paper.inCore (Fin 3) Fork k) v s S (good s) := by
  have m : ∀ C, Majority (fun _ A => A.ncard) s S.resolved S.all C ↔ C ≤ good s := fun C => (hS.majority fun _ _ => trivial).symm.trans (majority_iff v s C)
  exact ⟨fun X hX => locks_le k hX, fun C hC _ => (m C).1 hC, Or.inr (Or.inr ((m _).2 le_rfl))⟩

theorem view_alike (v s) : Alike Set.univ (full (votes v s) (4 * s + 3)) (run.view oneProposal v s) := by
  rw [view_full (fun _ _ => rfl) (fun _ _ => rfl) (among_one (V := Fin 3) (B := Fork)) fun Q hQ => by rw [hQ.2]; rfl]
  have h := alike_of (S := votes v s) (S' := votes v s ∪ Prod.snd '' run.taken oneProposal v s) Set.subset_union_left
    ((backed_of le_rfl).union (by rintro x X ⟨y, ⟨_, _, hy⟩, he⟩; rw [he] at hy; exact hy))
  exact ⟨h.1, fun x hx X => ⟨h.2 x hx X, fun _ => h.2 x hx X⟩⟩

theorem follows (k : Nat) : run.Follows (Paper.inCore (Fin 3) Fork k) where
  tree := by unfold Tree OneChain; decide
  start _ _ := rfl
  genuine v s d x X hX := ⟨(ne_or_eq x 2).imp id fun h => h, fun hx => (hX.resolve_right fun h => hx h.1).2⟩
  before _ _ _ _ := le_rfl
  keeps _ _ _ _ _ _ _ := le_rfl
  roots _ _ := rfl
  stores _ _ _ _ := le_rfl
  climbs _ _ _ _ := le_rfl
  joined _ := le_rfl
  results s v hv C := by
    rw [look_full (fun _ _ => rfl) fun _ _ => rfl]
    refine (majority_iff v s C).trans ?_
    change _ ↔ ∃ R, (if v ≠ 2 then some (good s) else none) = some R ∧ C ≤ R
    rw [ite_eq_left (show v ≠ 2 from hv)]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨R, h, hC⟩ => Option.some.inj h ▸ hC⟩
  asleep _ _ hv := ite_eq_right hv
  onParent s v Q hQ := ⟨by rw [hQ.2]; decide, trivial⟩
  votes s v hv := by
    refine ⟨good s, head k (view_alike v s), ?_, fun h => h.elim⟩
    rw [Run.open_all _ _ rfl]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact Or.inl ⟨⟨a, g, full (votes 0 0) 4⟩, Set.ext fun Q => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩, rfl, rfl⟩
    · refine Or.inr ⟨fun Q hQ => ?_, ?_⟩
      · have := (hQ.superset (Set.mem_singleton Q)).1
        omega
      · change good (s + 1) = good s
        unfold good
        rw [ite_eq_right (Nat.succ_ne_zero s), ite_eq_right hs.ne']
  proposes s p Q hl := by
    obtain ⟨h1, h2⟩ := hl
    obtain rfl : s = 0 := by omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact ⟨show (0 : Fin 3) ≠ 2 by decide, by decide, (look_full (r := run) (v := 0) (s := 0) (d := 4) (fun _ _ => rfl) fun _ _ => rfl).symm, g, head k (s := 0) (v := 0) (t := 4) ⟨rfl, fun _ _ _ => ⟨Iff.rfl, fun _ => Iff.rfl⟩⟩, rfl⟩

theorem is_good (k s : Nat) : run.Good (Paper.inCore (Fin 3) Fork k).toCount s where
  arrive _ hx _ _ := Or.inl ⟨hx, rfl⟩
  blocks _ _ _ _ _ := trivial
  relay _ _ _ v _ w _ _ := ⟨fun x X (hX : (x, X) ∈ votes v s) => hX.imp Or.inl fun h => by
    obtain rfl : x = 2 := h.1
    exact twice w s, fun _ _ _ => trivial⟩
  earlier _ _ _ _ _ _ _ := trivial
  proposal x hx v _ _ _ := ⟨hx.1, by rw [hx.2]⟩
  majority := by
    change ({2} : Set (Fin 3)).ncard < ({v | v ≠ 2} : Set (Fin 3)).ncard
    rw [honest_two, Set.ncard_singleton]
    decide

/-- **Three votes of one validator are no trouble.** On this run of the paper level every slot is
good, although in every slot each of the two honest nodes has a vote that the other never gets. The
proposer of slot 1 lists such a vote, and both nodes vote for its block. -/
theorem third_vote (k : Nat) : ∃ r : Run (Fin 3) Fork, let P := Paper.inCore (Fin 3) Fork k
    r.Follows P ∧ (∀ s, r.Good P.toCount s) ∧ 0 ∈ r.awake 0 ∧ 1 ∈ r.awake 0 ∧
      (∀ s, (∃ x ∈ r.seen 0 s 2, ∀ d, x ∉ r.seen 1 s d) ∧ ∃ x ∈ r.seen 1 s 2, ∀ d, x ∉ r.seen 0 s d) ∧
        ∃ Q, r.OnlyLeader 0 0 Q ∧ (∃ x ∈ Q.votes.all, ∀ d, x ∉ r.seen 1 0 d) ∧ ∀ v ∈ r.voters 1, r.vote 1 v = Q.block := by
  have one : ∀ s, ((2 : Fin 3), g) ∉ votes 1 s := fun s h => by
    rcases h with ⟨h, _⟩ | ⟨_, h | h⟩
    · exact h rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have zero : ∀ s, ((2 : Fin 3), b) ∉ votes 0 s := fun s h => by
    rcases h with ⟨h, _⟩ | ⟨_, h | h⟩
    · exact h rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  exact ⟨run, follows k, is_good k, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, fun s =>
    ⟨⟨(2, g), Or.inr ⟨rfl, Or.inr rfl⟩, fun _ => one s⟩, ⟨(2, b), Or.inr ⟨rfl, Or.inr rfl⟩, fun _ => zero s⟩⟩,
    ⟨a, g, full (votes 0 0) 4⟩, ⟨Set.ext fun x => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩, fun v _ Q hQ => hQ.2⟩,
    ⟨(2, g), Or.inr ⟨rfl, Or.inr rfl⟩, fun _ => one 0⟩, fun _ _ => rfl⟩

end Consensus.Layers.ThirdVote
end
