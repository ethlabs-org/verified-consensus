module
public import ConsensusLeanLayers.Check.ThirdVote

public section

/-! # Voters that sleep right after their vote

Not part of the design and not measured. One voter in each slot. Node 1 proposes a block in slot 1,
votes for it and falls asleep. Node 0 wakes up at the start of slot 1, votes for the block in slot 2
and falls asleep. Node 2 wakes up at the start of slot 2 and stays. So nobody counts the slots 0 and
1, all slots are good, and the block is confirmed in slot 2 for the first time. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Asleep

open Chain Fork

/-- The voter of a slot, and its block. -/
def who (s : Nat) : Fin 3 := if s ≤ 1 then 1 else if s = 2 then 0 else 2
def blk (s : Nat) : Fork := if s = 0 then g else a
/-- When the nodes are awake. -/
def on (v : Fin 3) (t : Nat) : Prop := v = 1 ∧ t ≤ 5 ∨ v = 0 ∧ 4 ≤ t ∧ t ≤ 9 ∨ v = 2 ∧ 8 ≤ t
def votes (s : Nat) : Votes (Fin 3) Fork := {(who s, blk s)}
def offer : Proposal (Fin 3) Fork := ⟨a, g, full (votes 0) 4⟩

def run : Run (Fin 3) Fork where
  voters s := {who s}
  others _ := ∅
  up s d := {v | ∀ t, 4 * s ≤ t → t ≤ 4 * s + d → on v t}
  vote s _ := blk s
  seen _ s d := {x | 2 ≤ d ∧ x ∈ votes s}
  has _ _ := Set.univ
  root _ _ := g
  early _ := ∅
  result v s := if v = 2 ∧ 2 ≤ s then some (blk s) else none
  received s _ := {Q | s = 1 ∧ Q = offer}
  leaders s := {y | s = 1 ∧ y = (1, offer)}

theorem awake_iff {v : Fin 3} {s : Nat} : v ∈ run.awake s ↔ v = 2 ∧ 2 ≤ s := by
  constructor
  · intro h
    have h1 := h (4 * s) le_rfl (by omega)
    have h2 := h (4 * s + 6) (by omega) le_rfl
    unfold on at h1 h2
    omega
  · rintro ⟨rfl, hs⟩ t h1 _
    exact Or.inr (Or.inr ⟨rfl, by omega⟩)

theorem majority_iff {s n : Nat} {C : Fork} : Majority (fun _ A => A.ncard) n (votes s) (votes s) C ↔ C ≤ blk s := by
  have e1 : heard (votes s) = {who s} := Set.ext fun v => ⟨fun ⟨_, h⟩ => congrArg Prod.fst h, fun h => ⟨blk s, by rw [Set.mem_singleton_iff.1 h]; rfl⟩⟩
  constructor
  · intro h
    obtain ⟨_, X, h1, h2, -⟩ := (Majority.wins (S := full (votes s) 0) h).supporter (Paper.numbersCount (Fin 3))
    have h1 : X = blk s := congrArg Prod.snd h1
    exact h1 ▸ h2
  · intro h
    have e2 : support (votes s) (votes s) C = {who s} := by
      ext v
      constructor
      · rintro ⟨⟨_, h1, _⟩, _⟩; exact congrArg Prod.fst h1
      · intro hv
        rw [Set.mem_singleton_iff.1 hv]
        exact ⟨⟨_, rfl, h⟩, fun X Y h1 h2 => (congrArg Prod.snd h1 : X = _).trans (congrArg Prod.snd h2 : Y = _).symm⟩
    change (heard (votes s)).ncard < 2 * (support (votes s) (votes s) C).ncard
    rw [e1, e2, Set.ncard_singleton]
    omega

theorem seen_eq {v : Fin 3} {s d : Nat} (h : 2 ≤ d) : run.seen v s d = votes s := Set.ext fun _ => ⟨And.right, fun h' => ⟨h, h'⟩⟩
theorem blk_mono {i j : Nat} (h : i ≤ j) : blk i ≤ blk j := by
  unfold blk
  split
  · exact bot_le
  · rw [ite_eq_right (by omega)]

theorem head (k : Nat) {v : Fin 3} {s t : Nat} : run.Head (Paper.inCore (Fin 3) Fork k) v s (full (votes s) t) (blk s) := by
  refine ⟨fun X hX => ?_, fun C hC _ => majority_iff.1 hC, Or.inr (Or.inr (majority_iff.2 le_rfl))⟩
  obtain ⟨j, hj, L, hL, hl, rfl⟩ := (binds_still fun _ _ _ => rfl).1 hX
  obtain ⟨R, hR, hLR⟩ := hL.2.1.2 j le_rfl (by have := hL.2.2; omega)
  have hR : (if v = 2 ∧ 2 ≤ j then some (blk j) else none) = some R := hR
  split at hR
  · exact hLR.trans (Option.some.inj hR ▸ blk_mono hj.le)
  · cases hR

theorem view_eq (v : Fin 3) (s : Nat) : run.view oneProposal v s = full (votes s) (4 * s + 5) := by
  rw [view_full (fun _ _ => rfl) (fun _ _ => rfl) (among_one (V := Fin 3) (B := Fork)) fun Q hQ => by rw [hQ.2]; rfl, seen_eq (by omega)]
  refine congrArg (full · _) (Set.union_eq_self_of_subset_right ?_)
  rintro _ ⟨⟨Q, y⟩, ⟨hQ, hy, -⟩, rfl⟩
  obtain ⟨h1, rfl⟩ := hQ.superset (Set.mem_singleton Q)
  obtain rfl : s = 0 := by omega
  exact hy

theorem follows (k : Nat) : run.Follows (Paper.inCore (Fin 3) Fork k) where
  tree := by unfold Tree OneChain; decide
  start _ _ := rfl
  genuine v s d x X hX := ⟨Or.inl (congrArg Prod.fst hX.2), fun _ => congrArg Prod.snd hX.2⟩
  before s d d' hd v hv t h1 h2 := hv t h1 (by omega)
  keeps s d' _ v _ d hd x hx := ⟨hx.1.trans hd, hx.2⟩
  roots _ _ := rfl
  stores _ _ _ _ := le_rfl
  climbs _ _ _ _ := le_rfl
  joined s := by
    rintro _ rfl t h1 h2
    unfold who on
    rcases (by omega : s = 0 ∨ s = 1 ∨ 2 ≤ s) with rfl | rfl | h
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact Or.inr (Or.inr ⟨rfl, by omega⟩)
  results s v hv C := by
    rw [look_full (fun _ _ => rfl) fun _ _ => rfl, seen_eq le_rfl, seen_eq (by omega), show run.result v s = some (blk s) from ite_eq_left (awake_iff.1 hv)]
    exact (majority_iff (n := s)).trans ⟨fun h => ⟨_, rfl, h⟩, fun ⟨R, h, hC⟩ => Option.some.inj h ▸ hC⟩
  asleep s v hv := ite_eq_right fun h => hv (awake_iff.2 h)
  onParent s v Q hQ := ⟨by rw [hQ.2]; decide, trivial⟩
  votes s v hv := by
    refine ⟨blk s, (view_eq v s).symm ▸ head k, ?_, fun h => h.elim⟩
    rw [Run.open_all _ _ rfl]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact Or.inl ⟨offer, Set.ext fun Q => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩, rfl, rfl⟩
    · refine Or.inr ⟨fun Q hQ => ?_, ?_⟩
      · have := (hQ.superset (Set.mem_singleton Q)).1
        omega
      · change blk (s + 1) = blk s
        unfold blk
        rw [ite_eq_right (Nat.succ_ne_zero s), ite_eq_right hs.ne']
  proposes s p Q hl := by
    obtain ⟨h1, h2⟩ := hl
    obtain rfl : s = 0 := by omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    refine ⟨fun t _ h => Or.inl ⟨rfl, by omega⟩, by decide, ?_, g, head k (s := 0), rfl⟩
    rw [look_full (fun _ _ => rfl) fun _ _ => rfl, seen_eq (by omega)]
    rfl

theorem is_good (k s : Nat) : run.Good (Paper.inCore (Fin 3) Fork k).toCount s where
  arrive x hx _ _ := ⟨le_rfl, by rw [Set.mem_singleton_iff.1 hx]; rfl⟩
  blocks _ _ _ _ _ := trivial
  relay d h1 _ v _ w _ _ := ⟨backed_of fun x hx => ⟨by omega, hx.2⟩, fun _ _ _ => trivial⟩
  earlier _ _ _ _ _ _ _ := trivial
  proposal x hx v _ _ _ := ⟨hx.1, by rw [hx.2]⟩
  majority := by
    change (∅ : Set (Fin 3)).ncard < ({who s} : Set (Fin 3)).ncard
    rw [Set.ncard_empty, Set.ncard_singleton]
    exact Nat.one_pos

/-- **Voters may sleep right after their vote.** On this run all slots are good. In slot 1 a sole
proposer proposes a block, and the only voter falls asleep after its vote for it, before it counts
slot 0. Nobody counts slot 1, and every node awake in a later slot confirms the block. -/
theorem asleep_after_vote (k : Nat) : ∃ r : Run (Fin 3) Fork, let P := Paper.inCore (Fin 3) Fork k
    r.Follows P ∧ (∀ s, r.Good P.toCount s) ∧ ∃ p Q, r.OnlyLeader 0 p Q ∧ Q.block ≠ ⊥ ∧
      (∃ v, r.voters 1 = {v} ∧ r.vote 1 v = Q.block ∧ v ∈ r.up 0 5 ∧ v ∉ r.awake 0) ∧
        r.awake 1 = ∅ ∧ ∀ s ≥ 2, (r.awake s).Nonempty ∧ ∀ v ∈ r.awake s, r.Confirms P v s Q.block := by
  have F := follows k
  have G := is_good k
  have O : run.OnlyLeader 0 1 offer := ⟨Set.ext fun y => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩, fun _ _ Q hQ => hQ.2⟩
  refine ⟨run, F, G, 1, offer, O, by decide, ⟨1, rfl, rfl, F.joined 0 rfl, fun h => absurd (awake_iff.1 h).2 (by omega)⟩,
    Set.eq_empty_of_forall_notMem fun v h => absurd (awake_iff.1 h).2 (by omega), fun s hs => ⟨⟨2, awake_iff.2 ⟨rfl, hs⟩⟩, ?_⟩⟩
  exact (Paper.claimed (Fin 3) Fork k run F).live 0 (Or.inl rfl) 0 1 offer ⟨fun i _ _ => G i, le_rfl, Or.inl rfl⟩ O trivial s (by omega) fun i _ _ => G i

end Consensus.Layers.Asleep
end
