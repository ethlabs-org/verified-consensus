module
public import ConsensusLeanTest.Layers.Check.Guide
public import ConsensusLeanTest.Layers.Chain.ProblemGlue
public import ConsensusLeanTest.Layers.Paper.Core
public import ConsensusLeanTest.Layers.Check.Plain
public import ConsensusLeanTest.Layers.Paper.Level
import Mathlib.Data.Set.Card.Arithmetic

public section

/-! # Runs of the paper level in which its situations occur

Not part of the design and not measured. Five validators: 0, 1 and 2 are honest and always awake,
and 3 and 4 vote in every slot for a fork that conflicts with every new block.
* In the runs of the first kind messages arrive, except that a slot can be bad and that a slot can
have no proposer. There is a new block in every other slot, and a new item for it.
* The last run has an outage of `k` slots, as long as the claims allow. In the lost slots an honest
node sees no vote of the two others, so the two votes for the fork are a majority for it. Without
its locks it would vote for the fork.
All are for every `k ≥ 2`. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Occurring

open Chain

/-- The blocks: a chain `on 0`, `on 1`, and so on, and a fork from genesis. -/
inductive Blk | on (n : Nat) | off

namespace Blk

instance : PartialOrder Blk where
  le | on a, on b => a ≤ b | on a, off => a = 0 | off, on _ => False | off, off => True
  le_refl | on _ => le_rfl | off => trivial
  le_trans
    | on _, on _, on _ => fun h h' => Nat.le_trans h h'
    | on _, on _, off => fun h h' => Nat.le_zero.1 (Nat.le_trans h (Nat.le_of_eq h'))
    | on _, off, off => fun h _ => h
    | on _, off, on _ => fun _ h => h.elim
    | off, on _, _ => fun h _ => h.elim
    | off, off, _ => fun _ h => h
  le_antisymm
    | on _, on _ => fun h h' => congrArg on (Nat.le_antisymm h h')
    | on _, off => fun _ h => h.elim
    | off, on _ => fun h _ => h.elim
    | off, off => fun _ _ => rfl

instance : OrderBot Blk where
  bot := on 0
  bot_le | on _ => Nat.zero_le _ | off => rfl

theorem on_le {a b : Nat} : on a ≤ on b ↔ a ≤ b := Iff.rfl
theorem on_off {a : Nat} : on a ≤ off ↔ a = 0 := Iff.rfl
theorem off_on {a : Nat} : ¬ off ≤ on a := fun h => h

theorem tree : Tree Blk
  | on a, on b, _ => fun _ _ => Nat.le_total a b
  | off, off, _ => fun _ _ => Or.inl le_rfl
  | on _, off, off => fun h _ => Or.inl h
  | off, on _, off => fun _ h => Or.inr h
  | on _, off, on _ => fun _ h => h.elim
  | off, on _, on _ => fun h _ => h.elim

/-- The fork conflicts with every block after genesis. -/
theorem conflict {a : Nat} (h : 1 ≤ a) : ¬ OneChain off (on a) := fun h' => h'.elim id fun h' => by
  have : a = 0 := h'
  omega

end Blk

open Blk

/-- What happens, in short: the block that the honest nodes vote for in a slot, the slots that are
lost, and those in which a vote of validator 4 reaches only node 0. -/
structure Plan where
  block : Nat → Nat
  lost : Nat → Prop
  late : Nat → Prop

namespace Plan

variable (p : Plan)

/-- The votes that node `v` has of slot `s`: in a lost slot only its own and those for the fork. -/
def seen (v : Fin 5) (s : Nat) : Votes (Fin 5) Blk :=
  {x | x.1 < 3 ∧ (p.lost s → x.1 = v) ∧ x.2 = on (p.block s) ∨
    3 ≤ x.1 ∧ (x.1 = 4 → p.late s → v = 0) ∧ x.2 = off}

/-- The proposal of slot `s + 1`, by node 0. -/
def next (s : Nat) : Proposal (Fin 5) Blk := ⟨on (p.block s + 1), on (p.block s), full (p.seen 0 s) (4 * s + 4)⟩

open Classical in
/-- The highest block with a majority. -/
noncomputable def top (s : Nat) : Blk := if p.lost s then off else on (p.block s)

/-- The run. A slot has a proposer if there is a new block in it. -/
noncomputable def run : Run (Fin 5) Blk where
  voters _ := {v | v < 3}
  others _ := {v | 3 ≤ v}
  up _ _ := {v | v < 3}
  vote s _ := on (p.block s)
  seen v s _ := p.seen v s
  has _ _ := Set.univ
  root _ _ := ⊥
  early _ := ∅
  result v s := if v < 3 then some (p.top s) else none
  received s _ := {Q | 1 ≤ s ∧ p.block s = p.block (s - 1) + 1 ∧ Q = p.next (s - 1)}
  leaders s := {x | 1 ≤ s ∧ p.block s = p.block (s - 1) + 1 ∧ x = (0, p.next (s - 1))}

/-- What the rules ask of a plan. No `k` slots in a row are lost, and in a lost slot the nodes hold
a lock on their block. -/
structure Works (k : Nat) : Prop where
  start : p.block 0 = 0
  step : ∀ s, p.block (s + 1) = p.block s ∨ p.block (s + 1) = p.block s + 1 ∧ ¬ p.lost s ∧ ¬ p.late s
  apart : ∀ s, p.lost s → ¬ p.late s
  window : ∀ j, k ≤ j + 1 → ∃ i ≤ j, j < i + k ∧ ¬ p.lost i
  locked : ∀ s, p.lost s → 1 ≤ p.block s ∧ ∃ j < s, s < j + k ∧ k ≤ j + 1 ∧
    ∀ i ≤ j, j < i + k → ¬ p.lost i ∧ p.block s ≤ p.block i

variable {p} {k : Nat}

theorem counts : Counts fun _ (A : Set (Fin 5)) => A.ncard :=
  ⟨fun _ => Set.ncard_empty _, fun _ _ _ h => Set.ncard_le_ncard h (Set.toFinite _), fun _ _ _ => Set.ncard_union_add_ncard_inter _ _⟩

theorem once (v : Fin 5) (s : Nat) (x : Fin 5) : ∀ X Y, (x, X) ∈ p.seen v s → (x, Y) ∈ p.seen v s → X = Y := by
  rintro X Y (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) (⟨h3, _, h4⟩ | ⟨h3, _, h4⟩)
  · exact h2.trans h4.symm
  · exact absurd h1 (not_lt.2 h3)
  · exact absurd h3 (not_lt.2 h1)
  · exact h2.trans h4.symm

theorem three : ({v | v < 3} : Set (Fin 5)).ncard = 3 := by
  rw [show ({v | v < 3} : Set (Fin 5)) = (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) by ext v; revert v; decide, Set.ncard_coe_finset]
  decide
theorem two : ({v | 3 ≤ v} : Set (Fin 5)).ncard = 2 := by
  rw [show ({v | 3 ≤ v} : Set (Fin 5)) = (({3, 4} : Finset (Fin 5)) : Set (Fin 5)) by ext v; revert v; decide, Set.ncard_coe_finset]
  decide
theorem five (A : Set (Fin 5)) : A.ncard ≤ 5 :=
  (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by rw [Set.ncard_univ]; simp)

/-- **What a majority supports**: the block of the honest nodes, or the fork if the slot is lost. -/
theorem majority_iff (w : p.Works k) {v : Fin 5} (hv : v < 3) (s : Nat) (C : Blk) :
    Majority (fun _ A => A.ncard) s (p.seen v s) (p.seen v s) C ↔ C ≤ p.top s := by
  change (heard (p.seen v s)).ncard < 2 * (support (p.seen v s) (p.seen v s) C).ncard ↔ _
  have sub : ∀ {A B : Set (Fin 5)}, A ⊆ B → A.ncard ≤ B.ncard := fun h => Set.ncard_le_ncard h (Set.toFinite _)
  have sup : ∀ {x X}, (x, X) ∈ p.seen v s → C ≤ X → x ∈ support (p.seen v s) (p.seen v s) C := fun h hC => ⟨⟨_, h, hC⟩, once v s _⟩
  unfold top
  by_cases hl : p.lost s
  · have ha := w.apart s hl
    rw [ite_eq_left hl]
    constructor
    · intro h
      by_contra hn
      have h1 : support (p.seen v s) (p.seen v s) C ⊆ {v} := by
        rintro x ⟨⟨X, ⟨_, h1, _⟩ | ⟨_, _, h1⟩, hC⟩, _⟩
        · exact h1 hl
        · exact absurd (h1 ▸ hC) hn
      have h2 : ({v, 3} : Set (Fin 5)) ⊆ heard (p.seen v s) := by
        rintro x (rfl | rfl)
        · exact ⟨_, Or.inl ⟨hv, fun _ => rfl, rfl⟩⟩
        · exact ⟨_, Or.inr ⟨le_rfl, fun h => absurd h (by decide), rfl⟩⟩
      have h3 := sub h1
      have h4 := sub h2
      rw [Set.ncard_pair (fun e => absurd (e ▸ hv) (by decide))] at h4
      rw [Set.ncard_singleton] at h3
      omega
    · intro hC
      have h1 : ({x | 3 ≤ x} : Set (Fin 5)) ⊆ support (p.seen v s) (p.seen v s) C := fun x hx =>
        sup (Or.inr ⟨hx, fun _ h => absurd h ha, rfl⟩) hC
      have h2 : heard (p.seen v s) ⊆ {v} ∪ {x | 3 ≤ x} := by
        rintro x ⟨X, ⟨_, h1, _⟩ | ⟨h1, _⟩⟩
        · exact Or.inl (h1 hl)
        · exact Or.inr h1
      have h3 := sub h1
      have h4 := (sub h2).trans (Set.ncard_union_le _ _)
      rw [Set.ncard_singleton, two] at h4
      rw [two] at h3
      omega
  · rw [ite_eq_right hl]
    constructor
    · intro h
      by_contra hn
      have h1 : support (p.seen v s) (p.seen v s) C ⊆ {x | 3 ≤ x} := by
        rintro x ⟨⟨X, ⟨_, _, h1⟩ | ⟨h1, _⟩, hC⟩, _⟩
        · exact absurd (h1 ▸ hC) hn
        · exact h1
      have h2 : ({x | x < 3} ∪ {3} : Set (Fin 5)) ⊆ heard (p.seen v s) := by
        rintro x (h | rfl)
        · exact ⟨_, Or.inl ⟨h, fun h => absurd h hl, rfl⟩⟩
        · exact ⟨_, Or.inr ⟨le_rfl, fun h => absurd h (by decide), rfl⟩⟩
      have h3 := sub h1
      have h4 := sub h2
      have h5 : Disjoint ({x | x < 3} : Set (Fin 5)) {3} := Set.disjoint_singleton_right.2 (show ¬ (3 : Fin 5) < 3 by decide)
      rw [Set.ncard_union_eq h5 (Set.toFinite _) (Set.toFinite _), three, Set.ncard_singleton] at h4
      rw [two] at h3
      omega
    · intro hC
      have h1 : ({x | x < 3} : Set (Fin 5)) ⊆ support (p.seen v s) (p.seen v s) C := fun x hx =>
        sup (Or.inl ⟨hx, fun h => absurd h hl, rfl⟩) hC
      have h3 := sub h1
      have h4 := five (heard (p.seen v s))
      rw [three] at h3
      omega

theorem mono (w : p.Works k) {i j : Nat} (h : i ≤ j) : p.block i ≤ p.block j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i m _
    change p.block i ≤ p.block (m + 1)
    rcases w.step m with h | ⟨h, _⟩ <;> omega

theorem result_eq {v : Fin 5} (hv : v < 3) (s : Nat) : p.run.result v s = some (p.top s) := ite_eq_left hv

/-- What binds a node that votes in slot `s + 1`. -/
theorem lock_iff {v : Fin 5} (hv : v < 3) {s S X} : X ∈ (Paper.inCore (Fin 5) Blk k).binds p.run v s S ↔
    ∃ j < s, s < j + k ∧ k ≤ j + 1 ∧ ∀ i ≤ j, j < i + k → X ≤ p.top i := by
  refine (binds_still fun _ _ _ => rfl).trans ?_
  have res := result_eq (p := p) hv
  constructor
  · rintro ⟨j, hj, L, ⟨_, ⟨h1, h2⟩, h3⟩, h4, rfl⟩
    refine ⟨j, hj, h3 ▸ h4, h1, fun i hi hk => ?_⟩
    obtain ⟨R, hR, hX⟩ := h2 i hi hk
    exact Option.some.inj ((res i).symm.trans hR) ▸ hX
  · rintro ⟨j, hj, h1, h2, h3⟩
    exact ⟨j, hj, ⟨"slow", X, j + k⟩, ⟨rfl, ⟨h2, fun i hi hk => ⟨_, res i, h3 i hi hk⟩⟩, rfl⟩, h1, rfl⟩

theorem vetoes_eq {v s} : (Paper.inCore (Fin 5) Blk k).vetoes p.run v s = (Paper.inCore (Fin 5) Blk k).binds p.run v s (p.run.used oneProposal v s) :=
  congrArg (Lock.block '' ·) (Set.image_id' _)

/-- **The head** is the block of the honest nodes, in a lost slot because of the locks. -/
theorem head (w : p.Works k) {v : Fin 5} (hv : v < 3) (s t : Nat) :
    p.run.Head (Paper.inCore (Fin 5) Blk k) v s (full (p.seen v s) t) (on (p.block s)) := by
  refine ⟨fun X hX => ?_, fun C hC hX => ?_, ?_⟩
  · obtain ⟨j, hj, _, h2, h3⟩ := (lock_iff hv).1 hX
    obtain ⟨i, hi, hk, hn⟩ := w.window j h2
    have := h3 i hi hk
    rw [top, ite_eq_right hn] at this
    exact this.trans (on_le.2 (mono w (by omega)))
  · have hC := (majority_iff w hv s C).1 hC
    unfold top at hC
    split at hC
    · next hl =>
      obtain ⟨h1, j, hj, h2, h3, h4⟩ := w.locked s hl
      have hon := hX (on (p.block s)) ((lock_iff hv).2 ⟨j, hj, h2, h3, fun i hi hk => by
        rw [top, ite_eq_right (h4 i hi hk).1]
        exact on_le.2 (h4 i hi hk).2⟩)
      cases C with
      | on a => exact (on_off.1 hC) ▸ on_le.2 (Nat.zero_le _)
      | off => exact absurd hon (conflict h1)
    · exact hC
  · by_cases hl : p.lost s
    · obtain ⟨_, j, hj, h2, h3, h4⟩ := w.locked s hl
      exact Or.inr (Or.inl ((lock_iff hv).2 ⟨j, hj, h2, h3, fun i hi hk => by
        rw [top, ite_eq_right (h4 i hi hk).1]
        exact on_le.2 (h4 i hi hk).2⟩))
    · refine Or.inr (Or.inr ((majority_iff w hv s _).2 ?_))
      rw [top, ite_eq_right hl]

/-- In a slot without losses all honest nodes have the same votes. -/
theorem same {s : Nat} (h1 : ¬ p.lost s) (h2 : ¬ p.late s) (v u : Fin 5) : p.seen v s = p.seen u s := by
  ext x
  simp [seen, h1, h2]

theorem view_eq (w : p.Works k) (v : Fin 5) (s : Nat) : p.run.view oneProposal v s = full (p.seen v s) (4 * s + 5) := by
  rw [view_full (fun _ _ => rfl) (fun _ _ => rfl) (among_one (V := Fin 5) (B := Blk)) fun Q hQ => by rw [hQ.2.2]; rfl]
  refine congrArg (full · _) (Set.union_eq_self_of_subset_right ?_)
  rintro _ ⟨⟨Q, x⟩, ⟨hQ, hx, -⟩, rfl⟩
  obtain ⟨-, h1, rfl⟩ := hQ.superset (Set.mem_singleton Q)
  have h1 : p.block (s + 1) = p.block s + 1 := h1
  rcases w.step s with h | ⟨_, h2, h3⟩
  · omega
  · change x ∈ p.seen v s
    rw [← same h2 h3 0 v]
    exact hx

theorem follows (w : p.Works k) : p.run.Follows (Paper.inCore (Fin 5) Blk k) where
  tree := tree
  start _ _ := congrArg on w.start
  genuine v s d x X hX := ⟨(lt_or_ge x 3).imp id id, fun hx => (hX.resolve_right fun h => absurd hx (not_lt.2 h.1)).2.2⟩
  before _ _ _ _ := le_rfl
  keeps _ _ _ _ _ _ _ := le_rfl
  roots _ _ := rfl
  stores _ _ _ _ := le_rfl
  climbs _ _ _ _ := le_rfl
  joined _ := le_rfl
  results s v hv C := by
    rw [look_full (fun _ _ => rfl) fun _ _ => rfl]
    refine (majority_iff w hv s C).trans ?_
    change _ ↔ ∃ R, (if v < 3 then some (p.top s) else none) = some R ∧ C ≤ R
    rw [ite_eq_left (show v < 3 from hv)]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨R, h, hC⟩ => Option.some.inj h ▸ hC⟩
  asleep _ _ hv := ite_eq_right hv
  onParent s v Q hQ := by
    obtain ⟨-, -, rfl⟩ := hQ
    refine ⟨?_, trivial⟩
    exact lt_of_le_not_ge (on_le.2 (Nat.le_succ _)) fun h => absurd (on_le.1 h) (Nat.not_succ_le_self _)
  votes s v hv := by
    refine ⟨on (p.block s), (view_eq w v s).symm ▸ head w hv s _, ?_, fun h => h.elim⟩
    rw [Run.open_all _ _ rfl]
    by_cases h : p.block (s + 1) = p.block s + 1
    · exact Or.inl ⟨p.next s, Set.ext fun Q => ⟨fun h => h.2.2, fun h' => ⟨by omega, h, h'⟩⟩, rfl, congrArg on h⟩
    · refine Or.inr ⟨fun Q hQ => absurd (hQ.superset (Set.mem_singleton Q)).2.1 h, congrArg on ?_⟩
      exact (w.step s).resolve_right fun h' => h h'.1
  proposes s q Q hl := by
    obtain ⟨-, -, h⟩ := hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨show (0 : Fin 5) < 3 by decide, lt_of_le_not_ge (on_le.2 (Nat.le_succ _)) fun h => absurd (on_le.1 h) (Nat.not_succ_le_self _),
      (look_full (r := p.run) (fun _ _ => rfl) fun _ _ => rfl).symm, _, head w (by decide) s _, rfl⟩

theorem time {s : Nat} (h : ¬ p.lost s) : p.run.OnTime (Paper.inCore (Fin 5) Blk k).toCount s where
  blocks _ _ _ _ _ := trivial
  arrive _ hx _ _ := Or.inl ⟨hx, fun h' => absurd h' h, rfl⟩
  majority := by
    change ({v | 3 ≤ v} : Set (Fin 5)).ncard < ({v | v < 3} : Set (Fin 5)).ncard
    rw [three, two]
    decide

theorem good {s : Nat} (h1 : ¬ p.lost s) (h2 : ¬ p.late s) : p.run.Good (Paper.inCore (Fin 5) Blk k).toCount s where
  toOnTime := time h1
  relay _ _ _ v _ u _ _ := ⟨backed_of (same h1 h2 v u).le, fun _ _ _ => trivial⟩
  earlier _ _ _ _ _ _ _ := trivial
  proposal _ hx _ _ _ _ := ⟨hx.1, hx.2.1, congrArg Prod.snd hx.2.2⟩

/-- A slot in which a vote is not passed on is not good. -/
theorem late_bad {s : Nat} (hs : p.late s) : ¬ p.run.Good (Paper.inCore (Fin 5) Blk k).toCount s := by
  intro h
  rcases (h.relay 5 (by omega) le_rfl 0 (show (0 : Fin 5) < 3 by decide) 1 (show (1 : Fin 5) < 3 by decide) (by omega)).1 4 off
    (Or.inr ⟨by decide, fun _ _ => rfl, rfl⟩) with h | ⟨X, Y, hX, hY, hn⟩
  · rcases h with ⟨h, _⟩ | ⟨_, h, _⟩
    · exact absurd h (by decide)
    · exact absurd (h rfl hs) (by decide)
  · exact hn (once 1 _ 4 X Y hX hY)

theorem led {s : Nat} (h : p.block (s + 1) = p.block s + 1) : p.run.OnlyLeader s 0 (p.next s) :=
  ⟨Set.ext fun _ => ⟨fun h => h.2.2, fun h' => ⟨Nat.succ_pos s, h, h'⟩⟩, fun _ _ _ hQ => hQ.2.2⟩

/-- The same run in the short text. -/
noncomputable def plain : Plain.Run (Fin 5) Blk :=
  ⟨p.run.voters, p.run.others, fun _ => {v | v < 3}, p.run.vote, p.run.seen, p.run.result, p.run.received, p.run.leaders⟩
theorem plain_core : p.plain.core = p.run := by rfl
theorem resolved (s v) : ∀ Q ∈ p.plain.received s v, Q.votes.resolved = Q.votes.all := by
  rintro Q ⟨-, -, rfl⟩; rfl
theorem plain_follows (w : p.Works k) : p.plain.Follows (Paper.goldilocks (Fin 5) Blk k) :=
  Plain.Run.follows_back (fun _ _ _ => among_one _ _ _) p.resolved (follows w)
theorem plain_good {s : Nat} : p.plain.Good (Paper.goldilocks (Fin 5) Blk k) s ↔ p.run.Good (Paper.inCore (Fin 5) Blk k).toCount s := Plain.Run.good_iff
theorem plain_time {s : Nat} : p.plain.OnTime (Paper.goldilocks (Fin 5) Blk k) s ↔ p.run.OnTime (Paper.inCore (Fin 5) Blk k).toCount s := Plain.Run.onTime_iff

end Plan

/-! ## What comes from outside -/

/-- Node 0 is elected for every slot with a new block, and node 3, who is faulty, for the others.
Block `on (n + 1)` adds item `n`, and genesis adds none. The user is in step with the chain: it
gives node 0 in slot `s` the item for which the nodes vote in slot `s + 1`. A node has at the start
of a slot the items that were given until then. `votes` says how a run names the votes. -/
def outside {Runs : Type} (votes : Runs → Nat → Fin 5 → Blk) : Outside (Fin 5) Blk Runs Nat where
  elected r s := {v | votes r s 0 = votes r (s - 1) 0 ∧ v = 3 ∨ votes r s 0 ≠ votes r (s - 1) 0 ∧ v = 0}
  txs C := {n | C = on (n + 1)}
  asked r v s := {n | v = 0 ∧ votes r (s + 1) 0 = on (n + 1)}
  has r _ s := {n | on (n + 1) ≤ votes r s 0}

/-- Every item up to that of slot `s` was given by then. -/
theorem Plan.given {p : Plan} {k : Nat} (w : p.Works k) {n : Nat} : ∀ {s}, n + 1 ≤ p.block (s + 1) →
    ∃ s₀ ≤ s, p.block (s₀ + 1) = n + 1
  | 0, h => ⟨0, le_rfl, by have := w.start; rcases w.step 0 with h | h <;> omega⟩
  | s + 1, h => by
    by_cases h' : n + 1 ≤ p.block (s + 1)
    · obtain ⟨s₀, h1, h2⟩ := given w h'
      exact ⟨s₀, h1.trans (Nat.le_succ s), h2⟩
    · exact ⟨s + 1, le_rfl, by rcases w.step (s + 1) with h | h <;> omega⟩

theorem includes {p : Plan} {k : Nat} (w : p.Works k) :
    Includes Plain.Run.leaders (outside Plain.Run.vote) p.plain where
  given s q Q _ x hx :=
    let ⟨s₀, h1, h2⟩ := Plan.given w (on_le.1 hx)
    ⟨s₀, h1, 0, rfl, congrArg on h2⟩
  all s q Q hl x hx := by
    obtain ⟨-, h, hQ⟩ := hl
    obtain ⟨-, rfl⟩ := Prod.mk.inj hQ
    exact ⟨on (x + 1), le_trans hx (on_le.2 h.le), rfl⟩
  only s q Q hl x hx := by
    obtain ⟨-, h, hQ⟩ := hl
    obtain ⟨-, rfl⟩ := Prod.mk.inj hQ
    have hx : on (p.block s + 1) = on (x + 1) := hx
    exact (congrArg (· ≤ on (p.block (s + 1))) hx).mp (on_le.2 h.ge)
  genesis C hC := by
    ext x
    refine iff_of_false (fun h => ?_) id
    exact absurd (on_le.1 (h ▸ hC (on 0) : on (x + 1) ≤ on 0)) (Nat.not_succ_le_zero x)

/-- Who is elected proposes, if it is honest, and nobody else does. -/
theorem elected {p : Plan} {k : Nat} (w : p.Works k) (s : Nat) :
    p.block (s + 1) = p.block s ∧ (outside Plain.Run.vote).elected p.plain (s + 1) = {3} ∨
      p.block (s + 1) = p.block s + 1 ∧ (outside Plain.Run.vote).elected p.plain (s + 1) = {0} := by
  rcases w.step s with h | ⟨h, -⟩
  · have e : on (p.block (s + 1)) = on (p.block s) := congrArg on h
    exact Or.inl ⟨h, Set.ext fun v => ⟨fun hv => hv.elim And.right fun hv => absurd e hv.1, fun hv => Or.inl ⟨e, hv⟩⟩⟩
  · have e : on (p.block (s + 1)) ≠ on (p.block s) := fun h' => by
      have : p.block (s + 1) = p.block s := by injection h'
      omega
    exact Or.inr ⟨h, Set.ext fun v => ⟨fun hv => hv.elim (fun hv => absurd hv.1 e) And.right, fun hv => Or.inr ⟨e, hv⟩⟩⟩

theorem proposes {p : Plan} {k : Nat} (w : p.Works k) :
    Proposes (fun r => r.outcome (Paper.goldilocks (Fin 5) Blk k)) Plain.Run.leaders (outside Plain.Run.vote) p.plain where
  proposes s v hv (ha : v < 3) := by
    rcases elected w s with ⟨-, e⟩ | ⟨h, e⟩
    · rw [e] at hv
      exact absurd (hv ▸ ha : (3 : Fin 5) < 3) (by decide)
    · rw [e] at hv
      exact ⟨p.next s, Nat.succ_pos s, h, by rw [Set.mem_singleton_iff.1 hv]; rfl⟩
  elected s v Q hl := by
    obtain ⟨-, h, hQ⟩ := hl
    obtain ⟨rfl, -⟩ := Prod.mk.inj hQ
    rcases elected w s with ⟨h', -⟩ | ⟨-, e⟩
    · have h : p.block (s + 1) = p.block s + 1 := h
      omega
    · exact e ▸ rfl
  only s v Q _ _ hl := by
    obtain ⟨-, h, hQ⟩ := hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hQ
    exact Plan.led h

/-! ## Runs in which messages arrive -/

/-- There is a new block in every slot but two: slot `q`, and the one after slot `z`. In slot `z` a
vote is not passed on. -/
def gaps (z q : Nat) : Plan :=
  ⟨fun s => s - (if z < s then 1 else 0) - (if q ≤ s then 1 else 0), fun _ => False, fun s => s = z⟩

section Gaps
variable {k z q h i e : Nat}

theorem gaps_works (hk : 1 ≤ k) (hq : 1 ≤ q) (hz : q ≠ z + 1) : (gaps z q).Works k where
  start := by simp only [gaps]; omega
  step s := by
    by_cases h : s = z ∨ s + 1 = q
    · refine Or.inl ?_
      simp only [gaps]
      split_ifs <;> omega
    · refine Or.inr ⟨?_, id, fun h' => h (Or.inl h')⟩
      simp only [gaps]
      split_ifs <;> omega
  apart _ h := h.elim
  window j _ := ⟨j, le_rfl, by omega, id⟩
  locked _ h := h.elim

/-- How a run of this level looks from outside. -/
noncomputable abbrev out (k : Nat) (r : Plain.Run (Fin 5) Blk) : Outcome (Fin 5) Blk := r.outcome (Paper.goldilocks (Fin 5) Blk k)

/-- The chain on this level, with these elections and items. -/
noncomputable abbrev sys (k : Nat) : System (Fin 5) (Set Blk) Nat :=
  system (fun r : Plain.Run (Fin 5) Blk => r.Follows (Paper.goldilocks (Fin 5) Blk k)) (out k) Plain.Run.leaders (outside Plain.Run.vote)

private theorem gaps_led (hk : 1 ≤ k) (hq : 1 ≤ q) (hz : q ≠ z + 1) {s : Nat} (h1 : s ≠ z) (h2 : s + 1 ≠ q) :
    Led ((sys k).draw (gaps z q).plain) s := by
  refine ⟨0, show (0 : Fin 5) < 3 by decide, (((elected (gaps_works hk hq hz) s).resolve_left ?_).2)⟩
  rintro ⟨h, -⟩
  simp only [gaps] at h
  split_ifs at h <;> omega

private theorem confirmed {p : Plan} {v : Fin 5} {s : Nat} {C : Blk} (hl : ¬ p.lost s)
    (h : p.plain.Confirms (Paper.goldilocks (Fin 5) Blk k) v s C) : C ≤ on (p.block s) := by
  obtain ⟨⟨R, hR, hC⟩, -⟩ := h
  have hR : (if v < 3 then some (p.top s) else none) = some R := hR
  rw [Plan.top, ite_eq_right hl] at hR
  split at hR
  · exact Option.some.inj hR ▸ hC
  · exact absurd hR nofun

private theorem gaps_rules (hk : 1 ≤ k) (hq : 1 ≤ q) (hz : q ≠ z + 1) : (sys k).Rules (gaps z q).plain :=
  have w := gaps_works hk hq hz
  ⟨Plan.plain_follows w, proposes w, includes w⟩

/-- All slots but slot `z` are good. -/
private theorem gaps_good (hq : 1 ≤ q) (hz : q ≠ z + 1) {s : Nat} (hs : s ≠ z) :
    (out k (gaps z q).plain).good s ∧
      Reaches (out k) (outside Plain.Run.vote) (gaps z q).plain s :=
  ⟨Plan.plain_good.2 (Plan.good id hs), fun _ h₀ _ _ hx _ _ =>
    hx.2.ge.trans (on_le.2 (Plan.mono (gaps_works le_rfl hq hz) (Nat.succ_le_succ h₀.le)))⟩

private theorem gaps_lucky (hk : 1 ≤ k) (hq : 1 ≤ q) (hz : q ≠ z + 1) {a b : Int} (h₁ : ∀ s : Nat, a ≤ 4 * (s + 1) → (4 * (s + 1) : Int) ≤ b → s ≠ z)
    (h₂ : 1 ≤ i ∨ b < 4 * q) : Lucky ((sys k).draw (gaps z q).plain) i a b := by
  intro s hs hs'
  by_cases h : s + 1 = q
  · exact ⟨1, by omega, gaps_led hk hq hz (h₁ _ (by push_cast; omega) (by push_cast; omega)) (by omega)⟩
  · exact ⟨0, Nat.zero_le _, gaps_led hk hq hz (h₁ _ (by omega) (by omega)) h⟩

/-- Slot `q` was missed: a faulty node was elected. -/
private theorem gaps_missed (hk : 1 ≤ k) (hq : 1 ≤ q) (hz : q ≠ z + 1) : Missed ((sys k).draw (gaps z q).plain) (4 * q) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hq
  refine ⟨s, by push_cast; rfl, fun p hp (ha : p < 3) => ?_⟩
  rcases elected (gaps_works hk hq hz) s with ⟨-, e⟩ | ⟨h, -⟩
  · have hp : p ∈ (outside Plain.Run.vote).elected (gaps z (s + 1)).plain (s + 1) := hp
    rw [e] at hp
    exact absurd (hp ▸ ha : (3 : Fin 5) < 3) (by decide)
  · simp only [gaps] at h
    split_ifs at h <;> omega

/-- The item of slot `h` is owed at time `e`. -/
private theorem gaps_owed (hh : 1 ≤ h) (hq : 1 ≤ q) (hz : q ≠ z + 1) (hn : z < h - 1 ∨ h < z)
    (he : e = 4 * h + 4 + (4 * i + 13)) :
    ((sys k).shown (gaps z q).plain).Owed (fun v s => {C | (gaps z q).plain.Confirms (Paper.goldilocks (Fin 5) Blk k) v s C})
      (4 * h + 4) ((sys k).delays (gaps z q).plain ((pace k).latency i + 1)) e := by
  have new : (gaps z q).block (h - 1) + 1 ≤ (gaps z q).block (h + 1) := by
    simp only [gaps]
    split_ifs <;> omega
  refine ⟨(gaps z q).block (h + 1) - 1, 0, ⟨h, 0, by omega, rfl, ?_⟩,
    ⟨0, 0, trivial, show (4 * (0 : Nat) + 6 : Int) ≤ 4 * h + 4 by omega,
      show (6 : Int) ≤ 4 * (0 : Nat) + 6 by omega, show (0 : Fin 5) < 3 by decide⟩,
    fun v s _ hs _ => ?_, ?_, by omega, show (0 : Fin 5) < 3 by decide⟩
  · exact congrArg on (by omega : (gaps z q).block (h + 1) = _)
  · rintro ⟨C, hC, rfl⟩
    have hs : (4 * s + 6 : Int) ≤ 4 * h + 4 := hs
    have h₁ := on_le.1 (confirmed id hC)
    have h₂ := Plan.mono (gaps_works le_rfl hq hz) (show s ≤ h - 1 by omega)
    omega
  · change (4 * h + 4 : Int) + ((4 * i + 12 + 1 : Nat) : Int) * 1 ≤ e
    omega

variable (hk : 1 ≤ k)
include hk

/-- A run in which all slots are good. -/
private theorem gaps_goes (hh : 1 ≤ h) (hq : 1 ≤ q) (he : e = 4 * h + 4 + (4 * i + 13)) (hz : e < z) (hqz : q ≠ z + 1)
    (hi : 1 ≤ i ∨ e < q) : GoesOn.Shows (sys k) (Sleepy (out k) (outside Plain.Run.vote)) Lucky (pace k)
      (fun r v s => {C | r.Confirms (Paper.goldilocks (Fin 5) Blk k) v s C}) i (gaps z q).plain (4 * h + 4) e where
  rules := gaps_rules hk hq hqz
  isSleepy := ⟨fun s hs => gaps_good hq hqz (by omega), id⟩
  isLucky := gaps_lucky hk hq hqz (fun s _ (hs : (4 * (s + 1) : Int) ≤ (e : Nat)) => by omega) (hi.imp_right fun h => show (e : Int) < _ by omega)
  offered := by omega
  owed := gaps_owed hh hq hqz (by omega) he

/-- A run in which slot `z` is bad, and the first good time is `g`. -/
private theorem gaps_recovers {g : Nat} (hh : h = g + 8 * k + 8) (hq : g < q) (hz : z = if g = 0 then e + 1 else (g - 1) / 4)
    (hqz : q ≠ z + 1) (he : e = 4 * h + 4 + (4 * i + 13)) (hi : 1 ≤ i ∨ e < q) :
    LiveAgain.Shows (sys k) (Healthy (out k) (outside Plain.Run.vote)) Lucky (pace k)
      (fun r v s => {C | r.Confirms (Paper.goldilocks (Fin 5) Blk k) v s C}) i g (gaps z q).plain (4 * h + 4) e := by
  have healed : (pace k).healed (sys k) (gaps z q).plain i g = h := by
    change max (g : Int) 0 + ((8 * k + 8 : Nat) : Int) * 1 = h
    omega
  have hz : g = 0 ∧ z = e + 1 ∨ 1 ≤ g ∧ z = (g - 1) / 4 := by split_ifs at hz <;> omega
  refine ⟨gaps_rules hk (by omega) hqz, ⟨fun s hs hg => gaps_good (by omega) hqz (by omega), id⟩, fun g' h0 hg' hH => ?_,
    gaps_lucky hk (by omega) hqz (fun s h₁ h₂ => ?_) (hi.imp_right fun h => show (e : Int) < _ by omega), by rw [healed]; omega,
    gaps_owed (by omega) (by omega) hqz (by omega) he, ?_⟩
  · have hg' : max g' 0 + ((5 : Nat) : Int) * 1 + 1 < g := hg'
    exact Plan.late_bad (p := gaps z q) (k := k) (s := z) rfl (Plan.plain_good.1 (hH z (by omega) (by omega)).1)
  · have h₁ : max (g : Int) 0 + ((5 : Nat) : Int) * 1 + 1 ≤ 4 * (s + 1) := h₁
    have h₂ : (4 * (s + 1) : Int) ≤ e := h₂
    omega
  · rw [healed]
    refine ⟨0, 1, h + 1, h + 2, by decide, by omega, by omega, by omega, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
    · exact show (0 : Fin 5) < 3 by decide
    · exact show (1 : Fin 5) < 3 by decide
    · exact show (0 : Fin 5) < 3 by decide

end Gaps

/-! ## A run with an outage -/

/-- Block `on 1` comes in slot 1. In slot `k + 2` a vote is not passed on. The next `k - 1` slots
are lost, and slot `2 * k + 2` is good. After it there is a new block in every slot. -/
def outage (k : Nat) : Plan :=
  ⟨fun s => if s = 0 then 0 else if s ≤ 2 * k + 2 then 1 else s - (2 * k + 1), fun s => k + 2 < s ∧ s < 2 * k + 2, fun s => s = k + 2⟩

theorem outage_works {k : Nat} (hk : 2 ≤ k) : (outage k).Works k where
  start := rfl
  step s := by
    simp only [outage]
    split <;> split <;> (try split) <;> (try split) <;> omega
  apart s h := by simp only [outage] at *; omega
  window j _ := by
    by_cases h : k + 2 < j ∧ j < 2 * k + 2
    · exact ⟨k + 2, by omega, by omega, fun h => absurd h.1 (lt_irrefl _)⟩
    · exact ⟨j, le_rfl, by omega, h⟩
  locked s h := by
    have h : k + 2 < s ∧ s < 2 * k + 2 := h
    have b : ∀ i, 1 ≤ i → i ≤ 2 * k + 2 → (outage k).block i = 1 := fun i h1 h2 => by
      simp only [outage]
      rw [ite_eq_right (by omega), ite_eq_left h2]
    refine ⟨(b s (by omega) (by omega)).ge, k + 2, h.1, by omega, by omega, fun i hi hk' => ⟨fun h => ?_, ?_⟩⟩
    · have h : k + 2 < i ∧ i < 2 * k + 2 := h
      omega
    · rw [b s (by omega) (by omega), b i (by omega) (by omega)]

/-- The outage below, in the core. -/
theorem outage_core {k : Nat} (hk : 2 ≤ k) :
    let r := (outage k).run
    let C : Blk := on 1
    let D : Blk := off
    let P := Paper.inCore (Fin 5) Blk k
    let m := k + 2
    let e := m + k
    r.Follows P ∧ (r.outcome P).Outage k k m e ∧ (∀ i ≥ e, (r.outcome P).good i) ∧
      (∀ t, Out (fun r => r.outcome P) k k r (4 * 1 + 6) (4 * m + 2) (4 * e + 1) t) ∧
      r.Confirms P 0 1 C ∧ 1 + k + 1 ≤ m ∧ 0 ∈ (outside Plain.Run.vote).txs C ∧ ¬ OneChain D C ∧
      (∀ s, m ≤ s → s < e → ¬ (r.outcome P).good s) ∧
      ∀ s, m < s → s < e → ¬ (r.outcome P).onTime s ∧ ∀ v ∈ r.voters (s + 1), v ∈ r.awake s ∧ r.result v s = some D ∧
        (∀ u ∈ r.voters s, u ≠ v → ∀ d X, (u, X) ∉ r.seen v s d) ∧
        (∀ H, IsHead P.size ∅ s (r.view P.ballot v s) H ↔ H = D) ∧ r.vote (s + 1) v = C := by
  have w := outage_works hk
  have b : ∀ i, 1 ≤ i → i ≤ 2 * k + 2 → (outage k).block i = 1 := fun i h1 h2 => by
    simp only [outage]
    rw [ite_eq_right (by omega), ite_eq_left h2]
  have zero : (0 : Fin 5) < 3 := by decide
  have one : (1 : Fin 5) < 3 := by decide
  have lost : ∀ {s}, k + 2 < s → s < k + 2 + k → (outage k).lost s := fun h1 h2 => ⟨h1, by omega⟩
  have fine : ∀ {s}, s < k + 2 ∨ k + 2 + k ≤ s → (outage k).run.Good (Paper.inCore (Fin 5) Blk k).toCount s := fun {s} h =>
    Plan.good (fun h' => by have h' : k + 2 < s ∧ s < 2 * k + 2 := h'; omega) (fun h' => by have h' : s = k + 2 := h'; omega)
  have bad : ∀ {s}, k + 2 < s → s < k + 2 + k → ¬ (outage k).run.OnTime (Paper.inCore (Fin 5) Blk k).toCount s := fun h1 h2 h => by
    rcases h.arrive 1 one 0 zero with ⟨_, h, _⟩ | ⟨h, _⟩
    · exact absurd (h (lost h1 h2)) (show ¬ (1 : Fin 5) = 0 by decide)
    · exact absurd h (show ¬ (3 : Fin 5) ≤ 1 by decide)
  have O : ((outage k).run.outcome (Paper.inCore (Fin 5) Blk k)).Outage k k (k + 2) (k + 2 + k) := ⟨fun i hi => fine (Or.inl hi), Plan.time fun h => absurd h.1 (lt_irrefl _), ⟨by omega, le_rfl⟩, hk, fun _ _ _ _ hv _ _ _ _ => hv⟩
  refine ⟨Plan.follows w, O, fun i hi => fine (Or.inr hi),
    fun _ => ⟨k + 2, k + 2 + k, O, fun i hi _ => fine (Or.inr hi), by push_cast; omega, by push_cast; rfl, by push_cast; rfl⟩, ⟨⟨on 1, Or.inl ?_, le_rfl⟩, fun X hX => ?_⟩, by omega, rfl, conflict le_rfl, fun s h1 h2 h => ?_, fun s h1 h2 => ⟨bad h1 h2, fun v hv => ⟨hv, ?_, ?_, fun H => ?_, congrArg on (b _ (by omega) (by omega))⟩⟩⟩
  · refine (Plan.result_eq zero 1).trans (congrArg some ?_)
    rw [Plan.top, ite_eq_right fun h => by have h : k + 2 < 1 ∧ _ := h; omega, b 1 le_rfl (by omega)]
  · obtain ⟨j, hj, h1, h2, _⟩ := (Plan.lock_iff zero).1 (Plan.vetoes_eq ▸ hX)
    have hj : j < 1 := hj
    omega
  · rcases h1.eq_or_lt with rfl | h1
    · exact Plan.late_bad (p := outage k) rfl h
    · exact bad h1 h2 h.toOnTime
  · exact (Plan.result_eq hv s).trans (congrArg some (ite_eq_left (lost h1 h2)))
  · rintro u hu hne d X (⟨_, h, _⟩ | ⟨h, _⟩)
    · exact hne (h (lost h1 h2))
    · exact absurd hu (not_lt.2 h)
  · have hm := Plan.majority_iff w (v := v) hv s
    rw [Plan.top, ite_eq_left (lost h1 h2)] at hm
    change IsHead _ ∅ s ((outage k).run.view oneProposal v s) H ↔ _
    rw [Plan.view_eq w]
    constructor
    · intro h
      refine le_antisymm ?_ (h.aboveMajorities off ((hm off).2 le_rfl) fun _ h => h.elim)
      exact h.isOne.elim (fun h => h ▸ bot_le) fun h => h.elim (fun h => h.elim) (hm H).1
    · rintro rfl
      exact ⟨fun _ h => h.elim, fun C hC _ => (hm C).1 hC, Or.inr (Or.inr ((hm off).2 le_rfl))⟩

/-- It is an outage for the claims, until every time. -/
private theorem outage_out {k : Nat} (hk : 2 ≤ k) (t : Int) : Out (out k) k k (outage k).plain (4 * 1 + 6)
    (4 * (k + 2 : Nat) + 2) (4 * (k + 2 + k : Nat) + 1) t := by
  obtain ⟨-, -, -, h, -⟩ := outage_core hk
  obtain ⟨m, e, O, h1, h2⟩ := h t
  exact ⟨m, e, ⟨fun i hi => Plan.plain_good.2 (O.before i hi), Plan.plain_time.2 O.last, O.short, O.binds, O.stayed⟩,
    fun i hi hi' => Plan.plain_good.2 (h1 i hi hi'), h2⟩

/-- **An outage occurs in which only the locks keep the output**, for every `k ≥ 2`. It is as long
as the claims allow: from late in slot `m = k + 2` until slot `e = m + k`.
* Node 0 confirms block `C` in slot 1, and an item is in it.
* The time at which this is read is just early enough for the claim about outages (`Out`).
* No slot from `m` to `e - 1` is good. In those after `m`, no honest node ever has the vote of
another one.
* In those slots each honest node finds a majority for the fork, which conflicts with `C`. Without
locks the fork would be its only head for the next slot. With them it votes for `C`. -/
theorem outage_occurs {k : Nat} (hk : 2 ≤ k) : ∃ (r : Plain.Run (Fin 5) Blk) (C D : Blk), let P := Paper.goldilocks (Fin 5) Blk k
    let m := k + 2
    let e := m + k
    r.Follows P ∧ Includes Plain.Run.leaders (outside Plain.Run.vote) r ∧ (r.outcome P).Outage k k m e ∧ (∀ i ≥ e, (r.outcome P).good i) ∧
      (∀ t, Out (fun r : Plain.Run (Fin 5) Blk => r.outcome P) k k r (4 * 1 + 6) (4 * m + 2) (4 * e + 1) t) ∧
      r.Confirms P 0 1 C ∧ 1 + k + 1 ≤ m ∧ 0 ∈ (outside Plain.Run.vote).txs C ∧ ¬ OneChain D C ∧
      (∀ s, m ≤ s → s < e → ¬ (r.outcome P).good s) ∧
      ∀ s, m < s → s < e → ¬ (r.outcome P).onTime s ∧ ∀ v ∈ r.voters (s + 1), v ∈ r.awake s ∧ r.result v s = some D ∧
        (∀ u ∈ r.voters s, u ≠ v → ∀ d X, (u, X) ∉ r.seen v s d) ∧
        (∀ H, IsHead P.size ∅ s (full (r.view P v s) 0) H ↔ H = D) ∧ r.vote (s + 1) v = C := by
  obtain ⟨-, h3, h4, -, h6, h7, h8, h9, h10, h11⟩ := outage_core hk
  have g : ∀ {s}, ((outage k).plain.outcome (Paper.goldilocks (Fin 5) Blk k)).good s ↔ ((outage k).run.outcome (Paper.inCore (Fin 5) Blk k)).good s := Plan.plain_good
  have o : ∀ {s}, ((outage k).plain.outcome (Paper.goldilocks (Fin 5) Blk k)).onTime s ↔ ((outage k).run.outcome (Paper.inCore (Fin 5) Blk k)).onTime s := Plan.plain_time
  have O : ∀ {m e}, ((outage k).run.outcome (Paper.inCore (Fin 5) Blk k)).Outage k k m e → ((outage k).plain.outcome (Paper.goldilocks (Fin 5) Blk k)).Outage k k m e := fun h =>
    ⟨fun i hi => g.2 (h.before i hi), o.2 h.last, h.short, h.binds, h.stayed⟩
  have par : ∀ s v, ∀ Q ∈ (outage k).plain.received s v, Q.parent < Q.block ∧ Q.votes.resolved = Q.votes.all := (Plan.plain_follows (outage_works hk)).onParent
  refine ⟨(outage k).plain, on 1, off, Plan.plain_follows (outage_works hk), includes (outage_works hk), O h3, fun i hi => g.2 (h4 i hi),
    outage_out hk,
    (Plain.Run.refines.confirms 0 1 _).2 h6, h7, h8, h9, fun s a b h => h10 s a b (g.1 h), fun s a b => ⟨fun h => (h11 s a b).1 (o.1 h), fun v hv => ?_⟩⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := (h11 s a b).2 v hv
  refine ⟨a1, a2, a3, fun H => ?_, a5⟩
  have e1 := Plain.Run.view_eq (r := (outage k).plain) (P := Paper.goldilocks (Fin 5) Blk k) (fun _ _ _ => among_one _ _ _) par v s
  rw [← a4 H]
  change _ ↔ IsHead _ ∅ s ((outage k).plain.core.view oneProposal v s) H
  rw [show (outage k).plain.core.view oneProposal v s = _ from e1]
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-! ## All situations -/

/-- **The situations of the paper level occur**, for every `k ≥ 2`. -/
theorem paper_occurs {k : Nat} (hk : 2 ≤ k) : Occurs (fun r : Plain.Run (Fin 5) Blk => r.Follows (Paper.goldilocks (Fin 5) Blk k))
    (fun r : Plain.Run (Fin 5) Blk => r.outcome (Paper.goldilocks (Fin 5) Blk k)) Plain.Run.leaders (outside Plain.Run.vote) k k where
  goesOn i := ⟨_, _, _, _, rfl, gaps_goes (h := 1) (q := 4 * i + 22) (z := 4 * i + 22) (by omega) le_rfl (by omega) rfl (by omega)
    (by omega) (Or.inr (by omega))⟩
  goesOnPast i hi := ⟨_, _, _, _, rfl, gaps_goes (h := 1) (q := 1) (z := 4 * i + 22) (by omega) le_rfl le_rfl rfl (by omega)
    (by omega) (Or.inl hi), _, show (0 : Int) ≤ 4 * (1 : Nat) by decide, show (4 * (1 : Nat) : Int) < 4 * (1 : Nat) + 4 by decide,
    gaps_missed (by omega) le_rfl (by omega)⟩
  liveAgain _ i g hg := by
    obtain ⟨g, rfl⟩ := Int.eq_ofNat_of_zero_le hg
    exact ⟨_, _, _, _, rfl, gaps_recovers (q := 4 * (g + 8 * k + 8) + 4 + (4 * i + 13) + 1) (by omega) rfl (by omega) rfl
      (by split_ifs <;> omega) rfl (Or.inr (by omega))⟩
  liveAgainPast _ i g hi hg := by
    obtain ⟨g, rfl⟩ := Int.eq_ofNat_of_zero_le hg
    refine ⟨_, _, _, _, rfl, gaps_recovers (q := g + 8 * k + 8) (by omega) rfl (by omega) rfl
      (by split_ifs <;> omega) rfl (Or.inl hi), 4 * (g + 8 * k + 8 : Nat), ?_, ?_, gaps_missed (by omega) (by omega) (by split_ifs <;> omega)⟩
    · change max (g : Int) 0 + ((5 : Nat) : Int) * 1 + 1 ≤ _
      omega
    · change _ < (4 * (g + 8 * k + 8 : Nat) + 4 : Int)
      omega
  lasts := by
    have w := outage_works hk
    obtain ⟨-, -, -, -, h6, -⟩ := outage_core hk
    refine ⟨_, (outage k).plain, _, _, _, 4 * (k + 2 + k : Nat) + 6, rfl, ⟨Plan.plain_follows w, proposes w, includes w⟩, ⟨outage_out hk _, id⟩,
      by omega, ⟨0, 0, ⟨by decide, show (0 : Fin 5) < 3 by decide⟩, ⟨on 1, (Plain.Run.refines.confirms 0 1 _).2 h6, rfl⟩, 0, 0,
        trivial, show (4 * (0 : Nat) + 6 : Int) < 4 * 1 + 6 by decide,
        ⟨show (6 : Int) ≤ 4 * (0 : Nat) + 6 by decide, show (0 : Fin 5) < 3 by decide⟩, ?_⟩,
      4 * (k + 2 + k : Nat) + 6, 0, ?_, le_rfl, ⟨by omega, show (0 : Fin 5) < 3 by decide⟩⟩
    · rintro ⟨C, hC, rfl⟩
      exact absurd (on_le.1 (confirmed (p := outage k) (fun h => absurd h.1 (by omega)) hC)) (show ¬ 0 + 1 ≤ 0 by decide)
    · change (4 * (k + 2 + k : Nat) + 1 : Int) + ((5 : Nat) : Int) * 1 ≤ _
      omega

end Consensus.Layers.Occurring
end
