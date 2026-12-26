module
public import ConsensusLean.Init
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

/-! # The simplest level of Goldilocks

An experiment, not used by any other module. The protocol as a short paper would state it: a fixed
validator set, one vote each, and no clocks, message handlers, block trees held by nodes, or
proposer and committee selection. `B` is the type of blocks and `a ≤ b` means that `b` extends `a`.

The file has two parts. The available chain (`Run`): a slot's votes are counted twice, by the nodes
that confirm and by the voters of the next slot. Finality (`Finality`): what a chain records.

Left out, although today's model has it: outages and recovery, confirmation before the end of a
slot, locks, how long finality takes, and that honest validators never commit the offence.

Idealized: `followProposal` assumes what a real proposer has to achieve, that its proposal extends
everything the voters must follow. `followMajority` is about all honest voters together, so no node
can check it; it follows from the rule for one voter (`followMajority_of_each`). -/

namespace Consensus.Goldilocks.Test.Simplest

variable {V B : Type} [PartialOrder B]

/-! ## The available chain -/

/-- What a node knows about one slot's votes when it counts them: the votes that came in time to
support a block, and all votes that it has heard, which also show who voted twice. -/
structure Count (V B : Type) where
  inTime : Set (V × B)
  all : Set (V × B)

namespace Count

/-- The validators heard from. -/
def voters (c : Count V B) : Set V := {v | ∃ X, (v, X) ∈ c.all}

/-- The validators heard voting for two blocks. -/
def doubled (c : Count V B) : Set V := {v | ∃ X Y, (v, X) ∈ c.all ∧ (v, Y) ∈ c.all ∧ X ≠ Y}

/-- The validators that support `C`: heard voting once, in time, for a block that extends `C`. -/
def supporters (c : Count V B) (C : B) : Set V :=
  {v | v ∉ c.doubled ∧ ∃ X, (v, X) ∈ c.inTime ∧ C ≤ X}

/-- More than half of the validators heard from support `C`. -/
def Majority (c : Count V B) (C : B) : Prop := c.voters.ncard < 2 * (c.supporters C).ncard

end Count

/-- What happens on the available chain. -/
structure Run (V B : Type) where
  /-- The members of the slot's committee that vote and stay honest until the slot is confirmed. -/
  honest : Nat → Set V
  /-- The members of the slot's committee that are faulty by then. -/
  faulty : Nat → Set V
  /-- The vote of an honest member. -/
  vote : Nat → V → B
  /-- The count of slot `s` by an honest voter of slot `s + 1`. -/
  atVote : Nat → V → Count V B
  /-- The counts of slot `s` by the nodes that confirm. -/
  atConfirm : Nat → Set (Count V B)
  /-- The proposal of the slot, if its proposer is honest and online. -/
  proposal : Nat → Option B

namespace Run

variable (r : Run V B)

/-- **A node confirms `C` in slot `s`** when more than half of the voters it heard support it. -/
def Confirmed (s : Nat) (C : B) : Prop := ∃ c ∈ r.atConfirm s, c.Majority C

/-- Every count of slot `s`. -/
def Counts (s : Nat) (c : Count V B) : Prop :=
  c ∈ r.atConfirm s ∨ ∃ v ∈ r.honest (s + 1), c = r.atVote s v

/-- **The rules of the protocol and the assumptions on the network and on the faults**, for the
slots before `last`. -/
structure Good (last : Nat) : Prop where
  /-- Two blocks below one block are on one chain. -/
  tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a
  /-- Honest members outnumber the faulty ones in every committee. -/
  honestMajority : ∀ s < last, (r.faulty s).ncard < (r.honest s).ncard
  /-- Only committee members are counted. -/
  members : ∀ s < last, ∀ c, r.Counts s c → c.voters ⊆ r.honest s ∪ r.faulty s
  /-- An honest member votes once. -/
  oneVote : ∀ s < last, ∀ c, r.Counts s c → ∀ v ∈ r.honest s, ∀ X, (v, X) ∈ c.all → X = r.vote s v
  /-- An honest vote arrives in time. -/
  arrives : ∀ s < last, ∀ c, r.Counts s c → ∀ v ∈ r.honest s, (v, r.vote s v) ∈ c.inTime
  /-- The voters count between the two cut-offs of the confirming nodes: what those had in time,
  the voters have in time, and what the voters have heard, those have heard. -/
  relayed : ∀ s < last, ∀ c ∈ r.atConfirm s, ∀ v ∈ r.honest (s + 1),
    c.inTime ⊆ (r.atVote s v).inTime ∧ (r.atVote s v).all ⊆ c.all
  /-- A vote that came in time was heard. -/
  heard : ∀ s < last, ∀ c, r.Counts s c → c.inTime ⊆ c.all
  /-- **The voting rule**: a block with a majority at every honest voter of the next slot is
  extended by their votes. -/
  followMajority : ∀ s < last, ∀ C, (∀ v ∈ r.honest (s + 1), (r.atVote s v).Majority C) →
    ∀ v ∈ r.honest (s + 1), C ≤ r.vote (s + 1) v
  /-- **The ideal proposer**: honest votes extend the proposal of an honest proposer. -/
  followProposal : ∀ s < last, ∀ P, r.proposal s = some P → ∀ v ∈ r.honest s, P ≤ r.vote s v

/-- The rule as a node follows it, "extend what has a majority in your own count", gives the voting
rule. A node with locks may break the first and keep the second. -/
theorem followMajority_of_each {last : Nat} (h : ∀ s < last, ∀ v ∈ r.honest (s + 1), ∀ C,
    (r.atVote s v).Majority C → C ≤ r.vote (s + 1) v) :
    ∀ s < last, ∀ C, (∀ v ∈ r.honest (s + 1), (r.atVote s v).Majority C) →
      ∀ v ∈ r.honest (s + 1), C ≤ r.vote (s + 1) v :=
  fun s hs C hC v hv => h s hs v hv C (hC v hv)

/-- Every honest vote of slot `s` extends `C`. -/
def AllVoteFor (s : Nat) (C : B) : Prop := ∀ v ∈ r.honest s, C ≤ r.vote s v

variable {r} [Finite V] {last s : Nat} {C D : B}

/-- A block that all honest votes extend has a majority in every count. -/
theorem Good.majority_of_all (h : r.Good last) (hs : s < last) (hC : r.AllVoteFor s C)
    {c : Count V B} (hc : r.Counts s c) : c.Majority C := by
  have hsub : r.honest s ⊆ c.supporters C := fun v hv =>
    ⟨fun ⟨X, Y, hX, hY, hne⟩ => hne ((h.oneVote s hs c hc v hv X hX).trans
      (h.oneVote s hs c hc v hv Y hY).symm), _, h.arrives s hs c hc v hv, hC v hv⟩
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := Set.ncard_le_ncard (h.members s hs c hc) (Set.toFinite _)
  have h3 := Set.ncard_union_le (r.honest s) (r.faulty s)
  have h4 := h.honestMajority s hs
  unfold Count.Majority
  omega

/-- **Once all honest votes of a slot extend a block, all later ones do.** -/
theorem Good.all_later (h : r.Good last) (hC : r.AllVoteFor s C) {s' : Nat} (hle : s ≤ s')
    (hs' : s' ≤ last) : r.AllVoteFor s' C := by
  induction s', hle using Nat.le_induction with
  | base => exact hC
  | succ k _ ih =>
    exact h.followMajority k hs' C fun v hv =>
      h.majority_of_all hs' (ih (Nat.le_of_succ_le hs')) (Or.inr ⟨v, hv, rfl⟩)

/-- **Safety of confirmations**: every later honest vote extends a confirmed block. -/
theorem Good.confirmed_stays (h : r.Good last) (hs : s < last) (hC : r.Confirmed s C)
    {s' : Nat} (hlt : s < s') (hs' : s' ≤ last) : r.AllVoteFor s' C := by
  obtain ⟨c, hc, hm⟩ := hC
  refine h.all_later (s := s + 1) (h.followMajority s hs C fun v hv => ?_) hlt hs'
  obtain ⟨hin, hall⟩ := h.relayed s hs c hc v hv
  have h1 : (r.atVote s v).voters ⊆ c.voters := fun _ ⟨X, hX⟩ => ⟨X, hall hX⟩
  have h2 : c.supporters C ⊆ (r.atVote s v).supporters C := fun _ ⟨hd, X, hX, hCX⟩ =>
    ⟨fun ⟨Y, Z, hY, hZ, hne⟩ => hd ⟨Y, Z, hall hY, hall hZ, hne⟩, X, hin hX, hCX⟩
  exact (Set.ncard_le_ncard h1 (Set.toFinite _)).trans_lt
    (hm.trans_le (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard h2 (Set.toFinite _))))

/-- Two blocks that all honest votes extend, each in some slot, are on one chain. -/
theorem Good.all_agree (h : r.Good last) {s' : Nat} (hs : s < last) (hs' : s' < last)
    (hC : r.AllVoteFor s C) (hD : r.AllVoteFor s' D) : C ≤ D ∨ D ≤ C := by
  have hm : max s s' < last := max_lt hs hs'
  obtain ⟨v, hv⟩ : (r.honest (max s s')).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt ((Nat.zero_le _).trans_lt (h.honestMajority _ hm)))
  exact h.tree _ _ _ (h.all_later hC (le_max_left _ _) hm.le v hv)
    (h.all_later hD (le_max_right _ _) hm.le v hv)

/-- **Agreement**: any two confirmed blocks are on one chain. -/
theorem Good.confirmed_agree (h : r.Good last) {s' : Nat} (hs : s + 1 < last) (hs' : s' + 1 < last)
    (hC : r.Confirmed s C) (hD : r.Confirmed s' D) : C ≤ D ∨ D ≤ C :=
  h.all_agree hs hs' (h.confirmed_stays (by omega) hC (Nat.lt_succ_self s) hs.le)
    (h.confirmed_stays (by omega) hD (Nat.lt_succ_self s') hs'.le)

/-- **Progress of votes**: from its slot on, all honest votes extend an honest proposal. -/
theorem Good.proposal_stays (h : r.Good last) {P : B} (hP : r.proposal s = some P) (hs : s < last)
    {s' : Nat} (hle : s ≤ s') (hs' : s' ≤ last) : r.AllVoteFor s' P :=
  h.all_later (h.followProposal s hs P hP) hle hs'

/-- **Progress of confirmations**: in a slot with an honest proposer, and in every later one,
    each node that confirms
confirms its proposal. -/
theorem Good.proposal_confirmed (h : r.Good last) {P : B} (hP : r.proposal s = some P) {s' : Nat}
    (hle : s ≤ s') (hs' : s' < last) {c : Count V B} (hc : c ∈ r.atConfirm s') : c.Majority P :=
  h.majority_of_all hs' (h.proposal_stays hP (hle.trans_lt hs') hle hs'.le)
    (Or.inl hc)

end Run

/-! ## Finality -/

/-- What a chain, named by its last block, records about finality. A pair `(j, T)` is a height and
a block. -/
structure Finality (V B : Type) where
  /-- The height that the chain has reached. -/
  height : B → Nat
  /-- The finalized pair of the chain, if it has one. -/
  final : B → Option (Nat × B)
  /-- The votes on the chain to leave height `j` with block `T`. -/
  heightVotes : B → Set (V × Nat × B)
  /-- The votes on the chain to finalize `T` at height `j`. -/
  finalityVotes : B → Set (V × Nat × B)

namespace Finality

variable (f : Finality V B)

/-- Votes for the pair by two thirds of all validators. -/
def TwoThirds (votes : Set (V × Nat × B)) (p : Nat × B) : Prop :=
  2 * Nat.card V ≤ 3 * {v | (v, p) ∈ votes}.ncard

/-- **The rules of finality.** -/
structure Rules : Prop where
  tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a
  /-- A chain leaves a height only with two thirds for one of its blocks. -/
  leave : ∀ b j, 1 ≤ j → j < f.height b → ∃ T ≤ b, TwoThirds (f.heightVotes b) (j, T)
  /-- A chain finalizes one of its blocks at a height that it has left, with two thirds to leave
  that height with the block and then two thirds to finalize it. -/
  finalize : ∀ b j T, f.final b = some (j, T) → 1 ≤ j ∧ j < f.height b ∧ T ≤ b ∧
    TwoThirds (f.heightVotes b) (j, T) ∧ TwoThirds (f.finalityVotes b) (j, T)

/-- **The offence**: a vote to finalize a block at a height, and one to leave that height with
another block. -/
def Offends (v : V) : Prop :=
  ∃ b b' j T T', T ≠ T' ∧ (v, j, T) ∈ f.finalityVotes b ∧ (v, j, T') ∈ f.heightVotes b'

variable {f} [Finite V]

private theorem meet {X Y : Set V} (hX : 2 * Nat.card V ≤ 3 * X.ncard)
    (hY : 2 * Nat.card V ≤ 3 * Y.ncard) : Nat.card V ≤ 3 * (X ∩ Y).ncard := by
  have h1 := Set.ncard_union_add_ncard_inter X Y
  have h2 := Set.ncard_le_card (X ∪ Y)
  omega

/-- **Accountable safety**: if two finalized blocks are not on one chain, a third of the validators
has committed the offence. -/
theorem Rules.accountable (h : f.Rules) {b b' : B} {p p' : Nat × B} (hb : f.final b = some p)
    (hb' : f.final b' = some p') (hne : ¬ (p.2 ≤ p'.2 ∨ p'.2 ≤ p.2)) :
    Nat.card V ≤ 3 * {v | f.Offends v}.ncard := by
  wlog hle : p.1 ≤ p'.1 generalizing b b' p p'
  · exact this hb' hb (fun h => hne h.symm) (Nat.le_of_not_le hle)
  obtain ⟨h1, -, -, -, hq⟩ := h.finalize b p.1 p.2 hb
  obtain ⟨-, hlt, hT', -, -⟩ := h.finalize b' p'.1 p'.2 hb'
  obtain ⟨T, hT, hq'⟩ := h.leave b' p.1 h1 (hle.trans_lt hlt)
  have hd : p.2 ≠ T := fun e => hne (h.tree _ _ _ (e ▸ hT) hT')
  exact (meet hq hq').trans (Nat.mul_le_mul_left 3 (Set.ncard_le_ncard
    (fun v hv => ⟨b, b', p.1, p.2, T, hd, hv.1, hv.2⟩) (Set.toFinite _)))

/-- **Finality follows the available chain**: if honest validators vote to leave a height only with
followed blocks (those that all honest votes of some slot extend), and fewer than two thirds of the
validators are not honest, then every finalized block is followed. -/
theorem Rules.final_followed (h : f.Rules) {honest : Set V} {Followed : B → Prop}
    (hf : 3 * honestᶜ.ncard < 2 * Nat.card V)
    (hv : ∀ b, ∀ v ∈ honest, ∀ j T, (v, j, T) ∈ f.heightVotes b → Followed T)
    {b : B} {p : Nat × B} (hb : f.final b = some p) : Followed p.2 := by
  have hq := (h.finalize b p.1 p.2 hb).2.2.2.1
  by_contra hn
  have hsub : {v | (v, p) ∈ f.heightVotes b} ⊆ honestᶜ := fun v hv' hh => hn (hv b v hh _ _ hv')
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  exact absurd (hq.trans (Nat.mul_le_mul_left 3 this)) (by omega)

end Finality

/-! ## The rules can be met

Three validators, of which one is faulty and silent, and one block per slot. -/

/-- Both honest validators vote for the slot's block, which is the proposal. -/
def example3 : Run (Fin 3) Nat where
  honest _ := {0, 1}
  faulty _ := {2}
  vote s _ := s
  atVote s _ := ⟨{(0, s), (1, s)}, {(0, s), (1, s)}⟩
  atConfirm s := {⟨{(0, s), (1, s)}, {(0, s), (1, s)}⟩}
  proposal s := some s

theorem example3_good (last : Nat) : example3.Good last := by
  have hc : ∀ s c, example3.Counts s c → c = ⟨{(0, s), (1, s)}, {(0, s), (1, s)}⟩ := by
    rintro s c (h | ⟨_, _, h⟩) <;> exact h
  refine ⟨fun a b _ _ _ => le_total a b, fun s _ => ?_, fun s _ c h => ?_, fun s _ c h => ?_,
    fun s _ c h => ?_, fun s _ c h v _ => ?_, fun s _ c h => ?_, fun s _ C h v hv => ?_,
    fun s _ P h v _ => (Option.some.inj h).ge⟩
  · simp [example3]
  · rw [hc s c h]
    rintro v ⟨X, hX⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hX
    simp only [example3, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · rw [hc s c h]
    rintro v - X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hX
    exact hX.elim (·.2) (·.2)
  · rw [hc s c h]
    rintro v hv
    simp only [example3, Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
    rcases hv with rfl | rfl <;> simp
  · obtain rfl := hc s c (Or.inl h)
    exact ⟨fun _ h => h, fun _ h => h⟩
  · rw [hc s c h]
  · by_contra hlt
    have he : ((example3.atVote s v).supporters C) = ∅ := by
      ext w
      simp only [Count.supporters, example3, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, X, hX, hCX⟩
      have : X = s := hX.elim (·.2) (·.2)
      exact hlt (hCX.trans (this ▸ Nat.le_succ s))
    have := h v hv
    simp [Count.Majority, he] at this

end Consensus.Goldilocks.Test.Simplest
end
