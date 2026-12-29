module
public import ConsensusLeanLayers.Slots.TodayRunSeen
public import ConsensusLeanLayers.Slots.TodayRunView
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.MergedOpponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.Claims
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.StatementsBundle
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Groups
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Trace
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Cuts
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Groups
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # What a node reads, in the engine and here

With `SameKnown` and `SameTimes`, a node here reads what today's node reads:

* `view_voting`: when it votes in slot `s + 1`, `State.view s` is the merged view of slot `s + 1`,
  and `domain_iff`: `State.domain s` has the blocks of the voter block tree, at or above the root.
* `view_proposal`: when it proposes in slot `s + 1`, it uses the votes that the payload gets.
* `view_count`: when it counts slot `s`, it uses the votes of `getConfirmation`.
* `joined_iff`: it takes part at the same times.

This needs that today's node holds only what came before the end of the step (`Holds`). It does at
each cut at which it reads: `holds_received` and `holds_voting` when it looks for a vote and casts
it, `holds_proposal` when it proposes, and `holds_tick` at a tick, so also when it counts.

`Holds` also says that each block came after its slot had started. So a vote for a block of a later
slot than its own supports nothing here too: the block does not come in time. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Goldilocks.AC

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-- **What today's node holds within step `T`**, if it acts then: its votes and blocks came before
the time of step `T`, each block after its slot started. Its blocks form a tree, and what they
declare has the right form. -/
structure Holds (S : Setup) (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (n : NodeState (goldilocksNode (params (E := E) S hn))) (T : Nat) : Prop where
  pools : ∃ t < time E T, Pools n.ac t
  stamps : ∀ A ∈ n.fg.toFrame.tree, n.ac.blockStamp A.root < ETime.of (time E T) ∧
    (A.slot = 0 ∨ ETime.of (time E (4 * A.slot)) ≤ n.ac.blockStamp A.root)
  frame : FrameOK n.fg.toFrame
  tree : Coherent n.fg.tree
  below : ∀ B ∈ n.fg.tree, ∀ a : Name S rho hn, Below S rho hn a ⟨B.root⟩ ↔
    ∃ A ∈ n.fg.tree, A.root = a.root ∧ n.fg.Anc A B
  held : n.fg.tree ⊆ held S rho hn
  declared : ∀ A ∈ n.fg.toFrame.tree, (∀ x ∈ declaredHeadVotes A, x.slot + 1 = A.slot) ∧
    ∀ x ∈ declaredSupportVotes A, x ∈ declaredHeadVotes A

/-- Only votes and times of blocks matter of the chain part. -/
theorem Holds.withAc {n : NodeState (goldilocksNode (params (E := E) S hn))} {T : Nat}
    (h : Holds S rho hn n T) {A : ACState (params (E := E) S hn).n}
    (e1 : A.entries = n.ac.entries) (e2 : A.blockStamp = n.ac.blockStamp) :
    Holds S rho hn { n with ac := A } T := by
  obtain ⟨⟨t, ht, hp⟩, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨⟨t, ht, ?_⟩, fun B hB => ?_, h3, h4, h5, h6, h7⟩
  · unfold Pools ACState.pool at hp ⊢
    dsimp only
    rw [e1]
    exact hp
  · dsimp only
    rw [e2]
    exact h2 B hB

/-! ## Reading -/

section Reads

private theorem lookup_lt {α : Type} [DecidableEq α] (v : α) (cut : Time) (l : List (α × Time))
    (h : (l.map Prod.fst).Nodup) :
    (l.lookup v).elim ⊤ ETime.of < ETime.of cut ↔ ∃ t', (v, t') ∈ l ∧ t' < cut := by
  induction l with
  | nil =>
    exact ⟨fun h => absurd h (not_lt_of_ge le_top), fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  | cons p l ih =>
    obtain ⟨u, t⟩ := p
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.lookup_cons]
    by_cases hv : v = u
    · subst hv
      rw [beq_self_eq_true]
      refine etime_lt.trans ⟨fun ht => ⟨t, .head _, ht⟩, ?_⟩
      rintro ⟨t', ht', hlt⟩
      rcases List.mem_cons.1 ht' with e | ht'
      · exact (Prod.mk.inj e).2 ▸ hlt
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) ht') h.1
    · rw [beq_false_of_ne hv]
      refine (ih h.2).trans ⟨fun ⟨t', h1, h2⟩ => ⟨t', .tail _ h1, h2⟩, ?_⟩
      rintro ⟨t', ht', hlt⟩
      rcases List.mem_cons.1 ht' with e | ht'
      · exact absurd (Prod.mk.inj e).1 hv
      · exact ⟨t', ht', hlt⟩

variable [Ordered S rho hn] {c W η : Time}
  {n : NodeState (goldilocksNode (params (E := E) S hn))}
  {m : TodayCalls.State (protocol S rho hn c W η on)} {T s : Nat}

omit [DecidableEq V] [Ordered S rho hn] in
theorem ts_eq (s : Nat) (d : Nat) :
    (params (E := E) S hn).ts s + d * E.ΔAC = time E (4 * s + d) := by
  change 4 * E.ΔAC * ((s : Nat) : Int) + _ = _
  unfold time
  push_cast
  ring

/-- The blocks at or above the root are those of today's frame. -/
private theorem above_iff (hh : Holds S rho hn n T) (hk : SameKnown n m.known)
    (a : Name S rho hn) : (a ∈ m.known.chains ∧ m.known.root ≤ a) ↔
      ∃ A ∈ n.fg.toFrame.tree, A.root = a.root := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨A, hA, e⟩ := (hk.chains a).1 h1
    obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext e
    obtain ⟨F, hF, eF, hFA⟩ := (hh.below A hA _).1 (hk.root ▸ h2)
    obtain rfl : F = n.fg.F := hh.tree.1 hF hh.frame.rooted.1.1 eF
    exact ⟨A, ⟨hA, hFA⟩, rfl⟩
  · rintro ⟨A, ⟨hA, hFA⟩, e⟩
    obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext e
    exact ⟨(hk.chains _).2 ⟨A, hA, rfl⟩,
      hk.root ▸ (hh.below A hA _).2 ⟨_, hh.frame.rooted.1.1, rfl, hFA⟩⟩

omit [Ordered S rho hn] in
/-- A block that came before the end of slot `s` is of this slot at the latest. -/
private theorem slot_le_of_stamp (hh : Holds S rho hn n T) {A : Blk (params (E := E) S hn)}
    (hA : A ∈ n.fg.toFrame.tree) {D : Nat} (hD : D ≤ 4 * s + 4)
    (hs : n.ac.blockStamp A.root < ETime.of (time E D)) : A.slot ≤ s := by
  rcases (hh.stamps A hA).2 with h | h
  · omega
  · have := time_lt (etime_lt.1 (h.trans_lt hs))
    omega

/-- The votes of a slot that came before the end of step `D`. -/
private theorem votes_iff (hh : Holds S rho hn n T) (hm : SameTimes c W η n m) (D : Nat) (x : V)
    (X : Name S rho hn) : (x, X) ∈ Layers.Node.by' (m.votes s) D ↔
      (⟨rho.ownKey x, s, X.root⟩ : Vote (Fintype.card V)) ∈ n.ac.pool s ∧
        n.ac.voteStamp ⟨rho.ownKey x, s, X.root⟩ < ETime.of (time E D) := by
  obtain ⟨t, -, hp⟩ := hh.pools
  have e : n.ac.voteStamp ⟨rho.ownKey x, s, X.root⟩ < ETime.of (time E D) ↔ _ :=
    lookup_lt _ _ (n.ac.entries s) (hp.2 s)
  rw [e]
  constructor
  · rintro ⟨T', hle, hT'⟩
    obtain ⟨t', ht', h1, h2⟩ := (hm.votes s x X T').1 hT'
    exact ⟨List.mem_map_of_mem (f := Prod.fst) ht', t', ht', h2.trans_le (time_le hle)⟩
  · rintro ⟨-, t', ht', hlt⟩
    obtain ⟨T', hT'⟩ := exists_within (E := E) (hp.1 s _ ht').2.1
    exact ⟨T', hT'.le_iff.2 hlt, (hm.votes s x X T').2 ⟨t', ht', hT'⟩⟩

/-- All votes of a slot up to now. -/
private theorem pool_iff (hh : Holds S rho hn n T) (hm : SameTimes c W η n m) (x : V)
    (X : Name S rho hn) : (x, X) ∈ Layers.Node.by' (m.votes s) T ↔
      (⟨rho.ownKey x, s, X.root⟩ : Vote (Fintype.card V)) ∈ n.ac.pool s := by
  refine (votes_iff hh hm T x X).trans (and_iff_left_of_imp fun h => ?_)
  obtain ⟨t, ht, hp⟩ := hh.pools
  obtain ⟨⟨v, t'⟩, hv, rfl⟩ := List.mem_map.1 h
  exact (lookup_lt _ _ (n.ac.entries s) (hp.2 s)).2 ⟨t', hv, (hp.1 s _ hv).2.2.trans_lt ht⟩

omit [Ordered S rho hn] in
private theorem pool_slot (hh : Holds S rho hn n T) {y : Vote (Fintype.card V)}
    (hy : y ∈ n.ac.pool s) : y.slot = s := by
  obtain ⟨t, -, hp⟩ := hh.pools
  obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hy
  exact (hp.1 s p hp').1

omit [DecidableEq V] [Ordered S rho hn] in
private theorem mem_votes {A : ACState (params (E := E) S hn).n}
    {Φ : (goldilocksNode (params (E := E) S hn)).Frm} {cut : ETime} (y : Vote (Fintype.card V)) :
    y ∈ (voteView A Φ (s : Int) cut).votes ↔ y ∈ A.pool s ∧ A.voteStamp y < cut := by
  change y ∈ (voteViewList A Φ (s : Int) cut).1 ↔ _
  exact mem_voteViewList_fst

omit [DecidableEq V] [Ordered S rho hn] in
private theorem mem_support {A : ACState (params (E := E) S hn).n}
    {Φ : (goldilocksNode (params (E := E) S hn)).Frm} {cut : ETime} (y : Vote (Fintype.card V)) :
    y ∈ (voteView A Φ (s : Int) cut).support ↔
      (y ∈ A.pool s ∧ A.voteStamp y < cut) ∧ resolutionTime A Φ y < cut := by
  change y ∈ (voteViewList A Φ (s : Int) cut).2 ↔ _
  exact mem_voteViewList_snd

/-- **What a node had after `d` delays** of slot `s`, for a cutoff that says the same of its votes
and blocks. -/
private theorem had_iff (hh : Holds S rho hn n T) (hk : SameKnown n m.known)
    (hm : SameTimes c W η n m) {d t : Nat} (hd : d ≤ 4) (hj : m.since < 4 * s + d) {cut : ETime}
    (hv : ∀ v ∈ n.ac.pool s, n.ac.voteStamp v < cut ↔
      n.ac.voteStamp v < ETime.of (time E (4 * s + d)))
    (hb : ∀ A ∈ n.fg.toFrame.tree, n.ac.blockStamp A.root < cut ↔
      n.ac.blockStamp A.root < ETime.of (time E (4 * s + d))) :
    SameView s (m.had s d t) (voteView n.ac n.fg.toFrame (s : Int) cut) := by
  have hall : ∀ x X, (x, X) ∈ (m.had s d t).all ↔
      (⟨rho.ownKey x, s, X.root⟩ : Vote (Fintype.card V)) ∈
        (voteView n.ac n.fg.toFrame (s : Int) cut).votes := fun x X =>
    (votes_iff hh hm _ x X).trans
      ((and_congr_right fun h => (hv _ h).symm).trans (mem_votes _).symm)
  refine ⟨hall, fun x X => ?_, fun y hy => pool_slot hh ((mem_votes y).1 hy).1,
    fun y hy => pool_slot hh ((mem_support y).1 hy).1.1⟩
  refine Iff.trans ?_ (mem_support _).symm
  rw [resolutionTime_lt_iff hh.frame]
  change (x, X) ∈ (m.had s d t).all ∧ (X ∈ m.known.chains ∧ m.came X ≤ 4 * s + d) ∧
    m.known.root ≤ X ↔ _
  rw [hall]
  refine ⟨fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ?_, fun ⟨h1, ⟨A, hA, e, _⟩, _, h2⟩ => ?_⟩
  · obtain ⟨A, hA, e⟩ := (above_iff hh hk X).1 ⟨h2, h4⟩
    have h5 := (hm.came X h2 h4 _ hj).1 h3
    have h1 := (mem_votes _).1 h1
    rw [← e] at h5
    exact ⟨h1, ⟨A, hA, e, slot_le_of_stamp (s := s) hh hA (by omega) h5⟩, h1.2,
      (congrArg n.ac.blockStamp e) ▸ (hb A hA).2 h5⟩
  · obtain ⟨h3, h4⟩ := (above_iff hh hk X).2 ⟨A, hA, e⟩
    refine ⟨(mem_votes _).2 h1, ⟨h3, (hm.came X h3 h4 _ hj).2 ?_⟩, h4⟩
    have e : A.root = X.root := e
    rw [← e]
    exact (hb A hA).1 (by rw [e]; exact h2)

/-- **What a node has when it proposes.** -/
theorem view_proposal (hh : Holds S rho hn n (4 * s + 4)) (hk : SameKnown n m.known)
    (hm : SameTimes c W η n m) (hj : m.since ≤ 4 * s) {t : Nat} :
    SameView s (m.had s 4 t) (View.ofLists (voteViewList n.ac n.fg.toFrame (s : Int) ⊤)) := by
  refine had_iff hh hk hm le_rfl (by omega) (fun v hv => ?_) fun A hA => ?_
  · obtain ⟨t', ht', hp⟩ := hh.pools
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hv
    have := (lookup_lt p.1 _ (n.ac.entries p.1.slot) (hp.2 _)).2
      ⟨p.2, (hp.1 s p hp').1.symm ▸ hp', (hp.1 s p hp').2.2.trans_lt ht'⟩
    exact iff_of_true (this.trans_le le_top) this
  · have := (hh.stamps A hA).1
    exact iff_of_true (this.trans_le le_top) this

/-- **Who backs a block now**, `d` delays into slot `s`: the voters that today's node counts when it
looks for a block to confirm early. -/
theorem backers_iff {d t : Nat} (hh : Holds S rho hn n (4 * s + d)) (hk : SameKnown n m.known)
    (hm : SameTimes c W η n m) (hj : m.since < 4 * s + d)
    (hle : ∀ A ∈ n.fg.toFrame.tree, ∀ B ∈ n.fg.toFrame.tree,
      (⟨A.root⟩ : Name S rho hn) ≤ ⟨B.root⟩ ↔ n.fg.toFrame.Anc A B)
    {B : Blk (params (E := E) S hn)} (hB : B ∈ n.fg.toFrame.tree) (x : V) :
    x ∈ Chain.backers (m.had s d t) (⟨B.root⟩ : Name S rho hn) ↔
      rho.ownKey x ∈ optimisticVoters (params (E := E) S hn) n.ac n.fg.toFrame s B := by
  constructor
  · rintro ⟨X, ⟨h1, ⟨h2, -⟩, h3⟩, hBX⟩
    obtain ⟨R, hR, e⟩ := (above_iff hh hk X).1 ⟨h2, h3⟩
    obtain rfl : (⟨R.root⟩ : Name S rho hn) = X := Name.ext e
    exact ⟨_, (pool_iff hh hm x _).1 h1, rfl, R, hR, rfl, (hle B hB R hR).1 hBX⟩
  · rintro ⟨v, hv, e, R, hR, e', hBR⟩
    obtain ⟨h2, h3⟩ := (above_iff hh hk ⟨R.root⟩).2 ⟨R, hR, rfl⟩
    refine ⟨⟨R.root⟩, ⟨(pool_iff hh hm x _).2 ?_, ⟨h2, ?_⟩, h3⟩, (hle B hB R hR).2 hBR⟩
    · have : (⟨rho.ownKey x, s, R.root⟩ : Vote (Fintype.card V)) = v := by
        rw [← e, e', ← pool_slot hh hv]
      exact this ▸ hv
    · exact (hm.came _ h2 h3 _ hj).2 (hh.stamps R hR).1

/-- The votes that a node has are in the pool of today's node. -/
theorem members_had {d t : Nat} (hh : Holds S rho hn n T) (hm : SameTimes c W η n m) {x : V}
    {X : Name S rho hn} (h : (x, X) ∈ (m.had s d t).resolved) :
    (⟨rho.ownKey x, s, X.root⟩ : Vote (Fintype.card V)) ∈ n.ac.pool s :=
  ((votes_iff hh hm _ x X).1 h.1).1

/-- **What a node has when it counts**: the votes that `getConfirmation` reads. -/
theorem view_count (hh : Holds S rho hn n (4 * s + 6)) (hk : SameKnown n m.known)
    (hm : SameTimes c W η n m) (hj : m.since ≤ 4 * s) {t t' : Nat} :
    SameView s ⟨Layers.Node.by' (m.votes s) (4 * s + 6), (m.had s 2 t).resolved, t'⟩
      ⟨{v | v ∈ n.ac.pool s}, {v | v ∈ n.ac.pool s ∧ resolutionTime n.ac n.fg.toFrame v <
        ETime.of ((params (E := E) S hn).ts s + 2 * (params (E := E) S hn).Δ)}⟩ := by
  have e : (params (E := E) S hn).ts s + 2 * (params (E := E) S hn).Δ = time E (4 * s + 2) :=
    ts_eq s 2
  rw [e]
  have h := had_iff (s := s) hh hk hm (d := 2) (t := t) (by omega) (by omega) (fun _ _ => Iff.rfl)
    fun _ _ => Iff.rfl
  refine ⟨pool_iff hh hm, fun x X => (h.resolved x X).trans ((mem_support _).trans ?_),
    fun y hy => pool_slot hh hy, fun y hy => pool_slot hh hy.1⟩
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (resolutionTime_elim h.2).2.2.1⟩, h.2⟩⟩

/-! ## Proposals -/

omit [Ordered S rho hn] in
/-- A block of the run as a proposal. -/
private theorem proposal_eq (hh : Holds S rho hn n T) {A : Blk (params (E := E) S hn)}
    (hc : Coherent (held S rho hn)) (hA : A ∈ n.fg.tree) :
    (text S rho hn).slot ⟨A.root⟩ = A.slot ∧ (proposal S rho hn ⟨A.root⟩).block = ⟨A.root⟩ ∧
      (proposal S rho hn ⟨A.root⟩).votes.all = ballotOf S rho hn '' {x | x ∈ declaredHeadVotes A} ∧
      (proposal S rho hn ⟨A.root⟩).votes.resolved = ballotOf S rho hn ''
        {x | x ∈ declaredSupportVotes A ∧ ∃ b B, Is S rho hn b B ∧ B.root = x.head ∧
          B.slot < A.slot} := by
  have hex : ∃ A', Is S rho hn ⟨A.root⟩ A' := ⟨A, hh.held hA, rfl⟩
  have e : hex.choose = A := hc.1 hex.choose_spec.1 (hh.held hA) hex.choose_spec.2
  have h1 : (text S rho hn).slot ⟨A.root⟩ = hex.choose.slot := dite_eq_left hex
  have h2 : proposal S rho hn ⟨A.root⟩ = _ := dite_eq_left hex
  rw [h1, h2]
  dsimp only
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The proposals of a slot are the blocks of the frame of this slot. -/
private theorem mem_offers (hh : Holds S rho hn n T) (hk : SameKnown n m.known)
    (hc : Coherent (held S rho hn)) (Q : Chain.Proposal V (Name S rho hn)) :
    Q ∈ m.offers s ↔ ∃ B ∈ n.fg.toFrame.tree, B.slot = s ∧ Q = proposal S rho hn ⟨B.root⟩ := by
  constructor
  · rintro ⟨b, ⟨h1, h2, h3⟩, rfl⟩
    obtain ⟨B, hB, e⟩ := (above_iff hh hk b).1 ⟨h1, h2⟩
    obtain rfl : (⟨B.root⟩ : Name S rho hn) = b := Name.ext e
    exact ⟨B, hB, (proposal_eq hh hc hB.1).1.symm.trans h3, rfl⟩
  · rintro ⟨B, hB, hs, rfl⟩
    obtain ⟨h1, h2⟩ := (above_iff hh hk ⟨B.root⟩).2 ⟨B, hB, rfl⟩
    exact ⟨⟨B.root⟩, ⟨h1, h2, (proposal_eq hh hc hB.1).1.trans hs⟩, rfl⟩

/-- **The only proposal** is the same for both. -/
private theorem offers_iff (hh : Holds S rho hn n T) (hk : SameKnown n m.known)
    (hc : Coherent (held S rho hn)) (Q : Chain.Proposal V (Name S rho hn)) :
    m.offers s = {Q} ↔ ∃ B, OnlyProposal n.fg.toFrame s B ∧ Q = proposal S rho hn ⟨B.root⟩ := by
  have hmem := mem_offers (s := s) hh hk hc
  constructor
  · intro h
    obtain ⟨B, hB, hs, e⟩ := (hmem Q).1 (h ▸ rfl)
    refine ⟨B, ⟨hB, hs, fun C hC hCs => ?_⟩, e⟩
    have h1 : proposal S rho hn ⟨C.root⟩ = Q :=
      (h ▸ (hmem _).2 ⟨C, hC, hCs, rfl⟩ : _ ∈ ({Q} : Set _))
    have h2 := congrArg Chain.Proposal.block (h1.trans e)
    rw [(proposal_eq hh hc hC.1).2.1, (proposal_eq hh hc hB.1).2.1] at h2
    exact hh.tree.1 hC.1 hB.1 (congrArg Name.root h2)
  · rintro ⟨B, ⟨hB, hs, ho⟩, rfl⟩
    refine Set.eq_singleton_iff_unique_mem.2 ⟨(hmem _).2 ⟨B, hB, hs, rfl⟩, fun Q hQ => ?_⟩
    obtain ⟨C, hC, hCs, rfl⟩ := (hmem Q).1 hQ
    rw [ho C hC hCs]

omit [Ordered S rho hn] in
/-- A vote of slot `s` in the words of the chain. -/
theorem mem_ballot {D : Set (Vote (Fintype.card V))} (hD : ∀ y ∈ D, y.slot = s) (x : V)
    (X : Name S rho hn) : (x, X) ∈ ballotOf S rho hn '' D ↔
      (⟨rho.ownKey x, s, X.root⟩ : Vote (Fintype.card V)) ∈ D := by
  constructor
  · rintro ⟨y, hy, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have h : (⟨rho.ownKey (rho.key y.val), s, y.head⟩ : Vote (Fintype.card V)) = y := by
      rw [show rho.ownKey (rho.key y.val) = y.val from rho.key.symm_apply_apply _, ← hD y hy]
    change (⟨rho.ownKey (rho.key y.val), s, y.head⟩ : Vote (Fintype.card V)) ∈ D
    rw [h]
    exact hy
  · intro h
    exact ⟨_, h, Prod.ext (rho.key.apply_symm_apply x) rfl⟩

omit [DecidableEq V] in
private theorem freeze_eq (s : Nat) :
    freeze (params (E := E) S hn) (s + 1) = time E (4 * s + 3) := by
  unfold freeze
  rw [show (((s + 1 : Nat) : Int) - 1) = (s : Nat) by push_cast; ring]
  exact ts_eq s 3

omit [DecidableEq V] [Ordered S rho hn] in
private theorem poolAt_eq (A : ACState (params (E := E) S hn).n) (s : Nat) :
    A.poolAt (s : Int) = A.pool s := by
  unfold ACState.poolAt
  rw [ite_eq_right (by omega), Int.toNat_natCast]

/-- A declared vote counts for both, if the node has it or two others of its sender. -/
private theorem counts_iff (hh : Holds S rho hn n T) (hm : SameTimes c W η n m) (x : V)
    (X : Name S rho hn) : ((x, X) ∈ Layers.Node.by' (m.votes s) T ∨
        x ∈ Chain.votedTwice (Layers.Node.by' (m.votes s) T)) ↔
      ShouldCountDeclaredVote (params (E := E) S hn) n.ac ⟨rho.ownKey x, s, X.root⟩ := by
  have hp := fun X => pool_iff (s := s) hh hm x X
  unfold ShouldCountDeclaredVote
  dsimp only
  rw [poolAt_eq, hp]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨Y, Z, hY, hZ, hne⟩
    exact ⟨_, (hp Y).1 hY, _, (hp Z).1 hZ,
      fun e => hne (Name.ext (congrArg Vote.head e)), rfl, rfl⟩
  · rintro ⟨y, hy, z, hz, hne, ey, ez⟩
    have h : ∀ y ∈ n.ac.pool s, y.val = rho.ownKey x → y = ⟨rho.ownKey x, s, y.head⟩ :=
      fun y hy e => by rw [← e, ← pool_slot hh hy]
    refine ⟨⟨y.head⟩, ⟨z.head⟩, (hp _).2 (h y hy ey ▸ hy), (hp _).2 (h z hz ez ▸ hz),
      fun e => hne ?_⟩
    rw [h y hy ey, h z hz ez, show y.head = z.head from congrArg Name.root e]

/-- **What a node reads when it votes** in slot `s + 1`: the merged view of today's node. -/
theorem view_voting (hc : Faithful S rho on) (hh : Holds S rho hn n (4 * s + 5))
    (hk : SameKnown n m.known) (hm : SameTimes c W η n m) (hj : m.since ≤ 4 * s) :
    SameView s (m.view s) (mergedVoteView (params (E := E) S hn) n.ac n.fg.toFrame (s + 1)) := by
  have hco := coherent (hn := hn) hc
  have hb := had_iff (s := s) hh hk hm (d := 3) (t := 4 * s + 5) (by omega) (by omega)
    (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  have hcnt := counts_iff (s := s) hh hm
  have hoff := offers_iff (s := s + 1) hh hk hco
  have hdecl : ∀ B ∈ n.fg.toFrame.tree, B.slot = s + 1 → ∀ y ∈ declaredHeadVotes B, y.slot = s :=
    fun B hB hs y hy => by have := (hh.declared B hB).1 y hy; omega
  have hsup : ∀ B ∈ n.fg.toFrame.tree, ∀ y ∈ declaredSupportVotes B, y ∈ declaredHeadVotes B :=
    fun B hB y hy => (hh.declared B hB).2 y hy
  have hall : ∀ B, OnlyProposal n.fg.toFrame (s + 1) B → ∀ x X,
      (x, X) ∈ (proposal S rho hn ⟨B.root⟩).votes.all ↔
        (⟨rho.ownKey x, s, X.root⟩ : Vote (Fintype.card V)) ∈ declaredHeadVotes B := by
    intro B hB x X
    rw [(proposal_eq hh hco hB.1.1).2.2.1]
    exact mem_ballot (D := {y | y ∈ declaredHeadVotes B}) (hdecl B hB.1 hB.2.1) x X
  have hallS : ∀ B, OnlyProposal n.fg.toFrame (s + 1) B → ∀ x X,
      (x, X) ∈ (proposal S rho hn ⟨B.root⟩).votes.resolved ↔
        (⟨rho.ownKey x, s, X.root⟩ : Vote (Fintype.card V)) ∈ declaredSupportVotes B ∧
          ∃ b H, Is S rho hn b H ∧ H.root = X.root ∧ H.slot < B.slot := by
    intro B hB x X
    rw [(proposal_eq hh hco hB.1.1).2.2.2]
    exact mem_ballot (D := {y | y ∈ declaredSupportVotes B ∧ ∃ b H, Is S rho hn b H ∧
      H.root = y.head ∧ H.slot < B.slot})
      (fun y hy => hdecl B hB.1 hB.2.1 y (hsup B hB.1 y hy.1)) x X
  -- the votes of the proposal that count
  have htaken : ∀ x X, (∃ Q, m.offers (s + 1) = {Q} ∧ (x, X) ∈ Q.votes.all ∧
      ((x, X) ∈ Layers.Node.by' (m.votes s) (4 * s + 5) ∨
        x ∈ Chain.votedTwice (Layers.Node.by' (m.votes s) (4 * s + 5)))) ↔
      ∃ B, OnlyProposal n.fg.toFrame (s + 1) B ∧
        (⟨rho.ownKey x, s, X.root⟩ : Vote (Fintype.card V)) ∈ declaredHeadVotes B ∧
        ShouldCountDeclaredVote (params (E := E) S hn) n.ac ⟨rho.ownKey x, s, X.root⟩ := by
    intro x X
    constructor
    · rintro ⟨Q, hQ, h1, h2⟩
      obtain ⟨B, hB, rfl⟩ := (hoff Q).1 hQ
      exact ⟨B, hB, (hall B hB x X).1 h1, (hcnt x X).1 h2⟩
    · rintro ⟨B, hB, h1, h2⟩
      exact ⟨_, (hoff _).2 ⟨B, hB, rfl⟩, (hall B hB x X).2 h1, (hcnt x X).2 h2⟩
  -- those of them that support a block
  have hres : ∀ x X, ((∃ Q, m.offers (s + 1) = {Q} ∧ (x, X) ∈ Q.votes.all ∧
      ((x, X) ∈ Layers.Node.by' (m.votes s) (4 * s + 5) ∨
        x ∈ Chain.votedTwice (Layers.Node.by' (m.votes s) (4 * s + 5)))) ∧
      ∃ Q, m.offers (s + 1) = {Q} ∧ (x, X) ∈ Q.votes.resolved ∧ X ∈ m.known.chains ∧
        m.known.root ≤ X) ↔
      ∃ B, OnlyProposal n.fg.toFrame (s + 1) B ∧
        (⟨rho.ownKey x, s, X.root⟩ : Vote (Fintype.card V)) ∈ declaredSupportVotes B ∧
        ((⟨rho.ownKey x, s, X.root⟩ : Vote (Fintype.card V)) ∈ declaredHeadVotes B ∧
          ShouldCountDeclaredVote (params (E := E) S hn) n.ac ⟨rho.ownKey x, s, X.root⟩) ∧
        ∃ H ∈ n.fg.toFrame.tree, H.root = X.root ∧ H.slot + 1 ≤ s + 1 := by
    intro x X
    rw [htaken]
    constructor
    · rintro ⟨⟨B, hB, h1, h2⟩, Q, hQ, h3, h4⟩
      obtain ⟨B', hB', rfl⟩ := (hoff Q).1 hQ
      obtain rfl := hB'.2.2 B hB.1 hB.2.1
      obtain ⟨h3, b, H, hH, eH, hs⟩ := (hallS B hB x X).1 h3
      obtain ⟨H', hH', e'⟩ := (above_iff hh hk X).1 h4
      obtain rfl := hco.1 hH.1 (hh.held hH'.1) (eH.trans e'.symm)
      exact ⟨B, hB, h3, ⟨h1, h2⟩, H, hH', e', hB.2.1 ▸ hs⟩
    · rintro ⟨B, hB, h1, ⟨h2, h3⟩, H, hH, eH, hs⟩
      exact ⟨⟨B, hB, h2, h3⟩, _, (hoff _).2 ⟨B, hB, rfl⟩, (hallS B hB x X).2
        ⟨h1, X, H, ⟨hh.held hH.1, eH⟩, eH, by rw [hB.2.1]; exact hs⟩,
        (above_iff hh hk X).2 ⟨H, hH, eH⟩⟩
  have e : mergedVoteView (params (E := E) S hn) n.ac n.fg.toFrame (s + 1) =
      let base := voteView n.ac n.fg.toFrame (s : Int) (ETime.of (time E (4 * s + 3)))
      { votes := base.votes ∪ {v | ∃ B, OnlyProposal n.fg.toFrame (s + 1) B ∧
          v ∈ declaredHeadVotes B ∧ ShouldCountDeclaredVote (params (E := E) S hn) n.ac v}
        support := base.support ∪ {v | ∃ B, OnlyProposal n.fg.toFrame (s + 1) B ∧
          v ∈ declaredSupportVotes B ∧ (v ∈ declaredHeadVotes B ∧
            ShouldCountDeclaredVote (params (E := E) S hn) n.ac v) ∧
          ∃ H ∈ n.fg.toFrame.tree, H.root = v.head ∧ H.slot + 1 ≤ s + 1} } := by
    unfold mergedVoteView
    rw [freeze_eq, show (((s + 1 : Nat) : Int) - 1) = (s : Nat) by push_cast; ring]
    rfl
  rw [e]
  refine ⟨fun x X => or_congr (hb.all x X) (htaken x X),
    fun x X => or_congr (hb.resolved x X) (hres x X), ?_, ?_⟩
  · rintro y (hy | ⟨B, hB, hy, -⟩)
    exacts [hb.slot.1 y hy, hdecl B hB.1 hB.2.1 y hy]
  · rintro y (hy | ⟨B, hB, -, ⟨hy, -⟩, -⟩)
    exacts [hb.slot.2 y hy, hdecl B hB.1 hB.2.1 y hy]

/-- **The blocks among which a node looks when it votes** in slot `s + 1`, at or above its root. -/
theorem domain_iff (hc : Faithful S rho on) (hh : Holds S rho hn n T) (hk : SameKnown n m.known)
    (hm : SameTimes c W η n m) (hj : m.since ≤ 4 * s) {a : Name S rho hn}
    (ha : m.known.root ≤ a) : a ∈ m.domain s ↔
      ∃ A ∈ voterBlockTree (params (E := E) S hn) n.ac n.fg.toFrame (s + 1), A.root = a.root := by
  have hco := coherent (hn := hn) hc
  unfold voterBlockTree
  rw [freeze_eq]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨A, hA, e⟩ := (above_iff hh hk a).1 ⟨h1, ha⟩
    refine ⟨A, ⟨hA, ?_⟩, e⟩
    rcases h2 with h2 | ⟨Q, hQ, h2⟩
    · left
      rw [e]
      exact (hm.came a h1 ha _ (by omega)).1 h2
    · right
      obtain ⟨P, hP, hs, rfl⟩ := (mem_offers hh hk hco Q).1 hQ
      rw [(proposal_eq hh hco hP.1).2.1] at h2
      obtain ⟨A', hA', e', hAP⟩ := (hh.below P hP.1 a).1 h2
      obtain rfl := hh.tree.1 hA' hA.1 (e'.trans e.symm)
      exact ⟨P, hP, hs, Anc.restrict hA.2 hAP⟩
  · rintro ⟨A, ⟨hA, h2⟩, e⟩
    obtain ⟨h1, -⟩ := (above_iff hh hk a).2 ⟨A, hA, e⟩
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | ⟨P, hP, hs, hAP⟩
    · left
      rw [e] at h2
      exact (hm.came a h1 ha _ (by omega)).2 h2
    · right
      refine ⟨_, (mem_offers hh hk hco _).2 ⟨P, hP, hs, rfl⟩, ?_⟩
      rw [(proposal_eq hh hco hP.1).2.1]
      exact (hh.below P hP.1 a).2 ⟨A, hA.1, e, hAP.mono fun _ h => h.1⟩

end Reads

/-! ## The cuts at which a node reads -/

/-- The first cut of a tick is the tick of the chain part, and no other is. -/
private theorem tick_index {P : Goldilocks.Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {y : Fin P.n} {st : NodeState A} {t : Time}
    {x : Nat} {f : Bool} {i : Nat} {ℓ : ACLabel A}
    (hi : (Goldilocks.Node.onTick proposer dg y st t x f).2[i]? = some (Cut.ac ℓ))
    (ht : ℓ.call = .tick) : i = 0 := by
  obtain ⟨ℓt, pc, uc, -, hcs, hpc, huc⟩ := Compose.tick_order proposer dg y st t x f
  have huc' : ∀ ℓ', Cut.ac ℓ' ∈ uc → ℓ'.call = .toFG := by
    cases f <;> simp only [Bool.false_eq_true, ↓reduceIte] at huc
    · simp [huc]
    · obtain ⟨ℓu, hlu, rfl | ⟨C, rfl⟩ | ⟨C, a, rfl⟩⟩ := huc <;> simp [hlu]
  have hpc' : ∀ ℓ', Cut.ac ℓ' ∈ pc → ℓ'.call ≠ .tick := by
    rcases hpc with ⟨-, rfl⟩ | ⟨-, ℓp, hlp, rfl | ⟨B, -, -, rfl | ⟨ℓb, hlb, rfl⟩⟩⟩ <;> simp_all
  rcases i with _ | i
  · rfl
  rw [hcs, List.getElem?_cons_succ] at hi
  rcases List.mem_append.1 (List.mem_of_getElem? hi) with hm | hm
  · exact absurd ht (hpc' ℓ hm)
  · exact absurd (ht.symm.trans (huc' ℓ hm)) nofun

section Ticks

variable {P : Goldilocks.Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
  {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Set (Fin P.n)} {sg : A.Msg → Fin P.n}
  {tr : RunTrace A} {ini : Fin P.n → A.State} {y : Fin P.n} {k : Nat} {ℓ : ACLabel A}

/-- The tick of the chain part starts the tick of the node. -/
theorem tick_start (h : Goldilocks.Node.LocalRun proposer dg H sg tr ini) (hy : y ∈ H)
    (hℓ : tr.CallAt y k (.ac ℓ)) (ht : ℓ.call = .tick) :
    tr.TickAt proposer dg y k (tr.time k) := by
  obtain ⟨j, e, i, hg, rfl, hi⟩ := Compose.call_in_group h hy hℓ
  have h1 := Compose.event_of_mem_exec proposer dg y _ _ e (List.mem_of_getElem? hi)
  simp only [ht] at h1
  obtain ⟨x, f, rfl⟩ := h1
  obtain rfl := tick_index hi ht
  exact ⟨x, f, hg⟩

/-- A node proposes right after the tick of the chain part. -/
theorem proposal_start (h : Goldilocks.Node.LocalRun proposer dg H sg tr ini) (hy : y ∈ H)
    (hℓ : tr.CallAt y k (.ac ℓ)) (ht : ℓ.call = .proposal) :
    ∃ j, k = j + 1 ∧ tr.time j = tr.time k ∧ ∃ ℓ', tr.CallAt y j (.ac ℓ') ∧ ℓ'.call = .tick := by
  obtain ⟨j, e, i, hg, rfl, hi⟩ := Compose.call_in_group h hy hℓ
  obtain ⟨x, f, rfl⟩ := Compose.exec_ac_proposal y _ _ e (List.mem_of_getElem? hi) ht
  obtain rfl := (Compose.onTick_ac_index y _ _ x f hi).1 ht
  obtain ⟨ℓ', h1, h2, h3⟩ := Compose.tick_first_cut proposer dg y hg
  exact ⟨j, rfl, h3, ℓ', h2, h1⟩

end Ticks

section Cuts

variable {y : Fin (Fintype.card V)} {k T : Nat}

/-- What a block that the engine accepts declares has the right form: a node checks the blocks that
it gets, and makes its own from its votes. -/
private theorem declared_accept (hc : Faithful S rho on) {A : Blk (params (E := E) S hn)}
    (ha : (simTraceAt S rho hn).AcceptAt y k A) :
    (∀ x ∈ declaredHeadVotes A, x.slot + 1 = A.slot) ∧
      ∀ x ∈ declaredSupportVotes A, x ∈ declaredHeadVotes A := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid ha
  have hrun := ((simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩).upTo h0).toLocalRun
  rcases Compose.blockCall_cases hrun hy ((Trace.upTo_callAt _).2 ⟨le_rfl, ha⟩) with
    hg | ⟨j, x, f, rfl, hg, hp, d, p, hd, rfl, -⟩
  · have := (hrun.wire y hy _ _ _ hg).2.2
    exact ⟨this.1, fun x hx => this.2.1.subset hx⟩
  · obtain ⟨ℓ, hℓc, hℓ, he⟩ := Compose.tick_first_cut _ _ _ hg
    have hℓ := ((Trace.upTo_callAt _).1 hℓ).2
    have hle : ∀ i < j, (simTraceAt S rho hn).time i ≤ (simTraceAt S rho hn).time (j + 2) :=
      fun i hi => simTraceAt_time_mono S rho hn hc.valid (by omega)
    have hst : ((simTraceAt S rho hn).upTo ((simTraceAt S rho hn).time (j + 2))).state y j =
        (simTraceAt S rho hn).state y j := Trace.upTo_state _ y hle
    rw [hst, show ((simTraceAt S rho hn).upTo ((simTraceAt S rho hn).time (j + 2))).time =
      (simTraceAt S rho hn).time from rfl] at hd
    obtain ⟨hf, h2, -⟩ := ac_cut hc hℓ
    have he : (simTraceAt S rho hn).time j = (simTraceAt S rho hn).time (j + 2) := he
    rw [hf, hℓc, he] at h2
    have hA : (Goldilocks.Node.tickStep (runProposer S rho hn) (digestOf S rho) y
        ((simTraceAt S rho hn).state y j) ((simTraceAt S rho hn).time (j + 2)) x .acTick).1.ac =
        ((simTraceAt S rho hn).state y (j + 1)).ac := congrArg Prod.fst h2
    have hp' := acProposal_payload hd
    rw [hA] at hp'
    have hpools := pools (y := y) hc (j + 1) fun i hi _ =>
      simTraceAt_time_mono S rho hn hc.valid (show i ≤ j + 2 by omega)
    generalize ((simTraceAt S rho hn).state y (j + 1)).ac = A' at hp' hpools
    obtain ⟨q, hq⟩ : ∃ q, (params (E := E) S hn).slot ((simTraceAt S rho hn).time (j + 2)) =
        q + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hp.1)
    rw [hq, show (((q + 1 : Nat) : Int) - 1) = (q : Nat) by push_cast; ring] at hp'
    have h1 : ∀ v ∈ p.1, v ∈ A'.pool q := fun v hv => by
      rw [hp'] at hv
      exact (mem_voteViewList_fst.1 hv).1
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (h1 v hv)
      exact (congrArg (· + 1) (hpools.1 q r hr).1).trans hq.symm
    · change v ∈ p.2 at hv
      change v ∈ p.1
      rw [hp'] at hv ⊢
      exact mem_voteViewList_fst.2 (mem_voteViewList_snd.1 hv).1

/-- A tick at the start of a slot does nothing. -/
theorem tick_idle {sp : ACParams} {FGP : Type} (y : Fin sp.n) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) {t : Time} (ht : t = sp.ts (sp.slot t)) : (acOnTick sp y A Φ t).1 = A := by
  have hd := sp.toParams.hΔ
  rw [acOnTick_state_eq_phases]
  dsimp only
  rw [ite_eq_right (show ¬ t = sp.ts (sp.slot t) + sp.Δ by rw [← ht]; linarith),
    ite_eq_right (show ¬ (t = sp.ts (sp.slot t) + 2 * sp.Δ ∧ _) from fun h => by
      rw [← ht] at h
      linarith [h.1]), ite_self]

/-- The state of an honest node, with votes and times from before the end of step `T`. -/
private theorem holds_of (hc : Faithful S rho on)
    (hy : y ∈ honestKeysAt S rho ((simTraceAt S rho hn).time k))
    {A : ACState (params (E := E) S hn).n} (hp : ∃ t < time E T, Pools A t)
    (hs : ∀ B ∈ ((simTraceAt S rho hn).state y k).fg.toFrame.tree,
      A.blockStamp B.root < ETime.of (time E T) ∧
        (B.root = S.genesisRoot ∨ ETime.of (time E (4 * B.slot)) ≤ A.blockStamp B.root)) :
    Holds S rho hn { (simTraceAt S rho hn).state y k with ac := A } T := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hle : ∀ j < k, (simTraceAt S rho hn).time j ≤ (simTraceAt S rho hn).time k :=
    fun j hj => simTraceAt_time_mono S rho hn hc.valid hj.le
  have hr := reachable hc h0 hle hy
  obtain ⟨-, ht, hg, -⟩ := Store.accepted_tree _ _ _ _ hr
  have hgen : ∀ B ∈ ((simTraceAt S rho hn).state y k).fg.toFrame.tree,
      B.root = S.genesisRoot → B.slot = 0 := fun B hB e => by
    rw [ht.1 hB.1 hg e]
    rfl
  refine ⟨hp, fun B hB => (hs B hB).imp id fun h => h.imp_left (hgen B hB),
    Store.frame_realization _ _ _ _ hr, ht, fun B hB a => below_iff hc h0 hle hy hB,
    fun B hB => ⟨y, k, _, h0, hle, hy, hB⟩, fun B hB => ?_⟩
  have hrun := ((simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩).upTo h0).toLocalRun
  have hB' := hB.1
  change B ∈ ((simTraceAt S rho hn).state y k).fg.tree at hB'
  rw [← Trace.upTo_state (simTraceAt S rho hn) y hle] at hB'
  rcases Compose.tree_cases hrun hy hB' with rfl | ⟨j, -, hj⟩
  · exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  · exact declared_accept hc ((Trace.upTo_callAt _).1 hj).2

/-- The state before a cut, if all calls of the node before it came before the end of step `T`. -/
private theorem holds_state (hc : Faithful S rho on)
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) (hno : ∀ B, ℓ.call ≠ .block B)
    (hb : ∀ j < k, (simTraceAt S rho hn).IsCall y j →
      (simTraceAt S rho hn).time j < time E T) :
    Holds S rho hn ((simTraceAt S rho hn).state y k) T := by
  have hb' := fun j hj hx => Int.le_sub_one_iff.2 (hb j hj hx)
  refine holds_of hc (simTraceAt_call_honest S rho hn hc.valid hℓ)
    ⟨_, Int.sub_one_lt_of_le le_rfl, pools hc k hb'⟩ fun B hB => ?_
  rcases stamps hc k hb' B hB with h | ⟨j, rfl, hj⟩
  · exact ⟨h.1.trans_lt (etime_lt.2 (Int.sub_one_lt_of_le le_rfl)), h.2⟩
  · obtain ⟨ℓ', hℓ', hb, -⟩ := accept_next hc hj
    cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
    exact absurd hb (hno B)

/-- **What a node holds in step `T`** at a call before the tick, that brings no block. -/
theorem holds_before (hc : Faithful S rho on)
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) (hno : ∀ B, ℓ.call ≠ .block B)
    (hT : (simTraceAt S rho hn).time k < time E T) :
    Holds S rho hn ((simTraceAt S rho hn).state y k) T :=
  holds_state hc hℓ hno fun _ hj _ =>
    (simTraceAt_time_mono S rho hn hc.valid hj.le).trans_lt hT

/-- The cuts of a node at the time of its tick, before the tick, are restarts. -/
theorem restart_of_tick (hc : Faithful S rho on)
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) (ht : ℓ.call = .tick) {j : Nat} (hj : j < k)
    (hx : (simTraceAt S rho hn).IsCall y j)
    (he : (simTraceAt S rho hn).time j = (simTraceAt S rho hn).time k) :
    (simTraceAt S rho hn).RestartAt y j := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hrun := ((simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩).upTo h0).toLocalRun
  have hg := tick_start hrun hy ((Trace.upTo_callAt _).2 ⟨le_rfl, hℓ⟩) ht
  obtain ⟨c, hcj⟩ := hx
  obtain ⟨ℓ', rfl, hr⟩ := Compose.before_tick hrun hy hg
    ((Trace.upTo_callAt _).2 ⟨he.le, hcj⟩) hj he
  exact ⟨ℓ', hcj, hr⟩

omit [DecidableEq V] in
/-- A node that takes part had its last restart before now. -/
private theorem restart_lt {A : ACState (params (E := E) S hn).n} {t : Time} (h0 : 0 ≤ t)
    (hj : joined (params (E := E) S hn) A t) : A.restartTime < (t : WithBot Time) := by
  refine lt_of_le_of_lt hj (WithBot.coe_lt_coe.2 ?_)
  have h1 : 4 * E.ΔAC * ((params (E := E) S hn).slot t : Time) ≤ t :=
    (slotOfSpec_iff.1 slotOf_spec (params (E := E) S hn).toParams t h0).1
  change 4 * E.ΔAC * (((params (E := E) S hn).slot t : Int) - 1) < t
  linarith [E.ΔAC_pos, mul_sub (4 * E.ΔAC) ((params (E := E) S hn).slot t : Time) 1]

/-- **What a node holds in step `T`** at the tick, if it takes part: its last restart was
earlier. -/
theorem holds_tick (hc : Faithful S rho on)
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) (ht : ℓ.call = .tick)
    (hT : (simTraceAt S rho hn).time k = time E T)
    (hj : joined (params (E := E) S hn) ((simTraceAt S rho hn).state y k).ac
      ((simTraceAt S rho hn).time k)) :
    Holds S rho hn ((simTraceAt S rho hn).state y k) T := by
  refine holds_state hc hℓ (by rw [ht]; exact nofun) fun i hi hx => ?_
  refine lt_of_le_of_ne (hT ▸ simTraceAt_time_mono S rho hn hc.valid hi.le) fun he => ?_
  have h1 := restart_ge hc (restart_of_tick hc hℓ ht hi hx (he.trans hT.symm)) hi
  rw [he, ← hT] at h1
  exact absurd (restart_lt (simTraceAt_time_nonneg S rho hn hc.valid k) hj) (not_lt.2 h1)

/-- **What a node holds when it proposes**: the tick just before has changed nothing. -/
theorem holds_proposal (hc : Faithful S rho on)
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) (ht : ℓ.call = .proposal) {s : Nat}
    (hT : (simTraceAt S rho hn).time k = time E (4 * s))
    (hj : joined (params (E := E) S hn) ((simTraceAt S rho hn).state y k).ac
      ((simTraceAt S rho hn).time k)) :
    Holds S rho hn ((simTraceAt S rho hn).state y k) (4 * s) := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hrun := ((simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩).upTo h0).toLocalRun
  obtain ⟨j, rfl, he, ℓ', hℓ', ht'⟩ :=
    proposal_start hrun hy ((Trace.upTo_callAt _).2 ⟨le_rfl, hℓ⟩) ht
  have hℓ' := ((Trace.upTo_callAt _).1 hℓ').2
  have he : (simTraceAt S rho hn).time j = time E (4 * s) := Eq.trans he hT
  obtain ⟨-, h2, h3⟩ := ac_cut hc hℓ'
  -- the tick at the start of a slot does nothing
  have hac : ((simTraceAt S rho hn).state y (j + 1)).ac =
      ((simTraceAt S rho hn).state y j).ac := by
    rw [ht'] at h2
    refine (congrArg Prod.fst h2).symm.trans (tick_idle _ _ _ ?_)
    have hw : Within E (4 * s + 1) ((simTraceAt S rho hn).time j) := by
      rw [he]
      exact ⟨(time_step _).le, (time_le (E := E) (Nat.le_succ _)).lt_of_ne fun h => by
        have := time_step (E := E) (4 * s)
        linarith [E.ΔAC_pos]⟩
    rw [hw.slot (S := S) (hn := hn) (simTraceAt_time_nonneg S rho hn hc.valid j), he,
      show (4 * s + 1 - 1) / 4 = s by omega]
    have := ts_eq (S := S) (hn := hn) (E := E) s 0
    simpa using this.symm
  have hh := holds_tick hc hℓ' ht' he (by
    rw [he, ← hT, ← hac]
    exact hj)
  exact ⟨hac ▸ hh.pools, h3 ▸ hac ▸ hh.stamps, h3 ▸ hh.frame, h3 ▸ hh.tree, h3 ▸ hh.below,
    h3 ▸ hh.held, h3 ▸ hh.declared⟩

/-- The state of the chain part once it has noted what a call brings. In this state it looks for a
vote to cast. -/
@[expose] def received (S : Setup) (E : Env V) (hn : 1 ≤ Fintype.card V)
    (A : ACState (params (E := E) S hn).n) (t : Time) :
    (goldilocksNode (params (E := E) S hn)).Call → ACState (params (E := E) S hn).n
  | .message x => admitVote (params (E := E) S hn) A t x
  | .block B => blockReceipt (params (E := E) S hn) A t B
  | _ => A

/-- At a call of the chain part, the blocks of the frame came in time, but for one that the call
brings. -/
private theorem stamps_now (hc : Faithful S rho on)
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) {A : Blk (params (E := E) S hn)}
    (hA : A ∈ ((simTraceAt S rho hn).state y k).fg.toFrame.tree) (hne : ℓ.call ≠ .block A) :
    ((simTraceAt S rho hn).state y k).ac.blockStamp A.root ≤
        ETime.of ((simTraceAt S rho hn).time k) ∧
      (A.root = S.genesisRoot ∨ ETime.of (time E (4 * A.slot)) ≤
        ((simTraceAt S rho hn).state y k).ac.blockStamp A.root) := by
  refine (stamps hc k (fun j hj _ => simTraceAt_time_mono S rho hn hc.valid hj.le) A
    hA).resolve_right ?_
  rintro ⟨j, rfl, hj⟩
  obtain ⟨ℓ', hℓ', hb, -⟩ := accept_next hc hj
  cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
  exact hne hb

/-- **What a node holds in step `T`** when it looks for a vote to cast, before the tick. -/
theorem holds_received (hc : Faithful S rho on)
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ))
    (hT : (simTraceAt S rho hn).time k < time E T) :
    Holds S rho hn { (simTraceAt S rho hn).state y k with
      ac := received S E hn ((simTraceAt S rho hn).state y k).ac
        ((simTraceAt S rho hn).time k) ℓ.call } T := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hp := pools (y := y) (hn := hn) hc k fun j hj _ =>
    simTraceAt_time_mono S rho hn hc.valid hj.le
  have hs : ∀ A ∈ ((simTraceAt S rho hn).state y k).fg.toFrame.tree, ℓ.call ≠ .block A →
      ((simTraceAt S rho hn).state y k).ac.blockStamp A.root < ETime.of (time E T) ∧
        (A.root = S.genesisRoot ∨ ETime.of (time E (4 * A.slot)) ≤
          ((simTraceAt S rho hn).state y k).ac.blockStamp A.root) := fun A hA hne =>
    (stamps_now hc hℓ hA hne).imp_left fun h => h.trans_lt (etime_lt.2 hT)
  cases h : ℓ.call with
  | message x =>
    refine holds_of hc hy ⟨_, hT, hp.admit h0 le_rfl x⟩ fun A hA => ?_
    change (admitVote _ _ _ _).blockStamp _ < _ ∧ (_ ∨ _ ≤ (admitVote _ _ _ _).blockStamp _)
    rw [admitVote_state]
    exact hs A hA (by rw [h]; exact nofun)
  | block B =>
    refine holds_of hc hy ⟨_, hT, hp⟩ fun A hA => ?_
    change Function.update ((simTraceAt S rho hn).state y k).ac.blockStamp B.root
        (ETime.of ((simTraceAt S rho hn).time k)) A.root < _ ∧
      (_ ∨ _ ≤ Function.update ((simTraceAt S rho hn).state y k).ac.blockStamp B.root
        (ETime.of ((simTraceAt S rho hn).time k)) A.root)
    have hrun := ((simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩).upTo h0).toLocalRun
    obtain ⟨j, rfl, hj, he⟩ :=
      Compose.acBlock_prev hrun hy ((Trace.upTo_callAt _).2 ⟨le_rfl, hℓ⟩) h
    have hj : (simTraceAt S rho hn).AcceptAt y j B := ((Trace.upTo_callAt _).1 hj).2
    have he : (simTraceAt S rho hn).time j = (simTraceAt S rho hn).time (j + 1) := he
    by_cases hAB : A.root = B.root
    · have hB : B ∈ ((simTraceAt S rho hn).state y (j + 1)).fg.tree := by
        have hl := simTraceAt_cutLaw S rho hn hc.valid _ _ _ hj
        rw [← Trace.state_succ_of_call _ hj] at hl
        have hr := reachable hc (simTraceAt_time_nonneg S rho hn hc.valid j)
          (fun i hi => simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hi))
          (simTraceAt_call_honest S rho hn hc.valid hj)
        rw [(Store.tree_grows _ _ _ _ hr).1 B _ hl.2.1]
        exact .inl rfl
      have hr := reachable hc h0 (fun i hi => simTraceAt_time_mono S rho hn hc.valid
        (Nat.le_of_lt hi)) hy
      obtain rfl := (Store.accepted_tree _ _ _ _ hr).2.1.1 hA.1 hB hAB
      rw [Function.update_self]
      exact ⟨etime_lt.2 hT, .inr (etime_le.2 ((start_le hc hj).trans he.le))⟩
    · rw [Function.update_of_ne hAB]
      exact hs A hA fun h' => hAB (by cases h.symm.trans h'; rfl)
  | tick => exact holds_of hc hy ⟨_, hT, hp⟩ fun A hA => hs A hA (by rw [h]; exact nofun)
  | proposal => exact holds_of hc hy ⟨_, hT, hp⟩ fun A hA => hs A hA (by rw [h]; exact nofun)
  | toFG => exact holds_of hc hy ⟨_, hT, hp⟩ fun A hA => hs A hA (by rw [h]; exact nofun)
  | restart => exact holds_of hc hy ⟨_, hT, hp⟩ fun A hA => hs A hA (by rw [h]; exact nofun)

/-- The state in which a node casts a vote has the votes and times that it looked at, and the node
takes part. -/
theorem emits_read (hc : Faithful S rho on)
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) :
    ∀ e ∈ ℓ.emits,
      let A := received S E hn ((simTraceAt S rho hn).state y k).ac
        ((simTraceAt S rho hn).time k) ℓ.call
      e.readPoint.entries = A.entries ∧ e.readPoint.blockStamp = A.blockStamp ∧
        joined (params (E := E) S hn) ((simTraceAt S rho hn).state y k).ac
          ((simTraceAt S rho hn).time k) := by
  have key : ∀ (A : ACState (params (E := E) S hn).n)
      (Φ : (goldilocksNode (params (E := E) S hn)).Frm) (t : Time),
      ∀ e ∈ (tryVote (params (E := E) S hn) y A Φ t).2, e.readPoint.entries = A.entries ∧
        e.readPoint.blockStamp = A.blockStamp ∧ joined (params (E := E) S hn) A t := by
    intro A Φ t
    refine tryVote_ind (P := fun r => ∀ e ∈ r.2, e.readPoint.entries = A.entries ∧
        e.readPoint.blockStamp = A.blockStamp ∧ joined (params (E := E) S hn) A t)
      (fun _ h => absurd h List.not_mem_nil) (fun _ _ _ _ _ h => absurd h List.not_mem_nil)
      fun L _ hv _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    rw [ownVote_readPoint]
    exact ⟨votePoint_entries .., votePoint_blockStamp .., hv.joined⟩
  have hopt : ∀ (A : ACState (params (E := E) S hn).n)
      (Φ : (goldilocksNode (params (E := E) S hn)).Frm) (t : Time),
      ∀ e ∈ (tryVote (params (E := E) S hn) y
        (optimisticConfirmation (params (E := E) S hn) A Φ t) Φ t).2,
        e.readPoint.entries = A.entries ∧ e.readPoint.blockStamp = A.blockStamp ∧
          joined (params (E := E) S hn) A t := by
    intro A Φ t e he
    have := key _ Φ t e he
    unfold joined at this ⊢
    rw [optimisticConfirmation_state] at this
    exact this
  obtain ⟨-, h2, -⟩ := ac_cut hc hℓ
  have h2 := congrArg Prod.snd h2
  intro e he
  rw [← show _ = ℓ.emits from h2] at he
  cases h : ℓ.call with
  | message x =>
    rw [h] at he
    obtain ⟨q1, q2, q3⟩ := hopt (admitVote (params (E := E) S hn) _ _ x) _ _ e he
    refine ⟨q1, q2, ?_⟩
    unfold joined at q3 ⊢
    rw [admitVote_state] at q3
    exact q3
  | block B =>
    rw [h] at he
    exact hopt (blockReceipt (params (E := E) S hn) _ _ B) _ _ e he
  | tick =>
    rw [h] at he
    change e ∈ (acOnTick _ _ _ _ _).2 at he
    rw [acOnTick_emissions_eq] at he
    split_ifs at he
    · exact key _ _ _ e he
    · exact absurd he List.not_mem_nil
  | proposal => rw [h] at he; exact absurd he List.not_mem_nil
  | toFG => rw [h] at he; exact absurd he List.not_mem_nil
  | restart => rw [h] at he; exact absurd he List.not_mem_nil

omit [DecidableEq V] in
/-- A node that takes part in slot `s + 1` had its last restart by the start of slot `s`. -/
theorem joined_iff_restart {A : ACState (params (E := E) S hn).n} {t : Time} {s : Nat}
    (hs : (params (E := E) S hn).slot t = s + 1) : joined (params (E := E) S hn) A t ↔
      A.restartTime ≤ (time E (4 * s) : WithBot Time) := by
  unfold joined
  rw [hs, show (((s + 1 : Nat) : Int) - 1) = (s : Nat) by push_cast; ring,
    show (params (E := E) S hn).ts s = time E (4 * s) by
      have := ts_eq (S := S) (hn := hn) (E := E) s 0
      simpa using this]

/-- **What a node holds when it votes** in slot `s + 1`: early, or at the tick one delay after the
slot began. -/
theorem holds_voting (hc : Faithful S rho on)
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ))
    {e : (goldilocksNode (params (E := E) S hn)).Em} (he : e ∈ ℓ.emits) {s : Nat}
    (hT : (simTraceAt S rho hn).time k < time E (4 * s + 5) ∨
      ℓ.call = .tick ∧ (simTraceAt S rho hn).time k = time E (4 * s + 5)) :
    Holds S rho hn { (simTraceAt S rho hn).state y k with ac := e.readPoint } (4 * s + 5) := by
  obtain ⟨e1, e2, hj⟩ := emits_read hc hℓ e he
  rcases hT with hT | ⟨ht, hT⟩
  · exact Holds.withAc (holds_received hc hℓ hT) e1 e2
  rw [ht] at e1 e2
  exact Holds.withAc (holds_tick hc hℓ ht hT hj) e1 e2

variable [Ordered S rho hn] {c W η : Time}

/-- **The nodes take part at the same times**, from slot 1 on. -/
theorem joined_iff {n : NodeState (goldilocksNode (params (E := E) S hn))}
    {m : TodayCalls.State (protocol S rho hn c W η on)} (hm : SameTimes c W η n m) {t : Time}
    {s : Nat} (hs : (params (E := E) S hn).slot t = s + 1) (hT : T / 4 = s + 1) :
    m.Joined T ↔ joined (params (E := E) S hn) n.ac t := by
  rw [joined_iff_restart hs]
  unfold TodayCalls.State.Joined
  rw [hT, Nat.add_sub_cancel]
  refine (and_iff_right (by omega)).trans ?_
  rcases hm.since with ⟨e, e'⟩ | ⟨r, e, h1, h2, -⟩
  · rw [e, e']
    exact iff_of_true (Nat.zero_le _) bot_le
  · rw [e, WithBot.coe_le_coe]
    refine ⟨fun h => h2.trans (time_le h), fun h => ?_⟩
    have := time_step (E := E) (4 * s)
    exact Nat.lt_succ_iff.1 (time_lt (E := E) (by linarith))

end Cuts

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.view_voting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.view_voting

/-- info: 'Consensus.Layers.Slots.TodayRun.domain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.domain_iff

/-- info: 'Consensus.Layers.Slots.TodayRun.holds_voting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.holds_voting

/-- info: 'Consensus.Layers.Slots.TodayRun.holds_proposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.holds_proposal
end
