module
public import ConsensusLeanTest.Layers.Slots.TodayRunKnown
public import ConsensusLeanTest.Layers.Slots.TodayRunView
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Walk
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.RunSchedule
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Frame

public section

/-! # From the same votes both nodes find the same head

Today's walk (`getHead`) and the walk here (`State.IsHead`) start at the same block (`start`), and
then take the same steps (`walk`). They differ at one point: today's walk enters a proposal of the
current slot also without a majority, and the walk here stops below it. There a voter votes for a
proposal on its head (`State.MayVote`), so the vote is the same.

* `proposer_head`: a proposer has one head here, today's.
* `voter_head`: a voter has one head here, and may vote for today's. Today's head is a block of the
  current slot exactly if the voter here can vote for a proposal, and this is when both go early.

What is taken as given:

* `Sees`: both see the same blocks and the same of finality. `sees` gives this for each store of an
  honest node, from `SameKnown`.
* `SameView` for the votes, `SameLocks` for the locks, and for a voter the same vote domain.
* `Settled`: the locks have been moved for this vote. So they are of earlier slots, on one chain,
  and on blocks where they can stay.
* Of today's run: no block of the tree is of a later slot (`frame_slot_le`), none is of the current
  slot when a node proposes, and a node got a block no earlier than its parent (`stamp_parent`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain Framed

/-! ## The root has a viable block above it -/

section Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Goldilocks.Store P ACP}

/-- Today's root moves only to a block with a viable one above it. -/
private theorem _root_.Consensus.Goldilocks.Store.updateFinality_F (st : Goldilocks.Store P ACP)
    (σ : FG.ChainState P.n) : (st.updateFinality σ).F = st.F ∨
      (st.updateFinality σ).HasViableDescendant (st.updateFinality σ).F := by
  classical
  have key (s : Goldilocks.Store P ACP) (hs : s.F = st.F) : let s' := match s.blocks σ.F with
        | some X => if s.Anc s.F X ∧ s.F ≠ X ∧ s.Anc X s.J ∧ s.HasViableDescendant X then
            { s with F := X } else s
        | none => s
      s'.F = st.F ∨ s'.HasViableDescendant s'.F := by
    dsimp only
    split
    · split_ifs with h
      · exact .inr h.2.2.2
      · exact .inl hs
    · exact .inl hs
  refine key _ ?_
  dsimp only
  split
  · split_ifs <;> rfl
  · rfl

/-- **Some viable block lies at or above the root**, in every store that today's handlers reach. -/
theorem root_viable (hr : st.Reachable acp₀) : st.HasViableDescendant st.F := by
  induction hr with
  | refl => exact ⟨_, ite_eq_left rfl, .refl, .inl le_rfl⟩
  | @tail st st' hr h ih =>
    rcases h with ⟨B, h⟩ | ⟨a, rfl⟩
    swap
    · obtain ⟨atts, e⟩ := st.onAttestation_eq a
      rw [e]
      exact ih
    have hr' : st'.Reachable acp₀ := hr.tail (.inl ⟨B, h⟩)
    have ht := (Store.tree_grows P ACP acp₀ st hr).1 B st' h
    have hB : B ∈ st'.tree := ht ▸ .inl rfl
    have hj := (FG.chain_invariants _ _ _ (ProtocolBlocks.held_certified hr' hB).1).2.2.1
    obtain ⟨pr, σ', -, hnew, -, hF, -, e⟩ := Store.onBlock_eq_some h
    rw [← ht] at hF
    generalize hs : ({ st with
      blocks := Function.update st.blocks B.root (some B)
      σ := Function.update st.σ B.root σ' } : Goldilocks.Store P ACP) = s at e
    obtain ⟨atts, he⟩ := Store.addAtts_eq (s.updateFinality σ') B.fgPayload
    have hF' := s.updateFinality_F σ'
    obtain ⟨-, hσ, -, hmax, hJ, -⟩ := s.updateFinality_spec σ'
    rw [he] at e
    have hσB : st'.σ B.root = σ' := by
      rw [e]
      change (s.updateFinality σ').σ B.root = σ'
      rw [hσ, ← hs]
      exact Function.update_self ..
    rw [hσB] at hj
    have hmax' : st'.hmax = max st.hmax σ'.h :=
      (congrArg Store.hmax e).trans (hmax.trans (by rw [← hs]))
    rcases hF' with hF' | hF'
    swap
    · rw [e]; exact hF'
    have hF'' : st'.F = st.F :=
      (congrArg Store.F e).trans (hF'.trans (by rw [← hs]))
    rw [hF'']
    by_cases hh : st.hmax ≤ σ'.h
    · exact ⟨B, hB, hF, .inl (by rw [hmax', hσB]; omega)⟩
    obtain ⟨W, hW, hFW, hv⟩ := ih
    have hWB : W.root ≠ B.root := fun e' => by
      rw [← e'] at hnew
      cases hnew.symm.trans hW
    have hσW : st'.σ W.root = st.σ W.root := by
      rw [e]
      change (s.updateFinality σ').σ W.root = _
      rw [hσ, ← hs]
      exact Function.update_of_ne hWB ..
    refine ⟨W, ht ▸ .inr hW, hFW.mono fun _ h => ht ▸ .inr h, ?_⟩
    unfold Store.IsViable at hv ⊢
    rw [hσW, hmax']
    rcases hv with hv | ⟨hv, hv'⟩
    · exact .inl (by omega)
    refine .inr ⟨by omega, ?_⟩
    have hJ' : st'.J = st.J ∧ st'.hj = st.hj ∨ st'.hj = σ'.hj := by
      rw [e]
      exact hJ.imp (fun h => ⟨h.1.trans (by rw [← hs]), h.2.trans (by rw [← hs])⟩) fun h => h.2.1
    rcases hJ' with ⟨h1, h2⟩ | h2
    · rw [h1, h2]
      exact hv'.imp (by omega) fun h => h.mono fun _ h => ht ▸ .inr h
    · exact .inl (by omega)

end Store

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool} [Ordered S rho hn]

/-- The parameters of today's node. -/
abbrev par (E : Env V) (S : Setup) (hn : 1 ≤ Fintype.card V) := params (E := E) S hn

/-- The blocks of today's node. -/
abbrev TBlock (E : Env V) (S : Setup) (hn : 1 ≤ Fintype.card V) :=
  AC.Blk (par E S hn).n (List (FG.Att (par E S hn).n))

/-- The frames of today's node. -/
abbrev TFrame (E : Env V) (S : Setup) (hn : 1 ≤ Fintype.card V) :=
  AC.Frm (par E S hn).n (List (FG.Att (par E S hn).n))

/-! ## The blocks of a frame, by name -/

/-- **A node here sees the frame of today's node**: the same blocks at or above the same root, in
the same order, and the head may stop at the same ones. -/
structure Sees (S : Setup) (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    [Ordered S rho hn]
    (Φ : TFrame E S hn)
    (K : Known (Name S rho hn)) : Prop where
  ok : FrameOK Φ
  root : K.root = ⟨Φ.F.root⟩
  chains : ∀ a, a ∈ K.chains ∧ K.root ≤ a ↔ ∃ A ∈ Φ.tree, A.root = a.root
  down : ∀ b ∈ K.chains, ∀ a ≤ b, a ∈ K.chains
  total : ∀ b ∈ K.chains, ∀ a ≤ b, ∀ a' ≤ b, OneChain a a'
  le : ∀ A ∈ Φ.tree, ∀ B ∈ Φ.tree, (⟨A.root⟩ : Name S rho hn) ≤ ⟨B.root⟩ ↔ Φ.Anc A B
  stop : ∀ a, a ∈ (K.limits (text S rho hn).record).stop ↔ ∃ A ∈ Φ.viableHeads, A.root = a.root
  held : Φ.tree ⊆ TodayRun.held S rho hn
  genesis : ∀ B ∈ Φ.tree, B.parent = none → B.slot = 0
  viable : (Φ.viableTree Φ.tree).Nonempty

/-- It does if both know the same of finality. -/
theorem sees (hc : Clean S rho on) {y : Fin (Fintype.card V)} {i : Nat} {t : Time} (h0 : 0 ≤ t)
    (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t) (h2 : y ∈ honestKeysAt S rho t)
    {K : Known (Name S rho hn)} (h : SameKnown ((simTraceAt S rho hn).state y i) K) :
    Sees S rho hn ((simTraceAt S rho hn).state y i).fg.toFrame K := by
  have hr := reachable hc h0 h1 h2
  have hF := (Store.cache_invariants _ _ _ _ hr).1
  obtain ⟨-, ht, -, hall⟩ := Store.accepted_tree _ _ _ _ hr
  have hbelow {a : Name S rho hn} {B} (hB : B ∈ ((simTraceAt S rho hn).state y i).fg.tree) :=
    below_iff hc h0 h1 h2 (a := a) hB
  have hle : ∀ A ∈ ((simTraceAt S rho hn).state y i).fg.tree,
      ∀ B ∈ ((simTraceAt S rho hn).state y i).fg.tree, (⟨A.root⟩ : Name S rho hn) ≤ ⟨B.root⟩ ↔
        ((simTraceAt S rho hn).state y i).fg.Anc A B := by
    refine fun A hA B hB => (hbelow hB).trans ⟨?_, fun h => ⟨A, hA, rfl, h⟩⟩
    rintro ⟨A', hA', e, h⟩
    exact ht.1 hA' hA e ▸ h
  have hch : ∀ a, a ∈ K.chains ∧ K.root ≤ a ↔
      ∃ A ∈ ((simTraceAt S rho hn).state y i).fg.toFrame.tree, A.root = a.root := by
    intro a
    rw [h.chains, h.root]
    constructor
    · rintro ⟨⟨A, hA, e⟩, hK⟩
      obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext e
      exact ⟨A, ⟨hA, (hle _ hF A hA).1 hK⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hFA⟩, e⟩
      obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext e
      exact ⟨⟨A, hA, rfl⟩, (hle _ hF A hA).2 hFA⟩
  refine ⟨Store.frame_realization _ _ _ _ hr, h.root, hch, fun b hb a hab => ?_,
    fun b hb a hab a' hab' => ?_,
    fun A hA B hB => (hle A hA.1 B hB.1).trans
      ⟨fun hAB => Anc.restrict hA.2 hAB, fun hAB => hAB.mono fun _ h => h.1⟩,
    fun a => stop_iff hc h0 h1 h2 h a, fun _ hB => ⟨y, i, t, h0, h1, h2, hB.1⟩,
    fun B hB hp => ?_, ?_⟩
  · obtain ⟨B, hB, e⟩ := (h.chains b).1 hb
    obtain rfl : (⟨B.root⟩ : Name S rho hn) = b := Name.ext e
    obtain ⟨A, hA, e, -⟩ := (hbelow hB).1 hab
    exact (h.chains a).2 ⟨A, hA, e⟩
  · obtain ⟨B, hB, e⟩ := (h.chains b).1 hb
    obtain rfl : (⟨B.root⟩ : Name S rho hn) = b := Name.ext e
    obtain ⟨A, hA, e, h1⟩ := (hbelow hB).1 hab
    obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext e
    obtain ⟨A', hA', e, h2⟩ := (hbelow hB).1 hab'
    obtain rfl : (⟨A'.root⟩ : Name S rho hn) = a' := Name.ext e
    exact (h1.total ht h2).imp (hle _ hA _ hA').2 (hle _ hA' _ hA).2
  · obtain rfl | ⟨X, -, hX⟩ := (Relation.ReflTransGen.cases_tail_iff _ _ _).1 (hall B hB.1)
    · rfl
    · exact absurd (hp.symm.trans hX.2.2) nofun
  · obtain ⟨X, hX, hFX, hv⟩ := root_viable hr
    have h := Anc.restrict .refl hFX
    exact ⟨_, ⟨hF, .refl⟩, .refl, X, ⟨hX, hFX⟩, ⟨hX, hFX, hv⟩, h⟩

section Frame

variable {Φ : TFrame E S hn}
  {K : Known (Name S rho hn)} {A B : TBlock E S hn}

theorem Sees.below (h : Sees S rho hn Φ K) (hB : B ∈ Φ.tree) {a : Name S rho hn} (hK : K.root ≤ a)
    (ha : a ≤ ⟨B.root⟩) : ∃ A ∈ Φ.tree, A.root = a.root :=
  (h.chains a).1 ⟨h.down _ ((h.chains _).2 ⟨B, hB, rfl⟩).1 a ha, hK⟩

theorem Sees.lt (h : Sees S rho hn Φ K) (hA : A ∈ Φ.tree) (hB : B ∈ Φ.tree)
    (hp : B.parent = some A.root) : (⟨A.root⟩ : Name S rho hn) < ⟨B.root⟩ := by
  refine lt_of_le_of_ne ((h.le A hA B hB).2 (.single ⟨hA, hB, hp⟩)) fun e => ?_
  have := h.ok.coherent.2 A hA B hB hp
  rw [h.ok.coherent.1 hA hB (congrArg Name.root e)] at this
  exact lt_irrefl _ this

/-- The next block above is the child. -/
theorem Sees.covBy (h : Sees S rho hn Φ K) (hA : A ∈ Φ.tree) (hB : B ∈ Φ.tree) :
    (⟨A.root⟩ : Name S rho hn) ⋖ ⟨B.root⟩ ↔ B.parent = some A.root := by
  have key {A : TBlock E S hn} (hA : A ∈ Φ.tree)
      (hAB : (⟨A.root⟩ : Name S rho hn) < ⟨B.root⟩) :
      ∃ X ∈ Φ.tree, B.parent = some X.root ∧ (⟨A.root⟩ : Name S rho hn) ≤ ⟨X.root⟩ := by
    obtain rfl | ⟨X, hAX, hX⟩ := (Relation.ReflTransGen.cases_tail_iff _ _ _).1
      ((h.le A hA B hB).1 hAB.le)
    · exact absurd hAB (lt_irrefl _)
    · exact ⟨X, hX.1, hX.2.2, (h.le A hA X hX.1).2 hAX⟩
  constructor
  · intro hc
    obtain ⟨X, hX, hp, hAX⟩ := key hA hc.lt
    rcases hAX.lt_or_eq with hlt | he
    · exact absurd (h.lt hX hB hp) (hc.2 hlt)
    · exact hp.trans (congrArg some (congrArg Name.root he).symm)
  · refine fun hp => ⟨h.lt hA hB hp, fun c hAc hcB => ?_⟩
    have hK : K.root ≤ ⟨A.root⟩ := ((h.chains ⟨A.root⟩).2 ⟨A, hA, rfl⟩).2
    obtain ⟨C, hC, e⟩ := h.below hB (hK.trans hAc.le) hcB.le
    obtain rfl : (⟨C.root⟩ : Name S rho hn) = c := Name.ext e
    obtain ⟨X, hX, hp', hCX⟩ := key hC hcB
    rw [h.ok.coherent.1 hX hA (Option.some.inj (hp'.symm.trans hp))] at hCX
    exact lt_irrefl _ (hAc.trans_le hCX)

end Frame

/-! ## Votes -/

section Votes

variable {Φ : TFrame E S hn}
  {K : Known (Name S rho hn)} {s : Nat} {L : Look V (Name S rho hn)}
  {W : AC.View (par E S hn).n}

/-- The heads of the support votes of a view are blocks of the frame. -/
@[expose] def Resolved (Φ : TFrame E S hn)
    (W : AC.View (par E S hn).n) : Prop :=
  ∀ y ∈ W.support, ∃ H ∈ Φ.tree, H.root = y.head

omit [Ordered S rho hn] [DecidableEq V] in
/-- A vote of the slot, by the names of its voter and its block. -/
private theorem vote_eq {y : AC.Vote (Fintype.card V)} (hy : y.slot = s) :
    (⟨rho.ownKey (rho.key y.val), s, (⟨y.head⟩ : Name S rho hn).root⟩ :
      AC.Vote (Fintype.card V)) = y := by
  rw [ownKey_key, ← hy]

omit [Ordered S rho hn] [DecidableEq V] in
theorem SameView.voters (h : SameView s L W) : rho.ownKey '' heard L.all = AC.voters W.votes := by
  ext i
  constructor
  · rintro ⟨x, ⟨X, hX⟩, rfl⟩
    exact ⟨_, (h.all x X).1 hX, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨rho.key y.val, ⟨⟨y.head⟩, (h.all _ _).2 ?_⟩, ownKey_key ..⟩
    rwa [vote_eq (h.slot.1 y hy)]

omit [Ordered S rho hn] [DecidableEq V] in
theorem SameView.twice (h : SameView s L W) (x : V) :
    x ∈ votedTwice L.all ↔ rho.ownKey x ∈ AC.equivocators W.votes := by
  constructor
  · rintro ⟨X, Y, hX, hY, hne⟩
    exact ⟨_, (h.all x X).1 hX, _, (h.all x Y).1 hY,
      fun e => hne (Name.ext (congrArg AC.Vote.head e)), rfl, rfl⟩
  · rintro ⟨y, hy, z, hz, hne, ey, ez⟩
    have key {y : AC.Vote (Fintype.card V)} (hy : y ∈ W.votes) (ey : y.val = rho.ownKey x) :
        (x, (⟨y.head⟩ : Name S rho hn)) ∈ L.all := by
      rw [h.all, ← ey, ← h.slot.1 y hy]
      exact hy
    refine ⟨⟨y.head⟩, ⟨z.head⟩, key hy ey, key hz ez, fun e => hne ?_⟩
    have e := congrArg Name.root e
    have := (h.slot.1 y hy).trans (h.slot.1 z hz).symm
    cases y; cases z
    simp_all only

theorem SameView.supports (h : SameView s L W) (hs : Sees S rho hn Φ K) (hr : Resolved Φ W)
    {B : TBlock E S hn} (hB : B ∈ Φ.tree) (x : V) :
    x ∈ support L.resolved L.all (⟨B.root⟩ : Name S rho hn) ↔
      rho.ownKey x ∈ AC.supporters Φ W s B := by
  have htw : (∀ X Y, (x, X) ∈ L.all → (x, Y) ∈ L.all → X = Y) ↔
      rho.ownKey x ∉ AC.equivocators W.votes := by
    rw [← h.twice]
    exact ⟨fun h ⟨X, Y, hX, hY, hne⟩ => hne (h X Y hX hY),
      fun h X Y hX hY => by_contra fun hne => h ⟨X, Y, hX, hY, hne⟩⟩
  constructor
  · rintro ⟨⟨X, hX, hBX⟩, h1⟩
    have hX := (h.resolved x X).1 hX
    obtain ⟨H, hH, e⟩ := hr _ hX
    obtain rfl : (⟨H.root⟩ : Name S rho hn) = X := Name.ext e
    exact ⟨htw.1 h1, _, hX, rfl, rfl, H, hH, rfl, (hs.le B hB H hH).1 hBX⟩
  · rintro ⟨h1, y, hy, ey, -, H, hH, e, hBH⟩
    refine ⟨⟨⟨H.root⟩, (h.resolved _ _).2 ?_, (hs.le B hB H hH).2 hBH⟩, htw.2 h1⟩
    rw [← ey, ← h.slot.2 y hy, e]
    exact hy

omit [Ordered S rho hn] [DecidableEq V] in
theorem ncard_keys (A : Set V) : (rho.ownKey '' A).ncard = A.ncard :=
  Set.ncard_image_of_injective _ rho.key.symm.injective

omit [Ordered S rho hn] [DecidableEq V] in
theorem SameView.heard_card (h : SameView s L W) :
    (heard L.all).ncard = (AC.voters W.votes).ncard := by
  rw [← h.voters, ncard_keys]

/-- **Blocks have the same score.** -/
theorem SameView.score (h : SameView s L W) (hs : Sees S rho hn Φ K) (hr : Resolved Φ W)
    {B : TBlock E S hn} (hB : B ∈ Φ.tree) :
    Chain.score (fun _ A => A.ncard) s L (⟨B.root⟩ : Name S rho hn) =
      AC.headScore (par E S hn) Φ W s B := by
  unfold Chain.score AC.headScore
  have key : rho.ownKey '' (votedTwice L.all ∪
      support L.resolved L.all (⟨B.root⟩ : Name S rho hn)) =
        AC.equivocators W.votes ∪ AC.supporters Φ W s B := by
    ext i
    obtain ⟨x, rfl⟩ : ∃ x, rho.ownKey x = i := ⟨_, ownKey_key ..⟩
    exact (rho.key.symm.injective.mem_set_image).trans
      (or_congr (h.twice x) (h.supports hs hr hB x))
  rw [← Set.ncard_union_eq (Set.disjoint_left.2 fun _ h1 h2 => h2.1 h1), ← key, ncard_keys]

end Votes

/-! ## Walks -/

section Walk

variable {Φ : TFrame E S hn}
  {K : Known (Name S rho hn)} {s : Nat} {L : Look V (Name S rho hn)}
  {W : AC.View (par E S hn).n}

/-- **Limits here allow what a tree allows today**: a walk may cross the blocks of the tree, and it
may stop at a block below one of these in the same cases. -/
structure SameLimits (Φ : TFrame E S hn)
    (T : Set (TBlock E S hn))
    (l : Limits (Name S rho hn)) : Prop where
  sub : T ⊆ Φ.tree
  cross : ∀ a, a ∈ l.cross ↔ ∃ B ∈ T, B.root = a.root
  stop : ∀ A ∈ Φ.tree, ∀ B ∈ T, B.parent = some A.root →
    ((⟨A.root⟩ : Name S rho hn) ∈ l.stop ↔ A ∈ Φ.viableHeads)

/-- The guide of a head here. -/
noncomputable abbrev guide (l : Limits (Name S rho hn)) (s : Nat) (L : Look V (Name S rho hn)) :
    Guide (Name S rho hn) := byScore (fun _ A => A.ncard) Name.root l.cross l.stop s L

variable {T : Set (TBlock E S hn)}
  {l : Limits (Name S rho hn)}

/-- The children that a walk here may enter: those of today, but not a block of the current slot for
which too few votes count. -/
private theorem children (hs : Sees S rho hn Φ K) (hv : SameView s L W) (hr : Resolved Φ W)
    (hl : SameLimits Φ T l) {A : TBlock E S hn} (hA : A ∈ Φ.tree)
    (d : Name S rho hn) : d ∈ (guide l s L).children ⟨A.root⟩ ↔ ∃ B ∈ T, B.root = d.root ∧
      B.parent = some A.root ∧ (A ∈ Φ.viableHeads → (AC.voters W.votes).ncard <
        2 * AC.headScore (par E S hn) Φ W s B) := by
  have key {B : TBlock E S hn} (hB : B ∈ T) (hp : B.parent = some A.root) :
      ((⟨A.root⟩ : Name S rho hn) ∈ l.stop → (guide l s L).counts ⟨B.root⟩) ↔
        (A ∈ Φ.viableHeads → (AC.voters W.votes).ncard <
          2 * AC.headScore (par E S hn) Φ W s B) := by
    refine imp_congr (hl.stop A hA B hB hp) ?_
    change (heard L.all).ncard < 2 * Chain.score (fun _ A => A.ncard) s L ⟨B.root⟩ ↔ _
    rw [hv.heard_card, hv.score hs hr (hl.sub hB)]
  constructor
  · rintro ⟨hc, hd, h⟩
    obtain ⟨B, hB, e⟩ := (hl.cross d).1 hd
    obtain rfl : (⟨B.root⟩ : Name S rho hn) = d := Name.ext e
    have hp := (hs.covBy hA (hl.sub hB)).1 hc
    exact ⟨B, hB, rfl, hp, (key hB hp).1 h⟩
  · rintro ⟨B, hB, e, hp, h⟩
    obtain rfl : (⟨B.root⟩ : Name S rho hn) = d := Name.ext e
    exact ⟨(hs.covBy hA (hl.sub hB)).2 hp, (hl.cross _).2 ⟨B, hB, rfl⟩, (key hB hp).2 h⟩

/-- **Both walks go the same way.** Today's walk may take one step more: from a block where the walk
here ends, to a block of the current slot. -/
theorem walk (hs : Sees S rho hn Φ K) (hv : SameView s L W) (hr : Resolved Φ W)
    (hl : SameLimits Φ T l) {t : Time} (ht : (par E S hn).slot t = s + 1)
    (hslot : ∀ B ∈ Φ.tree, B.slot ≤ s + 1) {a : TBlock E S hn}
    (ha : a ∈ Φ.tree) {f : Nat} (hf : T.ncard ≤ f) :
    let H' := AC.ghost (par E S hn) T (AC.headScore (par E S hn) Φ W s)
      (AC.headEligible (par E S hn) Φ t W s) f a
    ∃ H ∈ Φ.tree, Relation.ReflTransGen (guide l s L).Step ⟨a.root⟩ ⟨H.root⟩ ∧
      (guide l s L).children ⟨H.root⟩ = ∅ ∧
        (H' = H ∧ (∀ B ∈ T, B.parent = some H.root → B.slot ≠ s + 1) ∨
          H' ∈ T ∧ H'.parent = some H.root ∧ H'.slot = s + 1) := by
  intro H'
  have hfin : T.Finite := hs.ok.finite.subset hl.sub
  have score_eq {B : TBlock E S hn} (hB : B ∈ T) : (guide l s L).score ⟨B.root⟩ =
      AC.headScore (par E S hn) Φ W s B := hv.score hs hr (hl.sub hB)
  -- one step
  have step {b C : TBlock E S hn} (hb : b ∈ Φ.tree)
      (hC : AC.IsBest (par E S hn) (AC.headScore (par E S hn) Φ W s)
        {B | B ∈ T ∧ B.parent = some b.root ∧ AC.headEligible (par E S hn) Φ t W s B} C) :
      (guide l s L).Step ⟨b.root⟩ ⟨C.root⟩ ∨
        (guide l s L).children ⟨b.root⟩ = ∅ ∧ C.slot = s + 1 := by
    obtain ⟨⟨hCT, hp, he⟩, hbest⟩ := hC
    by_cases hc : b ∈ Φ.viableHeads →
        (AC.voters W.votes).ncard < 2 * AC.headScore (par E S hn) Φ W s C
    · refine .inl ⟨(children hs hv hr hl hb _).2 ⟨C, hCT, rfl, hp, hc⟩, fun d hd hne => ?_⟩
      obtain ⟨B, hB, e, hpB, hB'⟩ := (children hs hv hr hl hb d).1 hd
      obtain rfl : (⟨B.root⟩ : Name S rho hn) = d := Name.ext e
      have hel : AC.headEligible (par E S hn) Φ t W s B := by
        by_cases hbv : b ∈ Φ.viableHeads
        · exact .inr (.inr (hB' hbv))
        · refine .inl fun ⟨X, hX, hpX⟩ => hbv ?_
          rwa [← hs.ok.coherent.1 (hs.ok.viableHeads_subset hX) hb
            (Option.some.inj (hpX.symm.trans hpB))]
      have := hbest B ⟨hB, hpB, hel⟩ fun e => hne (e ▸ rfl)
      rw [score_eq hB, score_eq hCT]
      exact this
    · push Not at hc
      obtain ⟨hbv, hlt⟩ := hc
      refine .inr ⟨Set.eq_empty_of_forall_notMem fun d hd => ?_, ?_⟩
      · obtain ⟨B, hB, -, hpB, hB'⟩ := (children hs hv hr hl hb d).1 hd
        have hB' := hB' hbv
        by_cases e : B = C
        · subst e; omega
        · have := hbest B ⟨hB, hpB, .inr (.inr hB')⟩ e
          omega
      · rcases he with he | he | he
        · exact absurd ⟨b, hbv, hp⟩ he
        · exact he.trans ht
        · omega
  -- all steps
  have walk : ∀ f,
      let b := AC.ghost (par E S hn) T (AC.headScore (par E S hn) Φ W s)
        (AC.headEligible (par E S hn) Φ t W s) f a
      b ∈ Φ.tree ∧ (Relation.ReflTransGen (guide l s L).Step ⟨a.root⟩ ⟨b.root⟩ ∨
        ∃ H ∈ Φ.tree, Relation.ReflTransGen (guide l s L).Step ⟨a.root⟩ ⟨H.root⟩ ∧
          (guide l s L).children ⟨H.root⟩ = ∅ ∧ b ∈ T ∧ b.parent = some H.root ∧
            b.slot = s + 1) := by
    intro f
    induction f with
    | zero => exact ⟨ha, .inl .refl⟩
    | succ f ih =>
      obtain ⟨hb, ih⟩ := ih
      generalize hbe : AC.ghost (par E S hn) T (AC.headScore (par E S hn) Φ W s)
        (AC.headEligible (par E S hn) Φ t W s) f a = b at hb ih
      by_cases hC : ∃ C, AC.IsBest (par E S hn) (AC.headScore (par E S hn) Φ W s)
          {B | B ∈ T ∧ B.parent = some b.root ∧ AC.headEligible (par E S hn) Φ t W s B} C
      · obtain ⟨C, hC⟩ := hC
        rw [AC.ghost_succ_of_best f a (hbe ▸ hC)]
        have hCT := hl.sub hC.1.1
        refine ⟨hCT, ?_⟩
        rcases ih with ih | ⟨-, -, -, -, -, -, h2⟩
        · rcases step hb hC with h | ⟨h, h1⟩
          · exact .inl (ih.tail h)
          · exact .inr ⟨b, hb, ih, h, hC.1.1, hC.1.2.1, h1⟩
        · have := hs.ok.coherent.2 b hb C hCT hC.1.2.1
          have := hslot C hCT
          omega
      · dsimp only
        rw [AC.ghost_fuel_stable (Nat.le_succ f) (hbe ▸ hC), hbe]
        exact ⟨hb, ih⟩
  -- the end
  obtain ⟨hb, h⟩ := walk f
  rcases h with h | ⟨H, hH, h, h0, h1⟩
  swap
  · exact ⟨H, hH, h, h0, .inr h1⟩
  have hstop := AC.ghost_stopped hs.ok.coherent hl.sub hfin (sc := AC.headScore (par E S hn) Φ W s)
    (el := AC.headEligible (par E S hn) Φ t W s) hf a
  have hno : ∀ B ∈ T, B.parent = some H'.root → ¬ AC.headEligible (par E S hn) Φ t W s B :=
    fun B hB hp he => hstop (AC.exists_isBest hs.ok (S := {B | B ∈ T ∧ B.parent = some H'.root ∧
      AC.headEligible (par E S hn) Φ t W s B}) (fun _ hX => hl.sub hX.1) ⟨B, hB, hp, he⟩ _)
  refine ⟨H', hb, h, Set.eq_empty_of_forall_notMem fun d hd => ?_,
    .inl ⟨rfl, fun B hB hp he => hno B hB hp (.inr (.inl (he.trans ht.symm)))⟩⟩
  obtain ⟨B, hB, -, hp, h'⟩ := (children hs hv hr hl hb d).1 hd
  by_cases hbv : H' ∈ Φ.viableHeads
  · exact hno B hB hp (.inr (.inr (h' hbv)))
  · refine hno B hB hp (.inl fun ⟨X, hX, hpX⟩ => hbv ?_)
    have e : X = H' := hs.ok.coherent.1 (hs.ok.viableHeads_subset hX) hb
      (Option.some.inj (hpX.symm.trans hp))
    exact e ▸ hX

omit [Fintype V] [DecidableEq V] [Ordered S rho hn] in
/-- A walk has one end. -/
theorem isEnd_iff {B : Type} [PartialOrder B] {g : Guide B} {start : Set B} {a H : B}
    (ha : IsGreatest start a) (h : Relation.ReflTransGen g.Step a H) (h0 : g.children H = ∅)
    (X : B) : g.IsEnd start X ↔ X = H := by
  have hu : Relator.RightUnique g.Step := by
    intro a b c hb hc
    by_contra hne
    have h1 := hb.2 c hc.1 (Ne.symm hne)
    have h2 := hc.2 b hb.1 hne
    omega
  constructor
  · rintro ⟨a', ha', h', h0'⟩
    obtain rfl := ha.unique ha'
    rcases Relation.ReflTransGen.total_of_right_unique hu h h' with e | e
    · rcases Relation.ReflTransGen.cases_head e with e | ⟨b, hb, -⟩
      · exact e.symm
      · exact absurd hb.1 (h0 ▸ Set.notMem_empty b)
    · rcases Relation.ReflTransGen.cases_head e with e | ⟨b, hb, -⟩
      · exact e
      · exact absurd hb.1 (h0' ▸ Set.notMem_empty b)
  · rintro rfl
    exact ⟨a, ha, h, h0⟩

end Walk

/-! ## Where the walks start -/

section Locks

variable {c Y η : Time} {n : NodeState (goldilocksNode (par E S hn))}
  {m : TodayCalls.State (protocol S rho hn c Y η on)} {s : Nat} {t : Time}

omit [Ordered S rho hn] in
/-- A lock that is not expired binds the vote. Without optimistic confirmation it has to be of an
earlier slot. -/
theorem binds_of [Ordered S rho hn] {H : Node.LockState (Name S rho hn)} {i : Nat}
    {L : Chain.Lock (Name S rho hn)} (hi : on = false → i < s) (hL : (i, L) ∈ H.locks)
    (hl : s < L.last) : L.block ∈ (protocol S rho hn c Y η on).keeper.binds H s := by
  cases on with
  | false => exact ⟨L, ⟨i, hi rfl, hL, hl⟩, rfl⟩
  | true => exact ⟨i, L, hL, hl, rfl⟩

omit [Ordered S rho hn] in
/-- And no other lock does. -/
theorem binds_from [Ordered S rho hn] {H : Node.LockState (Name S rho hn)} {X : Name S rho hn}
    (h : X ∈ (protocol S rho hn c Y η on).keeper.binds H s) :
    ∃ i L, (i, L) ∈ H.locks ∧ s < L.last ∧ L.block = X := by
  cases on with
  | false =>
    obtain ⟨L, ⟨i, -, h1, h2⟩, h3⟩ := h
    exact ⟨i, L, h1, h2, h3⟩
  | true => exact h

/-- **The locks have been moved for the vote in slot `s + 1`**, on both sides: today they are on
blocks where they can stay, and here none is off the chain of the root. Without optimistic
confirmation all are of slots before `s`. -/
structure Settled (s : Nat) (n : NodeState (goldilocksNode (par E S hn)))
    (m : TodayCalls.State (protocol S rho hn c Y η on)) : Prop where
  today : ∀ l ∈ n.ac.locks, (on = false → l.slot < s) ∧
    ∃ B ∈ n.fg.toFrame.tree, B.root = l.block ∧ n.fg.toFrame.AncestorCandidate B
  here : ∀ i L, (i, L) ∈ Node.LockState.locks m.locks → OneChain m.known.root L.block
  chain : ∀ t, ∀ B ∈ AC.liveLockBlocks (par E S hn) n.ac.locks n.fg.toFrame t,
    ∀ C ∈ AC.liveLockBlocks (par E S hn) n.ac.locks n.fg.toFrame t,
      Goldilocks.Compatible n.fg.toFrame.tree B C

/-- **Both walks start at the same block.** -/
theorem start (hs : Sees S rho hn n.fg.toFrame m.known) (hm : Settled s n m) {T : Nat}
    (h : SameLocks c Y η n T m) (hT : (T - 1) / 4 ≤ s + 1)
    (ht : (par E S hn).slot t = s + 1) :
    IsGreatest (insert m.known.root ((protocol S rho hn c Y η on).keeper.binds m.locks s))
      ⟨(AC.getAnchor (par E S hn) n.ac n.fg.toFrame t).root⟩ := by
  obtain ⟨hat, hanc⟩ := AC.anc_getAnchor hs.ok (hm.chain t)
  have hroot : m.known.root ≤ ⟨(AC.getAnchor (par E S hn) n.ac n.fg.toFrame t).root⟩ :=
    ((hs.chains _).2 ⟨_, hat, rfl⟩).2
  -- today's locks that are not expired are live where they are
  have live {l : AC.Lock} (hl : l ∈ n.ac.locks) (he : s + 1 ≤ l.expiry) :
      (⟨l.block⟩ : Name S rho hn) ≤ ⟨(AC.getAnchor (par E S hn) n.ac n.fg.toFrame t).root⟩ := by
    obtain ⟨-, B, hB, e, hc⟩ := hm.today l hl
    have hlive : B ∈ AC.liveLockBlocks (par E S hn) n.ac.locks n.fg.toFrame t :=
      ⟨hB, l, ⟨l, hl, B, hB, e, ht.trans_le he,
        by rw [Frame.viableAncestor_self_of_candidate hs.ok hc, e]⟩, e.symm⟩
    rw [← e]
    exact (hs.le B hB _ hat).2 (hanc B (.inl hlive))
  constructor
  · rcases AC.getAnchor_mem_union (Φ := n.fg.toFrame) n.ac t with hX | hX
    · obtain ⟨-, _, ⟨l, hl, B, hB, e, he, rfl⟩, e'⟩ := hX
      obtain ⟨hi, B', hB', hr, hc⟩ := hm.today l hl
      obtain rfl := hs.ok.coherent.1 hB' hB (hr.trans e.symm)
      rw [Frame.viableAncestor_self_of_candidate hs.ok hc] at e'
      have hle : s + 1 ≤ l.expiry := ht.symm.trans_le he
      change B'.root = _ at e'
      rw [← e'] at hroot ⊢
      by_cases hbot : (⟨B'.root⟩ : Name S rho hn) = ⊥
      · exact .inl (le_antisymm (hbot ▸ bot_le) hroot)
      right
      obtain ⟨b, i, f, x⟩ := l
      obtain rfl : B'.root = b := e
      cases f with
      | true =>
        exact binds_of (L := ⟨"fast", ⟨B'.root⟩, x⟩) hi ((h.fast i ⟨"fast", ⟨B'.root⟩, x⟩ hroot
          (hT.trans hle) rfl).2 hl) hle
      | false =>
        obtain ⟨L, hL, hk, rfl, hC⟩ := (h.slow i x _ hbot hroot (hT.trans hle)).2
          ⟨⟨B'.root⟩, le_rfl, hl⟩
        refine (le_antisymm ?_ hC : L.block = _) ▸ binds_of hi hL hle
        obtain ⟨D, hD, hD'⟩ := (h.slow i L.last L.block (fun e => hbot (le_bot_iff.1 (e ▸ hC)))
          (hroot.trans hC) (hT.trans hle)).1 ⟨L, hL, hk, rfl, le_rfl⟩
        exact e' ▸ hD.trans (live hD' hle)
    · rw [Set.mem_singleton_iff.1 hX]
      exact .inl hs.root.symm
  · rintro _ (rfl | hX)
    · exact hroot
    obtain ⟨i, L, hL, he, rfl⟩ := binds_from hX
    rcases hm.here i L hL with hr | hr
    swap
    · exact hr.trans hroot
    rcases (h.passed i L hL).1 with hk | hk | hk
    · exact live ((h.fast i L hr (hT.trans he) hk).1 hL) he
    · by_cases hbot : L.block = ⊥
      · exact hbot ▸ bot_le
      obtain ⟨D, hD, hD'⟩ := (h.slow i L.last L.block hbot hr (hT.trans he)).1
        ⟨L, hL, hk, rfl, le_rfl⟩
      exact hD.trans (live hD' he)
    · exact hk.le.trans hroot

end Locks

/-! ## Heads -/

section Heads

variable {c Y η : Time} {n : NodeState (goldilocksNode (par E S hn))}
  {m : TodayCalls.State (protocol S rho hn c Y η on)} {s : Nat} {t : Time}

omit [Ordered S rho hn] [DecidableEq V] in
/-- The votes that support a block in a view of today's node have their blocks in the frame. -/
theorem resolved_voteView (A : AC.ACState (par E S hn).n) (Φ : TFrame E S hn) (s : Int)
    (x : AC.ETime) : Resolved Φ (AC.voteView A Φ s x) := by
  intro y hy
  have hy : AC.resolutionTime A Φ y < x := by
    simpa using (List.mem_filter.1 (show y ∈ (AC.voteViewList A Φ s x).2 from hy)).2
  unfold AC.resolutionTime at hy
  cases h : AC.lookup Φ y.head with
  | none => rw [h] at hy; exact absurd hy not_top_lt
  | some H =>
    unfold AC.lookup at h
    split_ifs at h with hd
    exact hd

omit [Ordered S rho hn] [DecidableEq V] in
theorem resolved_merged (A : AC.ACState (par E S hn).n) (Φ : TFrame E S hn) (s : Nat) :
    Resolved Φ (AC.mergedVoteView (par E S hn) A Φ s) := by
  rintro y (hy | ⟨-, -, -, -, H, hH, e, -⟩)
  · exact resolved_voteView _ _ _ _ y hy
  · exact ⟨H, hH, e⟩

/-- The limits of a node allow what today's viable tree allows. -/
theorem limits_same {Φ : TFrame E S hn} {K : Known (Name S rho hn)} (hs : Sees S rho hn Φ K) :
    SameLimits Φ (Φ.viableTree Φ.tree) (K.limits (text S rho hn).record) where
  sub _ hB := hB.1
  cross a := by
    constructor
    · rintro ⟨hK, X, hX, haX⟩
      obtain ⟨W, hW, e⟩ := (hs.stop X).1 hX
      obtain rfl : (⟨W.root⟩ : Name S rho hn) = X := Name.ext e
      have hWt := hs.ok.viableHeads_subset hW
      obtain ⟨A, hA, e⟩ := hs.below hWt hK haX
      obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext e
      exact ⟨A, ⟨hA, hs.ok.rooted.2 A hA, W, hWt, hW, (hs.le A hA W hWt).1 haX⟩, rfl⟩
    · rintro ⟨A, ⟨hA, -, W, hWt, hW, hAW⟩, e⟩
      obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext e
      exact ⟨((hs.chains _).2 ⟨A, hA, rfl⟩).2, ⟨W.root⟩, (hs.stop _).2 ⟨W, hW, rfl⟩,
        (hs.le A hA W hWt).2 hAW⟩
  stop A hA _ _ _ := by
    refine (hs.stop _).trans ⟨fun ⟨W, hW, e⟩ => ?_, fun h => ⟨A, h, rfl⟩⟩
    exact hs.ok.coherent.1 (hs.ok.viableHeads_subset hW) hA e ▸ hW

/-- A node got a block no earlier than its parent. -/
@[expose] def StampsGrow (A : AC.ACState (par E S hn).n) (Φ : TFrame E S hn) : Prop :=
  ∀ B ∈ Φ.tree, ∀ X ∈ Φ.tree, B.parent = some X.root → A.blockStamp X.root ≤ A.blockStamp B.root

/-- So they do inside a vote domain that is the same on both sides. -/
theorem inside_same {Φ : TFrame E S hn} {K : Known (Name S rho hn)} (hs : Sees S rho hn Φ K)
    {A₀ : AC.ACState (par E S hn).n} {s : Nat} {D : Set (Name S rho hn)}
    (hD : ∀ B ∈ Φ.tree, (⟨B.root⟩ : Name S rho hn) ∈ D ↔
      B ∈ AC.voterBlockTree (par E S hn) A₀ Φ s)
    (hst : StampsGrow A₀ Φ) :
    SameLimits Φ (Φ.viableTree (AC.voteDomain (par E S hn) A₀ Φ s))
      ((K.limits (text S rho hn).record).inside D) := by
  have hc : ∀ B ∈ AC.voterBlockTree (par E S hn) A₀ Φ s, ∀ X, Φ.Anc X B →
      X ∈ AC.voterBlockTree (par E S hn) A₀ Φ s := by
    intro B hB X hX
    have hle : A₀.blockStamp X.root ≤ A₀.blockStamp B.root := by
      clear hB
      induction hX with
      | refl => exact le_rfl
      | tail _ hp ih => exact ih.trans (hst _ hp.2.1 _ hp.1 hp.2.2)
    exact ⟨AC.mem_of_anc hX hB.1, hB.2.imp hle.trans_lt
      fun ⟨P, hP, hPs, hBP⟩ => ⟨P, hP, hPs, hX.trans hBP⟩⟩
  have hdom : (Φ.viableTree (AC.voterBlockTree (par E S hn) A₀ Φ s)).Nonempty ↔
      ∃ X ∈ (K.limits (text S rho hn).record).stop, X ∈ D := by
    constructor
    · rintro ⟨-, -, -, W, hW, hWv, -⟩
      exact ⟨⟨W.root⟩, (hs.stop _).2 ⟨W, hWv, rfl⟩, (hD W hW.1).2 hW⟩
    · rintro ⟨X, hX, hXD⟩
      obtain ⟨W, hW, e⟩ := (hs.stop X).1 hX
      obtain rfl : (⟨W.root⟩ : Name S rho hn) = X := Name.ext e
      have hWt := hs.ok.viableHeads_subset hW
      have := (hD W hWt).1 hXD
      exact ⟨W, this, hs.ok.rooted.2 W hWt, W, this, hW, .refl⟩
  have hmem {B : TBlock E S hn} (hB : B ∈ Φ.tree) :
      B ∈ AC.voteDomain (par E S hn) A₀ Φ s ↔
        ((∃ X ∈ (K.limits (text S rho hn).record).stop, X ∈ D) →
          (⟨B.root⟩ : Name S rho hn) ∈ D) := by
    rw [hD B hB, ← hdom]
    constructor
    · rintro (h | h) h'
      · exact h.1
      · exact absurd h' h.2
    · intro h
      by_cases h' : (Φ.viableTree (AC.voterBlockTree (par E S hn) A₀ Φ s)).Nonempty
      · exact .inl ⟨h h', h'⟩
      · exact .inr ⟨hB, h'⟩
  have hsub {B : TBlock E S hn} (hB : B ∈ AC.voteDomain (par E S hn) A₀ Φ s) : B ∈ Φ.tree :=
    hB.elim (fun h => h.1.1) fun h => h.1
  have hdown {A B : TBlock E S hn} (hB : B ∈ AC.voteDomain (par E S hn) A₀ Φ s)
      (hAB : Φ.Anc A B) : A ∈ AC.voteDomain (par E S hn) A₀ Φ s :=
    hB.imp (fun h => ⟨hc B h.1 A hAB, h.2⟩) fun h => ⟨AC.mem_of_anc hAB h.1, h.2⟩
  have hfull := limits_same hs
  refine ⟨fun B hB => hsub hB.1, fun a => ?_, fun A hA B hB hp => ?_⟩
  · constructor
    · rintro ⟨hK, X, ⟨hX, hXD⟩, haX⟩
      obtain ⟨W, hW, e⟩ := (hs.stop X).1 hX
      obtain rfl : (⟨W.root⟩ : Name S rho hn) = X := Name.ext e
      have hWt := hs.ok.viableHeads_subset hW
      have hWD := (hmem hWt).2 hXD
      obtain ⟨A, hA, e⟩ := hs.below hWt hK haX
      obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext e
      have hAW := (hs.le A hA W hWt).1 haX
      exact ⟨A, ⟨hdown hWD hAW, hs.ok.rooted.2 A hA, W, hWD, hW, hAW⟩, rfl⟩
    · rintro ⟨A, ⟨hA, -, W, hWD, hW, hAW⟩, e⟩
      obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext e
      exact ⟨((hs.chains _).2 ⟨A, hsub hA, rfl⟩).2, ⟨W.root⟩,
        ⟨(hs.stop _).2 ⟨W, hW, rfl⟩, (hmem (hsub hWD)).1 hWD⟩,
        (hs.le A (hsub hA) W (hsub hWD)).2 hAW⟩
  · have hAD := hdown hB.1 (.single ⟨hA, hsub hB.1, hp⟩)
    constructor
    · rintro ⟨h, -⟩
      obtain ⟨W, hW, e⟩ := (hs.stop _).1 h
      exact hs.ok.coherent.1 (hs.ok.viableHeads_subset hW) hA e ▸ hW
    · exact fun h => ⟨(hs.stop _).2 ⟨A, h, rfl⟩, (hmem hA).1 hAD⟩

/-- **The proposer's head.** No block of its own slot is in its tree yet. -/
theorem proposer_head (hs : Sees S rho hn n.fg.toFrame m.known) (hm : Settled s n m) {T : Nat}
    (h : SameLocks c Y η n T m) (hT : (T - 1) / 4 ≤ s + 1) (ht : (par E S hn).slot t = s + 1)
    {L : Look V (Name S rho hn)} {W : AC.View (par E S hn).n} (hv : SameView s L W)
    (hr : Resolved n.fg.toFrame W) (hslot : ∀ B ∈ n.fg.toFrame.tree, B.slot ≤ s)
    (X : Name S rho hn) :
    TodayCalls.State.IsHead (protocol S rho hn c Y η on) m.limits s
        ((protocol S rho hn c Y η on).keeper.binds m.locks s) L X ↔
      X = ⟨(AC.getHead (par E S hn) n.ac n.fg.toFrame t
        (n.fg.toFrame.viableTree n.fg.toFrame.tree) W s).root⟩ := by
  have hl := limits_same hs
  obtain ⟨H, -, hw, h0, h' | h'⟩ := walk hs hv hr hl ht (fun B hB => (hslot B hB).trans (by omega))
    (AC.getAnchor_mem hs.ok.rooted.1 n.ac t) (Set.ncard_le_ncard hl.sub hs.ok.finite)
  · refine (isEnd_iff (start hs hm h hT ht) hw h0 X).trans ?_
    unfold AC.getHead
    rw [h'.1]
  · have := hslot _ (hl.sub h'.1)
    have := h'.2.2
    omega

omit [Ordered S rho hn] in
/-- What a block says as a proposal. -/
theorem proposal_eq (hc : Clean S rho on) {B : TBlock E S hn} (hB : B ∈ held S rho hn) :
    (text S rho hn).slot ⟨B.root⟩ = B.slot ∧ (proposal S rho hn ⟨B.root⟩).block = ⟨B.root⟩ ∧
      (proposal S rho hn ⟨B.root⟩).parent = ⟨B.parent.getD S.genesisRoot⟩ := by
  have hex : ∃ A, Is S rho hn ⟨B.root⟩ A := ⟨B, hB, rfl⟩
  have e : hex.choose = B := (coherent hc).1 hex.choose_spec.1 hB hex.choose_spec.2
  refine ⟨(dite_eq_left hex).trans (by rw [e]), ?_, ?_⟩ <;> unfold proposal <;>
    rw [dite_eq_left hex]
  rw [e]

/-- **The proposals that a voter may vote for** are the blocks of its slot that today's walk may
enter. -/
theorem open_iff (hc : Clean S rho on) (hs : Sees S rho hn n.fg.toFrame m.known)
    {T : Set (TBlock E S hn)} (hl : SameLimits n.fg.toFrame T (m.limits.inside (m.domain s)))
    (Q : Proposal V (Name S rho hn)) :
    Q ∈ m.open' s ↔ ∃ B ∈ T, B.slot = s + 1 ∧ Q = proposal S rho hn ⟨B.root⟩ := by
  constructor
  · rintro ⟨⟨b, ⟨hb, hK, hsl⟩, rfl⟩, hx⟩
    obtain ⟨B, hB, e⟩ := (hs.chains b).1 ⟨hb, hK⟩
    obtain rfl : (⟨B.root⟩ : Name S rho hn) = b := Name.ext e
    obtain ⟨h1, h2, -⟩ := proposal_eq hc (hs.held hB)
    change (proposal S rho hn ⟨B.root⟩).block ∈ _ at hx
    rw [h2, hl.cross] at hx
    obtain ⟨X, hX, e⟩ := hx
    obtain rfl := hs.ok.coherent.1 (hl.sub hX) hB e
    exact ⟨X, hX, h1.symm.trans hsl, rfl⟩
  · rintro ⟨B, hB, hsl, rfl⟩
    obtain ⟨h1, h2, -⟩ := proposal_eq hc (hs.held (hl.sub hB))
    obtain ⟨hb, hK⟩ := (hs.chains ⟨B.root⟩).2 ⟨B, hl.sub hB, rfl⟩
    refine ⟨⟨_, ⟨hb, hK, h1.trans hsl⟩, rfl⟩, ?_⟩
    rw [h2, hl.cross]
    exact ⟨B, hB, rfl⟩

/-- To settle a vote moves the locks only. So the proposals that a voter may vote for are the same
before it (`State.tryEarly` reads them there). -/
theorem open_settle : (m.settle s).open' s = m.open' s := rfl

/-- **The voter's head.** A voter here has one head, and may vote for today's. Today's head is a
block of the current slot exactly if the voter here votes for a proposal, which is when both may go
early. -/
theorem voter_head (hc : Clean S rho on) (hs : Sees S rho hn n.fg.toFrame m.known)
    (hm : Settled s n m) {T : Nat} (h : SameLocks c Y η n T m) (hT : (T - 1) / 4 ≤ s + 1)
    (ht : (par E S hn).slot t = s + 1) {W : AC.View (par E S hn).n}
    (hv : SameView s (m.view s) W) (hr : Resolved n.fg.toFrame W)
    (hslot : ∀ B ∈ n.fg.toFrame.tree, B.slot ≤ s + 1)
    (hD : ∀ B ∈ n.fg.toFrame.tree, (⟨B.root⟩ : Name S rho hn) ∈ m.domain s ↔
      B ∈ AC.voterBlockTree (par E S hn) n.ac n.fg.toFrame (s + 1))
    (hst : StampsGrow n.ac n.fg.toFrame) :
    let H' := AC.getHead (par E S hn) n.ac n.fg.toFrame t
      (n.fg.toFrame.viableTree (AC.voteDomain (par E S hn) n.ac n.fg.toFrame (s + 1))) W s
    (∃ H, ∀ X, m.IsVoteHead s X ↔ X = H) ∧ (∀ v, m.MayVote v s ⟨H'.root⟩) ∧
      ((∃ Q ∈ m.open' s, ∃ H, m.IsVoteHead s H ∧ (Q.parent = H ∨ Q.block = H)) ↔
        H'.slot = s + 1) := by
  intro H'
  have hl := inside_same hs hD hst
  have ha := AC.getAnchor_mem hs.ok.rooted.1 n.ac t
  obtain ⟨H, hH, hw, h0, h'⟩ := walk hs hv hr hl ht hslot ha
    (Set.ncard_le_ncard hl.sub hs.ok.finite)
  change H' = H ∧ _ ∨ H' ∈ _ ∧ H'.parent = _ ∧ H'.slot = _ at h'
  have hiff : ∀ X, m.IsVoteHead s X ↔ X = ⟨H.root⟩ :=
    fun X => isEnd_iff (start hs hm h hT ht) hw h0 X
  have hopen := open_iff hc hs hl
  -- a proposal on this head is a child of today's
  have hpar {B : TBlock E S hn}
      (hB : B ∈ n.fg.toFrame.viableTree (AC.voteDomain (par E S hn) n.ac n.fg.toFrame (s + 1)))
      (hsl : B.slot = s + 1) (e : (proposal S rho hn ⟨B.root⟩).parent = ⟨H.root⟩) :
      B.parent = some H.root := by
    rw [(proposal_eq hc (hs.held (hl.sub hB))).2.2] at e
    have e := congrArg Name.root e
    cases hp : B.parent with
    | none => have := hs.genesis B (hl.sub hB) hp; omega
    | some r => rw [hp] at e; exact congrArg some e
  refine ⟨⟨_, hiff⟩, fun v => ⟨_, (hiff _).2 rfl, ?_⟩, ?_⟩
  · rcases h' with ⟨e, hno⟩ | ⟨hT', hp, hsl⟩
    · refine .inr ⟨fun Q hQ e' => ?_, by rw [e]⟩
      obtain ⟨B, hB, hsl, rfl⟩ := (hopen Q).1 hQ
      exact hno B hB (hpar hB hsl e') hsl
    · obtain ⟨-, h2, h3⟩ := proposal_eq hc (hs.held (hl.sub hT'))
      exact .inl ⟨_, (hopen _).2 ⟨H', hT', hsl, rfl⟩, h3.trans (by rw [hp]; rfl), h2.symm⟩
  · constructor
    · rintro ⟨Q, hQ, X, hX, e⟩
      obtain rfl := (hiff X).1 hX
      obtain ⟨B, hB, hsl, rfl⟩ := (hopen Q).1 hQ
      rcases h' with ⟨eH, hno⟩ | ⟨-, -, h'⟩
      swap
      · exact h'
      rcases e with e | e
      · exact absurd hsl (hno B hB (hpar hB hsl e))
      · rw [(proposal_eq hc (hs.held (hl.sub hB))).2.1] at e
        rw [eH, ← hs.ok.coherent.1 (hl.sub hB) hH (congrArg Name.root e), hsl]
    · intro hsl
      rcases h' with ⟨e, -⟩ | ⟨hT', hp, -⟩
      swap
      · obtain ⟨-, -, h3⟩ := proposal_eq hc (hs.held (hl.sub hT'))
        exact ⟨_, (hopen _).2 ⟨H', hT', hsl, rfl⟩, _, (hiff _).2 rfl,
          .inl (h3.trans (by rw [hp]; rfl))⟩
      -- a head of the current slot is viable: nothing lies above it
      have hHT : H ∈ n.fg.toFrame.viableTree
          (AC.voteDomain (par E S hn) n.ac n.fg.toFrame (s + 1)) := by
        rcases Relation.ReflTransGen.cases_tail hw with e' | ⟨x, -, hx⟩
        · obtain ⟨-, hF, X, hX, hXv, hHX⟩ : H ∈ n.fg.toFrame.viableTree n.fg.toFrame.tree :=
            hs.ok.coherent.1 hH ha (congrArg Name.root e') ▸
              AC.getAnchor_viable hs.ok hs.viable n.ac t
          obtain rfl : H = X := by
            by_contra hn'
            have := (hHX.slot_le hs.ok.coherent).2 hn'
            have := hslot X hX
            rw [← e] at *
            omega
          have hb : H ∈ AC.voterBlockTree (par E S hn) n.ac n.fg.toFrame (s + 1) :=
            ⟨hH, .inr ⟨H, hH, e ▸ hsl, .refl⟩⟩
          exact ⟨.inl ⟨hb, H, hb, hF, H, hb, hXv, .refl⟩, hF, H,
            .inl ⟨hb, H, hb, hF, H, hb, hXv, .refl⟩, hXv, .refl⟩
        · obtain ⟨B, hB, e'⟩ := (hl.cross _).1 hx.1.2.1
          exact hs.ok.coherent.1 (hl.sub hB) hH e' ▸ hB
      exact ⟨_, (hopen _).2 ⟨H, hHT, e ▸ hsl, rfl⟩, _, (hiff _).2 rfl,
        .inr (proposal_eq hc (hs.held hH)).2.1⟩

end Heads

end Consensus.Layers.Slots.TodayRun
end
