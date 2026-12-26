module
public import ConsensusLeanTest.Layers.Slots.TodayRunBlocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.Claims
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.StatementsBundle
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Groups
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Trace
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Groups
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # What a node knows of finality, in the engine and here

`SameKnown` holds at the start (`known_start`) and survives every call: a block that the engine
accepts (`known_block`), any other call (`known_other`) and the tick (`known_tick`). The three have
the form of the clauses of `CallsAgree`, but need `SameKnown` only.

A block that the engine accepts is not refused here (`not_refuses`), and `learn` then does what
today's `fg_on_block` does (`known_learn`). For this, `stop_iff` says that the blocks where the head
may stop are today's viable blocks at or above the root. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Goldilocks.Store ProtocolBlocks

/-! ## Today's handler -/

section Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st st' : Store P ACP}
  {B : NodeBlock P ACP}

open Classical in
/-- `update_finality`, written out for a state that holds the two blocks. -/
private theorem _root_.Consensus.Goldilocks.Store.updateFinality_eq (st : Store P ACP)
    (σ : FG.ChainState P.n) {X Y : NodeBlock P ACP} (hX : st.blocks σ.J = some X)
    (hY : st.blocks σ.F = some Y) :
    let s := st.updateFinality σ
    let p := st.Anc st.F X ∧ LexLt (st.hj, st.J.root) (σ.hj, σ.J)
    let q := st.Anc st.F Y ∧ st.F ≠ Y ∧ s.Anc Y s.J ∧ s.HasViableDescendant Y
    (p → s.J = X ∧ s.hj = σ.hj) ∧ (¬ p → s.J = st.J ∧ s.hj = st.hj) ∧
      (q → s.F = Y) ∧ (¬ q → s.F = st.F) := by
  intro s p
  have key : ∃ s₂ : Store P ACP, s₂.blocks = st.blocks ∧ s₂.F = st.F ∧
      (p → s₂.J = X ∧ s₂.hj = σ.hj) ∧ (¬ p → s₂.J = st.J ∧ s₂.hj = st.hj) ∧
      s = match s₂.blocks σ.F with
        | some X => if s₂.Anc s₂.F X ∧ s₂.F ≠ X ∧ s₂.Anc X s₂.J ∧ s₂.HasViableDescendant X
            then { s₂ with F := X } else s₂
        | none => s₂ := by
    refine ⟨_, ?_, ?_, ?_, ?_, rfl⟩ <;> dsimp only <;> rw [hX] <;> dsimp only <;>
      split_ifs with h
    · rfl
    · rfl
    · rfl
    · rfl
    · exact fun _ => ⟨rfl, rfl⟩
    · exact fun hp => absurd hp h
    · exact fun hp => absurd h hp
    · exact fun _ => ⟨rfl, rfl⟩
  obtain ⟨s₂, hb, hF, hJ, hj, e⟩ := key
  have hA : s₂.Anc = st.Anc := by unfold Store.Anc tree; rw [hb]
  have hY' : s₂.blocks σ.F = some Y := hb ▸ hY
  rw [hY'] at e
  dsimp only at e
  rw [hF, congrFun (congrFun hA _) _] at e
  by_cases h : st.Anc st.F Y ∧ st.F ≠ Y ∧ s₂.Anc Y s₂.J ∧ s₂.HasViableDescendant Y
  · rw [ite_eq_left h] at e
    rw [e]
    exact ⟨hJ, hj, fun _ => rfl, fun hq => absurd h hq⟩
  · rw [ite_eq_right h] at e
    rw [e]
    exact ⟨hJ, hj, fun hq => absurd hq h, fun _ => hF⟩

/-- **What accepting a block does**, read in the state after it. `X` and `Y` are the blocks that the
chain of `B` has justified and finalized last. -/
private theorem accept_eq (hr : st.Reachable acp₀) (h : st.onBlock B = some st') :
    st'.tree = insert B st.tree ∧ st.blocks B.root = none ∧ st'.Anc st.F B ∧
      ∃ X ∈ st'.tree, ∃ Y ∈ st'.tree, X.root = (st'.σ B.root).J ∧ Y.root = (st'.σ B.root).F ∧
        let p := st'.Anc st.F X ∧ LexLt (st.hj, st.J.root) ((st'.σ B.root).hj, X.root)
        let q := st'.Anc st.F Y ∧ st.F ≠ Y ∧ st'.Anc Y st'.J ∧ st'.HasViableDescendant Y
        (p → st'.J = X ∧ st'.hj = (st'.σ B.root).hj) ∧ (¬ p → st'.J = st.J ∧ st'.hj = st.hj) ∧
          (q → st'.F = Y) ∧ (¬ q → st'.F = st.F) := by
  have hr' : st'.Reachable acp₀ := hr.tail (.inl ⟨B, h⟩)
  have ht := (tree_grows P ACP acp₀ st hr).1 B st' h
  obtain ⟨-, ⟨Y, hY, hYr, -⟩, ⟨X, hX, hXr, -⟩⟩ :=
    entry_state_of_source P ACP acp₀ st' hr' B (ht ▸ .inl rfl)
  obtain ⟨pr, σ', -, hnew, -, hF, -, e⟩ := onBlock_eq_some h
  rw [← ht] at hF
  refine ⟨ht, hnew, hF, X, hX, Y, hY, hXr, hYr, ?_⟩
  generalize hs : ({ st with
    blocks := Function.update st.blocks B.root (some B)
    σ := Function.update st.σ B.root σ' } : Store P ACP) = s at e
  obtain ⟨atts, he⟩ := addAtts_eq (s.updateFinality σ') B.fgPayload
  obtain ⟨hb, hσ, -⟩ := s.updateFinality_spec σ'
  rw [he] at e
  have hb' : st'.blocks = s.blocks := by rw [e]; exact hb
  have hσ' : st'.σ B.root = σ' := by
    rw [e]
    change (s.updateFinality σ').σ B.root = σ'
    rw [hσ, ← hs]
    exact Function.update_self ..
  have hA : s.Anc = st'.Anc := by unfold Store.Anc tree; rw [hb']
  rw [hσ'] at hXr hYr ⊢
  have key := s.updateFinality_eq σ' (X := X) (Y := Y)
    (by rw [← hb', ← hXr]; exact hX) (by rw [← hb', ← hYr]; exact hY)
  rw [hA, ← hXr] at key
  subst hs
  rw [e] at key ⊢
  exact key

private theorem hj_lt (hr : st.Reachable acp₀) : st.hj < st.hmax := by
  obtain ⟨-, -, -, ⟨A, hA, -, hj⟩, hmax, -⟩ := cache_invariants _ _ _ _ hr
  obtain ⟨-, -, h, -⟩ := FG.chain_invariants _ _ _ (held_certified hr hA).1
  exact hj ▸ h.trans_le (hmax A hA)

private theorem J_root (hr : st.Reachable acp₀) (h0 : st.hj = 0) : st.J.root = P.genesisRoot := by
  obtain ⟨-, -, -, ⟨A, hA, hJ, hj⟩, -⟩ := cache_invariants _ _ _ _ hr
  exact hJ.symm.trans
    ((FG.chain_invariants _ _ _ (held_certified hr hA).1).2.2.2.1 (hj.trans h0))

end Store

/-! ## Names of the blocks of a store -/

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

section Names

variable [Ordered S rho hn] {st : Store (params (E := E) S hn).toParams (AC.Payload _)}

/-- The names of the blocks of a store say what the store does. -/
private structure Named (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn]
    (st : Store (params (E := E) S hn).toParams (AC.Payload _)) : Prop where
  reachable : st.Reachable (goldilocksNode (params (E := E) S hn)).genesisPayload
  below : ∀ B ∈ st.tree, ∀ a : Name S rho hn, a ≤ ⟨B.root⟩ ↔
    ∃ A ∈ st.tree, A.root = a.root ∧ st.Anc A B
  chain : ∀ A ∈ st.tree, chain S rho hn ⟨A.root⟩ = st.σ A.root

private theorem named (hc : Clean S rho on) {y : Fin (Fintype.card V)} {i : Nat} {t : Time}
    (h0 : 0 ≤ t) (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t)
    (h2 : y ∈ honestKeysAt S rho t) : Named S rho hn ((simTraceAt S rho hn).state y i).fg :=
  ⟨reachable hc h0 h1 h2, fun _ hB _ => below_iff hc h0 h1 h2 hB,
    fun _ hA => chain_eq hc h0 h1 h2 hA⟩

private theorem Named.inj (h : Named S rho hn st) {A B : Blk (params (E := E) S hn)}
    (hA : A ∈ st.tree) (hB : B ∈ st.tree) (e : A.root = B.root) : A = B :=
  (accepted_tree _ _ _ _ h.reachable).2.1.1 hA hB e

private theorem Named.le (h : Named S rho hn st) {A B : Blk (params (E := E) S hn)}
    (hA : A ∈ st.tree) (hB : B ∈ st.tree) :
    (⟨A.root⟩ : Name S rho hn) ≤ ⟨B.root⟩ ↔ st.Anc A B := by
  refine (h.below B hB _).trans ⟨?_, fun hAB => ⟨A, hA, rfl, hAB⟩⟩
  rintro ⟨A', hA', e, hAB⟩
  exact h.inj hA' hA e ▸ hAB

private theorem Named.height (h : Named S rho hn st) {A : Blk (params (E := E) S hn)}
    (hA : A ∈ st.tree) : (text S rho hn).record.height ⟨A.root⟩ = (st.σ A.root).h := by
  change (TodayRun.chain S rho hn _).h = _
  rw [h.chain A hA]

/-- Only genesis is below genesis. -/
private theorem Named.genesis (h : Named S rho hn st) {A B : Blk (params (E := E) S hn)}
    (hA : A ∈ st.tree) (hB : B ∈ st.tree) (e : B.root = S.genesisRoot) (hAB : st.Anc A B) :
    A = B := by
  obtain ⟨-, ht, hg, hall⟩ := accepted_tree _ _ _ _ h.reachable
  obtain rfl := h.inj hB hg e
  exact Anc.antisymm ht hAB (hall A hA)

/-- The justified pair of a store, in names. -/
private noncomputable abbrev pairOf (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V)
    (st : Store (params (E := E) S hn).toParams (AC.Payload (params (E := E) S hn).n)) :
    Option (Nat × Name S rho hn) := if 0 < st.hj then some (st.hj, ⟨st.J.root⟩) else none

/-- What is left to show of `SameKnown`: the greatest height follows from the blocks. -/
private theorem Named.known {n : NodeState (goldilocksNode (params (E := E) S hn))}
    (h : Named S rho hn n.fg) {K : Framed.Known (Name S rho hn)}
    (chains : ∀ a, a ∈ K.chains ↔ ∃ A ∈ n.fg.tree, A.root = a.root)
    (root : K.root = ⟨n.fg.F.root⟩) (justified : K.justified = pairOf S rho hn n.fg) :
    SameKnown n K := by
  obtain ⟨-, -, -, -, h1, ⟨B, hB, h2⟩, -⟩ := cache_invariants _ _ _ _ h.reachable
  refine ⟨chains, root, justified, fun a ha => ?_, ⟨B.root⟩, (chains _).2 ⟨B, hB, rfl⟩,
    (h.height hB).trans h2⟩
  obtain ⟨A, hA, e⟩ := (chains a).1 ha
  obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext e
  exact (h.height hA).trans_le (h1 A hA)

/-- The limits of a node with the blocks and the justified pair of a store stop the head at the
viable blocks of the store. The root can be another. -/
private theorem Named.stop (h : Named S rho hn st) {K : Framed.Known (Name S rho hn)}
    (chains : ∀ a, a ∈ K.chains ↔ ∃ A ∈ st.tree, A.root = a.root)
    (justified : K.justified = pairOf S rho hn st) (a : Name S rho hn) :
    a ∈ (K.limits (text S rho hn).record).stop ↔
      K.root ≤ a ∧ ∃ A ∈ st.tree, A.root = a.root ∧ st.IsViable A := by
  obtain ⟨-, hJ, -, -, h1, ⟨B, hB, h2⟩, -⟩ := cache_invariants _ _ _ _ h.reachable
  have hlt := hj_lt h.reachable
  have max : ∀ m, (∀ c ∈ K.chains, (text S rho hn).record.height c ≤ m) ↔ st.hmax ≤ m := by
    refine fun m => ⟨fun hm => ?_, fun hm c hc => ?_⟩
    · exact h2 ▸ h.height hB ▸ hm _ ((chains _).2 ⟨B, hB, rfl⟩)
    · obtain ⟨A, hA, e⟩ := (chains c).1 hc
      obtain rfl : (⟨A.root⟩ : Name S rho hn) = c := Name.ext e
      exact (h.height hA).trans_le ((h1 A hA).trans hm)
  change (a ∈ K.chains ∧ K.root ≤ a ∧ (_ ∨ _ ∧ _)) ↔ _
  rw [chains, max, max, justified]
  constructor
  · rintro ⟨⟨A, hA, e⟩, hK, hv⟩
    obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext e
    refine ⟨hK, A, hA, rfl, ?_⟩
    rw [h.height hA] at hv
    rcases hv with hv | ⟨hv, hj⟩
    · exact .inl hv
    by_cases hm : st.hmax ≤ (st.σ A.root).h
    · exact .inl hm
    refine .inr ⟨by omega, ?_⟩
    by_cases hj1 : st.hj + 1 < st.hmax
    · exact .inl hj1
    have hj2 : st.hj = (st.σ A.root).h := by omega
    refine .inr ((h.le hJ hA).1 (hj _ ?_))
    have hpos := (FG.chain_invariants _ _ _ (held_certified h.reachable hA).1).1
    rw [pairOf, ite_eq_left (by omega), hj2]
  · rintro ⟨hK, A, hA, e, hv⟩
    obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext e
    refine ⟨⟨A, hA, rfl⟩, hK, ?_⟩
    rw [h.height hA]
    rcases hv with hv | ⟨hv, hj⟩
    · exact .inl hv
    refine .inr ⟨by omega, fun J hJ' => ?_⟩
    unfold pairOf at hJ'
    split_ifs at hJ' with h0
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hJ')
    have := (Prod.mk.inj (Option.some.inj hJ')).1
    rcases hj with hj | hj
    · omega
    · exact (h.le hJ hA).2 hj

end Names

/-- **The head may stop at today's viable blocks**, at or above the root. -/
theorem stop_iff [Ordered S rho hn] (hc : Clean S rho on) {y : Fin (Fintype.card V)} {i : Nat}
    {t : Time} (h0 : 0 ≤ t) (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t)
    (h2 : y ∈ honestKeysAt S rho t) {K : Framed.Known (Name S rho hn)}
    (h : SameKnown ((simTraceAt S rho hn).state y i) K) (a : Name S rho hn) :
    a ∈ (K.limits (text S rho hn).record).stop ↔
      ∃ A ∈ ((simTraceAt S rho hn).state y i).fg.toFrame.viableHeads, A.root = a.root := by
  have g := named hc h0 h1 h2
  have hF := (cache_invariants _ _ _ _ g.reachable).1
  rw [g.stop h.chains h.justified, h.root]
  constructor
  · rintro ⟨hK, A, hA, e, hv⟩
    obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext e
    exact ⟨A, ⟨hA, (g.le hF hA).1 hK, hv⟩, rfl⟩
  · rintro ⟨A, ⟨hA, hFA, hv⟩, e⟩
    obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext e
    exact ⟨(g.le hF hA).2 hFA, A, hA, rfl, hv⟩

/-! ## The start -/

/-- Genesis has the initial chain state, also if no honest node held a block. -/
private theorem chain_genesis (hc : Clean S rho on) : chain S rho hn ⟨S.genesisRoot⟩ =
    FG.ChainState.init (params (E := E) S hn).toParams.fg := by
  by_cases hex : ∃ st : Store (params (E := E) S hn).toParams (AC.Payload _), (∃ y i t, 0 ≤ t ∧
      (∀ k < i, (simTraceAt S rho hn).time k ≤ t) ∧ y ∈ honestKeysAt S rho t ∧
        st = ((simTraceAt S rho hn).state y i).fg) ∧ ∃ A ∈ st.tree, A.root = S.genesisRoot
  · refine (dite_eq_left hex).trans ?_
    obtain ⟨⟨y, i, t, h0, h1, h2, hst⟩, -⟩ := hex.choose_spec
    exact (congrArg (fun s : Store _ _ => s.σ S.genesisRoot) hst).trans
      (reachable hc h0 h1 h2).σ_genesis
  · exact dite_eq_right hex

/-- **The nodes start with the same blocks**, and know the same of finality. -/
theorem known_start [Ordered S rho hn] (c W η : Time) (hc : Clean S rho on) (v : V) :
    SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) 0)
      ((run S rho hn c W η on).state v 0).known := by
  have e : ((simTraceAt S rho hn).state (rho.ownKey v) 0).fg =
      Store.init (goldilocksNode (params (E := E) S hn)).genesisPayload := by
    change ((simTraceAt S rho hn).init (rho.ownKey v)).fg = _
    rw [simTraceAt_eq, simTrace_init_eq]
    rfl
  have hmem : ∀ a : Name S rho hn, a = ⊥ ↔ ∃ A ∈ (Store.init
      (goldilocksNode (params (E := E) S hn)).genesisPayload :
        Store (params (E := E) S hn).toParams _).tree, A.root = a.root := by
    refine fun a => ⟨?_, ?_⟩
    · rintro rfl
      exact ⟨_, (accepted_tree _ _ _ _ .refl).2.2.1, rfl⟩
    · rintro ⟨A, hA, ea⟩
      change (if A.root = _ then some _ else none) = some A at hA
      split_ifs at hA with hr
      exact Name.ext (ea.symm.trans hr)
  have hh : (chain S rho hn ⊥).h = 1 := congrArg FG.ChainState.h (chain_genesis hc)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e]
  · exact hmem
  · rfl
  · rfl
  · refine ⟨?_, ⊥, rfl, hh⟩
    rintro a rfl
    exact hh.le

/-! ## A block -/

section Block

variable [Ordered S rho hn] {v : V} {T k : Nat} {B : Blk (params (E := E) S hn)}

/-- What a cut that accepts a block does to the store. -/
private theorem accept (hc : Clean S rho on)
    (ha : (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B) :
    B.slot ≤ (params (E := E) S hn).toParams.slotOf ((simTraceAt S rho hn).time k) ∧
      ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.onBlock B =
        some ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).fg ∧
      Named S rho hn ((simTraceAt S rho hn).state (rho.ownKey v) k).fg ∧
      Named S rho hn ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).fg ∧
      B ∈ held S rho hn := by
  have h := simTraceAt_cutLaw S rho hn hc.valid _ _ _ ha
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hm := simTraceAt_time_mono S rho hn hc.valid
  have hy := simTraceAt_call_honest S rho hn hc.valid ha
  have h1 : ∀ j < k + 1, (simTraceAt S rho hn).time j ≤ (simTraceAt S rho hn).time k :=
    fun j hj => hm (Nat.lt_succ_iff.1 hj)
  rw [← Trace.state_succ_of_call _ ha] at h
  obtain ⟨hs, hB, -⟩ := h
  have g := named hc h0 (fun j hj => h1 j (hj.trans k.lt_succ_self)) hy
  refine ⟨hs, hB, g, named hc h0 h1 hy, rho.ownKey v, k + 1, _, h0, h1, hy, ?_⟩
  rw [(tree_grows _ _ _ _ g.reachable).1 B _ hB]
  exact .inl rfl

omit [Ordered S rho hn] in
/-- The slot of a name is that of its block. -/
private theorem slot_eq (hc : Clean S rho on) (hB : B ∈ held S rho hn) :
    (text S rho hn).slot ⟨B.root⟩ = B.slot := by
  have hex : ∃ A, Is S rho hn ⟨B.root⟩ A := ⟨B, hB, rfl⟩
  refine (dite_eq_left hex).trans ?_
  rw [(coherent hc).1 hex.choose_spec.1 hB hex.choose_spec.2]

/-- A block accepted in step `T` is of slot `(T - 1) / 4` at the latest. A block accepted at the
time of a tick is in the step after the tick. -/
private theorem slot_le (hc : Clean S rho on) (hT : InStep S rho hn v T k)
    (ha : (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B) : B.slot ≤ (T - 1) / 4 := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hs := (accept hc ha).1
  have hr : ¬ (simTraceAt S rho hn).RestartAt (rho.ownKey v) k := by
    rintro ⟨ℓ, hℓ, -⟩
    exact absurd (ha.2.symm.trans hℓ.2) (by simp)
  have h1 : (simTraceAt S rho hn).time k < time E T := by
    have := hT.2
    rw [ite_eq_right hr] at this
    exact this.2
  have h2 := (slotOfSpec_iff.1 slotOf_spec (params (E := E) S hn).toParams _ h0).1
  have h3 := (params (E := E) S hn).toParams.slotTime_strictMono.monotone hs
  have h4 : 4 * E.ΔAC * (B.slot : Time) < T * E.ΔAC := (h3.trans h2).trans_lt h1
  have h5 : (4 * B.slot : Time) < T := by
    refine lt_of_mul_lt_mul_right ?_ E.ΔAC_pos.le
    linarith [mul_right_comm 4 E.ΔAC (B.slot : Time)]
  have h6 : 4 * B.slot < T := by exact_mod_cast h5
  omega

/-- **A block that the engine accepts is not refused here.** -/
theorem not_refuses (hc : Clean S rho on) (hT : InStep S rho hn v T k)
    (ha : (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B) {K : Framed.Known (Name S rho hn)}
    (h : SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) k) K) :
    ¬ TodayCalls.Refuses (text S rho hn) K ((T - 1) / 4) ⟨B.root⟩ := by
  obtain ⟨-, hB, g, g', hheld⟩ := accept hc ha
  obtain ⟨ht, hnew, hF, -⟩ := accept_eq g.reachable hB
  have hB' := ht ▸ Set.mem_insert B _
  have hF' := ht ▸ Set.mem_insert_of_mem B (cache_invariants _ _ _ _ g.reachable).1
  rintro (hR | hR | hR | hR)
  · obtain ⟨A, hA, e⟩ := (h.chains _).1 hR
    change _ = some A at hA
    rw [show A.root = B.root from e, hnew] at hA
    cases hA
  · refine hR fun a hlt => ?_
    obtain ⟨A, hA, e, -⟩ := (g'.below B hB' a).1 hlt.le
    rcases ht ▸ hA with rfl | hA
    · exact absurd (Name.ext e.symm) hlt.ne
    · exact (h.chains _).2 ⟨A, hA, e⟩
  · exact hR (h.root ▸ (g'.le hF' hB').2 hF)
  · rw [slot_eq hc hheld] at hR
    exact absurd (slot_le hc hT ha) (not_le.2 hR)

open Classical in
/-- `learn`, with the pair that it goes by afterwards. -/
private theorem learn_eq {V B : Type} [PartialOrder B] [OrderBot B] (x : TodayCalls.Text V B)
    (K : Framed.Known B) (b : B) (J : Option (Nat × B))
    (hJ : (∃ p, x.justified b = some p ∧ K.root ≤ p.2 ∧ ∀ q, K.justified = some q →
      q.1 < p.1 ∨ q.1 = p.1 ∧ x.rank q.2 < x.rank p.2) → x.justified b = J)
    (hK : (¬ ∃ p, x.justified b = some p ∧ K.root ≤ p.2 ∧ ∀ q, K.justified = some q →
      q.1 < p.1 ∨ q.1 = p.1 ∧ x.rank q.2 < x.rank p.2) → K.justified = J) :
    TodayCalls.learn x K b = match x.record.final b with
      | none => ⟨insert b K.chains, K.root, J⟩
      | some p => if K.root < p.2 ∧ (∃ q, J = some q ∧ p.2 ≤ q.2) ∧
          ∃ W ∈ ((⟨insert b K.chains, K.root, J⟩ : Framed.Known B).limits x.record).stop, p.2 ≤ W
        then ⟨insert b K.chains, p.2, J⟩ else ⟨insert b K.chains, K.root, J⟩ := by
  unfold TodayCalls.learn
  dsimp only
  by_cases hC : ∃ p, x.justified b = some p ∧ K.root ≤ p.2 ∧ ∀ q, K.justified = some q →
      q.1 < p.1 ∨ q.1 = p.1 ∧ x.rank q.2 < x.rank p.2
  · obtain rfl := hJ hC
    rw [ite_eq_left hC]
    rfl
  · obtain rfl := hK hC
    rw [ite_eq_right hC]
    rfl

/-- **Taking a block does the same on both sides**, in the finality part of a node. -/
theorem known_learn (hc : Clean S rho on)
    (ha : (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B) {K : Framed.Known (Name S rho hn)}
    (h : SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) k) K) :
    SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1))
      (TodayCalls.learn (text S rho hn) K ⟨B.root⟩) := by
  obtain ⟨-, hB, g₀, g, -⟩ := accept hc ha
  have hchains := h.chains
  have hroot := h.root
  have hjust : K.justified = pairOf S rho hn _ := h.justified
  clear h
  generalize ((simTraceAt S rho hn).state (rho.ownKey v) k).fg = st at *
  suffices H : ∀ st', st.onBlock B = some st' → Named S rho hn st' →
      let K' := TodayCalls.learn (text S rho hn) K ⟨B.root⟩
      (∀ a, a ∈ K'.chains ↔ ∃ A ∈ st'.tree, A.root = a.root) ∧ K'.root = ⟨st'.F.root⟩ ∧
        K'.justified = pairOf S rho hn st' from
    let ⟨h1, h2, h3⟩ := H _ hB g
    g.known h1 h2 h3
  clear hB g
  intro st' hB g K'
  obtain ⟨ht, -, -, X, hX, Y, hY, hXr, hYr, j1, j2, f1, f2⟩ := accept_eq g₀.reachable hB
  have hBt : B ∈ st'.tree := ht ▸ Set.mem_insert B _
  have hFt : st.F ∈ st'.tree :=
    ht ▸ Set.mem_insert_of_mem B (cache_invariants _ _ _ _ g₀.reachable).1
  have hchain := g.chain B hBt
  have hins : ∀ a : Name S rho hn, a ∈ insert ⟨B.root⟩ K.chains ↔
      ∃ A ∈ st'.tree, A.root = a.root := by
    intro a
    rw [Set.mem_insert_iff, hchains, ht]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨A, hA, e⟩)
      exacts [⟨B, .inl rfl, rfl⟩, ⟨A, .inr hA, e⟩]
    · rintro ⟨A, rfl | hA, e⟩
      exacts [.inl (Name.ext e.symm), .inr ⟨A, hA, e⟩]
  have hJt := (cache_invariants _ _ _ _ g.reachable).2.1
  have hxj : (text S rho hn).justified ⟨B.root⟩ =
      if 0 < (st'.σ B.root).hj then some ((st'.σ B.root).hj, ⟨X.root⟩) else none := by
    change (if 0 < (chain S rho hn _).hj then some ((chain S rho hn _).hj,
      (⟨(chain S rho hn _).J⟩ : Name S rho hn)) else none) = _
    rw [hchain, hXr]
  have hxf : (text S rho hn).record.final ⟨B.root⟩ =
      if 0 < (st'.σ B.root).hF then some ((st'.σ B.root).hF, ⟨Y.root⟩) else none := by
    change (if 0 < (chain S rho hn _).hF then some ((chain S rho hn _).hF,
      (⟨(chain S rho hn _).F⟩ : Name S rho hn)) else none) = _
    rw [hchain, hYr]
  obtain ⟨-, -, -, i1, i2, -⟩ := FG.chain_invariants _ _ _ (held_certified g.reachable hBt).1
  have hK' : K' = _ := learn_eq (text S rho hn) K ⟨B.root⟩ (pairOf S rho hn st') ?_ ?_
  rotate_left
  · -- the newer pair
    rintro ⟨p, hp, h1, h2⟩
    rw [hxj] at hp ⊢
    split_ifs at hp ⊢ with h0
    cases hp
    rw [hroot] at h1
    obtain ⟨e1, e2⟩ := j1 ⟨(g.le hFt hX).1 h1, by
      by_cases h3 : 0 < st.hj
      · exact h2 (st.hj, ⟨st.J.root⟩) (hjust.trans (ite_eq_left h3))
      · exact .inl (by dsimp only; omega)⟩
    rw [pairOf, e1, e2, ite_eq_left h0]
  · -- the pair stays
    intro hC
    obtain ⟨e1, e2⟩ := j2 fun ⟨h1, h2⟩ => by
      by_cases h0 : 0 < (st'.σ B.root).hj
      · refine hC ⟨_, hxj.trans (ite_eq_left h0), hroot ▸ (g.le hFt hX).2 h1, fun q hq => ?_⟩
        rw [hjust] at hq
        unfold pairOf at hq
        split_ifs at hq
        cases hq
        exact h2
      · have h0 : (st'.σ B.root).hj = 0 := by omega
        rcases h2 with h2 | ⟨h2, h3⟩
        · exact absurd h2 (by dsimp only; omega)
        · dsimp only at h2 h3
          rw [J_root g₀.reachable (h2.trans h0), hXr, i1 h0] at h3
          exact lt_irrefl _ h3
    rw [hjust, pairOf, pairOf, e1, e2]
  rw [hxf] at hK'
  by_cases h0 : 0 < (st'.σ B.root).hF
  swap
  · -- the chain of the block has finalized nothing
    rw [ite_eq_right h0] at hK'
    have hF := f2 fun ⟨h1, h2, _⟩ => h2 (g.genesis hFt hY (hYr.trans (i2 (by omega))) h1)
    rw [hK', hF]
    exact ⟨hins, hroot, rfl⟩
  rw [ite_eq_left h0] at hK'
  dsimp only at hK'
  have hstop := g.stop (K := ⟨insert ⟨B.root⟩ K.chains, K.root, pairOf S rho hn st'⟩) hins rfl
  have hq : (K.root < ⟨Y.root⟩ ∧ (∃ q, pairOf S rho hn st' = some q ∧ ⟨Y.root⟩ ≤ q.2) ∧
      ∃ W ∈ ((⟨insert ⟨B.root⟩ K.chains, K.root, pairOf S rho hn st'⟩ :
        Framed.Known (Name S rho hn)).limits (text S rho hn).record).stop, ⟨Y.root⟩ ≤ W) ↔
      st'.Anc st.F Y ∧ st.F ≠ Y ∧ st'.Anc Y st'.J ∧ st'.HasViableDescendant Y := by
    constructor
    · rintro ⟨h1, ⟨q, hq, h2⟩, W, hW, h3⟩
      rw [hroot] at h1
      obtain ⟨-, A, hA, e, hv⟩ := (hstop W).1 hW
      obtain rfl : (⟨A.root⟩ : Name S rho hn) = W := Name.ext e
      unfold pairOf at hq
      split_ifs at hq
      cases hq
      exact ⟨(g.le hFt hY).1 h1.le, fun e => h1.ne (congrArg (Name.mk ·.root) e),
        (g.le hY hJt).1 h2, A, hA, (g.le hY hA).1 h3, hv⟩
    · rintro ⟨h1, h2, h3, A, hA, h4, hv⟩
      have hlt : K.root < ⟨Y.root⟩ := by
        rw [hroot]
        exact lt_of_le_of_ne ((g.le hFt hY).2 h1) fun e =>
          h2 (g.inj hFt hY (congrArg Name.root e))
      have h5 : 0 < st'.hj := by
        by_contra h5
        have hr := J_root g.reachable (Nat.eq_zero_of_not_pos h5)
        obtain rfl := g.genesis hY hJt hr h3
        exact h2 (g.genesis hFt hY hr h1)
      have h6 := (g.le hY hA).2 h4
      exact ⟨hlt, ⟨_, ite_eq_left h5, (g.le hY hJt).2 h3⟩, ⟨A.root⟩,
        (hstop _).2 ⟨hlt.le.trans h6, A, hA, rfl, hv⟩, h6⟩
  by_cases h : st'.Anc st.F Y ∧ st.F ≠ Y ∧ st'.Anc Y st'.J ∧ st'.HasViableDescendant Y
  · rw [ite_eq_left (hq.2 h)] at hK'
    rw [hK', f1 h]
    exact ⟨hins, rfl, rfl⟩
  · rw [ite_eq_right (mt hq.1 h)] at hK'
    rw [hK', f2 h]
    exact ⟨hins, hroot, rfl⟩

end Block

/-! ## Calls that change neither side -/

section Quiet

variable {B : Type} [PartialOrder B] [OrderBot B] {P : TodayCalls.Parts V B}

omit [Fintype V] [DecidableEq V] [OrderBot B] in
private theorem tryEarly_known (m : TodayCalls.State P) (T : Nat) :
    (m.tryEarly T).known = m.known := by
  obtain ⟨l, e⟩ := TodayCalls.confirm_eq m T
  unfold TodayCalls.State.tryEarly
  rw [e]
  dsimp only
  split_ifs <;> rfl

omit [Fintype V] [DecidableEq V] [OrderBot B] in
/-- What a node does at a time changes nothing that it knows of finality. -/
theorem act_known (m : TodayCalls.State P) (T : Nat) : (m.act T).known = m.known := by
  unfold TodayCalls.State.act
  split_ifs <;> rfl

omit [Fintype V] [DecidableEq V] in
/-- A call without a block changes nothing that a node knows of finality. -/
theorem take_known (m : TodayCalls.State P) (T : Nat) {x : TodayCalls.Call V B}
    (h : ∀ b, x ≠ .block b) : (m.take T x).known = m.known := by
  cases x with
  | restart => rfl
  | block b => exact absurd rfl (h b)
  | vote s x X =>
    unfold TodayCalls.State.take
    dsimp only
    split_ifs <;> exact tryEarly_known ..

omit [Fintype V] [DecidableEq V] in
/-- A node that does not refuse a block learns from it. -/
theorem take_block_known (m : TodayCalls.State P) (T : Nat) {b : B}
    (h : ¬ TodayCalls.Refuses P.text m.known ((T - 1) / 4) b) :
    (m.take T (.block b)).known = TodayCalls.learn P.text m.known b := by
  unfold TodayCalls.State.take
  dsimp only
  rw [ite_eq_right h]
  exact tryEarly_known ..

omit [Fintype V] [DecidableEq V] in
private theorem foldl_known (T : Nat) (l : List (TodayCalls.Call V B))
    (h : ∀ x ∈ l, ∀ b, x ≠ .block b) (m : TodayCalls.State P) :
    (l.foldl (TodayCalls.State.take T) m).known = m.known := by
  induction l generalizing m with
  | nil => rfl
  | cons x l ih =>
    exact (ih (fun y hy => h y (.tail _ hy)) _).trans (take_known m T (h x (.head _)))

end Quiet

section Calls

variable {k : Nat}

/-- The calls of a cut that accepts no block bring none. -/
private theorem callsOf_quiet
    (h : ∀ B, (simTraceAt S rho hn).label k ≠ some (.fg (.block B true))) :
    ∀ x ∈ callsOf S rho hn k, ∀ b, x ≠ .block b := by
  rintro x hx b rfl
  unfold callsOf at hx
  split at hx
  · next B hB => exact h B hB
  · next ℓ _ =>
    rcases List.mem_append.1 hx with hx | hx
    · split at hx <;> simp [voteCall] at hx
    · simp [voteCall] at hx
  · cases hx

/-- **A cut that accepts no block changes nothing that the engine knows of finality.** -/
theorem known_quiet (hc : Clean S rho on) {y : Fin (Fintype.card V)}
    (hno : ∀ B, ¬ (simTraceAt S rho hn).AcceptAt y k B) {K : Framed.Known (Name S rho hn)}
    (h : SameKnown ((simTraceAt S rho hn).state y k) K) :
    SameKnown ((simTraceAt S rho hn).state y (k + 1)) K := by
  by_cases hx : ∃ c, (simTraceAt S rho hn).CallAt y k c
  swap
  · rwa [Trace.state_succ_of_not _ fun c hc => hx ⟨c, hc⟩]
  obtain ⟨c, hx⟩ := hx
  have hl := simTraceAt_cutLaw S rho hn hc.valid _ _ _ hx
  rw [← Trace.state_succ_of_call _ hx] at hl
  have key : ∃ atts, ((simTraceAt S rho hn).state y (k + 1)).fg =
      { ((simTraceAt S rho hn).state y k).fg with atts := atts } := by
    cases c with
    | ac ℓ => exact ⟨_, hl.2.2.1⟩
    | fg ℓ =>
      cases ℓ with
      | block B acc =>
        cases acc
        · exact ⟨_, congrArg _ hl.2⟩
        · exact absurd hx (hno B)
      | attestation a => exact (Store.onAttestation_eq _ a).imp fun _ e => hl.1.trans e
      | attest C r =>
        cases r
        · exact ⟨_, congrArg _ hl.2⟩
        · exact ⟨_, hl.2.1⟩
  obtain ⟨atts, e⟩ := key
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e] <;> assumption

variable [Ordered S rho hn] {c W η : Time} {v : V} {T : Nat} {B : Blk (params (E := E) S hn)}
  {m : TodayCalls.State (protocol S rho hn c W η on)}

/-- **Taking a block keeps `SameKnown`.** These are the two cuts of `CallsAgree.block`. After the
first, `known_learn` applies, and the second changes nothing. -/
theorem known_block (hc : Clean S rho on) (hT : InStep S rho hn v T k)
    (ha : (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B)
    (h : SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) k) m.known) :
    SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) (k + 2))
      ((.block ⟨B.root⟩ :: callsOf S rho hn (k + 1)).foldl (TodayCalls.State.take T) m).known := by
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  obtain ⟨ℓ, hℓ, -⟩ := Compose.accept_next (hrun.upTo h0).toLocalRun
    (simTraceAt_call_honest S rho hn hc.valid ha) ((Trace.upTo_callAt _).2 ⟨le_rfl, ha⟩)
  have hℓ := ((Trace.upTo_callAt _).1 hℓ).2
  have hno : ∀ B, (simTraceAt S rho hn).label (k + 1) ≠ some (.fg (.block B true)) := by
    intro B hB
    exact absurd (hℓ.2.symm.trans hB) (by simp)
  rw [List.foldl_cons, foldl_known T _ (callsOf_quiet hno),
    take_block_known m T (not_refuses hc hT ha h)]
  exact known_quiet hc (fun B hB => hno B hB.2) (known_learn hc ha h)

/-- **Any call without a block keeps `SameKnown`**: a cut of `CallsAgree.other`, and also that of a
tick. -/
theorem known_other (hc : Clean S rho on) (hv : (simTraceAt S rho hn).node k = rho.ownKey v)
    (hno : ∀ B, ¬ (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B)
    (h : SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) k) m.known) :
    SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1))
      ((callsOf S rho hn k).foldl (TodayCalls.State.take T) m).known := by
  rw [foldl_known T _ (callsOf_quiet fun B hB => hno B ⟨hv, hB⟩)]
  exact known_quiet hc hno h

/-- **The tick keeps `SameKnown`**, as in `CallsAgree.tick`. -/
theorem known_tick (hc : Clean S rho on) {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ))
    (h : SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) k) m.known) :
    SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1))
      ((callsOf S rho hn k).foldl (TodayCalls.State.take (T + 1)) (m.act T)).known :=
  known_other hc hℓ.1 (fun _ hB => absurd (hℓ.2.symm.trans hB.2) (by simp))
    ((act_known m T).symm ▸ h)

end Calls

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.known_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.known_start

/-- info: 'Consensus.Layers.Slots.TodayRun.known_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.known_block

/-- info: 'Consensus.Layers.Slots.TodayRun.known_tick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.known_tick
end
