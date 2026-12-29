module
public import ConsensusLeanLayers.Slots.TodayRunMoves
public import ConsensusLeanLayers.Slots.TodayRunQuorum
public import ConsensusLeanLayers.Optimistic.Finality
public import ConsensusLeanLayers.Optimistic.NodesLevel
public import ConsensusLeanLayers.Check.TodayCalls
import ConsensusLeanLayers.Check.NodesPaper
import ConsensusLeanLayers.Check.TodayCallsRun
import ConsensusLeanLayers.Check.TodayCallsSign
import ConsensusLeanLayers.Check.TodayCallsStep
import ConsensusLeanLayers.Check.TodayFinalityProof
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunAll
import ConsensusLeanLayers.Slots.TodayRunAssumed
import ConsensusLeanLayers.Slots.TodayRunCalls
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunKnown
import ConsensusLeanLayers.Slots.TodayRunOrder
import ConsensusLeanLayers.Slots.TodayRunSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Attest
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.RecordsCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Source
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Cuts
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # What honest validators of today's engine sign for finality

The votes for finality of a run, as the paper level reads them (`gadget`), and those rules of
`Today.Signing` that hold on any network: for which block a validator signs, and what its record of
earlier votes stops. The rest needs a healthy run (`TodayRunTurns`). -/

/-! ## The record of a validator -/

namespace Consensus.Goldilocks

/-- A timeout in the record was signed before, as a timeout. -/
private theorem timeout_origin_from {P : Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Set (Fin P.n)} {sg : A.Msg → Fin P.n}
    {tr : RunTrace A} {ini : Fin P.n → A.State} {y : Fin P.n}
    (hrun : Node.LocalRun proposer dg H sg tr ini) (hy : y ∈ H) (h r i : Nat)
    (hr : r ∈ (tr.state y i).record.timeout h) :
    ∃ k < i, ∃ a, tr.SignAt y k a ∧ a.h = h ∧ a.timeout = true := by
  induction i with
  | zero =>
    rw [Trace.state, hrun.init y hy] at hr
    simp [Node.initWith, FG.Record.empty] at hr
  | succ i ih =>
    have lift : r ∈ (tr.state y i).record.timeout h →
        ∃ k < i + 1, ∃ a, tr.SignAt y k a ∧ a.h = h ∧ a.timeout = true := fun h =>
      let ⟨k, hk, h⟩ := ih h
      ⟨k, hk.trans (Nat.lt_succ_self i), h⟩
    rcases Healing.record_step_from hrun hy i with he | ⟨a, hs, he⟩ <;> rw [he] at hr
    · exact lift hr
    · dsimp only [FG.Record.recordAtt] at hr
      split_ifs at hr with ht
      · rw [Function.update_apply] at hr
        split_ifs at hr with e
        · exact ⟨i, Nat.lt_succ_self i, a, hs, e.symm, ht⟩
        · exact lift hr
      · exact lift hr

/-- The same for a node that is honest at the time. -/
private theorem timeout_origin {P : Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Time → Set (Fin P.n)} {sg : A.Msg → Fin P.n}
    {tr : RunTrace A} {ini : Fin P.n → A.State} (hrun : Growing.LocalRun proposer dg H sg tr ini)
    {y : Fin P.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (hle : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    {h r : Nat} (hr : r ∈ (tr.state y i).record.timeout h) :
    ∃ k < i, ∃ a, tr.SignAt y k a ∧ a.h = h ∧ a.timeout = true := by
  rw [← Trace.upTo_state tr y hle] at hr
  obtain ⟨k, hk, a, hs, h⟩ := timeout_origin_from (hrun.upTo ht) hy h r i hr
  exact ⟨k, hk, a, ((RunTrace.upTo_signAt tr).1 hs).2, h⟩

/-- In a tick only one cut looks for a block to sign for. -/
private theorem toFG_once {P : Params} {A : NodeAC P} (proposer : Nat → Fin P.n)
    (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n) (st : NodeState A) (t : Time)
    (x : Nat) (due : Bool) {i i' : Nat} {ℓ ℓ' : ACLabel A} (hc : ℓ.call = .toFG)
    (hc' : ℓ'.call = .toFG)
    (h : (Node.onTick proposer dg y st t x due).2[i]? = some (.ac ℓ))
    (h' : (Node.onTick proposer dg y st t x due).2[i']? = some (.ac ℓ')) :
    i = i' := by
  obtain ⟨ℓt, pc, uc, hlt, hcs, hpc, huc⟩ := @Compose.tick_order P A proposer dg y st t x due
  rw [hcs] at h h'
  have key : ∀ {i} {ℓ : ACLabel A}, ℓ.call = .toFG → (.ac ℓt :: pc ++ uc)[i]? = some (.ac ℓ) →
      i = pc.length + 1 := by
    intro i ℓ hc h
    rcases i with _ | i
    · simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq, Cut.ac.injEq] at h
      rw [← h, hlt] at hc
      cases hc
    simp only [List.cons_append, List.getElem?_cons_succ] at h
    rcases Nat.lt_or_ge i pc.length with hi | hi
    · rw [List.getElem?_append_left hi] at h
      have hm := List.mem_of_getElem? h
      rcases hpc with ⟨-, rfl⟩ | ⟨-, ℓp, hlp, rfl | ⟨B, -, -, rfl | ⟨ℓb, hlb, rfl⟩⟩⟩ <;>
        simp only [List.mem_cons, Cut.ac.injEq, List.not_mem_nil, reduceCtorEq, or_false,
          false_or] at hm <;>
        rcases hm with rfl | rfl <;> simp_all
    · rw [List.getElem?_append_right hi] at h
      cases due with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at huc
        simp [huc] at h
      | true =>
        simp only [↓reduceIte] at huc
        obtain ⟨ell, -, huc⟩ := huc
        have h0 : i - pc.length = 0 := by
          generalize i - pc.length = m at h
          rcases huc with rfl | ⟨C, rfl⟩ | ⟨C, a, rfl⟩ <;> rcases m with _ | _ | m <;> simp_all
        omega
  exact (key hc h).trans (key hc' h').symm

end Consensus.Goldilocks

/-! ## Votes for finality in a run of the engine -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Finality Layers.Today

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

section Defs
variable (S : Setup) (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- **Node `y` looks for a block to sign for** at cut `k`, at the time of step `t`. -/
structure LooksAt (y : Fin (Fintype.card V)) (k t : Nat)
    (ℓ : ACLabel (goldilocksNode (params (E := E) S hn))) : Prop where
  call : (simTraceAt S rho hn).CallAt y k (.ac ℓ)
  kind : ℓ.call = .toFG
  time : (simTraceAt S rho hn).time k = TodayRun.time E t

/-- It finds block `C`. -/
@[expose] def Finds (y : Fin (Fintype.card V)) (k t : Nat) (C : Blk (params (E := E) S hn)) :
    Prop :=
  ∃ ℓ, LooksAt S rho hn y k t ℓ ∧ ((goldilocksNode (params (E := E) S hn)).toFG
    ((simTraceAt S rho hn).state y k).ac ℓ.frame ((simTraceAt S rho hn).time k)).2 = some C

open Classical in
/-- The block for which validator `u` signs at its turn, if there is one. -/
@[expose] noncomputable def sourceAt (u : V) (t : Nat) : Option (Name S rho hn) :=
  if h : ∃ C k, Finds S rho hn (rho.ownKey u) k t C then some ⟨h.choose.root⟩ else none

/-- The votes for finality that validator `u` signs at the time of step `t`. -/
@[expose] def sendsAt (u : V) (t : Nat) : Set (FinalityVote (Name S rho hn)) :=
  {x | ∃ k a, (simTraceAt S rho hn).SignAt (rho.ownKey u) k a ∧
    (simTraceAt S rho hn).time k = time E t ∧ x = voteOf S rho hn a}

variable [Ordered S rho hn] (c W η : Time) (on : Bool := false)

/-- What a node knows when it looks for a block to sign for, in the state here. -/
@[expose] def KnowsAt (u : V) (t : Nat) (K : Framed.Known (Name S rho hn)) : Prop :=
  ∃ k ℓ i, LooksAt S rho hn (rho.ownKey u) k t ℓ ∧ (run S rho hn c W η on).OwnFirst u t i ∧
    K = ((run S rho hn c W η on).within u t i).known ∧
      SameKnown (rho := rho) ((simTraceAt S rho hn).state (rho.ownKey u) k) K

open Classical in
/-- **The votes for finality of a run of today's engine**, as the paper level reads them. `G` is the
longest wait for a turn to sign, and `D` the longest way of a vote. -/
@[expose] noncomputable def gadget (G D : Nat) (on : Bool := false) :
    FinalityRun V (Name S rho hn) where
  slot := slotOf S rho hn
  votes := votesOn S rho hn
  knows u t := if h : ∃ K, KnowsAt S rho hn c W η on u t K then h.choose
    else (run S rho hn c W η on).knows u t
  turn u t := ∃ k ℓ, LooksAt S rho hn (rho.ownKey u) k t ℓ
  source := sourceAt S rho hn
  sends := sendsAt S rho hn
  timeout := S.δt
  wait := G
  way := D

end Defs

variable {S : Setup} {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ### One look at a time -/

/-- **A node looks once at a time.** -/
theorem looks_once (hc : Faithful S rho on) {y : Fin (Fintype.card V)} {k k' t : Nat}
    {ℓ ℓ' : ACLabel (goldilocksNode (params (E := E) S hn))}
    (h : LooksAt S rho hn y k t ℓ) (h' : LooksAt S rho hn y k' t ℓ') : k = k' := by
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  -- each look is a cut of a tick
  have tick : ∀ {k ℓ}, LooksAt S rho hn y k t ℓ → ∃ j x due, j ≤ k ∧
      (simTraceAt S rho hn).GroupAt (runProposer S rho hn) (digestOf S rho) y j
        ((simTraceAt S rho hn).time k) (.tick x due) ∧
      (Node.exec (runProposer S rho hn) (digestOf S rho) y ((simTraceAt S rho hn).state y j)
        ((simTraceAt S rho hn).time k) (.tick x due)).2[k - j]? = some (.ac ℓ) := by
    intro k ℓ h
    obtain ⟨j, e, hj, hg, hm, hi⟩ := call_event hrun
      (simTraceAt_call_honest S rho hn hc.valid h.call) h.call
    have he := Compose.event_of_mem_exec _ _ _ _ _ e hm
    simp only [h.kind] at he
    obtain ⟨x, due, rfl⟩ := he
    exact ⟨j, x, due, hj, hg, hi⟩
  obtain ⟨j, x, due, hj, hg, hi⟩ := tick h
  obtain ⟨j', x', due', hj', hg', hi'⟩ := tick h'
  obtain ⟨ℓ₁, e1, c1, t1⟩ := Compose.tick_first_cut _ _ _ hg
  obtain ⟨ℓ₂, e2, c2, t2⟩ := Compose.tick_first_cut _ _ _ hg'
  obtain rfl := tick_unique hc c1 e1 c2 e2 (by rw [t1, t2, h.time, h'.time])
  obtain ⟨hl', -⟩ := List.getElem?_eq_some_iff.1 hi'
  obtain ⟨-, -, hev, -, -⟩ := hg'.2.1 (k' - j) hl'
  rw [Nat.add_sub_cancel' hj'] at hev
  obtain ⟨-, hlt⟩ := hg.2.2 k' hev
  have hl : k' - j < (Node.exec (runProposer S rho hn) (digestOf S rho) y
      ((simTraceAt S rho hn).state y j) ((simTraceAt S rho hn).time k)
        (.tick x due)).2.length := by omega
  obtain ⟨-, -, -, -, hlab⟩ := hg.2.1 (k' - j) hl
  rw [Nat.add_sub_cancel' hj', h'.call.2] at hlab
  have := toFG_once _ _ _ _ _ x due h.kind h'.kind hi
    ((List.getElem?_eq_getElem hl).trans hlab.symm)
  omega

theorem source_iff (hc : Faithful S rho on) {u : V} {t : Nat} {X : Name S rho hn} :
    sourceAt S rho hn u t = some X ↔ ∃ C k, Finds S rho hn (rho.ownKey u) k t C ∧ X = ⟨C.root⟩ := by
  classical
  constructor
  · intro h
    unfold sourceAt at h
    split_ifs at h with hex
    obtain ⟨k, hk⟩ := hex.choose_spec
    exact ⟨_, k, hk, (Option.some.inj h).symm⟩
  · rintro ⟨C, k, hk, rfl⟩
    have hex : ∃ C k, Finds S rho hn (rho.ownKey u) k t C := ⟨C, k, hk⟩
    unfold sourceAt
    rw [dite_eq_left hex]
    obtain ⟨k', hk'⟩ := hex.choose_spec
    generalize hex.choose = C' at hk' ⊢
    obtain ⟨ℓ, h1, h2⟩ := hk
    obtain ⟨ℓ', h3, h4⟩ := hk'
    obtain rfl := looks_once hc h1 h3
    obtain rfl : ℓ = ℓ' := by
      have := h1.call.2.symm.trans h3.call.2
      simpa using this
    rw [Option.some.inj (h2.symm.trans h4)]

variable [Ordered S rho hn] {c W η : Time} {u : V} {k t : Nat}

/-- What a node knows when it looks is what the engine's node knows. -/
theorem knows_at (hc : Faithful S rho on) {G D : Nat}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (h : LooksAt S rho hn (rho.ownKey u) k t ℓ) : ∃ i, (run S rho hn c W η on).OwnFirst u t i ∧
      (gadget S rho hn c W η G D on).knows u t = ((run S rho hn c W η on).within u t i).known ∧
      SameKnown (rho := rho) ((simTraceAt S rho hn).state (rho.ownKey u) k)
        ((gadget S rho hn c W η G D on).knows u t) ∧
      SameLocks c W η ((simTraceAt S rho hn).state (rho.ownKey u) k) (t + 1)
        ((run S rho hn c W η on).within u t i) := by
  classical
  obtain ⟨i, hi, hK, hL⟩ := (readsAgree (startAgrees S rho hn) (callsAgree S rho hn)).signing
    c W η hc u t k ℓ h.call h.kind h.time
  have hex : ∃ K, KnowsAt S rho hn c W η on u t K := ⟨_, k, ℓ, i, h, hi, rfl, hK⟩
  have e : (gadget S rho hn c W η G D on).knows u t = hex.choose := dite_eq_left hex
  obtain ⟨k', ℓ', i', h', -, -, hK'⟩ := hex.choose_spec
  obtain rfl := looks_once hc h h'
  -- both are the state of the engine's node
  have : hex.choose = ((run S rho hn c W η on).within u t i).known := by
    have same : ∀ K K' : Framed.Known (Name S rho hn), K.chains = K'.chains → K.root = K'.root →
        K.justified = K'.justified → K = K' := by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl rfl
      rfl
    exact same _ _ (Set.ext fun a => (hK'.chains a).trans (hK.chains a).symm)
      (hK'.root.trans hK.root.symm) (hK'.justified.trans hK.justified.symm)
  rw [e, this]
  exact ⟨i, hi, rfl, hK, hL⟩

/-! ### What a validator signs -/

omit [Ordered S rho hn] in
/-- The time of a signature is that of a step. -/
theorem sign_time (hc : Faithful S rho on) {a : FG.Att (Fintype.card V)}
    (hs : (simTraceAt S rho hn).SignAt (rho.ownKey u) k a) :
    ∃ t, (simTraceAt S rho hn).time k = time E t := by
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  obtain ⟨m, hm⟩ := sign_public hrun (simTraceAt_call_honest S rho hn hc.valid hs.choose_spec) hs
  have h0 := hrun.time_nonneg k
  have hm0 : 0 ≤ m := by
    rw [hm] at h0
    exact nonneg_of_mul_nonneg_right h0 E.ΔAC_pos
  refine ⟨m.toNat, ?_⟩
  rw [hm]
  unfold time
  rw [Int.toNat_of_nonneg hm0]
  exact mul_comm _ _

omit [Ordered S rho hn] in
/-- What a node finds, it has, and the state of the block's entry is that of its store. -/
private theorem finds_held (hc : Faithful S rho on) {y : Fin (Fintype.card V)}
    {C : Blk (params (E := E) S hn)} (h : Finds S rho hn y k t C) :
    C ∈ ((simTraceAt S rho hn).state y k).fg.tree ∧
      ((simTraceAt S rho hn).state y k).fg.σ
        (((simTraceAt S rho hn).state y k).fg.σ C.root).Th =
          chain S rho hn ⟨(chain S rho hn ⟨C.root⟩).Th⟩ := by
  obtain ⟨ℓ, h, hC⟩ := h
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hle := fun i (hi : i < k) => simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hi)
  have hy := simTraceAt_call_honest S rho hn hc.valid h.call
  have hr := reachable hc h0 hle hy
  rw [(ac_cut hc h.call).1] at hC
  have hCt := (AC.toFG_mem_frame hC).1
  refine ⟨hCt, ?_⟩
  obtain ⟨⟨T, hT, hTr, -⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hr C hCt
  rw [chain_eq hc h0 hle hy hCt, ← hTr, chain_eq hc h0 hle hy hT]

omit [Ordered S rho hn] in
/-- **When a node finds a block, it signs for it** right then, or its record refuses. -/
private theorem finds_attests (hc : Faithful S rho on) {y : Fin (Fintype.card V)}
    {C : Blk (params (E := E) S hn)} (h : Finds S rho hn y k t C) :
    ∃ s, (simTraceAt S rho hn).CallAt y (k + 1) (.fg (.attest C s)) ∧
      (simTraceAt S rho hn).time (k + 1) = time E t ∧
        (((simTraceAt S rho hn).state y (k + 1)).record.createAtt y
          (chain S rho hn ⟨(chain S rho hn ⟨C.root⟩).Th⟩)).map Prod.fst = s := by
  obtain ⟨-, hσ⟩ := finds_held hc h
  obtain ⟨ℓ, h, hC⟩ := h
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have hy := simTraceAt_call_honest S rho hn hc.valid h.call
  have h0 := hrun.time_nonneg k
  have hst : ((simTraceAt S rho hn).upTo ((simTraceAt S rho hn).time k)).state y k =
      (simTraceAt S rho hn).state y k :=
    Trace.upTo_state _ y fun q hq => hrun.time_mono hq.le
  obtain ⟨s, h1, h2, h3⟩ := Healing.toFG_attest (hrun.upTo h0).toLocalRun hy
    ((Trace.upTo_callAt _).2 ⟨le_rfl, h.call⟩) h.kind (by rw [hst]; exact hC)
  have h2 : (simTraceAt S rho hn).time (k + 1) = (simTraceAt S rho hn).time k := h2
  have h1 := ((Trace.upTo_callAt _).1 h1).2
  have hst' : ((simTraceAt S rho hn).upTo ((simTraceAt S rho hn).time k)).state y (k + 1) =
      (simTraceAt S rho hn).state y (k + 1) :=
    Trace.upTo_state _ y fun q hq => hrun.time_mono (Nat.lt_succ_iff.1 hq)
  rw [hst, hst'] at h3
  refine ⟨s, h1, h2.trans h.time, ?_⟩
  have hlaw := simTraceAt_cutLaw S rho hn hc.valid _ _ _ h1
  rw [← hσ, ← h3]
  cases s with
  | none =>
    have : ((simTraceAt S rho hn).state y (k + 1)).record.createAtt y _ = none := hlaw.1
    rw [this]
    rfl
  | some a =>
    have : ((simTraceAt S rho hn).state y (k + 1)).record.createAtt y _ = some (a, _) := hlaw.1
    rw [this]
    rfl

/-- **What a signature names**: the height of the block that the node has found, and the block with
which its chain came there. -/
private theorem sign_names (hc : Faithful S rho on)
    {a : FG.Att (Fintype.card V)} (hs : (simTraceAt S rho hn).SignAt (rho.ownKey u) k a)
    (ht : (simTraceAt S rho hn).time k = time E t) :
    ∃ C j, k = j + 1 ∧ Finds S rho hn (rho.ownKey u) j t C ∧
      a.h = (text S rho hn).record.height ⟨C.root⟩ ∧
      (text S rho hn).record.Enters ⟨C.root⟩ ⟨a.T⟩ ∧ a.T = (chain S rho hn ⟨C.root⟩).Th ∧
        ∃ Λ', ((simTraceAt S rho hn).state (rho.ownKey u) k).record.createAtt (rho.ownKey u)
          (chain S rho hn ⟨a.T⟩) = some (a, Λ') := by
  obtain ⟨C, hk⟩ := hs
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have hy := simTraceAt_call_honest S rho hn hc.valid hk
  obtain ⟨j, rfl, ℓ, hℓ, hto, htj, hsrc, -⟩ := Compose.Growing.attest_source hrun hy hk
  have hF : Finds S rho hn (rho.ownKey u) j t C := ⟨ℓ, ⟨hℓ, hto, htj.trans ht⟩, hsrc⟩
  obtain ⟨s, h1, -, h2⟩ := finds_attests hc hF
  obtain rfl : s = some a := by
    have := h1.2.symm.trans hk.2
    simpa using this
  obtain ⟨⟨a', Λ'⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
  obtain ⟨-, -, e1, e2, -⟩ := FG.Record.createAtt_some h3
  have hX := (entry hc (⟨C.root⟩ : Name S rho hn)).1
  have hT := (entry hc (⟨(chain S rho hn ⟨C.root⟩).Th⟩ : Name S rho hn)).1
  -- the entry is its own entry
  have e3 : (chain S rho hn ⟨(chain S rho hn ⟨C.root⟩).Th⟩).Th = (chain S rho hn ⟨C.root⟩).Th :=
    congrArg Name.root (first_one hT.first hX.first hT.2.1 (.inl hT.1))
  have e4 : a'.T = (chain S rho hn ⟨C.root⟩).Th := e2.trans e3
  refine ⟨C, j, rfl, hF, e1.trans hX.2.1, ?_, e4, Λ', ?_⟩
  · rw [e4]
    exact hX
  · rw [e4]
    exact h3

omit [Ordered S rho hn] in
/-- What a validator has signed before cut `k`, in its record. -/
private theorem recorded (hc : Faithful S rho on) {y : Fin (Fintype.card V)}
    (hk : (simTraceAt S rho hn).IsCall y k) (h r : Nat) :
    (((simTraceAt S rho hn).state y k).record.target h = some r ∨
        r ∈ ((simTraceAt S rho hn).state y k).record.timeout h →
      ∃ j < k, ∃ a, (simTraceAt S rho hn).SignAt y j a ∧ a.h = h ∧ a.T = r) ∧
    (((simTraceAt S rho hn).state y k).record.lock h = some r →
      ∃ j < k, ∃ a, (simTraceAt S rho hn).SignAt y j a ∧ a.fin = some (h, r)) ∧
    (r ∈ ((simTraceAt S rho hn).state y k).record.timeout h →
      ∃ j < k, ∃ a, (simTraceAt S rho hn).SignAt y j a ∧ a.h = h ∧ a.timeout = true) := by
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  obtain ⟨_, hk⟩ := hk
  have hy := simTraceAt_call_honest S rho hn hc.valid hk
  obtain ⟨h1, h2⟩ := Growing.LocalRun.client_record_origin hrun.toLocalRun (hrun.time_nonneg k)
    (fun q hq => hrun.time_mono hq.le) hy h r
  exact ⟨h1, h2, fun hr => timeout_origin hrun.toLocalRun (hrun.time_nonneg k)
    (fun q hq => hrun.time_mono hq.le) hy hr⟩

omit [Ordered S rho hn] in
/-- What was signed before the cut that follows a look was signed at an earlier time. -/
private theorem earlier (hc : Faithful S rho on) {j : Nat} {C : Blk (params (E := E) S hn)}
    {b : FG.Att (Fintype.card V)} (hF : Finds S rho hn (rho.ownKey u) k t C) (hj : j < k + 1)
    (hb : (simTraceAt S rho hn).SignAt (rho.ownKey u) j b) :
    ∃ t' < t, voteOf S rho hn b ∈ sendsAt S rho hn u t' := by
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  obtain ⟨t', ht'⟩ := sign_time hc hb
  obtain ⟨C', hj'⟩ := id hb
  obtain ⟨i, rfl, ℓ', h5, h6, h7, -⟩ := Compose.Growing.attest_source hrun
    (simTraceAt_call_honest S rho hn hc.valid hj') hj'
  obtain ⟨ℓ, hL, -⟩ := hF
  refine ⟨t', lt_of_not_ge fun hle => ?_, i + 1, b, hb, ht', rfl⟩
  have h1 := hrun.time_mono (Nat.lt_succ_iff.1 hj)
  rw [hL.time, ht'] at h1
  obtain rfl : t = t' := by
    refine hle.antisymm (not_lt.1 fun h => absurd h1 (not_le.2 ?_))
    exact (time_lt_succ t).trans_le (time_le h)
  have := looks_once hc hL ⟨h5, h6, h7.trans ht'⟩
  omega

omit [Ordered S rho hn] in
private theorem pair_iff' {b : Name S rho hn} {h : Nat} {J : Name S rho hn} :
    (text S rho hn).justified b = some (h, J) ↔
      0 < (chain S rho hn b).hj ∧ (chain S rho hn b).hj = h ∧ (chain S rho hn b).J = J.root := by
  change (if 0 < (chain S rho hn b).hj then some _ else none) = _ ↔ _
  split_ifs with h0
  · simp only [Option.some.injEq, Prod.mk.injEq, h0, true_and]
    exact and_congr_right fun _ => ⟨fun e => congrArg Name.root e, fun e => Name.ext e⟩
  · simp [h0]

/-- A pair that is to be finalized was justified by a block on the chain. -/
private theorem pending_below (hc : Faithful S rho on) {y : Fin (Fintype.card V)}
    {C : Blk (params (E := E) S hn)} (hF : Finds S rho hn y k t C) {T : Nat}
    (hT : T = (chain S rho hn ⟨C.root⟩).Th) {Λ : FG.Record} {h : Nat} {J : Name S rho hn}
    (hp : Λ.finalityPair (chain S rho hn ⟨T⟩) = some (h, J.root)) :
    ∃ b ≤ (⟨C.root⟩ : Name S rho hn), (text S rho hn).justified b = some (h, J) := by
  have hC := (finds_held hc hF).1
  obtain ⟨ℓ, hL, -⟩ := hF
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hle := fun i (hi : i < k) => simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hi)
  have hy := simTraceAt_call_honest S rho hn hc.valid hL.call
  have hr := reachable hc h0 hle hy
  obtain ⟨⟨T', hT', hTr, hTC, -⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hr C hC
  obtain rfl : T'.root = T := by rw [hTr, hT, chain_eq hc h0 hle hy hC]
  have hTX : (⟨T'.root⟩ : Name S rho hn) ≤ ⟨C.root⟩ :=
    (below_iff hc h0 hle hy hC).2 ⟨T', hT', rfl, hTC⟩
  obtain ⟨h1, -, e⟩ := FG.Record.finalityPair_eq_some.1 hp
  exact ⟨_, hTX, pair_iff'.2
    ⟨Nat.zero_lt_of_lt h1, congrArg Prod.fst e, congrArg Prod.snd e⟩⟩

omit [Ordered S rho hn] in
/-- The pair that a validator may vote for at its turn is still open. -/
private theorem pair_open (hc : Faithful S rho on) {y : Fin (Fintype.card V)}
    {C : Blk (params (E := E) S hn)} (hF : Finds S rho hn y k t C) :
    let σ := chain S rho hn ⟨(chain S rho hn ⟨C.root⟩).Th⟩
    σ.previousHeightJustified → σ.hF < σ.hj := by
  obtain ⟨hC, e⟩ := finds_held hc hF
  obtain ⟨ℓ, hL, -⟩ := hF
  rw [← e]
  exact entry_open (reachable hc (simTraceAt_time_nonneg S rho hn hc.valid k)
    (fun i hi => simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hi))
    (simTraceAt_call_honest S rho hn hc.valid hL.call)) hC

/-! ### The rules -/

omit [Ordered S rho hn] in
private theorem vote_final {a : FG.Att (Fintype.card V)} {h : Nat} {F : Name S rho hn} :
    (voteOf S rho hn a).final = some (h, F) ↔ a.fin = some (h, F.root) := by
  unfold voteOf
  dsimp only
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨q, hq, e⟩
    cases e
    exact hq
  · exact fun h => ⟨_, h, rfl⟩

/-- **The locks of the run of nodes, for signing**, with either setting of the switch. -/
@[expose] noncomputable def locksOf : (on : Bool) → TodayCalls.Run (protocol S rho hn c W η on) →
    SignerLocks V (Name S rho hn)
  | false, r => signerLocks S.k S.c (fun s => ↑((today S rho c W η).committee s))
      (text S rho hn).rank (text S rho hn).record r.knows r.paper
  | true, r => Optimistic.signerLocks S.k S.c (fun s => ↑((today S rho c W η).committee s))
      (text S rho hn).rank (text S rho hn).record r.knows (Optimistic.writes r) r.paper

/-- A lock on a block is one on those below. -/
theorem holds_below : ∀ {on : Bool} {r : TodayCalls.Run (protocol S rho hn c W η on)}
    {t : Nat} {X Y : Name S rho hn}, X ≤ Y → (locksOf on r).holds u t Y →
      (locksOf on r).holds u t X
  | false, _, _, _, _, h, ⟨h1, L, h2, h3⟩ => ⟨h1, L, h2, h.trans h3⟩
  | true, _, _, _, _, h, .inl (.inl ⟨h1, L, h2, h3⟩) => .inl (.inl ⟨h1, L, h2, h.trans h3⟩)
  | true, _, _, _, _, h, .inl (.inr ⟨h1, L, h2, h3⟩) => .inl (.inr ⟨h1, L, h2, h.trans h3⟩)
  | true, _, _, _, _, h, .inr ⟨h1, L, h2, h3⟩ => .inr ⟨h1, L, h2, h.trans h3⟩

/-- **A lock that a node may sign with it holds on paper**, or did up to 2 delays before. -/
theorem holds_sign (hc : Faithful S rho on) (hW : 4 * E.ΔAC ≤ W)
    (hf : (run S rho hn c W η on).Follows) {i : Nat}
    (ho : (run S rho hn c W η on).OwnFirst u t i) {L : Chain.Lock (Name S rho hn)}
    (hL : L ∈ (protocol S rho hn c W η on).keeper.holds
      ((run S rho hn c W η on).within u t i).locks (t / 4)) :
    ∃ t' ≤ t, t ≤ t' + 2 ∧ (locksOf on (run S rho hn c W η on)).holds u t' L.block := by
  obtain ⟨q, hq, hl⟩ := hL
  cases on with
  | false =>
    obtain ⟨L', h4, h5, h6⟩ := TodayCalls.low_within u t i (q, L) hq
    obtain ⟨t', h7, h7', h8, Z, hZ, h9⟩ := TodayCalls.holds_lock hf
      (params (E := E) S hn).two_le_k (params (E := E) S hn).two_le_c (u := u) (t := t)
        (L := L') ⟨q, h4, h6 ▸ hl⟩
    exact ⟨t', h7, h7', h8, Z, hZ, h5.trans h9⟩
  | true =>
    obtain ⟨t', h1, h1', h2⟩ := Optimistic.Link.held_sign hf (assumed hc hW)
      (params (E := E) S hn).two_le_k (params (E := E) S hn).two_le_c ho _ hq hl
    exact ⟨t', h1, h1', h2.imp_right (·.written)⟩

/-- **Honest validators of today's engine sign by the rules** of the paper level, on any network.
`honest t` can be anybody who is honest until time `t`. -/
theorem signedByRules (hc : Faithful S rho on) {honest : Nat → Set V} (until' : ∀ t, ∀ u ∈ honest t,
      ∀ τ ≤ rho.horizon, τ ≤ time E t → rho.point.HonestAt u τ)
    {enough : Name S rho hn → Set V → Prop} (hV : (text S rho hn).Valid enough) (hW : 4 * E.ΔAC ≤ W)
    (hf : (run S rho hn c W η on).Follows) (G D : Nat) :
    SignedByRules (locksOf on (run S rho hn c W η on)) (run S rho hn c W η on).paper
      (text S rho hn).record (text S rho hn).justified (run S rho hn c W η on).knows
        honest (gadget S rho hn c W η G D on) := by
  classical
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  -- what a node knows when it signs is a state between this time and the next
  have known : ∀ u t, ∃ m : TodayCalls.State (protocol S rho hn c W η on),
      (gadget S rho hn c W η G D on).knows u t = m.known ∧ TodayCalls.Sane (text S rho hn) m.known ∧
      TodayCalls.Grows ((run S rho hn c W η on).knows u t) m.known ∧
        TodayCalls.Grows m.known ((run S rho hn c W η on).knows u (t + 1)) := by
    intro u t
    by_cases h : ∃ K, KnowsAt S rho hn c W η on u t K
    · obtain ⟨k, ℓ, i, h1, h2, h3, -⟩ := h.choose_spec
      obtain ⟨g1, g2⟩ := TodayCalls.own_known hf h2
      exact ⟨_, (dite_eq_left h).trans h3,
        ((TodayCalls.fine (r := run S rho hn c W η on) u t).2 i).sane, g1, g2⟩
    · refine ⟨(run S rho hn c W η on).at u t, dite_eq_right h,
        (TodayCalls.at_fine (r := run S rho hn c W η on) u t).sane,
        .refl _, (TodayCalls.at_later hf u (Nat.le_succ t)).2⟩
  -- where a signature comes from
  have names : ∀ {u t x}, x ∈ sendsAt S rho hn u t → ∃ k a,
      (simTraceAt S rho hn).SignAt (rho.ownKey u) k a ∧
        (simTraceAt S rho hn).time k = time E t ∧ x = voteOf S rho hn a := fun hx => hx
  have M := moves hc (e := gadget S rho hn c W η G D on) rfl rfl rfl
  constructor
  · intro u t
    obtain ⟨m, e, -, g1, g2⟩ := known u t
    rw [e]
    exact ⟨g1.1, g2.1, g1.2, g2.2⟩
  · intro u t
    obtain ⟨m, e, h, -⟩ := known u t
    rw [e]
    exact h.below
  · intro u t p
    obtain ⟨m, e, h, -⟩ := known u t
    rw [e]
    exact h.pair p
  · -- it signs for its source, or its record refuses
    intro t u _ X hX T hT
    obtain ⟨C, k, hF, rfl⟩ := (source_iff hc).1 hX
    have hT' : T = ⟨(chain S rho hn ⟨C.root⟩).Th⟩ :=
      have h' := (entry hc (⟨C.root⟩ : Name S rho hn)).1
      first_one hT.first h'.first (hT.2.1.trans h'.2.1.symm) (hV.rules.tree _ _ _ hT.1 h'.1)
    obtain ⟨s, h1, h2, h3⟩ := finds_attests hc hF
    have hTT := (entry hc T).1
    have e1 : (chain S rho hn T).Th = T.root :=
      congrArg Name.root (first_one hTT.first hT.first hTT.2.1 (.inl hTT.1))
    have e2 : (chain S rho hn T).h = (text S rho hn).record.height ⟨C.root⟩ := hT.2.1
    rw [← hT'] at h3
    cases s with
    | some a =>
      obtain ⟨⟨a', Λ'⟩, h4, rfl⟩ := Option.map_eq_some_iff.1 h3
      obtain ⟨-, -, e3, e4, -⟩ := FG.Record.createAtt_some h4
      exact .inl ⟨t, le_rfl, _, ⟨k + 1, a', ⟨C, h1⟩, h2, rfl⟩, e3.trans e2,
        Name.ext (e4.trans e1)⟩
    | none =>
      rcases FG.Record.createAtt_eq_none.1 (Option.map_eq_none_iff.1 h3) with ⟨h4, h5⟩ | h4
      · right
        obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.1 h4
        obtain ⟨j, hj, a, ha, hfin⟩ := (recorded hc ⟨_, h1⟩ _ R).2.1 hR
        obtain ⟨t', ht', hs⟩ := earlier hc hF hj ha
        refine ⟨t', ht', _, hs, ⟨R⟩, fun e => ?_, ?_⟩
        · rw [hR, e1, ← e] at h5
          exact h5 rfl
        · rw [← e2]
          exact vote_final.2 hfin
      · left
        obtain ⟨j, hj, a, ha, e3, e4⟩ := (recorded hc ⟨_, h1⟩ _ _).1 h4
        obtain ⟨t', ht', hs⟩ := earlier hc hF hj ha
        exact ⟨t', ht'.le, _, hs, e3.trans e2, Name.ext (e4.trans e1)⟩
  · -- it signs for its source only
    rintro t u - _ ⟨k, a, hs, ht, rfl⟩
    obtain ⟨C, j, rfl, hF, h1, h2, -⟩ := sign_names hc hs ht
    obtain ⟨ℓ, hL, -⟩ := id hF
    obtain ⟨i, -, -, hK, -⟩ := knows_at (c := c) (W := W) (η := η) (G := G) (D := D) hc hL
    refine ⟨⟨C.root⟩, (hK.chains _).2 ⟨C, (finds_held hc hF).1, rfl⟩,
      (source_iff hc).2 ⟨C, j, hF, rfl⟩, h1, h2, ?_⟩
    obtain ⟨-, i, hi, Y, hY, -, hle⟩ := signed (c := c) (W := W) (η := η) hc
      (p := (a.h, ⟨a.T⟩)) ⟨_, a, hs, ht, rfl⟩
    have hTY : (⟨a.T⟩ : Name S rho hn) ≤ Y := hle.1.1
    rcases hY with ⟨L, hL, hYL⟩ | rfl
    · obtain ⟨t', h4, -, h5⟩ := holds_sign hc hW hf hi hL
      exact .inl ⟨t', h4, holds_below (hTY.trans hYL) h5⟩
    · exact .inr (hTY.trans (TodayCalls.own_known hf hi).2.2)
  · -- a timeout is a second vote
    rintro t u - _ ⟨k, a, hs, ht, rfl⟩ hto
    obtain ⟨C, j, rfl, hF, -, -, -, Λ', h3⟩ := sign_names hc hs ht
    obtain ⟨-, -, -, -, -, -, h4, -, h5⟩ := FG.Record.createAtt_some h3
    have hto : a.timeout = true := hto
    obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.1 fun h => by simp [h5.2 h] at hto
    obtain ⟨q, hq, b, hb, e1, e2⟩ := (recorded hc ⟨_, hs.choose_spec⟩ _ R).1 (.inl hR)
    obtain ⟨t', ht', hs'⟩ := earlier hc hF hq hb
    refine ⟨t', ht', _, hs', e1, fun e => h4 (hR.trans (congrArg some ?_))⟩
    exact e2.symm.trans (congrArg Name.root e)
  · -- what it votes to finalize
    rintro t u - X hX _ ⟨k, a, hs, ht, rfl⟩ h J hJ hh
    obtain ⟨C, j, rfl, hF, h1, h2, hT, Λ', h3⟩ := sign_names hc hs ht
    obtain rfl := Option.some.inj (((source_iff hc).2 ⟨C, j, hF, rfl⟩).symm.trans hX)
    have hsame := justified_same M hV.grows _ _ _ le_rfl h2
    rw [hsame] at hJ
    obtain ⟨g1, g2, g3⟩ := pair_iff'.1 hJ
    have g4 : (chain S rho hn ⟨a.T⟩).h = (text S rho hn).record.height ⟨C.root⟩ := h2.2.1
    have hprev : (chain S rho hn ⟨a.T⟩).previousHeightJustified := ⟨g1, by omega⟩
    have hfin := (FG.Record.createAtt_some h3).2.2.2.2.1
    have hopen := pair_open hc hF
    rw [← hT] at hopen
    by_cases hp : ((simTraceAt S rho hn).state (rho.ownKey u) (j + 1)).record.permits h
        J.root
    · exact .inl (vote_final.2 (hfin.trans (FG.Record.finalityPair_eq_some.2
        ⟨hopen hprev, by rwa [g2, g3], by rw [g2, g3]⟩)))
    right
    have old := recorded hc ⟨_, hs.choose_spec⟩ h
    unfold FG.Record.permits at hp
    rw [not_and_or, not_and_or, not_or, not_or] at hp
    rcases hp with ⟨h4, h5⟩ | h4 | ⟨h4, h5⟩
    · obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.1 h4
      obtain ⟨q, hq, b, hb, e1, e2⟩ := (old R).1 (.inl hR)
      obtain ⟨t', ht', hs'⟩ := earlier hc hF hq hb
      refine ⟨t', ht', _, hs', .inl ⟨e1, .inl fun e => h5 (hR.trans (congrArg some ?_))⟩⟩
      exact e2.symm.trans (congrArg Name.root e)
    · obtain ⟨R, hR⟩ := Finset.nonempty_iff_ne_empty.2 h4
      obtain ⟨q, hq, b, hb, e1, e2⟩ := (old R).2.2 hR
      obtain ⟨t', ht', hs'⟩ := earlier hc hF hq hb
      exact ⟨t', ht', _, hs', .inl ⟨e1, .inr e2⟩⟩
    · obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.1 h4
      obtain ⟨q, hq, b, hb, e1⟩ := (old R).2.1 hR
      obtain ⟨t', ht', hs'⟩ := earlier hc hF hq hb
      refine ⟨t', ht', _, hs', .inr ⟨⟨R⟩, fun e => h5 (hR.trans (congrArg some ?_)),
        vote_final.2 e1⟩⟩
      exact congrArg Name.root e
  · -- it votes to finalize only what is justified
    rintro t u - _ ⟨k, a, hs, ht, rfl⟩ ⟨h, J⟩ hp
    obtain ⟨C, j, -, hF, h1, h2, e4, Λ', h3⟩ := sign_names hc hs ht
    refine ⟨_, (source_iff hc).2 ⟨C, j, hF, rfl⟩, ?_⟩
    have hfin := (FG.Record.createAtt_some h3).2.2.2.2.1
    rw [vote_final.1 hp] at hfin
    exact pending_below hc hF e4 hfin.symm
  · -- nobody forges votes
    rintro v t b hb u hu x ⟨a, ha, e⟩
    cases e
    rcases TodayCalls.from_blocks (TodayCalls.at_fine v t) hb with rfl | ⟨τ, h1, h2⟩
    · exact absurd (onChain_genesis hc ▸ ha) (Set.notMem_empty a)
    obtain ⟨t', h3, j, h4, h5⟩ := att_signed S rho hn c W η hc v τ b h2 _
      (fun _ h hτ => until' _ _ hu _ h (hτ.trans (time_le h1))) ha rfl
    exact ⟨t', by omega, j, a, h4, h5, rfl⟩
  · -- a block is right above its parent
    intro s p Q hQ
    obtain ⟨-, ⟨h1, -, h2, -⟩, -⟩ := hf.proposes s p Q hQ
    have h5 : Q.parent ⋖ Q.block := by
      refine ⟨h2, fun a h3 h4 => ?_⟩
      rw [h1] at h3
      rcases parent_next hc h3.le h4.le with h | h
      · exact h3.ne h.symm
      · exact h4.ne h
    exact ⟨h5, slot_step hc h5⟩

end Consensus.Layers.Slots.TodayRun
end
