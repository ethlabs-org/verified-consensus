module
public import ConsensusLeanLayers.Slots.TodayRunObligations
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # In what order things reach a node, in a run of today's engine

`sleeps` and `unforged`, two of the three parts of `Messages`. The third one, and all of it, are in
`TodayRunMessages`.

**Sleep** (`sleeps`). A node that is not up at a tick and gets a call in the step after it was
asleep at the tick, so it restarted in between. The restart is no later than the call, and at one
time a restart comes before all else (`restart_before`). So it is the first call of the step.

**Finality votes** (`unforged`). A vote on the chain of a block is in a block that the node took
before it, or in this one (`below_accepted`). An honest validator signed it before the node took
that block (`accept_source`). The case to watch is a block that a node makes itself, at the time of
a tick, since validators sign at that time too. Its votes were in the node's pool when the tick
began, and what the pool holds then came at an earlier time (`before_tick`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

/-! ## The event that a cut belongs to -/

section Event

variable {P : Goldilocks.Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
  {dg : Digest (List (FG.Att P.n)) A.Payload} {y : Fin P.n} {st : NodeState A} {t : Time}
  {e : Node.Event A}

/-- A finality cut belongs to a tick or to a delivery. -/
theorem fg_event {l : FGLabel P A.Payload} (h : Cut.fg l ∈ (Node.exec proposer dg y st t e).2) :
    (∃ x due, e = .tick x due) ∨ e.phase = 2 := by
  cases l with
  | block B acc =>
    have hev : e = .block B ∨ ∃ x due, e = .tick x due :=
      Compose.event_of_mem_exec proposer dg y st t e h
    rcases hev with rfl | hev
    exacts [Or.inr rfl, Or.inl hev]
  | attestation a =>
    obtain rfl : e = .attestation a := Compose.event_of_mem_exec proposer dg y st t e h
    exact Or.inr rfl
  | attest C s => exact Or.inl (Compose.event_of_mem_exec proposer dg y st t e h)

/-- A signature is made in a tick. -/
theorem sign_event {C : A.Blk} {s : Option (FG.Att P.n)}
    (h : Cut.fg (.attest C s) ∈ (Node.exec proposer dg y st t e).2) : ∃ x due, e = .tick x due :=
  Compose.event_of_mem_exec proposer dg y st t e h

/-- The event of a restart is the restart. -/
theorem restart_event {ℓ : ACLabel A} (hℓ : ℓ.call = .restart)
    (h : Cut.ac ℓ ∈ (Node.exec proposer dg y st t e).2) : e = .restart := by
  simpa only [hℓ] using Compose.event_of_mem_exec proposer dg y st t e h

theorem tick_phase {x : Nat} {due : Bool} : (Node.Event.tick x due : Node.Event A).phase = 1 := rfl

theorem phase_zero (h : e.phase ≤ 0) : e = .restart := by
  cases e with
  | restart => rfl
  | _ => exact absurd h (by simp [Node.Event.phase])

/-- A restart has one cut. -/
theorem restart_cuts {i : Nat} {c : Cut A}
    (h : (Node.exec proposer dg y st t (.restart : Node.Event A)).2[i]? = some c) :
    i = 0 ∧ ∃ ℓ : ACLabel A, c = .ac ℓ ∧ ℓ.call = .restart := by
  cases i with
  | zero => exact ⟨rfl, _, (Option.some.inj h).symm, rfl⟩
  | succ i => cases h

end Event

/-! ## The order of calls at one time -/

section Trace

variable {sp : AC.ACParams} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}

/-- A call is a cut of a handler of its node. -/
theorem call_event (hrun : Growing.GoldilocksRun proposer dg H tr ini) {y : Fin sp.n} {q : Nat}
    {c : Cut (goldilocksNode sp)} (hy : y ∈ H (tr.time q)) (hc : tr.CallAt y q c) :
    ∃ j e, j ≤ q ∧ tr.GroupAt proposer dg y j (tr.time q) e ∧
      c ∈ (Node.exec proposer dg y (tr.state y j) (tr.time q) e).2 ∧
      (Node.exec proposer dg y (tr.state y j) (tr.time q) e).2[q - j]? = some c := by
  obtain ⟨j, e, hg, hjq, hq⟩ := hrun.grouped y q c hc hy
  have hk : q - j < (Node.exec proposer dg y (tr.state y j) (tr.time q) e).2.length := by
    have : q < j + (Node.exec proposer dg y (tr.state y j) (tr.time q) e).2.length := hq
    omega
  have hl := (hg.2.1 (q - j) hk).2.2.2.2
  rw [Nat.add_sub_cancel' hjq, hc.2] at hl
  have he : (Node.exec proposer dg y (tr.state y j) (tr.time q) e).2[q - j]? = some c :=
    (List.getElem?_eq_getElem hk).trans hl.symm
  exact ⟨j, e, hjq, hg, List.mem_of_getElem? he, he⟩

/-- **What comes before a tick comes at an earlier time**, if it is a block or an attestation. -/
theorem before_tick (hrun : Growing.GoldilocksRun proposer dg H tr ini) {y : Fin sp.n}
    {j₀ q x : Nat} {due : Bool} {t : Time} {l : FGLabel sp.toParams (AC.Payload sp.n)}
    (hy : y ∈ H t) (hg : tr.GroupAt proposer dg y j₀ t (.tick x due)) (hq : q < j₀)
    (hc : tr.CallAt y q (.fg l)) : tr.time q < t := by
  have ht : tr.time j₀ = t := (hg.2.1 0 (List.length_pos_of_ne_nil hg.1)).2.1
  refine lt_of_le_of_ne (ht ▸ hrun.time_mono hq.le) fun he => ?_
  obtain ⟨j, e, hjq, hge, hm, -⟩ := call_event hrun (he ▸ hy) hc
  rw [he] at hge hm
  have hph := hrun.phase_order y y j j₀ t e _ hy hy hge hg (by omega) (Or.inl rfl)
  have htick : ∃ x due, e = .tick x due := (fg_event hm).resolve_right fun h => by
    rw [h, tick_phase] at hph
    omega
  obtain ⟨x', due', rfl⟩ := htick
  have := hrun.tick_unique y j j₀ t hy ⟨x', due', hge⟩ ⟨x, due, hg⟩
  omega

/-- An accepted block is one that was delivered, or the node's own, made in a tick from the
attestations that its pool held before the tick. -/
theorem accept_cases (hrun : Growing.GoldilocksRun proposer dg H tr ini) {y : Fin sp.n} {k : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hy : y ∈ H (tr.time k)) (hB : tr.AcceptAt y k B) :
    tr.pos k = 0 ∨ ∃ j₀ x due, k = j₀ + 2 ∧
      tr.GroupAt proposer dg y j₀ (tr.time k) (.tick x due) ∧
      (∀ a ∈ B.fgPayload, a ∈ (tr.state y j₀).fg.atts) ∧
      (∃ ℓ, tr.CallAt y j₀ (.ac ℓ)) ∧ ∃ ℓ, tr.CallAt y (j₀ + 1) (.ac ℓ) := by
  have hpref := (hrun.upTo (hrun.time_nonneg k)).toLocalRun
  have hB' := (RunTrace.upTo_acceptAt tr).2 ⟨le_rfl, hB⟩
  rcases Compose.blockCall_cases hpref hy hB' with hg | ⟨j₀, x, due, hk, hg, -, d, p, -, hmk, -,
    ⟨ℓ₀, h₀⟩, ⟨ℓ₁, h₁⟩, -⟩
  · left
    have hg := ((RunTrace.upTo_groupAt hrun.time_mono).1 hg).2
    exact (hg.2.1 0 (List.length_pos_of_ne_nil hg.1)).2.2.2.1
  · right
    refine ⟨j₀, x, due, hk, ((RunTrace.upTo_groupAt hrun.time_mono).1 hg).2, fun a ha => ?_,
      ⟨ℓ₀, ((Trace.upTo_callAt _).1 h₀).2⟩, ℓ₁, ((Trace.upTo_callAt _).1 h₁).2⟩
    rw [RunTrace.upTo_state_of_le hrun.time_mono (hrun.time_mono (by omega))] at hmk
    rw [hmk] at ha
    exact (List.mem_filter.1 ha).1

/-- **An attestation of an honest validator in a block that a node takes was signed before**, and
at an earlier time if the block is the node's own. -/
theorem accept_source (hrun : Growing.GoldilocksRun proposer dg H tr ini) {y : Fin sp.n} {k : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hy : y ∈ H (tr.time k)) (hB : tr.AcceptAt y k B)
    {a : FG.Att sp.n} (ha : a ∈ B.fgPayload) (hav : a.val ∈ H (tr.time k)) :
    ∃ j, tr.SignAt a.val j a ∧ tr.time j ≤ tr.time k ∧
      (tr.pos k ≠ 0 → tr.time j < tr.time k) := by
  rcases accept_cases hrun hy hB with h0 | ⟨j₀, x, due, hk, hg, hpool, -⟩
  · obtain ⟨j, hj, hs⟩ := hrun.att_unforgeable y k a hy (Or.inr ⟨B, ⟨true, hB⟩, ha⟩) hav
    exact ⟨j, hs, hrun.time_mono hj.le, fun h => absurd h0 h⟩
  · have hd := hrun.time_nonneg k
    have hpref := (hrun.upTo hd).toLocalRun
    have hm := hpool a ha
    rw [← RunTrace.upTo_state_of_le hrun.time_mono (d := tr.time k)
      (hrun.time_mono (by omega : j₀ ≤ k))] at hm
    obtain ⟨q, hq, hp⟩ := Healing.pool_processed hpref hy hm
    have hp := ((RunTrace.upTo_processAttAt tr).1 hp).2
    have hlt : tr.time q < tr.time k := by
      rcases hp with hp | ⟨B', hB', -⟩
      · exact before_tick hrun hy hg hq hp
      · exact before_tick hrun hy hg hq hB'
    obtain ⟨j, hj, hs⟩ := hrun.att_unforgeable y q a (hrun.antitone hlt.le hy)
      (hp.imp_right fun ⟨B', hB', ha'⟩ => ⟨B', ⟨true, hB'⟩, ha'⟩) (hrun.antitone hlt.le hav)
    have := (hrun.time_mono hj.le).trans_lt hlt
    exact ⟨j, hs, this.le, fun _ => this⟩

/-- A node takes its own block at a later time than all blocks before it. -/
theorem accept_before_own (hrun : Growing.GoldilocksRun proposer dg H tr ini) {y : Fin sp.n}
    {k k' : Nat} {B B' : AC.Blk sp.n (List (FG.Att sp.n))} (hy : y ∈ H (tr.time k))
    (hB : tr.AcceptAt y k B) (hpos : tr.pos k ≠ 0) (hB' : tr.AcceptAt y k' B') (hk' : k' < k) :
    tr.time k' < tr.time k := by
  rcases accept_cases hrun hy hB with h0 | ⟨j₀, x, due, hk, hg, -, ⟨ℓ₀, h₀⟩, ℓ₁, h₁⟩
  · exact absurd h0 hpos
  · have hlt : k' < j₀ := by
      by_contra hc
      have hl := hB'.2
      rcases (by omega : k' = j₀ ∨ k' = j₀ + 1) with rfl | rfl
      · rw [h₀.2] at hl
        cases hl
      · rw [h₁.2] at hl
        cases hl
    exact before_tick hrun hy hg hlt hB'

/-- **What is on the chain of a block that a node takes, the node has taken**, by then. -/
theorem below_accepted (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {k : Nat}
    {B X : AC.Blk sp.n (List (FG.Att sp.n))} (hy : y ∈ H (tr.time k)) (hB : tr.AcceptAt y k B)
    (hXB : Goldilocks.Anc (tr.HonestBlocksAt H) X B) :
    X = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∨
      ∃ k' ≤ k, tr.AcceptAt y k' X := by
  have hd := hrun.time_nonneg k
  have hpref := (hrun.upTo hd).toLocalRun
  have hle : ∀ q < k + 1, tr.time q ≤ tr.time k := fun q hq => hrun.time_mono (by omega)
  have hmem := Healing.accept_mem_from hpref hy ((RunTrace.upTo_acceptAt tr).2 ⟨le_rfl, hB⟩)
  have hst := Trace.upTo_state tr y hle
  have hreach := Compose.fg_reachable hpref hy (k + 1)
  have hanc := ProtocolBlocks.anc_of_anc_universe hreach
    (Compose.Growing.honest_blocks_coherent hrun hnc)
    (fun Z hZ => ⟨y, k + 1, _, hd, hle, hy, hst ▸ hZ⟩) hXB hmem
  have hX : X ∈ ((tr.upTo (tr.time k)).state y (k + 1)).fg.tree := by
    rcases hanc.cases_head with rfl | ⟨Z, hZ, -⟩
    · exact hmem
    · exact hZ.1
  refine (Compose.tree_cases hpref hy hX).imp_right fun ⟨k', hk', h⟩ => ⟨k', by omega, ?_⟩
  exact ((RunTrace.upTo_acceptAt tr).1 h).2

/-- A block that a node held while honest and that has the root of genesis is genesis. -/
theorem held_genesis (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {X : AC.Blk sp.n (List (FG.Att sp.n))} (hX : X ∈ tr.HonestBlocksAt H)
    (hr : X.root = sp.genesisRoot) :
    X = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload := by
  obtain ⟨y, i, t, ht, hle, hy, hX⟩ := hX
  have hpref := (hrun.upTo ht).toLocalRun
  rw [← Trace.upTo_state tr y hle] at hX
  exact (Compose.tree_cases hpref hy hX).resolve_right fun ⟨k, _, hk⟩ =>
    (Compose.accept_facts hpref hy hk).2.2.2 hr

/-- A validator signs at a public time. -/
theorem sign_public (hrun : Growing.GoldilocksRun proposer dg H tr ini) {y : Fin sp.n} {k : Nat}
    {a : FG.Att sp.n} (hy : y ∈ H (tr.time k)) (hs : tr.SignAt y k a) :
    sp.toParams.IsPublic (tr.time k) := by
  obtain ⟨src, hc⟩ := hs
  obtain ⟨j, e, -, hg, hm, -⟩ := call_event hrun hy hc
  obtain ⟨x, due, rfl⟩ := sign_event hm
  exact hrun.tick_public y j _ hy ⟨x, due, hg⟩

/-- **At one time a restart comes first**: a call at the time of a restart of its node is a
restart or comes after it. -/
theorem restart_before (hrun : Growing.GoldilocksRun proposer dg H tr ini) {y : Fin sp.n}
    {k q : Nat} (hy : y ∈ H (tr.time k)) (hk : tr.RestartAt y k) (hq : tr.IsCall y q)
    (ht : tr.time q = tr.time k) (hqk : q < k) : tr.RestartAt y q := by
  obtain ⟨ℓ, hc, hℓ⟩ := hk
  obtain ⟨c, hcq⟩ := hq
  obtain ⟨j, e, hjk, hg, hm, hix⟩ := call_event hrun hy hc
  obtain rfl := restart_event hℓ hm
  have h0 := (restart_cuts hix).1
  obtain rfl : j = k := by omega
  obtain ⟨j', e', hjq, hg', -, hix'⟩ := call_event hrun (ht ▸ hy) hcq
  rw [ht] at hg' hix'
  have hph := hrun.phase_order y y j' j _ e' _ hy hy hg' hg (by omega) (Or.inl rfl)
  obtain rfl := phase_zero hph
  obtain ⟨-, ℓ', rfl, hℓ'⟩ := restart_cuts hix'
  exact ⟨ℓ', hcq, hℓ'⟩

end Trace

/-! ## Lists -/

/-- In a sorted list in which whatever has calls has a restart at or before it, the calls start
with a restart. -/
theorem flatMap_restart {β : Type} (f : Nat → List β) (P : β → Prop) :
    ∀ l : List Nat, l.Pairwise (· < ·) →
      (∀ k ∈ l, f k ≠ [] → ∃ r ∈ l, r ≤ k ∧ ∃ b bs, f r = b :: bs ∧ P b) →
        l.flatMap f = [] ∨ ∃ b bs, l.flatMap f = b :: bs ∧ P b
  | [], _, _ => Or.inl rfl
  | a :: l, hs, h => by
    rw [List.flatMap_cons]
    obtain ⟨ha, hs⟩ := List.pairwise_cons.1 hs
    by_cases hf : f a = []
    · rw [hf, List.nil_append]
      refine flatMap_restart f P l hs fun k hk hne => ?_
      obtain ⟨r, hr, hrk, b, bs, hb, hP⟩ := h k (List.mem_cons_of_mem _ hk) hne
      rcases List.mem_cons.1 hr with rfl | hr
      · rw [hf] at hb
        cases hb
      · exact ⟨r, hr, hrk, b, bs, hb, hP⟩
    · right
      obtain ⟨r, hr, hra, b, bs, hb, hP⟩ := h a List.mem_cons_self hf
      rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨b, bs ++ l.flatMap f, by rw [hb, List.cons_append], hP⟩
      · exact absurd (ha r hr) (by omega)

/-! ## The engine -/

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V) {on : Bool}

omit [Fintype V] [DecidableEq V] in
theorem time_succ (T : Nat) : time E (T + 1) = time E T + E.ΔAC := by
  unfold time
  push_cast
  ring

omit [Fintype V] [DecidableEq V] in
theorem time_nonneg (T : Nat) : 0 ≤ time E T :=
  Int.mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le

omit [Fintype V] [DecidableEq V] in
theorem time_mono {T T' : Nat} (h : T ≤ T') : time E T ≤ time E T' :=
  Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 h) E.ΔAC_pos.le

omit [Fintype V] [DecidableEq V] in
theorem lt_of_time_lt {T T' : Nat} (h : time E T < time E T') : T < T' := by
  by_contra hc
  exact absurd (time_mono (E := E) (not_lt.1 hc)) (not_le.2 h)

/-- A labelled cut is one of the cuts of the events. -/
theorem lt_cuts {k : Nat} (h : (simTraceAt S rho hn).label k ≠ none) :
    k < cutMap S rho hn rho.events.length := by
  rw [simTraceAt_eq, simTrace_label] at h
  rw [← length_allCuts]
  by_contra hc
  exact h (by rw [List.getElem?_eq_none (not_lt.1 hc)]; rfl)

omit [DecidableEq V] in
/-- The key of a validator that is honest at a time is an honest key then. -/
theorem honest_key {x : V} {t : Time} (hx : rho.point.HonestAt x t) :
    rho.ownKey x ∈ honestKeysAt S rho t := by
  rw [mem_honestKeysAt_iff, show rho.key (rho.ownKey x) = x from rho.key.apply_symm_apply x]
  exact fun h => hx (rho.faultyAt_mono (min_le_left _ _) h)

/-- **A node is honest and awake when it is called**, and the run reaches this time. -/
theorem call_up (hv : rho.ExecutionValid) {v : V} {k : Nat}
    (h : (simTraceAt S rho hn).IsCall (rho.ownKey v) k) :
    rho.point.HonestAt v ((simTraceAt S rho hn).time k) ∧
      E.awake v ((simTraceAt S rho hn).time k) = true ∧
      (simTraceAt S rho hn).time k ≤ rho.horizon := by
  have hs := hv.toStructuralValid
  have hkey : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
  obtain ⟨haw, -, hh⟩ := (simTraceAt_awake_bounds S rho hn _ _).1
    (simTraceAt_awake_of_call S rho hn hs h)
  obtain ⟨c, hc⟩ := h
  have hy := simTraceAt_call_honest S rho hn hs hc
  rw [mem_honestKeysAt_iff, min_eq_left hh, hkey] at hy
  exact ⟨hy, hkey ▸ haw, hh⟩

/-- A restart gives a restart, and then nothing but votes that it casts. -/
theorem callsOf_restart {v : V} {k : Nat}
    (h : (simTraceAt S rho hn).RestartAt (rho.ownKey v) k) :
    ∃ l, callsOf S rho hn k = .restart :: l := by
  obtain ⟨ℓ, hc, hℓ⟩ := h
  refine ⟨ℓ.emits.map fun e => voteCall S rho hn e.msg, ?_⟩
  unfold callsOf
  rw [hc.2]
  simp only [hℓ, List.singleton_append]

/-- A cut that gives a call has a label. -/
theorem label_of_callsOf {k : Nat} (h : callsOf S rho hn k ≠ []) :
    (simTraceAt S rho hn).label k ≠ none := by
  intro hl
  refine h ?_
  unfold callsOf
  rw [hl]

/-- A call belongs to a cut of the step. -/
theorem mem_calls {v : V} {T : Nat} {x : TodayCalls.Call V (Name S rho hn)} :
    x ∈ calls S rho hn v T ↔ ∃ k < cutMap S rho hn rho.events.length,
      InStep S rho hn v T k ∧ x ∈ callsOf S rho hn k := by
  unfold calls
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq, and_assoc]

/-- A cut of a step is no later than the end of the step. -/
theorem inStep_le {v : V} {T k : Nat} (h : InStep S rho hn v T k) :
    (simTraceAt S rho hn).time k ≤ time E T := by
  have h := h.2
  split_ifs at h
  · exact h.2
  · exact h.2.le

/-- **After a tick at which a node was not up, it restarts first.** -/
theorem sleeps [Ordered S rho hn] (c W η : Time) (hc : Faithful S rho on) (v : V) (t : Nat)
    (hup : ¬ (run S rho hn c W η on).up v t) :
    (run S rho hn c W η on).own v t = none ∧
      ((run S rho hn c W η on).calls v (t + 1) = [] ∧ ¬ (run S rho hn c W η on).up v (t + 1) ∨
        ∃ l, (run S rho hn c W η on).calls v (t + 1) = .restart :: l) := by
  classical
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hs := hc.valid
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hkey : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
  change ¬ (rho.point.HonestAt v (time E t) ∧ E.awake v (time E t) = true ∧
    time E t ≤ rho.horizon) at hup
  -- a node that is up later restarted after the tick, no later than that
  have key : ∀ u, time E t ≤ u → rho.point.HonestAt v u → E.awake v u = true → u ≤ rho.horizon →
      ∃ r, (simTraceAt S rho hn).RestartAt (rho.ownKey v) r ∧
        time E t < (simTraceAt S rho hn).time r ∧ (simTraceAt S rho hn).time r ≤ u := by
    intro u htu hh haw hu
    have hsl : E.awake v (time E t) ≠ true := fun h =>
      hup ⟨fun hf => hh (rho.point.faultyAt_mono htu hf), h, htu.trans hu⟩
    have hlt : time E t < u := lt_of_le_of_ne htu fun h => hsl (h ▸ haw)
    refine simTraceAt_restart_at_wake S rho hn hs _ (time E t) u (honest_key S rho hh)
      (time_nonneg t) hlt (fun h => hsl ?_) ((simTraceAt_awake_bounds S rho hn _ _).2
        ⟨by rwa [hkey], (time_nonneg t).trans htu, hu⟩)
    have h := ((simTraceAt_awake_bounds S rho hn _ _).1 h).1
    rwa [hkey] at h
  have step : ∀ r, (simTraceAt S rho hn).RestartAt (rho.ownKey v) r →
      time E t < (simTraceAt S rho hn).time r → (simTraceAt S rho hn).time r ≤ time E (t + 1) →
      r ∈ (List.range (cutMap S rho hn rho.events.length)).filter
        (InStep S rho hn v (t + 1)) := by
    intro r hr h1 h2
    obtain ⟨ℓ, hcr, hℓ⟩ := id hr
    refine List.mem_filter.2 ⟨List.mem_range.2 (lt_cuts S rho hn (by rw [hcr.2]; simp)),
      decide_eq_true ⟨hcr.1, ?_⟩⟩
    simp only [hr, ite_true]
    exact ⟨by rw [time_succ]; linarith, h2⟩
  refine ⟨?_, ?_⟩
  · change own S rho hn v t = none
    unfold own
    refine dite_eq_right ?_
    rintro ⟨B, k, hB, -, htk⟩
    exact hup (htk ▸ call_up S rho hn hv ⟨_, hB⟩)
  have main := flatMap_restart (callsOf S rho hn) (· = .restart)
    ((List.range (cutMap S rho hn rho.events.length)).filter (InStep S rho hn v (t + 1)))
    (List.pairwise_lt_range.filter _) (by
      intro k hk hne
      have hin : InStep S rho hn v (t + 1) k := of_decide_eq_true (List.mem_filter.1 hk).2
      obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 (label_of_callsOf S rho hn hne)
      have hcall : (simTraceAt S rho hn).IsCall (rho.ownKey v) k := ⟨c', hin.1, hc'⟩
      obtain ⟨hh, haw, hu⟩ := call_up S rho hn hv hcall
      by_cases hrk : (simTraceAt S rho hn).RestartAt (rho.ownKey v) k
      · obtain ⟨l, hl⟩ := callsOf_restart S rho hn hrk
        exact ⟨k, hk, le_rfl, _, _, hl, rfl⟩
      have h2 := hin.2
      simp only [hrk, ite_false] at h2
      rw [time_succ, add_sub_cancel_right] at h2
      obtain ⟨r, hr, h3, h4⟩ := key _ h2.1 hh haw hu
      have hrk' : r ≤ k := by
        by_contra hlt
        have hle := hrun.time_mono (not_le.1 hlt).le
        have he := le_antisymm hle h4
        exact hrk (restart_before hrun (honest_key S rho (he ▸ hh)) hr hcall he (not_le.1 hlt))
      obtain ⟨l, hl⟩ := callsOf_restart S rho hn hr
      exact ⟨r, step r hr h3 (h4.trans (by rw [time_succ]; exact h2.2.le)), hrk', _, _, hl, rfl⟩)
  rcases main with h | ⟨b, l, hl, rfl⟩
  · refine Or.inl ⟨h, fun ⟨hh, haw, hu⟩ => ?_⟩
    obtain ⟨r, hr, h1, h2⟩ := key _ (time_mono (Nat.le_succ t)) hh haw hu
    obtain ⟨l, hl⟩ := callsOf_restart S rho hn hr
    have := List.flatMap_eq_nil_iff.1 h r (step r hr h1 h2)
    rw [hl] at this
    cases this
  · exact Or.inr ⟨l, hl⟩

/-- **The cut at which a node takes a block** of a step: before the end of the step, or in its tick
if the block is its own. -/
theorem taken_at [Ordered S rho hn] {c W η : Time} {v : V} {t : Nat} {b : Name S rho hn}
    (hb : (run S rho hn c W η on).own v t = some b ∨
      .block b ∈ (run S rho hn c W η on).calls v t) :
    ∃ B k, (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B ∧ b = ⟨B.root⟩ ∧
      ((simTraceAt S rho hn).time k < time E t ∨
        (simTraceAt S rho hn).time k = time E t ∧ (simTraceAt S rho hn).pos k ≠ 0) := by
  classical
  rcases hb with hb | hb
  · change own S rho hn v t = some b at hb
    unfold own at hb
    dsimp only at hb
    split_ifs at hb with h
    obtain ⟨k, h1, h2, h3⟩ := h.choose_spec
    exact ⟨_, k, h1, (Option.some.inj hb).symm, Or.inr ⟨h3, h2⟩⟩
  · obtain ⟨k, -, hin, hk⟩ := (mem_calls S rho hn).1 hb
    unfold callsOf at hk
    split at hk
    · rename_i B hl
      split_ifs at hk
      · refine ⟨B, k, ⟨hin.1, hl⟩, TodayCalls.Call.block.inj (List.mem_singleton.1 hk),
          Or.inl ?_⟩
        have hnr : ¬ (simTraceAt S rho hn).RestartAt (rho.ownKey v) k := by
          rintro ⟨ℓ, hcr, -⟩
          have := hl.symm.trans hcr.2
          cases this
        have h2 := hin.2
        simp only [hnr, ite_false] at h2
        exact h2.2
      · cases hk
    · rename_i ℓ hl
      exfalso
      rcases List.mem_append.1 hk with h | h
      · split at h
        · cases List.mem_singleton.1 h
        · cases List.mem_singleton.1 h
        · cases h
      · obtain ⟨e, -, he⟩ := List.mem_map.1 h
        cases he
    · cases hk

/-- **A block brings a finality vote of a validator only after the validator signed it**, if this
validator is still honest when the node takes the block. -/
theorem att_signed [Ordered S rho hn] (c W η : Time) (hc : Faithful S rho on) (v : V) (t : Nat)
    (b : Name S rho hn)
    (hb : (run S rho hn c W η on).own v t = some b ∨ .block b ∈ (run S rho hn c W η on).calls v t)
    (u : V) (hu : ∀ τ ≤ rho.horizon, τ ≤ time E t → rho.point.HonestAt u τ)
    {a : FG.Att (Fintype.card V)}
    (ha : a ∈ onChain S rho hn b) (hau : u = rho.key a.val) :
    ∃ t' < t, ∃ j, (simTraceAt S rho hn).SignAt (rho.ownKey u) j a ∧
      (simTraceAt S rho hn).time j = time E t' := by
  classical
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hs := hc.valid
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc := noCollRun_simTraceAt S rho hn hs hc.digests
  have hcoh := Compose.Growing.honest_blocks_coherent hrun hnc
  obtain ⟨B, k, hacc, rfl, htk⟩ := taken_at S rho hn hb
  obtain ⟨hh, -, hhor⟩ := call_up S rho hn hv ⟨_, hacc⟩
  have hy := honest_key S rho hh
  -- the block with the vote, on the chain of this one
  obtain ⟨b', X, hbelow, hX, haX⟩ := ha
  have hu' := hau
  have hkt : (simTraceAt S rho hn).time k ≤ time E t := htk.elim (·.le) (·.1.le)
  have hav : ∀ {q}, (simTraceAt S rho hn).time q ≤ (simTraceAt S rho hn).time k →
      a.val ∈ honestKeysAt S rho ((simTraceAt S rho hn).time q) := by
    intro q hq
    rw [mem_honestKeysAt_iff, min_eq_left (hq.trans hhor), ← hu']
    exact hu _ (hq.trans hhor) (hq.trans hkt)
  have hBheld : B ∈ held S rho hn := by
    have hle : ∀ q < k + 1, (simTraceAt S rho hn).time q ≤ (simTraceAt S rho hn).time k :=
      fun q hq => hrun.time_mono (by omega)
    refine ⟨rho.ownKey v, k + 1, _, hrun.time_nonneg k, hle, hy, ?_⟩
    have := Healing.accept_mem_from (hrun.upTo (hrun.time_nonneg k)).toLocalRun hy
      ((RunTrace.upTo_acceptAt _).2 ⟨le_rfl, hacc⟩)
    rwa [Trace.upTo_state _ _ hle] at this
  have hXB : Goldilocks.Anc (held S rho hn) X B := by
    rcases hbelow with rfl | h0 | ⟨A, B', hA, hB', hanc⟩
    · rw [hcoh.1 hX.1 hBheld hX.2]
      exact .refl
    · have := held_genesis hrun hX.1 (hX.2.trans h0)
      rw [this] at haX
      exact absurd haX List.not_mem_nil
    · rw [hcoh.1 hX.1 hA.1 (hX.2.trans hA.2.symm), ← hcoh.1 hB'.1 hBheld hB'.2]
      exact hanc
  rcases below_accepted hrun hnc hy hacc hXB with rfl | ⟨k', hk', hacc'⟩
  · exact absurd haX List.not_mem_nil
  have hle := hrun.time_mono hk'
  obtain ⟨j, hsign, hj, hown⟩ := accept_source hrun (hrun.antitone hle hy) hacc' haX
    (hav hle)
  have hjt : (simTraceAt S rho hn).time j < time E t := by
    rcases htk with h | ⟨h, hpos⟩
    · exact (hj.trans hle).trans_lt h
    · rw [← h]
      rcases hk'.eq_or_lt with rfl | hlt
      · exact hown hpos
      · exact hj.trans_lt (accept_before_own hrun hy hacc hpos hacc' hlt)
  obtain ⟨m, hm⟩ := sign_public hrun (hav (hj.trans hle)) hsign
  have hm0 : 0 ≤ m := by
    have h0 := hrun.time_nonneg j
    rw [hm] at h0
    exact nonneg_of_mul_nonneg_right h0 E.ΔAC_pos
  have hT : (simTraceAt S rho hn).time j = time E m.toNat := by
    rw [hm]
    unfold time
    rw [Int.toNat_of_nonneg hm0]
    exact mul_comm _ _
  refine ⟨m.toNat, lt_of_time_lt (E := E) (hT ▸ hjt), j, ?_, hT⟩
  rw [hu']
  have e' : rho.ownKey (rho.key a.val) = a.val := rho.key.symm_apply_apply a.val
  rwa [e']

/-- So it is with the votes to leave a height. -/
theorem unforged [Ordered S rho hn] (c W η : Time) (hc : Faithful S rho on) (v : V) (t : Nat)
    (b : Name S rho hn)
    (hb : (run S rho hn c W η on).own v t = some b ∨ .block b ∈ (run S rho hn c W η on).calls v t)
    (u : V) (hu : u ∈ (run S rho hn c W η on).honest) (p : Nat × Name S rho hn)
    (hp : (u, p) ∈ (text S rho hn).record.leaving b) :
    ∃ t' < t, p ∈ (run S rho hn c W η on).signs u t' := by
  obtain ⟨a, ha, hpa⟩ := hp
  obtain ⟨hu', rfl⟩ := Prod.mk.inj hpa
  obtain ⟨t', ht, j, hj, hjt⟩ := att_signed S rho hn c W η hc v t b hb u
    (fun _ hτ _ hf => hu (rho.faultyAt_mono hτ hf)) ha hu'
  exact ⟨t', ht, j, a, hj, hjt, rfl⟩

end Consensus.Layers.Slots.TodayRun
end
