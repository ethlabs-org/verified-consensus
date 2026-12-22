module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.OnRuns
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Accountable
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Active
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # From the run of a protocol to the calls of its Goldilocks node

The statement reads the node of a protocol between the events of a run; the proofs follow the
node's calls, several to an event. `TraceLink` is what connects the two, and each protocol proves it
once. From it follow, for dynasties:

* `TraceLink.finalFacts`: the three facts about a node that `faultsBelow_of_active` uses;
* `TraceLink.tablesBelow` and `TraceLink.tablesShort`: `FaultsBelow` and `NoFaultyQuorum` in the
  terms of the healthy and the sleepy proofs;
* `TraceLink.heldRun`: what accountability uses. -/

namespace Consensus.Goldilocks.DynastyRule
open Model FG TableRule ProtocolBlocks Consensus.Goldilocks.Store

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {N : Host F (pubOf E)} {rho : Run F E}

/-- The key of `v`, as a validator of the node's parameters. -/
def ownOf (rho : Run F E) {n : Nat} (hn : n = Fintype.card V) (v : V) : Fin n :=
  Fin.cast hn.symm (rho.ownKey v)

omit [DecidableEq V] in
theorem ownOf_rfl (rho : Run F E) (v : V) : ownOf rho rfl v = rho.ownKey v := by rfl

/-- `tr` lists the calls of the hosted nodes: those of event `i` are at the cuts from `cut i` to
before `cut (i + 1)`. `H` is the set of honest keys, and `U` holds the blocks of honest nodes. -/
structure TraceLink (N : Host F (pubOf E)) (rho : Run F E) (hn : N.P.n = Fintype.card V)
    (tr : RunTrace N.A) (H : Time → Set (Fin N.P.n)) (U : Set N.A.Blk) (cut : Nat → Nat) :
    Prop where
  local_ : Growing.FGLocalRun N.A.genesisPayload H U tr.projFG
  stores : tr.StoresFG H
  honest : ∀ t, t ≤ rho.horizon → ∀ v, ownOf rho hn v ∈ H t ↔ v ∉ rho.faultyAt t
  mono : Monotone cut
  before : ∀ i ≤ rho.events.length, ∀ k < cut i, tr.time k ≤ rho.cutTime i
  event : ∀ k, tr.label k ≠ none → ∃ i < rho.events.length, cut i ≤ k ∧ k < cut (i + 1) ∧
    tr.time k = rho.cutTime (i + 1)
  state : ∀ i ≤ rho.events.length, ∀ v,
    (tr.state (ownOf rho hn v) (cut i)).fg = (nodeAt N rho v i).fg

namespace TraceLink
variable {hn : N.P.n = Fintype.card V} {tr : RunTrace N.A} {H : Time → Set (Fin N.P.n)}
  {U : Set N.A.Blk} {cut : Nat → Nat}

/-- What an honest node holds at a cut of the trace. -/
theorem held (L : TraceLink N rho hn tr H U cut) {y : Fin N.P.n} {k : Nat} {u : Time}
    (hu : 0 ≤ u) (hk : ∀ q < k, tr.time q ≤ u) (hy : y ∈ H u) :
    (tr.state y k).fg.Reachable N.A.genesisPayload ∧ (tr.state y k).fg.tree ⊆ U ∧
      ∀ X ∈ (tr.state y k).fg.tree, X = N.P.genesisBlock N.A.genesisPayload ∨
        ∃ m < k, tr.AcceptAt y m X := by
  have e := RunTrace.storesFG_iff.1 L.stores y k u hu hk hy
  rw [← e]
  refine ⟨?_, L.local_.tree_subset y k u hu hk hy, fun X hX => ?_⟩
  · have h := Store.store_reachable_of_exec (L.local_.exec_upTo hu) hy k
    rwa [FGTrace.store, Trace.upTo_state tr.projFG y hk] at h
  · refine (Store.tree_accepted (L.local_.upTo hu) hy (i := k) ?_).imp_right fun ⟨m, hm, h⟩ =>
      ⟨m, hm, Compose.projFG_callAt.1 ((Trace.upTo_callAt tr.projFG).mp h).2⟩
    rwa [FGTrace.store, Trace.upTo_state tr.projFG y hk]

/-- Between two cuts a node keeps its blocks, and its finalized block only advances. -/
private theorem advance {P : Params} {ACP : Type} {acp₀ : ACP} {G : Set (Fin P.n)}
    {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP} (hr : FGLocalRun acp₀ G U tr) {y : Fin P.n}
    (hy : y ∈ G) {a b : Nat} (hab : a ≤ b) :
    (tr.store y a).tree ⊆ (tr.store y b).tree ∧
      (tr.store y b).Anc (tr.store y a).F (tr.store y b).F := by
  refine ⟨Store.store_tree_mono hr hy hab, ?_⟩
  induction hab with
  | refl => exact .refl
  | @step k _ ih =>
    refine (Anc.mono (Store.store_tree_mono hr hy (Nat.le_succ k)) ih).trans ?_
    change (tr.state y (k + 1)).1.Anc (tr.state y k).1.F (tr.state y (k + 1)).1.F
    rw [Trace.state.eq_2]
    split_ifs with hcall
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hcall.2
      have hstep := hr.exec k ℓ hℓ (hcall.1 ▸ hy)
      rw [hcall.1] at hstep
      cases ℓ with
      | block C acc =>
        rcases hstep with ⟨-, hac, -⟩ | ⟨-, -, he⟩
        · exact (Store.finalized_monotone _ _ _).1 _ _ hac
        · rw [he]; exact .refl
      | attestation a => rw [hstep, (Store.finalized_monotone _ _ _).2 a]; exact .refl
      | attest src signed => rw [hstep.1]; exact .refl
    · exact .refl

/-- `advance` in the states of the trace. -/
private theorem advances (L : TraceLink N rho hn tr H U cut) {y : Fin N.P.n} {a b : Nat} {u : Time}
    (hu : 0 ≤ u) (hb : ∀ q < b, tr.time q ≤ u) (hy : y ∈ H u) (hab : a ≤ b) :
    (tr.state y a).fg.tree ⊆ (tr.state y b).fg.tree ∧
      (tr.state y b).fg.Anc (tr.state y a).fg.F (tr.state y b).fg.F := by
  have ha : ∀ q < a, tr.time q ≤ u := fun q hq => hb q (hq.trans_le hab)
  rw [← RunTrace.storesFG_iff.1 L.stores y b u hu hb hy,
    ← RunTrace.storesFG_iff.1 L.stores y a u hu ha hy]
  have h := advance (L.local_.upTo hu) hy hab
  rwa [FGTrace.store, FGTrace.store, Trace.upTo_state tr.projFG y hb,
    Trace.upTo_state tr.projFG y ha] at h

/-- The step at which a node accepts a block. -/
private theorem step (L : TraceLink N rho hn tr H U cut) {y : Fin N.P.n} {k : Nat} {X : N.A.Blk}
    (hy : y ∈ H (tr.time k)) (hX : tr.AcceptAt y k X) :
    (tr.state y k).fg.onBlock X = some (tr.state y (k + 1)).fg := by
  have h0 := L.local_.time_nonneg k
  have hacc := Compose.projFG_callAt.2 hX
  have hstep : (tr.projFG.store y k).onBlock X = some (tr.projFG.store y (k + 1)) := by
    obtain ⟨rfl, hl⟩ := hacc
    rcases L.local_.exec k _ hl hy with ⟨-, h, -⟩ | ⟨h, -⟩
    · change _ = some (tr.projFG.state _ (k + 1)).1
      rw [tr.projFG.state_succ_of_call ⟨rfl, hl⟩]
      exact h
    · cases h
  rwa [RunTrace.storesFG_iff.1 L.stores y k _ h0 (fun q hq => L.local_.time_mono hq.le) hy,
    RunTrace.storesFG_iff.1 L.stores y (k + 1) _ h0
      (fun q hq => L.local_.time_mono (Nat.lt_succ_iff.1 hq)) hy] at hstep

/-- A node holds every block that it accepted at an earlier cut. -/
theorem held_of_accept (L : TraceLink N rho hn tr H U cut) {y : Fin N.P.n} {k b : Nat} {u : Time}
    (hu : 0 ≤ u) (hb : ∀ q < b, tr.time q ≤ u) (hy : y ∈ H u) (hk : k < b) {X : N.A.Blk}
    (hX : tr.AcceptAt y k X) : X ∈ (tr.state y b).fg.tree := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ :=
    Store.onBlock_fields (L.step (L.local_.antitone (hb k hk) hy) hX)
  refine (L.advances hu hb hy hk).1 ?_
  change _ = _
  rw [h, Function.update_self]

/-- After the step the node holds the block, on the chain of its parent. -/
private theorem step_chain (L : TraceLink N rho hn tr H U cut) {y : Fin N.P.n} {k : Nat}
    {X Y : N.A.Blk} (hy : y ∈ H (tr.time k)) (hX : tr.AcceptAt y k X)
    (hY : Y ∈ (tr.state y k).fg.tree) (hp : X.parent = some Y.root) :
    X ∈ (tr.state y (k + 1)).fg.tree ∧ ((tr.state y (k + 1)).fg.σ X.root).chain =
      ((tr.state y k).fg.σ Y.root).chain ++ [X.fgView] := by
  have h0 := L.local_.time_nonneg k
  have h1 : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => L.local_.time_mono hq.le
  have h2 : ∀ q < k + 1, tr.time q ≤ tr.time k := fun q hq =>
    L.local_.time_mono (Nat.lt_succ_iff.1 hq)
  obtain ⟨-, -, -, -, -, -, hb, -⟩ := Store.onBlock_fields (L.step hy hX)
  have hX1 : X ∈ (tr.state y (k + 1)).fg.tree := by
    change _ = _
    rw [hb, Function.update_self]
  obtain ⟨r1, s1, -⟩ := L.held h0 h1 hy
  obtain ⟨r2, s2, -⟩ := L.held h0 h2 hy
  have hY1 := (L.advances h0 h2 hy (Nat.le_succ k)).1 hY
  exact ⟨hX1, by rw [held_chain_step r2 hY1 hX1 hp,
    σ_eq_of_mem r1 r2 L.local_.coherent.1 s1 s2 hY hY1]⟩

omit [DecidableEq V] in
private theorem own_key (rho : Run F E) {n : Nat} (hn : n = Fintype.card V) (y : Fin n) :
    ownOf rho hn (rho.key (Fin.cast hn y)) = y := by
  unfold ownOf Model.Run.ownKey
  simp

private theorem honestCut (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid) {v : V}
    {i : Nat} (h : HonestCut rho v i) : 0 ≤ rho.cutTime i ∧ ownOf rho hn v ∈ H (rho.cutTime i) := by
  have laws := (Model.sysOf_laws O F V).trace ⟨E, rho⟩ hv
  exact ⟨laws.cutTime_mono 0 i (Nat.zero_le i) h.1,
    (L.honest _ (laws.cutTime_le_horizon i h.1) v).2 h.2⟩

/-- A chain that a node has accepted ends with the block that carries it. -/
private theorem accepted_iff (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid) {v : V}
    {i : Nat} (h : HonestCut rho v i) {c : List (FGBlock N.P.n)} {b : FGBlock N.P.n}
    (ha : Accepted (nodeAt N rho v i) (c ++ [b])) :
    ∃ B ∈ (tr.state (ownOf rho hn v) (cut i)).fg.tree,
      ∃ Y ∈ (tr.state (ownOf rho hn v) (cut i)).fg.tree,
      B.parent = some Y.root ∧ B.fgView = b ∧
      ((tr.state (ownOf rho hn v) (cut i)).fg.σ Y.root).chain = c ∧
      ((tr.state (ownOf rho hn v) (cut i)).fg.σ B.root).chain = c ++ [b] := by
  obtain ⟨h0, hy⟩ := L.honestCut hv h
  obtain ⟨B, hB, hp, hc⟩ := ha
  unfold chainOf at hc
  rw [← L.state i h.1 v] at hB hc
  have hne : B ≠ N.P.genesisBlock N.A.genesisPayload := by rintro rfl; cases hp
  obtain ⟨Y, hY, hpY, e⟩ := held_snoc (L.held h0 (L.before i h.1) hy).1 hB hne
  obtain ⟨e1, e2⟩ := List.append_inj' (e.symm.trans hc) rfl
  exact ⟨B, hB, Y, hY, hpY, (List.cons.inj e2).1, e1, hc⟩

/-- **A first acceptance of the trace is one of the run**, on the same chain. -/
theorem firstAccepts (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid) {y : Fin N.P.n}
    {k : Nat} {X Y : N.A.Blk} (hX : tr.FirstAcceptAt H y k X) (hY : Y ∈ (tr.state y k).fg.tree)
    (hp : X.parent = some Y.root) : ∃ i, i < rho.events.length ∧ cut i ≤ k ∧
      tr.time k = rho.cutTime (i + 1) ∧ FirstAccepts N rho (rho.key (Fin.cast hn y)) i
        ((tr.state y k).fg.σ Y.root).chain X.fgView := by
  obtain ⟨hy, hacc, hfirst⟩ := hX
  obtain ⟨i, hi, h1, h2, ht⟩ := L.event k (by rw [hacc.2]; exact Option.some_ne_none _)
  have laws := (Model.sysOf_laws O F V).trace ⟨E, rho⟩ hv
  refine ⟨i, hi, h1, ht, ?_, ?_, ?_⟩
  · refine ⟨hi, ?_⟩
    rw [ht] at hy
    exact (L.honest _ (laws.cutTime_le_horizon (i + 1) hi) _).1 ((own_key rho hn y).symm ▸ hy)
  · obtain ⟨hX1, e⟩ := L.step_chain hy hacc hY hp
    have h0 := L.local_.time_nonneg k
    have hb := L.before (i + 1) hi
    rw [← ht] at hb
    have hX2 := (L.advances h0 hb hy h2).1 hX1
    have hs := L.state (i + 1) hi (rho.key (Fin.cast hn y))
    rw [own_key] at hs
    obtain ⟨r1, s1, -⟩ := L.held h0 (fun q hq => L.local_.time_mono (Nat.lt_succ_iff.1 hq)) hy
      (k := k + 1)
    obtain ⟨r2, s2, -⟩ := L.held h0 hb hy
    refine ⟨X, hs ▸ hX2, by rw [hp]; rfl, ?_⟩
    unfold chainOf
    rw [← hs, ← σ_eq_of_mem r1 r2 L.local_.coherent.1 s1 s2 hX1 hX2, e]
  · intro u m hm hu ha
    obtain ⟨B, hB, -, -, -, hBX, -, -⟩ := L.accepted_iff hv hu ha
    obtain ⟨h0, hyu⟩ := L.honestCut hv hu
    obtain ⟨-, su, cu⟩ := L.held h0 (L.before m hu.1) hyu
    obtain ⟨hX1, -⟩ := L.step_chain hy hacc hY hp
    obtain ⟨-, s1, -⟩ := L.held (L.local_.time_nonneg k)
      (fun q hq => L.local_.time_mono (Nat.lt_succ_iff.1 hq)) hy (k := k + 1)
    obtain rfl : B = X := L.local_.coherent.1 (su hB) (s1 hX1) (congrArg FGBlock.root hBX)
    rcases cu B hB with rfl | ⟨l, hl, hacc'⟩
    · cases hp
    · exact hfirst l (hl.trans_le ((L.mono hm).trans h1)) _
        (L.local_.antitone (L.before m hu.1 l hl) hyu) hacc'

/-- **A block accepted in the trace is held by an honest node of the run**, at the end of the
event. -/
theorem accepted_held (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid) {y : Fin N.P.n}
    {k : Nat} {X : N.A.Blk} (hy : y ∈ H (tr.time k)) (hX : tr.AcceptAt y k X) :
    ∃ u i, HonestCut rho u i ∧ X ∈ (nodeAt N rho u i).fg.tree := by
  obtain ⟨i, hi, -, h2, ht⟩ := L.event k (by rw [hX.2]; exact Option.some_ne_none _)
  have laws := (Model.sysOf_laws O F V).trace ⟨E, rho⟩ hv
  have h0 := L.local_.time_nonneg k
  have hb := L.before (i + 1) hi
  rw [← ht] at hb
  obtain ⟨-, -, -, -, -, -, hbl, -⟩ := Store.onBlock_fields (L.step hy hX)
  have hX1 : X ∈ (tr.state y (k + 1)).fg.tree := by
    change _ = _
    rw [hbl, Function.update_self]
  have hs := L.state (i + 1) hi (rho.key (Fin.cast hn y))
  rw [own_key] at hs
  refine ⟨rho.key (Fin.cast hn y), i + 1, ⟨hi, ?_⟩, hs ▸ (L.advances h0 hb hy h2).1 hX1⟩
  rw [ht] at hy
  exact (L.honest _ (laws.cutTime_le_horizon (i + 1) hi) _).1 ((own_key rho hn y).symm ▸ hy)

/-! ## The bounds, in the terms of the proofs -/

section Bounds
variable {K : Advert}

open Classical in
/-- The keys faulty at a first acceptance weigh at most what the faulty validators weigh. -/
private theorem faulty_weight (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid)
    {i k : Nat} (hi : i < rho.events.length) (ht : tr.time k = rho.cutTime (i + 1)) (T : List Tx) :
    mass (Valset.weightsOf N.P.n T) (Finset.univ.filter (· ∉ H (tr.time k))) ≤
      weightIn rho T (rho.faultyAt (rho.cutTime (i + 1))) := by
  have laws := (Model.sysOf_laws O F V).trace ⟨E, rho⟩ hv
  refine weightIn_mass rho hn T fun x hx => ?_
  by_contra h
  refine (Finset.mem_filter.1 hx).2 ?_
  rw [ht, ← own_key rho hn x]
  exact (L.honest _ (laws.cutTime_le_horizon (i + 1) hi) _).2 h

open Classical in
private theorem charge (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid)
    (hβ : K.params.β ≤ 1 / 3) {i k : Nat} (hi : i < rho.events.length)
    (ht : tr.time k = rho.cutTime (i + 1)) {c : List (FGBlock N.P.n)}
    {p : ChainState N.P.n × Tables} (hp : run N.P.fg c = some p)
    (h : ∀ T ∈ tablesOf dynasty N c, 0 < weightIn rho T Finset.univ ∧
      (weightIn rho T (rho.faultyAt (rho.cutTime (i + 1))) : ℚ) <
        K.params.β * weightIn rho T Finset.univ) {T : Capture} (hT : T ∈ p.2.installed) :
    Valset.Below (T.weights N.P.n) (Finset.univ.filter (· ∉ H (tr.time k))) (1 / 3) := by
  obtain ⟨t, -, -, hm⟩ := dynasty_run_of hp
  obtain ⟨h0, h1⟩ := h _ (hm T hT)
  have e := weightsOf_filter N.P.n T.requests
  have a := weightIn_total rho hn (T.requests.filter fun x =>
    (Valset.Request.decode N.P.n x).isSome)
  have b := L.faulty_weight hv hi ht (T.requests.filter fun x =>
    (Valset.Request.decode N.P.n x).isSome)
  rw [e] at a b
  change 0 < total (Valset.weightsOf N.P.n T.requests) ∧ _
  have b' : (mass (Valset.weightsOf N.P.n T.requests)
      (Finset.univ.filter (· ∉ H (tr.time k))) : ℚ) ≤
      weightIn rho (T.requests.filter fun x => (Valset.Request.decode N.P.n x).isSome)
        (rho.faultyAt (rho.cutTime (i + 1))) := by exact_mod_cast b
  refine ⟨a ▸ h0, (b'.trans_lt h1).trans_le ?_⟩
  change _ ≤ 1 / 3 * (total (Valset.weightsOf N.P.n T.requests) : ℚ)
  rw [a]
  exact mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg _)

/-- **Healthy**: `FaultsBelow` in the terms of the healthy proofs. -/
theorem tablesBelow (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid)
    (hβ : K.params.β ≤ 1 / 3) (h : FaultsBelow K dynasty N rho) (b : Time) :
    TablesBelow tr H b := by
  rw [tablesBelow_iff, tablesBelowAt_iff]
  intro y k X Y hX _ hY hp p hrun T hT
  obtain ⟨i, hi, -, ht, hf⟩ := L.firstAccepts hv hX hY hp
  exact L.charge hv hβ hi ht hrun (h _ i _ _ hf) hT

/-- The same for the events before `n` only. -/
theorem tablesBelowAt (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid)
    (hβ : K.params.β ≤ 1 / 3) {n : Nat} (h : FaultsBefore K dynasty N rho n) :
    TablesBelowAt tr H (· < cut n) := by
  rw [tablesBelowAt_iff]
  intro y k X Y hX hk hY hp p hrun T hT
  obtain ⟨i, hi, hik, ht, hf⟩ := L.firstAccepts hv hX hY hp
  have hin : i < n := by
    by_contra hc
    exact absurd (hk.trans_le ((L.mono (not_lt.1 hc)).trans hik)) (lt_irrefl _)
  exact L.charge hv hβ hi ht hrun (faultsBefore_iff.1 h _ i _ _ hin hf) hT

/-- **Sleepy and outage**: `NoFaultyQuorum` in the terms of the sleepy proofs. -/
theorem tablesShort (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid)
    (h : NoFaultyQuorum dynasty N rho) (b : Time) : TablesShort tr H b := by
  rw [tablesShort_iff]
  intro y k X Y hX _ hY hp p hrun
  obtain ⟨i, hi, -, ht, hf⟩ := L.firstAccepts hv hX hY hp
  have hw := dynasty_weights N.P.fg ((tr.state y k).fg.σ Y.root).chain
  rw [hrun] at hw
  rcases h _ i _ _ hf with h0 | ⟨T, hT, h1⟩
  · unfold tablesOf at h0
    rw [h0] at hw
    cases hw
  have hm := List.mem_map_of_mem (f := Valset.weightsOf N.P.fg.n) hT
  unfold tablesOf at hm
  rw [hw] at hm
  obtain ⟨C, hC, hCT⟩ := List.mem_map.1 hm
  refine ⟨C, hC, ?_⟩
  have a := weightIn_total rho hn T
  have b := L.faulty_weight hv hi ht T
  change C.weights N.P.n = Valset.weightsOf N.P.n T at hCT
  rw [hCT, a]
  exact h1.imp_right fun h1 => (Nat.mul_le_mul_left 3 b).trans_lt h1

end Bounds

/-! ## The facts about a node -/

/-- **The facts about a node**, for a protocol that counts with dynasties. -/
theorem finalFacts {K : Advert} (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid)
    (hβ : K.params.β ≤ 1 / 3) (hQ : N.P.fg.quorum = dynasty.quorum N.P.fg) :
    FinalFacts K dynasty N rho := by
  have hQ' := hQ.trans (dynasty_quorum _)
  have fin : ∀ {v i}, i ≤ rho.events.length → finalChain (nodeAt N rho v i) =
      ((tr.state (ownOf rho hn v) (cut i)).fg.σ
        (tr.state (ownOf rho hn v) (cut i)).fg.F.root).chain := fun {v i} hi => by
    unfold finalChain chainOf
    rw [L.state i hi v]
  refine ⟨fun v i h => ?_, fun v i c b hf => ?_, fun n hF u k v l hk hl hu hw => ?_⟩
  · obtain ⟨h0, hy⟩ := L.honestCut hv h
    have hr := (L.held h0 (L.before i h.1) hy).1
    obtain ⟨p, hp, -⟩ := held_run hQ' hr (cache_invariants _ _ _ _ hr).1
    obtain ⟨t, ht, -⟩ := dynasty_run_of hp
    rw [fin h.1, ht]
    exact Option.some_ne_none _
  · obtain ⟨h1, ha, hfirst⟩ := hf
    obtain ⟨h0, hy⟩ := L.honestCut hv h1
    have hb := L.before (i + 1) h1.1
    obtain ⟨B, hB, Y, hY, hp, hBb, hc, hcB⟩ := L.accepted_iff hv h1 ha
    obtain ⟨rs, ss, cs⟩ := L.held h0 hb hy
    have hi : i ≤ rho.events.length := (Nat.le_succ i).trans h1.1
    have laws := (Model.sysOf_laws O F V).trace ⟨E, rho⟩ hv
    have hu : HonestCut rho v i := ⟨hi, fun hx => h1.2
      (rho.faultyAt_mono (laws.cutTime_mono i (i + 1) (Nat.le_succ i) h1.1) hx)⟩
    obtain ⟨h0', hy'⟩ := L.honestCut hv hu
    rcases cs B hB with rfl | ⟨j, hj, hacc⟩
    · cases hp
    have hyj : ownOf rho hn v ∈ H (tr.time j) := L.local_.antitone (hb j hj) hy
    have hbj : ∀ q < j, tr.time q ≤ rho.cutTime (i + 1) := fun q hq => hb q (hq.trans hj)
    have hbj1 : ∀ q < j + 1, tr.time q ≤ rho.cutTime (i + 1) := fun q hq =>
      hb q ((Nat.lt_succ_iff.1 hq).trans_lt hj)
    obtain ⟨rj, sj, -⟩ := L.held h0 hbj hy
    have hstep := L.step hyj hacc
    obtain ⟨A, hA, hpA, hpre⟩ := store_extends_final rj hstep
    have hAY : A.root = Y.root := Option.some.inj (hpA.symm.trans hp)
    have hA1 := (L.advances h0 hb hy hj.le).1 hA
    have eA := σ_eq_of_mem rj rs L.local_.coherent.1 sj ss hA hA1
    -- the block is new at event `i`
    have hij : cut i ≤ j := by
      by_contra hc'
      push Not at hc'
      obtain ⟨hX1, -⟩ := L.step_chain hyj hacc hA hpA
      have hB0 := (L.advances h0' (L.before i hi) hy' hc').1 hX1
      obtain ⟨r0, s0, -⟩ := L.held h0' (L.before i hi) hy'
      refine hfirst v i le_rfl hu ⟨B, L.state i hi v ▸ hB0, by rw [hp]; rfl, ?_⟩
      unfold chainOf
      rw [← L.state i hi v, σ_eq_of_mem r0 rs L.local_.coherent.1 s0 ss hB0 hB, hcB]
    obtain ⟨r0, s0, -⟩ := L.held h0' (L.before i hi) hy'
    obtain ⟨sub, anc⟩ := L.advances h0 hbj hy hij
    have hF0 := (cache_invariants _ _ _ _ r0).1
    rw [fin hi, σ_eq_of_mem r0 rj L.local_.coherent.1 s0 sj hF0 (sub hF0)]
    refine (held_anc_prefix rj anc).trans (hpre.trans ?_)
    rw [eA, hAY, hc]
  · obtain ⟨a0, ay⟩ := L.honestCut hv hu
    obtain ⟨b0, bz⟩ := L.honestCut hv hw
    rw [fin hu.1, fin hw.1]
    exact final_agree_inUse hQ' L.local_ L.stores (L.tablesBelowAt hv hβ hF) (L.mono hk)
      (L.mono hl) a0 (L.before k hu.1) ay b0 (L.before l hw.1) bz

/-- If the finalized chain of one store starts that of another, the second store holds the first
one's finalized block, below its own. -/
theorem _root_.Consensus.Goldilocks.DynastyRule.final_anc_of_prefix {P : Params} {ACP : Type}
    {acp₀ : ACP} {st₁ st₂ : Store P ACP} (h₁ : st₁.Reachable acp₀) (h₂ : st₂.Reachable acp₀)
    {U : Set (NodeBlock P ACP)} (hU : Set.InjOn Block.root U) (s₁ : st₁.tree ⊆ U)
    (s₂ : st₂.tree ⊆ U) (h : (st₁.σ st₁.F.root).chain <+: (st₂.σ st₂.F.root).chain) :
    st₁.F ∈ st₂.tree ∧ st₂.Anc st₁.F st₂.F := by
  have F₁ := (cache_invariants _ _ _ _ h₁).1
  have F₂ := (cache_invariants _ _ _ _ h₂).1
  by_cases hg : st₁.F = P.genesisBlock acp₀
  · obtain ⟨-, -, g, anc⟩ := accepted_tree _ _ _ _ h₂
    rw [hg]
    exact ⟨g, anc _ F₂⟩
  · obtain ⟨A, -, -, e⟩ := held_snoc h₁ F₁ hg
    rw [e] at h
    obtain ⟨Y, -, C, hC, -, hCF, hanc, -⟩ := held_prefix h₂ F₂ h
    obtain rfl : C = st₁.F := hU (s₂ hC) (s₁ F₁) (congrArg FGBlock.root hCF)
    exact ⟨hC, hanc⟩

/-- What an honest node holds between two events. -/
theorem holds (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid) {v : V} {i : Nat}
    (h : HonestCut rho v i) : (nodeAt N rho v i).fg.Reachable N.A.genesisPayload ∧
      (nodeAt N rho v i).fg.tree ⊆ U := by
  obtain ⟨h0, hy⟩ := L.honestCut hv h
  obtain ⟨r, s, -⟩ := L.held h0 (L.before i h.1) hy
  rw [L.state i h.1 v] at r s
  exact ⟨r, s⟩

/-- **An honest node's finalized chain only grows**, on every run. -/
theorem grows (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid) {v : V} {i j : Nat}
    (hij : i ≤ j) (h : HonestCut rho v j) :
    finalChain (nodeAt N rho v i) <+: finalChain (nodeAt N rho v j) := by
  have mono : rho.cutTime i ≤ rho.cutTime j :=
    ((Model.sysOf_laws O F V).trace ⟨E, rho⟩ hv).cutTime_mono i j hij h.1
  have hi : HonestCut rho v i := ⟨hij.trans h.1, fun hf => h.2 (rho.faultyAt_mono mono hf)⟩
  obtain ⟨h0, hy⟩ := L.honestCut hv h
  have ha := (L.advances h0 (L.before j h.1) hy (L.mono hij)).2
  rw [L.state i hi.1 v, L.state j h.1 v] at ha
  obtain ⟨r1, s1⟩ := L.holds hv hi
  obtain ⟨r2, s2⟩ := L.holds hv h
  have hF := (Store.cache_invariants _ _ _ _ r1).1
  have hF' : (nodeAt N rho v i).fg.F ∈ (nodeAt N rho v j).fg.tree := by
    by_cases he : (nodeAt N rho v i).fg.F = (nodeAt N rho v j).fg.F
    · rw [he]; exact (Store.cache_invariants _ _ _ _ r2).1
    · exact (Anc.mem ha he).1
  have e := congrArg ChainState.chain
    (ProtocolBlocks.σ_eq_of_mem r1 r2 L.local_.coherent.1 s1 s2 hF hF')
  have hp := held_anc_prefix r2 ha
  rw [← e] at hp
  exact hp

/-- What accountability uses about the stores of honest nodes. A protocol shows that its final read
follows the finalized block, and that its views hold the evidence. -/
theorem heldRun (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid) {g : O.Id}
    (reads : ∀ u i v j, HonestCut rho u i → HonestCut rho v j →
      (nodeAt N rho u i).fg.tree ⊆ U → (nodeAt N rho v j).fg.tree ⊆ U →
      (nodeAt N rho u i).fg.F ∈ (nodeAt N rho v j).fg.tree →
      (nodeAt N rho v j).fg.Anc (nodeAt N rho u i).fg.F (nodeAt N rho v j).fg.F →
        rho.readIdx g u i <+: rho.readIdx g v j)
    (convicts : ∀ u i v j, HonestCut rho u i → HonestCut rho v j → ∀ x y,
      (∃ Y ∈ (nodeAt N rho u i).fg.tree, x ∈ Y.fgPayload) →
      (∃ Y ∈ (nodeAt N rho v j).fg.tree, y ∈ Y.fgPayload) → slashable x y →
        rho.key (Fin.cast hn x.val) ∈
          convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)) :
    HeldRun N rho g N.A.genesisPayload hn := by
  refine ⟨fun v i hc => (L.holds hv hc).1,
    ⟨U, L.local_.coherent.1, fun v i hc => (L.holds hv hc).2⟩, fun u i v j hu hw hc => ?_, convicts⟩
  have one : ∀ {u i v j}, HonestCut rho u i → HonestCut rho v j →
      finalChain (nodeAt N rho u i) <+: finalChain (nodeAt N rho v j) →
        rho.readIdx g u i <+: rho.readIdx g v j := fun {u i v j} hu hw hp => by
    obtain ⟨r1, s1⟩ := L.holds hv hu
    obtain ⟨r2, s2⟩ := L.holds hv hw
    obtain ⟨m, a⟩ := final_anc_of_prefix r1 r2 L.local_.coherent.1 s1 s2 hp
    exact reads u i v j hu hw s1 s2 m a
  exact hc.imp (one hu hw) (one hw hu)

end TraceLink
end Consensus.Goldilocks.DynastyRule
end
