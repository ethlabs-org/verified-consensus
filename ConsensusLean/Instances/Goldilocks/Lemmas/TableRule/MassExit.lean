module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Effective
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Exits
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Link
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Requests
public import ConsensusLean.Lemmas.Model.Truncate
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Held
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # A run on which many validators exit and then turn faulty

`applied`: on a healthy run on which everybody is awake, the requests submitted at time zero are
applied, some time later, by every table of what each node has finalized.

`faultsBelow_of_massExit`: the bound on the tables in use holds although all who exited turn faulty
after that time. The healthy rows are used on the run up to that time only, so the argument is not
circular: what the nodes hold by then gives the bound for the rest of the run. -/

namespace Consensus.Goldilocks.TableRule
open Model FG

section Run
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V}

/-- The healthy rows that the examples use, at one index and one GST: requests are finalized `ℓ`
delays after they reach everybody, as long as everybody is honest and awake and nothing is late, and
final blocks are fresh. Both are proved for every valid run, before any example. -/
structure HealthyRows (L : Leaders F) (K : Advert) (M : Mechanism) (N : Host F (pubOf E))
    (ℓ : K.Idx → Nat) (rho : Run F E) (i : K.Idx) (gst : Time) : Prop where
  requested : HealthyService K rho gst → FaultsBelow K M N rho →
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon →
    rho.log.EagerFrom rho.point 0 → rho.TicksServed → rho.Causal →
    (∀ v t, E.awake v t = true) →
      ∀ x t t', rho.point.SubmittedToSome x t →
        (Valset.Request.decode (Fintype.card V) x).isSome →
        max t (healFrom K rho .final i gst) + E.ΔAC + delays rho (ℓ i) ≤ t' → t' ≤ rho.horizon →
        rho.faultyAt t' = ∅ → ∀ v,
          x ∈ requests (finalChain (nodeAt N rho v ((reads rho).endCut t')))
  fresh : HealthyService K rho gst → FaultsBelow K M N rho →
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon →
      ∃ D R, D < 4 * (K.params.latency .final i + 1) ∧
        D + R ≤ 4 * (K.params.latency .final i + 1) ∧
        FreshFinal M (delays rho K.params.catchUp) N rho (healFrom K rho .final i gst) D R

/-- The facts about a node on one run that hold whatever the validators do. -/
structure NodeFacts (K : Advert) (M : Mechanism) (N : Host F (pubOf E)) (rho : Run F E) : Prop where
  final : FinalFacts K M N rho
  head : HeadFacts M N rho
  grows : ∀ v i j, i ≤ j → HonestCut rho v j →
    finalChain (nodeAt N rho v i) <+: finalChain (nodeAt N rho v j)
  /-- A node has accepted the chain of its head, unless that is genesis. -/
  heads : ∀ v j, HonestCut rho v j →
    headAt N rho v j = [] ∨ Accepted (nodeAt N rho v j) (headAt N rho v j)
  /-- A node has accepted each beginning of what it has finalized. -/
  prefixes : ∀ v j c b, HonestCut rho v j → c ++ [b] <+: finalChain (nodeAt N rho v j) →
    Accepted (nodeAt N rho v j) (c ++ [b])
  /-- A node accepts no block before the block's slot starts. -/
  starts : ∀ v j c b, HonestCut rho v j → Accepted (nodeAt N rho v j) (c ++ [b]) →
    N.P.slotTime b.slot ≤ rho.cutTime j

/-- The node facts, from the link and two facts about the store: the head is a held block above the
finalized one, and a held block's slot has started. -/
theorem TraceLink.nodeFacts {K : Advert} {M : Mechanism} (hM : M.HandsOver) {N : Host F (pubOf E)}
    {rho : Run F E}
    {hn : N.P.n = Fintype.card V} {tr : RunTrace N.A} {H : Time → Set (Fin N.P.n)} {U : Set N.A.Blk}
    {cut : Nat → Nat} (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid)
    (hβ : K.params.β ≤ 1 / 3) (hQ : N.P.fg.quorum = M.quorum N.P.fg)
    (head : ∀ v j, HonestCut rho v j → ∃ B ∈ (nodeAt N rho v j).fg.tree,
      B.root = (N.A.head (nodeAt N rho v j).ac (nodeAt N rho v j).fg.toFrame
        (N.now (rho.stateBefore j v).st)).root ∧
      (nodeAt N rho v j).fg.Anc (nodeAt N rho v j).fg.F B)
    (slots : ∀ v j, HonestCut rho v j → ∀ B ∈ (nodeAt N rho v j).fg.tree,
      N.P.slotTime B.slot ≤ rho.cutTime j) : NodeFacts K M N rho := by
  refine ⟨L.finalFacts hM hv hβ hQ, L.headFacts hv hQ head slots,
    fun v i j hij h => L.grows hv hij h, fun v j h => ?_, fun v j c b h hp => ?_,
    fun v j c b h ha => ?_⟩
  · obtain ⟨B, hB, e, -⟩ := head v j h
    have hr := (L.holds hv h).1
    by_cases hg : B = N.P.genesisBlock N.A.genesisPayload
    · left
      unfold headAt headChain chainOf
      rw [← e, hg]
      exact congrArg FG.ChainState.chain hr.σ_genesis
    · right
      obtain ⟨Y, -, hp, -⟩ := held_snoc hr hB hg
      refine ⟨B, hB, by rw [hp]; rfl, ?_⟩
      unfold headAt headChain
      rw [← e]
  · have hr := (L.holds hv h).1
    obtain ⟨Y, hY, C, hC, hpar, rfl, -, e⟩ := ProtocolBlocks.held_prefix hr
      (Store.cache_invariants _ _ _ _ hr).1 hp
    exact ⟨C, hC, by rw [hpar]; rfl, by
      unfold chainOf
      rw [ProtocolBlocks.held_chain_step hr hY hC hpar, e]⟩
  · obtain ⟨B, hB, hp, e⟩ := ha
    have hr := (L.holds hv h).1
    have hg : B ≠ N.P.genesisBlock N.A.genesisPayload := by
      rintro rfl; cases hp
    obtain ⟨Y, -, -, e'⟩ := held_snoc hr hB hg
    unfold chainOf at e
    rw [e'] at e
    have := (List.append_inj' e rfl).2
    cases this
    exact slots v j h B hB

/-- When everything submitted at time zero is applied: the latency `ℓ` of requests, then the
deadline of the policy and catch-up, all counted from the heal point after GST zero. -/
def appliedBy (r : Nat) (K : Advert) (ℓ : K.Idx → Nat) (E : Env V) (i : K.Idx) : Time :=
  ((K.params.heal .final i + 1 + ℓ i + settleBy r K i 0 +
    K.params.catchUp : Nat) : Time) * E.ΔAC

variable {L : Leaders F} {K : Advert} {M : Mechanism} {r : Nat} {N : Host F (pubOf E)}
  {rho : Run F E} {ℓ : K.Idx → Nat}

omit [Fintype V] [DecidableEq V] in
theorem appliedBy_nonneg (i : K.Idx) : 0 ≤ appliedBy r K ℓ E i :=
  mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le

omit [DecidableEq V] in
theorem appliedBy_eq (rho : Run F E) (i : K.Idx) : appliedBy r K ℓ E i =
    healFrom K rho .final i 0 + E.ΔAC + delays rho (ℓ i) +
      delays rho (settleBy r K i 0) + delays rho K.params.catchUp := by
  unfold appliedBy healFrom delays
  rw [max_self]
  push_cast
  ring

/-- Every time of the run at which somebody is honest and awake is the time of a cut. -/
theorem cut_at (hv : rho.ExecutionValid) {t : Time} (h0 : 0 ≤ t) (ht : t ≤ rho.horizon) {v : V}
    (hh : v ∉ rho.faultyAt t) (ha : E.awake v t = true) :
    ∃ j ≤ rho.events.length, rho.cutTime j = t := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (hv.tick_total v _ h0 ht hh ha)
  refine ⟨k + 1, (List.getElem?_eq_some_iff.1 hk).1, ?_⟩
  simp only [Model.Run.cutTime, hk]
  rfl

/-- **Everything submitted at time `s` is applied by `s + appliedBy`.** There is a cut `k` at which
`w` has finalized every request submitted at `s` to somebody honest and awake, and whose requests
have their deadline by `s + appliedBy`. From then on, every table of an accepted chain that extends
what an honest node has finalized starts with those requests. -/
theorem applied_from {s : Time} (hs : 0 ≤ s) (one : 1 ≤ r) (hM : M.HandsOver)
    (settles : M.Settles r) (hc : 1 ≤ K.params.catchUp)
    (awake : ∀ v t, E.awake v t = true) {i : K.Idx}
    (rows : HealthyRows L K M N ℓ rho i 0) (facts : NodeFacts K M N rho)
    (service : HealthyService K rho 0) (bound : FaultsBelow K M N rho)
    (led : LedOn L K rho .final i (readyFrom K rho 0) rho.horizon)
    (eager : rho.log.EagerFrom rho.point 0) (served : rho.TicksServed)
    (causal : rho.Causal)
    (late : s + appliedBy r K ℓ E i ≤ rho.horizon)
    (calm : rho.faultyAt (s + appliedBy r K ℓ E i) = ∅) (w : V) :
    ∃ k, HonestCut rho w k ∧
      takesEffect K M (settleBy r K) N rho i 0 w k ≤ s + appliedBy r K ℓ E i ∧
      (∀ x, rho.point.SubmittedToSome x s →
        (Valset.Request.decode (Fintype.card V) x).isSome →
          x ∈ requests (finalChain (nodeAt N rho w k))) ∧
      ∀ v j, HonestCut rho v j → s + appliedBy r K ℓ E i ≤ rho.cutTime j → ∀ h,
        finalChain (nodeAt N rho v j) <+: h → M.run N.P.fg h ≠ none →
        tablesOf M N h ≠ [] ∧ ∀ H ∈ tablesOf M N h,
          requests (finalChain (nodeAt N rho w k)) <+: H := by
  have hΔ := E.ΔAC_pos
  have hw : w ∉ rho.faultyAt (s + appliedBy r K ℓ E i) := by rw [calm]; exact Finset.notMem_empty _
  have pos : ∀ n, 0 ≤ delays rho n := fun n => mul_nonneg (Int.natCast_nonneg n) hΔ.le
  have hh0 : 0 ≤ healFrom K rho .final i 0 := add_nonneg (le_max_right _ _) (pos _)
  set t := s + healFrom K rho .final i 0 + E.ΔAC + delays rho (ℓ i) with ht
  have hsum : s + appliedBy r K ℓ E i =
      t + delays rho (settleBy r K i 0) + delays rho K.params.catchUp := by
    rw [appliedBy_eq rho i]; ring
  have h1 := pos (ℓ i)
  have h2 := pos (settleBy r K i 0)
  have h3 := pos K.params.catchUp
  have ht0 : 0 ≤ t := by linarith
  have hta : t ≤ s + appliedBy r K ℓ E i := by linarith
  have honest : rho.point.HonestAt w t := fun hf => hw (rho.faultyAt_mono hta hf)
  have hct : rho.cutTime ((reads rho).endCut t) ≤ t :=
    Nat.findGreatest_spec (P := fun j => rho.cutTime j ≤ t) (Nat.zero_le _) ht0
  have hwt : HonestCut rho w ((reads rho).endCut t) := honestCut_endCut ht0 honest
  have hle : takesEffect K M (settleBy r K) N rho i 0 w ((reads rho).endCut t) ≤
      s + appliedBy r K ℓ E i := by
    change max (rho.cutTime _) (healFrom K rho .final i 0) + delays rho (settleBy r K i 0) +
      delays rho K.params.catchUp ≤ _
    have : max (rho.cutTime ((reads rho).endCut t)) (healFrom K rho .final i 0) ≤ t :=
      max_le hct (by linarith)
    linarith
  obtain ⟨D, R, hD, hR, row⟩ := rows.fresh service bound led
  refine
    ⟨_, hwt, hle, fun x hx hd => ?_, fun v j hvj hj h hh hq => ⟨tables_ne_nil hM.forward hq, ?_⟩⟩
  · exact rows.requested service bound led eager served causal awake x s t hx hd
      (by have : max s (healFrom K rho .final i 0) ≤ s + healFrom K rho .final i 0 :=
            max_le (by linarith) (by linarith)
          linarith) (hta.trans late)
      (Finset.subset_empty.1 (calm ▸ rho.faultyAt_mono hta)) w
  · exact effective_of_final one settles hc hD hR row facts.final bound facts.head hwt hvj.1
      ⟨hvj.2, fun _ _ _ => awake _ _⟩ (hle.trans hj) hh hq

/-- `applied_from` for the requests submitted at time zero. -/
theorem applied (one : 1 ≤ r) (hM : M.HandsOver) (settles : M.Settles r) (hc : 1 ≤ K.params.catchUp)
    (awake : ∀ v t, E.awake v t = true) {i : K.Idx}
    (rows : HealthyRows L K M N ℓ rho i 0) (facts : NodeFacts K M N rho)
    (service : HealthyService K rho 0) (bound : FaultsBelow K M N rho)
    (led : LedOn L K rho .final i (readyFrom K rho 0) rho.horizon)
    (eager : rho.log.EagerFrom rho.point 0) (served : rho.TicksServed)
    (causal : rho.Causal)
    (late : appliedBy r K ℓ E i ≤ rho.horizon) (calm : rho.faultyAt (appliedBy r K ℓ E i) = ∅)
    (w : V) :
    ∃ k, HonestCut rho w k ∧
      takesEffect K M (settleBy r K) N rho i 0 w k ≤ appliedBy r K ℓ E i ∧
      (∀ x, rho.point.SubmittedToSome x 0 →
        (Valset.Request.decode (Fintype.card V) x).isSome →
          x ∈ requests (finalChain (nodeAt N rho w k))) ∧
      ∀ v j, HonestCut rho v j → appliedBy r K ℓ E i ≤ rho.cutTime j → ∀ h,
        finalChain (nodeAt N rho v j) <+: h → M.run N.P.fg h ≠ none →
        tablesOf M N h ≠ [] ∧ ∀ H ∈ tablesOf M N h,
          requests (finalChain (nodeAt N rho w k)) <+: H := by
  have h := applied_from (s := 0) le_rfl one hM settles hc awake rows facts service bound led
    eager served causal (by rwa [zero_add]) (by rwa [zero_add]) w
  simpa only [zero_add] using h

omit [DecidableEq V] in
private theorem truncate_nodeAt [DecidableEq V] {b : Time} (hv : rho.ExecutionValid) {i : Nat}
    (hi : i ≤ (rho.truncate b).events.length) (v : V) :
    nodeAt N (rho.truncate b) v i = nodeAt N rho v i := by
  obtain ⟨ys, hs, -⟩ := rho.truncate_split hv.sorted b
  unfold nodeAt
  rw [Model.Run.truncate_stateBefore hs hi]

/-- **The critical step of a mass exit.** The members of `X` submit their exits at time zero and
nobody else ever submits a request; they are honest until `κ`, which is after `appliedBy`; then all
of them turn faulty. Every table that tests a block from then on gives them no weight, also when
the first honest node to accept the block is behind the others. So the bound on the tables in use
holds throughout the run, however large `X` is, as long as somebody stays. -/
theorem faultsBelow_of_massExit (one : 1 ≤ r) (hM : M.HandsOver) (settles : M.Settles r)
    (hc : 1 ≤ K.params.catchUp)
    (hβ : 0 < K.params.β) (hβK : 0 < K.params.βK) (hv : rho.ExecutionValid)
    (hnc : ¬ rho.HashCollision) (awake : ∀ v t, E.awake v t = true) {i : K.Idx}
    (rows : ∀ rho : Run F E, rho.ExecutionValid → ¬ rho.HashCollision →
      HealthyRows L K M N ℓ rho i 0)
    (facts : ∀ rho : Run F E, rho.ExecutionValid → ¬ rho.HashCollision → NodeFacts K M N rho)
    (eager : rho.log.EagerFrom rho.point 0) (served : rho.TicksServed)
    (causal : rho.Causal) (hΔ : 1 < E.ΔAC)
    {X : Finset V} (hX : X ≠ Finset.univ) {κ : Time}
    (faulty : ∀ t, rho.faultyAt t = if κ ≤ t then X else ∅) (hκ : appliedBy r K ℓ E i < κ)
    (hκh : κ ≤ rho.horizon)
    (led : LedOn L K (rho.truncate (κ - 1)) .final i (readyFrom K (rho.truncate (κ - 1)) 0)
      (rho.truncate (κ - 1)).horizon)
    (submitted : ∀ u ∈ X, rho.point.SubmittedToSome (exitTx (rho.ownKey u)) 0)
    (only : ∀ v i c, HonestCut rho v i → Accepted (nodeAt N rho v i) c → ∀ x ∈ requests c,
      ∃ u ∈ X, x = exitTx (rho.ownKey u)) : FaultsBelow K M N rho := by
  set rho' := rho.truncate (κ - 1) with hr
  have efaulty : rho'.faultyAt = rho.faultyAt := rho.truncate_faultyAt _
  have ehor : rho'.horizon = κ - 1 := rho.truncate_horizon _
  have ekey : ∀ v, rho'.ownKey v = rho.ownKey v := fun v =>
    congrArg (fun k : Fin (Fintype.card V) ≃ V => k.symm v) (rho.truncate_key _)
  have pos : ∀ n, 0 ≤ delays rho n := fun n => mul_nonneg (Int.natCast_nonneg n) E.ΔAC_pos.le
  have hκ0 : 0 ≤ κ - 1 := by
    have h0 := appliedBy_nonneg (r := r) (K := K) (ℓ := ℓ) (E := E) i
    linarith [Int.add_one_le_iff.2 (h0.trans_lt hκ)]
  have hb : κ - 1 ≤ rho.horizon := by linarith
  obtain ⟨ys, hs, hys⟩ := rho.truncate_split hv.sorted (κ - 1)
  have hv' : rho'.ExecutionValid := Model.Run.truncate_valid hv hκ0 hb
  have hnc' : ¬ rho'.HashCollision := fun h => hnc ((Model.Run.truncate_prefix hv (κ - 1)).2.2.2 h)
  have hlen : rho'.events.length ≤ rho.events.length := by
    rw [hs, List.length_append]; exact Nat.le_add_right _ _
  -- nobody is faulty on the truncated run
  have none' : ∀ t, t ≤ κ - 1 → rho.faultyAt t = ∅ := fun t ht => by
    rw [faulty, ite_eq_right (by linarith)]
  have laws' := (sysOf_laws O F V).trace ⟨E, rho'⟩ hv'
  have cut' : ∀ k ≤ rho'.events.length, rho'.cutTime k ≤ κ - 1 := fun k hk =>
    (laws'.cutTime_le_horizon k hk).trans ehor.le
  have hcut : ∀ {v k}, HonestCut rho' v k → HonestCut rho v k := fun {v k} h =>
    ⟨h.1.trans hlen, fun hf => h.2 (by
      change v ∈ rho'.faultyAt _
      rw [efaulty, Model.Run.truncate_cutTime hs h.1]; exact hf)⟩
  have only' : ∀ v i c, HonestCut rho' v i → Accepted (nodeAt N rho' v i) c → ∀ x ∈ requests c,
      ∃ u ∈ X, x = exitTx (rho'.ownKey u) := fun v k c h ha x hx => by
    obtain ⟨u, hu, e⟩ := only v k c (hcut h) (truncate_nodeAt hv h.1 v ▸ ha) x hx
    exact ⟨u, hu, e.trans (congrArg exitTx (ekey u).symm)⟩
  obtain ⟨w, hw⟩ : ∃ w, w ∉ X := by
    by_contra h
    push Not at h
    exact hX (Finset.eq_univ_of_forall h)
  have facts' := facts rho' hv' hnc'
  have eager' := Model.Run.truncate_eagerFrom hv hb eager
  have served' := Model.Run.truncate_ticksServed hv served (κ - 1)
  have causal' := Model.Run.truncate_causal hv fun i w o t _ => Model.Run.causal_iff.1 causal i w o t
  have service' : HealthyService K rho' 0 := by
    refine ⟨eager'.psync le_rfl hΔ, fun v t _ _ _ => awake v t, eager'.slowWithin le_rfl hΔ,
      fun t _ _ hC => ?_⟩
    have e : rho'.point.faultyAt rho'.horizon = ∅ := by
      change rho'.faultyAt _ = _
      rw [efaulty, ehor, none' _ le_rfl]
    rw [e, Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
    exact mul_pos hβK (by exact_mod_cast Finset.card_pos.2 hC)
  have bound' : FaultsBelow K M N rho' :=
    faultsBelow_of_exits (j₀ := rho'.events.length + 1) (P := X.toList.map fun u =>
      exitTx (rho'.ownKey u)) hβ hv' hM.forward facts'.final facts'.grows hX
      (fun t v h => by
        rw [efaulty, faulty] at h
        split_ifs at h
        · exact h
        · cases h)
      (fun k _ hk => by rw [efaulty]; exact none' _ (cut' _ hk))
      only' (fun u hu => List.mem_map.2 ⟨u, Finset.mem_toList.2 hu, rfl⟩)
      (fun v h => absurd h.1 (by omega))
  have hw' : ∀ t ≤ κ - 1, w ∉ rho'.faultyAt t := fun t ht => by
    rw [efaulty, none' _ ht]; exact Finset.notMem_empty _
  have hκ1 : appliedBy r K ℓ E i ≤ κ - 1 := Int.le_sub_one_of_lt hκ
  obtain ⟨k, -, -, hP, h₀⟩ := applied one hM settles hc awake
    (rows rho' hv' hnc') facts' service' bound'
    led eager' served' causal' (hκ1.trans ehor.ge) (by rw [efaulty, none' _ hκ1]) w
  -- the last cut of the truncated run is at its horizon
  have hend : κ - 1 ≤ rho'.cutTime rho'.events.length := by
    obtain ⟨j, hj, e⟩ := cut_at hv' (hκ0.trans ehor.ge) le_rfl (hw' _ ehor.le) (awake w _)
    exact (ehor.ge.trans e.ge).trans (laws'.cutTime_mono j _ hj le_rfl)
  refine faultsBelow_of_exits (j₀ := rho'.events.length) hβ hv hM.forward
    (facts rho hv hnc).final (facts rho hv hnc).grows hX (fun t => ?_) (fun k hk _ => ?_) only
    (fun u hu => hP _ ((rho.truncate_submittedToSome).2 (submitted u hu))
      (by rw [decode_exitTx]; rfl)) (fun v h => ?_)
  · rw [faulty]
    split_ifs
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
  · rw [← Model.Run.truncate_cutTime hs (Nat.succ_le_of_lt hk)]
    exact none' _ (cut' _ hk)
  · rw [← truncate_nodeAt hv le_rfl v]
    have hvc : HonestCut rho' v rho'.events.length := ⟨le_rfl, by
      change v ∉ rho'.faultyAt _
      rw [efaulty, none' _ (cut' _ le_rfl)]
      exact Finset.notMem_empty _⟩
    exact (h₀ v _ hvc (hκ1.trans hend) _ List.prefix_rfl
      (facts'.final.accepted v _ hvc)).2

end Run
end Consensus.Goldilocks.TableRule
end
