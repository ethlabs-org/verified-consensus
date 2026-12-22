module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Exits
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Requests
public import ConsensusLean.Lemmas.Model.Truncate
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Counted
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A run on which many validators exit and then turn faulty

`exits_applied`: on a healthy run on which nobody is faulty yet and everybody is awake, the exits
submitted at time zero are applied, some time later, by every table of what each node has
finalized. The healthy rows are used on the run up to that time only, so the argument is not
circular: the bound on the tables in use after it (`faultsBelow_of_massExit`) follows from what the
nodes hold by then. -/

namespace Consensus.Goldilocks.DynastyRule
open Model FG TableRule

section Run
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V}

/-- The healthy rows that the examples use, at one index and one GST: requests are finalized, and
final blocks are fresh. Both are proved for every valid run, before any example. -/
structure HealthyRows (L : Leaders F) (K : Advert) (N : Host F (pubOf E)) (rho : Run F E)
    (i : K.Idx) (gst : Time) : Prop where
  requested : HealthyService L K rho gst → FaultsBelow K dynasty N rho →
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon → Requested K N rho i gst
  fresh : HealthyService L K rho gst → FaultsBelow K dynasty N rho →
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon →
      ∃ D R, D < 4 * (K.params.latency .final i + 1) ∧
        D + R ≤ 4 * (K.params.latency .final i + 1) ∧
        FreshFinal (delays rho K.params.catchUp) N rho (healFrom K rho .final i gst) D R

/-- The facts about a node on one run that hold whatever the validators do. -/
structure NodeFacts (K : Advert) (N : Host F (pubOf E)) (rho : Run F E) : Prop where
  final : FinalFacts K dynasty N rho
  head : HeadFacts N rho
  grows : ∀ v i j, i ≤ j → HonestCut rho v j →
    finalChain (nodeAt N rho v i) <+: finalChain (nodeAt N rho v j)

/-- When everything submitted at time zero is applied: the final latency, then the deadline of
dynasties and catch-up, all counted from the heal point after GST zero. -/
def appliedBy (K : Advert) (rho : Run F E) (i : K.Idx) : Time :=
  healFrom K rho .final i 0 + E.ΔAC + delays rho (K.params.latency .final i) +
    delays rho (deadline K i 0) + delays rho K.params.catchUp

variable {L : Leaders F} {K : Advert} {N : Host F (pubOf E)} {rho : Run F E}

/-- On a run with everybody awake whose last event is at the horizon, the last cut is there. -/
private theorem last_cut (hv : rho.ExecutionValid) (h0 : 0 ≤ rho.horizon) {v : V}
    (hh : v ∉ rho.faultyAt rho.horizon) (ha : E.awake v rho.horizon = true) :
    rho.cutTime rho.events.length = rho.horizon := by
  have laws := (sysOf_laws O F V).trace ⟨E, rho⟩ hv
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (hv.tick_total v _ h0 le_rfl hh ha)
  have hkl : k < rho.events.length := (List.getElem?_eq_some_iff.1 hk).1
  refine le_antisymm (laws.cutTime_le_horizon _ le_rfl) ?_
  have : rho.cutTime (k + 1) = rho.horizon := by simp only [Model.Run.cutTime, hk]; rfl
  exact this.ge.trans (laws.cutTime_mono (k + 1) _ hkl le_rfl)

/-- **Everything submitted at time zero is applied by `appliedBy`**: every table of what each
honest node has finalized at the end of the run starts with one list `P` of requests, which
contains every request submitted at time zero to somebody honest and awake. -/
theorem applied_at_end (hc : 1 ≤ K.params.catchUp)
    (hv : rho.ExecutionValid) (awake : ∀ v t, E.awake v t = true) {i : K.Idx}
    (rows : HealthyRows L K N rho i 0) (facts : NodeFacts K N rho)
    (service : HealthyService L K rho 0) (bound : FaultsBelow K dynasty N rho)
    (led : LedOn L K rho .final i (readyFrom K rho 0) rho.horizon)
    (late : appliedBy K rho i ≤ rho.horizon) {w : V} (hw : w ∉ rho.faultyAt rho.horizon) :
    ∃ P, (∀ x, rho.point.SubmittedToSome x 0 →
        (Valset.Request.decode (Fintype.card V) x).isSome → x ∈ P) ∧
      ∀ v, HonestCut rho v rho.events.length →
        ∀ H ∈ tablesOf dynasty N (finalChain (nodeAt N rho v rho.events.length)), P <+: H := by
  have hΔ := E.ΔAC_pos
  have pos : ∀ n, 0 ≤ delays rho n := fun n => mul_nonneg (Int.natCast_nonneg n) hΔ.le
  have hh0 : 0 ≤ healFrom K rho .final i 0 := add_nonneg (le_max_right _ _) (pos _)
  set t := healFrom K rho .final i 0 + E.ΔAC + delays rho (K.params.latency .final i) with ht
  have hsum : appliedBy K rho i = t + delays rho (deadline K i 0) + delays rho K.params.catchUp :=
    rfl
  have h1 := pos (K.params.latency .final i)
  have h2 := pos (deadline K i 0)
  have h3 := pos K.params.catchUp
  have ht0 : 0 ≤ t := by linarith
  have hth : t ≤ rho.horizon := by linarith
  have honest : ∀ {s}, s ≤ rho.horizon → rho.point.HonestAt w s := fun hs hf =>
    hw (rho.faultyAt_mono hs hf)
  have hwt : HonestCut rho w ((reads rho).endCut t) := honestCut_endCut ht0 (honest hth)
  have hct : rho.cutTime ((reads rho).endCut t) ≤ t :=
    Nat.findGreatest_spec (P := fun j => rho.cutTime j ≤ t) (Nat.zero_le _) ht0
  have hend := last_cut hv (ht0.trans hth) hw (awake _ _)
  obtain ⟨D, R, hD, hR, row⟩ := rows.fresh service bound led
  refine ⟨requests (finalChain (nodeAt N rho w ((reads rho).endCut t))), fun x hx hd => ?_,
    fun v hvc H hH => ?_⟩
  · exact requested_iff.1 (rows.requested service bound led) x 0 t hx hd
      (by rw [max_eq_right hh0]) hth w
      ⟨honest hth, fun _ _ _ => awake _ _⟩
  · obtain ⟨q, hq⟩ := run_of_dynasty (facts.final.accepted v _ hvc)
    refine (effective_of_final hc hD hR row facts.final bound facts.head hwt le_rfl
      ⟨hvc.2, fun _ _ _ => awake _ _⟩ ?_ List.prefix_rfl hq).2 H hH
    change max (rho.cutTime _) (healFrom K rho .final i 0) + delays rho (deadline K i 0) +
      delays rho K.params.catchUp ≤ _
    rw [hend]
    have : max (rho.cutTime ((reads rho).endCut t)) (healFrom K rho .final i 0) ≤ t :=
      max_le hct (by linarith)
    linarith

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
theorem faultsBelow_of_massExit (hc : 1 ≤ K.params.catchUp)
    (hβ : 0 < K.params.β) (hβK : 0 < K.params.βK) (hv : rho.ExecutionValid)
    (hnc : ¬ rho.HashCollision) (awake : ∀ v t, E.awake v t = true) {i : K.Idx}
    (rows : ∀ rho : Run F E, rho.ExecutionValid → ¬ rho.HashCollision → HealthyRows L K N rho i 0)
    (facts : ∀ rho : Run F E, rho.ExecutionValid → ¬ rho.HashCollision → NodeFacts K N rho)
    (eager : rho.log.EagerFrom rho.point 0) (hΔ : 1 < E.ΔAC) (hΔF : 1 < E.ΔFG)
    (hfg : E.ΔFG ≤ delays rho K.params.fgDelay) {X : Finset V} (hX : X ≠ Finset.univ) {κ : Time}
    (faulty : ∀ t, rho.faultyAt t = if κ ≤ t then X else ∅) (hκ : appliedBy K rho i < κ)
    (hκh : κ ≤ rho.horizon)
    (led : LedOn L K (rho.truncate (κ - 1)) .final i (readyFrom K (rho.truncate (κ - 1)) 0)
      (rho.truncate (κ - 1)).horizon)
    (submitted : ∀ u ∈ X, rho.point.SubmittedToSome (exitTx (rho.ownKey u)) 0)
    (only : ∀ v i c, HonestCut rho v i → Accepted (nodeAt N rho v i) c → ∀ x ∈ requests c,
      ∃ u ∈ X, x = exitTx (rho.ownKey u)) : FaultsBelow K dynasty N rho := by
  set rho' := rho.truncate (κ - 1) with hr
  have efaulty : rho'.faultyAt = rho.faultyAt := rho.truncate_faultyAt _
  have ehor : rho'.horizon = κ - 1 := rho.truncate_horizon _
  have ekey : ∀ v, rho'.ownKey v = rho.ownKey v := fun v =>
    congrArg (fun k : Fin (Fintype.card V) ≃ V => k.symm v) (rho.truncate_key _)
  have pos : ∀ n, 0 ≤ delays rho n := fun n => mul_nonneg (Int.natCast_nonneg n) E.ΔAC_pos.le
  have hκ0 : 0 ≤ κ - 1 := by
    have h0 : 0 ≤ appliedBy K rho i := by
      unfold appliedBy healFrom
      have := pos (K.params.heal .final i)
      have := pos (K.params.latency .final i)
      have := pos (deadline K i 0)
      have := pos K.params.catchUp
      have := le_max_right (0 : Time) 0
      linarith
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
  have service' : HealthyService L K rho' 0 := by
    refine ⟨(Model.Run.truncate_eagerFrom hv hb eager).psync le_rfl hΔ hΔF,
      fun v t _ _ _ => awake v t, hfg, fun t _ _ hC => ?_⟩
    have e : rho'.point.faultyAt rho'.horizon = ∅ := by
      change rho'.faultyAt _ = _
      rw [efaulty, ehor, none' _ le_rfl]
    rw [e, Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
    exact mul_pos hβK (by exact_mod_cast Finset.card_pos.2 hC)
  have bound' : FaultsBelow K dynasty N rho' :=
    faultsBelow_of_exits (j₀ := rho'.events.length + 1) (P := X.toList.map fun u =>
      exitTx (rho'.ownKey u)) hβ hv' dynasty_forward facts'.final facts'.grows hX
      (fun t v h => by
        rw [efaulty, faulty] at h
        split_ifs at h
        · exact h
        · cases h)
      (fun k _ hk => by rw [efaulty]; exact none' _ (cut' _ hk))
      only' (fun u hu => List.mem_map.2 ⟨u, Finset.mem_toList.2 hu, rfl⟩)
      (fun v h => absurd h.1 (by omega))
  obtain ⟨P, hP, h₀⟩ := applied_at_end hc hv' awake (rows rho' hv' hnc') facts' service' bound'
    led ((Int.le_sub_one_of_lt hκ).trans ehor.ge) (w := w) (by
      rw [efaulty, ehor, none' _ le_rfl]; exact Finset.notMem_empty _)
  refine faultsBelow_of_exits (j₀ := rho'.events.length) hβ hv dynasty_forward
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
    refine h₀ v ⟨le_rfl, ?_⟩
    change v ∉ rho'.faultyAt _
    rw [efaulty, none' _ (cut' _ le_rfl)]
    exact Finset.notMem_empty _

end Run
end Consensus.Goldilocks.DynastyRule
end
