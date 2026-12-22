module
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLean.Lemmas.Shape.Roles

public section

/-! # The direct Goldilocks family is the compiled chain shape

`goldilocksFamily_eq`: the family the headline is stated over equals `compiled (goldilocks S)`,
over which the obligations are proved. `correct_iff_compiled` carries correctness across the
equality in both directions; `GoldilocksCorrect.compiled` reads the headline on the compiled
shape. -/

namespace Consensus.Goldilocks

open Model Blocks Shape AsChainShape

section Agree
variable {S : Setup} {pub : Public}

private theorem selSpec_eq :
    (goldilocksFamily S pub).selSpec = (compiled (goldilocks S) pub).selSpec := by
  funext r; cases r <;> rfl

private theorem role_eq :
    (goldilocksFamily S pub).role = (compiled (goldilocks S) pub).role := by
  funext d; cases d <;> rfl

private theorem gossip_eq :
    (goldilocksFamily S pub).gossip = (compiled (goldilocks S) pub).gossip := by
  funext st t
  let L : PubState S pub := st.1
  have hC : (compiled (goldilocks S) pub).gossip st t = dite (1 ≤ pub.n) (fun hn =>
    (nodeOps (S.params pub hn) S.vote (S.sign pub) (S.release pub)).gossip (L hn) t)
    (fun _ => []) := rfl
  by_cases hn : 1 ≤ pub.n
  · refine Eq.trans (b := (nodeOps (S.params pub hn) S.vote (S.sign pub) (S.release pub)).gossip
      (L hn) t) ?_ (hC.trans (dite_eq_left hn)).symm
    refine (dite_eq_left (c := 1 ≤ pub.n) hn).trans ?_
    unfold nodeOps
    dsimp only
    cases (L hn).relayBuf <;> rfl
  · exact Eq.trans (b := []) (dite_eq_right (c := 1 ≤ pub.n) hn)
      (hC.trans (dite_eq_right hn)).symm

private theorem act_eq :
    (goldilocksFamily S pub).act = (compiled (goldilocks S) pub).act := by
  funext st d
  cases d with
  | propose s hs =>
    refine Eq.trans ?_ (compile_act (goldilocks S pub) st _).symm
    change ((_, _), (Option.map _ ((goldilocks S pub).propose st.1 s).2).toList) =
      ((_, _), ((Option.map _ ((goldilocks S pub).propose st.1 s).2).toList).map _)
    refine Prod.ext rfl ?_
    cases ((goldilocks S pub).propose st.1 s).2 with
    | none => rfl
    | some x =>
      exact congrArg (fun r => [(r, _)])
        (congrArg (Option.getD · _)
          (Simulation.candidateRole_item S.vote pub.n (.propose s hs) _)).symm
  | act s k => rfl
  | poll t =>
    refine Eq.trans ?_ (compile_act (goldilocks S pub) st _).symm
    refine Prod.ext rfl ((List.map_congr_left fun x _ => ?_).trans List.map_map.symm)
    exact congrArg (fun r => (r, _)) (Simulation.pollRole_eq S.vote pub.n x.1)
  | pollPropose t =>
    refine Eq.trans ?_ (compile_act (goldilocks S pub) st _).symm
    change _ = withRoles _ (withMempool st.2 _ ((goldilocks S pub).pollPropose st.1 t))
    rw [goldilocks_pollPropose_eq]
    by_cases hn : 1 ≤ pub.n
    · rw [dite_eq_left hn]; rfl
    · rw [dite_eq_right hn]
      exact Prod.ext (Prod.ext (funext fun h => absurd h hn) rfl) rfl

private theorem deliver_eq :
    (goldilocksFamily S pub).deliverDuties = (compiled (goldilocks S) pub).deliverDuties := by
  funext t
  change (if t < 0 then [] else [ShapeDuty.poll t.toNat]) =
    (if 0 ≤ t then [ShapeDuty.poll t.toNat] else []) ++ []
  by_cases h : 0 ≤ t
  · rw [ite_eq_right (not_lt.2 h), ite_eq_left h]; rfl
  · rw [ite_eq_left (not_le.1 h), ite_eq_right h]; rfl

private theorem duties_eq :
    (goldilocksFamily S pub).duties = (compiled (goldilocks S) pub).duties := by
  funext t
  have hs : (0:Time) < 4 * pub.ΔAC := mul_pos (by decide) pub.ΔAC_pos
  change (if t < 0 then [] else _) = (skeleton pub S.vote).duties t
  by_cases h : 0 ≤ t
  · refine (ite_eq_right (not_lt.2 h)).trans ?_
    have hp : (skeleton pub S.vote).proposeAt t =
        (if h : 0 < (t / (4 * pub.ΔAC)).toNat ∧ t % (4 * pub.ΔAC) = 0 then
          [ShapeDuty.propose _ h.1] else [] : List (ShapeDuty S.vote.Kind)) := by
      have e : (skeleton pub S.vote).grid.slotAt? 0 t =
          if t % (4 * pub.ΔAC) = 0 then some (t / (4 * pub.ΔAC)).toNat else none := by
        change (if 0 ≤ t - 0 ∧ (t - 0) % (4 * pub.ΔAC) = 0 then
          some ((t - 0) / (4 * pub.ΔAC)).toNat else none) = _
        simp [h]
      unfold Skeleton.proposeAt
      rw [e]
      by_cases hm : t % (4 * pub.ΔAC) = 0
      · by_cases hq : 0 < (t / (4 * pub.ΔAC)).toNat
        · rw [dite_eq_left ⟨hq, hm⟩, ite_eq_left hm]; exact dite_eq_left hq
        · rw [dite_eq_right (fun x => hq x.1), ite_eq_left hm]; exact dite_eq_right hq
      · rw [dite_eq_right (fun x => hm x.2), ite_eq_right hm]; rfl
    change _ = _ ++ (_ ++ (_ ++ ((skeleton pub S.vote).proposeAt t ++ (_ ++ (_ ++ [])))))
    rw [hp]
    change _ = (if 0 ≤ t then _ else _) ++ ((if 0 ≤ t then _ else _) ++ ((if 0 ≤ t then _ else _) ++
      (_ ++ ((if 0 ≤ t then _ else _) ++ ((if 0 ≤ t then _ else _) ++ [])))))
    have hi : ∀ l : List (ShapeDuty S.vote.Kind), (if 0 ≤ t then l else []) = l :=
      fun l => ite_eq_left h
    refine Eq.trans ?_ (congrArg₂ (· ++ ·) (hi _) (congrArg₂ (· ++ ·) (hi _)
      (congrArg₂ (· ++ ·) (hi _) (congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) (hi _)
        (congrArg₂ (· ++ ·) (hi _) rfl)))))).symm
    rw [List.append_assoc]; rfl
  · refine (ite_eq_left (not_le.1 h)).trans ?_
    have hp : (skeleton pub S.vote).proposeAt t = [] := by
      have e : (skeleton pub S.vote).grid.slotAt? 0 t = none :=
        ite_eq_right (fun x => h (by simpa using x.1))
      unfold Skeleton.proposeAt; rw [e]
    change _ = _ ++ (_ ++ (_ ++ ((skeleton pub S.vote).proposeAt t ++ (_ ++ (_ ++ [])))))
    rw [hp]
    change _ = (if 0 ≤ t then _ else _) ++ ((if 0 ≤ t then _ else _) ++ ((if 0 ≤ t then _ else _) ++
      (_ ++ ((if 0 ≤ t then _ else _) ++ ((if 0 ≤ t then _ else _) ++ [])))))
    simp only [ite_eq_right h]; rfl
end Agree

/-- The direct text is the certified family. -/
theorem goldilocksFamily_eq (S : Setup) : goldilocksFamily S = compiled (goldilocks S) := by
  funext pub
  have h1 := selSpec_eq (S := S) (pub := pub)
  have h2 := role_eq (S := S) (pub := pub)
  have h4 := gossip_eq (S := S) (pub := pub)
  have h5 := act_eq (S := S) (pub := pub)
  have h6 := deliver_eq (S := S) (pub := pub)
  have h7 := duties_eq (S := S) (pub := pub)
  change goldilocksFamily S pub = { goldilocksFamily S pub with
    selSpec := (compiled (goldilocks S) pub).selSpec, role := (compiled (goldilocks S) pub).role
    gossip := (compiled (goldilocks S) pub).gossip, act := (compiled (goldilocks S) pub).act
    deliverDuties := (compiled (goldilocks S) pub).deliverDuties
    duties := (compiled (goldilocks S) pub).duties }
  rw [← h1, ← h2, ← h4, ← h5, ← h6, ← h7]

/-- Correctness of a family with leaders `L` moves along an equality of families. -/
private theorem correct_congr {O : OutputSchema} {F G : ProtocolFamily O} (e : F = G)
    {L : Leaders F} {L' : Leaders G} (hL : HEq L L') {V : Type} [Fintype V] [DecidableEq V]
    {K : Contract ProgressReq} :
    CorrectProtocol (sysOf O F V) (L.progress V) K ↔
      CorrectProtocol (sysOf O G V) (L'.progress V) K := by
  subst e; cases hL; rfl

/-- The leaders of the compiled shape. -/
noncomputable def shapeLeaders (S : Setup) : Leaders (compiled (goldilocks S)) :=
  ⟨fun pub => (goldilocks S pub).skel.grid, fun _ s => ShapeRole.proposer s,
    fun pub => (compiled (goldilocks S) pub).participationRole⟩

/-- They name the committee the protocol declares. -/
theorem shapeLeaders_role (S : Setup) :
    (shapeLeaders S).role = fun _ s => ShapeRole.proposer s := by rfl

theorem shapeLeaders_grid (S : Setup) :
    (shapeLeaders S).grid = fun pub => (goldilocks S pub).skel.grid := by rfl

theorem shapeLeaders_observes (S : Setup) : (shapeLeaders S).Observes := by
  intro _ _; rfl

/-- They are the leaders of `goldilocksFamily`, along `goldilocksFamily_eq`. -/
theorem leaders_heq (S : Setup) : HEq (goldilocksLeaders S) (shapeLeaders S) := by
  have h : ∀ (F G : ProtocolFamily schema) (_ : F = G) (g : Public → TimeGrid)
      (r : (pub : Public) → Slot → (F pub).Role) (r' : (pub : Public) → Slot → (G pub).Role)
      (c : (pub : Public) → Time → Option (F pub).Role)
      (c' : (pub : Public) → Time → Option (G pub).Role), HEq r r' → HEq c c' →
      HEq (Leaders.mk g r c : Leaders F) (Leaders.mk g r' c' : Leaders G) := by
    rintro F G rfl g r r' c c' h h'; cases h; cases h'; rfl
  exact h _ _ (goldilocksFamily_eq S) _ _ _ _ _ HEq.rfl HEq.rfl

/-- Their progress reader is that of the shape. -/
theorem shapeLeaders_progress (S : Setup) (V : Type) [Fintype V] [DecidableEq V] :
    (shapeLeaders S).progress V = shapeProgress (goldilocks S) V := by
  refine (Leaders.progress_eq fun π c s e p x => ?_).symm
  cases π <;> rfl

/-- The direct family is correct exactly when the compiled shape is. -/
theorem correct_iff_compiled (S : Setup) (V : Type) [Fintype V] [DecidableEq V]
    (K : Contract ProgressReq) :
    CorrectProtocol (sysOf schema (goldilocksFamily S) V) ((goldilocksLeaders S).progress V) K ↔
      CorrectProtocol (sysOf schema (compiled (goldilocks S)) V)
        (shapeProgress (goldilocks S) V) K := by
  rw [← shapeLeaders_progress]
  exact correct_congr (goldilocksFamily_eq S) (leaders_heq S)

/-- The leaders name the committee the protocol declares. -/
theorem goldilocksLeaders_observes (S : Setup) : (goldilocksLeaders S).Observes := fun _ _ => rfl

/-- The advertised numbers and patterns are the contract's. -/
theorem goldilocksAdvert_contract {S : Setup} (A : ContractAssumptions S) :
    (goldilocksAdvert A).contract = goldilocksContract A (contract_coefficients S A) := rfl

/-- **The one-run form of the headline is the system-level one**: `goldilocksFamily S` is correct,
with regimes that occur, exactly when the compiled shape is a `CorrectProtocol` at the contract of
the endpoint, at every finite validator type. -/
theorem goldilocks_correct_iff_system (S : Setup) (A : ContractAssumptions S) :
    (Correct (goldilocksLeaders S) (goldilocksAdvert A) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V], (goldilocksAdvert A).params.Room (Fintype.card V) →
        Occurs (goldilocksLeaders S) (goldilocksAdvert A)
          (regimes (goldilocksLeaders S) (goldilocksAdvert A)) V) ↔
    ∀ (V : Type) [Fintype V] [DecidableEq V],
      CorrectProtocol (sysOf schema (compiled (goldilocks S)) V) (shapeProgress (goldilocks S) V)
        (goldilocksContract A (contract_coefficients S A)) :=
  (correct_iff_system (goldilocksLeaders_observes S)).trans
    ⟨fun h V _ _ => (correct_iff_compiled S V _).1 (h V),
      fun h V _ _ => (correct_iff_compiled S V _).2 (h V)⟩

end Consensus.Goldilocks

end
