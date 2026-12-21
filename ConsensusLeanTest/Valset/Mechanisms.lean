module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.General
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Lemmas

public section

/-! # Mechanisms: three values, and what the general statement rejects -/

namespace Consensus.Goldilocks.TableRule
open Model FG DynastyRule

/-! ## Dynasties are one value -/

theorem dynasty_passes {n : Nat} (T : Tables) (A : Finset (Fin n)) :
    Passes T.installed A ↔ T.Passes A :=
  ⟨fun h => h.2, fun h => ⟨by simp [Tables.installed], h⟩⟩

private theorem rule_ext {n : Nat} {Q R : QuorumRule n} (h : Q.pass = R.pass) : Q = R := by
  cases Q; cases R; cases h; rfl

theorem dynasty_run (gp : FGParams) (c : List (FGBlock gp.n)) :
    dynasty.run gp c = DynastyRule.run gp c := by
  have hr : ∀ T : Tables, (dynasty.rule T : QuorumRule gp.n) = T.rule := fun T =>
    rule_ext (funext fun _ => funext fun A => decide_eq_decide.mpr (dynasty_passes T A))
  have hf : (fun (o : Option (ChainState gp.n × Tables)) (B : FGBlock gp.n) => o.bind fun s =>
      (({ gp with quorum := dynasty.rule s.2 } : FGParams).stateTransition s.1 B).map
        fun σ' => (σ', s.2.rotate s.1 σ')) =
      fun o B => o.bind fun s => (({ gp with quorum := s.2.rule } : FGParams).stateTransition
        s.1 B).map fun σ' => (σ', s.2.rotate s.1 σ') := by
    funext o B
    cases o with
    | none => rfl
    | some s =>
      exact congrArg (fun Q : QuorumRule gp.n =>
        (({ gp with quorum := Q } : FGParams).stateTransition s.1 B).map
          fun σ' => (σ', s.2.rotate s.1 σ')) (hr s.2)
  exact congrArg (fun f => c.foldl f (some (ChainState.init gp, Tables.genesis gp.genesis))) hf

/-- **The general rule at `dynasty` is the dynasty rule.** -/
theorem dynasty_quorum (gp : FGParams) : dynasty.quorum gp = DynastyRule.quorum gp := by
  refine rule_ext (funext fun c => funext fun A => ?_)
  have h := dynasty_run gp c
  unfold Mechanism.quorum Mechanism.tablesOf DynastyRule.quorum
  dsimp only
  rw [h]
  cases DynastyRule.run gp c with
  | none => exact decide_eq_false fun hp => hp.1 rfl
  | some s => exact decide_eq_decide.mpr (dynasty_passes s.2 A)

/-- Dynasties apply prefixes. -/
theorem dynasty_prefix (gp : FGParams) (c : List (FGBlock gp.n))
    (p : ChainState gp.n × dynasty.State) (h : dynasty.run gp c = some p) :
    dynasty.tables p.2 ≠ [] ∧ ∀ C ∈ dynasty.tables p.2, C.requests <+: requests c := by
  rw [dynasty_run] at h
  obtain ⟨h1, h2, -⟩ := capture_prefix gp h
  refine ⟨by simp [dynasty, Tables.installed], fun C hC => ?_⟩
  simp only [dynasty, Tables.installed, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  exacts [h1, h2]

/-! ## Two other values -/

/-- One quorum, of the current table. -/
def single : Mechanism := ⟨Tables, .genesis, Tables.rotate, fun T => [T.current]⟩

/-- Gradual change: dynasties whose captures apply at most `m` more requests each, in order. -/
def churn (m : Nat) : Mechanism where
  State := Tables
  start := .genesis
  step T σ σ' :=
    let T' := T.rotate σ σ'
    { T' with next := { T'.next with
        requests := T'.next.requests.take (T.next.requests.length + m) } }
  tables := Tables.installed

/-! ## What is rejected -/

variable {O : OutputSchema} {F : ProtocolFamily O} {L : Leaders F} {K : Advert} {M : Mechanism}
  {D : K.Idx → Nat → Nat} {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub}

/-- **A protocol whose tables never apply a request is rejected**, at every host, leader schedule
and advert that admits a set of validators. This is the behaviour of `static_satisfies`: its tables
can no longer differ from those that the finality rule counts with. -/
theorem frozen_rejected {n : Nat} (hn : 1 ≤ n) (hroom : K.params.Room n)
    (hM : ∀ s, ∀ C ∈ M.tables s, C.requests = []) : ¬ Correct L K M D N := by
  intro h
  have hr : K.params.Room (Fintype.card (Fin n)) := by rwa [Fintype.card_fin]
  obtain ⟨E, rho, -, -, i, gst, u, k, v, j, pre, x, post, o, -, -, -, -, -, -, -, -, -, -, -, -,
    hne, hall⟩ := ((h.2.2.2.2 (Fin n) (by simpa using hn)).2 hr).2.deposit
  obtain ⟨C, hC⟩ := List.exists_mem_of_ne_nil _ hne
  have h1 := (hall C hC).1
  have h0 : C.requests = [] := by
    unfold Mechanism.tablesOf at hC
    cases hrun : M.run (N (pubOf E) _).P.fg (headAt (N (pubOf E) _) rho v j) with
    | none => rw [hrun] at hC; simp at hC
    | some p => rw [hrun] at hC; exact hM _ _ hC
  rw [h0] at h1
  simp at h1

/-- A mechanism without tables is rejected. -/
theorem empty_rejected {gp : FGParams} (hM : M.tables (M.start gp.genesis) = []) :
    ¬ Correct L K M D N := fun h => (h.2.2.2.1 gp [] _ rfl).1 hM

/-- A mechanism that skips or reorders a request of an accepted chain is rejected: with a table of
`[exit, deposit 5]` on the chain `[deposit 5, exit, deposit 5]`, an exited key would weigh `5`. -/
theorem reorder_rejected {gp : FGParams} {c : List (FGBlock gp.n)}
    {p : ChainState gp.n × M.State} (hp : M.run gp c = some p) {C : Capture}
    (hC : C ∈ M.tables p.2) (hbad : ¬ C.requests <+: requests c) : ¬ Correct L K M D N :=
  fun h => hbad ((h.2.2.2.1 gp c p hp).2 C hC)

end Consensus.Goldilocks.TableRule
end
