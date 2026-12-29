module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Service
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo

public section

/-! # AC events in a retained prefix

Events are unchanged at cuts through the retention horizon. State-reading events additionally
use the trace's time order. These translations keep the ambient block universe unchanged.
-/

namespace Consensus.Goldilocks

namespace ACTrace

variable {P : Params} {FGP : Type} {A : ACInterface P FGP} {tr : ACTrace A} {d : Time}

theorem upTo_restartAt {y : Fin P.n} {i : Nat} :
    RestartAt (A := A) (tr.upTo d) y i ↔ tr.time i ≤ d ∧ tr.RestartAt y i := by
  simp only [RestartAt, Trace.upTo_callAt, and_assoc, exists_and_left]

theorem upTo_processAt {y : Fin P.n} {i : Nat} {m : A.Msg} :
    ProcessAt (A := A) (tr.upTo d) y i m ↔ tr.time i ≤ d ∧ tr.ProcessAt y i m := by
  simp only [ProcessAt, Trace.upTo_callAt, and_assoc, exists_and_left]

end ACTrace

namespace AC

variable {FGP : Type} {sp : ACParams}
  {tr : GTrace sp FGP} {d : Time}

theorem upTo_voteAt {y : Fin sp.n} {i : Nat} {e : Em sp FGP} :
    VoteAt (tr.upTo d) y i e ↔ tr.time i ≤ d ∧ VoteAt tr y i e := by
  simp only [VoteAt, Trace.upTo_callAt, and_assoc, exists_and_left]

theorem upTo_castAt {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP} :
    CastAt (tr.upTo d) y i ℓ e ↔ tr.time i ≤ d ∧ CastAt tr y i ℓ e := by
  simp only [CastAt, Trace.upTo_callAt, and_assoc]

private theorem state_eq (hm : Monotone tr.time) {y : Fin sp.n} {i : Nat}
    (hi : tr.time i ≤ d) : (tr.upTo d).state y i = tr.state y i :=
  Trace.upTo_state tr y fun _ hk => (hm hk.le).trans hi

theorem upTo_optimisticPoint (hm : Monotone tr.time) {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {A : ACState sp.n} :
    OptimisticPoint (tr.upTo d) y i ℓ A ↔ tr.time i ≤ d ∧ OptimisticPoint tr y i ℓ A := by
  simp only [OptimisticPoint, Trace.upTo_callAt, Trace.upTo_time]
  by_cases hi : tr.time i ≤ d
  · simp only [hi, true_and, state_eq hm hi]
  · simp only [hi, false_and]

end AC

end Consensus.Goldilocks

end
