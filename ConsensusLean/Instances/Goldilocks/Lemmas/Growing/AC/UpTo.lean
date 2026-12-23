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

theorem upTo_acceptAt {y : Fin P.n} {i : Nat} {B : A.Blk} :
    AcceptAt (A := A) (tr.upTo d) y i B ↔ tr.time i ≤ d ∧ tr.AcceptAt y i B := by
  simp only [AcceptAt, Trace.upTo_callAt, and_assoc, exists_and_left]

theorem upTo_processAt {y : Fin P.n} {i : Nat} {m : A.Msg} :
    ProcessAt (A := A) (tr.upTo d) y i m ↔ tr.time i ≤ d ∧ tr.ProcessAt y i m := by
  simp only [ProcessAt, Trace.upTo_callAt, and_assoc, exists_and_left]

theorem upTo_sendOrAdmit (hm : Monotone tr.time) {x : Fin P.n} {i : Nat} {m : A.Msg} :
    SendOrAdmit (A := A) (tr.upTo d) x i m ↔ tr.time i ≤ d ∧ tr.SendOrAdmit x i m := by
  by_cases hi : tr.time i ≤ d
  · simp only [SendOrAdmit, Trace.upTo_callAt, Trace.upTo_post, hi, true_and,
      Trace.upTo_state tr x fun _ hk => (hm hk.le).trans hi]
  · simp only [SendOrAdmit, Trace.upTo_callAt, hi, false_and, exists_false]

theorem upTo_lastWake (hm : Monotone tr.time) (y : Fin P.n) :
    ∀ {i : Nat}, tr.time i ≤ d → lastWake (A := A) (tr.upTo d) y i = tr.lastWake y i
  | 0, hi => by
    rw [lastWake, lastWake, upTo_restartAt (A := A), and_iff_right hi]
    rfl
  | i + 1, hi => by
    rw [lastWake, lastWake, upTo_restartAt (A := A), and_iff_right hi,
      upTo_lastWake hm y ((hm (Nat.le_succ i)).trans hi)]
    rfl

theorem upTo_deadline (hm : Monotone tr.time) {y : Fin P.n} {i : Nat}
    (hi : tr.time i ≤ d) (τ : Time) :
    deadline (A := A) (tr.upTo d) y i τ = tr.deadline y i τ := by
  simp only [deadline, upTo_lastWake hm y hi]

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

theorem upTo_updateAt (hm : Monotone tr.time) {y : Fin sp.n} {i s : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} :
    UpdateAt (tr.upTo d) y i s ℓ ↔ tr.time i ≤ d ∧ UpdateAt tr y i s ℓ := by
  by_cases hi : tr.time i ≤ d
  · simp only [UpdateAt, Trace.upTo_callAt, Trace.upTo_time, hi, true_and, state_eq hm hi]
  · simp only [UpdateAt, Trace.upTo_callAt, Trace.upTo_time, hi, false_and]

theorem upTo_resultAt (hm : Monotone tr.time) {y : Fin sp.n} {i s : Nat}
    {B : Blk sp.n FGP} {CV : Set (Vote sp.n)} :
    ResultAt (tr.upTo d) y i s B CV ↔ tr.time i ≤ d ∧ ResultAt tr y i s B CV := by
  by_cases hi : tr.time i ≤ d
  · simp only [ResultAt, upTo_updateAt hm, hi, true_and, state_eq hm hi]
  · simp only [ResultAt, upTo_updateAt hm, hi, false_and, exists_false]

theorem upTo_fastUpdateAt (hm : Monotone tr.time) {y : Fin sp.n} {i s : Nat}
    {B : Blk sp.n FGP} {CV : Set (Vote sp.n)} :
    FastUpdateAt (tr.upTo d) y i s B CV ↔ tr.time i ≤ d ∧ FastUpdateAt tr y i s B CV := by
  by_cases hi : tr.time i ≤ d
  · simp only [FastUpdateAt, upTo_updateAt hm, Trace.upTo_time, hi, true_and, state_eq hm hi]
  · simp only [FastUpdateAt, upTo_updateAt hm, Trace.upTo_time, hi, false_and, exists_false]

theorem upTo_optimisticPoint (hm : Monotone tr.time) {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {A : ACState sp.n} :
    OptimisticPoint (tr.upTo d) y i ℓ A ↔ tr.time i ≤ d ∧ OptimisticPoint tr y i ℓ A := by
  simp only [OptimisticPoint, Trace.upTo_callAt, Trace.upTo_time]
  by_cases hi : tr.time i ≤ d
  · simp only [hi, true_and, state_eq hm hi]
  · simp only [hi, false_and]

theorem upTo_optimisticLockAt (hm : Monotone tr.time) {y : Fin sp.n} {i s : Nat}
    {B : Blk sp.n FGP} {CV : Set (Vote sp.n)} :
    OptimisticLockAt (tr.upTo d) y i s B CV ↔
      tr.time i ≤ d ∧ OptimisticLockAt tr y i s B CV := by
  simp only [OptimisticLockAt, upTo_optimisticPoint hm, Trace.upTo_time, and_assoc, exists_and_left]

theorem upTo_fastLockAt (hm : Monotone tr.time) {y : Fin sp.n} {i s : Nat}
    {B : Blk sp.n FGP} {CV : Set (Vote sp.n)} :
    FastLockAt (tr.upTo d) y i s B CV ↔ tr.time i ≤ d ∧ FastLockAt tr y i s B CV := by
  simp only [FastLockAt, upTo_fastUpdateAt hm, upTo_optimisticLockAt hm, and_or_left]

theorem upTo_toFGAt (hm : Monotone tr.time) {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {B : Blk sp.n FGP} :
    ToFGAt (tr.upTo d) y i ℓ B ↔ tr.time i ≤ d ∧ ToFGAt tr y i ℓ B := by
  simp only [ToFGAt, Trace.upTo_callAt, Trace.upTo_time]
  by_cases hi : tr.time i ≤ d
  · simp only [hi, true_and, state_eq hm hi]
  · simp only [hi, false_and]

theorem upTo_joinedAt {y : Fin sp.n} {t : Time} (ht : t ≤ d) :
    JoinedAt (tr.upTo d) y t ↔ JoinedAt tr y t := by
  simp only [JoinedAt, ACTrace.upTo_restartAt (A := goldilocksAC sp FGP) (tr := tr),
    Trace.upTo_time]
  exact ⟨fun h k hk hkt => h k ⟨hkt.trans ht, hk⟩ hkt, fun h k hk hkt => h k hk.2 hkt⟩

theorem upTo_retainedBefore (hm : Monotone tr.time) {y : Fin sp.n} {i : Nat}
    (hi : tr.time i ≤ d) {v : Vote sp.n} {T : Time} :
    RetainedBefore (tr.upTo d) y i v T ↔ RetainedBefore tr y i v T := by
  rw [retainedBefore_iff, retainedBefore_iff]
  refine exists_congr fun q => and_congr_right fun hq => ?_
  rw [state_eq hm ((hm hq).trans hi)]
  refine and_congr_right fun _ => forall_congr' fun r => forall_congr' fun _ =>
    forall_congr' fun hri => not_congr ?_
  exact (ACTrace.upTo_restartAt (A := goldilocksAC sp FGP)).trans
    (and_iff_right ((hm hri.le).trans hi))

/-- Carry only reads acceptances through the voting cut; its retained witnesses survive. -/
theorem carryAt_upTo {y : Fin sp.n} {i s : Nat}
    (hi : tr.time i ≤ d) {U : Set (Blk sp.n FGP)} {e : Em sp FGP} {CV : Set (Vote sp.n)}
    (hbefore : sp.ts s + 3 * sp.Δ ≤ d) (h : CarryAt tr U y i e s CV) :
    CarryAt (tr.upTo d) U y i e s CV := by
  refine ⟨⟨h.awake, hi⟩, h.joined, ?_, h.holds⟩
  intro v hv
  obtain ⟨Hv, hHv, hr, ha⟩ := h.heads v hv
  refine ⟨Hv, hHv, hr, fun X hX => ?_⟩
  exact (ha X hX).imp_right fun ⟨k, hk, ht⟩ =>
    ⟨k, (ACTrace.upTo_acceptAt (A := goldilocksAC sp FGP)).mpr ⟨ht.le.trans hbefore, hk⟩, ht⟩

theorem upTo_messageServedBefore (hm : Monotone tr.time) {y : Fin sp.n} {i : Nat}
    (hi : tr.time i ≤ d) {v : Vote sp.n} {τ : Time} :
    MessageServedBefore (tr.upTo d) y i τ v ↔ MessageServedBefore tr y i τ v := by
  rw [messageServedBefore_iff, messageServedBefore_iff,
    ACTrace.upTo_deadline hm hi, upTo_retainedBefore hm hi]
  refine or_congr_left (exists_congr fun k => and_congr_right fun hk => ?_)
  have hkd := (hm hk).trans hi
  rw [ACTrace.upTo_deadline hm hkd]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    (ACTrace.upTo_processAt (A := goldilocksAC sp FGP)).trans (and_iff_right hkd)

end AC

end Consensus.Goldilocks

end
