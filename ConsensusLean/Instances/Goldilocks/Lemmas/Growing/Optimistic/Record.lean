module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordWrites
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Writer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Invariant

public section

/-! # Optimistic inclusion: the record after a call whose optimistic check selects the proposal

Inside one AC call of an honest node, every record write is an `update_latest_confirmed` with a
candidate of the call (`call_writes`). When one optimistic check of the call selects `P` and every
selection of the call is an ancestor of `P` in the frame, the record after the call names a
descendant of `P` (`call_record_extends`): the write of `P` keeps a record at or below which `P`
lies or moves it to `P`, and a later candidate below `P` keeps such a record. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote Payload)

section Record

variable {FGP : Type} {sp : ACParams}

/-- Writes of candidates below `P` keep a record at or above `P`. -/
private theorem Writes.recAbove {Φ : AC.Frm sp.n FGP} {New : AC.Blk sp.n FGP → Prop}
    {P : AC.Blk sp.n FGP} (hN : ∀ C, New C → C ∈ Φ.tree → Φ.Anc C P) {r r' : Nat}
    (h : Writes Φ New r r') (hr : AC.AncR Φ P r) : AC.AncR Φ P r' := by
  rw [writes_iff] at h
  induction h with
  | refl => exact hr
  | tail _ hs ih =>
    obtain ⟨C, hC, hn, hk | ⟨hnot, rfl⟩⟩ := hs
    · exact hk.2 ▸ ih
    · obtain ⟨E, hE, hEr, hPE⟩ := ih
      exact absurd ⟨E, hE, hEr, (hN C hn hC).trans hPE⟩ hnot

end Record

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {tr : AC.GTrace sp FGP}

/-- **The record after a call whose optimistic check selects `P`.** At a call of an honest node,
if one optimistic check of the call selects `P` and every optimistic selection of the call is an
ancestor of `P` in the call's frame, the record after the call names a block of the frame at or
above `P`. A restart performs no optimistic check and is excluded. -/
theorem call_record_extends {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    {x : Fin sp.n} (hx : x ∈ H) {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)}
    (hc : tr.CallAt x i ℓ) {P : AC.Blk sp.n FGP}
    (hbelow : ∀ A B, AC.OptimisticPoint tr x i ℓ A →
      AC.optimisticSelect sp A ℓ.frame (tr.time i) = some B → ℓ.frame.Anc B P)
    {A₀ : AC.ACState sp.n} (hpt : AC.OptimisticPoint tr x i ℓ A₀)
    (hsel : AC.optimisticSelect sp A₀ ℓ.frame (tr.time i) = some P) :
    ∃ E ∈ ℓ.frame.tree, E.root = (tr.post i).latestConfirmed ∧ ℓ.frame.Anc P E := by
  have he := hr.exec i ℓ hc.2 (hc.1 ▸ hx)
  rw [hc.1] at he
  have hconf {A : AC.ACState sp.n} (h : AC.optimisticSelect sp A ℓ.frame (tr.time i) = some P) :
      AC.AncR ℓ.frame P (AC.optimisticConfirmation sp A ℓ.frame (tr.time i)).latestConfirmed := by
    rw [AC.optimisticConfirmation_latestConfirmed_of_some h]
    exact AC.updateLatestConfirmed_recAbove (AC.optimisticSelect_mem_tree h)
  change AC.AncR ℓ.frame P _
  -- a receipt check, followed by the call's `try_vote`
  have receipt : ∀ R : AC.ACState sp.n,
      AC.tryVote sp x (AC.optimisticConfirmation sp R ℓ.frame (tr.time i)) ℓ.frame (tr.time i) =
        (tr.post i, ℓ.emits) →
      AC.optimisticSelect sp R ℓ.frame (tr.time i) = some P →
      AC.AncR ℓ.frame P (tr.post i).latestConfirmed := by
    intro R hR hRs
    have h := writes_tryVote x (AC.optimisticConfirmation sp R ℓ.frame (tr.time i)) ℓ.frame
      (tr.time i)
    rw [hR] at h
    exact h.recAbove (fun C ⟨e, he', hC⟩ _ => hbelow _ C ⟨hc, Or.inr (Or.inr ⟨e, he', rfl⟩)⟩ hC)
      (hconf hRs)
  obtain ⟨-, ⟨m, hm, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨e, he', rfl⟩⟩ := hpt
  · rw [hm] at he
    exact receipt _ he hsel
  · rw [hB] at he
    exact receipt _ he hsel
  · rw [AC.post_of_castAt hr hx ⟨hc, he'⟩]
    exact hconf hsel

/-- **The last optimistic point of a call.** A non-restart call of an honest node with an
optimistic point has a point whose pools hold those of every point of the call and of the state
before the call, with the state's restart time: the own vote's check when the call votes, else
its receipt check. -/
theorem point_top {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    {x : Fin sp.n} (hx : x ∈ H) {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)}
    (hnr : ℓ.call ≠ .restart) {A₀ : AC.ACState sp.n} (h₀ : AC.OptimisticPoint tr x i ℓ A₀) :
    ∃ A, AC.OptimisticPoint tr x i ℓ A ∧
      (∀ A', AC.OptimisticPoint tr x i ℓ A' → ∀ σ, A'.pool σ ⊆ A.pool σ) ∧
      (∀ σ, (tr.state x i).pool σ ⊆ A.pool σ) ∧ A.restartTime = (tr.state x i).restartTime := by
  have hc := h₀.1
  by_cases hne : ∃ e, e ∈ ℓ.emits
  · -- the own vote's check: the call leaves its pools and restart time
    obtain ⟨e, he'⟩ := hne
    have he := hr.exec i ℓ hc.2 (hc.1 ▸ hx)
    rw [hc.1] at he
    have hpost := congrArg Prod.fst he
    simp only at hpost
    have hP := AC.post_of_castAt hr hx ⟨hc, he'⟩
    have hpool := AC.optimistic_pool_eq (AC.admitVote sp e.readPoint (tr.time i) e.msg) ℓ.frame
      (tr.time i)
    have hrt := (AC.optimistic_keeps (AC.admitVote sp e.readPoint (tr.time i) e.msg) ℓ.frame
      (tr.time i)).2
    refine ⟨_, ⟨hc, Or.inr (Or.inr ⟨e, he', rfl⟩)⟩, fun A' hA' σ v hv => ?_, fun σ v hv => ?_, ?_⟩
    · have h := AC.optimisticPoint_pool_post hr hx hA' σ hv
      rwa [AC.state_succ_of_call hc, hP, hpool] at h
    · have h := AC.step_pool_subset x _ ℓ.frame (tr.time i) ℓ.call hnr σ hv
      rwa [hpost, hP, hpool] at h
    · rw [← hrt, ← hP, ← hpost]
      exact AC.step_restartTime x _ ℓ.frame (tr.time i) ℓ.call hnr
  · -- no own vote: the receipt check is the only one
    have hcall : ∀ A', AC.OptimisticPoint tr x i ℓ A' → A' = A₀ := by
      rintro A' ⟨-, h'⟩
      obtain ⟨-, h⟩ := h₀
      rcases h' with ⟨m', hm', rfl⟩ | ⟨B', hB', rfl⟩ | ⟨e, he, -⟩ <;>
        rcases h with ⟨m, hm, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨e, he, -⟩ <;> simp_all
    refine ⟨A₀, h₀, fun A' hA' σ v hv => hcall A' hA' ▸ hv, ?_⟩
    obtain ⟨_, ⟨m, -, rfl⟩ | ⟨B, -, rfl⟩ | ⟨e, he, -⟩⟩ := h₀
    · exact ⟨fun σ v hv => AC.mem_admitVote_pool hv, AC.admitVote_restartTime _ _ _⟩
    · exact ⟨fun σ v hv => hv, AC.blockReceipt_restartTime _ _ _⟩
    · exact absurd ⟨e, he⟩ hne

end Consensus.Goldilocks.Compose

end
