module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Projection
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Candidates
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.FastExpiry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Groups

public section

/-! # Fast candidates at the update and the adjacent call

* `effective_record_update_slot_growth`: writing a held candidate leaves that candidate or a
  strictly later descendant.
* `UpTo.deepest_of_subset`: a deepest block of `T` lying in `S ⊆ T` is the deepest block of `S`.
* `UpTo.candidate_after_fast_update`, `UpTo.candidate_at_adjacent_call`: full viability makes the
  newly selected fast lock an exact toFG candidate, which persists into an adjacent call with the
  same frame and timestamp.

Generic effective-record preservation and interval contracts are in `Obligations/HealthyEffective`.
-/

namespace Consensus.Goldilocks.Obligations

variable {sp : AC.ACParams} {FGP : Type} {U : Set (AC.Blk sp.n FGP)}

/-- Writing a held candidate leaves that candidate or a strictly later descendant.
The guard can retain a record only above the candidate, never an older fork. -/
theorem effective_record_update_slot_growth
    {Φ : AC.Frm sp.n FGP} (hΦ : FrameOK Φ) {A : AC.ACState sp.n}
    {P : AC.Blk sp.n FGP} (hP : P ∈ Φ.tree) :
    let C := (AC.lookup Φ (AC.updateLatestConfirmed sp A Φ P).latestConfirmed).getD Φ.F
    Φ.Anc P C ∧ (C = P ∨ P.slot < C.slot) := by
  obtain ⟨C, hC, hr, hPC⟩ := AC.updateLatestConfirmed_recAbove (A := A) hP
  simp only [← hr, AC.lookup_of_mem hΦ hC, Option.getD_some]
  exact ⟨hPC, (eq_or_ne C P).imp_right fun he => (hPC.slot_le hΦ.coherent).2 he.symm⟩

section CoveredEndpoint

variable {tr : GoldilocksTrace sp}
  {K : AC.CommitteeDict sp.n} {H : Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)} {g ΔF a : Time}

namespace UpTo

/-- A deepest block of `T` lying in `S ⊆ T` is the deepest block of `S`. -/
theorem deepest_of_subset {FGP : Type} {Φ : AC.Frm sp.n FGP}
    {S T : Set (AC.Blk sp.n FGP)} {D : AC.Blk sp.n FGP} (hT : AC.deepest Φ T = some D)
    (hST : S ⊆ T) (hD : D ∈ S) : AC.deepest Φ S = some D := by
  have h : AC.IsDeepest Φ S D := ⟨hD, fun C hC hne => (AC.deepest_mem hT).2 C (hST hC) hne⟩
  cases hd : AC.deepest Φ S with
  | none =>
    unfold AC.deepest at hd
    simp only [show ∃ B, AC.IsDeepest Φ S B from ⟨D, h⟩, ↓reduceDIte, reduceCtorEq] at hd
  | some D' =>
    have h' := AC.deepest_mem hd
    by_contra hne
    have hne' : D' ≠ D := fun h => hne (congrArg some h)
    rcases h.2 D' h'.1 hne' with h₁ | ⟨h₁, h₂⟩ <;>
      rcases h'.2 D h.1 (Ne.symm hne') with h₃ | ⟨h₃, h₄⟩ <;> omega

/-- Full viability makes the newly selected fast lock an exact toFG candidate,
including the second normalization by liveLocks at the adjacent call. -/
theorem candidate_after_fast_update {A : AC.ACState sp.n} {Phi : AC.Frm sp.n FGP}
    (hPhi : FrameOK Phi) {t : Time} {u : Nat} {P : AC.Blk sp.n FGP}
    (hPv : P ∈ Phi.viableTree Phi.tree)
    (hconf : AC.getConfirmation sp A Phi u = some P)
    (hnv : ¬ AC.conflictsWithLock sp A.locks Phi t P)
    (hfast : AC.fastSelect sp A Phi u P = some P)
    (_hlive : sp.slot t ≤ u + sp.k) (hage : sp.slot t ≤ u + 2)
    (hcap : ∀ l ∈ A.locks, l.expiry ≤ l.slot + sp.k) :
    P ∈ AC.toFGCandidates sp (AC.updateConfirmation sp A Phi t u) Phi t := by
  have hself : Phi.viableAncestor P = P := AC.viableAncestor_self hPhi hPv.1 (Or.inl hPv)
  have hD := deepest_of_subset (S := {B | B ∈ {B | B ∈ AC.confirmationPath sp Phi P ∧
      ¬ AC.conflictsWithLock sp A.locks Phi t B} ∧ AC.FastTest sp A Phi u B}) hfast
    (fun B hB => ⟨hB.1.1, hB.2⟩)
    ⟨⟨(AC.deepest_mem hfast).1.1, hnv⟩, (AC.deepest_mem hfast).1.2⟩
  set e := AC.fastExpiry sp A.locks Phi t u
  have he : sp.slot t ≤ e := AC.slot_le_fastExpiry sp _ _ _ _ hcap hage
  have hmove : (⟨P.root, u, true, e⟩ : AC.Lock) =
      ⟨(Phi.viableAncestor P).root, u, true, e⟩ := by rw [hself]
  refine ⟨hPv, ⟨P.root, u, true, e⟩, ⟨⟨P.root, u, true, e⟩, ?_, P, hPv.1, rfl, he, hmove⟩,
    rfl, rfl, hage⟩
  rw [AC.updateConfirmation_locks_of_some hconf]
  exact ⟨⟨P.root, u, true, e⟩, Or.inr ⟨_, AC.mem_newLocks.2 (Or.inl ⟨P, hD, rfl⟩), rfl⟩, P, hPv.1,
    rfl, he, hmove⟩

/-- The exact fast candidate persists into an adjacent call with the same frame
and timestamp. -/
theorem candidate_at_adjacent_call
    {y : Fin sp.n} {j u : Nat} {ell ell' : ACLabel (goldilocksNode sp)}
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hc : tr.projAC.CallAt y j ell) (hPhi : FrameOK ell.frame)
    (hframe : ell'.frame = ell.frame) (htime : tr.time (j + 1) = tr.time j)
    (hPv : P ∈ ell.frame.viableTree ell.frame.tree)
    (hconf : AC.getConfirmation sp (tr.projAC.state y j) ell.frame u = some P)
    (hnv : ¬ AC.conflictsWithLock sp (tr.projAC.state y j).locks ell.frame (tr.time j) P)
    (hfast : AC.fastSelect sp (tr.projAC.state y j) ell.frame u P = some P)
    (hpost : tr.projAC.post j =
      AC.updateConfirmation sp (tr.projAC.state y j) ell.frame (tr.time j) u)
    (hlive : sp.slot (tr.time j) ≤ u + sp.k) (hage : sp.slot (tr.time j) ≤ u + 2)
    (hcap : ∀ l ∈ (tr.projAC.state y j).locks, l.expiry ≤ l.slot + sp.k) :
    P ∈ AC.toFGCandidates sp (tr.projAC.state y (j + 1)) ell'.frame (tr.time (j + 1)) := by
  rw [tr.projAC.state_succ_of_call hc, hpost, hframe, htime]
  exact candidate_after_fast_update hPhi hPv hconf hnv hfast hlive hage hcap

end UpTo

end CoveredEndpoint

end Consensus.Goldilocks.Obligations
end
