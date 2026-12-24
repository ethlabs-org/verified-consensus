module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Accepted

/-! # Disclosed ballots and same-slot paths

Every disclosed HEAD ballot is signed by an assigned seat, and a refined path to a node whose beacon
has no later slot stays at its first beacon. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat} {Φ : Frame n}

/-- A refined path from a beacon to a node whose beacon has no later slot stays at that beacon. -/
theorem root_eq_of_extends_slot (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {b : Beacon n} (hb : b ∈ Φ.tree) {i : Status} {y : Node} (h : Extends Φ ⟨b.root, i⟩ y)
    {Y : Beacon n} (hY : Y ∈ Φ.tree) (hYr : Y.root = y.root) (hslot : Y.slot ≤ b.slot) :
    y.root = b.root := by
  induction h generalizing Y with
  | refl => rfl
  | @tail x z hx he ih =>
    obtain ⟨A, hA, hAr, he | ⟨-, C, hC, hCr, hbind⟩⟩ := he
    · obtain rfl := hRoot hY hA (hYr.trans he.2.1)
      exact he.2.1.trans (hAr.trans (ih hA hAr (hslot)))
    · obtain rfl := hRoot hY hC (hYr.trans hCr.symm)
      have hxb := ih hA hAr (le_trans (Nat.le_of_lt hbind.2.1) hslot)
      obtain rfl := hRoot hA hb (hAr.trans hxb)
      exact (Nat.lt_irrefl _ (lt_of_lt_of_le hbind.2.1 hslot)).elim

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **A disclosed ballot has an assigned signer.** Its authentic carrier is in the view of the
honest node that released or received it, and observed signed votes are selected. -/
theorem disclosed_head_assigned {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} (hd : Disclosed ep r (.head a)) :
    a.signer ∈ r.2.sel (.c1 a.slot) := by
  obtain ⟨v, t, outer, hcomm, x, hx, -, ha⟩ := hd
  have hauth : x.auth = .signed a.signer (.c1 a.slot) := ha
  have hObs : x ∈ r.2.Observed := Family.observed_of_communicated r hv ⟨v, t, outer, hcomm, hx⟩
  exact r.2.selected_of_observed hObs (Model.Obj.Contains.refl _) hauth

end Consensus.EpbsGoldilocks

end
