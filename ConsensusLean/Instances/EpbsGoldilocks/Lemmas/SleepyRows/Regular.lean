module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # A regular update with a strict honest majority of participants

The Sleepy form of the regular confirmation: the honest signers need only outnumber the other
participants of the batch, not two thirds of the seats. Stock counterpart: the strict majority of
`update_adopts_extended_from` (`Goldilocks/Lemmas/Growing/Sleepy/Service/Later.lean:71`). -/

public section

namespace Consensus.EpbsGoldilocks

open Classical in
/-- The signers that `Declaration.score` counts: one held vote, early and satisfying `P`. -/
noncomputable def Declaration.supporters {n : Nat} (D : Declaration n Node) (P : Node → Prop) :
    Finset (Fin n) :=
  D.participants.filter fun i => let own := D.held.filter fun v => v.signer = i
    if 1 < own.card then false = true else ∃ v ∈ own, v ∈ D.support ∧ P v.target

theorem Declaration.card_supporters {n : Nat} {D : Declaration n Node} {P : Node → Prop} :
    (D.supporters P).card = D.score P := by
  unfold Declaration.supporters Declaration.score
  congr!

theorem Declaration.mem_supporters {n : Nat} {D : Declaration n Node} {P : Node → Prop}
    {a : HeadVote n} (hh : a ∈ D.held) (hs : a ∈ D.support)
    (hu : ∀ b ∈ D.held, b.signer = a.signer → b = a) (hP : P a.target) :
    a.signer ∈ D.supporters P := by
  classical
  have h1 : D.held.filter (fun v => v.signer = a.signer) = {a} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu v h.1 h.2, by rintro rfl; exact ⟨hh, rfl⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, hh, rfl⟩, ?_⟩
  simp only [h1, Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton, exists_eq_left]
  exact ⟨hs, hP⟩

theorem Declaration.of_mem_supporters {n : Nat} {D : Declaration n Node} {P : Node → Prop}
    {i : Fin n} (hi : i ∈ D.supporters P) : ∃ a ∈ D.held, a.signer = i ∧ P a.target := by
  classical
  have h := (Finset.mem_filter.mp hi).2
  dsimp only at h
  split_ifs at h
  obtain ⟨a, ha, -, hP⟩ := h
  exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, hP⟩

/-- The confirmation is a deepest candidate with a strict majority of the participants. -/
theorem regular_deepest {n : Nat} {Φ : Frame n} {s : Nat} {D : Declaration n Node}
    (hT : Φ.tree.Finite)
    (hR : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {b : Node}
    (hb : Confirmation.Candidate Φ s b)
    (hmaj : D.participants.card < 2 * (D.supporters (Extends Φ b)).card) :
    ∃ c, Confirmation.getConfirmation Φ s D = some c ∧
      D.participants.card < 2 * (D.supporters (Extends Φ c)).card ∧
      (Extends Φ b c ∨ Extends Φ c b → Extends Φ b c) := by
  simp only [Declaration.card_supporters] at hmaj ⊢
  obtain ⟨c, hc⟩ := Confirmation.deepest_exists (p := fun x => Confirmation.Candidate Φ s x ∧
    D.participants.card < 2 * D.score (Extends Φ x)) hT ⟨hb, hmaj⟩
      (by rintro x ⟨⟨B, hB, -, hr, -⟩, -⟩; exact ⟨B, hB, hr⟩)
  exact ⟨c, hc, (Confirmation.deepest_spec hc).1.2,
    Confirmation.extends_deepest hT hR hc ⟨hb, hmaj⟩⟩

/-- **The confirmation is at or above `b`** if signers `H` with one held vote each, early and above
`b`, outnumber the other participants. -/
theorem regular_above {n : Nat} {Φ : Frame n} {s : Nat} {D : Declaration n Node}
    (hT : Φ.tree.Finite)
    (hR : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {b : Node}
    (hb : Confirmation.Candidate Φ s b) (H : Finset (Fin n))
    (vote : ∀ v ∈ H, ∃ a ∈ D.held, a ∈ D.support ∧ a.signer = v ∧ Extends Φ b a.target ∧
      ∀ a' ∈ D.held, a'.signer = a.signer → a' = a) (hMaj : (D.participants \ H).card < H.card) :
    ∃ c, Confirmation.getConfirmation Φ s D = some c ∧ Extends Φ b c := by
  classical
  have hHb : H ⊆ D.supporters (Extends Φ b) := fun v hv => by
    obtain ⟨a, ha, he, rfl, hba, hu⟩ := vote v hv
    exact Declaration.mem_supporters ha he hu hba
  have h1 := Finset.card_le_card hHb
  have h2 := Finset.card_sdiff_add_card_eq_card (show H ⊆ D.participants from fun v hv =>
    (Finset.mem_filter.mp (hHb hv)).1)
  obtain ⟨c, hc, hmaj, hle⟩ := regular_deepest (D := D) hT hR hb (by omega)
  refine ⟨c, hc, hle ?_⟩
  -- the signers that count for `c` include one of `H`
  obtain ⟨v, hvc, hvH⟩ : ∃ v ∈ D.supporters (Extends Φ c), v ∈ H := by
    by_contra! hno
    have := Finset.card_le_card (show D.supporters (Extends Φ c) ⊆ D.participants \ H from
      fun v h => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h).1, hno v h⟩)
    omega
  obtain ⟨a, -, -, rfl, hba, hu⟩ := vote v hvH
  obtain ⟨a', ha', hs', hca⟩ := Declaration.of_mem_supporters hvc
  exact extends_total hR hba (hu a' ha' hs' ▸ hca)

namespace AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

open Classical in
/-- The declaration a regular update of slot `s` reads: all held votes, support resolved early. -/
noncomputable def regularView (A : State sp.n) (Φ : Frame sp.n) (s : Nat) : Declaration sp.n Node :=
  {A.headView Φ s ⊤ with support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support}

theorem regularView_eq (A : State sp.n) (Φ : Frame sp.n) (s : Nat) :
    regularView A Φ s =
      {A.headView Φ s ⊤ with
        support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support} := by
  rfl

theorem pool_of_held {s : Nat}
    {a : HeadVote sp.n} (ha : a ∈ (regularView A Φ s).held) :
    a.slot = s ∧ ∃ t, (a, t) ∈ A.heads := by
  classical
  unfold regularView State.headView Pool.read at ha
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
  obtain ⟨⟨_, t⟩, ⟨he, hs, -⟩, rfl⟩ := ha
  exact ⟨hs, t, he⟩

theorem early_sub_held {s : Nat} :
    (regularView A Φ s).support ⊆ (regularView A Φ s).held := by
  classical
  intro a ha
  unfold regularView State.headView Pool.read at ha ⊢
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at ha ⊢
  obtain ⟨⟨p, ⟨hp, hs, -⟩, rfl⟩, -⟩ := ha
  exact ⟨p, ⟨hp, hs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩, rfl⟩

/-- **A regular result that is not vetoed is recorded**: the record moves to it or keeps a
node above it. -/
theorem regular_records {s : Nat} {c : Node}
    (hc : Confirmation.getConfirmation Φ s (regularView A Φ s) = some c)
    (hv : ¬ veto sp A Φ t c) : Extends Φ c (regular sp A Φ t s).latestConfirmed := by
  classical
  unfold regular
  dsimp only
  rw [show Confirmation.getConfirmation Φ s {A.headView Φ s ⊤ with
    support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support} = some c from hc]
  dsimp only
  simp only [hv, ↓reduceIte]
  unfold record
  split
  · assumption
  · exact .refl

end AC

end Consensus.EpbsGoldilocks

end
