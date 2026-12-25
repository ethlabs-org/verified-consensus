module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.PayloadSide
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.MergedSplit

@[expose] public section

/-! # A late payload: the proposer's walk

`walk_not_full`: a proposer that reads no YES for the block of the previous slot does not end its
walk at FULL of that block, if every vote it reads is for the block. -/

namespace Consensus.EpbsGoldilocks.LostPayload
open Goldilocks.AC (ACParams)

/-- **A FULL result of the head walk was the start or the choice at its block.** -/
theorem headWalk_full_source {n : Nat} {Φ : Frame n} {a : Node} {slot : Nat}
    {heads : Declaration n Node} {ptc : Beacon n → PtcCount n} {votes : Declaration n Node}
    {D : Node → Prop} {signed : Envelope n → Prop} {digest : Nat → Nat} (fuel : Nat)
    (B : Beacon n) (hB : B ∈ Φ.tree) (initial : Status)
    (h : (headWalk Φ a slot heads ptc votes D signed digest fuel B initial).status = .full) :
    (initial = .full ∧
      (headWalk Φ a slot heads ptc votes D signed digest fuel B initial).root = B.root) ∨
    ∃ X ∈ Φ.tree, X.root = (headWalk Φ a slot heads ptc votes D signed digest fuel B initial).root ∧
      chooseStatus Φ a slot X heads (ptc X) D signed digest votes = .full := by
  classical
  induction fuel generalizing B initial with
  | zero =>
    unfold headWalk at h ⊢
    dsimp only at h ⊢
    by_cases hi : initial = .pending
    · rw [ite_eq_left hi] at h
      exact Or.inr ⟨B, hB, rfl, h⟩
    · rw [ite_eq_right hi] at h
      exact Or.inl ⟨h, rfl⟩
  | succ k ih =>
    unfold headWalk at h ⊢
    dsimp only at h ⊢
    split_ifs at h ⊢ with hi hc hc
    · exact (ih _ hc.choose_spec.1.1 _ h).elim (fun h0 => by cases h0.1) Or.inr
    · exact Or.inr ⟨B, hB, rfl, h⟩
    · exact (ih _ hc.choose_spec.1.1 _ h).elim (fun h0 => by cases h0.1) Or.inr
    · exact Or.inl ⟨h, rfl⟩

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- A FULL anchor is below a lock's target. -/
theorem anchor_full_lock {V : Declaration sp.n Node} {b : Nat}
    (h : (AC.anchor sp (AC.unlock sp A Φ t V b) Φ t).status = .full) :
    ∃ y, Extends Φ (AC.anchor sp (AC.unlock sp A Φ t V b) Φ t) y ∧
      (y.status = .pending ∨ ∃ l ∈ A.locks, l.target = y) := by
  classical
  generalize hU : AC.unlock sp A Φ t V b = U at h ⊢
  unfold AC.anchor at h ⊢
  rcases hd : Confirmation.deepest Φ (fun x => ∃ l ∈ AC.live sp U Φ t, l.target = x) with _ | x
  · rw [hd] at h; cases h
  simp only [Option.getD_some] at h ⊢
  obtain ⟨l, hl, rfl⟩ := Confirmation.deepest_mem hd
  obtain ⟨l₀, hl₀, -, -, -, -, -, -, h1⟩ := AC.mem_live hl
  subst hU
  obtain ⟨l₁, hl₁, -, -, -, h2, h3⟩ := AC.unlock_locks hl₀
  obtain ⟨l₂, hl₂, -, -, -, -, -, -, h4⟩ := AC.mem_live hl₁
  rcases Nat.lt_or_ge l₁.slot b with hlt | hge
  · rcases h3 hlt with h5 | ⟨x, h5, -, h6, -⟩
    · exact ⟨_, h1, Or.inl (by rw [h5])⟩
    · exact ⟨_, (h1.trans (h5 ▸ h6)).trans h4, Or.inr ⟨l₂, hl₂, rfl⟩⟩
  · obtain rfl := h2 hge
    exact ⟨_, h1.trans h4, Or.inr ⟨l₂, hl₂, rfl⟩⟩

private theorem choice {P Q R : Prop} {_ : Decidable P} {_ : Decidable Q} {_ : Decidable R}
    (h : (if P then if Q then .full else .empty else if R then .empty else .pending : Status) =
      .full) : Q := by
  split_ifs at h
  assumption

/-- **The proposer's walk does not end at FULL of a block `B` of the previous slot**, if every vote
that it reads is for `B` and it reads no YES for the payload of `B`. -/
theorem walk_not_full {T : Set (Beacon sp.n)} (hsub : Φ.tree ⊆ T)
    (hRT : Set.InjOn (fun B : Beacon sp.n => B.root) T) (hF : Φ.F ∈ Φ.tree)
    {B : Beacon sp.n} (hB : B ∈ Φ.tree) (hs : sp.slot t = B.slot + 1)
    (hT : ∀ X ∈ T, X.slot ≤ B.slot)
    (hlock : ∀ l ∈ A.locks, l.target.status ≠ .pending →
      ∃ X ∈ T, X.root = l.target.root ∧ X.slot < B.slot)
    (hone : ∀ v ∈ (A.headView Φ B.slot ⊤).held, ∀ w ∈ (A.headView Φ B.slot ⊤).held,
      v.signer = w.signer → v = w)
    (hvote : ∀ v ∈ (A.headView Φ B.slot ⊤).held, v.target = ⟨B.root, .pending⟩)
    (hno : ∀ a u, (a, u) ∈ A.ptc → a.target.yes = true → a.target.root ≠ B.root)
    (hr : (AC.walk sp A Φ t true).2.1.root = B.root) :
    (AC.walk sp A Φ t true).2.1.status ≠ .full := by
  classical
  intro h
  have hRoot := hRT.mono hsub
  have hnot : ∀ {y : Node}, (y.status = .pending ∨ ∃ l ∈ A.locks, l.target = y) →
      ¬ Extends Φ ⟨B.root, .full⟩ y := fun {y} hy =>
    AC.not_extends_full_of_refinedBelow (c := B.slot) hsub hRT hT (hsub hB) rfl
      (AC.refinedBelow_iff.2 fun hp => by
        rcases hy with hy | ⟨l, hl, rfl⟩
        · exact absurd hy hp
        · exact hlock l hl hp)
  have hbeacon : ∀ x, AC.beacon sp Φ x ∈ Φ.tree := fun x =>
    (AC.beacon_mem (sp := sp) (Φ := Φ) x).elim id fun h => h ▸ hF
  unfold AC.walk at h hr
  dsimp only at h hr
  have hV : AC.views sp A Φ t true = A.headView Φ B.slot ⊤ := by
    unfold AC.views
    simp [hs]
  rcases headWalk_full_source _ _ (hbeacon _) _ h with ⟨ha, hr'⟩ | ⟨X, hX, hXr, hc⟩
  · -- the start: the anchor would be FULL of `B`
    obtain ⟨y, hy, hy'⟩ := anchor_full_lock ha
    refine hnot hy' ?_
    obtain ⟨D, hD, hDr, -⟩ := AC.anchor_full sp _ Φ t ha
    have he : (AC.beacon sp Φ _).root = _ := (AC.beacon_spec (sp := sp) Φ ⟨D, hD, hDr⟩).2
    rw [hr'.symm.trans hr] at he
    rwa [show (⟨B.root, .full⟩ : Node) = _ from (congrArg₂ Node.mk he ha.symm)]
  · obtain rfl := hRoot hX hB (hXr.trans hr)
    have hdom := chooseStatus_full_mem_domain hc
    -- the block is a viable head, so EMPTY is open as well
    have hF' : AC.domain sp A Φ Φ.tree ⟨X.root, .full⟩ := by
      rcases hdom with ⟨h | h, -⟩
      · simpa using h.1
      · exact h.2.2.2
    have hE : AC.domain sp A Φ Φ.tree ⟨X.root, .empty⟩ := by
      obtain ⟨Y, hY, hYr, hY'⟩ := hF'
      refine ⟨Y, hY, hYr, Or.inr ⟨(fun h => by cases h), Or.inl ?_⟩⟩
      rcases hY' with h | ⟨-, h | ⟨C, hC, -, hlt, -⟩⟩
      · cases h
      · exact h
      · have hYX : Y = X := hRoot hY.1 hX hYr
        have := hT C (hsub hC.1)
        rw [hYX] at hlt
        omega
    have hzero : (A.headView Φ X.slot ⊤).score (Extends Φ ⟨X.root, .full⟩) true = 0 := by
      unfold Declaration.score
      refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun k hk => ?_)
      replace hk := ((@Finset.mem_filter _ _ (_) _ _).1 hk).2
      dsimp only at hk
      split at hk
      · rename_i hlt
        refine absurd hlt (not_lt.2 (Finset.card_le_one.2 fun v hv w hw => ?_))
        obtain ⟨hv, hvk⟩ := Finset.mem_filter.1 hv
        obtain ⟨hw, hwk⟩ := Finset.mem_filter.1 hw
        exact hone v hv w hw (hvk.trans hwk.symm)
      · obtain ⟨v, hv, -, he⟩ := hk
        rw [hvote v (Finset.mem_filter.1 hv).1] at he
        exact hnot (Or.inl rfl) he
    have hmaj : ¬ directMajority X (AC.splitCount sp A Φ (sp.slot t) true X) := by
      unfold directMajority AC.splitCount PtcCount.score ptcCount
      dsimp only
      rw [ite_eq_left rfl]
      refine not_lt.2 (le_of_eq_of_le ?_ (Nat.zero_le _))
      rw [Nat.mul_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      refine Or.inr fun k _ hk => ?_
      unfold ptcSeat at hk
      dsimp only at hk
      rw [ite_eq_left rfl] at hk
      split at hk
      · cases hk
      have hk := Option.some.inj hk
      rw [Bool.and_eq_true] at hk
      obtain ⟨⟨a, u⟩, he, hy⟩ := List.any_eq_true.1 hk.1
      have hy : a.target = _ := eq_of_beq hy
      exact hno a u (List.mem_filter.1 he).1 (by rw [hy]) (by rw [hy])
    unfold chooseStatus at hc
    dsimp only at hc
    rw [ite_eq_right (by omega), ite_eq_left hs] at hc
    rcases choice hc with h1 | h1 | ⟨-, h1⟩
    · exact h1 ⟨Or.inl ⟨by simpa using hE, Or.inl (Or.inl rfl)⟩, Or.inl rfl⟩
    · rw [ite_eq_right (by simp), hV, hzero] at h1
      exact absurd h1 (Nat.not_lt_zero _)
    · exact hmaj h1

end Consensus.EpbsGoldilocks.LostPayload
end
