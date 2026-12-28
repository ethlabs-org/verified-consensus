module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Defs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposerWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotWalk

public section

/-! # A voter of the next slot chooses FULL

The status step at a block `B` of the previous slot. The HEAD votes of the slot of `B` do not decide
it: a resolved one supports neither FULL nor EMPTY of `B`, and a signer of two votes counts for both
(`score_tie`). So the payload votes decide. If the honest YES votes are more than half of the seats
that have a payload vote in the pool, FULL has the majority, whatever the binding of the next
proposal that the voter knows (`yes_majority`). So the step chooses FULL whenever FULL is in the
walk's domain (`chooses_full`), and the walk of the voter goes on above it
(`headWalk_above_choice`). -/

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams)

variable {n : Nat} {Φ : Frame n}

/-- **A walk started at a PENDING beacon node is at or below the status its split selects.** -/
private theorem headWalk_pending_status (s : Nat) (V : Declaration n Node)
    (P : Beacon n → PtcCount n) (dom : Node → Prop) (held : Envelope n → Prop) (fuel : Nat)
    {B : Beacon n} (hB : B ∈ Φ.tree) :
    Extends Φ ⟨B.root, chooseStatus Φ s B V (P B) dom held id⟩
      (headWalk Φ s V P dom held id fuel B .pending) := by
  simpa only [ite_true] using headWalk_extends_status s V P dom held fuel B .pending hB

/-- A split node is reached from its own beacon only from PENDING or from itself. -/
private theorem status_of_extends_same (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {b : Beacon n} (hb : b ∈ Φ.tree)
    {i st : Status} (h : Extends Φ ⟨b.root, i⟩ ⟨b.root, st⟩) : i = .pending ∨ i = st := by
  by_cases hi : i = .pending
  · exact Or.inl hi
  by_cases hs : st = .pending
  · subst hs
    have := extends_antisymm hTree hRoot h (split_extends hb .pending i (fun h => (h rfl).elim))
    simp only [Node.mk.injEq] at this
    exact (hi this.2).elim
  · exact Or.inr (split_exclusive hRoot hb hi h .refl hs)

/-- **The honest YES votes give FULL the majority, for either rule for late votes.** Each seat of
`Y` has its YES in the pool before the cut and nothing else for the slot; every seat with a vote for
the slot is in `K`, and `Y` is more than half of `K`. -/
theorem yes_majority {pool : PtcPool n} {B : Beacon n} {cut : Time} {fullBound : Bool}
    {Y K : Finset (Fin n)} (hK : K.card < 2 * Y.card)
    (hY : ∀ k ∈ Y, ∃ u < cut, (yesBallot B k, u) ∈ pool)
    (hone : ∀ k ∈ Y, ∀ e ∈ pool, e.1.slot = B.slot → e.1.signer = k → e.1 = yesBallot B k)
    (hpool : ∀ e ∈ pool, e.1.slot = B.slot → e.1.signer ∈ K) :
    directMajority B (ptcCount pool B.slot ⟨B.root, B.acPayload.bid.digest, true⟩ cut false
      fullBound) := by
  classical
  have hyes : ∀ k ∈ Y, ptcSeat pool B.slot ⟨B.root, B.acPayload.bid.digest, true⟩ k cut false
      fullBound = some true := by
    intro k hk
    obtain ⟨u, hu, hm⟩ := hY k hk
    have hown : (yesBallot B k, u) ∈ pool.filter fun e => e.1.slot == B.slot && e.1.signer == k :=
      List.mem_filter.2 ⟨hm, by simp⟩
    have hall : ∀ e ∈ pool.filter (fun e => e.1.slot == B.slot && e.1.signer == k),
        e.1 = yesBallot B k := fun e he => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 he
      rw [Bool.and_eq_true] at h2
      exact hone k hk e h1 (eq_of_beq h2.1) (eq_of_beq h2.2)
    unfold ptcSeat
    generalize pool.filter (fun e => e.1.slot == B.slot && e.1.signer == k) = own at hown hall
    have h1 : (own.any fun e => e.1.target == ⟨B.root, B.acPayload.bid.digest, true⟩) = true :=
      List.any_eq_true.2 ⟨_, hown, by simp⟩
    have h2 : (own.any fun e => e.1.target != ⟨B.root, B.acPayload.bid.digest, true⟩) = false :=
      List.any_eq_false.2 fun e he => by simp [hall e he, yesBallot]
    have h3 : ¬ (own.map Prod.fst).eraseDups.length > 1 := by
      cases own with
      | nil => cases hown
      | cons e own =>
        rw [List.map_cons, List.eraseDups_cons, List.filter_eq_nil_iff.2 fun x hx => ?_]
        · simp
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx
        simp [hall e' (List.mem_cons_of_mem _ he'), hall e List.mem_cons_self]
    have h4 : own.any (·.2 < cut) = true := List.any_eq_true.2 ⟨_, hown, decide_eq_true hu⟩
    simp only [h1, h2, h3, h4]
    cases fullBound <;> simp
  unfold directMajority ptcCount PtcCount.score
  dsimp only
  rw [ite_eq_left rfl]
  refine (Finset.card_le_card (t := K) fun k hk => ?_).trans_lt (hK.trans_le
    (Nat.mul_le_mul_left 2 (Finset.card_le_card fun k hk =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hyes k hk⟩)))
  have hk := (Finset.mem_filter.1 hk).2
  obtain ⟨e, he⟩ : ∃ e, e ∈ pool.filter fun e => e.1.slot == B.slot && e.1.signer == k := by
    refine List.exists_mem_of_ne_nil _ fun h0 => ?_
    unfold ptcSeat at hk
    rw [h0] at hk
    cases fullBound <;> simp at hk
  obtain ⟨h1, h2⟩ := List.mem_filter.1 he
  rw [Bool.and_eq_true] at h2
  exact eq_of_beq h2.2 ▸ hpool e h1 (eq_of_beq h2.1)

/-- **A tie.** Votes that support neither side of a split count for both sides or for none. -/
theorem score_tie {V : Declaration n Node} {B : Beacon n}
    (h : ∀ v ∈ V.support, ¬ Extends Φ ⟨B.root, .full⟩ v.target ∧
      ¬ Extends Φ ⟨B.root, .empty⟩ v.target) :
    V.score (Extends Φ ⟨B.root, .full⟩) true = V.score (Extends Φ ⟨B.root, .empty⟩) true := by
  classical
  unfold Declaration.score
  congr 1
  ext k
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  split
  · exact Iff.rfl
  · exact iff_of_false (fun ⟨v, _, hv, he⟩ => (h v hv).1 he) fun ⟨v, _, hv, he⟩ => (h v hv).2 he

/-- **The status step at a block of the previous slot chooses FULL.** -/
theorem chooses_full {slot : Nat} {B : Beacon n} {V : Declaration n Node}
    {P : PtcCount n} {dom : Node → Prop} {held : Envelope n → Prop} (hs : slot = B.slot + 1)
    (hdom : dom ⟨B.root, .full⟩) (hheld : FullHeld held id B)
    (h : ∀ v ∈ V.support, ¬ Extends Φ ⟨B.root, .full⟩ v.target ∧
      ¬ Extends Φ ⟨B.root, .empty⟩ v.target) (hP : directMajority B P) :
    chooseStatus Φ slot B V P dom held id = .full := by
  classical
  unfold chooseStatus
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left hs, ite_eq_left ⟨hdom, hheld⟩,
    ite_eq_left (Or.inr (Or.inr ⟨(score_tie h).symm, hP⟩))]

/-- A resolved vote of the slot of `B` supports neither side of the split at `B`. -/
theorem no_support_at_split {A : State n} (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {B : Beacon n} (hB : B ∈ Φ.tree) {v : HeadVote n} (hv : v.slot = B.slot)
    (hr : A.headStamp Φ v < ⊤) {st : Status} (hst : st ≠ .pending) :
    ¬ Extends Φ ⟨B.root, st⟩ v.target := by
  classical
  intro h
  unfold State.headStamp at hr
  split at hr
  swap
  · exact absurd hr (lt_irrefl _)
  rename_i hc
  obtain ⟨X, hX, hXr, hXs, hXp⟩ := hc
  obtain ⟨Y, hY, hYr, hlt⟩ := AC.slot_lt_of_extends_refined hRoot h hst hB rfl
  obtain rfl : X = Y := hRoot hX hY (hXr.trans hYr.symm)
  rcases hlt with hlt | ⟨hle, hp⟩
  · omega
  · exact hp (hXp (le_antisymm hXs (hv.trans_le hle)))

/-- One step of the walk stops at its block or goes on to a child. -/
private theorem headWalk_step (s : Nat) (V : Declaration n Node)
    (P : Beacon n → PtcCount n) (dom : Node → Prop) (held : Envelope n → Prop) (k : Nat)
    (B : Beacon n) (i : Status) :
    (∃ st, headWalk Φ s V P dom held id (k + 1) B i = ⟨B.root, st⟩) ∨
    ∃ C ∈ Φ.tree, ∃ st, ChildBinds B C st ∧
      headWalk Φ s V P dom held id (k + 1) B i =
        headWalk Φ s V P dom held id k C .pending := by
  classical
  let status := if i = .pending then chooseStatus Φ s B V (P B) dom held id else i
  let score (C : Beacon n) := V.score (Extends Φ ⟨C.root, .pending⟩) true
  let eligible (C : Beacon n) := C ∈ Φ.tree ∧ dom ⟨C.root, .pending⟩ ∧
    ChildBinds B C status ∧ (B ∉ Φ.viableHeads ∨ C.slot = s ∨ V.participants.card < 2 * score C)
  rw [headWalk]
  change (∃ st, (if h : ∃ C, eligible C ∧ ∀ D, eligible D → score D < score C ∨
      (score D = score C ∧ C.root ≤ D.root) then
        headWalk Φ s V P dom held id k h.choose .pending else ⟨B.root, status⟩) = _) ∨
    ∃ C ∈ Φ.tree, ∃ st, ChildBinds B C st ∧
      (if h : ∃ C, eligible C ∧ ∀ D, eligible D → score D < score C ∨
          (score D = score C ∧ C.root ≤ D.root) then
        headWalk Φ s V P dom held id k h.choose .pending else ⟨B.root, status⟩) = _
  split
  · rename_i h
    have hC := h.choose_spec.1
    exact Or.inr ⟨_, hC.1, _, hC.2.2.1, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

/-- **A walk that starts at or below `B` and ends above it goes on above the status chosen
there.** -/
theorem headWalk_above_choice (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {s : Nat}
    {V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {B : Beacon n} (hB : B ∈ Φ.tree) (fuel : Nat) (B₀ : Beacon n)
    (hB₀ : B₀ ∈ Φ.tree) (init : Status) (hstart : Extends Φ ⟨B₀.root, init⟩ ⟨B.root, .pending⟩)
    (hend : Extends Φ ⟨B.root, .pending⟩ (headWalk Φ s V P dom held id fuel B₀ init)) :
    Extends Φ ⟨B.root, chooseStatus Φ s B V (P B) dom held id⟩
      (headWalk Φ s V P dom held id fuel B₀ init) := by
  classical
  -- a walk that has not reached `B` is not above it
  have hstop {X : Beacon n} (hX : X ∈ Φ.tree) (hne : X ≠ B) {i st : Status}
      (h : Extends Φ ⟨X.root, i⟩ ⟨B.root, .pending⟩) :
      ¬ Extends Φ ⟨B.root, .pending⟩ ⟨X.root, st⟩ := by
    intro h'
    obtain ⟨Y, hY, hYr, h1⟩ := (root_or_slot_lt hRoot h hX rfl).resolve_left fun he =>
      hne (hRoot hX hB he.1.symm)
    obtain ⟨Z, hZ, hZr, h2⟩ := (root_or_slot_lt hRoot h' hB rfl).resolve_left fun he =>
      hne (hRoot hX hB he.1)
    rw [hRoot hY hB hYr] at h1
    rw [hRoot hZ hX hZr] at h2
    omega
  by_cases hBB : B₀ = B
  · subst hBB
    obtain rfl : init = .pending :=
      (status_of_extends_same hTree hRoot hB hstart).elim id id
    exact headWalk_pending_status s V P dom held _ hB
  induction fuel generalizing B₀ init with
  | zero =>
    rw [headWalk] at hend
    exact absurd hend (hstop hB₀ hBB hstart)
  | succ fuel ih =>
    rcases headWalk_step s V P dom held fuel B₀ init with ⟨st, he⟩ | ⟨C, hCt, st, hbind, he⟩
    · rw [he] at hend
      exact absurd hend (hstop hB₀ hBB hstart)
    rw [he] at hend ⊢
    -- the child is at or below `B`
    have hCB : Extends Φ ⟨C.root, .pending⟩ ⟨B.root, .pending⟩ := by
      rcases extends_total hRoot (headWalk_extends s V P dom held fuel C .pending hCt) hend with
        h | h
      · exact h
      rcases h.cases_tail with he | ⟨z, hz, X, hX, hXz, ⟨-, -, h⟩ | ⟨-, C', hC', hCr, hb⟩⟩
      · rw [he]
      · exact absurd rfl h
      · exfalso
        obtain rfl := hRoot hC' hCt hCr
        obtain rfl := hRoot hX hB₀ (Option.some.inj (hb.1.symm.trans hbind.1))
        obtain ⟨zr, zs⟩ := z
        cases hXz
        exact hstop hX hBB hstart hz
    by_cases hCeq : C = B
    · subst hCeq
      exact headWalk_pending_status s V P dom held _ hCt
    · exact ih C hCt _ hCB hend hCeq

end Consensus.EpbsGoldilocks

end
