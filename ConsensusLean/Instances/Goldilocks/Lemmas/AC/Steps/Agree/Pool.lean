module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.AC.Family.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote

public section

/-! # Goldilocks AC: where the votes of an honest node's pools come from

Between restarts an honest node's pools only grow, and a vote's stamp is written once, when the
node admits it (`SendOrAdmit`), with the time of the admission, of a slot at most the slot of that
time. A vote that a restart put in the pools is a vote of a block of the restart's frame. A1.1
reads this to forward a voter's early votes to the proposer under `Sync`. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams}
  {ini : Fin sp.n → ACState sp.n}

/-! ## The pools across one AC function -/

/-- From `A` to `A'` at `t`, the pools grow, a held vote keeps its stamp, and a new vote is
stamped `t` and is of a slot at most `slot(t)`. -/
private def Grow (t : Time) (A A' : ACState sp.n) : Prop :=
  (∀ σ, A.pool σ ⊆ A'.pool σ) ∧ ∀ x : Vote sp.n,
    (x ∈ A.pool x.slot → A'.voteStamp x = A.voteStamp x) ∧
    (x ∈ A'.pool x.slot → x ∉ A.pool x.slot → A'.voteStamp x = ETime.of t ∧ x.slot ≤ sp.slot t)

private theorem Grow.refl (t : Time) (A : ACState sp.n) : Grow t A A :=
  ⟨fun _ => List.Subset.refl _, fun _ => ⟨fun _ => rfl, fun h h' => absurd h h'⟩⟩

private theorem Grow.trans {t : Time} {A₁ A₂ A₃ : ACState sp.n} (h₁ : Grow t A₁ A₂)
    (h₂ : Grow t A₂ A₃) : Grow t A₁ A₃ := by
  refine ⟨fun σ _ h => h₂.1 σ (h₁.1 σ h), fun x => ⟨fun hx => ?_, fun hx hx' => ?_⟩⟩
  · rw [(h₂.2 x).1 (h₁.1 _ hx), (h₁.2 x).1 hx]
  · by_cases h : x ∈ A₂.pool x.slot
    · rw [(h₂.2 x).1 h]
      exact (h₁.2 x).2 h hx'
    · exact (h₂.2 x).2 hx h

private theorem grow_admitVote (A : ACState sp.n) (t : Time) (v : Vote sp.n) :
    Grow t A (admitVote sp A t v) := by
  refine ⟨fun σ x hx => (grows_admitVote A t v).mem hx, fun x => ?_⟩
  unfold admitVote
  split_ifs with h₁ h₂
  · exact (Grow.refl t A).2 x
  · exact (Grow.refl t A).2 x
  · rw [pool_append, stamp_append _ _ _ (fun hv => h₁ (Or.inr (Or.inr hv)))]
    by_cases hxv : x = v
    · subst hxv
      exact ⟨fun hx => absurd (Or.inr (Or.inr hx)) h₁,
        fun _ _ => ⟨Function.update_self .., Nat.le_of_not_lt fun h => h₁ (Or.inr (Or.inl h))⟩⟩
    · refine ⟨fun _ => Function.update_of_ne hxv _ _, fun hx hx' => absurd ?_ hx'⟩
      rw [Function.update_apply] at hx
      split_ifs at hx with hσ
      · simpa [hxv, hσ] using hx
      · exact hx

/-- Growing from `A` is kept by every AC function that runs at `t`, except the restart. -/
private theorem grow_closed (t : Time) (A : ACState sp.n) : VoteClosed t (Grow t A) :=
  ⟨fun B v h => h.trans (grow_admitVote B t v),
    fun B C he h => by simpa only [Grow, ACState.pool, ACState.voteStamp, he] using h⟩

private theorem grow_optimistic (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    Grow t A (optimisticConfirmation sp A Φ t) :=
  (grow_closed t A).congr A _ (by rw [optimisticConfirmation_state]) (Grow.refl t A)

private theorem grow_tryVote (x : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    Grow t A (tryVote sp x A Φ t).1 := by
  have hp (L) : Grow t A (votePoint sp L A (sp.slot t)) :=
    (grow_closed t A).congr A _ (votePoint_entries _ _ _) (Grow.refl t A)
  exact tryVote_ind (P := fun r => Grow t A r.1) (Grow.refl t A) (fun L _ _ _ => hp L)
    fun L _ _ _ => ((hp L).trans (grow_admitVote _ _ _)).trans (grow_optimistic _ _ _)

/-- A single non-restart call preserves every stored vote, without reachability or a
coherent-universe premise. -/
theorem step_pool_subset (self : Fin sp.n) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) (c : (goldilocksAC sp FGP).Call)
    (hc : c ≠ .restart) (σ : Nat) :
    A.pool σ ⊆ ((goldilocksAC sp FGP).step self A Φ t c).1.pool σ := by
  exact ((grow_closed t A).step self Φ hc (Grow.refl t A)).1 σ

/-! ## Over an AC trace -/

variable {H : Set (Fin sp.n)} {U : Set (Blk sp.n FGP)}
  {tr : GTrace sp FGP} {ini : Fin sp.n → ACState sp.n}

theorem state_succ_of_call {y : Fin sp.n} {k : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    (hc : tr.CallAt y k ℓ) : tr.state y (k + 1) = tr.post k := by
  rw [Trace.state]
  split_ifs with h
  · rfl
  · exact absurd ⟨hc.1, by simp [hc.2]⟩ h

private theorem state_succ_of_not {y : Fin sp.n} {k : Nat}
    (hn : ¬ (tr.node k = y ∧ tr.label k ≠ none)) : tr.state y (k + 1) = tr.state y k := by
  rw [Trace.state]
  split_ifs
  rfl

/-- A call of an honest node runs the AC on the node's state before the cut. -/
private theorem exec_of_call
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {k : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt y k ℓ) :
    (goldilocksAC sp FGP).step y (tr.state y k) ℓ.frame (tr.time k) ℓ.call =
      (tr.post k, ℓ.emits) := by
  obtain ⟨rfl, hℓ⟩ := hc
  exact hr.exec k ℓ hℓ hy

/-- A call other than a restart grows the pools. -/
private theorem grow_call
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {k : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt y k ℓ)
    (hnr : ℓ.call ≠ .restart) : Grow (tr.time k) (tr.state y k) (tr.post k) := by
  have h := (grow_closed (tr.time k) (tr.state y k)).step y ℓ.frame hnr (Grow.refl _ _)
  rwa [exec_of_call hr hy hc] at h

/-- From a state at which an honest node runs the optimistic check to the state its call leaves,
the pools grow. -/
private theorem grow_optimisticPoint
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n} (hy : y ∈ H) {k : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {A : ACState sp.n} (hp : OptimisticPoint tr y k ℓ A) :
    Grow (tr.time k) A (tr.post k) := by
  have ho := grow_optimistic A ℓ.frame (tr.time k)
  have hv := ho.trans (grow_tryVote y _ ℓ.frame (tr.time k))
  obtain ⟨hc, ⟨m, hm, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨e, he, rfl⟩⟩ := hp
  · have he := exec_of_call hr hy hc
    rw [hm] at he
    rwa [show tryVote sp y _ _ _ = _ from he] at hv
  · have he := exec_of_call hr hy hc
    rw [hB] at he
    rwa [show tryVote sp y _ _ _ = _ from he] at hv
  · rwa [post_of_castAt hr hy ⟨hc, he⟩]

/-- **Where a held vote comes from.** A vote that an honest node holds before cut `c` (in the pool
of its slot) was sent or admitted by it at an earlier cut, at a time of slot at least the vote's,
which is its stamp (a restart empties the pools and its replay admits nothing). From starts up to
the vote permission. -/
theorem pool_origin_sent
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) (c : Nat) (x : Vote sp.n) (hx : x ∈ (tr.state y c).pool x.slot) :
    ∃ k < c, tr.SendOrAdmit y k x ∧ (tr.state y c).voteStamp x = ETime.of (tr.time k) ∧
      x.slot ≤ sp.slot (tr.time k) := by
  induction c with
  | zero =>
    change x ∈ (tr.init y).pool x.slot at hx
    rw [hr.init y hy, (hini y).pool] at hx
    simp at hx
  | succ c ih =>
    by_cases hn : tr.node c = y ∧ tr.label c ≠ none
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hn.2
      have hc : tr.CallAt y c ℓ := ⟨hn.1, hℓ⟩
      rw [state_succ_of_call hc] at hx ⊢
      by_cases hrs : ℓ.call = .restart
      · have he := exec_of_call hr hy hc
        rw [hrs] at he
        rw [show tr.post c = _ from (congrArg Prod.fst he).symm] at hx
        exact (List.not_mem_nil hx).elim
      · have hg := grow_call hr hy hc hrs
        by_cases hx' : x ∈ (tr.state y c).pool x.slot
        · rw [(hg.2 x).1 hx']
          obtain ⟨k, hk, h⟩ := ih hx'
          exact ⟨k, hk.trans (Nat.lt_succ_self c), h⟩
        · obtain ⟨hs, hsl⟩ := (hg.2 x).2 hx hx'
          exact ⟨c, Nat.lt_succ_self c, ⟨ℓ, hc, Or.inr ⟨hrs, hx', hx⟩⟩, hs, hsl⟩
    · rw [state_succ_of_not hn] at hx ⊢
      obtain ⟨k, hk, h⟩ := ih hx
      exact ⟨k, hk.trans (Nat.lt_succ_self c), h⟩

open FamilyFacts (PoolEvidenceBefore)

/-- Retained service carries actual pool evidence, not merely a network receipt.
Both witnesses of an equivocation retain the requested slot and validator. -/
theorem poolEvidenceBefore_iff (A : ACState sp.n) (v : Vote sp.n) (T : Time) :
    PoolEvidenceBefore A v T ↔ HeldBefore A v T ∨ ∃ a b : Vote sp.n, a ≠ b ∧
      a.val = v.val ∧ b.val = v.val ∧ a.slot = v.slot ∧ b.slot = v.slot ∧
      HeldBefore A a T ∧ HeldBefore A b T := by rfl

/-- Message service may reuse earlier admission, but must certify actual timestamped
pool evidence and exclude any intervening restart through the observation cut. -/
def RetainedBefore (tr : GTrace sp FGP) (y : Fin sp.n) (j : Nat)
    (v : Vote sp.n) (T : Time) : Prop :=
  ∃ q ≤ j, PoolEvidenceBefore (tr.state y q) v T ∧
    ∀ r, q ≤ r → r < j → ¬ tr.RestartAt y r

/-- Exact retained-service witnesses, including the restart-free interval. -/
theorem retainedBefore_iff (y : Fin sp.n) (j : Nat) (v : Vote sp.n) (T : Time) :
    RetainedBefore tr y j v T ↔ ∃ q ≤ j, PoolEvidenceBefore (tr.state y q) v T ∧
      ∀ r, q ≤ r → r < j → ¬ tr.RestartAt y r := by rfl

/-- Fresh processing keeps the original lower bound. Retention instead carries stamped
pool evidence; neither a raw receipt nor an unstamped membership satisfies that branch. -/
def MessageServedBefore (tr : GTrace sp FGP) (y : Fin sp.n) (j : Nat)
    (τ : Time) (v : Vote sp.n) : Prop :=
  (∃ k ≤ j, τ ≤ tr.time k ∧ tr.ProcessAt y k v ∧ tr.time k < tr.deadline y k τ) ∨
    RetainedBefore tr y j v (tr.deadline y j τ)

/-- The two independent service routes. -/
theorem messageServedBefore_iff (y : Fin sp.n) (j : Nat) (τ : Time) (v : Vote sp.n) :
    MessageServedBefore tr y j τ v ↔
      (∃ k ≤ j, τ ≤ tr.time k ∧ tr.ProcessAt y k v ∧ tr.time k < tr.deadline y k τ) ∨
        RetainedBefore tr y j v (tr.deadline y j τ) := by rfl

/-- Earlier admission is a valid service route: no new processing after the source time
is required when the evidence and its original stamp survive to the observation. -/
theorem messageServedBefore_of_retained (y : Fin sp.n) {q j : Nat} (hqj : q ≤ j)
    {τ : Time} {v : Vote sp.n} (hv : HeldBefore (tr.state y q) v (tr.deadline y j τ))
    (hnr : ∀ r, q ≤ r → r < j → ¬ tr.RestartAt y r) :
    MessageServedBefore tr y j τ v := by
  apply (messageServedBefore_iff _ _ _ _).mpr
  exact Or.inr ((retainedBefore_iff _ _ _ _).mpr
    ⟨q, hqj, (poolEvidenceBefore_iff _ _ _).mpr (Or.inl hv), hnr⟩)

/-- **An honest node holds a vote it processed.** When an honest node processes a vote (receives it,
or emits it) at a time of the vote's slot or the next, the node holds it after that cut, or two
other votes of its validator. -/
theorem held_of_processAt
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {k : Nat} {v : Vote sp.n} (hp : tr.ProcessAt y k v)
    (h₁ : (sp.slot (tr.time k) : Int) - 1 ≤ v.slot) (h₂ : v.slot ≤ sp.slot (tr.time k)) :
    v ∈ (tr.state y (k + 1)).pool v.slot ∨
      v.val ∈ equivocators {w | w ∈ (tr.state y (k + 1)).pool v.slot} := by
  have held {ℓ : ACLabel (goldilocksAC sp FGP)} {A : ACState sp.n}
      (hp : OptimisticPoint tr y k ℓ (admitVote sp A (tr.time k) v)) :=
    backed_mono (Q := {w | w ∈ (tr.state y (k + 1)).pool v.slot}) (fun _ hw => by
      rw [Set.mem_ofPred_eq, state_succ_of_call hp.1]
      exact (grow_optimisticPoint hr hy hp).1 _ hw) (admitVote_held A _ _ h₁ h₂)
  obtain ⟨ℓ, hc, hm | ⟨e, he, rfl⟩⟩ := hp
  · exact held ⟨hc, Or.inl ⟨v, hm, rfl⟩⟩
  · exact held ⟨hc, Or.inr (Or.inr ⟨e, he, rfl⟩)⟩

/-- The pools at a state where an honest node runs the optimistic check are kept by the call. -/
theorem optimisticPoint_pool_post
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {k : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {A : ACState sp.n} (hp : OptimisticPoint tr y k ℓ A) (σ : Nat) :
    A.pool σ ⊆ (tr.state y (k + 1)).pool σ := by
  rw [state_succ_of_call hp.1]
  exact (grow_optimisticPoint hr hy hp).1 σ

end Consensus.Goldilocks.AC

end
