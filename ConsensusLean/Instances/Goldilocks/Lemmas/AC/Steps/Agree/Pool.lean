module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Deadline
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

/-- `pool_origin`: `pool_origin_sent` with the (empty) restart case. -/
theorem pool_origin
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) (c : Nat) (x : Vote sp.n) (hx : x ∈ (tr.state y c).pool x.slot) :
    (∃ k < c, tr.SendOrAdmit y k x ∧ (tr.state y c).voteStamp x = ETime.of (tr.time k) ∧
      x.slot ≤ sp.slot (tr.time k)) ∨
    ∃ k < c, ∃ ℓ, tr.CallAt y k ℓ ∧ ℓ.call = .restart ∧
      (tr.state y c).voteStamp x = ETime.of (tr.time k) ∧
        ∃ B ∈ ℓ.frame.tree, x ∈ declaredHeadVotes B :=
  Or.inl (pool_origin_sent hr hini hy c x hx)

/-- Between restarts, an honest node's pools only grow, and a held vote keeps its stamp. -/
private theorem kept_between
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {a b : Nat} (hab : a ≤ b) (hnr : ∀ k, a ≤ k → k < b → ¬ tr.RestartAt y k) :
    (∀ σ, (tr.state y a).pool σ ⊆ (tr.state y b).pool σ) ∧ ∀ v ∈ (tr.state y a).pool v.slot,
      (tr.state y b).voteStamp v = (tr.state y a).voteStamp v := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨fun _ => List.Subset.refl _, fun _ _ => rfl⟩
  | succ b hab ih =>
    replace ih := ih fun k hk hkb => hnr k hk (hkb.trans (Nat.lt_succ_self b))
    by_cases hn : tr.node b = y ∧ tr.label b ≠ none
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hn.2
      have hc : tr.CallAt y b ℓ := ⟨hn.1, hℓ⟩
      have hg := grow_call hr hy hc fun h => hnr b hab (Nat.lt_succ_self b) ⟨ℓ, hc, h⟩
      rw [state_succ_of_call hc]
      exact ⟨fun σ => List.Subset.trans (ih.1 σ) (hg.1 σ),
        fun v hv => ((hg.2 v).1 (ih.1 _ hv)).trans (ih.2 v hv)⟩
    · rwa [state_succ_of_not hn]

/-- Between restarts, an honest node's pools only grow. -/
theorem pool_mono
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {a b : Nat} (hab : a ≤ b) (hnr : ∀ k, a ≤ k → k < b → ¬ tr.RestartAt y k)
    (σ : Nat) : (tr.state y a).pool σ ⊆ (tr.state y b).pool σ :=
  (kept_between hr hy hab hnr).1 σ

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

/-- Finite AC service allows retained vote evidence but still requires actual acceptance
relay. The source window and recipient cutoff remain independent. -/
structure ServiceWindowBefore (H : Set (Fin sp.n)) (U : Set (Blk sp.n FGP))
    (a b : Time) (tr : GTrace sp FGP) : Prop where
  message : ∀ x ∈ H, ∀ i v, tr.SendOrAdmit x i v → a ≤ tr.time i →
    ∀ y ∈ H, ∀ j ℓ, tr.CallAt y j ℓ → tr.deadline y j (tr.time i) ≤ b →
      tr.deadline y j (tr.time i) ≤ tr.time j → MessageServedBefore tr y j (tr.time i) v
  relay : ∀ x ∈ H, ∀ i B, tr.AcceptAt x i B → a ≤ tr.time i →
    ∀ y ∈ H, ∀ j ℓ, tr.CallAt y j ℓ → tr.deadline y j (tr.time i) ≤ b →
      tr.deadline y j (tr.time i) ≤ tr.time j → Anc U ℓ.frame.F B →
      ∃ k ≤ j, tr.AcceptAt y k B ∧ tr.time k < tr.deadline y k (tr.time i)

/-- The Sleepy service window starts at time zero. -/
abbrev ServiceBefore (H : Set (Fin sp.n)) (U : Set (Blk sp.n FGP))
    (b : Time) (tr : GTrace sp FGP) : Prop := ServiceWindowBefore H U 0 b tr

/-- Existing fresh-processing service remains a sufficient input. -/
theorem serviceWindowBefore_of_sync {a b : Time} (h : SyncACWindowBefore H U a b tr) :
    ServiceWindowBefore H U a b tr := by
  refine ⟨?_, h.relay⟩
  intro x hx i v hi hai y hy j ℓ hj hdb hdj
  exact (messageServedBefore_iff _ _ _ _).mpr
    (Or.inl (h.message x hx i v hi hai y hy j ℓ hj hdb hdj))

/-- A held vote keeps its admission stamp between restarts. -/
theorem heldBefore_mono
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {a b : Nat} (hab : a ≤ b)
    (hnr : ∀ k, a ≤ k → k < b → ¬ tr.RestartAt y k) {v : Vote sp.n} {T : Time}
    (hv : HeldBefore (tr.state y a) v T) : HeldBefore (tr.state y b) v T :=
  have h := kept_between hr hy hab hnr
  ⟨h.1 _ hv.1, (h.2 v hv.1).trans_lt hv.2⟩

/-- Pool evidence passes to a state and a time at which the held votes of the first are held. -/
private theorem poolEvidenceBefore_map {A A' : ACState sp.n} {v : Vote sp.n} {T T' : Time}
    (h : PoolEvidenceBefore A v T) (hA : ∀ u, HeldBefore A u T → HeldBefore A' u T') :
    PoolEvidenceBefore A' v T' :=
  h.imp (hA v) fun ⟨a, b, hab, hav, hbv, has, hbs, ha, hb⟩ =>
    ⟨a, b, hab, hav, hbv, has, hbs, hA a ha, hA b hb⟩

/-- An explicit deadline-to-freeze bound transports both witness timestamps. -/
theorem PoolEvidenceBefore.weaken {A : ACState sp.n} {v : Vote sp.n} {T F : Time}
    (h : PoolEvidenceBefore A v T) (hTF : T ≤ F) : PoolEvidenceBefore A v F :=
  poolEvidenceBefore_map h fun _ hu =>
    ⟨hu.1, hu.2.trans_le (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hTF))⟩

/-- The observation really holds the retained vote or both equivocation witnesses: they survive
the restart-free interval with their original stamps. -/
theorem RetainedBefore.evidence (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat} {v : Vote sp.n} {T : Time}
    (hv : RetainedBefore tr y j v T) : PoolEvidenceBefore (tr.state y j) v T := by
  obtain ⟨q, hq, hp, hnr⟩ := (retainedBefore_iff _ _ _ _).mp hv
  exact poolEvidenceBefore_map hp fun _ => heldBefore_mono hr hy hq hnr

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

/-- With every restart up to cut `c` at or before `τ`, the deadline of `τ` is `τ + Δ`. -/
private theorem deadline_eq {y : Fin sp.n} {c : Nat} {τ : Time}
    (h : ∀ k ≤ c, tr.RestartAt y k → tr.time k ≤ τ) : tr.deadline y c τ = τ + sp.Δ := by
  unfold ACTrace.deadline
  rcases hw : tr.lastWake y c with _ | w
  · rfl
  · obtain ⟨k, hk, hrk, rfl⟩ := ACTrace.lastWake_eq_coe hw
    simp [Option.elim, max_eq_left (h k hk hrk)]

/-- Both processing and retained evidence establish the writer's pool comparison. The retained route
needs no artificial lower bound on the original admission time. -/
theorem held_of_deadline_service
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {X : Fin sp.n}
    {k : Nat} {v : Vote sp.n} (hX : X ∈ H) {i : Nat}
    (hrs : ∀ k' ≤ i, tr.RestartAt X k' → tr.time k' ≤ tr.time k)
    (hdl : tr.time k + sp.Δ ≤ tr.time i)
    (hslot : ∀ t, tr.time k ≤ t → t < tr.time k + sp.Δ →
      (sp.slot t : Int) - 1 ≤ v.slot ∧ v.slot ≤ sp.slot t)
    (hp : MessageServedBefore tr X i (tr.time k) v) :
    v ∈ (tr.state X i).pool v.slot ∨
      v.val ∈ equivocators {w | w ∈ (tr.state X i).pool v.slot} := by
  rcases (messageServedBefore_iff _ _ _ _).mp hp with ⟨k', hk'i, hkk', hproc, hk'dl⟩ | hp
  · rw [deadline_eq fun k'' hk'' hr' => hrs k'' (hk''.trans hk'i) hr'] at hk'dl
    have hk'lt : k' < i := lt_of_le_of_ne hk'i (by rintro rfl; exact hdl.not_gt hk'dl)
    obtain ⟨h₁, h₂⟩ := hslot _ hkk' hk'dl
    -- the receiver does not restart after processing: it would restart after the source time
    have hmono := pool_mono hr hX (Nat.succ_le_of_lt hk'lt) (fun r hr' hri hrr => by
      obtain ⟨ℓr, hcr, hcall⟩ := id hrr
      obtain ⟨u, -, hu, -, hprev⟩ := hr.sleep_of_restart X hX r ℓr hcr hcall
      obtain ⟨ℓ', hc', -⟩ := hproc
      exact ((hprev k' hr' ℓ' hc').trans hu).not_ge ((hrs r hri.le hrr).trans hkk')) v.slot
    exact backed_mono (Q := {w | w ∈ (tr.state X i).pool v.slot}) (fun _ hw => hmono hw)
      (held_of_processAt hr hX hproc h₁ h₂)
  · exact ((poolEvidenceBefore_iff _ _ _).mp (hp.evidence hr hX)).imp And.left
      fun ⟨a, b, hab, hav, hbv, has, hbs, ha, hb⟩ => ⟨a, has ▸ ha.1, b, hbs ▸ hb.1, hab, hav, hbv⟩

/-- **Forwarding under `Sync`.** A vote that an honest `y` sends or admits at a cut `k` inside
the window of `Sync` is held, at a later call of an honest `X` at least `Δ` after it, by `X`, or
`X` holds two other votes of its validator; when every restart of `X` up to that call is at or
before the time of `k`, and the vote's slot is the slot, or the previous one, of every time in
`[t_k, t_k + Δ)`. -/
theorem sync_forward
    {ini} (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {a b : Time}
    (hsync : SyncAC (goldilocksAC sp FGP) H U a b tr) {y X : Fin sp.n} (hy : y ∈ H)
    {k : Nat} {v : Vote sp.n} (hsend : tr.SendOrAdmit y k v) (ha : a ≤ tr.time k)
    (hb : tr.time k ≤ b) (hX : X ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    (hc : tr.CallAt X i ℓ) (hrs : ∀ k' ≤ i, tr.RestartAt X k' → tr.time k' ≤ tr.time k)
    (hdl : tr.time k + sp.Δ ≤ tr.time i)
    (hslot : ∀ t, tr.time k ≤ t → t < tr.time k + sp.Δ →
      (sp.slot t : Int) - 1 ≤ v.slot ∧ v.slot ≤ sp.slot t) :
    v ∈ (tr.state X i).pool v.slot ∨
      v.val ∈ equivocators {w | w ∈ (tr.state X i).pool v.slot} := by
  exact held_of_deadline_service hr hX hrs hdl hslot ((messageServedBefore_iff _ _ _ _).mpr
    (Or.inl (hsync.1 y hy k v hsend ha hb X hX i ℓ hc (by rwa [deadline_eq hrs]))))

/-- Forwarding under finite service uses only the source's recipient deadline, not a
whole-run synchrony premise. The source plus `Δ` must lie inside the horizon. -/
theorem sync_window_before_forward
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {a b : Time} (hsync : ServiceWindowBefore H U a b tr) {y X : Fin sp.n} (hy : y ∈ H)
    {k : Nat} {v : Vote sp.n} (hsend : tr.SendOrAdmit y k v)
    (ha : a ≤ tr.time k)
    (hb : tr.time k + sp.Δ ≤ b) (hX : X ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt X i ℓ)
    (hrs : ∀ k' ≤ i, tr.RestartAt X k' → tr.time k' ≤ tr.time k)
    (hdl : tr.time k + sp.Δ ≤ tr.time i)
    (hslot : ∀ t, tr.time k ≤ t → t < tr.time k + sp.Δ →
      (sp.slot t : Int) - 1 ≤ v.slot ∧ v.slot ≤ sp.slot t) :
    v ∈ (tr.state X i).pool v.slot ∨
      v.val ∈ equivocators {w | w ∈ (tr.state X i).pool v.slot} := by
  exact held_of_deadline_service hr hX hrs hdl hslot (hsync.message y hy k v hsend ha X hX i ℓ hc
    (by rwa [deadline_eq hrs]) (by rwa [deadline_eq hrs]))

/-- The state a cast leaves holds the votes of the vote's read point, with their stamps. -/
theorem readPoint_pool
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y j ℓ e) {x : Vote sp.n} {σ : Nat} (hx : x ∈ e.readPoint.pool σ) :
    x ∈ (tr.state y (j + 1)).pool σ ∧
      (x.slot = σ → (tr.state y (j + 1)).voteStamp x = e.readPoint.voteStamp x) := by
  rw [state_succ_of_call hc.1]
  have hg := (grow_admitVote e.readPoint (tr.time j) e.msg).trans
    (grow_optimisticPoint hr hy ⟨hc.1, Or.inr (Or.inr ⟨e, hc.2, rfl⟩)⟩)
  exact ⟨hg.1 _ hx, fun h => (hg.2 x).1 (h ▸ hx)⟩

/-- A cast leaves the restart time of its read point. -/
theorem restartTime_of_castAt
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y j ℓ e) : (tr.post j).restartTime = e.readPoint.restartTime := by
  rw [post_of_castAt hr hy hc, (optimistic_keeps _ _ _).2, (admitVote_keeps _ _ _).2]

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
