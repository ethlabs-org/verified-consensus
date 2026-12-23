module
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Checkpoint
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Runs
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The bound of the healthy rows, from the active set and recent checkpoints

The derivation goes event by event. While the bound held so far, finalized chains agree
(`FinalFacts.agree`), so a node with a recent checkpoint is ahead of everything that was finalized
`W` earlier. The tables of a new block on top of it are then still active, or left less than
`W` ago. -/

namespace Consensus.Goldilocks.TableRule
open Model FG

/-- Along an accepted chain every count is at least some earlier count. -/
private theorem forward_counts {M : Mechanism} (hM : M.Forward) (gp : FGParams)
    (c d : List (FGBlock gp.n)) : ∀ s s', M.run gp c = some s → M.run gp (c ++ d) = some s' →
      ∀ k' ∈ M.applied s'.2, ∃ k ∈ M.applied s.2, k ≤ k' := by
  induction d using List.reverseRecOn with
  | nil =>
    intro s s' h h' k' hk
    rw [List.append_nil, h] at h'
    obtain rfl := Option.some.inj h'
    exact ⟨k', hk, le_rfl⟩
  | append_singleton d B ih =>
    intro s s' h h' k' hk
    rw [← List.append_assoc] at h'
    have h2 := h'
    rw [M.run_append] at h2
    obtain ⟨p, hp, -⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨k₁, hk₁, hle₁⟩ := (hM gp (c ++ d) p hp).2 B s' h' k' hk
    obtain ⟨k, hk, hle⟩ := ih s p h hp k₁ hk₁
    exact ⟨k, hk, hle.trans hle₁⟩

/-- **Tables only move forward.** Every table of an accepted chain starts with a table of each of
its accepted prefixes. -/
theorem tables_after_final {M : Mechanism} (hM : M.Forward) {gp : FGParams}
    {c c' : List (FGBlock gp.n)} (hc : c <+: c') (ha : M.run gp c ≠ none) :
    ∀ H' ∈ M.tables gp c', ∃ H ∈ M.tables gp c, H <+: H' := by
  obtain ⟨d, rfl⟩ := hc
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp ha
  intro H' hH'
  unfold Mechanism.tables at hH' ⊢
  rw [hs]
  cases hs' : M.run gp (c ++ d) with
  | none => rw [hs'] at hH'; simp at hH'
  | some s' =>
    rw [hs'] at hH'
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hH'
    obtain ⟨k, hk, hle⟩ := forward_counts hM gp c d s s' hs hs' k' hk'
    refine ⟨_, List.mem_map.mpr ⟨k, hk, rfl⟩, ?_⟩
    have h1 : requests c <+: requests (c ++ d) := by
      unfold requests txs
      rw [List.flatMap_append, List.filter_append]
      exact List.prefix_append _ _
    have h2 : (requests c).take k <+: requests (c ++ d) := (List.take_prefix _ _).trans h1
    refine List.prefix_of_prefix_length_le h2 (List.take_prefix _ _) ?_
    rw [List.length_take, List.length_take]
    have := h1.length_le
    omega

section Run
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {K : Advert} {M : Mechanism} {N : Host F (pubOf E)} {rho : Run F E}

omit [DecidableEq V] in
/-- No table of a chain is superseded by a finalized chain that it extends. -/
theorem not_superseded_of_prefix (hM : M.Forward) {f c : List (FGBlock N.P.n)} (hc : f <+: c)
    (ha : M.run N.P.fg f ≠ none) {H : List Tx} (hH : H ∈ tablesOf M N c) :
    ¬ ∀ H₀ ∈ tablesOf M N f, H <+: H₀ ∧ H ≠ H₀ := by
  intro h
  obtain ⟨H₀, h₀, hp⟩ := tables_after_final hM hc ha H hH
  exact (h H₀ h₀).2 ((h H₀ h₀).1.eq_of_length_le hp.length_le)

/-- The bound at the first acceptances of all events before `i`. -/
def FaultsBefore (K : Advert) (M : Mechanism) (N : Host F (pubOf E)) (rho : Run F E) (i : Nat) :
    Prop :=
  ∀ v j c b, j < i → FirstAccepts N rho v j c b → ∀ H ∈ tablesOf M N c,
    0 < weightIn rho H Finset.univ ∧ (weightIn rho H (rho.faultyAt (rho.cutTime (j + 1))) : ℚ) <
      K.params.β * weightIn rho H Finset.univ

theorem faultsBefore_iff {i : Nat} : FaultsBefore K M N rho i ↔
    ∀ v j c b, j < i → FirstAccepts N rho v j c b → ∀ H ∈ tablesOf M N c,
      0 < weightIn rho H Finset.univ ∧ (weightIn rho H (rho.faultyAt (rho.cutTime (j + 1))) : ℚ) <
        K.params.β * weightIn rho H Finset.univ := Iff.rfl

/-- What the node of a protocol gives, whatever the validator set does. -/
structure FinalFacts (K : Advert) (M : Mechanism) (N : Host F (pubOf E)) (rho : Run F E) :
    Prop where
  /-- The node's transition has accepted its finalized chain. -/
  accepted : ∀ v i, HonestCut rho v i → M.run N.P.fg (finalChain (nodeAt N rho v i)) ≠ none
  /-- A node accepts only blocks on top of its finalized chain (`store_extends_final`). -/
  extends_ : ∀ v i c b, FirstAccepts N rho v i c b → finalChain (nodeAt N rho v i) <+: c
  /-- While the bound held, honest nodes agree on what is final. -/
  agree : ∀ i, FaultsBefore K M N rho i → ∀ u k v l, k ≤ i → l ≤ i → HonestCut rho u k →
    HonestCut rho v l → Consensus.Compatible (finalChain (nodeAt N rho u k))
      (finalChain (nodeAt N rho v l))

/-- **The active set and recent checkpoints give the premise of the healthy rows.** -/
theorem faultsBelow_of_active {W : Time} (hv : rho.ExecutionValid) (hW : 0 < W) (hM : M.Forward)
    (R : FinalFacts K M N rho) (hA : ActiveBelow K M N rho W) (hC : RecentCheckpoint N rho W) :
    FaultsBelow K M N rho := by
  have mono := ((Model.sysOf_laws O F V).trace ⟨E, rho⟩ hv).cutTime_mono
  change ∀ a b, a ≤ b → b ≤ rho.events.length → rho.cutTime a ≤ rho.cutTime b at mono
  have key : ∀ i, FaultsBefore K M N rho i := by
    intro i
    induction i with
    | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ i ih =>
      intro v j c b hj hf H hH
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact ih v j c b hj hf H hH
      refine hA v (j + 1) c hf.1 (Or.inr ⟨j, b, rfl, hf⟩) H hH ?_
      rintro ⟨u, k, hu, hk, -, h⟩
      have hkj : k ≤ j := by
        by_contra hn
        have := mono (j + 1) k (by omega) hu.1
        linarith
      have hvj : HonestCut rho v j := by
        have h1 := hf.1
        exact ⟨by have := h1.1; omega, fun hx => h1.2
          (rho.faultyAt_mono (mono j (j + 1) (Nat.le_succ j) h1.1) hx)⟩
      refine not_superseded_of_prefix hM ?_ (R.accepted u k hu) hH h
      rcases R.agree j ih u k v j hkj le_rfl hu hvj with hp | hp
      · exact hp.trans (R.extends_ v j c b hf)
      · exact (hC v j c b hf u k hu hk hp) ▸ R.extends_ v j c b hf
  exact fun v i c b hf => key (i + 1) v i c b (Nat.lt_succ_self i) hf

/-- **The attack violates the assumption.** A node whose finalized block is still genesis, although
an honest node had finalized something `W` earlier, may not be the first to accept a block. It makes
no difference whether the node was offline or cut off by the network. -/
theorem stale_not_recent {W : Time} {v u : V} {i k : Nat} {c : List (FGBlock N.P.n)}
    {b : FGBlock N.P.n} (hf : FirstAccepts N rho v i c b) (hv : finalChain (nodeAt N rho v i) = [])
    (hu : HonestCut rho u k) (hk : rho.cutTime k ≤ rho.cutTime (i + 1) - W)
    (hne : finalChain (nodeAt N rho u k) ≠ []) : ¬ RecentCheckpoint N rho W := fun h =>
  hne ((h v i c b hf u k hu hk (hv ▸ List.nil_prefix)).symm.trans hv)

end Run

/-- **The claims in users' terms.** On every valid run of a correct protocol, the healthy rows hold
if the active set, with those that left it less than `W` ago, always has less than `β` of faults,
and checkpoints are recent. -/
theorem Correct.with_checkpoints {O : OutputSchema} {F : ProtocolFamily O} {L : Leaders F}
    {K : Advert} {M : Mechanism} {D : K.Idx → Nat → Nat}
    {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub} (H : Correct L K M D N) {V : Type} [Fintype V]
    [DecidableEq V] (hn : 1 ≤ Fintype.card V) {E : Env V} {rho : Run F E}
    (hv : rho.ExecutionValid) (R : FinalFacts K M (N (pubOf E) hn) rho) {W : Time}
    (hW : 0 < W) :
    RunTable L K rho (fun g => HealthyService L K rho g ∧
        ActiveBelow K M (N (pubOf E) hn) rho W ∧ RecentCheckpoint (N (pubOf E) hn) rho W)
      ((weighted L K M N).sleepy rho) ((weighted L K M N).outage rho)
      (WeightAccountable K M (N (pubOf E) hn) rho) :=
  healthy_mono ((H.2.2.2.2.2 V hn).1 E rho hv).1 fun _ h =>
    ⟨h.1, fun _ => faultsBelow_of_active hv hW H.2.2.2.1 R h.2.1 h.2.2⟩

/-- **Requests, in users' terms.** Under the same two conditions, every request submitted to an
honest awake node is finalized by the final deadline, and every finalized request takes effect by
its deadline. -/
theorem Correct.requests_with_checkpoints {O : OutputSchema} {F : ProtocolFamily O} {L : Leaders F}
    {K : Advert} {M : Mechanism} {D : K.Idx → Nat → Nat}
    {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub} (H : Correct L K M D N) {V : Type} [Fintype V]
    [DecidableEq V] (hn : 1 ≤ Fintype.card V) {E : Env V} {rho : Run F E}
    (hv : rho.ExecutionValid) (R : FinalFacts K M (N (pubOf E) hn) rho) {W : Time}
    (hW : 0 < W) (hA : ActiveBelow K M (N (pubOf E) hn) rho W)
    (hC : RecentCheckpoint (N (pubOf E) hn) rho W) {i : K.Idx} {gst : Time}
    (hs : HealthyService L K rho gst)
    (hl : LedOn L K rho .final i (readyFrom K rho gst) rho.horizon) :
    ((∀ x t t', rho.point.SubmittedToSome x t →
      (Valset.Request.decode (Fintype.card V) x).isSome →
      max t (healFrom K rho .final i gst) + E.ΔAC + delays rho (K.params.latency .final i) ≤ t' →
      t' ≤ rho.horizon → ∀ v, rho.point.Ready (delays rho K.params.catchUp) v t' →
        x ∈ requests (finalChain (nodeAt (N (pubOf E) hn) rho v ((reads rho).endCut t')))) ∨
      rho.HashCollision) ∧
    ((∀ u k v j, HonestCut rho u k → j ≤ rho.events.length →
      rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j) →
      takesEffect K M D (N (pubOf E) hn) rho i gst u k ≤ rho.cutTime j →
      tablesOf M (N (pubOf E) hn) (headAt (N (pubOf E) hn) rho v j) ≠ [] ∧
        ∀ T ∈ tablesOf M (N (pubOf E) hn) (headAt (N (pubOf E) hn) rho v j),
          requests (finalChain (nodeAt (N (pubOf E) hn) rho u k)) <+: T) ∨ rho.HashCollision) :=
  have hf := faultsBelow_of_active hv hW H.2.2.2.1 R hA hC
  have h := ((H.2.2.2.2.2 V hn).1 E rho hv).2
  ⟨h.requested i gst hs hf hl, h.effective i gst hs hf hl⟩

end Consensus.Goldilocks.TableRule
end
