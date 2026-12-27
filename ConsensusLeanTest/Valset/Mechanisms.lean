module
public import ConsensusLean.Milestones.SysOf
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Spec
public import ConsensusLean.Instances.Goldilocks.TableRule.Host
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Active
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Runs

public section

/-! # Mechanisms: other values, and what an older statement rejects

The statement is `Correct` of `Milestones/TableRule/Statement.lean`. It is no longer certified. -/

namespace Consensus.Goldilocks.TableRule
open Model FG Shape DynastyRule Goldilocks.AsChainShape

/-! ## Two other mechanisms -/

/-- One quorum, of the current table. -/
def single : Mechanism := ⟨Counts, ⟨0, 0, 0, 0⟩, Counts.rotate, fun T => [T.current]⟩

/-- Gradual change: dynasties whose rotations add at most `m` requests each. -/
def churn (m : Nat) : Mechanism :=
  ⟨Counts, ⟨0, 0, 0, 0⟩,
    fun T σ σ' => { T.rotate σ σ' with next := min (T.rotate σ σ').next (T.next + m) },
    fun T => [T.previous, T.current]⟩

private theorem churn_step {n m : Nat} (T : Counts) (σ σ' : ChainState n)
    (h : T.previous ≤ T.current ∧ T.current ≤ T.next ∧ T.next ≤ (requests σ'.chain).length) :
    let T' := (churn m).step T σ σ'
    T.previous ≤ Counts.previous T' ∧ Counts.previous T' ≤ Counts.current T' ∧
      Counts.current T' ≤ Counts.next T' ∧ Counts.next T' ≤ (requests σ'.chain).length := by
  dsimp only [churn]
  by_cases hc : σ.h < σ'.h ∧ 0 < σ'.hF ∧ T.start ≤ slotOf σ'.chain σ'.F
  · have e : T.rotate σ σ' = ⟨T.current, T.next, (requests σ'.chain).length, σ'.s⟩ := ite_eq_left hc
    rw [e]; dsimp only; omega
  · have e : T.rotate σ σ' = T := ite_eq_right hc
    rw [e]; omega

private theorem churn_inv (m : Nat) (gp : FGParams) (c : List (FGBlock gp.n)) :
    ∀ s, (churn m).run gp c = some s → Counts.previous s.2 ≤ Counts.current s.2 ∧
      Counts.current s.2 ≤ Counts.next s.2 ∧ Counts.next s.2 ≤ (requests c).length := by
  induction c using List.reverseRecOn with
  | nil => intro s h; cases h; exact ⟨le_rfl, le_rfl, Nat.zero_le _⟩
  | append_singleton c B ih =>
    intro s h
    have hs := Mechanism.run_chain _ gp _ s h
    rw [Mechanism.run_append] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨σ', hσ, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h1, h2, h3⟩ := ih p hp
    dsimp only at hs
    have hl : (requests c).length ≤ (requests σ'.chain).length := by
      rw [hs]; unfold requests txs; rw [List.flatMap_append, List.filter_append,
        List.length_append]; omega
    have := (churn_step (m := m) p.2 p.1 σ' ⟨h1, h2, h3.trans hl⟩).2
    rw [hs] at this
    exact this

/-- **Gradual change takes nothing back.** -/
theorem churn_forward (m : Nat) : (churn m).Forward := by
  intro gp c s hs
  refine ⟨by simp [churn], fun B s' hs' k' hk' => ⟨Counts.previous s.2, by simp [churn], ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := churn_inv m gp c s hs
  have hs1 := Mechanism.run_chain _ gp _ s' hs'
  rw [Mechanism.run_append, hs] at hs'
  obtain ⟨σ', hσ, rfl⟩ := Option.map_eq_some_iff.mp hs'
  dsimp only at hs1
  have hl : (requests c).length ≤ (requests σ'.chain).length := by
    rw [hs1]; unfold requests txs; rw [List.flatMap_append, List.filter_append,
      List.length_append]; omega
  have key := churn_step (m := m) s.2 s.1 σ' ⟨h1, h2, h3.trans hl⟩
  dsimp only at key
  change k' ∈ [Counts.previous ((churn m).step s.2 s.1 σ'),
    Counts.current ((churn m).step s.2 s.1 σ')] at hk'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
  rcases hk' with rfl | rfl <;> omega

/-! ## What is rejected -/

variable {O : OutputSchema} {F : ProtocolFamily O} {L : Leaders F} {K : Advert} {M : Mechanism}
  {D : K.Idx → Nat → Nat} {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub}

/-- **A mechanism that never applies a request is rejected**, at every host, leader schedule and
advert that admits a set of validators. -/
theorem frozen_rejected {n : Nat} (hn : 1 ≤ n) (hroom : K.params.Room n)
    (hM : ∀ s, ∀ k ∈ M.applied s, k = 0) : ¬ Correct L K M D N := by
  intro h
  have hr : K.params.Room (Fintype.card (Fin n)) := by rwa [Fintype.card_fin]
  obtain ⟨E, rho, -, -, i, gst, u, k, v, j, pre, x, post, o, -, -, -, -, -, -, -, -, -, -, -, -,
    hne, hall⟩ := ((h.2.2.2.2.2 (Fin n) (by simpa using hn)).2 hr).2.deposit
  obtain ⟨H, hH⟩ := List.exists_mem_of_ne_nil _ hne
  have h1 := (hall H hH).1
  have h0 : H = [] := by
    unfold tablesOf Mechanism.tables at hH
    split at hH
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hH
      rw [hM _ m hm, List.take_zero]
    · simp at hH
  rw [h0] at h1
  simp at h1

/-- A mechanism without tables, or that takes a request back, is rejected. -/
theorem backward_rejected (hM : ¬ M.Forward) : ¬ Correct L K M D N := fun h => hM h.2.2.2.1

/-- No mechanism is the stock rule: it passes nobody after a refused block. -/
theorem quorum_ne_stock (M : Mechanism) (gp : FGParams) : M.quorum gp ≠ .stock gp.n gp.hn := by
  intro h
  let B : FGBlock gp.n := ⟨0, 0, ⟨0, gp.hn⟩, [], 0⟩
  have hr : M.run gp [B] = none := by
    unfold Mechanism.run
    simp only [List.foldl_cons, List.foldl_nil, Option.bind_some, Option.map_eq_none_iff]
    exact ite_eq_right fun hc => Nat.lt_irrefl 0 hc.1
  have h1 : (M.quorum gp).pass [B, B] Finset.univ = false := by
    refine decide_eq_false fun hp => hp.1 ?_
    change M.tables gp [B] = []
    unfold Mechanism.tables
    rw [hr]
  have h2 : (QuorumRule.stock gp.n gp.hn).pass [B, B] Finset.univ = true := by
    have := gp.hn
    simp only [QuorumRule.stock, Finset.card_univ, Fintype.card_fin, decide_eq_true_eq]
    omega
  rw [h, h2] at h1
  exact absurd h1 (by decide)

/-- **Goldilocks with a fixed validator set is rejected** at its own node, for every mechanism,
deadline, leader schedule and advert. -/
theorem stock_rejected (S : Setup) (hS : S.quorum = fun gp => .stock gp.n gp.hn)
    (L : Leaders (goldilocksFamily S)) (K : Advert) (M : Mechanism) (D : K.Idx → Nat → Nat) :
    ¬ Correct L K M D (goldilocksHost S) := by
  intro h
  have h1 := (h.2.2.2.2.1 ⟨1, 1, by decide⟩ le_rfl).2
  refine quorum_ne_stock M _ (h1.symm.trans ?_)
  change S.quorum _ = _
  rw [hS]
  rfl

/-- With the field set to a mechanism's rule, the node counts with that mechanism. -/
theorem counts_with (S : Setup) (M : Mechanism) (pub : Public) (hn : 1 ≤ pub.n) :
    let N := goldilocksHost { S with quorum := M.quorum } pub hn
    N.P.n = pub.n ∧ N.P.fg.quorum = M.quorum N.P.fg :=
  ⟨rfl, (M.quorum_rule _ _).symm⟩

/-! ## Six validators: two exit, and only then turn faulty

A bound that charges old tables with the faults at the end of the run says nothing about this run
(two of six are not less than a third). `six_covered` shows that the older statement covers such a
run, if there is one: no theorem here gives a run that meets its conditions. -/

/-- The exit of key `k` with nonce `1`. -/
def exitNonceOne (k : Nat) : Tx := Nat.pair (k + 1) (Nat.pair 0 1)

theorem six_after_exits :
    Valset.weightsOf 6 [exitNonceOne 0, exitNonceOne 1] = fun i => if i.val < 2 then 0 else 1 := by
  funext i
  fin_cases i <;> simp [Valset.weightsOf, Valset.Request.decode, exitNonceOne, Valset.applyRequest,
    Valset.genesis, Nat.unpair_pair, Function.update]

/-- **Every such six-validator run is covered.** Only the keys `0` and `1` ever turn faulty, `W`
after an honest node finalized a block whose tables all apply both exits, and there are no other
requests. Then the bound on the active set holds, so with recent checkpoints the healthy premise
does, although a third of all validators are faulty at the end. -/
theorem six_covered {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V]
    [DecidableEq V] {E : Env V} {K : Advert} {M : Mechanism} {N : Host F (pubOf E)}
    {rho : Run F E} {W : Time} (hv : rho.ExecutionValid) (hW : 0 < W) (hM : M.Forward)
    (R : FinalFacts K M N rho) (hC : RecentCheckpoint N rho W)
    (h6 : Fintype.card V = 6) (hβ : K.params.β = 1 / 3)
    (key : ∀ t, ∀ v ∈ rho.faultyAt t, (rho.key.symm v).val < 2)
    (only : ∀ c : List (FGBlock N.P.n), ∀ H ∈ tablesOf M N c,
      H <+: [exitNonceOne 0, exitNonceOne 1])
    (late : ∀ i, rho.faultyAt (rho.cutTime i) ≠ ∅ → ∃ u k, HonestCut rho u k ∧
      rho.cutTime k ≤ rho.cutTime i - W ∧
        tablesOf M N (finalChain (nodeAt N rho u k)) ≠ [] ∧
        ∀ H ∈ tablesOf M N (finalChain (nodeAt N rho u k)), H = [exitNonceOne 0, exitNonceOne 1]) :
    FaultsBelow K M N rho := by
  have w : ∀ x : V, Valset.weightsOf (Fintype.card V) [exitNonceOne 0, exitNonceOne 1]
      (rho.key.symm x) =
      if (rho.key.symm x).val < 2 then 0 else 1 := by
    have : ∀ n (hn : n = 6) (i : Fin n), Valset.weightsOf n [exitNonceOne 0, exitNonceOne 1] i =
        if i.val < 2 then 0 else 1 := by
      rintro _ rfl i; rw [six_after_exits]
    exact fun x => this _ h6 _
  have two : ∀ H, H <+: [exitNonceOne 0, exitNonceOne 1] →
      0 < Valset.weightsOf (Fintype.card V) H ⟨2, by omega⟩ := by
    have : ∀ n (hn : n = 6) H, H <+: [exitNonceOne 0, exitNonceOne 1] →
        0 < Valset.weightsOf n H ⟨2, by omega⟩ := by
      rintro _ rfl H hH
      obtain ⟨k, rfl⟩ : ∃ k, H = [exitNonceOne 0, exitNonceOne 1].take k :=
        ⟨_, List.prefix_iff_eq_take.mp hH⟩
      rcases k with _ | _ | k <;> simp [Valset.weightsOf, Valset.Request.decode, exitNonceOne,
        Valset.applyRequest, Valset.genesis, Nat.unpair_pair, Function.update]
    exact this _ h6
  refine faultsBelow_of_active hv hW hM R (fun v i c _ _ H hH hs => ?_) hC
  have hpos : 0 < weightIn rho H Finset.univ := by
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨rho.key ⟨2, by omega⟩, Finset.mem_univ _, ?_⟩
    change 0 < Valset.weightsOf _ H (rho.key.symm (rho.key _))
    rw [Equiv.symm_apply_apply]
    exact two H (only c H hH)
  have hpos' : (0 : ℚ) < weightIn rho H Finset.univ := by exact_mod_cast hpos
  have hz : weightIn rho H (rho.faultyAt (rho.cutTime i)) = 0 := by
    by_cases h : rho.faultyAt (rho.cutTime i) = ∅
    · rw [h]; rfl
    obtain ⟨u, k, hu, hk, hne, hall⟩ := late i h
    obtain rfl : H = [exitNonceOne 0, exitNonceOne 1] := by
      by_contra hx
      exact hs ⟨u, k, hu, hk, hne, fun H₀ h₀ => hall H₀ h₀ ▸ ⟨only c H hH, hx⟩⟩
    exact Finset.sum_eq_zero fun x hx => (w x).trans (ite_eq_left (key _ x hx))
  refine ⟨hpos, ?_⟩
  rw [hz, hβ]
  simpa using hpos'

/-- The end-of-run count fails for these two. -/
theorem six_not_counted : ¬ ((2 : ℚ) < 1 / 3 * (6 : Nat)) := by norm_num

/-- **A harmless twin passes the same test.** A faulty proposer can publish an old block of its own
again under a new root, with the same honest votes. So charging only the blocks with a passing test
would not cover a node that is far behind when it is given a new block. -/
theorem twin_passes {P : Params} (M : Mechanism) (c : List (FGBlock P.n)) (b : FGBlock P.n)
    (r : Nat) : PassingTest M P c { b with root := r } ↔ PassingTest M P c b := Iff.rfl

end Consensus.Goldilocks.TableRule
end
