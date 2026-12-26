module
public import ConsensusLeanTest.Valset.Joins
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Assembly
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.ChangesOccur
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Instances.Goldilocks.Proofs.TableRule.Main
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants

/-! # Validators leave, and the others keep finalizing

The certified `ChangesOccur` says that an exit takes effect, and that a healthy run goes on after a
third of the validators have exited and turned faulty: an honest node accepts a new block. It does
not say that such a block becomes final. Here is a run on which it does, for every policy that hands
over and settles, in both protocols. A third of the validators exit and then turn faulty. As late as
one likes after that, an honest node finalizes a new block. It is decided by sets which all give
weight zero to those who left and weight one to everybody else. -/

public section
namespace Consensus.Goldilocks.TableRule.Test
open Model FG Shape DynastyRule

/-- On this healthy run the validators `X` leave, a third of all or more, and turn faulty at `κ`;
nobody else is ever faulty. The honest node `w` finalizes a step that a quorum signed and that no
honest node had taken before `κ + D`. All sets that decide it give no weight to `X`, and weight one
to everybody else. -/
def Leaves {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V} (L : Leaders F) (K : Advert) (W : ∀ pub, Dynamic.SetView F pub) (rho : Run F E)
    (D : Time) : Prop :=
  Dynamic.Clean rho ∧ (Dynamic.regimes L K W).healthy rho 0 ∧
    ∃ (X : Finset V) (κ : Time) (v w : V) (i j : Nat) (s : (W (pubOf E)).Step),
      Fintype.card V ≤ 3 * X.card ∧ (∀ t, rho.faultyAt t = if κ ≤ t then X else ∅) ∧
      Dynamic.FirstTaken (W (pubOf E)) rho v i s ∧ κ + D ≤ rho.cutTime (i + 1) ∧
      Dynamic.HonestCut rho w j ∧ (W (pubOf E)).final (Dynamic.stateAt rho w j) s ∧
      (W (pubOf E)).sets s ≠ [] ∧ ∀ H ∈ (W (pubOf E)).sets s, ∀ u,
        Valset.weightsOf (Fintype.card V) H (rho.ownKey u) = if u ∈ X then 0 else 1

/-- A block that raises the height contains a passing test. -/
private theorem tested_of_height {M : Mechanism} {P : Params} {a : List (FGBlock P.n)}
    {Z : FGBlock P.n} {p q : ChainState P.n × M.State} (hp : M.run P.fg a = some p)
    (hq : M.run P.fg (a ++ [Z]) = some q) (h : p.1.h < q.1.h) : PassingTest M P a Z := by
  have h1 := (chain_invariants (counting M P.fg) a _ (run_counted hp)).1
  obtain ⟨c, b, x, S, hc, hS, -⟩ :=
    ((counting M P.fg).certified (run_counted hq)).leaves p.1.h h1 h
  obtain ⟨r, r', hr, hr', -, -, h2, -, hQ, hS⟩ := leaves_run hS
  have e : c ++ [b] = a ++ [Z] := (List.prefix_concat_iff.1 hc).resolve_right fun h => by
    have := (run_between h hr' hp).1
    omega
  obtain ⟨rfl, hb⟩ := List.append_inj' e rfl
  obtain rfl := List.singleton_inj.1 hb
  refine ⟨r, hr, Or.inr ?_⟩
  rcases hS with rfl | rfl
  · exact Or.inl ((quorum_on (gp := P.fg) c _).1 hQ)
  · exact Or.inr ((quorum_on (gp := P.fg) c _).1 hQ)

/-- **Validators leave and the others keep finalizing**, at every host with the facts of
`ExampleFacts`. -/
theorem leaves_of {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
    {L : Leaders F} {K : Advert} {M : Mechanism} {r : Nat} {E : Env V}
    {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub} (hn : 1 ≤ (pubOf E).n) (one : 1 ≤ r)
    (hM : M.HandsOver) (settles : M.Settles r) (A : ExampleFacts L K M (N (pubOf E) hn))
    (hc : 1 ≤ K.params.catchUp) (hβ : 0 < K.params.β) (hβK : 0 < K.params.βK) (hΔ : 1 < E.ΔAC)
    (h5 : 5 ≤ Fintype.card V) {D : Time} (hD : 0 ≤ D) :
    ∃ rho : Run F E, Leaves L K (views M N) rho D := by
  obtain ⟨i⟩ := K.idx_nonempty
  obtain ⟨key, q, X, hXm, hq, run⟩ := A.runs ((Fintype.card V + 2) / 3) (by omega)
  set T₀ := appliedBy r K E i with hT₀
  have h0 : 0 ≤ T₀ := appliedBy_nonneg i
  set W : Time := ((4 * (K.params.latency .final i + 1) : Nat) : Time) * E.ΔAC with hW
  have hW0 : 0 ≤ W := mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le
  -- all of `X` exit at time zero, and turn faulty once that is applied everywhere
  obtain ⟨rho, R, hkey, hhor, hsub⟩ := run (T₀ + 1) (T₀ + 1 + D + W)
    (fun v t => if v = q ∧ t = 0 then X.toList.map fun u => exitTx (key.symm u) else [])
    (by linarith)
  have hown : ∀ u, rho.ownKey u = key.symm u := fun u => congrArg (fun k => k.symm u) hkey
  have facts := A.node rho R.valid R.clean
  have onlyx : ∀ w t, ∀ y ∈ rho.submit w t, ∃ u ∈ X, y = exitTx (rho.ownKey u) := by
    intro w t y hy
    rw [hsub] at hy
    dsimp only at hy
    split_ifs at hy
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
      exact ⟨u, Finset.mem_toList.1 hu, by rw [hown]⟩
    · cases hy
  have honest : ∀ t, q ∉ rho.faultyAt t := fun t h => by
    rw [R.faulty] at h
    split_ifs at h
    · exact hq h
    · cases h
  have submitted : ∀ u ∈ X, rho.point.SubmittedToSome (exitTx (rho.ownKey u)) 0 := fun u hu =>
    ⟨q, 0, le_rfl, le_rfl, honest 0, R.awake q 0, by
      change _ ∈ rho.submit q 0
      rw [hsub, hown]
      simp only [and_self, ↓reduceIte]
      exact List.mem_map.2 ⟨u, Finset.mem_toList.2 hu, rfl⟩⟩
  have bound : FaultsBelow K M (N (pubOf E) hn) rho :=
    faultsBelow_of_massExit one hM settles (X := X) hc hβ hβK R.valid R.clean R.awake
      (fun r h1 h2 => A.rows r h1 h2 i) A.node R.eager hΔ
      (fun h => hq (by rw [h]; exact Finset.mem_univ q)) R.faulty (Int.lt_add_one_iff.2 le_rfl)
      (by rw [hhor]; linarith) (R.led_until _ i _ _) submitted fun v k c hk hc y hy => by
        obtain ⟨w, t, -, h⟩ := A.sent rho R.valid R.causal R.relay v k c hk hc y
          (mem_txs_of_requests hy)
        exact onlyx w t y h
  have rows := A.rows rho R.valid R.clean i
  have service := service_of_awake R hΔ
  have led := R.led i (readyFrom K rho 0) rho.horizon
  obtain ⟨k, hk, -, hreq, happ⟩ := applied one hM settles hc R.awake rows facts service bound led
    (by rw [hhor]; linarith) (honest T₀)
  obtain ⟨j, hj, hjt⟩ := cut_at R.valid h0 (by rw [hhor]; linarith) (honest _) (R.awake q _)
  obtain ⟨l, hl, hlt⟩ := cut_at R.valid (by linarith) hhor.ge (honest _) (R.awake q _)
  have hqj : HonestCut rho q j := ⟨hj, honest _⟩
  have hql : HonestCut rho q l := ⟨hl, honest _⟩
  -- `Z` is final at `l`, contains a passing test, and is proposed at `κ + D` or later
  obtain ⟨D', R', -, hR, row⟩ := rows.fresh service bound led
  have hle : delays rho (D' + R') ≤ W :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hR) E.ΔAC_pos.le
  have healed : healFrom K rho .final i 0 ≤ T₀ := healed_by rho i
  obtain ⟨a, Z, p, p', hp, ra, rZ, hh, -, hs, -⟩ := freshFinal_iff.1 row q l (T₀ + 1 + D) hl
    ⟨honest _, fun _ _ _ => R.awake _ _⟩ (by linarith) (by linarith)
  have hZ : T₀ + 1 + D ≤ (N (pubOf E) hn).P.slotTime Z.slot := by
    refine hs.trans ((N (pubOf E) hn).P.slotTime_strictMono.monotone ?_)
    have h1 := slots_le rZ
    rw [(run_latest rZ).2] at h1
    unfold slotOf
    cases hf : (a ++ [Z]).reverse.find? fun B => B.root = p'.1.F with
    | none => exact Nat.zero_le _
    | some B => exact h1 B (List.mem_reverse.1 (List.mem_of_find?_eq_some hf))
  have fresh : ¬ a ++ [Z] <+: finalChain (nodeAt (N (pubOf E) hn) rho q j) := fun h => by
    have := facts.head.slots q j hqj Z (h.subset (by simp))
    linarith
  have hjl : j ≤ l := by
    by_contra h
    have : rho.cutTime l ≤ rho.cutTime j :=
      ((sysOf_laws O F V).trace ⟨E, rho⟩ R.valid).cutTime_mono l j (not_le.1 h).le hj
    linarith
  -- so its parent chain extends what `q` had finalized at `j`, and all exits are applied
  have ext : finalChain (nodeAt (N (pubOf E) hn) rho q j) <+: a :=
    (List.prefix_concat_iff.1 ((List.prefix_or_prefix_of_prefix (facts.grows q j l hjl hql)
      hp).resolve_right fresh)).resolve_left fun h => fresh (h ▸ List.prefix_rfl)
  obtain ⟨hne, htab⟩ := happ q j hqj hjt.ge a ext (by rw [ra]; exact Option.some_ne_none _)
  have hacc := facts.prefixes q l a Z hql hp
  -- the first honest node to accept it
  have some_ : ∃ n v, HonestCut rho v n ∧ Accepted (nodeAt (N (pubOf E) hn) rho v n) (a ++ [Z]) :=
    ⟨l, q, hql, hacc⟩
  classical
  obtain ⟨v, hv, hav⟩ := Nat.find_spec some_
  have hstart := hZ.trans (facts.starts v _ a Z hv hav)
  obtain ⟨n, hn'⟩ : ∃ n, Nat.find some_ = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    rw [h] at hstart
    change _ ≤ (0 : Time) at hstart
    linarith
  rw [hn'] at hv hav hstart
  refine ⟨rho, ⟨R.valid.toStructuralValid, R.valid.unforged, R.clean⟩,
    (regimes_healthy hn).2 ⟨service, fun _ => bound⟩, ?_⟩
  rw [views_eq hn]
  refine ⟨X, T₀ + 1, v, q, n, l, (a, Z), by omega, R.faulty, ⟨hv, hav, fun w m hm hw ha =>
    Nat.find_min some_ (by omega) ⟨w, hw, ha⟩⟩, hstart, hql,
    ⟨hp, tested_of_height ra rZ hh⟩, hne, fun H hH u => ?_⟩
  have hall : ∀ y ∈ H, ∃ u ∈ X, y = exitTx (rho.ownKey u) := fun y hy => by
    obtain ⟨w, t, -, h⟩ := A.sent rho R.valid R.causal R.relay q l _ hql hacc y
      (mem_txs_of_requests (requests_append (mem_requests_of_table hH hy)))
    exact onlyx w t y h
  refine (weightsOf_exits H (fun y hy => let ⟨_, _, e⟩ := hall y hy; ⟨_, e⟩) (rho.ownKey u)).trans
    (ite_congr (propext ⟨fun h => ?_, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl)
  · obtain ⟨u', hu', e⟩ := hall _ h
    exact rho.key.symm.injective (exitTx_injective e) ▸ hu'
  · exact (htab H hH).subset (hreq _ (submitted u h) (by rw [decode_exitTx]; rfl))

/-! ## In both protocols, with every policy that hands over and settles -/

private theorem one_lt_two : (1 : Time) < 2 := by decide

open AsChainShape in
/-- **Validators leave Goldilocks**, with every policy that hands over and settles. -/
theorem goldilocks_leaves {M : Mechanism} {r : Nat} (one : 1 ≤ r) (hM : M.HandsOver)
    (settles : M.Settles r) (S : Setup) (A : ContractAssumptions (withPolicy M S)) (V : Type)
    [Fintype V] [DecidableEq V] (h5 : 5 ≤ Fintype.card V) {D : Time} (hD : 0 ≤ D) :
    ∃ (E : Env V) (rho : Run (goldilocksFamily (withPolicy M S)) E),
      Leaves (goldilocksLeaders (withPolicy M S)) (goldilocksAdvert A)
        (views M (goldilocksHost (withPolicy M S))) rho D := by
  have hn : 1 ≤ Fintype.card V := by omega
  have ho := Obligations.meetsObligations_optimalFaultTolerance (withPolicy M S) A
  have ha := Obligations.meetsObligations_admissible (withPolicy M S) A
  exact ⟨⟨2, by decide, fun _ _ => true⟩, leaves_of hn one hM settles
    (goldilocks_exampleFacts rfl hM A (fun _ _ => rfl) one_lt_two hn fun rho hv hc i =>
      goldilocks_healthyRows hM rfl A hn rho hv hc i 0) ha.catchUp_pos ha.β_range.1
    (lt_of_lt_of_eq (by norm_num : (0 : ℚ) < 1 / 2) ho.βK_eq.symm) one_lt_two h5 hD⟩

/-- **Validators leave ePBS**, with every policy that hands over and settles. -/
theorem epbs_leaves {M : Mechanism} {r : Nat} (one : 1 ≤ r) (hM : M.HandsOver)
    (settles : M.Settles r) (ep : EpbsGoldilocks.EpbsParams) (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (V : Type) [Fintype V] [DecidableEq V] (h5 : 5 ≤ Fintype.card V) {D : Time} (hD : 0 ≤ D) :
    ∃ (E : Env V) (rho : Run (EpbsGoldilocks.epbsFamily (EpbsGoldilocks.withPolicy M ep)) E),
      Leaves (EpbsGoldilocks.epbsLeaders (EpbsGoldilocks.withPolicy M ep))
        (EpbsGoldilocks.epbsAdvert (EpbsGoldilocks.withPolicy M ep))
        (views M (EpbsGoldilocks.epbsHost (EpbsGoldilocks.withPolicy M ep))) rho D := by
  have hn : 1 ≤ Fintype.card V := by omega
  have ht' : 3 * (EpbsGoldilocks.withPolicy M ep).fgSlots ≤
      (EpbsGoldilocks.withPolicy M ep).timeout := ht
  have hS : (EpbsGoldilocks.withPolicy M ep).quorum = M.quorum := rfl
  generalize EpbsGoldilocks.withPolicy M ep = ep' at ht' hS ⊢
  let E : Env V := ⟨2, by decide, fun _ _ => true⟩
  have A := EpbsGoldilocks.epbs_exampleFacts (E := E) hM hS (fun _ _ => rfl) one_lt_two hn
    fun rho hv hc i => EpbsGoldilocks.epbs_healthyRows hS hM ht' hn rho hv hc
      (EpbsGoldilocks.Correct.regimeProofs ht' hn hv hc) i 0
  have hβ : (0 : ℚ) < 1 / 3 := by norm_num
  exact ⟨E, leaves_of (N := EpbsGoldilocks.epbsHost ep') hn one hM settles A
    (by change 1 ≤ (19 : Nat); decide) hβ (show (0 : ℚ) < 1 / 2 by norm_num) one_lt_two h5 hD⟩

end Consensus.Goldilocks.TableRule.Test

-- `#guard_msgs in #print axioms` puts the command off column 0; the pinned messages are longer
-- than 100 characters.
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Goldilocks.TableRule.Test.goldilocks_leaves' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.TableRule.Test.goldilocks_leaves

/-- info: 'Consensus.Goldilocks.TableRule.Test.epbs_leaves' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.TableRule.Test.epbs_leaves
end
