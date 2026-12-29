module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.JointRule.Headline
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.TableRule.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.JointRule.Handover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.ChangesOccur
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Examples
public import ConsensusLean.Instances.Goldilocks.Milestones.JointRule.Headline
import ConsensusLean.Instances.Goldilocks.Proofs.TableRule.Main
import ConsensusLeanLayers.Slots.ChangingEpbsProof
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Rotation
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.ChangesOccur
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLeanLayers.Slots.ChangingGoldilocksProof
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # A validator without weight joins

At genesis everybody has weight, and the certified `TakesEffect` asks that the owner of a request
has weight before it. So no certified example shows a validator that joins. Here is one, for every
policy that hands over and settles, in both protocols: a validator exits, and an honest node
accepts a block that is decided by sets which all give it weight zero. Then it deposits one unit,
and an honest node accepts a later block that is decided by sets which all give it weight again.
The run is healthy throughout. Nobody is faulty in it, which the theorems do not state. -/

public section
namespace Consensus.Goldilocks.TableRule.Test
open Model FG Shape

/-! ## The weights -/

/-- The deposit of one unit by validator `o`, with the number after that of `exitTx`. -/
def rejoinTx {n : Nat} (o : Fin n) : Tx := Nat.pair (o.val + 1) (Nat.pair 2 1)

theorem decode_rejoinTx {n : Nat} (o : Fin n) :
    Valset.Request.decode n (rejoinTx o) = some ⟨o, .deposit 1, 1⟩ := by
  have h : 0 < o.val + 1 ∧ o.val + 1 - 1 < n := ⟨by omega, by omega⟩
  simp only [Valset.Request.decode, rejoinTx, Nat.unpair_pair, h, and_self, ↓reduceDIte]
  rfl

theorem exitTx_ne_rejoinTx {n : Nat} (o : Fin n) : exitTx o ≠ rejoinTx o := fun h => by
  have := (decode_exitTx o).symm.trans ((congrArg _ h).trans (decode_rejoinTx o))
  cases this

private def replay (n : Nat) (H : List Tx) : Valset.MemberState n :=
  H.foldl (fun s x => match Valset.Request.decode n x with
    | some q => Valset.applyRequest s q
    | none => s) (Valset.genesis n, [])

/-- **An exit, then a deposit.** However often the two requests are repeated, if the exit comes
first the owner has no weight until the deposit, and one unit from then on. -/
theorem weightsOf_rejoin {n : Nat} {o : Fin n} (H : List Tx)
    (h : ∀ x ∈ H, x = exitTx o ∨ x = rejoinTx o) :
    Valset.weightsOf n (exitTx o :: H) o = if rejoinTx o ∈ H then 1 else 0 := by
  suffices (replay n (exitTx o :: H)).1 o = (if rejoinTx o ∈ H then 1 else 0) ∧
      (o, 0) ∈ (replay n (exitTx o :: H)).2 ∧
      ((o, 1) ∈ (replay n (exitTx o :: H)).2 ↔ rejoinTx o ∈ H) from this.1
  induction H using List.reverseRecOn with
  | nil =>
    have e : replay n [exitTx o] = Valset.applyRequest (Valset.genesis n, []) ⟨o, .exit, 0⟩ := by
      simp only [replay, List.foldl_cons, List.foldl_nil, decode_exitTx]
    rw [e]
    simp [Valset.applyRequest]
  | append_singleton H x ih =>
    obtain ⟨i1, i2, i3⟩ := ih fun y hy => h y (List.mem_append_left _ hy)
    have hne := exitTx_ne_rejoinTx o
    rcases h x (by simp) with rfl | rfl
    · have e : replay n (exitTx o :: (H ++ [exitTx o])) =
          Valset.applyRequest (replay n (exitTx o :: H)) ⟨o, .exit, 0⟩ := by
        simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil, decode_exitTx]
      rw [e]
      unfold Valset.applyRequest
      rw [ite_eq_left i2]
      simp [i1, i2, i3, hne.symm]
    · have e : replay n (exitTx o :: (H ++ [rejoinTx o])) =
          Valset.applyRequest (replay n (exitTx o :: H)) ⟨o, .deposit 1, 1⟩ := by
        simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil, decode_rejoinTx]
      rw [e]
      unfold Valset.applyRequest
      by_cases hd : rejoinTx o ∈ H
      · rw [ite_eq_left (i3.2 hd)]
        simp [i1, i2, i3, hd]
      · rw [ite_eq_right fun h => hd (i3.1 h)]
        simp [i1, i2, hd]

/-- These requests change nobody else's weight. -/
theorem weightsOf_other {n : Nat} {o p : Fin n} (hp : p ≠ o) (H : List Tx)
    (h : ∀ x ∈ H, x = exitTx o ∨ x = rejoinTx o) : Valset.weightsOf n H p = 1 := by
  change (replay n H).1 p = 1
  induction H using List.reverseRecOn with
  | nil => rfl
  | append_singleton H x ih =>
    have ih := ih fun y hy => h y (List.mem_append_left _ hy)
    have key : ∀ k m, (Valset.applyRequest (replay n H) ⟨o, k, m⟩).1 p = 1 := fun k m => by
      unfold Valset.applyRequest
      split_ifs
      · exact ih
      · exact (Function.update_of_ne hp ..).trans ih
    have e : ∀ q, Valset.Request.decode n x = some q →
        replay n (H ++ [x]) = Valset.applyRequest (replay n H) q := fun q hq => by
      simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil, hq]
    rcases h x (by simp) with rfl | rfl
    · rw [e _ (decode_exitTx o)]; exact key _ _
    · rw [e _ (decode_rejoinTx o)]; exact key _ _

/-! ## The run -/

/-- On this healthy run the validator `o` joins: the honest node `v` accepts a block that is decided
by sets which all give `o` no weight, and later one that is decided by sets which all give it
weight. -/
def Joins {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V} (K : Advert) (W : ∀ pub, Dynamic.SetView F pub) (rho : Run F E) :
    Prop :=
  Dynamic.Clean rho ∧ (Dynamic.regimes K W).healthy rho 0 ∧
    ∃ (v o : V) (i j : Nat) (s s' : (W (pubOf E)).Step), rho.cutTime i < rho.cutTime j ∧
      Dynamic.HonestCut rho v i ∧ (W (pubOf E)).taken (Dynamic.stateAt rho v i) s ∧
      (W (pubOf E)).sets s ≠ [] ∧ (∀ H ∈ (W (pubOf E)).sets s,
        Valset.weightsOf (Fintype.card V) H (rho.ownKey o) = 0) ∧
      Dynamic.HonestCut rho v j ∧ (W (pubOf E)).taken (Dynamic.stateAt rho v j) s' ∧
      (W (pubOf E)).sets s' ≠ [] ∧ ∀ H ∈ (W (pubOf E)).sets s',
        0 < Valset.weightsOf (Fintype.card V) H (rho.ownKey o)

/-- **A validator joins**, at every host with the facts of `ExampleFacts`. -/
theorem joins_of {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
    {L : Leaders F} {K : Advert} {M : Mechanism} {r : Nat} {E : Env V}
    {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub} (hn : 1 ≤ (pubOf E).n) (one : 1 ≤ r)
    (hM : M.HandsOver) (settles : M.Settles r) {ℓ : K.Idx → Nat}
    (A : ExampleFacts L K M (N (pubOf E) hn) ℓ)
    (hc : 1 ≤ K.params.catchUp) (hβ : 0 < K.params.β) (hΔ : 1 < E.ΔAC)
    (h2 : 2 ≤ Fintype.card V) : ∃ rho : Run F E, Joins K (views M N) rho := by
  obtain ⟨i⟩ := K.idx_nonempty
  obtain ⟨key, q, X, hX, -, run⟩ := A.runs 0 (by omega)
  obtain rfl := Finset.card_eq_zero.1 hX
  set T₀ := appliedBy r K ℓ E i with hT₀
  have h0 : 0 ≤ T₀ := appliedBy_nonneg i
  set W : Time := ((2 * K.params.latency .final i : Nat) : Time) * E.ΔAC with hW
  have hW0 : 0 ≤ W := mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le
  let o := key.symm q
  -- the exit is submitted at time zero, the deposit once the exit is applied
  obtain ⟨rho, R, hkey, hhor, hsub⟩ := run 0 (T₀ + 1 + T₀ + 1 + W) (fun v t =>
    if v = q ∧ t = 0 then [exitTx o] else if v = q ∧ t = T₀ + 1 then [rejoinTx o] else [])
    (by linarith)
  have hown : rho.ownKey q = o := congrArg (fun k => k.symm q) hkey
  have facts := A.node rho R.valid R.clean
  have rows := A.rows rho R.valid R.clean i
  have honest : ∀ v t, v ∉ rho.faultyAt t := fun v t h => by
    rw [R.faulty] at h; split_ifs at h <;> cases h
  have sent : ∀ w t, ∀ y ∈ rho.submit w t, y = exitTx o ∨ y = rejoinTx o ∧ t = T₀ + 1 := by
    intro w t y hy
    rw [hsub] at hy
    dsimp only at hy
    split_ifs at hy with _ h
    · exact Or.inl (List.mem_singleton.1 hy)
    · exact Or.inr ⟨List.mem_singleton.1 hy, h.2⟩
    · cases hy
  have service := service_of_awake R hΔ
  have led := R.led i (readyFrom K rho 0) rho.horizon
  have bound : FaultsBelow K M (N (pubOf E) hn) rho := by
    intro v k c b hf H hH
    have hall : ∀ y ∈ H, y = exitTx o ∨ y = rejoinTx o := fun y hy => by
      obtain ⟨w, t, -, h⟩ := A.sent rho R.valid R.causal R.relay v (k + 1) _ hf.1 hf.2.1 y
        (mem_txs_of_requests (requests_append (mem_requests_of_table hH hy)))
      exact (sent w t y h).imp_right And.left
    have none' : rho.faultyAt (rho.cutTime (k + 1)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun v => honest v _
    obtain ⟨p, hp⟩ := Finset.exists_mem_ne (s := (Finset.univ : Finset V))
      (by rw [Finset.card_univ]; omega) q
    have pos : 0 < weightIn rho H Finset.univ := by
      refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨p, Finset.mem_univ _, ?_⟩
      refine Nat.lt_of_lt_of_eq Nat.one_pos (weightsOf_other (fun h => hp.2 ?_) H hall).symm
      exact rho.key.symm.injective (h.trans hown.symm)
    refine ⟨pos, ?_⟩
    rw [none']
    have e : weightIn rho H ∅ = 0 := by unfold weightIn mass; exact Finset.sum_empty
    rw [e, Nat.cast_zero]
    exact mul_pos hβ (by exact_mod_cast pos)
  have hsome : ∀ x, x = exitTx o ∨ x = rejoinTx o →
      (Valset.Request.decode (Fintype.card V) x).isSome := by
    rintro x (rfl | rfl)
    · rw [decode_exitTx]; rfl
    · rw [decode_rejoinTx]; rfl
  -- the exit is applied by `T₀`, the deposit by `T₀ + 1 + T₀`
  obtain ⟨k₁, hk₁, hkt₁, hreq₁, happ₁⟩ := applied one hM settles hc R.awake rows facts service bound
    led R.eager R.served R.causal (by rw [hhor]; linarith)
    (Finset.eq_empty_of_forall_notMem fun v => honest v _) q
  obtain ⟨k₂, hk₂, -, hreq₂, happ₂⟩ := applied_from (s := T₀ + 1) (by linarith) one hM settles hc
    R.awake rows facts service bound led R.eager R.served R.causal (by rw [hhor]; linarith)
    (Finset.eq_empty_of_forall_notMem fun v => honest v _) q
  have hexit := hreq₁ (exitTx o) ⟨q, 0, le_rfl, le_rfl, honest q 0, R.awake q 0, by
    change _ ∈ rho.submit q 0
    rw [hsub]; simp⟩ (hsome _ (Or.inl rfl))
  have hdep := hreq₂ (rejoinTx o) ⟨q, T₀ + 1, by linarith, le_rfl, honest q _, R.awake q _, by
    change _ ∈ rho.submit q (T₀ + 1)
    rw [hsub]
    have : ¬ T₀ + 1 = 0 := by intro h; linarith
    simp [this]⟩ (hsome _ (Or.inr rfl))
  have cut : ∀ {t}, 0 ≤ t → t ≤ rho.horizon → ∃ j, HonestCut rho q j ∧ rho.cutTime j = t :=
    fun h h' => by
      obtain ⟨j, hj, e⟩ := cut_at R.valid h h' (honest q _) (R.awake q _)
      exact ⟨j, ⟨hj, honest q _⟩, e⟩
  obtain ⟨j₁, hj₁, e₁⟩ := cut h0 (by rw [hhor]; linarith)
  obtain ⟨l₁, hl₁, f₁⟩ := cut (t := T₀ + 1 + W) (by linarith) (by rw [hhor]; linarith)
  obtain ⟨j₂, hj₂, e₂⟩ := cut (t := T₀ + 1 + T₀) (by linarith) (by rw [hhor]; linarith)
  obtain ⟨l₂, hl₂, f₂⟩ := cut (t := T₀ + 1 + T₀ + 1 + W) (by linarith) hhor.ge
  have healed : healFrom K rho .final i 0 ≤ T₀ := healed_by rho i
  obtain ⟨b₁, a₁⟩ := next_accepted R.awake rows facts R.valid service bound led healed h0 hj₁ hl₁
    e₁.le f₁.ge
  obtain ⟨b₂, a₂⟩ := next_accepted R.awake rows facts R.valid service bound led
    (t := T₀ + 1 + T₀) (by linarith) (by linarith) hj₂ hl₂ e₂.le f₂.ge
  obtain ⟨n₁, tab₁⟩ := happ₁ q j₁ hj₁ e₁.ge _ List.prefix_rfl (facts.final.accepted q j₁ hj₁)
  obtain ⟨n₂, tab₂⟩ := happ₁ q j₂ hj₂ (by rw [e₂]; linarith) _ List.prefix_rfl
    (facts.final.accepted q j₂ hj₂)
  obtain ⟨-, tab₂'⟩ := happ₂ q j₂ hj₂ e₂.ge _ List.prefix_rfl (facts.final.accepted q j₂ hj₂)
  -- by `T₀` only the exit was submitted, so every table starts with it
  have early : ∀ {j}, HonestCut rho q j → rho.cutTime j ≤ T₀ →
      ∀ y ∈ requests (finalChain (nodeAt (N (pubOf E) hn) rho q j)), y = exitTx o := by
    intro j hj ht y hy
    obtain ⟨w, t, h1, h⟩ := final_sent A R hj y hy
    exact (sent w t y h).resolve_right fun h => by linarith [h.2]
  have hkt : rho.cutTime k₁ ≤ T₀ := by
    have p1 : ∀ n, 0 ≤ delays rho n := fun n => mul_nonneg (Int.natCast_nonneg n) E.ΔAC_pos.le
    have h1 := le_max_left (rho.cutTime k₁) (healFrom K rho .final i 0)
    have h2 := p1 (settleBy r K i (waiting M (N (pubOf E) hn) rho q k₁))
    have h3 := p1 K.params.catchUp
    unfold takesEffect at hkt₁
    linarith
  obtain ⟨P, hP⟩ : ∃ P, requests
    (finalChain (nodeAt (N (pubOf E) hn) rho q k₁)) = exitTx o :: P := by
    cases h : requests (finalChain (nodeAt (N (pubOf E) hn) rho q k₁)) with
    | nil => rw [h] at hexit; cases hexit
    | cons y P => exact ⟨P, by rw [early hk₁ hkt y (by rw [h]; simp)]⟩
  have shape : ∀ {j}, HonestCut rho q j →
      ∀ H ∈ tablesOf M (N (pubOf E) hn) (finalChain (nodeAt (N (pubOf E) hn) rho q j)),
      requests (finalChain (nodeAt (N (pubOf E) hn) rho q k₁)) <+: H →
      ∃ H', H = exitTx o :: H' ∧ ∀ y ∈ H', y = exitTx o ∨ y = rejoinTx o := by
    intro j hj H hH hp
    rw [hP] at hp
    obtain ⟨t, rfl⟩ := hp
    refine ⟨P ++ t, rfl, fun y hy => ?_⟩
    obtain ⟨w, t', -, h⟩ := final_sent A R hj y
      (mem_requests_of_table hH (List.mem_cons_of_mem _ hy))
    exact (sent w t' y h).imp_right And.left
  refine ⟨rho, ⟨R.valid.toStructuralValid, R.valid.unforged, R.clean⟩,
    (regimes_healthy hn).2 ⟨service, fun _ => bound⟩, ?_⟩
  rw [views_eq hn]
  refine
    ⟨q, q, l₁, l₂, (_, b₁), (_, b₂), by rw [f₁, f₂]; linarith, hl₁, a₁, n₁, fun H hH => ?_, hl₂,
    a₂, n₂, fun H hH => ?_⟩
  · obtain ⟨H', rfl, hall⟩ := shape hj₁ H hH (tab₁ H hH)
    rw [hown]
    refine (weightsOf_rejoin H' hall).trans (ite_eq_right fun h => ?_)
    exact exitTx_ne_rejoinTx o (early hj₁ e₁.le _
      (mem_requests_of_table hH (List.mem_cons_of_mem _ h))).symm
  · obtain ⟨H', rfl, hall⟩ := shape hj₂ H hH (tab₂ H hH)
    rw [hown]
    have hd := (List.mem_cons.1 ((tab₂' _ hH).subset hdep)).resolve_left
      (exitTx_ne_rejoinTx o).symm
    exact Nat.lt_of_lt_of_eq Nat.one_pos ((weightsOf_rejoin H' hall).trans (ite_eq_left hd)).symm

/-! ## In both protocols, with both policies -/

private theorem one_lt_two : (1 : Time) < 2 := by decide

open AsChainShape in
/-- **A validator joins Goldilocks**, with every policy that hands over and settles. -/
theorem goldilocks_joins {M : Mechanism} {r : Nat} (one : 1 ≤ r) (hM : M.HandsOver)
    (settles : M.Settles r) (S : Setup) (A : ContractAssumptions (withPolicy M S)) (V : Type)
    [Fintype V] [DecidableEq V] (h2 : 2 ≤ Fintype.card V) :
    ∃ (E : Env V) (rho : Run (goldilocksFamily (withPolicy M S)) E),
      Joins (goldilocksAdvert A) (views M (goldilocksHost (withPolicy M S))) rho := by
  have hn : 1 ≤ Fintype.card V := by omega
  have ha := Obligations.meetsObligations_admissible (withPolicy M S) A
  exact ⟨⟨2, by decide, fun _ _ => true⟩, joins_of hn one hM settles
    (goldilocks_exampleFacts rfl hM A.healthy (fun _ _ => rfl) one_lt_two hn fun rho hv hc i =>
      (Layers.Slots.Changing.goldilocks_healthyRows rfl hM A hn rho hv hc i 0).1)
      ha.catchUp_pos ha.β_range.1
    one_lt_two h2⟩

/-- **A validator joins ePBS**, with every policy that hands over and settles. -/
theorem epbs_joins {M : Mechanism} {r : Nat} (one : 1 ≤ r) (hM : M.HandsOver)
    (settles : M.Settles r) (ep : EpbsGoldilocks.EpbsParams) (ht2 : 2 * ep.fgSlots ≤ ep.timeout)
    (ht6 : 6 ≤ ep.timeout)
    (V : Type) [Fintype V] [DecidableEq V] (h2 : 2 ≤ Fintype.card V) :
    ∃ (E : Env V) (rho : Run (EpbsGoldilocks.epbsFamily (EpbsGoldilocks.withPolicy M ep)) E),
      Joins (EpbsGoldilocks.epbsAdvert (EpbsGoldilocks.withPolicy M ep))
        (views M (EpbsGoldilocks.epbsHost (EpbsGoldilocks.withPolicy M ep))) rho := by
  have hn : 1 ≤ Fintype.card V := by omega
  replace ht2 : 2 * (EpbsGoldilocks.withPolicy M ep).fgSlots ≤
      (EpbsGoldilocks.withPolicy M ep).timeout := ht2
  replace ht6 : 6 ≤ (EpbsGoldilocks.withPolicy M ep).timeout := ht6
  have hS : (EpbsGoldilocks.withPolicy M ep).quorum = M.quorum := rfl
  generalize EpbsGoldilocks.withPolicy M ep = ep' at ht2 ht6 hS ⊢
  let E : Env V := ⟨2, by decide, fun _ _ => true⟩
  have A := EpbsGoldilocks.epbs_exampleFacts (E := E) hM hS (fun _ _ => rfl) one_lt_two hn
    fun rho hv hc i => Layers.Slots.Changing.epbs_healthyRows hS hM ⟨ht2, ht6⟩ hn
      rho hv hc i 0
  have hβ : (0 : ℚ) < 1 / 3 := by norm_num
  exact ⟨E, joins_of (N := EpbsGoldilocks.epbsHost ep') hn one hM settles A
    (Nat.le_of_ble_eq_true rfl) hβ one_lt_two h2⟩

/-- Both policies can be put in. -/
theorem policies : (DynastyRule.dynasty.HandsOver ∧ DynastyRule.dynasty.Settles 3) ∧
    JointRule.joint.HandsOver ∧ JointRule.joint.Settles 3 :=
  ⟨⟨DynastyRule.dynasty_handsOver, DynastyRule.dynasty_settles⟩, JointRule.joint_handsOver,
    JointRule.joint_settles⟩

end Consensus.Goldilocks.TableRule.Test

-- `#guard_msgs in #print axioms` puts the command off column 0; the pinned messages are longer
-- than 100 characters.
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Goldilocks.TableRule.Test.goldilocks_joins' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.TableRule.Test.goldilocks_joins

/-- info: 'Consensus.Goldilocks.TableRule.Test.epbs_joins' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.TableRule.Test.epbs_joins
end
