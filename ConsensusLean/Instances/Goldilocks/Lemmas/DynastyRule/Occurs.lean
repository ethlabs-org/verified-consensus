module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.GoldilocksLink
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Proofs.RegimesRealizable.Main
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The weighted regimes occur

`weighted_occurs`: the regimes of a changing validator set occur, for Goldilocks with any quorum
rule and any mechanism. The runs are those of a fixed set (`Shape.occurs_of_quiet`): the only
transaction is `0`, which is no request, so every table that tests a block still has the weights of
genesis, and one validator at most is faulty.

`weighted_badProposer`: the healthy regime also occurs with a faulty proposer in every window.

These runs show that the regimes are not empty. That changes happen is a separate claim
(`ChangesOccur`). In the outage runs no message is late. -/

namespace Consensus.Goldilocks.DynastyRule
open Model TableRule AsChainShape Shape

section Run
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {K : Advert} {M : Mechanism} {N : Host F (pubOf E)} {rho : Model.Run F E}

/-- Transaction `0` is no request. -/
private theorem decode_zero (n : Nat) : Valset.Request.decode n 0 = none := by
  unfold Valset.Request.decode
  rw [Nat.unpair_zero]
  rfl

omit [DecidableEq V] in
/-- Without a request, every table is the genesis table. -/
private theorem tables_genesis {c : List (FG.FGBlock N.P.n)} (h : ∀ x ∈ txs c, x = 0) :
    ∀ H ∈ tablesOf M N c, H = [] := by
  have hr : requests c = [] := by
    unfold requests
    refine List.filter_eq_nil_iff.2 fun x hx => ?_
    rw [h x hx, decode_zero]
    exact Bool.false_ne_true
  intro H hH
  unfold tablesOf Mechanism.tables at hH
  split at hH
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hH
    exact (congrArg (List.take k) hr).trans List.take_nil
  · cases hH

omit [DecidableEq V] in
/-- At genesis the weight of a set is its size. -/
private theorem weightIn_genesis (X : Finset V) : weightIn rho [] X = X.card := by
  unfold weightIn mass
  exact (Finset.sum_congr rfl fun _ _ => rfl).trans (Finset.card_eq_sum_ones X).symm

/-- What a quiet run gives: the accepted chains carry only transaction `0`. -/
private def OnlyZero (N : Host F (pubOf E)) (rho : Model.Run F E) : Prop :=
  ∀ v i c, HonestCut rho v i → Accepted (nodeAt N rho v i) c → ∀ x ∈ txs c, x = 0

private theorem genesis_of_first (h : OnlyZero N rho) {v i c b} (hf : FirstAccepts N rho v i c b) :
    ∀ H ∈ tablesOf M N c, H = [] :=
  tables_genesis fun x hx => h v (i + 1) _ hf.1 hf.2.1 x (by
    unfold txs
    rw [List.flatMap_append]
    exact List.mem_append_left _ hx)

private theorem faulty_card (h : Quiet rho) (t : Time) : (rho.faultyAt t).card ≤ 1 := by
  obtain ⟨z, hz⟩ := h.faulty
  exact (Finset.card_le_card (hz t)).trans (Finset.card_singleton z).le

private theorem quiet_faultsBelow (h : OnlyZero N rho) (hq : Quiet rho)
    (hn : 1 < K.params.β * Fintype.card V) (h0 : 0 < Fintype.card V) :
    FaultsBelow K M N rho := by
  intro v i c b hf H hH
  rw [genesis_of_first h hf H hH, weightIn_genesis, weightIn_genesis, Finset.card_univ]
  refine ⟨h0, lt_of_le_of_lt ?_ hn⟩
  exact_mod_cast faulty_card hq _

private theorem quiet_noFaultyQuorum (h : OnlyZero N rho) (hq : Quiet rho)
    (hn : 2 ≤ Fintype.card V) : NoFaultyQuorum M N rho := by
  intro v i c b hf
  rcases h0 : tablesOf M N c with _ | ⟨H, Ts⟩
  · exact Or.inl rfl
  refine Or.inr ⟨H, List.mem_cons_self, Or.inr ?_⟩
  rw [genesis_of_first (M := M) h hf H (h0 ▸ List.mem_cons_self), weightIn_genesis,
    weightIn_genesis, Finset.card_univ]
  have := faulty_card hq (rho.cutTime (i + 1))
  omega

end Run

private theorem quiet_onlyZero {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (hn : 1 ≤ (pubOf E).n) {rho : Model.Run (compiled (goldilocks S)) E} (hq : Quiet rho)
    (hv : rho.ExecutionValid) : OnlyZero (compiledHost S (pubOf E) hn) rho :=
  fun v i c hi ha x hx => by
    obtain ⟨w, t, h⟩ := compiled_submitted rho hn hv hq.causal hq.relay hi ha x hx
    exact hq.submit w t x h

/-- **The weighted regimes occur** wherever there is room, for every mechanism. -/
theorem weighted_occurs (S : Setup) (A : ContractAssumptions S) (M : Mechanism) (V : Type)
    [Fintype V] [DecidableEq V] (hr : (goldilocksAdvert A).params.Room (Fintype.card V)) :
    let L := goldilocksLeaders S
    let K := goldilocksAdvert A
    Occurs L K (weighted L K M (goldilocksHost S)) V := by
  intro L K
  refine of_compiled_led S (p := fun F L N => Occurs L K (weighted L K M N) V) ?_
  have ha : K.params.Admissible := Obligations.meetsObligations_admissible S A
  have h1 : 1 < K.params.β * Fintype.card V := by
    have := ha.β_range.1
    have := hr.2.1
    linarith
  have h2 : 2 ≤ Fintype.card V := by
    have := Shape.three_le K.contract V ha hr
    omega
  exact occurs_of_quiet (goldilocks S) (shapeLeaders_observes S) ha
    (Obligations.meetsObligations_progressFits S A)
    (Obligations.meetsObligations_progressTolerant S A) V (shapeLeaders_progress S V) hr
    (fun rho g q hv _ h => ⟨(TableRule.healthy_iff.1 h).2, fun hn =>
      quiet_faultsBelow (quiet_onlyZero hn q hv) q h1 (by omega)⟩)
    (fun rho q hv _ h => ⟨h, fun hn => quiet_noFaultyQuorum (quiet_onlyZero hn q hv) q h2⟩)
    (fun rho T b₀ b₁ q hv _ h =>
      ⟨h, fun hn => quiet_noFaultyQuorum (quiet_onlyZero hn q hv) q h2⟩)

/-- **Liveness needs no honest proposer in every slot**, for every mechanism: at some index, a clean
healthy run in the weighted regime has a faulty proposer in every `gap` consecutive slots, while the
leader pattern of `cap` recurs, a transaction is owed, and one whole window of the pattern lies
between the first ready time and the horizon. -/
theorem weighted_badProposer (S : Setup) (A : ContractAssumptions S) (M : Mechanism) (V : Type)
    [Fintype V] [DecidableEq V] (hr : (goldilocksAdvert A).params.Room (Fintype.card V))
    (cap : Capability) (Δ ΔF g : Time) (h₁ : 1 < Δ) (h₂ : 1 < ΔF)
    (h₃ : ΔF ≤ ((goldilocksAdvert A).params.fgDelay : Time) * Δ) :
    let L := goldilocksLeaders S
    let K := goldilocksAdvert A
    ∃ (i : K.Idx) (E : Env V) (rho : Model.Run (goldilocksFamily S) E),
      CleanAt Δ ΔF rho ∧ StaticFaults rho.point ∧
      HealthyLed L K (weighted L K M (goldilocksHost S)) rho cap i g ∧
      rho.point.TxLiveActive (delays rho K.params.catchUp) (healFrom K rho cap i g)
        (delays rho (K.params.latency cap i)) ∧
      readyFrom K rho g + ((K.progress cap i).len : Time) * (L.grid (pubOf E)).slotLen ≤
        rho.horizon ∧
      ∀ a : Blocks.Slot, ∃ s, a ≤ s ∧ s < a + ((K.progress cap i).gap : Nat) ∧
        (rho.sel (L.role (pubOf E) s)).Nonempty ∧
          ∀ k ∈ rho.sel (L.role (pubOf E) s), rho.key k ∈ rho.faultyAt 0 := by
  intro L K
  refine of_compiled_led S (p := fun F L N => ∃ (i : K.Idx) (E : Env V) (rho : Model.Run F E),
    CleanAt Δ ΔF rho ∧ StaticFaults rho.point ∧ HealthyLed L K (weighted L K M N) rho cap i g ∧
    rho.point.TxLiveActive (delays rho K.params.catchUp) (healFrom K rho cap i g)
      (delays rho (K.params.latency cap i)) ∧
    readyFrom K rho g + ((K.progress cap i).len : Time) * (L.grid (pubOf E)).slotLen ≤
      rho.horizon ∧
    ∀ a : Blocks.Slot, ∃ s, a ≤ s ∧ s < a + ((K.progress cap i).gap : Nat) ∧
      (rho.sel (L.role (pubOf E) s)).Nonempty ∧
        ∀ k ∈ rho.sel (L.role (pubOf E) s), rho.key k ∈ rho.faultyAt 0) ?_
  have ha : K.params.Admissible := Obligations.meetsObligations_admissible S A
  have h1 : 1 < K.params.β * Fintype.card V := by
    have := ha.β_range.1
    have := hr.2.1
    linarith
  obtain ⟨i, ⟨E, rho⟩, q, ⟨⟨hv, hc, hst⟩, hA, hF⟩, ⟨he, hs, hp, hl⟩, hact, hbad⟩ :=
    quiet_badProposer (goldilocks S) K.contract V ha hr
      (Obligations.meetsObligations_progressFits S A)
      (Obligations.meetsObligations_progressTolerant S A) cap (by cases cap <;> rfl) Δ ΔF g h₁ h₂ h₃
  rw [← shapeLeaders_progress S V] at hs hp
  refine ⟨i, E, rho, ⟨hA, hF, hv, hc⟩, hst, ⟨(sysOf_eagerFrom_iff rho g).1 he,
    ⟨(TableRule.healthy_iff.1 ((healthy_iff (shapeLeaders_observes S) rho g).1 hs)).2, fun hn =>
      quiet_faultsBelow (quiet_onlyZero hn q hv) q h1 (by omega)⟩, hp⟩, hl, ?_, ?_⟩
  · rw [shapeLeaders_grid]
    have h0 : 0 ≤ readyFrom K rho g := by
      have := le_max_right g 0
      have : 0 ≤ delays rho K.params.catchUp := mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le
      unfold readyFrom
      linarith
    refine le_trans (add_le_add_left (le_max_left _ 0) _) ?_
    exact hact
  · rw [shapeLeaders_role]
    exact hbad

end Consensus.Goldilocks.DynastyRule
end
