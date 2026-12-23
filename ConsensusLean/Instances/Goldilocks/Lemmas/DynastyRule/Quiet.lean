module
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Statement
public import ConsensusLean.Proofs.RegimesRealizable.Main

public section

/-! # Quiet runs are within the weight bounds, for every host

On a quiet run (`Shape.Quiet`) the only transaction is `0`, which is no request, so every table that
tests a block still has the weights of genesis, and one validator at most is faulty. The regimes of
a fixed set on such runs are then the weighted ones, for every mechanism. -/

namespace Consensus.Goldilocks.TableRule
open Model Shape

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
def OnlyZero (N : Host F (pubOf E)) (rho : Model.Run F E) : Prop :=
  ∀ v i c, HonestCut rho v i → Accepted (nodeAt N rho v i) c → ∀ x ∈ txs c, x = 0

theorem onlyZero_of_submitted (hq : Quiet rho)
    (h : ∀ v i c, HonestCut rho v i → Accepted (nodeAt N rho v i) c →
      ∀ x ∈ txs c, ∃ w t, x ∈ rho.submit w t) : OnlyZero N rho := fun v i c hi ha x hx => by
  obtain ⟨w, t, hw⟩ := h v i c hi ha x hx
  exact hq.submit w t x hw

private theorem genesis_of_first (h : OnlyZero N rho) {v i c b} (hf : FirstAccepts N rho v i c b) :
    ∀ H ∈ tablesOf M N c, H = [] :=
  tables_genesis fun x hx => h v (i + 1) _ hf.1 hf.2.1 x (by
    unfold txs
    rw [List.flatMap_append]
    exact List.mem_append_left _ hx)

private theorem faulty_card (h : Quiet rho) (t : Time) : (rho.faultyAt t).card ≤ 1 := by
  obtain ⟨z, hz⟩ := h.faulty
  exact (Finset.card_le_card (hz t)).trans (Finset.card_singleton z).le

/-- A quiet run is within the weight bound of every mechanism. -/
theorem quiet_faultsBelow (h : OnlyZero N rho) (hq : Quiet rho)
    (hn : 1 < K.params.β * Fintype.card V) (h0 : 0 < Fintype.card V) :
    FaultsBelow K M N rho := by
  intro v i c b hf H hH
  rw [genesis_of_first h hf H hH, weightIn_genesis, weightIn_genesis, Finset.card_univ]
  refine ⟨h0, lt_of_le_of_lt ?_ hn⟩
  exact_mod_cast faulty_card hq _

/-- On a quiet run the faulty are no quorum of a table. -/
theorem quiet_noFaultyQuorum (h : OnlyZero N rho) (hq : Quiet rho)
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

end Consensus.Goldilocks.TableRule
end
