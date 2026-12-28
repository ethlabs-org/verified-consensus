module
public import ConsensusLean.Instances.EpbsGoldilocks.TableHost
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Statement
public import ConsensusLean.Instances.Goldilocks.TableRule.View
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Link
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Quiet
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Requests
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.GoodSlots.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Examples
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Proofs.RegimesRealizable.Main

public section

/-! # The weighted regimes occur, for ePBS

`epbs_weighted_occurs`: the regimes of a changing validator set occur, for ePBS with any
mechanism. The runs are the quiet ones of a fixed set (`Correct.realizable_quiet`,
`Correct.outagesOccur`), on which no block asks for a change. That changes happen is a separate
claim (`ChangesOccur`).

`epbs_goodSlotsOccur`: good slots occur at those regimes, also where the transaction at stake is a
request. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks Goldilocks.TableRule

/-- **The weighted regimes occur** wherever there is room, for every mechanism that the node counts
with. -/
theorem epbs_weighted_occurs (ep : EpbsParams) (M : Mechanism) (hS : ep.quorum = M.quorum)
    (V : Type) [Fintype V] [DecidableEq V] (hr : (epbsAdvert ep).params.Room (Fintype.card V)) :
    let L := epbsLeaders ep
    let K := epbsAdvert ep
    Occurs L K (weighted K M (epbsHost ep)) V := by
  intro L K
  have h5 : 5 ≤ Fintype.card V := Correct.room_population hr
  have h1 : 1 < K.params.β * Fintype.card V := by
    have h : (5 : ℚ) ≤ Fintype.card V := by exact_mod_cast h5
    change 1 < (1 / 3 : ℚ) * Fintype.card V
    linarith
  have zero {E : Env V} {rho : Model.Run (epbsFamily ep) E} (h : Correct.QuietRun ep V ⟨E, rho⟩)
      (hn : 1 ≤ Fintype.card V) : OnlyZero (epbsHost ep (pubOf E) hn) rho :=
    onlyZero_of_submitted h.2 fun _ _ _ hi ha x hx =>
      have ⟨w, t, _, h⟩ := epbs_submitted rho hn h.1 h.2.causal h.2.relay hi ha x hx
      ⟨w, t, h⟩
  have real : Realizable ((sysOf epbsSchema (epbsFamily ep) V).withValid (Correct.QuietRun ep V))
      ((L.progress V).withValid (Correct.QuietRun ep V)) K.contract := by
    rw [← Correct.epbsLeaders_progress]
    exact Correct.realizable_quiet hr
  exact occurs_of_realizable_on (fun _ h => h.1) real
    (fun _ _ q _ h => ⟨(TableRule.healthy_iff.1 h).2, fun hn =>
      quiet_faultsBelow (zero q hn) q.2 h1 (by omega)⟩)
    (fun _ q _ h => ⟨h, fun hn => quiet_noFaultyQuorum (zero q hn) q.2 (by omega)⟩)
    (Correct.outagesOccur hr
      (fun hv hc q h => Correct.runSleepy_of_facts (by change 1 ≤ Fintype.card V; omega) hv hc h
        (epbs_faultyFail hS _ _ hv hc
        (quiet_noFaultyQuorum (zero ⟨hv, q⟩ (by omega)) q (by omega)) _))
      fun rho _ _ _ hv _ q h =>
        ⟨h, fun hn => quiet_noFaultyQuorum (zero ⟨hv, q⟩ hn) q (by omega)⟩)

/-- One request, however often it is repeated, leaves somebody with weight. -/
private theorem weight_left {n : Nat} (hn : 2 ≤ n) {H : List Tx} {x : Tx} (h : ∀ y ∈ H, y = x) :
    ∃ o, 0 < Valset.weightsOf n H o := by
  obtain ⟨o, ho⟩ : ∃ o : Fin n, ∀ q, Valset.Request.decode n x = some q → q.owner ≠ o := by
    cases Valset.Request.decode n x with
    | none => exact ⟨⟨0, by omega⟩, fun _ h => by cases h⟩
    | some q =>
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      obtain ⟨o, ho⟩ := exists_ne q.owner
      exact ⟨o, fun _ h => by cases h; exact ho.symm⟩
  refine ⟨o, ?_⟩
  unfold Valset.weightsOf
  suffices ∀ s : Valset.MemberState n, 0 < s.1 o → 0 < (H.foldl (fun s x =>
      match Valset.Request.decode n x with
      | some q => Valset.applyRequest s q
      | none => s) s).1 o from this _ Nat.one_pos
  induction H with
  | nil => exact fun _ h => h
  | cons y H ih =>
    intro s hs
    obtain rfl := h y List.mem_cons_self
    refine ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) _ ?_
    dsimp only
    split
    · rename_i q hq
      unfold Valset.applyRequest
      split_ifs
      · exact hs
      · dsimp only
        rwa [Function.update_of_ne (ho q hq).symm]
    · exact hs

/-- **Good slots occur at the regimes of a changing set**, for every mechanism that the node counts
with, whatever the one transaction asks for. -/
theorem epbs_goodSlotsOccur (ep : EpbsParams) (M : Mechanism) (hS : ep.quorum = M.quorum)
    (V : Type) [Fintype V] [DecidableEq V] (hr : (epbsAdvert ep).params.Room (Fintype.card V)) :
    GoodSlotsOccur ep (Dynamic.regimes (epbsAdvert ep) (views M (epbsHost ep))) V := by
  have h5 := Correct.room_population hr
  have hn : 1 ≤ Fintype.card V := by omega
  refine goodSlotsOccur_of hr fun {E rho x} hΔ A only => ?_
  have none (t : Time) : rho.faultyAt t = ∅ := by rw [A.faulty]; split_ifs <;> rfl
  have zero (H : List Tx) (t : Time) : weightIn rho H (rho.faultyAt t) = 0 := by
    rw [none]; rfl
  have below : FaultsBelow (epbsAdvert ep) M (epbsHost ep (pubOf E) hn) rho := by
    intro v k c b hf H hH
    obtain ⟨o, ho⟩ := weight_left (n := Fintype.card V) (by omega) (H := H) (x := x) fun y hy => by
      obtain ⟨w, t, -, h⟩ := epbs_submitted rho hn A.valid A.causal A.relay hf.1 hf.2.1 y
        (mem_txs_of_requests (requests_append (mem_requests_of_table hH hy)))
      exact only w t y h
    have pos : 0 < weightIn rho H Finset.univ := by
      refine lt_of_lt_of_le ho ?_
      unfold weightIn mass
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (rho.key o)))
      unfold Valset.pull
      rw [Equiv.symm_apply_apply]
    refine ⟨pos, ?_⟩
    rw [zero, Nat.cast_zero]
    exact mul_pos (by change (0 : ℚ) < 1 / 3; norm_num) (by exact_mod_cast pos)
  have quorum : NoFaultyQuorum M (epbsHost ep (pubOf E) hn) rho := by
    intro v k c b hf
    rcases h0 : tablesOf M (epbsHost ep (pubOf E) hn) c with _ | ⟨H, Ts⟩
    · exact .inl rfl
    · refine .inr ⟨H, List.mem_cons_self, .inr ?_⟩
      rw [zero]
      have := (below v k c b hf H (h0 ▸ List.mem_cons_self)).1
      omega
  exact ⟨Correct.runSleepy_of_facts hn A.valid A.clean A.sleepy
      (epbs_faultyFail hS _ hn A.valid A.clean quorum _),
    (regimes_sleepy hn).2 ⟨A.sleepy, fun _ => quorum⟩,
    (regimes_healthy hn).2 ⟨service_of_awake A hΔ, fun _ => below⟩⟩

end Consensus.EpbsGoldilocks
end
