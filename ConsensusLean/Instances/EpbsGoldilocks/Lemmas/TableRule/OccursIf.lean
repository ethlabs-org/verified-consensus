module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Calm
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.LeaderFacts
public import ConsensusLean.Instances.EpbsGoldilocks.TableHost
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Statement
public import ConsensusLean.Instances.Goldilocks.TableRule.View
public import ConsensusLean.Proofs.RegimesRealizable.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.GoodSlotsOccur
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Steady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Link
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Examples
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Quiet
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Requests
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The weighted regimes occur for ePBS, if the protocol works on them

`epbs_weighted_occurs_if`: the regimes of a changing validator set occur, for ePBS with any
mechanism. The runs are the quiet ones of a fixed set (`Correct.realizable_quiet`,
`Correct.outagesOccur_if`), on which no block asks for a change. `epbs_goodSlotsOccur_if`: good
slots occur at those regimes. What they need of the protocol is a hypothesis, so any proof of it
will do. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks Goldilocks.TableRule

/-- **The weighted regimes occur** wherever there is room, for every mechanism, if transactions get
in on steady runs. -/
theorem epbs_weighted_occurs_if (ep : EpbsParams) (M : Mechanism) (V : Type) [Fintype V]
    [DecidableEq V] (hr : (epbsAdvert ep).params.Room (Fintype.card V))
    (live : ∀ {E : Env V} (hn : 1 ≤ (pubOf E).n) (rho : Model.Run (epbsFamily ep) E),
      rho.ExecutionValid → ¬ rho.HashCollision → NoFaultyQuorum M (epbsHost ep (pubOf E) hn) rho →
      Outages.Steady (committeeSeats ep) rho → Sleepy (epbsAdvert ep) rho →
      (∀ cap i, LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap i 0 rho.horizon) →
        (reads rho).TxLive (delays rho (epbsAdvert ep).params.catchUp) .confirmed 0
          (delays rho (4 * ((1 : ℕ+) : Nat) + 12))) :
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
    (Correct.outagesOccur_if hr
      (fun rho hv hc q steady hs led cap g hcap hg _ => by
        have h := live (by change 1 ≤ Fintype.card V; omega) rho hv hc
          (quiet_noFaultyQuorum (zero ⟨hv, q rfl⟩ (by omega)) (q rfl) (by omega)) steady hs led
        cases cap <;> first | exact absurd rfl hcap | (obtain rfl := Option.some.inj hg; exact h))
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

/-- **Good slots occur at the regimes of a changing set**, for every mechanism, whatever
the one transaction asks for, if the nodes follow the blocks of honest proposers. -/
theorem epbs_goodSlotsOccur_if (ep : EpbsParams) (M : Mechanism) (V : Type) [Fintype V]
    [DecidableEq V] (hr : (epbsAdvert ep).params.Room (Fintype.card V))
    (follow : ∀ {E : Env V} (hn : 1 ≤ (pubOf E).n) (rho : Model.Run (epbsFamily ep) E),
      rho.ExecutionValid → ¬ rho.HashCollision → NoFaultyQuorum M (epbsHost ep (pubOf E) hn) rho →
      Sleepy (epbsAdvert ep) rho → (∀ v t, E.awake v t = true) →
      ∀ i B, HonestProposal (⟨E, rho⟩ : (epbsSystem ep V).Run) i B →
        4 * E.ΔAC * (B.slot : Time) + 5 * E.ΔAC ≤ rho.horizon →
          Followed (⟨E, rho⟩ : (epbsSystem ep V).Run) rho.horizon B) :
    GoodSlotsOccur ep (Dynamic.regimes (epbsAdvert ep) (views M (epbsHost ep))) V := by
  have h5 := Correct.room_population hr
  have hn : 1 ≤ Fintype.card V := by omega
  refine goodSlotsOccur_if hr fun {E rho x} hΔ A only => ?_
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
  exact ⟨follow hn rho A.valid A.clean quorum A.sleepy A.awake,
    (regimes_sleepy hn).2 ⟨A.sleepy, fun _ => quorum⟩,
    (regimes_healthy hn).2 ⟨service_of_awake A hΔ, fun _ => below⟩⟩

end Consensus.EpbsGoldilocks
end
