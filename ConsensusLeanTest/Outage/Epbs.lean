module
public import ConsensusLeanTest.Outage.Run
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ReadSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.Causal
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # ePBS: an outage with late messages and a transaction at stake

`epbs_lateOutage` is a run in the outage regime of `EpbsCorrect`. The beacon block of an honest
proposer does not reach another honest node, awake throughout, before the outage ends, and a node
read a transaction as stable just before the outage. In `epbs_lateOutage_growth` the reader of
that transaction is compromised later. `Run` says what these runs show and what they do not.

The construction is shared. It uses two facts of the protocol: a ready proposer releases its block
at the start of its slot and at no other time (`LeadersSend`), and every transaction that
a node reads is in a block that it has seen, or in the payload of the bid that the block carries
(`ReadsLeaders`). -/

namespace Consensus.EpbsGoldilocks
open Model Family FGProjection FGProjection.Calls FGProjection.RunCuts Outages

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

private theorem leadersSend : LeadersSend (epbsLeaders ep) (epbsAdvert ep) V := by
  intro E rho hv hc n k hn hk t h0 hh hr
  have ht : t = 4 * E.ΔAC * n := by
    change (n : Int) * (4 * E.ΔAC) = 4 * E.ΔAC * (n : Int)
    ring
  change rho.sel (Role.proposer n) = {k} at hk
  obtain ⟨i, B, ⟨he, o, ho, it, hm, ha, -⟩, hp, hs, -⟩ :=
    ready_proposer_proposes (r := ⟨E, rho⟩) hv hn (k := k) (by
      change k ∈ rho.sel (Role.proposer n)
      rw [hk]; exact Finset.mem_singleton_self k) (by rw [← ht]; exact ⟨h0, hh, hr⟩)
  rw [hp, hs] at ha he
  refine ⟨o, ⟨i, Or.inl (ht ▸ he), ho⟩, ?_, ?_, fun s hs' => ?_⟩
  · obtain ⟨auth, msg, cs⟩ := o
    change auth = _ at ha
    subst ha
    rfl
  · obtain ⟨auth, msg, cs⟩ := o
    change auth = _ at ha
    change msg = _ at hm
    subst ha hm
    rintro ⟨a, h, -⟩
    cases h
  · rw [ht]
    exact (released_proposer_item_tick (r := ⟨E, rho⟩) hs' hm ha).2.1

private theorem readsLeaders : ReadsLeaders (epbsLeaders ep) V := by
  intro E rho hv hcau g v i hi hh x hx
  obtain ⟨o, ho, k, s, ha, d, -, hod, -, u, hu, hsent⟩ := read_source rho hx
  have hsg : rho.signerOf o = some (rho.key k) := by
    obtain ⟨auth, msg, cs⟩ := o
    change auth = _ at ha
    subst ha
    rfl
  obtain ⟨j, t, -, hr⟩ := rho.released_of_causal hcau ⟨v, i, hi, hh, ho⟩ hsg
  refine ⟨o, ho, s, k, rho.authorized_iff.1 (rho.releasesAt_authorized j _ hr) _
    (Obj.Contains.refl _) _ _ ha, hsg, fun t ⟨j, hse, hr⟩ => ?_⟩
  -- what the block carries was released by then
  obtain ⟨j', t', hj', hse', hr'⟩ := Run.signedBefore_iff.1 (Run.safeBefore_iff.1
    ((rho.causal_safe hcau j).2 o hr) d hod) u hu
  obtain ⟨z, h0, hz, hx⟩ := mem_mempool (hsent j' t' hse' hr')
  refine ⟨u, z, h0, hz.trans ?_, hx⟩
  rw [← sendsAt_time rho hse', ← sendsAt_time rho hse]
  exact evTime_mono rho hv (Nat.lt_succ_iff.1 hj')

omit [DecidableEq V] in
private theorem canLead (E : Env V) : CanLead (epbsLeaders ep) (pubOf E) := by
  classical
  obtain ⟨C, hC⟩ := SelSpec.admits_exists (.sized ep.headSeats : SelSpec (Fintype.card V))
  refine ⟨C, fun q => ?_⟩
  obtain ⟨sel, h, hp, hs⟩ := Correct.witness_selection (ep := ep) E C hC q
  exact ⟨sel, h, hp, fun t => Finset.map_injective (Fintype.equivFin V).symm.toEmbedding
    (hs (Fintype.equivFin V).symm t)⟩

private theorem admissible : (epbsAdvert ep).params.Admissible := by
  have := ep.two_le_k
  exact {
    catchUp_pos := by change 1 ≤ 19; decide
    θ_range := by change (0 : ℚ) ≤ 1 / 2 ∧ (1 / 2 : ℚ) < 1; norm_num
    β_range := by change (0 : ℚ) < 1 / 3 ∧ (0 : ℚ) < 1 / 2; norm_num
    α_range := by change (1 / 3 : ℚ) ≤ 1 / 3 ∧ (1 / 3 : ℚ) ≤ 1; norm_num
    budget_pos := by change 1 ≤ 4 * ep.k - 5; omega }

/-- With an outage budget of 15 delays or more (`k ≥ 5`) a transaction can be read as available
within the outage, if there were none. -/
private theorem budget_covers (hk : 5 ≤ ep.k) :
    ∃ i, (epbsAdvert ep).params.latency .available i + 2 ≤ (epbsAdvert ep).params.budget := by
  refine ⟨(1 : ℕ+), ?_⟩
  change 4 * 1 + 6 + 2 ≤ 4 * ep.k - 5
  omega

variable (ep) (hq : ∀ gp, ep.quorum gp = .stock gp.n gp.hn) (V : Type) [Fintype V] [DecidableEq V]
  (hr : (epbsAdvert ep).params.Room (Fintype.card V)) {Δ : Time} (hΔ : 1 < Δ) (k : Nat)
include hq hr hΔ

/-- **An ePBS outage with late messages and a transaction at stake**, at every delay above 1 and
armed as late as wished. At `ep.k ≥ 5` the outage is also noticed: without it, another node reads a
transaction as available that it does not read. -/
theorem epbs_lateOutage :
    ∃ (E : Env V) (rho : Model.Run (epbsFamily ep) E) (T b₀ b₁ : Time) (u : V),
      StaticFaults rho.point ∧ (k : Time) * Δ ≤ T ∧
      LateOutage (epbsLeaders ep) (epbsAdvert ep) Δ rho T b₀ b₁ u ∧
      (5 ≤ ep.k → Noticed (epbsLeaders ep) (epbsAdvert ep) rho b₀ b₁) := by
  have : ep.Stock := ⟨hq⟩
  have hz : (0 : Tx) ∉ [1] := by simp
  have h5 := Correct.room_population (ep := ep) hr
  obtain ⟨E, rho, T, b₀, b₁, u, hs, hT, h, -, h'⟩ := exists_lateOutage admissible hr (by omega)
    (Correct.sleepyCorrect.liveOn V [1]) leadersSend readsLeaders canLead rfl rfl hz hΔ k
  exact ⟨E, rho, T, b₀, b₁, u, hs, hT, h,
    fun hk => h' (List.mem_singleton_self 1) (budget_covers hk)⟩

/-- **The same with growing faults**: the reader `u` is compromised at `κ`, after it read the
transaction, and another node is ready after both that and the recovery point. -/
theorem epbs_lateOutage_growth :
    ∃ (E : Env V) (rho : Model.Run (epbsFamily ep) E) (T b₀ b₁ : Time) (u : V) (κ : Time),
      (k : Time) * Δ ≤ T ∧ LateOutage (epbsLeaders ep) (epbsAdvert ep) Δ rho T b₀ b₁ u ∧ T < κ ∧
      u ∈ rho.point.faultyAt κ ∧
      ∃ w t, b₁ + delays rho (epbsAdvert ep).params.recovery ≤ t ∧ κ ≤ t ∧ t ≤ rho.horizon ∧
        rho.point.Ready (delays rho (epbsAdvert ep).params.catchUp) w t := by
  have : ep.Stock := ⟨hq⟩
  have hz : (0 : Tx) ∉ [1] := by simp
  have h5 := Correct.room_population (ep := ep) hr
  obtain ⟨E, rho, T, b₀, b₁, u, κ, hT, h, hκ, huf, -, hw⟩ :=
    exists_lateOutage_growth admissible hr (by omega) (Correct.sleepyCorrect.liveOn V [1])
      leadersSend readsLeaders canLead rfl rfl hz hΔ k
  exact ⟨E, rho, T, b₀, b₁, u, κ, hT, h, hκ, huf, hw⟩

end Consensus.EpbsGoldilocks
end
