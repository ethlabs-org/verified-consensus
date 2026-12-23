module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun

/-! # An honest supporter of an optimistic read

The supporters of an optimistic confirmation are pooled after the read's event and seated in the
read's slot committee; with fewer than half of that committee faulty at a time `d`, one of a
three-quarter supporter set is honest at `d`, so emitted at the event or before
(`optimistic_supporter_emitted`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- **An honest supporter of an optimistic read, emitted by its event.** Let a set `S` of
supporters of an optimistic read of event `j` have signers making three quarters of the committee,
with fewer than half of the read's slot committee faulty at a time `d` no earlier than the event.
Some ballot of `S`, honest at `d`, was emitted at `j` or before. -/
theorem optimistic_supporter_mem (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hj : j < r.2.events.length)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j) (hk : q.kind = .optimistic)
    {d : Time} (hjd : r.2.cutTime (j + 1) ≤ d)
    (hFd : 2 * ((r.2.sel (.c1 q.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) d)).card < min (Fintype.card V) ep.headSeats)
    {S : Finset (HeadVote (Fintype.card V))}
    (hS3 : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * (S.image Ballot.signer).card)
    (hSm : ∀ b ∈ S, b ∈ q.heads.support) :
    ∃ b ∈ S, ∃ j', j' ≤ j ∧ EmittedAt r b j' ∧ b.slot = q.slot ∧
      r.2.point.HonestAt (r.2.key b.signer) d := by
  classical
  obtain ⟨-, -, hpool⟩ := AC.optTally_iff.mp (Family.optimistic_event hv _ hq hk)
  have hseat : S.image Ballot.signer ⊆ r.2.sel (.c1 q.slot) := by
    intro k hk'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
    obtain ⟨u, hu, hbs⟩ := hpool b (hSm b hb)
    have := (Compat.seated_iff.mp (Compat.seated_atCut hv _ (j + 1))).2 _ hu
    rwa [hbs] at this
  have hF' : 2 * (r.2.sel (.c1 q.slot) ∩ (r.2.sel (.c1 q.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) d)).card <
      min (Fintype.card V) ep.headSeats := by
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    exact hFd
  obtain ⟨k, hk', hkF⟩ := Compat.half_quorum_honest hseat (by omega) hF'
  have hkd : r.2.point.HonestAt (r.2.key k) d := by
    by_contra h
    exact hkF (Finset.mem_filter.mpr ⟨hseat hk', h⟩)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
  obtain ⟨u, hu, hbs⟩ := hpool b (hSm b hb)
  obtain ⟨j', hj', hbe⟩ := pool_ballot_emitted hv (by omega) hu
    (fun hf => hkd (r.2.point.faultyAt_mono hjd hf))
  exact ⟨b, hb, j', by omega, hbe, hbs, hkd⟩

open Classical in
/-- **An honest supporter of an optimistic confirmation** `x` (`optimistic_supporter_mem`), when
the node is honest after the event: the ballot's target is above `x` in the run. -/
theorem optimistic_supporter_emitted (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hj : j < r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j) (hk : q.kind = .optimistic)
    {d : Time} (hjd : r.2.cutTime (j + 1) ≤ d)
    (hFd : 2 * ((r.2.sel (.c1 q.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) d)).card < min (Fintype.card V) ep.headSeats)
    {x : Node} {S : Finset (HeadVote (Fintype.card V))}
    (hS3 : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * (S.image Ballot.signer).card)
    (hSm : ∀ b ∈ S, b ∈ q.heads.support ∧ Extends q.frame x b.target) :
    ∃ a j', j' ≤ j ∧ EmittedAt r a j' ∧ a.slot = q.slot ∧ RunExtends r x a.target ∧
      a ∈ q.heads.support ∧ r.2.point.HonestAt (r.2.key a.signer) d := by
  obtain ⟨b, hb, j', hj', hbe, hbs, hkd⟩ := optimistic_supporter_mem hv hj hq hk hjd hFd hS3
    fun b hb => (hSm b hb).1
  exact ⟨b, j', hj', hbe, hbs, runExtends_of_tally hv hj hy hq (hSm b hb).2, (hSm b hb).1, hkd⟩

end Consensus.EpbsGoldilocks

end
