module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.Link
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Protection

public section

/-! # Honest proposals on the run trace

`HonestPass` speaks about the proposals of the run trace (`RunTrace.ProposesAt`). On a valid run
without a hash collision these are the honest proposals of the run (`HonestProposal.proposesAt`),
and the proposer is the first honest node to accept its block (`firstAccept_of_proposesAt`): it
releases the block's item only at the start of the block's slot, and accepts the block in that very
tick, while another node takes the item from that release. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks Goldilocks.TableRule Goldilocks.DynastyRule FGProjection.RunCuts
  FGProjection.Calls

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid)
include hv

/-- **No node holds an honest proposal before the proposer's tick at its slot.** -/
theorem not_held_before_tick {B : Beacon (Fintype.card V)} (hp : B.parent.isSome) {e : Nat}
    (he : rho.events[e]? = some (.tick (rho.key B.proposer) (4 * E.ΔAC * B.slot)))
    (hh : rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot)) {z : V} {i : Nat}
    (hi : i ≤ e) :
    B ∉ (nodeAt (epbsHost ep (pubOf E) hn) rho z i).fg.tree := by
  intro hB
  have hl := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨o, hview, it, hm, ha, -, hs⟩ := epbs_held_seen rho hn hB hp
  have ht : rho.cutTime i ≤ 4 * E.ΔAC * B.slot := by
    have h := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace ⟨E, rho⟩ hv).cutTime_mono i (e + 1)
      (by omega) hl
    change rho.cutTime i ≤ rho.cutTime (e + 1) at h
    simpa only [Model.Run.cutTime, he, Event.time] using h
  obtain ⟨j, hj, t, hsend, hrel⟩ := rho.signed_seen_released hv (hi.trans hl.le) hview
    (fun hf => hh (rho.faultyAt_mono ht hf)) hs
  obtain ⟨-, rfl, he'⟩ := released_proposer_item_tick_at (r := ⟨E, rho⟩) hsend hrel hm ha
  have hj' := (List.getElem?_eq_some_iff.mp he').1
  have := (List.Nodup.getElem_inj_iff hv.nodup (hi := hj') (hj := hl)).mp
    ((List.getElem?_eq_some_iff.mp he').2.trans (List.getElem?_eq_some_iff.mp he).2.symm)
  omega

variable (hc : ¬ rho.HashCollision)
include hc

/-- **The tick that proposes a block accepts it in its first call.** -/
private theorem accept_first {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep ⟨E, rho⟩ i B)
    (hh : rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot)) :
    ∃ hj : 0 < (calls rho hn i).length, (calls rho hn i)[0] = .block B true := by
  have L := epbs_link rho hn hv hc
  obtain ⟨he, o, ho, it, hm, ha, hBi⟩ := id hB
  have hp : B.parent.isSome := by rw [hBi]; rfl
  have hs0 := (released_proposer_item_tick (r := ⟨E, rho⟩) ⟨i, Or.inl he, ho⟩ hm ha).1
  have hl := (List.getElem?_eq_some_iff.mp he).1
  have hheld := Family.accept_tree (r := ⟨E, rho⟩) hv
    (proposed_own_accept (r := ⟨E, rho⟩) hv hc hB hs0).1
  have ht : rho.cutTime (i + 1) = 4 * E.ΔAC * B.slot := by
    simp only [Model.Run.cutTime, he, Event.time]
  have h0 : 0 ≤ 4 * E.ΔAC * (B.slot : Time) := (hv.in_horizon _ (List.mem_of_getElem? he)).1
  have hy : ownOf rho rfl (rho.key B.proposer) ∈ honestAt rho (4 * E.ΔAC * B.slot) :=
    (L.honest _ (hv.in_horizon _ (List.mem_of_getElem? he)).2 _).2 hh
  have hq : ∀ q < offs rho hn (i + 1), (runTrace rho hn).time q ≤ 4 * E.ΔAC * B.slot :=
    fun q hq => ht ▸ L.before (i + 1) hl q hq
  have hX : B ∈ ((runTrace rho hn).state (ownOf rho rfl (rho.key B.proposer))
      (offs rho hn (i + 1))).fg.tree := (congrArg (fun s => B ∈ s.tree) (L.state _ hl _)).mpr hheld
  rcases (L.held h0 hq hy).2.2 B hX with h | ⟨m, hm, hacc⟩
  · rw [h] at hp; cases hp
  obtain ⟨hnode, hlab⟩ := id hacc
  rcases hcut : (cuts rho hn)[m]? with _ | ⟨e, j, ℓ⟩
  · rw [label_none hcut] at hlab; cases hlab
  obtain ⟨hel, hj, hme, hℓ⟩ := cuts_inv rho hn hcut
  dsimp only at hel hj hme hℓ
  rw [label_of hcut] at hlab
  obtain rfl : ℓ = .block B true := Cut.fg.inj (Option.some.inj hlab)
  have hei : e ≤ i := by
    by_contra! hlt
    have := offs_mono rho hn (show i + 1 ≤ e from hlt)
    omega
  rcases Nat.lt_or_eq_of_le hei with hlt | rfl
  · refine absurd ?_ (not_held_before_tick rho hn hv hp he hh (z := rho.key B.proposer)
      (i := e + 1) hlt)
    have hme1 : m < offs rho hn (e + 1) := by rw [offs_succ]; omega
    have := L.held_of_accept h0 (fun q hq' => hq q (hq'.trans_le (offs_mono rho hn (by omega)))) hy
      hme1 hacc
    exact (congrArg (fun s => B ∈ s.tree) (L.state _ hel _)).mp this
  · obtain ⟨hj0, -⟩ := own_call_first rho hn hv he hh hj hℓ.symm
      (rho.key.symm_apply_apply _).symm rfl
    subst hj0
    exact ⟨hj, hℓ.symm⟩

/-- **The proposer is the first honest node to accept its proposal.** -/
theorem firstAccept_of_proposesAt {y : Fin (pubOf E).n} {k : Nat} {X : Beacon (Fintype.card V)}
    (hy : y ∈ honestAt rho ((runTrace rho hn).time k)) (hX : (runTrace rho hn).ProposesAt y k X) :
    (runTrace rho hn).FirstAcceptAt (honestAt rho) y k X := by
  have L := epbs_link rho hn hv hc
  obtain ⟨⟨⟨acc, hnode, hlab⟩, -⟩, hXy, hs⟩ := hX
  rcases hcut : (cuts rho hn)[k]? with _ | ⟨e, j, ℓ⟩
  · rw [label_none hcut] at hlab; cases hlab
  obtain ⟨hel, hj, hk, hℓ⟩ := cuts_inv rho hn hcut
  dsimp only at hel hj hk hℓ
  rw [label_of hcut] at hlab
  obtain rfl : ℓ = .block X acc := Cut.fg.inj (Option.some.inj hlab)
  obtain ⟨ev, hev⟩ : ∃ ev, rho.events[e]? = some ev := ⟨_, List.getElem?_eq_getElem hel⟩
  have htime : (runTrace rho hn).time k = ev.time := (time_of hcut).trans (evTime_of hev)
  have hown : rho.ownKey ev.node = y := by rw [← evNode_of rho hn hev, ← node_of hcut]; exact hnode
  have hkey : rho.key X.proposer = ev.node := by
    rw [hXy, ← hown]; exact rho.key.apply_symm_apply _
  have hh : ev.node ∉ rho.faultyAt ev.time := by
    have := (mem_honestAt rho).1 hy
    rwa [htime, ← hown, show rho.key (rho.ownKey ev.node) = ev.node from
      rho.key.apply_symm_apply _] at this
  have hs' : 4 * E.ΔAC * (X.slot : Time) = ev.time := hs.symm.trans htime
  obtain ⟨rfl, ⟨t, ht⟩, -, w, hw, hitem⟩ := own_call_first rho hn hv hev hh hj hℓ.symm
    (hXy.trans hown.symm) hs'
  obtain ⟨i, hm, ha, hXi⟩ := itemOf_iff.1 hitem
  have hev' : rho.events[e]? = some (.tick (rho.key X.proposer) (4 * E.ΔAC * X.slot)) := by
    rw [hev, hkey, hs', ht]; rfl
  have hh' : rho.point.HonestAt (rho.key X.proposer) (4 * E.ΔAC * X.slot) := by
    rw [hkey, hs']; exact hh
  obtain ⟨h0, ha0⟩ := accept_first rho hn hv hc ⟨hev', w, hw, i, hm, ha, hXi⟩ hh'
  obtain rfl : acc = true := by
    have := hℓ.trans ha0
    cases this; rfl
  refine ⟨hy, ⟨hnode, (label_of hcut)⟩, fun m hm z hz hzX => ?_⟩
  obtain ⟨-, hlab'⟩ := id hzX
  rcases hcut' : (cuts rho hn)[m]? with _ | ⟨e', j', ℓ'⟩
  · rw [label_none hcut'] at hlab'; cases hlab'
  obtain ⟨hel', hj', hm', -⟩ := cuts_inv rho hn hcut'
  dsimp only at hel' hj' hm'
  have hee : e' < e := by
    by_contra! hle
    have := offs_mono rho hn hle
    omega
  have hme : m < offs rho hn (e' + 1) := by rw [offs_succ]; omega
  have hz' : ownOf rho rfl (rho.key z) = z := (ownOf_rfl rho _).trans (rho.key.symm_apply_apply z)
  have hq : ∀ q < offs rho hn (e' + 1), (runTrace rho hn).time q ≤ (runTrace rho hn).time m := by
    intro q hq
    have h1 := L.before (e' + 1) hel' q hq
    obtain ⟨ev', hev'⟩ : ∃ ev, rho.events[e']? = some ev := ⟨_, List.getElem?_eq_getElem hel'⟩
    rw [time_of hcut', evTime_of hev']
    simpa only [Model.Run.cutTime, hev'] using h1
  have h1 := L.held_of_accept (L.local_.time_nonneg m) hq hz hme hzX
  refine not_held_before_tick rho hn hv (by rw [hXi]; rfl) hev' hh' (z := rho.key z)
    (i := e' + 1) hee ((congrArg (fun s => X ∈ s.tree) (L.state _ hel' _)).mp ?_)
  exact (congrArg (fun y => X ∈ ((runTrace rho hn).state y (offs rho hn (e' + 1))).fg.tree)
    hz').mpr h1

/-- **An honest proposal of the run is one of the trace**, at the first call of its tick. -/
theorem HonestProposal.proposesAt {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal (ep := ep) ⟨E, rho⟩ i B) :
    (runTrace rho hn).ProposesAt B.proposer (offs rho hn i) B := by
  have he := hB.1.1
  have hl := (List.getElem?_eq_some_iff.mp he).1
  have hh : rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot) := fun hf =>
    hB.2 (rho.faultyAt_mono (le_add_of_nonneg_right E.ΔAC_pos.le) hf)
  obtain ⟨h0, ha⟩ := accept_first rho hn hv hc hB.1 hh
  have hcut := cuts_at rho hn hl h0
  rw [Nat.add_zero, ha] at hcut
  refine ⟨⟨⟨true, ?_, label_of hcut⟩, ?_⟩, rfl, ?_⟩
  · rw [node_of hcut, evNode_of rho hn he]
    exact rho.key.symm_apply_apply _
  · rw [pos_of hcut, callPos_tick rho he]
    exact Nat.succ_ne_zero _
  · rw [time_of hcut, evTime_of he]
    rfl

end Consensus.EpbsGoldilocks
end
