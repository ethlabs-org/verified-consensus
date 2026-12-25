module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.FinalAnc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Honest

public section

/-! # Honest proposals on the run trace

`HonestPass` speaks about the proposals of the run trace (`RunTrace.ProposesAt`). On a valid run
without a hash collision these are the honest proposals of the run (`HonestProposal.proposesAt`),
and the proposer is the first honest node to accept its block (`firstAccept_of_proposesAt`): it
releases the block's item only at the start of the block's slot, and accepts the block in that very
tick, while another node takes the item from that release. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks FGProjection.RunCuts FGProjection.Calls

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid)
include hv

/-- **No node holds an honest proposal before the proposer's tick at its slot.** -/
theorem not_held_before_tick {B : Beacon (Fintype.card V)} (hp : B.parent.isSome) {e : Nat}
    (he : rho.events[e]? = some (.tick (rho.key B.proposer) (4 * E.ΔAC * B.slot)))
    (hh : rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot)) {z : V} {i : Nat}
    (hi : i ≤ e) :
    B ∉ (rho.stateBefore i z).st.node.fg.tree := by
  intro hB
  have hn : 1 ≤ (pubOf E).n := Fin.pos B.proposer
  have hl := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨o, hview, it, hm, ha, -, hs⟩ := block_in_view rho hn hB hp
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

/-- The FG calls of the events before `i` are at times up to the cut `i`. -/
theorem time_le_of_lt_offs {i : Nat} (hi : i ≤ rho.events.length) :
    ∀ k < offs rho hn i, (runTrace rho hn).time k ≤ rho.cutTime i := by
  intro k hk
  have hlen : k < (cuts rho hn).length := by
    rw [cuts_length]; exact hk.trans_le (offs_mono rho hn hi)
  obtain ⟨c, hc⟩ : ∃ c, (cuts rho hn)[k]? = some c := ⟨_, List.getElem?_eq_getElem hlen⟩
  obtain ⟨he, l, hk', -⟩ := cuts_inv rho hn hc
  have hci : c.1 < i := by
    by_contra! hle
    have := offs_mono rho hn hle
    omega
  obtain ⟨ev, hev⟩ : ∃ ev, rho.events[c.1]? = some ev := ⟨_, List.getElem?_eq_getElem he⟩
  rw [time_of hc, evTime_of hev]
  have h := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace ⟨E, rho⟩ hv).cutTime_mono
    (c.1 + 1) i hci hi
  change rho.cutTime (c.1 + 1) ≤ rho.cutTime i at h
  simpa only [Model.Run.cutTime, hev] using h

variable (hc : ¬ rho.HashCollision)
include hc

/-- A node holds every block that it accepted in an earlier event. -/
private theorem held_of_accept {y : Fin (Fintype.card V)} {i m : Nat} {u : Time}
    (hi : i ≤ rho.events.length) (h0 : 0 ≤ u)
    (hq : ∀ q < offs rho hn i, (runTrace rho hn).time q ≤ u) (hy : y ∈ honestAt rho u)
    (hm : m < offs rho hn i) {X : Beacon (Fintype.card V)}
    (hX : (runTrace rho hn).AcceptAt y m X) :
    X ∈ (rho.stateBefore i (rho.key y)).st.node.fg.tree := by
  have hs := (fgLocalRun ⟨E, rho⟩ hn hv hc).upTo h0
  obtain ⟨-, -, -, -, -, -, h, -⟩ := Store.onBlock_fields (Store.accept_onBlock hs hy
    ((Trace.upTo_callAt _).2 ⟨hq m hm, Compose.projFG_callAt.2 hX⟩))
  have h1 : X ∈ (FGTrace.store ((runTrace rho hn).projFG.upTo u) y (m + 1)).tree := by
    change _ = _
    rw [h, Function.update_self]
  have h2 := Store.store_tree_mono hs hy hm h1
  have e := store_offs rho hn (rho.key y) hi
  rw [show rho.ownKey (rho.key y) = y from rho.key.symm_apply_apply y] at e
  exact (congrArg (fun s => X ∈ s.tree)
    ((congrArg Prod.fst (Trace.upTo_state (runTrace rho hn).projFG y hq)).trans e)).mp h2

/-- A node accepted every block that it holds, other than genesis, in an earlier event. -/
private theorem accepted_of_held {v : V} {i : Nat} {u : Time} (hi : i ≤ rho.events.length)
    (h0 : 0 ≤ u) (hq : ∀ q < offs rho hn i, (runTrace rho hn).time q ≤ u)
    (hy : rho.ownKey v ∈ honestAt rho u) {X : Beacon (Fintype.card V)} (hp : X.parent.isSome)
    (hX : X ∈ (rho.stateBefore i v).st.node.fg.tree) :
    ∃ m < offs rho hn i, (runTrace rho hn).AcceptAt (rho.ownKey v) m X := by
  have hs := (fgLocalRun ⟨E, rho⟩ hn hv hc).upTo h0
  have h1 : X ∈ (FGTrace.store ((runTrace rho hn).projFG.upTo u) (rho.ownKey v)
      (offs rho hn i)).tree :=
    (congrArg (fun s => X ∈ s.tree) ((congrArg Prod.fst
      (Trace.upTo_state (runTrace rho hn).projFG (rho.ownKey v) hq)).trans
        (store_offs rho hn v hi))).mpr hX
  rcases Store.tree_accepted hs hy h1 with rfl | ⟨m, hm, h⟩
  · cases hp
  · exact ⟨m, hm, Compose.projFG_callAt.1 ((Trace.upTo_callAt _).1 h).2⟩

/-- **The tick that proposes a block accepts it in its first call.** -/
private theorem accept_first {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep ⟨E, rho⟩ i B)
    (hh : rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot)) :
    ∃ hj : 0 < (calls rho hn i).length, (calls rho hn i)[0] = .block B true := by
  obtain ⟨he, o, ho, it, hm, ha, hBi⟩ := id hB
  have hp : B.parent.isSome := by rw [hBi]; rfl
  have hs0 := (released_proposer_item_tick (r := ⟨E, rho⟩) ⟨i, Or.inl he, ho⟩ hm ha).1
  have hl := (List.getElem?_eq_some_iff.mp he).1
  have hheld := Family.accept_tree (r := ⟨E, rho⟩) hv
    (proposed_own_accept (r := ⟨E, rho⟩) hv hc hB hs0).1
  have ht : rho.cutTime (i + 1) = 4 * E.ΔAC * B.slot := by
    simp only [Model.Run.cutTime, he, Event.time]
  have h0 : 0 ≤ 4 * E.ΔAC * (B.slot : Time) := (hv.in_horizon _ (List.mem_of_getElem? he)).1
  have hown : rho.ownKey (rho.key B.proposer) = B.proposer := rho.key.symm_apply_apply _
  have hy : rho.ownKey (rho.key B.proposer) ∈ honestAt rho (4 * E.ΔAC * B.slot) := by
    rw [mem_honestAt, hown]; exact hh
  have hq : ∀ q < offs rho hn (i + 1), (runTrace rho hn).time q ≤ 4 * E.ΔAC * B.slot :=
    fun q hq => ht ▸ time_le_of_lt_offs rho hn hv hl q hq
  obtain ⟨m, hm, hacc⟩ := accepted_of_held rho hn hv hc (i := i + 1) hl h0 hq hy hp hheld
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
  · refine absurd ?_ (not_held_before_tick rho hv hp he hh (z := rho.key B.proposer)
      (i := e + 1) hlt)
    have hme1 : m < offs rho hn (e + 1) := by rw [offs_succ]; omega
    exact held_of_accept rho hn hv hc (i := e + 1) hel h0
      (fun q hq' => hq q (hq'.trans_le (offs_mono rho hn (by omega)))) (hown ▸ hy) hme1
      (hown ▸ hacc)
  · obtain ⟨hj0, -⟩ := own_call_first rho hn hv he hh hj hℓ.symm
      (rho.key.symm_apply_apply _).symm rfl
    subst hj0
    exact ⟨hj, hℓ.symm⟩

/-- **The proposer is the first honest node to accept its proposal.** -/
theorem firstAccept_of_proposesAt {y : Fin (pubOf E).n} {k : Nat} {X : Beacon (Fintype.card V)}
    (hy : y ∈ honestAt rho ((runTrace rho hn).time k)) (hX : (runTrace rho hn).ProposesAt y k X) :
    (runTrace rho hn).FirstAcceptAt (honestAt rho) y k X := by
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
  have hq : ∀ q < offs rho hn (e' + 1), (runTrace rho hn).time q ≤ (runTrace rho hn).time m := by
    intro q hq
    have h1 := time_le_of_lt_offs rho hn hv hel' q hq
    obtain ⟨ev', hev'⟩ : ∃ ev, rho.events[e']? = some ev := ⟨_, List.getElem?_eq_getElem hel'⟩
    rw [time_of hcut', evTime_of hev']
    simpa only [Model.Run.cutTime, hev'] using h1
  exact not_held_before_tick rho hv (by rw [hXi]; rfl) hev' hh' hee
    (held_of_accept rho hn hv hc (i := e' + 1) hel' (fg_time_nonneg rho hn hv m) hq hz hme hzX)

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
