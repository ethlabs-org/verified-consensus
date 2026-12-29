module
public import ConsensusLeanLayers.Slots.EpbsProposing
public import ConsensusLeanLayers.Slots.EpbsQuorum
import ConsensusLeanLayers.Slots.EpbsBlocks
import ConsensusLeanLayers.Slots.EpbsReady
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.FinalAnc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Proposes
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Lemmas.Model.Laws
import Mathlib.Tactic.Ring
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Honest
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # When a leader proposes, those then honest are enough

`honest_enough`: the validators who are honest when an honest leader proposes are a quorum for the
next block of the chain on which it builds (`QuorumFacts.pass`). The library has this for a leader
who is still honest a delay later (`HealthyFor.honest_quorum`). On paper a leader is honest when it
proposes, and that is enough: its block is accepted in the first call of its tick. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Chain Epbs TodayEpbs FGProjection.RunCuts FGProjection.Calls

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

section First
variable {hn : 1 ≤ (Model.pubOf r.1).n}

omit [Nonempty V] in
/-- A node has what it accepted in an event before. -/
private theorem held_of_accept (hc : Faithful r) {y : Fin (Fintype.card V)} {i m : Nat} {u : Time} (hi : i ≤ r.2.events.length) (h0 : 0 ≤ u) (hq : ∀ q < offs r.2 hn i, (runTrace r.2 hn).time q ≤ u) (hy : y ∈ honestAt r.2 u)
    (hm : m < offs r.2 hn i) {X : Beacon (Fintype.card V)} (hX : (runTrace r.2 hn).AcceptAt y m X) : X ∈ (r.2.stateBefore i (r.2.key y)).st.node.fg.tree := by
  have hs := (fgLocalRun r hn hc.exec hc.digests).upTo h0
  obtain ⟨-, -, -, -, -, -, h, -⟩ := Goldilocks.Store.onBlock_fields (Goldilocks.Store.accept_onBlock hs hy ((Goldilocks.Trace.upTo_callAt _).2 ⟨hq m hm, Goldilocks.Compose.projFG_callAt.2 hX⟩))
  have h1 : X ∈ (Goldilocks.FGTrace.store ((runTrace r.2 hn).projFG.upTo u) y (m + 1)).tree := by
    change _ = _
    rw [h, Function.update_self]
  have h2 := Goldilocks.Store.store_tree_mono hs hy hm h1
  have e := store_offs r.2 hn (r.2.key y) hi
  rw [show r.2.ownKey (r.2.key y) = y from r.2.key.symm_apply_apply y] at e
  exact (congrArg (fun s => X ∈ s.tree) ((congrArg Prod.fst (Goldilocks.Trace.upTo_state (runTrace r.2 hn).projFG y hq)).trans e)).mp h2

omit [Nonempty V] in
/-- **A leader accepts its block in the first call of its tick.** -/
private theorem accept_first (hc : Faithful r) {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hpos : 0 < B.slot) :
    ∃ hj : 0 < (calls r.2 hn i).length, (calls r.2 hn i)[0] = .block B true := by
  have hv : r.2.ExecutionValid := hc.exec
  have he := hB.1
  have hh : r.2.point.HonestAt (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot) := hv.honest_only _ (List.mem_of_getElem? he)
  have hp : B.parent.isSome := by
    obtain ⟨-, o, -, it, -, -, hBi⟩ := id hB
    rw [hBi]; rfl
  have hl := (List.getElem?_eq_some_iff.mp he).1
  have hheld := Family.accept_tree (r := r) hv (proposed_own_accept (r := r) hv hc.digests hB hpos).1
  have ht : r.2.cutTime (i + 1) = 4 * r.1.ΔAC * B.slot := by
    simp only [Model.Run.cutTime, he, Model.Event.time]
  have h0 : 0 ≤ 4 * r.1.ΔAC * (B.slot : Time) := (hv.in_horizon _ (List.mem_of_getElem? he)).1
  have hy : B.proposer ∈ honestAt r.2 (4 * r.1.ΔAC * B.slot) := (mem_honestAt r.2).2 hh
  have hq : ∀ q < offs r.2 hn (i + 1), (runTrace r.2 hn).time q ≤ 4 * r.1.ΔAC * B.slot := fun q hq => ht ▸ time_le_of_lt_offs r.2 hn hv hl q hq
  -- it accepted the block in some event so far
  obtain ⟨m, hm, hacc⟩ : ∃ m < offs r.2 hn (i + 1), (runTrace r.2 hn).AcceptAt B.proposer m B := by
    have hs := (fgLocalRun r hn hv hc.digests).upTo h0
    have e := store_offs r.2 hn (r.2.key B.proposer) (i := i + 1) hl
    rw [show r.2.ownKey (r.2.key B.proposer) = B.proposer from r.2.key.symm_apply_apply _] at e
    have h1 : B ∈ (Goldilocks.FGTrace.store ((runTrace r.2 hn).projFG.upTo (4 * r.1.ΔAC * B.slot)) B.proposer (offs r.2 hn (i + 1))).tree :=
      (congrArg (fun s => B ∈ s.tree) ((congrArg Prod.fst (Goldilocks.Trace.upTo_state (runTrace r.2 hn).projFG B.proposer hq)).trans e)).mpr hheld
    rcases Goldilocks.Store.tree_accepted hs hy h1 with h | ⟨m, hm, h⟩
    · rw [h] at hp; cases hp
    · exact ⟨m, hm, Goldilocks.Compose.projFG_callAt.1 ((Goldilocks.Trace.upTo_callAt _).1 h).2⟩
  obtain ⟨-, hlab⟩ := id hacc
  rcases hcut : (cuts r.2 hn)[m]? with _ | ⟨e, j, ℓ⟩
  · rw [label_none hcut] at hlab; cases hlab
  obtain ⟨hel, hj, hme, hℓ⟩ := cuts_inv r.2 hn hcut
  dsimp only at hel hj hme hℓ
  rw [label_of hcut] at hlab
  obtain rfl : ℓ = .block B true := Goldilocks.Cut.fg.inj (Option.some.inj hlab)
  have hei : e ≤ i := by
    by_contra! hlt
    have := offs_mono r.2 hn (show i + 1 ≤ e from hlt)
    omega
  rcases Nat.lt_or_eq_of_le hei with hlt | rfl
  · refine absurd ?_ (not_held_before_tick r.2 hv hp he hh (z := r.2.key B.proposer) (i := e + 1) hlt)
    have hme1 : m < offs r.2 hn (e + 1) := by rw [offs_succ]; omega
    exact held_of_accept (hn := hn) hc (i := e + 1) hel h0 (fun q hq' => hq q (hq'.trans_le (offs_mono r.2 hn (by omega)))) hy hme1 hacc
  · obtain ⟨hj0, -⟩ := own_call_first r.2 hn hv he hh hj hℓ.symm (r.2.key.symm_apply_apply _).symm rfl
    subst hj0
    exact ⟨hj, hℓ.symm⟩

omit [Nonempty V] in
/-- **A block that the run proposes is one that its trace proposes**, at the first call of the tick. -/
private theorem proposesAt (hc : Faithful r) {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hpos : 0 < B.slot) : (runTrace r.2 hn).ProposesAt B.proposer (offs r.2 hn i) B := by
  have he := hB.1
  have hl := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨h0, ha⟩ := accept_first (hn := hn) hc hB hpos
  have hcut := cuts_at r.2 hn hl h0
  rw [Nat.add_zero, ha] at hcut
  refine ⟨⟨⟨true, ?_, label_of hcut⟩, ?_⟩, rfl, ?_⟩
  · rw [node_of hcut, evNode_of r.2 hn he]
    exact r.2.key.symm_apply_apply _
  · rw [pos_of hcut, callPos_tick r.2 he]
    exact Nat.succ_ne_zero _
  · rw [time_of hcut, evTime_of he]
    rfl
end First

/-- **When a leader proposes, those then honest are enough** for the next block of its chain. -/
theorem honest_enough [Ordered r] (hc : Faithful r) {till : Time} (hQ : Quorate r till) (c W η : Time) {s : Nat} (hz : time r (4 * (s + 1)) ≤ till) {p : V} {Q : Proposal V (Spot r)} (hl : (p, Q) ∈ (run r c W η).leaders (s + 1)) {S : Set V}
    (hS : honestBy r (4 * (s + 1)) ⊆ S) : tested Q.parent S := by
  classical
  have hv := hc.exec
  obtain ⟨i, o, it, hev, -, -, hBh, hsl, -, hprop, rfl⟩ := leader_block hc c W η hl
  generalize it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey p) = B at *
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos
  have hpos : 0 < B.slot := by omega
  have he := hprop.1
  have hil := (List.getElem?_eq_some_iff.mp he).1
  have hP := proposesAt (hn := hn) hc hprop hpos
  have ht : (runTrace r.2 hn).time (offs r.2 hn i) = evtTime r i := hP.2.2.trans (evtTime_of_getElem he).symm
  have hh : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := by
    rw [evtTime_of_getElem he]
    exact (show r.2.ExecutionValid from hv).honest_only _ (List.mem_of_getElem? he)
  have hy : B.proposer ∈ honestAt r.2 ((runTrace r.2 hn).time (offs r.2 hn i)) := (mem_honestAt r.2).2 (ht.symm ▸ hh)
  have hs := trace_state (r := r) hn (y := r.2.key B.proposer) hil.le
  rw [show r.2.ownKey (r.2.key B.proposer) = B.proposer from r.2.key.symm_apply_apply _] at hs
  -- the node has the parent before its tick
  obtain ⟨P, hPm, hpar⟩ : ∃ P ∈ (Reads.atCut r (r.2.key B.proposer) i).node.fg.tree, B.parent = some P.root := by
    obtain ⟨hnode, hlab⟩ := (firstAccept_of_proposesAt r.2 hn hv hc.digests hy hP).2.1
    have hs' : (runTrace r.2 hn).projFG.store B.proposer (offs r.2 hn i) = (Reads.atCut r (r.2.key B.proposer) i).node.fg := (congrArg Prod.fst (projFG_state r.2 hn _ _)).trans hs
    have hl : (runTrace r.2 hn).projFG.label (offs r.2 hn i) = some (.block B true) := (Goldilocks.Compose.projFG_callAt.2 ⟨hnode, hlab⟩).2
    rcases fg_exec r.2 hn _ _ hl with ⟨-, h, -⟩ | ⟨h, -⟩
    · rw [show (runTrace r.2 hn).projFG.node (offs r.2 hn i) = B.proposer from hnode] at h
      obtain ⟨pr, -, -, hsome, hpar, -⟩ := Goldilocks.Store.onBlock_fields h
      obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hsome
      have hR := reachable_atCut (r := r) (r.2.key B.proposer) i
      rw [show ((runTrace r.2 hn).projFG.state B.proposer (offs r.2 hn i)).1 = _ from hs'] at hP
      have hr : P.root = pr := Goldilocks.Store.Reachable.blocks_root hR hP
      exact ⟨P, by change _ = _; rw [hr, hP], hpar.trans (hr ▸ rfl)⟩
    · cases h
  have hS' := isStore_atCut hil.le (y := r.2.key B.proposer) (t := evtTime r i) (Family.cutTime_succ_mem hv hil).1 (fun k hk => evtTime_mono hv hk.le hil) hh
  have e : evtTime r i = time r (4 * (s + 1)) := by
    rw [evtTime_of_getElem he, hsl]
    change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) = ((4 * (s + 1) : Nat) : Int) * r.1.ΔAC
    push_cast; ring
  have key := hQ.pass B.proposer (offs r.2 hn i) B P hy (ht.trans_le (e.trans_le hz)) hP (hs.symm ▸ hPm) hpar
  rw [hs, ht] at key
  rw [proposal_eq hc hBh, hpar]
  refine ⟨_, (hS'.chain_eq (sound hc) hPm).symm ▸ key, fun k hk => hS ?_⟩
  have h1 := (mem_honestAt r.2).1 ((@Finset.mem_filter _ _ (_) _ _).1 hk).2
  rw [e] at h1
  exact h1

end Consensus.Layers.Slots.EpbsRun
end
