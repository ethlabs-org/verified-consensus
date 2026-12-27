module
public import ConsensusLeanTest.Layers.Slots.EpbsVoting
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Slots.EpbsHeads
import ConsensusLeanTest.Layers.Slots.EpbsProposals
import ConsensusLeanTest.Layers.Slots.EpbsResults
import ConsensusLeanTest.Layers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import Mathlib.Tactic.Ring

public section

/-! # What an honest ePBS proposer proposes

`proposer_builds` says that an honest proposer builds on its one head and lists the votes that it
has. Like `voter_votes` it holds for any locks from which today's walk and that of the level start
at the same place. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs Goldilocks.AC

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- **The block of an honest proposer**: it signs the block at the start of its slot, and has it itself then. -/
theorem leader_block (hc : Clean r) (c W η : Time) [Ordered r] {p : V} {s : Nat} {Q : Proposal V (Spot r)} (h : (p, Q) ∈ (run r c W η).leaders (s + 1)) :
    ∃ i o it, r.2.events[i]? = some (.tick p (4 * r.1.ΔAC * (s + 1 : Nat))) ∧ o ∈ r.2.releasesAt i ∧ o.msg = .item it ∧
      let B := it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey p)
      B ∈ HonestBlocks r ∧ B.slot = s + 1 ∧ AcceptAt r p i B ∧ Proposed ep r i B ∧ Q = proposal ⟨B.root⟩ := by
  have hv := hc.exec
  obtain ⟨m, b, ⟨-, hh, hrel, τ, cs, o, it, hm, ho, ha, hi, hs⟩, hb, hQ⟩ := h
  change r.2.point.HonestAt p (((4 * (s + 1) : Nat) : Time) * r.1.ΔAC) at hh
  -- the block that the message brings
  have hb : ∃ k τ cs o i, m = .mk (.signed k .localDuty) (.data (.forward τ)) cs ∧ cs.getLast? = some o ∧ o.msg = .item i ∧ Wire.taggedRoot ep.genesisRoot (r.2.hash i) = b := by
    change EpbsToday.brings r m ⟨b, .pending⟩ at hb
    unfold EpbsToday.brings at hb
    rw [ite_eq_right (by simp)] at hb
    exact hb
  obtain ⟨_, _, cs', o', i', hm', ho', hi', hroot⟩ := hb
  dsimp only at hm
  subst hm
  injection hm' with _ _ hcs
  subst hcs
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  obtain rfl : it = i' := by injection hi.symm.trans hi'
  -- it signed the block on its own, at its tick
  obtain ⟨k, hsend, hk⟩ := hrel
  obtain ⟨hkl, hkt⟩ : k < r.2.events.length ∧ evtTime r k = ((4 * (s + 1) : Nat) : Time) * r.1.ΔAC := hsend.elim (fun h => ⟨(List.getElem?_eq_some_iff.1 h).1, evtTime_of_getElem h⟩) fun ⟨_, h⟩ => ⟨(List.getElem?_eq_some_iff.1 h).1, evtTime_of_getElem h⟩
  have hin : Model.Obj.Contains (.mk (.signed (r.2.ownKey p) .localDuty) (.data (.forward τ)) cs) o := .step (List.mem_of_getLast? ho) (.refl _)
  obtain ⟨j, -, t, hs', hr⟩ := Model.Run.signed_seen_released (rho := r.2) hv (i := k + 1) hkl (v := p) (u := p) ((Model.mem_closure_iff _ _).2 ⟨_, r.2.releasesAt_seen hsend hk, hin⟩) (by change r.2.point.HonestAt p (evtTime r k); rw [hkt]; exact hh) (by
    obtain ⟨a, _, _⟩ := o
    change a = _ at ha
    subst ha
    exact congrArg some (r.2.key.apply_symm_apply p))
  obtain ⟨-, rfl, i, he, hoi⟩ := released_proposer_item_tick ⟨j, hs', hr⟩ hi ha
  have hprop : Proposed ep r i (it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey p)) := by
    refine ⟨?_, o, hoi, it, hi, ?_, rfl⟩
    · change r.2.events[i]? = some (.tick (r.2.key (r.2.ownKey p)) (4 * r.1.ΔAC * (it.slot : Nat)))
      rw [hs, show r.2.key (r.2.ownKey p) = p from r.2.key.apply_symm_apply p]; exact he
    · rw [ha]; change _ = Model.Auth.signed (r.2.ownKey p) (Role.proposer it.slot); rw [hs]
  have hacc := (proposed_own_accept hv hc.digests hprop (by change 0 < it.slot; omega)).1
  have hin := Family.accept_tree hv hacc
  rw [show r.2.key (it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey p)).proposer = p from r.2.key.apply_symm_apply p] at hin hacc
  have hil := (List.getElem?_eq_some_iff.1 he).1
  have hpos := (Family.cutTime_succ_mem hv hil).1
  refine ⟨i, o, it, he, hoi, hi, (isStore_atCut hil hpos (fun l hl => evtTime_mono hv (Nat.le_of_lt_succ hl) hil) ?_).sub hin, hs, hacc, hprop, ?_⟩
  · change r.2.point.HonestAt p (evtTime r i)
    rw [evtTime_of_getElem he]
    exact hv.honest_only _ (List.mem_of_getElem? he)
  · exact hQ.trans (congrArg (fun b => proposal ⟨b⟩) hroot.symm)

private theorem views_proposer {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n) {t : Time} {s : Nat} (h : sp.slot t = s + 1) : AC.views sp A Φ t true = A.headView Φ s ⊤ := by
  unfold AC.views
  simp only [h, Nat.succ_ne_zero, dite_false, dite_true, ite_true, Nat.add_sub_cancel]

/-- **An honest proposer builds on its head, and lists the votes that it has** (`Chain.Run.Follows.proposes`). `T` are the locks that bind it. -/
theorem proposer_builds [Ordered r] (c W η : Time) (hc : Clean r) (ho : (honest r).Nonempty) {p : V} {s : Nat} {Q : Proposal V (Spot r)} (hQ : (p, Q) ∈ (run r c W η).leaders (s + 1)) :
    let R := run r c W η
    let m := atTick r p (4 * (s + 1))
    let Φ := m.fg.toFrame
    let L := limitsAt r p (4 * s + 4)
    let t := time r (4 * (s + 1))
    p ∈ R.up s 4 ∧ Q.parent < Q.block ∧ Q.votes = R.look p s 4 (4 * s + 4) ∧
      ∀ (T : Set (Spot r)) (X : Spot r), IsGreatest (insert L.root T) X → nodeOfSpot X = AC.anchor (params r) (AC.unlock (params r) m.ac Φ t (AC.views (params r) m.ac Φ t true) s) Φ t →
        (guide slot Slots.Name.root (TodayEpbs.ready R (mail r)) p L.cross L.stop s Q.votes).IsEnd (insert L.root T) Q.parent := by
  intro R m Φ L t
  have hv := hc.exec
  obtain ⟨i, o, it, he, hoi, hm, hB, hs, -, -, rfl⟩ := leader_block hc c W η hQ
  set B := it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey p) with hBdef
  obtain ⟨hj, -, hpar, hst, hpay, hheads⟩ := proposal_holds hv he hoi hm
  have ht : 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) = t := by change _ = ((4 * (s + 1) : Nat) : Int) * r.1.ΔAC; push_cast; ring
  have hcut : Reads.atCut r p i = Reads.atCut r p (cut r (4 * (s + 1))) := atTick_eq hv (T := 4 * (s + 1)) (by rw [he, ht])
  have hil := (List.getElem?_eq_some_iff.1 he).1
  have hit : evtTime r i = t := (evtTime_of_getElem he).trans ht
  have hhon : r.2.point.HonestAt p t := by rw [← ht]; exact hv.honest_only _ (List.mem_of_getElem? he)
  have h : Good t m := good_atTick hv hhon
  have S := h.sees hc
  have hslot : (params r).slot t = s + 1 := by rw [← ht]; exact Family.slot_slotStart (Reads.atCut r p i) s
  have hat : EpbsRun.at r p (4 * s + 4) = m := at_eq (by omega)
  have hlt6 : t < time r (4 * s + 6) := mul_lt_mul_of_pos_right (by push_cast; linarith) r.1.ΔAC_pos
  -- the votes
  have hA : B.acPayload.heads = m.ac.headView Φ s ⊤ := by
    refine hheads.trans ?_
    rw [hcut]; rfl
  have hlook : R.look p s 4 (4 * s + 4) = ⟨m.headsBy s ⊤, {x ∈ m.headsBy s ⊤ | x.2 ∈ m.hasBy ⊤ ∧ m.root ≤ x.2}, 4 * s + 4⟩ := by
    change (⟨(EpbsRun.at r p (4 * s + 4)).heads s, {x ∈ (EpbsRun.at r p (4 * s + 4)).heads s | x.2 ∈ (EpbsRun.at r p (4 * s + 4)).has ∧ (EpbsRun.at r p (4 * s + 4)).root ≤ x.2}, _⟩ : Look V (Spot r)) = _
    rw [hat, h.heads_eq hlt6, h.hasBy_top]
  have hsame := h.sameVotes hc s ⊤ (4 * s + 4)
  have hvotes : (proposal (⟨B.root⟩ : Name r)).votes = R.look p s 4 (4 * s + 4) := by
    rw [hlook, proposal_eq hc hB, hs, hA]
    have hsl : ∀ y ∈ (m.ac.headView Φ s ⊤).held, y.slot = s := fun y hy => let ⟨_, _, h, _⟩ := AC.mem_read_held.1 hy; h
    have h1 : ∀ x X, (∃ y : HeadVote (Fintype.card V), (y ∈ (m.ac.headView Φ s ⊤).held ∧ y.slot + 1 = s + 1) ∧ (r.2.key y.signer, target r s y.target) = (x, X)) ↔ (x, X) ∈ m.headsBy s ⊤ := fun x X => by
      refine Iff.trans ⟨?_, ?_⟩ (hsame.all x X).symm
      · rintro ⟨y, ⟨hy, -⟩, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨y, hy, (r.2.key.symm_apply_apply _).symm, rfl⟩
      · rintro ⟨y, hy, e, rfl⟩
        exact ⟨y, ⟨hy, by rw [hsl y hy]⟩, by rw [e, Equiv.apply_symm_apply]⟩
    have h2 : ∀ x X, (∃ y : HeadVote (Fintype.card V), ((y ∈ (m.ac.headView Φ s ⊤).held ∧ y.slot + 1 = s + 1) ∧ y ∈ (m.ac.headView Φ s ⊤).support) ∧ (r.2.key y.signer, target r s y.target) = (x, X)) ↔
        (x, X) ∈ {x ∈ m.headsBy s ⊤ | x.2 ∈ m.hasBy ⊤ ∧ m.root ≤ x.2} := fun x X => by
      refine Iff.trans ⟨?_, ?_⟩ (hsame.resolved x X).symm
      · rintro ⟨y, ⟨-, hy⟩, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨y, hy, (r.2.key.symm_apply_apply _).symm, rfl⟩
      · rintro ⟨y, hy, e, rfl⟩
        exact ⟨y, ⟨⟨hsame.sub hy, by rw [hsl y (hsame.sub hy)]⟩, hy⟩, by rw [e, Equiv.apply_symm_apply]⟩
    have e1 : ∀ {A A' B B' : Set (V × Spot r)} {n n' : Nat}, A = A' → B = B' → n = n' → (⟨A, B, n⟩ : Look V (Spot r)) = ⟨A', B', n'⟩ := by rintro _ _ _ _ _ _ rfl rfl rfl; rfl
    exact e1 (Set.ext fun ⟨x, X⟩ => h1 x X) (Set.ext fun ⟨x, X⟩ => h2 x X) (by ring)
  have hcross : L.cross ⊆ (EpbsRun.at r p (4 * s + 4)).has := fun D ⟨_, W, hW, hD⟩ => by
    rw [hat]
    have hW : W ∈ (EpbsRun.at r p (4 * s + 4)).has := hW.1
    rw [hat] at hW
    exact has_below hc h hW hD
  refine ⟨.inl ⟨⟨?_, ?_⟩, ?_⟩, (proposal_covers hc ho hB (hs ▸ Nat.succ_pos s)).1, hvotes, fun T X hX start => ?_⟩
  · exact hhon
  · have haw := joined_awake hv (.inl (by rw [hit, ← ht]; exact he)) (k := i) (v := p) (by rw [hit, ← ht]; exact hj)
    rw [hit, show (paramsOf r p).slot t = s + 1 from hslot] at haw
    exact haw
  · have hle : evtTime r i ≤ r.2.horizon := (Family.cutTime_succ_mem hv hil).2
    rw [hit] at hle; exact hle
  · rw [hvotes]
    have hLeq : L = m.known.limits (record r) := by change (EpbsRun.at r p (4 * s + 4)).known.limits (record r) = _; rw [hat]
    have M : EpbsRules.Moment (params r) Slots.Name.root slot r.2.key.symm m.ac Φ t L (R.look p s 4 (4 * s + 4)) (AC.views (params r) m.ac Φ t true) (target r s) (s + 1) s T X := by
      refine ⟨hLeq ▸ S, hslot, fun C hC => (h.now hC.1).trans hslot.le, ?_, ?_, ?_, hX, start⟩
      · have := grow hv p (4 * s + 4)
        dsimp only at this
        rw [hat] at this
        exact this
      · rw [hlook, views_proposer (sp := params r) m.ac Φ hslot]
        exact hsame
      · have := EpbsRules.fit_views (sp := params r) (Φ := Φ) m.ac t true S.ok.coherent.1
        rw [hslot, Nat.add_sub_cancel] at this
        exact this
    obtain ⟨H, h1, h2⟩ := EpbsRules.proposer_head M R (mail r) (v := p) rfl rfl (fun C hC => by
        rcases has_start hc ho (v := p) (T := 4 * s + 4) (B := C) (by rw [hat]; exact hC.1) with e | h3
        · rw [h.isStore.eq_genesis hC.1 e]; exact Nat.zero_le _
        · omega) (fun d hd => hcross hd) ((show (mail r).votes p s 4 = m.payloads s from congrArg (fun m : Moment r => m.payloads s) hat) ▸ h.sameMail hc (fun x hx => (h.fine.ptc x hx).1.trans_lt hlt6) rfl)
    have hend := (h2 H).2 rfl
    -- the head is a block of the frame
    have hhas := start_has hc h (A := AC.unlock (params r) m.ac Φ t (AC.views (params r) m.ac Φ t true) s) ⟨rfl, rfl⟩ start
    obtain ⟨hH, hXH⟩ := end_has (m := m) (by rw [← hat]; exact hcross) hX hhas.1 hend
    have hHin : EpbsRules.In Slots.Name.root Φ H := by
      obtain ⟨C, hC, e, -⟩ := hH
      exact ⟨C, h.in_frame hc hC (by rw [show (⟨C.root⟩ : Name r) = H.block from Slots.Name.ext e]; exact TodayEpbs.block_le (hhas.2.trans hXH)), e⟩
    rw [hcut, ht] at hpar hst hpay
    have hwalk : (AC.walk (params r) m.ac Φ t true).2.1 = nodeOfSpot H := h1.symm
    have hhead : (AC.walk (params r) m.ac Φ t true).2.2.head.root = H.block.root := by
      refine Eq.trans (congrArg (fun C : Beacon (Fintype.card V) => C.root) ((AC.walk_head_beacon (sp := params r) ..).trans (congrArg (AC.beacon (params r) Φ) hwalk))) ?_
      exact (AC.beacon_spec (params r) Φ (x := nodeOfSpot H) hHin).2
    have hst : (AC.walk (params r) m.ac Φ t true).2.1.status ≠ .pending := hst
    have hpay : it.header.parentPayload = if (AC.walk (params r) m.ac Φ t true).2.1.status = .full then some (AC.walk (params r) m.ac Φ t true).2.2.head.acPayload.bid.digest else none := hpay
    have hpar : Wire.parentRoot ep.genesisRoot it.parent = (AC.walk (params r) m.ac Φ t true).2.2.head.root := hpar
    rw [hwalk] at hst hpay
    have : (proposal (⟨B.root⟩ : Name r)).parent = H := by
      rw [proposal_eq hc hB]
      refine Place.ext (Slots.Name.ext (hpar.trans hhead)) ?_
      change (if it.header.parentPayload.isSome = true then Payload.paid else .missed) = H.payload
      rw [hpay]
      obtain ⟨b, q⟩ := H
      cases q
      · exact absurd rfl hst
      · rfl
      · rfl
    rw [this]
    exact hend

end Consensus.Layers.Slots.EpbsRun
end
