module
public import ConsensusLeanLayers.Slots.EpbsGoodObligations
import ConsensusLeanLayers.Slots.EpbsProposing
import ConsensusLeanLayers.Slots.EpbsCalls
import ConsensusLeanLayers.Slots.EpbsViews
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WrapRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockRowRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TreeWrapped
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLeanLayers.Slots.EpbsCatchUp

public section

/-! # A leader of today's conditions is the sole honest proposer of its slot

`leaderRead`: a validator that is selected for a slot and ready when it starts proposes one block,
and passes it on in its own wrapper (`wrapped`). Only one validator is selected for a slot, and
nobody signs in its name. So nobody ever notes another block of the slot (`one_block`), as long as
this validator stays honest. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs

/-! ## The wrapper of a block -/

section Wrapper
open Family Wire
variable {ep : EpbsParams} {p : Model.Public}

/-- Each wrapper that a node made ends with the object of the block, and holds no other object of a block. -/
private def ItemLast (l : List (Nat × Object p.n)) : Prop :=
  ∀ e ∈ l, ∃ k τ cs o, e.2 = .mk (.signed k .localDuty) (.data (.forward τ)) cs ∧ cs.getLast? = some o ∧ ∀ x ∈ cs, ∀ i, x.msg = .item i → x = o

private theorem queue_last (L : Local ep p) (o : Object p.n) (acc : List (Beacon p.n)) : ∀ W : List (Nat × Object p.n) × List (Forward p.n), ItemLast W.1 → ItemLast (acc.foldl (queueAccepted L o) W).1 := by
  classical
  induction acc with
  | nil => exact fun _ h => h
  | cons B acc ih =>
    refine fun W h => ih _ ?_
    unfold queueAccepted
    dsimp only
    split
    · exact h
    · rename_i q hq
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · refine ⟨_, _, _, o, rfl, by simp, fun x hx i hi => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exfalso
          split at hq
          · cases hq
          · split at hq
            · obtain rfl := Option.some.inj hq
              cases hx
            · obtain ⟨X, hl, rfl⟩ := Option.map_eq_some_iff.1 hq
              obtain rfl : x = X := by simpa using hx
              obtain ⟨l₁, l₂, hW, -⟩ := List.lookup_eq_some_iff.1 hl
              obtain ⟨k, τ, cs, o', h1, -, -⟩ := h (_, x) (by rw [hW]; exact List.mem_append_right _ List.mem_cons_self)
              have h1 : x = _ := h1
              rw [h1] at hi
              cases hi
        · exact List.mem_singleton.1 hx
      · exact h e he

private theorem last_inv : DutyInv (ep := ep) (p := p) AnyObj fun L => ItemLast L.wrappers :=
  .of_queues (fun _ _ _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ h => h) (fun _ _ h => h)
    (fun {L} origin r _ h => by
      cases origin with
      | none => exact h
      | some o => exact queue_last L o _ (L.wrappers, L.forwards) h)
    (fun _ h => h) fun _ _ _ => trivial

private theorem last_atCut {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run) (v : V) (i : Nat) : ItemLast (Reads.atCut r v i).wrappers :=
  RunInv.stateBefore (rho := r.2) (v := v) (I := fun L => ItemLast L.wrappers)
    { last_inv with
      digests := fun _ _ _ => trivial
      inbox := fun _ _ _ _ _ => trivial
      drain := fun h => h
      receive_start := fun _ h => h
      clock := fun _ _ h => h
      deliver := fun _ h => h
      restart := fun _ h => h } (fun _ he => by cases he) i

end Wrapper

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A proposer sends its own wrapper around its block**, in the event in which it signs the block. -/
private theorem wrapped (hc : Faithful r) {i : Nat} {B : Beacon (Fintype.card V)} {p : V} (hB : Proposed ep r i B) (hp : B.proposer = r.2.ownKey p) {s : Nat} (hs : B.slot = s + 1) :
    ∃ O o it τ cs, O ∈ r.2.releasesAt i ∧ r.2.SendsAt p i (evtTime r i) ∧ O = .mk (.signed (r.2.ownKey p) .localDuty) (.data (.forward τ)) cs ∧ cs.getLast? = some o ∧
      o.msg = .item it ∧ o.auth = .signed (r.2.ownKey p) (.proposer (s + 1)) ∧ it.slot = s + 1 ∧ B = it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey p) := by
  have hv := hc.exec
  have hx : r.2.ExecutionValid := hv
  have hkp : r.2.key B.proposer = p := by rw [hp]; exact r.2.key.apply_symm_apply p
  have hA := (proposed_own_accept hv hc.digests hB (by rw [hs]; exact Nat.succ_pos s)).1
  have hA : AcceptAt r (r.2.key B.proposer) i B := hA
  rw [hkp] at hA
  have hhon : r.2.point.HonestAt p (evtTime r i) := by
    rw [evtTime_of_getElem hB.1]
    have := hx.honest_only _ (List.mem_of_getElem? hB.1)
    rw [show (Model.Event.tick (r.2.key B.proposer) (4 * r.1.ΔAC * (B.slot : Int)) : Model.Event V _).node = p from hkp] at this
    exact this
  have hB1 : (Reads.atCut r p (i + 1)).node.fg.blocks B.root = some B := Family.accept_tree hv hA
  have hg : B.root ≠ ep.genesisRoot := by
    intro hg
    have h0 : ∃ G, (Reads.atCut r p 0).node.fg.blocks ep.genesisRoot = some G := by
      change ∃ G, (if ep.genesisRoot = ep.genesisRoot then some _ else none) = some G
      exact ⟨_, ite_eq_left_of_eq_true _ _ (eq_true rfl)⟩
    obtain ⟨G, hG⟩ := h0
    exact acceptAt_root_new hA G (hg ▸ Family.fg_blocks_mono hv p (Nat.zero_le i) hG)
  obtain ⟨O, hO⟩ := (Family.treeWrapped_iff _).1 (Family.treeWrapped_atCut r p (i + 1)) B.root B hB1 hg
  have hnew : (B.root, O) ∉ (Reads.atCut r p i).wrappers := by
    intro h
    obtain ⟨A, hA', hr, -⟩ := wrapper_atCut hv p i _ h
    have hA'' : (Reads.atCut r p i).node.fg.blocks A.root = some A := hA'
    rw [hr] at hA''
    exact acceptAt_root_new hA A hA''
  obtain ⟨hsend, hrel⟩ := Family.new_wrapper_released hv p i _ hhon hO hnew
  obtain ⟨A, hA1, hr, τ, parts, hOe, ⟨o, ho, hio⟩, -⟩ := wrapper_atCut hv p (i + 1) _ hO
  obtain ⟨it, key, s', env, hm, ha, hck, hbe, -⟩ := (CallLog.itemOf_iff _ _ _ _).1 hio
  have hA1' : (Reads.atCut r p (i + 1)).node.fg.blocks A.root = some A := hA1
  dsimp only at hr hOe
  rw [hr, hB1] at hA1'
  obtain rfl : B = A := Option.some.inj hA1'
  obtain ⟨k, τ', cs, o', h1, h2, h3⟩ := last_atCut r p (i + 1) _ hO
  dsimp only at h1
  have e := hOe.symm.trans h1
  injection e with e1 e2 e3
  subst e3
  obtain rfl := h3 o ho it hm
  have hkey : key = r.2.ownKey p := by rw [← hp, ← hbe]; rfl
  have hslot : it.slot = s + 1 := by rw [← hs, ← hbe]; rfl
  have hs' : it.slot = s' := ((CallLog.itemCheck_iff _ _ _ _ _ _).1 hck).1
  subst hkey
  refine ⟨O, o, it, τ, parts, hrel, hsend, hOe.trans ?_, h2, hm, ?_, hslot, hbe.symm⟩
  · rw [key_atCut]; rfl
  · exact ha.trans (by rw [← hs', hslot]; rfl)

/-! ## No second block -/

section
variable {p : Model.Public} {hn : 0 < p.n} {k : Fin p.n} {t : Time}

private theorem sub_of_eq {R R' : List (Nat × Nat)} (e : R = R') : R ⊆ R' := e ▸ List.Subset.refl _

private theorem Move.receipts {N N' : NodeSt ep p hn} {ℓ : List (LogEntry (clock ep p hn))} (s : Move NoRestart k t N ℓ N') : (N.ac : State p.n).proposalReceipts ⊆ (N'.ac : State p.n).proposalReceipts := by
  cases s with
  | quiet A hA hr => exact hr
  | record => exact fun _ h => h
  | attestation => exact fun _ h => h
  | refused => exact fun _ h => h
  | block g B fg hB hs hf hr => exact sub_of_eq (call_receipts (sp := clock ep p hn) k (listed (n := p.n) N.ac B) (Goldilocks.Node.frame { N with ac := listed (n := p.n) N.ac B, fg := fg }) t (.block B)).symm
  | call g c hc hr => exact sub_of_eq (call_receipts (sp := clock ep p hn) k N.ac (Goldilocks.Node.frame N) t c).symm

/-- A node forgets no block that it has noted. -/
private theorem Path.receipts {N N' : NodeSt ep p hn} {ℓ : List (LogEntry (clock ep p hn))} (s : Path NoRestart k t N ℓ N') : (N.ac : State p.n).proposalReceipts ⊆ (N'.ac : State p.n).proposalReceipts := by
  induction s with
  | refl => exact fun _ h => h
  | tail _ s ih => exact List.Subset.trans ih (Move.receipts s)
end

private theorem taking_receipts {sp : Goldilocks.AC.ACParams} (A : State sp.n) (t : Time) (c : (epbsAC sp).Call) : (taking A t c).proposalReceipts = A.proposalReceipts := by
  cases c with
  | message m => exact AC.receive_receipts sp (eraseState A) t m
  | block B => unfold taking; dsimp only; split <;> rfl
  | _ => rfl

/-- The blocks that a node has noted at a call, it has noted after the event. -/
private theorem call_notes (hv : (epbsSystem ep V).Valid r) {v : V} {k j : Nat} {e} {ℓ} (he : (eventLog r v k)[j]? = some e) (hl : e.cut = .ac ℓ) (hr : ℓ.call ≠ .restart) :
    (taking (sp := paramsOf r v) e.acPre (evtTime r k) ℓ.call).proposalReceipts ⊆ ((Reads.atCut r v (k + 1)).node.ac : State (Fintype.card V)).proposalReceipts := by
  have hnr : ∀ u, r.2.events[k]? ≠ some (.restart v u) := fun u hu => by
    have h1 := he
    rw [(event_path hv v hu rfl).1] at h1
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? h1)
    cases hl
    exact hr rfl
  obtain ⟨g, ℓ₁, M₀, M, ℓ₂, M', -, -, rfl, h2, p2, -, -, -⟩ := (event_steps hv v hnr).at_call he hl
  intro x hx
  rw [taking_receipts (sp := paramsOf r v)] at hx
  refine Path.receipts p2 ?_
  rw [h2]
  exact (call_receipts (sp := paramsOf r v) (r.2.ownKey v) _ _ (evtTime r k) ℓ.call).symm ▸ hx

/-- Only one validator is selected to propose in a slot. -/
private theorem one_selected (hc : Faithful r) (s : Nat) {k k' : Fin (Fintype.card V)} (h : k ∈ r.2.sel (.proposer s)) (h' : k' ∈ r.2.sel (.proposer s)) : k = k' := by
  have hcard : (r.2.sel (.proposer s)).card ≤ 1 := by
    have h := hc.valid.selValid (.proposer s)
    change (r.2.sel (.proposer s)).card = min 1 (Fintype.card V) at h
    exact h.le.trans (min_le_left ..)
  exact Finset.card_le_one.1 hcard _ h _ h'

/-- **Nobody notes a second block of the slot** while its proposer is honest. -/
private theorem one_block (hc : Faithful r) {p : V} {s i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hBp : B.proposer = r.2.ownKey p) (hBs : B.slot = s + 1) (hsel : r.2.ownKey p ∈ r.2.sel (.proposer (s + 1)))
    {v : V} {j : Nat} (hj : j ≤ r.2.events.length) (hpj : ∀ l < j, r.2.point.HonestAt p (evtTime r l)) {a : Nat} (h : (s + 1, a) ∈ ((Reads.atCut r v j).node.ac : State (Fintype.card V)).proposalReceipts) : a = B.root := by
  have hv := hc.exec
  have hx : r.2.ExecutionValid := hv
  obtain ⟨hev, o, ho, it, hm, ha, hBe⟩ := hB
  -- the event in which the node noted it
  obtain ⟨l, hl, h0, h⟩ := exists_first_step (P := fun j => (s + 1, a) ∈ ((Reads.atCut r v j).node.ac : State (Fintype.card V)).proposalReceipts) (fun h => List.not_mem_nil h) h
  have hvl : r.2.point.HonestAt v (r.2.cutTime (l + 1)) := by
    by_contra hf
    refine h0 ?_
    have e := (event_other (r := r) (y := v) (i := l) fun ev he hn => hf ?_).2
    · rw [e] at h; exact h
    · change r.2.point.HonestAt v (evtTime r l)
      rw [evtTime_of_getElem he, ← hn]
      exact hx.honest_only _ (List.mem_of_getElem? he)
  have hll : l + 1 ≤ r.2.events.length := (Nat.succ_le_of_lt hl).trans hj
  obtain ⟨o', ho', B', ⟨it', hm', ha', hBe'⟩, hs', rfl⟩ := proposalReceipt_source_atCut r v (l + 1) h
  have hsel' : B'.proposer ∈ r.2.sel (.proposer (s + 1)) := by
    have := r.2.selected_of_observed ⟨v, l + 1, hll, hvl, ho'⟩ (Model.Obj.Contains.refl o') ha'
    rwa [hs'] at this
  have hk : B'.proposer = r.2.ownKey p := one_selected hc _ hsel' hsel
  rw [hk, hs'] at ha'
  rw [hBp, hBs] at ha
  obtain ⟨n, -, t, hsend, hrel⟩ := Model.Run.signed_seen_released (rho := r.2) hv hll (v := v) (u := p) ho' (hpj l hl) (by
    obtain ⟨a, _, _⟩ := o'
    change a = _ at ha'
    subst ha'
    exact congrArg some (r.2.key.apply_symm_apply p))
  have hsend' : r.2.SendsAt p i (4 * r.1.ΔAC * (B.slot : Int)) := by
    have hkp : r.2.key B.proposer = p := by rw [hBp]; exact r.2.key.apply_symm_apply p
    rw [hkp] at hev
    exact .inl hev
  obtain rfl := released_proposer_item_unique hc.valid.nodup ⟨i, hsend', ho⟩ ⟨n, hsend, hrel⟩ hm hm' ha ha'
  obtain rfl : it = it' := by injection hm.symm.trans hm'
  have e1 : B = it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey p) := hBe.trans (by rw [hBp])
  have e2 : B' = it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey p) := hBe'.trans (by rw [hk])
  rw [e1, e2]

variable [Nonempty V]

/-- What a node has noted at a moment, it has noted after some events, and these are over by then. -/
private theorem noted_at (hv : (epbsSystem ep V).Valid r) (v : V) (T : Nat) : ∃ j ≤ r.2.events.length, (∀ l < j, evtTime r l ≤ time r T) ∧
    (EpbsRun.at r v T).ac.proposalReceipts ⊆ ((Reads.atCut r v j).node.ac : State (Fintype.card V)).proposalReceipts := by
  rcases at_cases (r := r) v T with ⟨h4, h⟩ | ⟨-, e⟩
  · obtain ⟨k, j, e, ℓ, E⟩ := early_of hv h
    obtain ⟨ev, hev, -⟩ := call_event hv E.entry
    have hk := (List.getElem?_eq_some_iff.1 hev).1
    have hlt := E.before
    rw [show 4 * (T / 4) + 1 = T by omega] at hlt
    refine ⟨k + 1, hk, fun l hl => (evtTime_mono hv (Nat.lt_succ_iff.1 hl) hk).trans hlt.le, ?_⟩
    rw [E.is]
    exact call_notes hv E.entry E.call E.move
  · rw [e]
    refine ⟨cut r T, List.countP_le_length, fun k hk => ?_, fun _ h => h⟩
    have hkl := hk.trans_le List.countP_le_length
    have he := List.getElem?_eq_getElem hkl
    rw [evtTime_of_getElem he]
    exact ((lt_cut hv he).1 hk).elim le_of_lt fun h => h.1.le

/-- **A leader of today's conditions is the sole honest proposer** (`LeaderRead`). -/
theorem leader_read [Ordered r] (c W η : Time) (hc : Faithful r) (hcu : catchUp r ≤ c) :
    let w := epbsToday r c W η
    ∀ s p, p ∈ w.leader (s + 1) → r.2.point.Ready c p (w.time (s + 1) 0) → w.time (s + 1) 1 ≤ r.2.horizon → r.2.point.HonestAt p (w.time (s + 1) 1) →
      Passed (heardRun r c W η) (mail r) s → ∃ Q, (outcome r c W η).onlyLeader s p Q := by
  intro w s p hlead hready hh hhon hpassed
  have hv := hc.exec
  have hx : r.2.ExecutionValid := hv
  have hsel : r.2.ownKey p ∈ r.2.sel (.proposer (s + 1)) := hlead
  have hkp : r.2.key (r.2.ownKey p) = p := r.2.key.apply_symm_apply p
  have et : 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) = time r (4 * (s + 1)) := by unfold time; push_cast; ring
  have e5 : 4 * (s + 1) + 1 = 4 * s + 5 := by ring
  have hhor : time r (4 * s + 5) ≤ r.2.horizon := e5 ▸ (show time r (4 * (s + 1) + 1) ≤ r.2.horizon from hh)
  have hhon : r.2.point.HonestAt p (time r (4 * s + 5)) := e5 ▸ (show r.2.point.HonestAt p (time r (4 * (s + 1) + 1)) from hhon)
  have h45 : time r (4 * (s + 1)) ≤ time r (4 * s + 5) := time_mono (by omega)
  have honest : ∀ {t : Time}, t ≤ time r (4 * s + 5) → r.2.point.HonestAt p t := fun h hf => hhon (r.2.point.faultyAt_mono h hf)
  obtain ⟨i, B, hB, hBp, hBs⟩ := ready_proposer_proposes hv (Nat.succ_pos s) hsel (by
    rw [hkp, et]
    refine ⟨mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le, h45.trans hhor, hready.1, fun u a b => hready.2 u ((max_le_max le_rfl ?_).trans a) b⟩
    exact sub_le_sub_right (sub_le_sub_left (show (epbsSystem ep V).cDur (epbsContract ep) r ≤ c from hcu) _) _)
  obtain ⟨O, o, it, τ, cs, hrel, hsend, hO, hlast, hm, ha, hits, hBe⟩ := wrapped hc hB hBp hBs
  have hiT : evtTime r i = time r (4 * (s + 1)) := by rw [evtTime_of_getElem hB.1, hBs]; exact et
  have start : ∀ {A : Beacon (Fintype.card V)}, A.slot = s + 1 → ∀ {t : Time} {m : Moment r}, Good t m → A ∈ m.fg.tree → (s + 1, A.root) ∈ m.ac.proposalReceipts := fun {A} hA {t m} G hin =>
    hA ▸ G.fine.receipt A hin fun e => by
      have h0 : A.slot = 0 := by rw [G.isStore.eq_genesis hin e]; rfl
      omega
  -- it is the only proposer, with one block
  have only : (run r c W η).leaders (s + 1) = {(p, proposal ⟨B.root⟩)} := by
    ext ⟨x, Q⟩
    constructor
    · intro h
      have hxs : r.2.ownKey x ∈ r.2.sel (.proposer (s + 1)) := by obtain ⟨m, b, ⟨h1, -⟩, -⟩ := h; exact h1
      obtain rfl : x = p := r.2.key.symm.injective (one_selected hc _ hxs hsel)
      obtain ⟨i', o', it', hev, -, -, -, hBs', hA', -, rfl⟩ := leader_block hc c W η h
      have hil := (List.getElem?_eq_some_iff.1 hev).1
      have hle : evtTime r i' ≤ time r (4 * s + 5) := (evtTime_of_getElem hev).trans et |>.trans_le h45
      have G := good_atCut hv (i := i' + 1) hil (Family.cutTime_succ_mem hv hil).1 (fun l hl => evtTime_mono hv (Nat.le_of_lt_succ hl) hil) (honest hle)
      have := one_block hc hB hBp hBs hsel (j := i' + 1) hil (fun l hl => honest ((evtTime_mono hv (Nat.le_of_lt_succ hl) hil).trans hle)) (start hBs' G (Family.accept_tree hv hA'))
      exact Set.mem_singleton_iff.2 (congrArg (fun b => (x, proposal (⟨b⟩ : Name r))) this)
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h)
      refine ⟨O, B.root, ⟨hsel, honest h45, ⟨i, (show r.2.SendsAt _ i (time r (4 * (s + 1))) from hiT ▸ hsend), hrel⟩, τ, cs, o, it, hO, hlast, ha, hm, hits⟩, ?_, rfl⟩
      change EpbsToday.brings r O ⟨B.root, .pending⟩
      unfold EpbsToday.brings
      rw [ite_eq_right (by simp)]
      exact ⟨_, τ, cs, o, it, hO, hlast, hm, by rw [hBe]; rfl⟩
  -- and nobody gets another block
  have noted : ∀ v a, (s + 1, a) ∈ (EpbsRun.at r v (4 * s + 5)).ac.proposalReceipts → a = B.root := by
    intro v a h
    obtain ⟨j, hj, ht, hsub⟩ := noted_at hv v (4 * s + 5)
    exact one_block hc hB hBp hBs hsel hj (fun l hl => honest (ht l hl)) (hsub h)
  refine ⟨proposal ⟨B.root⟩, ?_⟩
  change (heardRun r c W η).OnlyLeader s p _ ∧ Passed (heardRun r c W η) (mail r) s ∧ ∀ v ∈ (heardRun r c W η).voters (s + 1), (mail r).lone v (4 * s + 5)
  refine ⟨⟨only, fun v hu Q hQ => ?_⟩, hpassed, fun v _ => ?_⟩
  · obtain ⟨t, G, -⟩ := vote_moment hc c W η hu
    obtain ⟨⟨A, hA, hAs, rfl⟩, -⟩ := hQ
    exact Set.mem_singleton_iff.2 (congrArg (fun b => proposal (⟨b⟩ : Name r)) (noted v _ (start hAs G hA.1)))
  · change (EpbsRun.at r v (4 * s + 5)).lone ((4 * s + 5) / 4)
    rw [show (4 * s + 5) / 4 = s + 1 by omega]
    exact fun a b h h' => (noted v a h).trans (noted v b h').symm

theorem leaderRead : LeaderRead r := fun c W η hc => leader_read c W η hc.toFaithful

end Consensus.Layers.Slots.EpbsRun
end
