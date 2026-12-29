module
public import ConsensusLeanLayers.Framed.Backed
public import ConsensusLeanLayers.Slots.EpbsFinality
public import ConsensusLeanLayers.Slots.EpbsMoments
public import ConsensusLeanLayers.Slots.EpbsQuorum
public import ConsensusLeanLayers.Slots.EpbsRunObligations
public import ConsensusLeanLayers.Slots.EpbsRunRecovery
public import ConsensusLeanLayers.Slots.EpbsSees
public import ConsensusLeanLayers.Slots.EpbsSignRules
import ConsensusLeanLayers.Check.EpbsWalk
import ConsensusLeanLayers.Check.Highest
import ConsensusLeanLayers.Slots.EpbsLockSign
import ConsensusLeanLayers.Slots.EpbsLocks
import ConsensusLeanLayers.Slots.EpbsProposals
import ConsensusLeanLayers.Slots.EpbsPlaces
import ConsensusLeanLayers.Slots.EpbsProposing
import ConsensusLeanLayers.Slots.EpbsReads
import ConsensusLeanLayers.Slots.EpbsRelay
import ConsensusLeanLayers.Slots.EpbsSituations
import ConsensusLeanLayers.Slots.EpbsSound
import ConsensusLeanLayers.Slots.EpbsViews
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.ProposalHeight
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLeanLayers.Slots.EpbsCatchUp

public section

/-! # What the renewal in time asks of an ePBS node that signs or proposes

`Settling.recent` and `Settling.lifts` for a run of today's ePBS engine, on any network, and
`Settling.reached` and `Settling.led` for a healthy one. All for any quorum rule.

None of them uses today's argument that a run is renewed. They do use facts about single steps of a
node, from 17 files in `EpbsGoldilocks/Lemmas/Healing`: what a store has within an event
(`Reset/CallStore`, `HeadRelayFrame`), what a node passes on (`HeadRelayRun`), and for `recent` how
a lock is written and moved (`Compat/Lock*`, `Reset/ReportPair`). These files have to stay. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus Model EpbsGoldilocks Chain Epbs Framed Finality TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run} [Ordered r]

/-- **The place that a node finds when it signs lies below one of its locks** that still counts. -/
theorem found_locked (hc : Faithful r) {u : V} {t k j : Nat} {e ℓ} (L : LooksAt r u t k j e ℓ) {x : Node} (hx : foundIn (sp := params r) e.acPre ℓ.frame (evtTime r k) = some x) :
    ∃ N ∈ e.acPre.locks, (params r).slot (evtTime r k) ≤ N.expiry ∧ ∃ X : Spot r, EpbsRules.node Slots.Name.root X = N.target ∧ (before r u k j).root ≤ X ∧ spot r x ≤ X := by
  classical
  obtain ⟨m, g, hfg, -, hkn, hf, hac, -⟩ := good_look hc L
  have S := g.sees hc
  rw [hac] at S
  unfold foundIn at hx
  dsimp only at hx
  rw [show eraseFrame ℓ.frame = m.fg.toFrame by rw [hf]; exact g.fine.frame] at hx
  split at hx
  swap
  · cases hx
  obtain ⟨⟨⟨B, hB, eB, -⟩, l, hl, -, -, hle⟩, -⟩ := Confirmation.deepest_spec hx
  obtain ⟨N, hN, hexp, X, Y, ⟨C, hC, eC⟩, eX, hY, rfl⟩ := (EpbsRules.live_iff S).1 hl
  have hYin : EpbsRules.In Slots.Name.root m.fg.toFrame Y := S.below X.block C hC eC Y.block (block_le hY.1.2) (block_le hY.1.1.1)
  have hxY : spot r x ≤ Y := (S.extends_iff (X := spot r x) ⟨B, hB.1, eB⟩ hYin).1 (by rw [node_spot]; exact hle)
  exact ⟨N, hN, hexp, X, eX, (congrArg Known.root hkn).ge.trans (hY.1.1.1.trans hY.1.2), hxY.trans hY.1.2⟩

/-- On paper it signs for this place, or for the block without its payload. -/
theorem onPaper_le {u : V} {t : Nat} {X : Spot r} : onPaper r u t X ≤ X := by
  unfold onPaper
  split
  · exact le_rfl
  · exact open_le.2 le_rfl

/-- **A validator signs for a block on which it holds a lock then**, or did up to 2 delays before. -/
theorem recent (hc : Faithful r) (c W η : Time) {t : Nat} {u : V} {X : Spot r} (h : (votes r).source u t = some X) :
    ∃ t', t' ≤ t ∧ t ≤ t' + 2 ∧ (TodayEpbsQuick.signerLocks slot Slots.Name.root ep.k ep.c (committee r c W η) (record r) (knows r) (quick r) (run r c W η) (mail r)).holds u t' X := by
  obtain ⟨x, ⟨k, j, e, ℓ, L, hx⟩, rfl⟩ := (source_iff hc).1 h
  obtain ⟨N, hN, hexp, X, eX, hr, hxX⟩ := found_locked hc L hx
  obtain ⟨t', h1, h2, h3⟩ := signs_of (locks_sign hc c W η L.entry L.call L.kind (evtTime_of_getElem L.event) hN hexp eX hr)
  exact ⟨t', h1, h2, Chain.Quick.signs_below h3 (onPaper_le.trans hxX)⟩

/-- **A leader's block is above the height that the leader knows as justified** (`Settling.lifts`), if it is on a place where a head may stop (`Framed.leader_stops`). The leader has the votes that justified the pair, and its block carries those that are not on the chain yet. -/
theorem lifts (hc : Faithful r) {till : Time} (hC : Quorate r till) (c W η : Time) {s : Nat} {p : V} {Q : Proposal V (Spot r)} (hQ : (p, Q) ∈ (run r c W η).leaders (s + 1))
    (stop : Q.parent ∈ ((knows r p (4 * (s + 1))).limits (record r)).stop) {h : Nat} {J : Spot r} (hJ : (knows r p (4 * (s + 1))).justified = some (h, J)) : h < (record r).height Q.block := by
  have hv := hc.exec
  obtain ⟨i, o, it, he, hoi, hm, hB, hs, -, hprop, rfl⟩ := leader_block hc c W η hQ
  have key := (proposed_own_accept hv hc.digests hprop (hs ▸ Nat.succ_pos s)).2
  rw [show r.2.key (it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey p)).proposer = p from r.2.key.apply_symm_apply p] at key
  set B := it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey p) with hBdef
  obtain ⟨q, e, o', hq, ho', hcut⟩ := key
  have ht : 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) = time r (4 * (s + 1)) := by unfold time; push_cast; ring
  have hhon : r.2.point.HonestAt p (time r (4 * (s + 1))) := by rw [← ht]; exact (show r.2.ExecutionValid from hv).honest_only _ (List.mem_of_getElem? he)
  have g := good_atTick hv hhon
  have hat : EpbsRun.at r p (4 * (s + 1)) = atTick r p (4 * (s + 1)) := ((at_cases p (4 * (s + 1))).resolve_left fun h => by have := h.1; omega).2
  change _ ∈ ((EpbsRun.at r p (4 * (s + 1))).known.limits (record r)).stop at stop
  change (EpbsRun.at r p (4 * (s + 1))).known.justified = _ at hJ
  rw [hat] at stop hJ
  generalize hmm : atTick r p (4 * (s + 1)) = m at stop hJ g
  -- the store in which it proposes
  have hL : (proposalRead ep r i p (4 * r.1.ΔAC * ((s + 1 : Nat) : Int))).node.fg = m.fg := by
    rw [proposalRead_fg_of_pos r p i (Nat.succ_pos s), atTick_eq hv (T := 4 * (s + 1)) (by rw [he, ht]), ← hmm]
    rfl
  have hfr : eraseFrame (proposalRead ep r i p (4 * r.1.ΔAC * ((s + 1 : Nat) : Int))).node.fg.toFrame = m.fg.toFrame := by
    rw [hL]
    exact g.fine.frame
  have hst : fgBeforeCall r p i q = m.fg := by
    rw [(own_propose_index hq ho' hcut).1, evtTime_of_getElem he]
    exact hL
  obtain ⟨t, ht', -, -, -, n₁, c₁, d, hd, hd', it', dg, ky, hpar, -, hatts, -, hBe, -⟩ := own_propose_block_entry (List.mem_of_getElem? hq) ho' hcut
  obtain ⟨-, rfl⟩ := Model.Event.tick.inj (Option.some.inj (ht'.symm.trans he))
  obtain ⟨D, ⟨hD, -, hvD⟩, eD, -⟩ := (g.stop_iff hc _).1 stop
  have one := fun {X Y} (hX : X ∈ m.fg.tree) (hY : Y ∈ m.fg.tree) => g.fine.one hX hY
  -- its block is on this head, with the votes of this store
  have hdm : d.head ∈ m.fg.tree := by
    have h := (AC.proposal_parent_ready (Family.params (proposalRead ep r i p (4 * r.1.ΔAC * ((s + 1 : Nat) : Int)))) (eraseState (proposalRead ep r i p (4 * r.1.ΔAC * ((s + 1 : Nat) : Int))).node.ac)
      (eraseFrame (proposalRead ep r i p (4 * r.1.ΔAC * ((s + 1 : Nat) : Int))).node.fg.toFrame) (proposalRead ep r i p (4 * r.1.ΔAC * ((s + 1 : Nat) : Int))).time (by
      rw [hfr]
      exact fun X hX Y hY h => one hX.1 hY.1 h) (congrArg (fun x => (x.1.ac, x.2.2)) hd')).2.2.1
    rw [hfr] at h
    exact h.elim And.left fun h => h ▸ (Goldilocks.Store.cache_invariants _ _ _ _ g.fine.reach).1
  have hp : B.parent = some d.head.root := by
    rw [hBe]
    change some (Wire.parentRoot ep.genesisRoot it'.parent) = _
    rw [hpar, FGProjection.Calls.parentRoot_parentRef]
  have hB' := proposal_eq hc hB
  rw [hB'] at eD ⊢
  rw [hp] at eD
  obtain rfl : D = d.head := one hD hdm eD
  have hl := fgBeforeCall_of_accepted_block hq hcut
  rw [hst] at hl
  obtain ⟨_, hp', hσ⟩ := ProtocolBlocks.onBlock_σ hl
  obtain rfl := Option.some.inj (hp.symm.trans hp')
  have hi := (List.getElem?_eq_some_iff.1 he).1
  have hhi : r.2.point.HonestAt p (evtTime r i) := by rw [evtTime_of_getElem he]; exact ht ▸ hhon
  have store := honestStore_beforeCall hv (hn := Fintype.card_pos) hi (evtTime_of_getElem he ▸ ((show r.2.ExecutionValid from hv).in_horizon _ (List.mem_of_getElem? he)).2) hhi q
  rw [hst] at store
  have hlt := ProtocolBlocks.hj_lt_of_isViable g.fine.reach hD hvD (store.sameEntryAs hC.entry hD) (fun a ha => by
    rw [hBe]
    change a ∈ it'.atts
    rw [hatts, hL]
    exact ha) hσ
  obtain ⟨x, e1, e2⟩ := Option.map_eq_some_iff.1 hJ
  unfold Reading.pairOf at e1
  split at e1
  swap
  · cases e1
  cases e1
  obtain rfl : m.fg.hj = h := congrArg Prod.fst e2
  have hst' := isStore_before hc hi hhi (q + 1)
  rw [before_fg] at hst'
  have hBt : B ∈ (fgBeforeCall r p i (q + 1)).tree := by
    rw [(Goldilocks.Store.tree_grows _ _ _ _ g.fine.reach).1 B _ hl]
    exact .inl rfl
  change _ < (reading r).record.height ⟨B.root⟩
  rwa [hst'.height (sound hc) hBt]

/-- **What anybody had when a healthy stretch began, all have by the next slot**, unless their root is against it. It does not matter if the first node turned faulty since: it passed on what it took when it took it. -/
theorem passed (hc : Faithful r) (ho : (honest r).Nonempty) {X : ℕ+} {gst till : Time} {s₀ : Nat} (h : ServiceRun r X gst s₀ till) {g : Nat} (hg : s₀ ≤ g) (v : V) :
    ∀ b ∈ (heardRun r (catchUp r) (lookAhead r) 0).has v (4 * g + 2), ∀ u ∈ (heardRun r (catchUp r) (lookAhead r) 0).up (g + 1) 2, (knows r u (4 * (g + 1) + 2)).root ≤ b → b ∈ (heardRun r (catchUp r) (lookAhead r) 0).has u (4 * (g + 1) + 2) := by
  rintro b hb u (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, -⟩) hr
  swap; · cases h1
  have hΔ := r.1.ΔAC_pos
  have mono : ∀ {a b : Nat}, a ≤ b → time r a ≤ time r b := fun h => Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 h) hΔ.le
  have ready : max gst 0 + catchUp r + 1 ≤ time r (4 * s₀) := h.ready
  have c12 := catchUp_ge (r := r)
  have e : EpbsRun.at r u (4 * (g + 1) + 2) = atTick r u (4 * (g + 1) + 1 + 1) := ((at_cases u (4 * (g + 1) + 2)).resolve_left fun h => by have := h.1; omega).2
  change (EpbsRun.at r u (4 * (g + 1) + 2)).root ≤ b at hr
  change b ∈ (EpbsRun.at r u (4 * (g + 1) + 2)).has
  rw [e] at hr ⊢
  exact place_arrives (T := 4 * (g + 1) + 1) hc ho (prompt_of_psync h.service.sync) (by omega : 4 * g + 2 ≤ _) hb
    (by linarith [le_max_left gst 0, mono (show 4 * s₀ ≤ 4 * (g + 1) + 1 by omega)]) ((Int.sub_le_self _ (by decide)).trans h3) h3 h1 (fun t a b => h2 t ((mono (by omega)).trans a) b) hr

/-- **`Settling.reached`**: `H` is the greatest height that anybody had when the stretch began. -/
theorem reached (hc : Faithful r) (ho : (honest r).Nonempty) {X : ℕ+} {gst till : Time} {s₀ : Nat} (h : ServiceRun r X gst s₀ till) {g : Nat} (hg : s₀ ≤ g) {L enough enough'} {honest' : Set V} (hf : (record r).Rules enough') (few : (record r).Binds)
    (ht : Tied (record r) justified (knows r) L (heardRun r (catchUp r) (lookAhead r) 0) honest' enough) :
    ∃ H, (∀ v, ∀ b ∈ (heardRun r (catchUp r) (lookAhead r) 0).has v (4 * g + 2), (record r).height b ≤ H) ∧
      ∀ u ∈ (heardRun r (catchUp r) (lookAhead r) 0).up (g + 1) 2, ∃ b ∈ (heardRun r (catchUp r) (lookAhead r) 0).has u (4 * (g + 1) + 2), H ≤ (record r).height b :=
  highest_passed hf few ht (passed hc ho h hg)

/-- **`Settling.led`**: every `X` slots in a row have one with a sole honest leader, as long as the healthy stretch lasts. -/
theorem led (hc : Faithful r) {X : ℕ+} {gst till : Time} {s₀ : Nat} (h : ServiceRun r X gst s₀ till) {n : Nat} (hn : time r (4 * n + 6) ≤ healFrom (epbsAdvert ep) r.2 .available X gst) {s : Nat} (hs : s₀ ≤ s) (hX : s + (X : Nat) ≤ n + 1) :
    ∃ i, s ≤ i ∧ i < s + (X : Nat) ∧ ∃ p Q, (outcome r (catchUp r) (lookAhead r) 0).onlyLeader i p Q := by
  obtain ⟨-, fine⟩ := service_good hc (h.honest hc) h.service
  obtain ⟨i, p, Q, h1, h2, h3, -⟩ := (brings (W := lookAhead r) (η := 0) hc (by decide) h.led h.ready (h.reached.trans h.service.within)
    fun s hs hz => (fine s (h.ready.trans (time_mono (by omega))) hz).2).next hs ((time_mono (by omega)).trans hn)
  exact ⟨i, h1, h2, p, Q, h3⟩

end Consensus.Layers.Slots.EpbsRun
end
