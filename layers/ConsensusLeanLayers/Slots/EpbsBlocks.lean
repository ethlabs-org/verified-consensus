module
public import ConsensusLeanLayers.Slots.EpbsKeeps
public import ConsensusLeanLayers.Slots.EpbsRunObligations
import ConsensusLeanLayers.Check.EpbsWalk
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # Blocks, payloads and finality in a run of today's ePBS engine

`placed` says what places are in the run, `finality_rules` that its chains follow the rules of
finality, and `tied_by` what a node knows of finality. What honest validators sign for finality is
the one thing that it takes from elsewhere.

All this is said of every node, also of one that has turned faulty. The state of such a node is the
one that it had at its last event, when it was honest (`good_any`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Chain Epbs Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-! ## The state of any node -/

/-- An honest node has genesis. -/
theorem origin_honest (hc : Faithful r) (ho : (honest r).Nonempty) : origin (params r) ∈ HonestBlocks r := by
  obtain ⟨y, hy⟩ := ho
  have hh := hc.valid.horizon_nonneg
  exact ⟨y, 0, 0, Nat.zero_le _, le_rfl, fun k hk => absurd hk (Nat.not_lt_zero k), fun hf => hy (r.2.point.faultyAt_mono hh hf),
    ProtocolBlocks.genesis_mem (Fine.start (sp := params r)).reach⟩

/-- **The state of a node at a cut is in order** at the time of one of the events before, or it is that of the start. -/
theorem good_cut (hc : Faithful r) (ho : (honest r).Nonempty) (v : V) (i : Nat) : ∃ t, Good (r := r) t ⟨(Reads.atCut r v i).node.ac, (Reads.atCut r v i).node.fg⟩ ∧ 0 ≤ t ∧
    ((∀ B ∈ (Reads.atCut r v i).node.fg.tree, B.root = (params r).genesisRoot) ∨ ∃ k < i, k < r.2.events.length ∧ evtTime r k = t) := by
  have hv := hc.exec
  induction i with
  | zero =>
    have h := Fine.start (sp := params r)
    have key : ∀ B ∈ (Reads.atCut r v 0).node.fg.tree, B = origin (params r) := fun B hB => by
      have hB : (if B.root = (params r).genesisRoot then some (origin (params r)) else none) = some B := hB
      split at hB
      · exact (Option.some.inj hB).symm
      · cases hB
    exact ⟨0, ⟨{ h with }, fun B hB => key B hB ▸ origin_honest hc ho⟩, le_rfl, .inl fun B hB => key B hB ▸ rfl⟩
  | succ i ih =>
    by_cases hy : ∃ ev, r.2.events[i]? = some ev ∧ ev.node = v
    · obtain ⟨ev, he, hy⟩ := hy
      have hi := (List.getElem?_eq_some_iff.1 he).1
      have h0 := (Family.cutTime_succ_mem hv hi).1
      refine ⟨evtTime r i, good_atCut hv hi h0 (fun k hk => evtTime_mono hv (Nat.le_of_lt_succ hk) hi) ?_, h0, .inr ⟨i, Nat.lt_succ_self i, hi, rfl⟩⟩
      rw [evtTime_of_getElem he, ← hy]
      exact hv.honest_only ev (List.mem_of_getElem? he)
    · obtain ⟨t, h1, h2, h3⟩ := ih
      rw [(event_other (r := r) (y := v) (i := i) fun ev he h => hy ⟨ev, he, h⟩).2]
      exact ⟨t, h1, h2, h3.imp_right fun ⟨k, a, b⟩ => ⟨k, a.trans (Nat.lt_succ_self i), b⟩⟩

/-- **At each moment every node is in order**, also one that has turned faulty. -/
theorem good_any (hc : Faithful r) (ho : (honest r).Nonempty) (v : V) (T : Nat) : ∃ t, Good t (EpbsRun.at r v T) := by
  rcases at_cases (r := r) v T with ⟨-, he⟩ | ⟨-, e⟩
  · obtain ⟨k, j, e, ℓ, E⟩ := early_of hc.exec he
    rw [E.is]
    exact ⟨_, (good_call hc E.entry E.call E.honest).1⟩
  · rw [e]
    obtain ⟨t, h, -⟩ := good_cut hc ho v (cut r T)
    exact ⟨t, h⟩

/-- **A node has a block other than genesis only after the slot of the block has begun.** -/
theorem has_start (hc : Faithful r) (ho : (honest r).Nonempty) {v : V} {T : Nat} {B : Beacon (Fintype.card V)} (hB : B ∈ (EpbsRun.at r v T).fg.tree) : B.root = (params r).genesisRoot ∨ 4 * B.slot < T := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  -- the slot of a time before step `T`
  have before : ∀ u, 0 ≤ u → u < time r T → B.slot ≤ (params r).slot u → 4 * B.slot < T := by
    intro u h0 h1 h2
    have h3 : 4 * r.1.ΔAC * (B.slot : Int) ≤ u := (ProtocolBlocks.ts_le_iff_le_slot (sp := params r) h0 _).2 (Int.ofNat_le.2 h2)
    have h4 : ((4 * B.slot : Nat) : Int) * r.1.ΔAC < (T : Int) * r.1.ΔAC := by
      refine lt_of_le_of_lt (le_of_eq ?_) (h3.trans_lt h1)
      push_cast; ring
    exact_mod_cast lt_of_mul_lt_mul_right h4 hΔ.le
  rcases at_cases (r := r) v T with ⟨h1, he⟩ | ⟨-, e⟩
  · obtain ⟨k, j, e, ℓ, E⟩ := early_of hv he
    rw [E.is] at hB
    have hg := (good_call hc E.entry E.call E.honest).1
    obtain ⟨u, hu⟩ := hg.fine.noted B hB
    obtain ⟨-, a, b, c⟩ := hg.fine.blocks _ hu
    exact .inr (before u a (b.trans_lt (E.before.trans_eq (by rw [show 4 * (T / 4) + 1 = T by omega]))) c)
  · rw [e] at hB
    obtain ⟨t, hg, h0, ht⟩ := good_cut hc ho v (cut r T)
    rcases ht with ht | ⟨k, hk, hkl, rfl⟩
    · exact .inl (ht B hB)
    · obtain ⟨u, hu⟩ := hg.fine.noted B hB
      obtain ⟨-, a, -, c⟩ := hg.fine.blocks _ hu
      have hT : 0 < T := by
        have he := List.getElem?_eq_getElem hkl
        rcases (lt_cut hv he).1 hk with h | ⟨h, hp⟩
        · rw [← evtTime_of_getElem he] at h
          exact Nat.pos_of_ne_zero fun h' => by subst h'; exact absurd (h0.trans_lt h) (by unfold time; simp)
        · -- a restart is not at time 0
          refine Nat.pos_of_ne_zero fun h' => ?_
          subst h'
          generalize r.2.events[k] = ev at he h hp
          cases ev with
          | restart w u =>
            have := (hc.valid.restart_at_wake w u (List.mem_of_getElem? he)).1
            exact absurd (this.trans_eq h) (by unfold time; simp)
          | _ => cases hp
      exact .inr (before u a (((had_stores hv v hT (.refl)).1 _).1 hu).2 c)

/-! ## Places -/

/-- A block of slot `s` as a proposal, in the store of a node. -/
theorem mem_offers {m : Moment r} {s : Nat} {Q : Proposal V (Spot r)} (h : Q ∈ m.offers s) : ∃ A ∈ m.fg.toFrame.tree, A.slot = s ∧ Q = proposal ⟨A.root⟩ := h

/-- A vote for a place that somebody has fits its slot. -/
theorem fits_of (hc : Faithful r) {s : Nat} {x : Node} {A : Beacon (Fintype.card V)} (hA : A ∈ HonestBlocks r) (e : A.root = (target r s x).block.root) : (target r s x).Fits slot s := by
  by_cases h : Fitting r s x
  · rw [target_fits h]
    obtain ⟨B, hB, e, h1, h2⟩ := h
    have hs : slot (spot r x).block = B.slot := slot_eq hc ⟨hB, e⟩
    exact ⟨hs ▸ h1, fun h => congrArg payload (h2 (hs ▸ h))⟩
  · obtain ⟨i, h, -⟩ := target_not h
    rw [h] at e
    exact absurd e (never_ne hA i)

section Order
variable [Ordered r] (c W η : Time)

theorem slot_bot (hc : Faithful r) (ho : (honest r).Nonempty) : slot (⊥ : Name r) = 0 := slot_eq hc (A := origin (params r)) ⟨origin_honest hc ho, rfl⟩

theorem slot_mono (hc : Faithful r) (ho : (honest r).Nonempty) : StrictMono (slot (r := r)) := by
  intro a b hab
  by_cases hb : ∃ B, Is b B
  · obtain ⟨B, hB, e⟩ := hb
    obtain rfl : (⟨B.root⟩ : Name r) = b := Slots.Name.ext e
    have ha : ∃ A, Is a A := by
      rcases hab.le with h | h | ⟨A, _, hA, -⟩
      · exact absurd h hab.ne
      · exact ⟨origin (params r), origin_honest hc ho, h.symm⟩
      · exact ⟨A, hA⟩
    obtain ⟨A, hA, e⟩ := ha
    obtain rfl : (⟨A.root⟩ : Name r) = a := Slots.Name.ext e
    rw [slot_eq hc ⟨hA, rfl⟩, slot_eq hc ⟨hB, rfl⟩]
    exact Reading.slot_lt (sound hc) hA hB hab
  · have e : a = ⊥ := by
      rcases hab.le with h | h | ⟨_, B, -, hB, -⟩
      · exact absurd h hab.ne
      · exact Slots.Name.ext h
      · exact absurd ⟨B, hB⟩ hb
    rw [e, slot_bot hc ho, show slot b = 1 from dite_eq_right hb]
    exact Nat.one_pos

/-- **What places are** in the run (`TodayEpbs.Placed`). -/
theorem placed (hc : Faithful r) (ho : (honest r).Nonempty) : Placed slot (run r c W η) (record r) justified where
  genesis := slot_bot hc ho
  later := slot_mono hc ho
  proposal s v Q hQ := by
    obtain ⟨A, hA, hs, rfl⟩ := mem_offers hQ.1
    obtain ⟨t, h⟩ := good_any hc ho v (4 * s + 1)
    rw [proposal_eq hc (h.honest hA.1)]
    exact ⟨(slot_eq hc (h.is hA.1)).trans hs, rfl⟩
  start := by
    rintro v t X ⟨A, hA, e, -⟩
    obtain ⟨u, h⟩ := good_any hc ho v t
    refine (has_start hc ho hA).imp (fun h => Slots.Name.ext (e.symm.trans h)) fun h' => ?_
    rwa [slot_eq hc ⟨h.honest hA, e⟩]
  missed := by
    rintro v t b ⟨A, hA, e, -⟩
    exact ⟨A, hA, e, nofun⟩
  fits := by
    rintro v s d x X ⟨y, u, -, -, -, e⟩ ⟨w, t, A, hA, e', -⟩
    obtain rfl := (Prod.mk.inj e).2
    obtain ⟨_, h⟩ := good_any hc ho w t
    exact fits_of hc (h.honest hA) e'
  listed := by
    rintro s v Q hQ x X hX ⟨w, t, B, hB, e', -⟩
    obtain ⟨A, hA, hs, rfl⟩ := mem_offers hQ.1
    obtain ⟨_, h⟩ := good_any hc ho v (4 * (s + 1) + 1)
    obtain ⟨_, h'⟩ := good_any hc ho w t
    rw [proposal_eq hc (h.honest hA.1), hs] at hX
    obtain ⟨y, -, e⟩ := hX
    obtain rfl := (Prod.mk.inj e).2
    exact fits_of hc (h'.honest hB) e'
  height X := rfl
  justified X h J e := by
    obtain ⟨p, -, e⟩ := Option.map_eq_some_iff.1 e
    exact (Prod.mk.inj e).2 ▸ rfl
  leaving := by
    rintro X u h T ⟨p, -, e⟩
    exact (Prod.mk.inj (Prod.mk.inj e).2).2 ▸ rfl

/-! ## Finality -/

omit [Ordered r] in
private theorem passed {votes : Set (V × Nat × Name r)} {p : Nat × Name r} (h : Finality.Record.Passed (Finality.twoThirds V (Name r)) votes p) :
    Finality.Record.Passed (Finality.twoThirds V (Spot r)) (Prod.map id onSpot '' votes) (onSpot p) := by
  have e : {v | (v, p) ∈ votes} ⊆ {v | (v, onSpot p) ∈ Prod.map id onSpot '' votes} := fun v hv => ⟨(v, p), hv, rfl⟩
  exact le_trans h (Nat.mul_le_mul_left 3 (Set.ncard_le_ncard e (Set.toFinite _)))

/-- **The chains of the run follow the rules of finality.** -/
theorem finality_rules (hc : Clean r) : (record r).Rules (Finality.twoThirds V (Spot r)) := by
  have h := (stock hc).rules (sound hc)
  refine ⟨TodayEpbs.tree h.tree, fun b j h1 h2 => ?_, fun b j T e => ?_⟩
  · obtain ⟨T, hT, e, hp⟩ := h.leave b.block j h1 h2
    exact ⟨⟨T, .open⟩, open_le.2 hT, e, passed hp⟩
  · obtain ⟨⟨i, T⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.finalize b.block i T e1
    exact ⟨h1, h2, open_le.2 h3, passed h4, passed h5⟩

/-- A node has the places on the way to those that it has. -/
theorem has_below (hc : Faithful r) {t : Time} {m : Moment r} (h : Good t m) {b a : Spot r} (hb : b ∈ m.has) (ha : a ≤ b) : a ∈ m.has := by
  obtain ⟨B, hB, eB, hp⟩ := hb
  obtain ⟨b, pb⟩ := b
  obtain ⟨a, pa⟩ := a
  obtain rfl : (⟨B.root⟩ : Name r) = b := Slots.Name.ext eB
  rcases ha with ⟨e, e'⟩ | ⟨hlt, e'⟩
  · obtain rfl : a = ⟨B.root⟩ := e
    refine ⟨B, hB, rfl, fun hX => ?_⟩
    rcases e' with e' | e'
    · exact absurd (hX.symm.trans e') (by decide)
    · exact hp (e'.symm.trans hX)
  · obtain ⟨A, hA, eA, -⟩ := (h.isStore.below_iff (sound hc) hB).1 hlt.le
    refine ⟨A, hA, eA, fun hX => ?_⟩
    rcases e' with e' | ⟨c, h1, h2, h3⟩
    · exact absurd (hX.symm.trans e') (by decide)
    · -- the next block is on the payload
      obtain ⟨C, hC, eC, -⟩ := (h.isStore.below_iff (sound hc) hB).1 h2
      obtain rfl : (⟨C.root⟩ : Name r) = c := Slots.Name.ext eC
      obtain rfl : (⟨A.root⟩ : Name r) = a := Slots.Name.ext eA
      have hpar := (Reading.covBy_iff (sound hc) (h.honest hC)).1 h1
      have hon := (onPayload_iff hc (h.is hC)).1 (h3.2 hX)
      have hd := h.fine.pays A hA C hC hpar
      refine h.fine.ready A hA C hC ⟨hpar, Reading.slot_lt (sound hc) (h.honest hA) (h.honest hC) h1.1, hd.resolve_left fun e => ?_⟩
      rw [e] at hon; cases hon

omit [Ordered r] in
/-- A node has finitely many places. -/
theorem has_finite {t : Time} {m : Moment r} (h : Good t m) : m.has.Finite := by
  refine ((h.isStore.finite.prod (Set.toFinite ({.open, .paid, .missed} : Set Payload))).image fun x => (⟨⟨x.1.root⟩, x.2⟩ : Spot r)).subset ?_
  rintro ⟨a, q⟩ ⟨A, hA, e, -⟩
  exact ⟨(A, q), ⟨hA, by cases q <;> simp⟩, congrArg (Place.mk · q) (Slots.Name.ext e)⟩

/-- **What a node knows of finality**, for any quorum rule by which chains justify, except for what honest validators sign (`Framed.Tied`). -/
theorem tied_by (hc : Faithful r) (ho : (honest r).Nonempty) {locked : V → (time : Nat) → Spot r → Prop} {H : Set V} {enough : Spot r → Set V → Prop}
    (justifies : ∀ b h J, justified b = some (h, J) → J ≤ b ∧ (record r).height J = h ∧ Finality.Record.Passed enough ((record r).leaving b) (h, J))
    (signed : ∀ v t, ∀ b ∈ (run r c W η).has v t, ∀ h T, ∀ u ∈ H, (u, h, T) ∈ (record r).leaving b → ∃ t' < t, ∃ w, locked w t' T ∨ T ≤ (knows r w t').root) :
    Tied (record r) justified (knows r) locked (run r c W η) H enough where
  grows a b h := Reading.grows (sound hc) (TodayEpbs.block_le h)
  justifies := justifies
  same v t := rfl
  knows := ⟨fun v t => let ⟨_, h⟩ := good_any hc ho v t; has_finite h, fun v t b hb a ha => let ⟨_, h⟩ := good_any hc ho v t; has_below hc h hb ha⟩
  genesis v t := by
    obtain ⟨_, h⟩ := good_any hc ho v t
    exact ⟨_, h.isStore.genesis_mem, rfl, nofun⟩
  root v t := by
    obtain ⟨_, h⟩ := good_any hc ho v t
    refine (h.isStore.root_final (sound hc)).imp (fun e => congrArg (Place.mk · .open) (Slots.Name.ext e)) fun ⟨A, hA, i, e⟩ => ?_
    exact ⟨⟨⟨A.root⟩, .open⟩, ⟨A, hA, rfl, nofun⟩, i, congrArg (Option.map onSpot) e⟩
  pair v t p e := by
    obtain ⟨_, h⟩ := good_any hc ho v t
    obtain ⟨q, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨A, hA, e⟩ := h.isStore.pair_justified (sound hc) e1
    exact ⟨⟨⟨A.root⟩, .open⟩, ⟨A, hA, rfl, nofun⟩, congrArg (Option.map onSpot) e⟩
  signed := signed

/-- The same for a fixed set. -/
theorem tied_of (hc : Clean r) (ho : (honest r).Nonempty) {locked : V → (time : Nat) → Spot r → Prop}
    (signed : ∀ v t, ∀ b ∈ (run r c W η).has v t, ∀ h T, ∀ u ∈ honest r, (u, h, T) ∈ (record r).leaving b → ∃ t' < t, ∃ w, locked w t' T ∨ T ≤ (knows r w t').root) :
    Tied (record r) justified (knows r) locked (run r c W η) (honest r) := by
  refine tied_by c W η hc ho (fun b h J e => ?_) signed
  obtain ⟨⟨i, T⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  obtain ⟨h1, h2, h3⟩ := (stock hc).justifies (sound hc) e1
  exact ⟨open_le.2 h1, h2, passed h3⟩

/-! ## Blocks and roots over time -/

omit [Ordered r] in
/-- A node never forgets a place. -/
theorem stores (hc : Faithful r) (v : V) {T T' : Nat} (h : T ≤ T') : (EpbsRun.at r v T).has ⊆ (EpbsRun.at r v T').has := (later hc.exec v h).has

/-- **A root never moves back.** -/
theorem climbs (hc : Faithful r) (ho : (honest r).Nonempty) (v : V) {T T' : Nat} (h : T ≤ T') : (EpbsRun.at r v T).root ≤ (EpbsRun.at r v T').root := by
  obtain ⟨_, h1⟩ := good_any hc ho v T
  obtain ⟨_, h2⟩ := good_any hc ho v T'
  exact (later hc.exec v h).root_le h2.honest (Goldilocks.Store.cache_invariants _ _ _ _ h2.fine.reach).1 (Goldilocks.Store.cache_invariants _ _ _ _ h1.fine.reach).1

/-- **A block, as a proposal, is directly on its parent.** -/
theorem proposal_covers (hc : Faithful r) (ho : (honest r).Nonempty) {A : Beacon (Fintype.card V)} (hA' : A ∈ HonestBlocks r) (hs : 0 < A.slot) : (proposal (⟨A.root⟩ : Name r)).parent ⋖ (proposal (⟨A.root⟩ : Name r)).block := by
  have hne : (⟨A.root⟩ : Name r) ≠ ⊥ := fun e => by
    have h1 : slot (⟨A.root⟩ : Name r) = A.slot := slot_eq hc ⟨hA', rfl⟩
    rw [e, slot_bot hc ho] at h1
    omega
  have hlt := Reading.parent_lt (sound hc) hne
  have hcov : Reading.parent (⟨A.root⟩ : Name r) ⋖ ⟨A.root⟩ := ⟨hlt, fun a h1 h2 => (Reading.parent_next (sound hc) h1.le h2.le).elim (fun e => h1.ne e.symm) h2.ne⟩
  rw [Reading.parent_eq (sound hc) hA'] at hlt hcov
  rw [proposal_eq hc hA']
  let q : Payload := if A.acPayload.parentPayload.isSome then .paid else .missed
  have hq : q ≠ .open := by dsimp only [q]; split <;> decide
  have hle : (⟨⟨A.parent.getD ep.genesisRoot⟩, q⟩ : Spot r) ≤ ⟨⟨A.root⟩, .open⟩ := .inr ⟨hlt, .inr ⟨_, hcov, le_rfl, by
    rw [onPayload_iff hc ⟨hA', rfl⟩]
    dsimp only [q]
    split <;> simp_all⟩⟩
  refine ⟨lt_of_le_of_ne hle fun e => hlt.ne (congrArg Place.block e), fun X h1 h2 => ?_⟩
  -- a place in between is one of the parent, or of the block
  rcases (TodayEpbs.block_le h1.le).eq_or_lt with e | e
  · exact ((TodayEpbs.same_block h1.le e).elim hq fun e => h1.ne e)
  · have e' := (TodayEpbs.block_le h2.le).eq_or_lt.resolve_right (hcov.2 e)
    rcases TodayEpbs.same_block h2.le e' with h3 | h3
    · exact h2.ne (Place.ext e' h3)
    · exact h2.ne h3

/-- **A proposal is a new block directly on its parent** (also `Quick.Rule.direct`), and comes with this block. -/
theorem onParent (hc : Faithful r) (ho : (honest r).Nonempty) (s : Nat) (v : V) : ∀ Q ∈ (run r c W η).received s v, Q.parent ⋖ Q.block ∧ Q.block ∈ (run r c W η).has v (4 * s + 1) := by
  intro Q hQ
  obtain ⟨A, hA, hs, rfl⟩ := mem_offers hQ.1
  obtain ⟨_, h⟩ := good_any hc ho v (4 * s + 1)
  refine ⟨proposal_covers hc ho (h.honest hA.1) (hs ▸ hQ.2), ?_⟩
  rw [proposal_eq hc (h.honest hA.1)]
  exact ⟨A, hA.1, rfl, nofun⟩

end Order

end Consensus.Layers.Slots.EpbsRun
end
