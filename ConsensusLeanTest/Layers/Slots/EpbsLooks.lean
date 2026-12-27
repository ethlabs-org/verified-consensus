module
public import ConsensusLeanTest.Layers.Slots.EpbsPlaces
public import ConsensusLeanTest.Layers.Slots.EpbsVotes
public import ConsensusLeanTest.Layers.Slots.EpbsAdds
public import ConsensusLeanTest.Layers.Slots.EpbsStock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore

public section

/-! # The votes that an ePBS node looks at in a run

Today's node reads its votes of a slot with a cut: it takes a vote that came before, and lets it
support a block if the block and its payload came before too. `Good.sameVotes` says that these are
the votes of the level, for any cut. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Chain Epbs Framed Goldilocks.AC

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-! ## Names of what never comes -/

theorem honest_finite (r : (epbsSystem ep V).Run) : (HonestBlocks r).Finite := by
  refine Set.Finite.subset (Set.finite_iUnion fun y : V => (Set.finite_le_nat r.2.events.length).biUnion fun i _ =>
    (Goldilocks.Store.accepted_tree _ _ _ _ (reachable_atCut (r := r) y i)).1) ?_
  rintro B ⟨y, i, t, hi, -, -, -, hB⟩
  exact Set.mem_iUnion.2 ⟨y, Set.mem_biUnion (Set.mem_ofPred.2 hi) hB⟩

variable [Nonempty V]

theorem never_ne {A : Beacon (Fintype.card V)} (hA : A ∈ HonestBlocks r) (i : Nat) : A.root ≠ (never r i).root := by
  have h : A.root ≤ sSup {a | ∃ A ∈ HonestBlocks r, A.root = a} := le_csSup ((honest_finite r).image _).bddAbove ⟨A, hA, rfl⟩
  change A.root ≠ sSup {a | ∃ A ∈ HonestBlocks r, A.root = a} + 1 + i
  omega

theorem never_inj {i j : Nat} (h : never r i = never r j) : i = j := by
  have : sSup {a | ∃ A ∈ HonestBlocks r, A.root = a} + 1 + i = sSup {a | ∃ A ∈ HonestBlocks r, A.root = a} + 1 + j := congrArg Slots.Name.root h
  omega

/-- What a vote of slot `s` for this block supports. -/
@[expose] def Fitting (r : (epbsSystem ep V).Run) (s : Nat) (x : Node) : Prop := ∃ A ∈ HonestBlocks r, A.root = x.root ∧ A.slot ≤ s ∧ (A.slot = s → x.status = .pending)

theorem target_fits {s : Nat} {x : Node} (h : Fitting r s x) : target r s x = spot r x := ite_eq_left h
theorem target_not {s : Nat} {x : Node} (h : ¬ Fitting r s x) : ∃ i, target r s x = ⟨never r i, .open⟩ ∧ i = 3 * x.root + (match x.status with | .pending => 0 | .full => 1 | .empty => 2) :=
  ⟨_, ite_eq_right h, rfl⟩

theorem status_payload (s : Status) : EpbsRules.status (payload s) = s := by cases s <;> rfl

theorem node_spot (x : Node) : EpbsRules.node Slots.Name.root (spot r x) = x := by
  obtain ⟨a, s⟩ := x
  exact congrArg (Node.mk a) (status_payload s)

/-- **Different targets stay different.** -/
theorem target_injective (s : Nat) : (target r s).Injective := by
  intro x y e
  by_cases hx : Fitting r s x <;> by_cases hy : Fitting r s y
  · rw [target_fits hx, target_fits hy] at e
    rw [← node_spot (r := r) x, e, node_spot]
  · obtain ⟨A, hA, e1, e2⟩ := hx
    obtain ⟨i, h, -⟩ := target_not hy
    rw [target_fits ⟨A, hA, e1, e2⟩, h] at e
    exact (never_ne hA i (e1.trans (congrArg (fun X : Spot r => X.block.root) e))).elim
  · obtain ⟨A, hA, e1, e2⟩ := hy
    obtain ⟨i, h, -⟩ := target_not hx
    rw [target_fits ⟨A, hA, e1, e2⟩, h] at e
    exact (never_ne hA i (e1.trans (congrArg (fun X : Spot r => X.block.root) e.symm))).elim
  · obtain ⟨i, h, hi⟩ := target_not hx
    obtain ⟨j, h', hj⟩ := target_not hy
    rw [h, h'] at e
    have := never_inj (congrArg Place.block e)
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    cases x <;> cases y <;> dsimp only at hi hj <;> first | exact congrArg (Node.mk · _) (by omega) | (exfalso; omega)

/-! ## The votes before a cut -/

theorem of_lt_top (t : Time) : ETime.of t < ⊤ := WithBot.coe_lt_coe.2 (WithTop.coe_lt_top t)

theorem of_lt_of {t u : Time} : ETime.of t < ETime.of u ↔ t < u := WithBot.coe_lt_coe.trans WithTop.coe_lt_coe

namespace Moment

/-- The votes of slot `s` that came before the cut. -/
@[expose] def headsBy (m : Moment r) (s : Nat) (cut : ETime) : Chain.Votes V (Spot r) := {x | ∃ y u, (y, u) ∈ m.ac.heads ∧ y.slot = s ∧ ETime.of u < cut ∧ x = (r.2.key y.signer, target r s y.target)}

/-- The places that the node has from before the cut. -/
@[expose] def hasBy (m : Moment r) (cut : ETime) : Set (Spot r) := {X | ∃ A u, (A, u) ∈ m.ac.blocks ∧ ETime.of u < cut ∧ A.root = X.block.root ∧
  (X.payload = .paid → ∃ P u, (P, u) ∈ m.ac.envelopes ∧ ETime.of u < cut ∧ P.Binds A id)}

end Moment

namespace Good
variable {t : Time} {m : Moment r}

theorem hasBy_top (h : Good t m) : m.hasBy ⊤ = m.has := by
  ext X
  constructor
  · rintro ⟨A, u, hA, -, e, hp⟩
    refine ⟨A, (h.fine.blocks _ hA).1, e, fun hX => ?_⟩
    obtain ⟨P, w, hP, -, hb⟩ := hp hX
    obtain ⟨-, -, u', -, hu'⟩ := h.fine.envelopes _ hP
    exact ⟨P, ⟨w, hP⟩, hb, u', hu'⟩
  · rintro ⟨A, hA, e, hp⟩
    obtain ⟨u, hu⟩ := h.fine.noted A hA
    refine ⟨A, u, hu, of_lt_top _, e, fun hX => ?_⟩
    obtain ⟨P, ⟨w, hP⟩, hb, -⟩ := hp hX
    exact ⟨P, w, hP, of_lt_top _, hb⟩

/-- **Which votes support something**, for today's node and the level. -/
theorem supports [Ordered r] (hc : Clean r) (h : Good t m) {s : Nat} {y : HeadVote (Fintype.card V)} (hs : y.slot = s) {cut : ETime} :
    m.ac.headStamp m.fg.toFrame y < cut ↔ target r s y.target ∈ m.hasBy cut ∧ m.root ≤ target r s y.target := by
  have hF : m.fg.F ∈ m.fg.tree := (Goldilocks.Store.cache_invariants _ _ _ _ h.fine.reach).1
  refine (AC.headStamp_lt_iff (n := Fintype.card V)).trans ?_
  constructor
  · rintro ⟨⟨B, hB, e, h1, h2⟩, ⟨C, u, hC, eC, hu⟩, hf⟩
    have fit : Fitting r s y.target := ⟨B, h.honest hB.1, e, hs ▸ h1, fun e => h2 (e.trans hs.symm)⟩
    rw [target_fits fit]
    refine ⟨⟨C, u, hC, hu, eC, fun hp => ?_⟩, open_le.2 ?_⟩
    · have hst : y.target.status = .full := by
        rw [← status_payload y.target.status]
        exact congrArg EpbsRules.status hp
      obtain ⟨P, w, hP, hw, D, _, hD, eD, hb⟩ := hf hst
      obtain rfl : C = D := h.fine.one (h.fine.blocks _ hC).1 (h.fine.blocks _ hD).1 (eC.trans eD.symm)
      exact ⟨P, w, hP, hw, hb⟩
    · have := (h.isStore.le_iff (sound hc) hF hB.1).2 hB.2
      rwa [show (⟨B.root⟩ : Name r) = (spot r y.target).block from Slots.Name.ext e] at this
  · rintro ⟨⟨A, u, hA, hu, e, hp⟩, hr⟩
    have hAt := (h.fine.blocks _ hA).1
    have fit : Fitting r s y.target := by
      by_contra hn
      obtain ⟨i, h', -⟩ := target_not hn
      rw [h'] at e
      exact never_ne (h.honest hAt) i e
    rw [target_fits fit] at e hp hr
    obtain ⟨B, hB, e1, h1, h2⟩ := fit
    obtain rfl := (sound hc).coherent.1 hB (h.honest hAt) (e1.trans e.symm)
    have hFB : m.fg.Anc m.fg.F B := (h.isStore.le_iff (sound hc) hF hAt).1 (by
      rw [show (⟨B.root⟩ : Name r) = (spot r y.target).block from Slots.Name.ext e]; exact open_le.1 hr)
    refine ⟨⟨B, ⟨hAt, hFB⟩, e, hs ▸ h1, fun e' => h2 (e'.trans hs)⟩, ⟨B, u, hA, e, hu⟩, fun hst => ?_⟩
    obtain ⟨P, w, hP, hw, hb⟩ := hp (congrArg payload hst)
    exact ⟨P, w, hP, hw, B, u, hA, e, hb⟩

/-- **The votes of a node are those of the level**, with any cut. -/
theorem sameVotes [Ordered r] (hc : Clean r) (h : Good t m) (s : Nat) (cut : ETime) (time : Nat) :
    EpbsRules.SameVotes Slots.Name.root r.2.key.symm m.fg.toFrame ⟨m.headsBy s cut, {x ∈ m.headsBy s cut | x.2 ∈ m.hasBy cut ∧ m.root ≤ x.2}, time⟩ (m.ac.headView m.fg.toFrame s cut) (target r s) := by
  have hF : m.fg.F ∈ m.fg.tree := (Goldilocks.Store.cache_invariants _ _ _ _ h.fine.reach).1
  have held : ∀ y, y ∈ (m.ac.headView m.fg.toFrame s cut).held ↔ ∃ u, (y, u) ∈ m.ac.heads ∧ y.slot = s ∧ ETime.of u < cut := fun y => AC.mem_read_held
  have supp := fun y hs => h.supports hc (y := y) (s := s) hs (cut := cut)
  have sup : ∀ y, y ∈ (m.ac.headView m.fg.toFrame s cut).support ↔ y ∈ (m.ac.headView m.fg.toFrame s cut).held ∧ m.ac.headStamp m.fg.toFrame y < cut := fun y => AC.mem_read_support
  have all : ∀ x X, (x, X) ∈ m.headsBy s cut ↔ ∃ y ∈ (m.ac.headView m.fg.toFrame s cut).held, y.signer = r.2.key.symm x ∧ target r s y.target = X := by
    intro x X
    constructor
    · rintro ⟨y, u, hy, hs, hu, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨y, (held y).2 ⟨u, hy, hs, hu⟩, (r.2.key.symm_apply_apply _).symm, rfl⟩
    · rintro ⟨y, hy, e, rfl⟩
      obtain ⟨u, hy, hs, hu⟩ := (held y).1 hy
      exact ⟨y, u, hy, hs, hu, by rw [e, r.2.key.apply_symm_apply]⟩
  refine ⟨target_injective s, all, fun x X => ?_, fun y hy => ((sup y).1 hy).1, fun y hy y' hy' => ?_, fun y hy => ?_⟩
  · constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨y, hy, e, rfl⟩ := (all x X).1 h1
      obtain ⟨_, _, hs, _⟩ := (held y).1 hy
      exact ⟨y, (sup y).2 ⟨hy, (supp y hs).2 h2⟩, e, rfl⟩
    · rintro ⟨y, hy, e, rfl⟩
      obtain ⟨hy, h2⟩ := (sup y).1 hy
      obtain ⟨_, _, hs, _⟩ := (held y).1 hy
      exact ⟨(all x _).2 ⟨y, hy, e, rfl⟩, (supp y hs).1 h2⟩
  · obtain ⟨_, _, hs, _⟩ := (held y).1 hy
    obtain ⟨_, _, hs', _⟩ := (held y').1 hy'
    exact hs.trans hs'.symm
  · obtain ⟨hy, h2⟩ := (sup y).1 hy
    obtain ⟨_, _, hs, _⟩ := (held y).1 hy
    obtain ⟨⟨B, hB, e, h1, h3⟩, -⟩ := AC.headStamp_lt_iff.1 h2
    have fit : Fitting r s y.target := ⟨B, h.honest hB.1, e, hs ▸ h1, fun e => h3 (e.trans hs.symm)⟩
    rw [target_fits fit]
    exact ⟨node_spot _, B, hB, e⟩

/-- **The votes that count for a result**: all of the slot are heard, and those from before the cut support something. -/
theorem sameCounts [Ordered r] (hc : Clean r) (h : Good t m) (s time : Nat) :
    let cut := ETime.of ((params r).ts s + 2 * (params r).Δ)
    EpbsRules.SameVotes Slots.Name.root r.2.key.symm m.fg.toFrame ⟨m.headsBy s ⊤, {x ∈ m.headsBy s cut | x.2 ∈ m.hasBy cut ∧ m.root ≤ x.2}, time⟩ (EpbsRules.counts (params r) m.ac m.fg.toFrame s) (target r s) := by
  intro cut
  have h1 := h.sameVotes hc s ⊤ time
  have h2 := h.sameVotes hc s cut time
  refine ⟨h1.inj, h1.all, h2.resolved, fun y hy => ?_, h1.slot, h2.known⟩
  obtain ⟨u, hu, hs, -⟩ := AC.mem_read_held.1 (h2.sub hy)
  exact (AC.mem_read_held (stamp := m.ac.headStamp m.fg.toFrame)).2 ⟨u, hu, hs, of_lt_top u⟩

/-- Before slot `s` is counted, the votes of the slot are all that the node has of it. -/
theorem heads_eq (h : Good t m) {s : Nat} (ht : t < time r (4 * s + 6)) : m.headsBy s ⊤ = m.heads s := by
  ext x
  constructor
  · rintro ⟨y, u, hy, hs, -, e⟩; exact ⟨y, u, hy, (h.fine.heads _ hy).1.trans_lt ht, hs, e⟩
  · rintro ⟨y, u, hy, -, hs, e⟩; exact ⟨y, u, hy, hs, of_lt_top u, e⟩

/-- **The votes that a node has of slot `s`**, before it counts this slot. -/
theorem sameHeads [Ordered r] (hc : Clean r) (h : Good t m) {s : Nat} (ht : t < EpbsRun.time r (4 * s + 6)) (time : Nat) :
    EpbsRules.SameVotes Slots.Name.root r.2.key.symm m.fg.toFrame ⟨m.heads s, {x ∈ m.heads s | x.2 ∈ m.has ∧ m.root ≤ x.2}, time⟩ (m.ac.headView m.fg.toFrame s ⊤) (target r s) := by
  have := h.sameVotes hc s ⊤ time
  rwa [h.heads_eq ht, h.hasBy_top] at this
end Good

/-! ## At a tick -/

/-- Except when it votes, the level reads a node before its tick. -/
theorem at_eq {v : V} {T : Nat} (h : T % 4 ≠ 1) : EpbsRun.at r v T = atTick r v T := dite_eq_right fun h' => h h'.1

omit [Nonempty V] in
theorem cut_le {T T' : Nat} (h : time r T ≤ time r T') : cut r T ≤ cut r T' :=
  List.countP_mono_left fun _ _ he => decide_eq_true ((of_decide_eq_true he).elim (fun h' => .inl (h'.trans_le h)) fun h' => h.eq_or_lt.elim (fun h => .inr ⟨h'.1.trans h, h'.2⟩) fun h => .inl (h'.1.trans_lt h))

/-- **A node before its tick**, if it is honest then. -/
theorem good_atTick (hv : (epbsSystem ep V).Valid r) {v : V} {T : Nat} (hy : r.2.point.HonestAt v (time r T)) : Good (time r T) (atTick r v T) := by
  refine good_atCut hv List.countP_le_length (mul_nonneg (Int.natCast_nonneg T) r.1.ΔAC_pos.le) (fun k hk => ?_) hy
  have hkl : k < r.2.events.length := hk.trans_le List.countP_le_length
  have he := List.getElem?_eq_getElem hkl
  rw [evtTime_of_getElem he]
  exact ((lt_cut hv he).1 hk).elim le_of_lt fun h => h.1.le

/-- **What a node had at an earlier tick**, read off a later moment. -/
theorem has_atTick (hv : (epbsSystem ep V).Valid r) {v : V} {T : Nat} (hT : 0 < T) (hy : r.2.point.HonestAt v (time r T)) {m : Moment r}
    (hs : Stores (n := Fintype.card V) (time r T ≤ ·) (Reads.atCut r v (cut r T)).node.ac m.ac) : (atTick r v T).has = m.hasBy (ETime.of (time r T)) := by
  obtain ⟨h1, h2, -⟩ := had_stores hv v hT hs
  rw [← (good_atTick hv hy).hasBy_top]
  ext X
  constructor
  · rintro ⟨A, u, hA, -, e, hp⟩
    have hA' := (h1 (A, u)).1 hA
    refine ⟨A, u, hA'.1, of_lt_of.2 hA'.2, e, fun hX => ?_⟩
    obtain ⟨P, w, hP, -, hb⟩ := hp hX
    have hP' := (h2 (P, w)).1 hP
    exact ⟨P, w, hP'.1, of_lt_of.2 hP'.2, hb⟩
  · rintro ⟨A, u, hA, hu, e, hp⟩
    refine ⟨A, u, (h1 (A, u)).2 ⟨hA, of_lt_of.1 hu⟩, of_lt_top u, e, fun hX => ?_⟩
    obtain ⟨P, w, hP, hw, hb⟩ := hp hX
    exact ⟨P, w, (h2 (P, w)).2 ⟨hP, of_lt_of.1 hw⟩, of_lt_top w, hb⟩

/-- **And its votes**, if it did not restart since. -/
theorem heads_atTick (hv : (epbsSystem ep V).Valid r) {v : V} {T s : Nat} (hT : T ≤ 4 * s + 6) {m : Moment r}
    (hp : Pools (n := Fintype.card V) (time r T ≤ ·) (Reads.atCut r v (cut r T)).node.ac m.ac) : (atTick r v T).heads s = m.headsBy s (ETime.of (time r T)) := by
  have h1 := (had_votes hv v hp).1
  have hle : time r T ≤ time r (4 * s + 6) := mul_le_mul_of_nonneg_right (by exact_mod_cast hT) r.1.ΔAC_pos.le
  ext x
  constructor
  · rintro ⟨y, u, hy, -, hs, e⟩
    have h := (h1 (y, u)).1 hy
    exact ⟨y, u, h.1, hs, of_lt_of.2 h.2, e⟩
  · rintro ⟨y, u, hy, hs, hu, e⟩
    exact ⟨y, u, (h1 (y, u)).2 ⟨hy, of_lt_of.1 hu⟩, (of_lt_of.1 hu).trans_le hle, hs, e⟩

/-- **When a node counts slot `s`**, it uses the votes of the level: all that it has now, and those that it could resolve 4 delays ago. -/
theorem count_votes [Ordered r] (hc : Clean r) (c W η : Time) {v : V} {s : Nat} (hy : r.2.point.HonestAt v (time r (4 * s + 6)))
    (ha : ∀ u, time r (4 * s + 2) ≤ u → u ≤ time r (4 * s + 6) → r.1.awake v u = true) :
    let m := atTick r v (4 * s + 6)
    EpbsRules.SameVotes Slots.Name.root r.2.key.symm m.fg.toFrame ⟨(run r c W η).seen v s 6, ((run r c W η).look v s 2 (4 * s + 6)).resolved, 4 * s + 6⟩
      (EpbsRules.counts (params r) m.ac m.fg.toFrame s) (target r s) := by
  intro m
  have hv := hc.exec
  have hle : time r (4 * s + 2) ≤ time r (4 * s + 6) := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4 * s + 2 ≤ 4 * s + 6)) r.1.ΔAC_pos.le
  have hy2 : r.2.point.HonestAt v (time r (4 * s + 2)) := fun hf => hy (r.2.point.faultyAt_mono hle hf)
  have g := good_atTick hv hy
  obtain ⟨hs, hp⟩ := since_cut hv v (cut_le hle)
  have hp := hp _ ha fun k hk hkl => by
    have he := List.getElem?_eq_getElem hkl
    rw [evtTime_of_getElem he]
    exact ((lt_cut hv he).1 hk).elim le_of_lt fun h => h.1.le
  have key := g.sameCounts hc s (4 * s + 6)
  have e2 : (params r).ts s + 2 * (params r).Δ = time r (4 * s + 2) := by
    change 4 * r.1.ΔAC * (s : Int) + 2 * r.1.ΔAC = ((4 * s + 2 : Nat) : Int) * r.1.ΔAC
    push_cast; ring
  dsimp only at key
  rw [e2, ← heads_atTick hv (by omega) (m := m) hp, ← has_atTick hv (by omega) hy2 hs] at key
  have e6 : (run r c W η).seen v s 6 = m.headsBy s ⊤ := by
    change (EpbsRun.at r v (4 * s + 6)).heads s = _
    rw [at_eq (by omega)]
    -- each vote of the pool came before this tick
    ext x
    have h1 := (heard_before hv v (4 * s + 6)).1
    constructor
    · rintro ⟨y, u, hy, -, hs, e⟩; exact ⟨y, u, hy, hs, of_lt_top u, e⟩
    · rintro ⟨y, u, hy, hs, -, e⟩; exact ⟨y, u, hy, h1 _ hy, hs, e⟩
  have e2' : ((run r c W η).look v s 2 (4 * s + 6)).resolved = {x ∈ (atTick r v (4 * s + 2)).heads s | x.2 ∈ (atTick r v (4 * s + 2)).has ∧ m.root ≤ x.2} := by
    change {x ∈ (EpbsRun.at r v (4 * s + 2)).heads s | x.2 ∈ (EpbsRun.at r v (4 * s + 2)).has ∧ (EpbsRun.at r v (4 * s + 6)).root ≤ x.2} = _
    rw [at_eq (by omega), at_eq (by omega)]
  rw [e6, e2']
  exact key

end Consensus.Layers.Slots.EpbsRun
end
