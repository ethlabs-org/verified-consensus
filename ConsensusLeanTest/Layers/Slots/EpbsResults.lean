module
public import ConsensusLeanTest.Layers.Optimistic.Rule
public import ConsensusLeanTest.Layers.Slots.EpbsVotes
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Check.Guide
import ConsensusLeanTest.Layers.Check.Chain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

public section

/-! # Today's ePBS node and the level find the same result, and confirm early alike

* `fit_view`, `fit_views`: which votes support something in today's node.
* `result_iff`: the result of the count is today's `getConfirmation`.
* `select_allowed`: what today's node confirms early (`optimisticSelect`) is allowed in the level.
* `select_must`: whenever the level asks for an early confirmation, today's node makes one.

Today's node picks the deepest node that passes a test. `deepest_is` turns this into the greatest
place. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRules

open Consensus EpbsGoldilocks Chain Epbs Framed Relation TodayEpbs

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop}
  {sp : Goldilocks.AC.ACParams} {name slot : B → Nat} {who : V ≃ Fin sp.n}
  {held sampled : Envelope sp.n → Prop} {Φ : Frame sp.n} {l : Limits (Place onPayload)}
  {S : Look V (Place onPayload)} {D : Declaration sp.n Node} {place : Node → Place onPayload}
  {m : Nat}

omit [Finite V] [OrderBot B] in
/-- The greatest place with a property is the deepest node with it. -/
theorem Sees.deepest_is (h : Sees name slot held sampled Φ l) {p : Node → Prop}
    (hp : ∀ y, p y → ∃ C ∈ Φ.tree, C.root = y.root) {R : Place onPayload}
    (hR : IsGreatest {Y | In name Φ Y ∧ p (node name Y)} R) :
    Confirmation.deepest Φ p = some (node name R) := by
  refine Confirmation.deepest_eq_of_top h.ok.finite h.ok.coherent.1 hR.1.2 (fun y hy => ?_) hp
  obtain ⟨Y, rfl⟩ := h.place (hp y hy)
  exact (h.extends_iff (hp _ hy) hR.1.1).2 (hR.2 ⟨hp _ hy, hy⟩)

omit [Finite V] [OrderBot B] in
/-- If there is a deepest node, and any two places with the property are on one chain, then it is
the greatest place. -/
theorem Sees.deepest_from (h : Sees name slot held sampled Φ l) {p : Node → Prop}
    (hp : ∀ y, p y → ∃ C ∈ Φ.tree, C.root = y.root) {x : Node}
    (hx : Confirmation.deepest Φ p = some x) : ∃ R : Place onPayload, node name R = x ∧
      In name Φ R ∧ p x ∧ ∀ Y, In name Φ Y → p (node name Y) → OneChain Y R → Y ≤ R := by
  have h1 := (Confirmation.deepest_spec hx).1
  obtain ⟨R, rfl⟩ := h.place (onPayload := onPayload) (hp x h1)
  refine ⟨R, rfl, hp _ h1, h1, fun Y hY hpY ho => ?_⟩
  refine (h.extends_iff hY (hp _ h1)).1 (Confirmation.extends_deepest h.ok.finite
    h.ok.coherent.1 hx hpY (ho.imp (h.extends_iff hY (hp _ h1)).2 (h.extends_iff (hp _ h1) hY).2))

/-- Today's node lets no other vote support anything. -/
theorem fit_view (A : State sp.n) (m : Nat) (cut : Goldilocks.AC.ETime)
    (h : Set.InjOn (fun C : Beacon sp.n => C.root) Φ.tree) : Fit Φ m (A.headView Φ m cut) := by
  classical
  intro y hy C hC e
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
  have hs : y.slot = m := by
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at h1
    obtain ⟨e, ⟨-, h3, -⟩, rfl⟩ := h1
    exact h3
  unfold State.headStamp at h2
  split_ifs at h2 with h3
  · obtain ⟨E, hE, h4, h5, h6⟩ := h3
    obtain rfl := h hE hC (h4.trans e.symm)
    exact ⟨hs ▸ h5, fun h7 => h6 (h7.trans hs.symm)⟩
  · exact absurd h2 not_top_lt

/-- The same for the votes that a proposer or a voter uses, also for those that it takes from a
proposal. -/
theorem fit_views (A : State sp.n) (t : Time) (p : Bool)
    (h : Set.InjOn (fun C : Beacon sp.n => C.root) Φ.tree) :
    Fit Φ (sp.slot t - 1) (AC.views sp A Φ t p) := by
  classical
  have base := fun cut => fit_view (Φ := Φ) A (sp.slot t - 1) cut h
  unfold AC.views
  dsimp only
  split_ifs with h1 h2
  · exact fun y hy => absurd hy (Finset.notMem_empty _)
  · exact base _
  · -- each declared vote is of the slot, and today's node resolves it
    unfold Declaration.merge
    generalize List.map _ _ = ds
    have h3 := base (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot t)))
    revert h3
    generalize A.headView Φ (sp.slot t - 1) _ = D
    induction ds generalizing D with
    | nil => exact id
    | cons d ds ih =>
      intro h3
      rw [List.foldl_cons]
      refine ih _ fun y hy C hC e => ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter] at hy
      rcases hy with hy | ⟨⟨⟨-, hs, -⟩, -⟩, h5⟩
      · exact h3 y hy C hC e
      unfold State.headStamp at h5
      split_ifs at h5 with h6
      · obtain ⟨E, hE, h7, h8, h9⟩ := h6
        obtain rfl := h hE hC (h7.trans e.symm)
        exact ⟨hs ▸ h8, fun h7 => h9 (h7.trans hs.symm)⟩
      · exact absurd h5 (lt_irrefl _)

omit [Finite V] [OrderBot B] in
/-- A place that somebody supports is a candidate of today's node. -/
theorem candidate (h : Sees name slot held sampled Φ l) (v : SameVotes name who Φ S D place)
    (hf : Fit Φ m D) {x : V} {X Y : Place onPayload} (hY : (x, Y) ∈ S.resolved)
    (hXY : X ≤ Y) (hr : l.root ≤ X) :
    In name Φ X ∧ Confirmation.Candidate Φ m (node name X) := by
  obtain ⟨y, hy, -, rfl⟩ := (v.resolved x Y).1 hY
  obtain ⟨h1, hYi⟩ := v.known y hy
  have hX := h.down hYi hXY (block_le hr)
  obtain ⟨C, hC, eC⟩ := hX
  obtain ⟨G, hG, eG⟩ := hYi
  refine ⟨⟨C, hC, eC⟩, C, hC, h.ok.rooted.2 C hC, eC, ?_⟩
  obtain ⟨h2, h3⟩ := hf y hy G hG (eG.trans (congrArg Node.root h1))
  by_cases hp : X.payload = .open
  · exact .inl (status_pending.2 hp)
  refine .inr ?_
  rcases (block_le hXY).eq_or_lt with e | e
  · obtain rfl : G = C := h.ok.coherent.1 hG hC (eG.trans ((congrArg name e.symm).trans eC.symm))
    refine h2.lt_of_ne fun h4 => hp ?_
    have h5 := (same_block hXY e).resolve_left hp
    have h6 := h3 h4
    rw [← h1, ← h5] at h6
    exact status_pending.1 h6
  · have h4 := Goldilocks.Anc.slot_le h.ok.coherent ((h.anc_iff hC hG eC eG).2 (block_le hXY))
    exact (h4.2 fun e' => e.ne (h.inj (eC.symm.trans ((congrArg _ e').trans eG)))).trans_le h2

/-- **The result of a count is that of today's node.** -/
theorem result_iff (h : Sees name slot held sampled Φ l) (v : SameVotes name who Φ S D place)
    (hf : Fit Φ m D) :
    (∀ R, IsGreatest {C | l.root ≤ C ∧ Majority (fun _ A => A.ncard) m S.resolved S.all C} R →
      Confirmation.getConfirmation Φ m D = some (node name R)) ∧
    ∀ x, Confirmation.getConfirmation Φ m D = some x → ∃ R, node name R = x ∧
      IsGreatest {C | l.root ≤ C ∧ Majority (fun _ A => A.ncard) m S.resolved S.all C} R := by
  have hc := Paper.numbersCount V
  have key : ∀ C : Place onPayload,
      (l.root ≤ C ∧ Majority (fun _ A => A.ncard) m S.resolved S.all C) ↔
        In name Φ C ∧ Confirmation.Candidate Φ m (node name C) ∧
          D.participants.card < 2 * D.score (Extends Φ (node name C)) := by
    intro C
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨x, Y, hY, hCY⟩ := voter hc h2
      obtain ⟨h3, h4⟩ := candidate h v hf hY hCY h1
      exact ⟨h3, h4, (v.majority_iff h h3 m).1 h2⟩
    · exact fun ⟨h1, _, h2⟩ => ⟨h.root_le h1, (v.majority_iff h h1 m).2 h2⟩
  have hp : ∀ y, Confirmation.Candidate Φ m y ∧
      D.participants.card < 2 * D.score (Extends Φ y) → ∃ C ∈ Φ.tree, C.root = y.root :=
    fun y hy => let ⟨⟨C, hC, _, e, _⟩, _⟩ := hy; ⟨C, hC, e⟩
  have eq : {C | l.root ≤ C ∧ Majority (fun _ A => A.ncard) m S.resolved S.all C} =
      {C | In name Φ C ∧ Confirmation.Candidate Φ m (node name C) ∧
        D.participants.card < 2 * D.score (Extends Φ (node name C))} := Set.ext key
  constructor
  · intro R hR
    rw [eq] at hR
    exact h.deepest_is hp hR
  · intro x hx
    obtain ⟨R, rfl, h1, h2, h3⟩ := h.deepest_from (onPayload := onPayload) hp hx
    have hR := (key R).2 ⟨h1, h2⟩
    refine ⟨R, rfl, hR, fun C hC => ?_⟩
    obtain ⟨h4, h5⟩ := (key C).1 hC
    exact h3 C h4 h5 (share v.look_sub hc (tree h.tree) hC.2 hR.2)

/-! ## Early confirmations -/

section Early

variable {A : State sp.n} {t : Time} {k : Nat} {committee : Nat → Set V}
  {locks : Set (Place onPayload)} {X : Place onPayload}

omit [Finite V] [OrderBot B] in
/-- As many back a place. -/
theorem backers_card (h : Sees name slot held sampled Φ l) (v : SameVotes name who Φ S D place)
    (hc : ∀ x Y, (x, Y) ∈ S.resolved → x ∈ committee k) {C : Place onPayload}
    (hC : In name Φ C) : (backers S C ∩ committee k).ncard =
      (Confirmation.actual Φ { D with held := D.support } (node name C)).card := by
  classical
  refine card_eq (who := who) fun x => ?_
  unfold Confirmation.actual
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨Y, hY, hCY⟩, -⟩
    obtain ⟨y, hy, h1, rfl⟩ := (v.resolved x Y).1 hY
    obtain ⟨h2, G, hG, eG⟩ := v.known y hy
    exact ⟨y, Finset.mem_filter.2 ⟨hy, (v.above_iff h hC hy).2 hCY, G, hG,
      eG.trans (congrArg Node.root h2)⟩, h1⟩
  · rintro ⟨y, hy, h1⟩
    obtain ⟨hy, h2, -⟩ := Finset.mem_filter.1 hy
    have hY := (v.resolved x _).2 ⟨y, hy, h1, rfl⟩
    exact ⟨⟨_, hY, (v.above_iff h hC hy).1 h2⟩, hc x _ hY⟩

omit [Finite V] [OrderBot B] in
/-- No lock is against a place if the highest one is not. -/
theorem veto_iff (h : Sees name slot held sampled Φ l) (hX : IsGreatest (insert l.root locks) X)
    (hXi : In name Φ X) (e : node name X = AC.anchor sp A Φ t) {C : Place onPayload}
    (hC : In name Φ C) : ¬ AC.veto sp A Φ t (node name C) ↔ ∀ M ∈ locks, OneChain C M := by
  unfold AC.veto
  rw [← e, h.extends_iff hC hXi, h.extends_iff hXi hC, not_and_or, not_not, not_not]
  constructor
  · intro h1 M hM
    have h2 := hX.2 (.inr hM)
    exact h1.elim (fun h1 => tree h.tree C M X h1 h2) fun h1 => .inr (h2.trans h1)
  · intro h1
    exact hX.1.elim (fun h2 => .inr (h2 ▸ h.root_le hC)) (h1 X)

/-- **What today's node confirms early is allowed**: `locks` are its locks at this moment, where its
limits move them, and `X` is the highest of them. -/
theorem select_allowed (h : Sees name slot held sampled Φ l) (v : SameVotes name who Φ S D place)
    (hk : sp.slot t = k) (hc : ∀ x Y, (x, Y) ∈ S.resolved → x ∈ committee k)
    (hs : (committee k).ncard = sp.committeeSize) (hX : IsGreatest (insert l.root locks) X)
    (hXi : In name Φ X) (e : node name X = AC.anchor sp A Φ t) {joined : Prop} {x : Node}
    (hx : Confirmation.optimisticSelect sp Φ t joined (AC.veto sp A Φ t) D = some x) :
    joined ∧ 0 < k ∧ t < sp.ts k + 2 * sp.Δ ∧ ∃ C, node name C = x ∧ l.root ≤ C ∧
      ThreeQuarters (fun _ A => A.ncard) committee k S C ∧ ∀ M ∈ locks, OneChain C M := by
  classical
  subst hk
  unfold Confirmation.optimisticSelect at hx
  dsimp only at hx
  split_ifs at hx with hg
  obtain ⟨C, rfl, h1, ⟨-, h2, h3⟩, -⟩ := h.deepest_from (onPayload := onPayload)
    (fun y hy => let ⟨⟨C, hC, _, e, _⟩, _⟩ := hy; ⟨C, hC, e⟩) hx
  refine ⟨hg.1, hg.2.1, hg.2.2, C, rfl, h.root_le h1, ?_, (veto_iff h hX hXi e h1).1 h2⟩
  change 3 * (committee _).ncard ≤ 4 * (backers S C ∩ committee _).ncard
  rw [backers_card h v hc h1, hs]
  exact h3

/-- **Today's node confirms early whenever the level asks for it**: a place that three quarters back
and no lock is against, or one above it. The level asks nothing if the node confirms another place
that is against this one. -/
theorem select_must (h : Sees name slot held sampled Φ l) (v : SameVotes name who Φ S D place)
    (hk : sp.slot t = k) (hf : Fit Φ k D) (hc : ∀ x Y, (x, Y) ∈ S.resolved → x ∈ committee k)
    (hs : (committee k).ncard = sp.committeeSize) (h0 : 0 < sp.committeeSize)
    (hX : IsGreatest (insert l.root locks) X) (hXi : In name Φ X)
    (e : node name X = AC.anchor sp A Φ t) {joined : Prop}
    (hg : joined ∧ 0 < k ∧ t < sp.ts k + 2 * sp.Δ) {C : Place onPayload} (hr : l.root ≤ C)
    (hC : ThreeQuarters (fun _ A => A.ncard) committee k S C) (hl : ∀ M ∈ locks, OneChain C M) :
    ∃ Z, Confirmation.optimisticSelect sp Φ t joined (AC.veto sp A Φ t) D = some (node name Z) ∧
      (OneChain C Z → C ≤ Z) := by
  classical
  subst hk
  have h1 : (backers S C ∩ committee (sp.slot t)).Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero fun h1 => ?_
    change 3 * (committee _).ncard ≤ 4 * (backers S C ∩ committee _).ncard at hC
    rw [h1, hs] at hC
    omega
  obtain ⟨x, ⟨Y, hY, hCY⟩, -⟩ := h1
  obtain ⟨h2, h3⟩ := candidate h v hf hY hCY hr
  have hp : ∀ y, Confirmation.Candidate Φ (sp.slot t) y ∧ ¬ AC.veto sp A Φ t y ∧
      3 * sp.committeeSize ≤ 4 * (Confirmation.actual Φ { D with held := D.support } y).card →
        ∃ C ∈ Φ.tree, C.root = y.root :=
    fun y hy => let ⟨⟨C, hC, _, e, _⟩, _⟩ := hy; ⟨C, hC, e⟩
  have h4 : Confirmation.Candidate Φ (sp.slot t) (node name C) ∧
      ¬ AC.veto sp A Φ t (node name C) ∧ 3 * sp.committeeSize ≤
        4 * (Confirmation.actual Φ { D with held := D.support } (node name C)).card := by
    refine ⟨h3, (veto_iff h hX hXi e h2).2 hl, ?_⟩
    rw [← backers_card h v hc h2, ← hs]
    exact hC
  obtain ⟨z, hz⟩ := Confirmation.deepest_exists h.ok.finite h4 hp
  obtain ⟨Z, rfl, -, -, h5⟩ := h.deepest_from (onPayload := onPayload) hp hz
  refine ⟨Z, ?_, h5 C h2 h4⟩
  unfold Confirmation.optimisticSelect
  dsimp only
  rw [ite_eq_left hg]
  exact hz

end Early

end Consensus.Layers.Slots.EpbsRules
end
