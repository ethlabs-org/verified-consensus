module
public import ConsensusLeanTest.Layers.Combined.TodayEpbs
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Frame
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks

public section

/-! # What today's ePBS node knows, as places

The level of `Combined/TodayEpbs` has three places for each block. Today's node has a block root and
a status. `node` translates. `Sees` says that the limits of the level come from the frame and the
payloads of a node. Then the order of places is `Extends` (`extends_iff`), and the places that a
walk may cross are the `domain` of the node (`cross_iff`), among all blocks or only some. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRules

open Consensus EpbsGoldilocks Chain Epbs Framed Relation

variable {B : Type} [PartialOrder B] {onPayload : B → Prop}

/-- What today's node calls the payload of a place. -/
@[expose] def status : Payload → Status
  | .open => .pending
  | .paid => .full
  | .missed => .empty

/-- **A place, as today's node names it.** `name b` is the root of block `b`. -/
@[expose] def node (name : B → Nat) (X : Place onPayload) : Node := ⟨name X.block, status X.payload⟩

/-- **The limits `l` come from the frame `Φ`** of a node that has received these envelopes and
payloads. `slot` and `name` are the slots and roots of the blocks. -/
structure Sees {n : Nat} (name slot : B → Nat) (held sampled : Envelope n → Prop) (Φ : Frame n)
    (l : Limits (Place onPayload)) : Prop where
  ok : Goldilocks.FrameOK Φ
  tree : Chain.Tree B
  inj : name.Injective
  root : node name l.root = ⟨Φ.F.root, .pending⟩
  named : ∀ C ∈ Φ.tree, ∃ c, name c = C.root
  /-- The blocks of the frame are those from the root on. -/
  above : ∀ c, ∀ C ∈ Φ.tree, C.root = name c → l.root.block ≤ c
  below : ∀ c, ∀ C ∈ Φ.tree, C.root = name c → ∀ a ≤ c, l.root.block ≤ a →
    ∃ A ∈ Φ.tree, A.root = name a
  slot : ∀ c, ∀ C ∈ Φ.tree, C.root = name c → slot c = C.slot
  next : ∀ a c, ∀ A ∈ Φ.tree, ∀ C ∈ Φ.tree, A.root = name a → C.root = name c →
    (a ⋖ c ↔ C.parent = some A.root)
  /-- A block says whether it is on the payload of its parent. -/
  pays : ∀ c, ∀ A ∈ Φ.tree, ∀ C ∈ Φ.tree, C.root = name c → C.parent = some A.root →
    C.acPayload.parentPayload = some A.acPayload.bid.digest ∧ onPayload c ∨
      C.acPayload.parentPayload = none ∧ ¬ onPayload c
  /-- A node takes a block on a payload only when it has this payload. -/
  ready : ∀ A ∈ Φ.tree, ∀ C ∈ Φ.tree, ChildBinds A C .full → ReadyPayload A held sampled id
  stop : ∀ X, X ∈ l.stop ↔ ∃ C ∈ Φ.viableHeads, C.root = name X.block ∧
    (X.payload = .paid → ReadyPayload C held sampled id)

section

variable {n : Nat} {name slot : B → Nat} {held sampled : Envelope n → Prop} {Φ : Frame n}
  {l : Limits (Place onPayload)} {X Y : Place onPayload}

theorem status_pending {p : Payload} : status p = .pending ↔ p = .open := by
  cases p <;> simp [status]
theorem status_full {p : Payload} : status p = .full ↔ p = .paid := by cases p <;> simp [status]
theorem status_empty {p : Payload} : status p = .empty ↔ p = .missed := by cases p <;> simp [status]
theorem status_inj {p q : Payload} (h : status p = status q) : p = q := by
  cases p <;> cases q <;> first | rfl | cases h
theorem status_onto (s : Status) : ∃ p, status p = s := by
  cases s
  exacts [⟨.open, rfl⟩, ⟨.paid, rfl⟩, ⟨.missed, rfl⟩]

/-- The block of a place is one of the frame. -/
@[expose] def In (name : B → Nat) (Φ : Frame n) (X : Place onPayload) : Prop :=
  ∃ C ∈ Φ.tree, C.root = name X.block

namespace Sees

variable (h : Sees name slot held sampled Φ l)
include h

theorem root_open : l.root.payload = .open := status_pending.1 (congrArg Node.status h.root)

theorem node_inj (e : node name X = node name Y) : X = Y :=
  Place.ext (h.inj (congrArg Node.root e)) (status_inj (congrArg Node.status e))

/-- Each node of the frame is a place. -/
theorem place {x : Node} (hx : ∃ C ∈ Φ.tree, C.root = x.root) :
    ∃ X : Place onPayload, node name X = x := by
  obtain ⟨C, hC, e⟩ := hx
  obtain ⟨c, hc⟩ := h.named C hC
  obtain ⟨p, hp⟩ := status_onto x.status
  exact ⟨⟨c, p⟩, by cases x; simp_all [node]⟩

theorem root_le (hX : In name Φ X) : l.root ≤ X := by
  obtain ⟨C, hC, e⟩ := hX
  rw [show l.root = ⟨l.root.block, .open⟩ from Place.ext rfl h.root_open]
  exact TodayEpbs.open_le.2 (h.above _ C hC e)

theorem down (hY : In name Φ Y) (hXY : X ≤ Y) (hr : l.root.block ≤ X.block) : In name Φ X :=
  let ⟨C, hC, e⟩ := hY
  h.below _ C hC e _ (TodayEpbs.block_le hXY) hr

theorem root_in : In name Φ l.root :=
  ⟨Φ.F, h.ok.rooted.1, (congrArg Node.root h.root).symm⟩

theorem blocks_finite : {b | ∃ C ∈ Φ.tree, C.root = name b}.Finite := by
  refine Set.Finite.of_finite_image ((h.ok.finite.image Goldilocks.Block.root).subset ?_)
    h.inj.injOn
  rintro _ ⟨b, ⟨C, hC, e⟩, rfl⟩
  exact ⟨C, hC, e⟩

/-- The places in the frame are finitely many. -/
theorem finite : {D : Place onPayload | In name Φ D}.Finite := by
  have h2 : (Set.image2 (fun b p => (⟨b, p⟩ : Place onPayload)) {b | ∃ C ∈ Φ.tree, C.root = name b}
      {.open, .paid, .missed}).Finite := h.blocks_finite.image2 _ (Set.toFinite _)
  refine h2.subset fun D hD => ⟨D.block, hD, D.payload, ?_, rfl⟩
  cases D.payload <;> simp

/-- An edge of today's node goes to the next place above. -/
theorem edge {y : Node} (he : RefinedEdge Φ (node name X) y) :
    ∃ Y : Place onPayload, node name Y = y ∧ X < Y := by
  obtain ⟨A, hA, e, ⟨h1, h2, h3⟩ | ⟨h1, C, hC, e', hb⟩⟩ := he
  · obtain ⟨p, hp⟩ := status_onto y.status
    have hX : X.payload = .open := status_pending.1 h1
    refine ⟨⟨X.block, p⟩, ?_, ?_⟩
    · cases y
      exact congrArg₂ Node.mk (e.symm.trans h2.symm) hp
    · rw [show X = ⟨X.block, .open⟩ from Place.ext rfl hX]
      exact (TodayEpbs.open_cover fun h4 => h3 (by rw [← hp, h4]; rfl)).1
  · obtain ⟨c, hc⟩ := h.named C hC
    have hcov : X.block ⋖ c := (h.next _ _ A hA C hC e hc.symm).2 hb.1
    refine ⟨⟨c, .open⟩, ?_, lt_of_le_of_ne (Or.inr ⟨hcov.1, Or.inr ⟨c, hcov, le_rfl, ?_⟩⟩)
      fun h4 => hcov.1.ne (congrArg Place.block h4)⟩
    · cases y
      exact congrArg₂ Node.mk (hc.trans e') h1.symm
    · have hp := h.pays c A hA C hC hc.symm hb.1
      obtain ⟨-, -, hs⟩ := hb
      change match status X.payload with | _ => _ at hs
      cases hq : X.payload <;> rw [show (node name X).status = status X.payload from rfl, hq] at hs
      · exact hs.elim
      · exact ⟨fun _ => rfl, fun _ => hp.elim (·.2) fun h4 => by cases h4.1.symm.trans hs⟩
      · exact ⟨fun h4 => hp.elim (fun h5 => by cases h5.1.symm.trans hs) fun h5 => absurd h4 h5.2,
          fun h4 => by cases h4⟩

theorem extends_to {y : Node} (he : Extends Φ (node name X) y) :
    ∃ Y : Place onPayload, node name Y = y ∧ X ≤ Y := by
  induction he with
  | refl => exact ⟨X, rfl, le_rfl⟩
  | tail _ he ih =>
    obtain ⟨Z, rfl, hZ⟩ := ih
    obtain ⟨Y, hY, hZY⟩ := h.edge he
    exact ⟨Y, hY, hZ.trans hZY.le⟩

/-- Between two blocks of the frame there is a next one. -/
theorem step_block (hX : In name Φ X) (hY : In name Φ Y) (hlt : X.block < Y.block) :
    ∃ d, X.block ⋖ d ∧ d ≤ Y.block := by
  obtain ⟨C, hC, e⟩ := hY
  exact cover (h.blocks_finite.subset fun d ⟨h1, h2⟩ => h.below _ C hC e d h2
    ((TodayEpbs.block_le (h.root_le hX)).trans h1.le)) hlt

/-- A step up is an edge. -/
theorem edge_of (hX : In name Φ X) (hY : In name Φ Y) (hc : X ⋖ Y) :
    RefinedEdge Φ (node name X) (node name Y) := by
  have hX' := hX
  have hY' := hY
  obtain ⟨A, hA, eA⟩ := hX
  obtain ⟨C, hC, eC⟩ := hY
  refine ⟨A, hA, eA, ?_⟩
  by_cases hp : Y.payload = .open
  swap
  · have e := TodayEpbs.from_open hc hp
    exact Or.inl ⟨status_pending.2 (TodayEpbs.is_open e).2,
      congrArg name (TodayEpbs.is_open e).1.symm |>.trans eA.symm,
      fun h1 => hp (status_pending.1 h1)⟩
  refine Or.inr ⟨status_pending.2 hp, C, hC, eC, ?_⟩
  have hlt : X.block < Y.block := (TodayEpbs.block_le hc.1.le).lt_of_ne fun e =>
    (TodayEpbs.same_block hc.1.le e).elim (fun h1 => hc.1.ne (Place.ext e (h1.trans hp.symm)))
      hc.1.ne
  have h0 : X.payload ≠ .open := by
    classical
    intro h1
    obtain ⟨d, hd, hdY⟩ := h.step_block hX' hY' hlt
    let q : Payload := if onPayload d then .paid else .missed
    have hq : q ≠ .open := by unfold q; split <;> decide
    have hq' : onPayload d ↔ q = .paid := by unfold q; split <;> simp_all
    have h2 : X < ⟨X.block, q⟩ := by
      have := (TodayEpbs.open_cover (onPayload := onPayload) (b := X.block) hq).1
      rwa [show (⟨X.block, .open⟩ : Place onPayload) = X from Place.ext rfl h1.symm] at this
    exact hc.2 h2 (lt_of_le_of_ne (Or.inr ⟨hlt, Or.inr ⟨d, hd, hdY, hq'⟩⟩) fun e =>
      hlt.ne (TodayEpbs.is_block e))
  obtain ⟨d, hd, hdY, hs⟩ : ∃ d, X.block ⋖ d ∧ d ≤ Y.block ∧ (onPayload d ↔ X.payload = .paid) :=
    hc.1.le.elim (fun h1 => absurd h1.1 hlt.ne) fun h1 => h1.2.resolve_left h0
  have e : d = Y.block := by
    by_contra hne
    exact hc.2 (c := ⟨d, .open⟩) (lt_of_le_of_ne (Or.inr ⟨hd.1, Or.inr ⟨d, hd, le_rfl, hs⟩⟩)
      fun h1 => h0 (congrArg Place.payload h1)) (lt_of_le_of_ne (TodayEpbs.open_le.2 hdY)
      fun h1 => hne (congrArg Place.block h1))
  subst e
  have hpar := (h.next _ _ A hA C hC eA eC).1 hd
  refine ⟨hpar, h.ok.coherent.2 A hA C hC hpar, ?_⟩
  have hpay := h.pays _ A hA C hC eC hpar
  rw [show (node name X).status = status X.payload from rfl]
  cases hq : X.payload
  · exact absurd hq h0
  · exact (hpay.resolve_right fun h1 => h1.2 (hs.2 hq)).1
  · exact (hpay.resolve_left fun h1 => by have := hs.1 h1.2; rw [hq] at this; cases this).1

/-- A child of a block is next above the side on which it is. -/
theorem cover_of {c : B} {A C : Beacon n} (hA : A ∈ Φ.tree) (hC : C ∈ Φ.tree)
    (eA : A.root = name X.block) (eC : C.root = name c) (hb : ChildBinds A C (status X.payload)) :
    X ⋖ ⟨c, .open⟩ := by
  obtain ⟨Y, hY, hXY⟩ := h.edge (X := X) (y := node (onPayload := onPayload) name ⟨c, .open⟩)
    ⟨A, hA, eA, .inr ⟨rfl, C, hC, eC, hb⟩⟩
  obtain rfl := h.node_inj hY
  have hc := (h.next _ _ A hA C hC eA eC).2 hb.1
  have hp : X.payload ≠ .open := fun h1 => by
    have := hb.2.2
    rw [h1] at this
    exact this
  refine ⟨hXY, fun Z h1 h2 => ?_⟩
  rcases (TodayEpbs.block_le h1.le).eq_or_lt with e | e
  · exact (TodayEpbs.same_block h1.le e).elim hp h1.ne
  · have e' : Z.block = c := (TodayEpbs.block_le h2.le).eq_of_not_lt fun h3 => hc.2 e h3
    exact (TodayEpbs.same_block h2.le e').elim (fun h3 => h2.ne (Place.ext e' h3)) h2.ne

/-- **The order of places is that of today's node.** -/
theorem extends_iff (hX : In name Φ X) (hY : In name Φ Y) :
    Extends Φ (node name X) (node name Y) ↔ X ≤ Y := by
  constructor
  · intro he
    obtain ⟨Z, hZ, hXZ⟩ := h.extends_to he
    exact h.node_inj hZ ▸ hXZ
  · intro hle
    have hfin : {D : Place onPayload | X < D ∧ D ≤ Y}.Finite :=
      h.finite.subset fun D hD => h.down hY hD.2
        ((TodayEpbs.block_le (h.root_le hX)).trans (TodayEpbs.block_le hD.1.le))
    induction hk : {D : Place onPayload | X < D ∧ D ≤ Y}.ncard using Nat.strong_induction_on
      generalizing X with
    | _ k ih =>
    rcases hle.eq_or_lt with rfl | hlt
    · exact .refl
    obtain ⟨D, hD, hDY⟩ := cover hfin hlt
    have hDi : In name Φ D := h.down hY hDY
      ((TodayEpbs.block_le (h.root_le hX)).trans (TodayEpbs.block_le hD.1.le))
    have hsub : {E : Place onPayload | D < E ∧ E ≤ Y} ⊂ {E | X < E ∧ E ≤ Y} :=
      ⟨fun E hE => ⟨hD.1.trans hE.1, hE.2⟩, fun h1 => lt_irrefl D (h1 ⟨hD.1, hDY⟩).1⟩
    exact .head (h.edge_of hX hDi hD)
      (ih _ (hk ▸ Set.ncard_lt_ncard hsub hfin) hDi hDY (hfin.subset hsub.1) rfl)

/-- What today's node counts as above a place is so here. -/
theorem extends_node (hX : In name Φ X) {y : Node} :
    Extends Φ (node name X) y ↔ ∃ Y : Place onPayload, node name Y = y ∧ In name Φ Y ∧ X ≤ Y := by
  constructor
  · intro he
    obtain ⟨Y, rfl, hle⟩ := h.extends_to he
    exact ⟨Y, rfl, root_of_extends (a := node name X) hX he, hle⟩
  · rintro ⟨Y, rfl, hY, hle⟩
    exact (h.extends_iff hX hY).2 hle

/-- The same for the blocks. -/
theorem anc_iff {a c : B} {A C : Beacon n} (hA : A ∈ Φ.tree) (hC : C ∈ Φ.tree)
    (eA : A.root = name a) (eC : C.root = name c) : Φ.Anc A C ↔ a ≤ c := by
  constructor
  · intro he
    induction he generalizing c with
    | refl => exact (h.inj (eA.symm.trans eC)).le
    | @tail D E _ hs ih =>
      obtain ⟨d, hd⟩ := h.named D hs.1
      exact (ih hs.1 hd.symm).trans ((h.next d c D hs.1 E hs.2.1 hd.symm eC).2 hs.2.2).1.le
  · intro hle
    have he := (h.extends_iff (X := ⟨a, .open⟩) (Y := ⟨c, .open⟩) ⟨A, hA, eA⟩ ⟨C, hC, eC⟩).2
      (TodayEpbs.open_le.2 hle)
    have key : ∀ {y : Node}, Extends Φ (node (onPayload := onPayload) name ⟨a, .open⟩) y →
        ∀ D ∈ Φ.tree, D.root = y.root → Φ.Anc A D := by
      intro y he
      induction he with
      | refl => exact fun D hD e => h.ok.coherent.1 hA hD (eA.trans e.symm) ▸ .refl
      | tail _ hs ih =>
        intro D hD e
        obtain ⟨E, hE, e', hs | ⟨-, G, hG, eG, hb⟩⟩ := hs
        · exact ih D hD (e.trans (hs.2.1.trans e'))
        · obtain rfl := h.ok.coherent.1 hG hD (eG.trans e.symm)
          exact (ih E hE e').tail ⟨hE, hG, hb.1⟩
    exact key he C hC eC

end Sees

/-! ## The blocks that a walk may cross -/

/-- The limits, where a head may stop only at places with `F`. -/
@[expose] def only (name : B → Nat) (l : Limits (Place onPayload)) (F : Node → Prop) :
    Limits (Place onPayload) :=
  ⟨l.root, {W ∈ l.stop | F (node name W)}⟩

/-- **What a walk may cross here is the domain of today's node**, among the blocks with `F`. If `F`
holds of a place, it has to hold of all below. -/
theorem Sees.cross_iff {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {l : Limits (Place onPayload)} (h : Sees name slot A.holds A.sampled Φ l) {F : Node → Prop}
    (hF : ∀ x y, RefinedEdge Φ x y → F y → F x) {X : Place onPayload} :
    X ∈ (only name l F).cross ↔
      AC.domain sp A Φ {C ∈ Φ.tree | F ⟨C.root, .pending⟩} (node name X) ∧ F (node name X) := by
  have hF' : ∀ {x y}, Extends Φ x y → F y → F x := fun he => by
    induction he with
    | refl => exact id
    | tail _ hs ih => exact fun hy => ih (hF _ _ hs hy)
  constructor
  · rintro ⟨hr, W, ⟨hW, hFW⟩, hXW⟩
    obtain ⟨C, hC, eC, hpay⟩ := (h.stop W).1 hW
    have hCt := h.ok.viableHeads_subset hC
    have iW : In name Φ W := ⟨C, hCt, eC⟩
    have iX : In name Φ X := h.down iW hXW (TodayEpbs.block_le hr)
    have iX' := iX
    obtain ⟨D, hD, eD⟩ := iX'
    have fX := hF' ((h.extends_iff iX iW).2 hXW) hFW
    have fine : ∀ {G : Beacon sp.n} {Z : Place onPayload}, G ∈ Φ.tree → G.root = name Z.block →
        F (node name Z) → F ⟨G.root, .pending⟩ := fun {G Z} hG eG hZ => by
      have := (h.extends_iff (X := ⟨Z.block, .open⟩) (Y := Z) ⟨G, hG, eG⟩ ⟨G, hG, eG⟩).2
        TodayEpbs.open_self
      exact hF' (show Extends Φ ⟨G.root, .pending⟩ _ by rw [eG]; exact this) hZ
    have fC : F ⟨C.root, .pending⟩ := fine hCt eC hFW
    have view : ∀ {G : Beacon sp.n} {g : B}, G ∈ Φ.tree → G.root = name g → g ≤ W.block →
        F ⟨G.root, .pending⟩ → G ∈ Φ.viableTree {C ∈ Φ.tree | F ⟨C.root, .pending⟩} :=
      fun hG eG hg hf => ⟨⟨hG, hf⟩, h.ok.rooted.2 _ hG, C, ⟨hCt, fC⟩, hC,
        (h.anc_iff hG hCt eG eC).2 hg⟩
    refine ⟨⟨D, view hD eD (TodayEpbs.block_le hXW) (fine hD eD fX), eD, ?_⟩, fX⟩
    by_cases hp : X.payload = .open
    · exact .inl (status_pending.2 hp)
    refine .inr ?_
    rcases (TodayEpbs.block_le hXW).eq_or_lt with e | e
    · obtain rfl := (TodayEpbs.same_block hXW e).resolve_left hp
      obtain rfl := h.ok.coherent.1 hD hCt (eD.trans eC.symm)
      exact ⟨fun h1 => hpay (status_full.1 h1), .inl hC⟩
    · have he := (h.extends_iff (Y := ⟨W.block, .open⟩) iX ⟨C, hCt, eC⟩).2 (TodayEpbs.le_open hXW e)
      rcases he.cases_head with e' | ⟨c, hs, he⟩
      · exact absurd (congrArg Place.payload (h.node_inj e')) hp
      obtain ⟨E, hE, e', ⟨h1, -⟩ | ⟨h1, G, hG, eG, hb⟩⟩ := hs
      · exact absurd (status_pending.1 h1) hp
      obtain rfl := h.ok.coherent.1 hE hD (e'.trans eD.symm)
      obtain ⟨g, hg⟩ := h.named G hG
      have ec : c = node (onPayload := onPayload) name ⟨g, .open⟩ := by
        cases c; exact congrArg₂ Node.mk (eG.symm.trans hg.symm) h1
      subst ec
      have hgW := (h.extends_iff (X := ⟨g, .open⟩) (Y := ⟨W.block, .open⟩) ⟨G, hG, hg.symm⟩
        ⟨C, hCt, eC⟩).1 he
      have fG : F ⟨G.root, .pending⟩ := by
        have := hF' he (by rw [show node (onPayload := onPayload) name ⟨W.block, .open⟩ =
          ⟨C.root, .pending⟩ by rw [eC]; rfl]; exact fC)
        rwa [show (⟨G.root, .pending⟩ : Node) = node (onPayload := onPayload) name ⟨g, .open⟩ by
          rw [← hg]; rfl]
      exact ⟨fun h2 => h.ready E hE G hG (h2 ▸ hb),
        .inr ⟨G, view hG hg.symm (TodayEpbs.block_le hgW) fG, hb⟩⟩
  · rintro ⟨⟨D, ⟨⟨hD, -⟩, -, W, ⟨hWt, hWF⟩, hW, hDW⟩, eD, hs⟩, fX⟩
    have iX : In name Φ X := ⟨D, hD, eD⟩
    -- a viable head above a block of the walk
    have top : ∀ {G W : Beacon sp.n}, G ∈ Φ.tree → W ∈ Φ.tree → F ⟨W.root, .pending⟩ →
        W ∈ Φ.viableHeads → Φ.Anc G W → ∀ {Z : Place onPayload}, Extends Φ (node name Z) ⟨G.root,
          .pending⟩ → ∃ Y ∈ (only name l F).stop, Z ≤ Y := by
      intro G W hG hW fW hv hGW Z hZ
      obtain ⟨w, hw⟩ := h.named W hW
      obtain ⟨Y, hY, hZY⟩ := h.extends_to hZ
      have hb : name Y.block = G.root := congrArg Node.root hY
      have hp : Y.payload = .open := status_pending.1 (congrArg Node.status hY)
      refine ⟨⟨w, .open⟩, ⟨(h.stop _).2 ⟨W, hv, hw.symm, fun h1 => by cases h1⟩, ?_⟩, hZY.trans ?_⟩
      · rw [show node (onPayload := onPayload) name ⟨w, .open⟩ = ⟨W.root, .pending⟩ by
          rw [← hw]; rfl]
        exact fW
      · rw [show Y = ⟨Y.block, .open⟩ from Place.ext rfl hp]
        exact TodayEpbs.open_le.2 ((h.anc_iff hG hW hb.symm hw.symm).1 hGW)
    refine ⟨h.root_le iX, ?_⟩
    rcases hs with hs | ⟨hs, hv | ⟨C, ⟨⟨hC, -⟩, -, W', ⟨hWt', hWF'⟩, hW', hCW⟩, hb⟩⟩
    · refine top hD hWt hWF hW hDW ?_
      rw [show node name X = ⟨D.root, .pending⟩ from by rw [eD]; exact congrArg (Node.mk _) hs]
    · exact ⟨X, ⟨(h.stop X).2 ⟨D, hv, eD, fun h1 => hs (status_full.2 h1)⟩, fX⟩, le_rfl⟩
    · exact top hC hWt' hWF' hW' hCW (.single ⟨D, hD, eD, .inr ⟨rfl, C, hC, rfl, hb⟩⟩)

omit [PartialOrder B] in
theorem only_all (F : Node → Prop) (h : ∀ x, F x) : only name l F = l := by
  unfold only
  cases l
  simp [h]

/-- What a walk may cross among all blocks. -/
theorem Sees.cross_all {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {l : Limits (Place onPayload)} (h : Sees name slot A.holds A.sampled Φ l)
    {X : Place onPayload} : X ∈ l.cross ↔ AC.domain sp A Φ Φ.tree (node name X) := by
  have := h.cross_iff (F := fun _ => True) (fun _ _ _ _ => trivial) (X := X)
  rw [only_all _ fun _ => trivial] at this
  simpa using this

end

end Consensus.Layers.Slots.EpbsRules
end
