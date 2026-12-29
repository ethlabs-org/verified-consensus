module
public import ConsensusLeanLayers.Slots.EpbsLooks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NetDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RestartSince
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
public import ConsensusLeanLayers.Slots.EpbsBallots
import Mathlib.Tactic.Ring

public section

/-! # The votes that an ePBS node uses when it votes

A voter uses the votes of the slot before that it had after 3 delays, and those that the proposal of
its slot lists, if this is the only one. `vote_votes` says that today's node and the level take the
same votes. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Chain Epbs Framed Goldilocks.AC

/-! ## Today's view -/

section View
variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

private theorem merge_mem {n : Nat} {s : Nat} {f g : HeadVote n → Prop} (ds : List (Declaration n Node)) : ∀ (D : Declaration n Node) (y : HeadVote n),
    (y ∈ (D.merge s ds f g).held ↔ y ∈ D.held ∨ ∃ d ∈ ds, y ∈ d.held ∧ y.slot = s ∧ f y) ∧
      (y ∈ (D.merge s ds f g).support ↔ y ∈ D.support ∨ ∃ d ∈ ds, y ∈ d.held ∧ y.slot = s ∧ f y ∧ y ∈ d.support ∧ g y) := by
  classical
  induction ds with
  | nil => intro D y; unfold Declaration.merge; simp
  | cons d ds ih =>
    intro D y
    have e : D.merge s (d :: ds) f g = (D.merge s [d] f g).merge s ds f g := rfl
    have h1 : y ∈ (D.merge s [d] f g).held ↔ y ∈ D.held ∨ y ∈ d.held ∧ y.slot = s ∧ f y := by
      unfold Declaration.merge
      simp only [List.foldl_cons, List.foldl_nil, Finset.mem_union, Finset.mem_filter]
    have h2 : y ∈ (D.merge s [d] f g).support ↔ y ∈ D.support ∨ y ∈ d.held ∧ y.slot = s ∧ f y ∧ y ∈ d.support ∧ g y := by
      unfold Declaration.merge
      simp only [List.foldl_cons, List.foldl_nil, Finset.mem_union, Finset.mem_filter, Finset.mem_inter, and_assoc]
    rw [e, (ih _ y).1, (ih _ y).2, h1, h2]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc, and_self]

/-- **What a voter of slot `s + 1` uses**: its votes from before the freeze, and those that a unique proposal lists. -/
theorem views_mem {s : Nat} (hs : sp.slot t = s + 1) (y : HeadVote sp.n) : let D := AC.views sp A Φ t false
    let B := A.headView Φ s (ETime.of (freeze sp (s + 1)))
    (y ∈ D.held ↔ y ∈ B.held ∨ ∃ C, (∃ u, (C, u) ∈ A.blocks) ∧ AC.uniqueProposal sp A Φ (s + 1) C ∧ y ∈ (A.declarations C.root).held ∧ y.slot = s ∧ A.heads.counts y) ∧
      (y ∈ D.support ↔ y ∈ B.support ∨ ∃ C, (∃ u, (C, u) ∈ A.blocks) ∧ AC.uniqueProposal sp A Φ (s + 1) C ∧ y ∈ (A.declarations C.root).held ∧ y.slot = s ∧ A.heads.counts y ∧ y ∈ (A.declarations C.root).support ∧ A.headStamp Φ y < ⊤) := by
  classical
  dsimp only
  unfold AC.views
  simp only [hs, Nat.succ_ne_zero, dite_false, Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
  rw [(merge_mem _ _ y).1, (merge_mem _ _ y).2]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists, exists_and_right, exists_eq_right, and_assoc]
  constructor <;>
    exact or_congr_right ⟨by rintro ⟨_, ⟨a, h1, h2, rfl⟩, h⟩; exact ⟨a, h1, h2, h⟩, by rintro ⟨a, h1, h2, h⟩; exact ⟨_, ⟨a, h1, h2, rfl⟩, h⟩⟩
end View

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

omit [DecidableEq V] in
private theorem declOf_mem {n : Nat} {C : Beacon n} {s : Nat} (hs : C.slot = s + 1) (y : HeadVote n) : (y ∈ (declOf C).held ↔ y ∈ C.acPayload.heads.held ∧ y.slot = s) ∧
    (y ∈ (declOf C).support ↔ y ∈ C.acPayload.heads.support ∧ y ∈ C.acPayload.heads.held ∧ y.slot = s) := by
  rw [declOf_eq, hs]
  simp only [Finset.mem_filter, Finset.mem_inter, Nat.add_right_cancel_iff, and_self]

/-- A block as a proposal, for a block that an honest node held. -/
theorem proposal_eq (hc : Faithful r) {A : Beacon (Fintype.card V)} (hA : A ∈ HonestBlocks r) : proposal (⟨A.root⟩ : Name r) =
    (let ballot := fun y : HeadVote (Fintype.card V) => ((r.2.key y.signer, target r (A.slot - 1) y.target) : V × Spot r)
    let held := {y | y ∈ A.acPayload.heads.held ∧ y.slot + 1 = A.slot}
    { block := ⟨⟨A.root⟩, .open⟩
      parent := ⟨⟨A.parent.getD ep.genesisRoot⟩, if A.acPayload.parentPayload.isSome then .paid else .missed⟩
      votes := ⟨ballot '' held, ballot '' {y ∈ held | y ∈ A.acPayload.heads.support}, 4 * A.slot⟩ }) := by
  have h : ∃ B, Is (⟨A.root⟩ : Name r) B := ⟨A, hA, rfl⟩
  unfold proposal
  rw [dite_eq_left h, Is.eq hc h.choose_spec (A := h.choose) (B := A) ⟨hA, rfl⟩]

namespace Good
variable {t : Time} {m : Moment r}

/-- A block of slot `s + 1` is no genesis block. -/
private theorem not_genesis (h : Good t m) {C : Beacon (Fintype.card V)} (hC : C ∈ m.fg.tree) {s : Nat} (hs : C.slot = s + 1) : C.root ≠ (params r).genesisRoot := fun e => by
  rw [h.isStore.eq_genesis hC e] at hs; cases hs

/-- **The one proposal of a slot**, as today's node sees it. -/
theorem unique_iff (h : Good t m) {s : Nat} {C : Beacon (Fintype.card V)} : AC.uniqueProposal (params r) m.ac m.fg.toFrame (s + 1) C ↔
    C ∈ m.fg.toFrame.tree ∧ C.slot = s + 1 ∧ m.offers (s + 1) = {proposal ⟨C.root⟩} ∧ m.lone (s + 1) := by
  constructor
  · rintro ⟨hC, hs, hr⟩
    refine ⟨hC, hs, Set.eq_singleton_iff_unique_mem.2 ⟨⟨C, hC, hs, rfl⟩, ?_⟩, fun a b ha hb => (hr a ha).trans (hr b hb).symm⟩
    rintro _ ⟨A, hA, hs', rfl⟩
    rw [hr A.root (hs' ▸ h.fine.receipt A hA.1 (h.not_genesis hA.1 hs'))]
  · rintro ⟨hC, hs, -, hl⟩
    exact ⟨hC, hs, fun ρ hρ => hl ρ C.root hρ (hs ▸ h.fine.receipt C hC.1 (h.not_genesis hC.1 hs))⟩

/-- A listed vote counts if the node has it, or two other votes of the same sender. -/
theorem counts_iff (h : Good t m) {s : Nat} (ht : t < time r (4 * s + 6)) {y : HeadVote (Fintype.card V)} (hs : y.slot = s) : (m.ac.heads : Pool (Fintype.card V) Node).counts y ↔
    (r.2.key y.signer, target r s y.target) ∈ m.heads s ∨ r.2.key y.signer ∈ votedTwice (m.heads s) := by
  have here : ∀ z u, (z, u) ∈ m.ac.heads → z.slot = s → (r.2.key z.signer, target r s z.target) ∈ m.heads s := fun z u hz hzs => ⟨z, u, hz, (h.fine.heads _ hz).1.trans_lt ht, hzs, rfl⟩
  have same : ∀ {z z' : HeadVote (Fintype.card V)}, z.slot = s → z'.slot = s → r.2.key z.signer = r.2.key z'.signer → target r s z.target = target r s z'.target → z = z' := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h1 h2 h3 h4
    obtain rfl := r.2.key.injective h3
    obtain rfl := target_injective s h4
    exact congrArg (fun b => EpbsGoldilocks.Ballot.mk a b c) (h1.trans h2.symm)
  unfold Pool.counts
  refine or_congr ⟨fun hy => ?_, ?_⟩ ⟨?_, ?_⟩
  · obtain ⟨⟨z, u⟩, hz, rfl⟩ := List.mem_map.1 hy
    exact here z u hz hs
  · rintro ⟨z, u, hz, -, hzs, e⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [same hs hzs e1 e2]
    exact List.mem_map.2 ⟨_, hz, rfl⟩
  · rintro ⟨a, ha, b, hb, hne, h1, h2, h3, h4⟩
    obtain ⟨⟨a, u⟩, ha', rfl⟩ := List.mem_map.1 ha
    obtain ⟨⟨b, w⟩, hb', rfl⟩ := List.mem_map.1 hb
    refine ⟨_, _, h3 ▸ here a u ha' (h1.trans hs), h4 ▸ here b w hb' (h2.trans hs), fun e => hne (same (h1.trans hs) (h2.trans hs) (by rw [h3, h4]) e)⟩
  · rintro ⟨X, Y, ⟨a, u, ha, -, h1, e1⟩, ⟨b, w, hb, -, h2, e2⟩, hne⟩
    obtain ⟨g1, rfl⟩ := Prod.mk.inj e1
    obtain ⟨g2, rfl⟩ := Prod.mk.inj e2
    exact ⟨a, List.mem_map.2 ⟨_, ha, rfl⟩, b, List.mem_map.2 ⟨_, hb, rfl⟩, fun e => hne (e ▸ rfl), h1.trans hs.symm, h2.trans hs.symm, (r.2.key.injective g1).symm, (r.2.key.injective g2).symm⟩

/-- **The votes that a node uses when it votes in slot `s + 1`** are those of the level: its votes from before the freeze, and those of the one proposal. -/
theorem sameViews [Ordered r] (hc : Faithful r) (h : Good t m) {s : Nat} (hs : (params r).slot t = s + 1) (ht : t < EpbsRun.time r (4 * s + 6)) (time : Nat) :
    let cut := ETime.of (freeze (params r) (s + 1))
    let taken := {x : Proposal V (Spot r) × V × Spot r | m.offers (s + 1) = {x.1} ∧ m.lone (s + 1) ∧ x.2 ∈ x.1.votes.all ∧ (x.2 ∈ m.heads s ∨ x.2.1 ∈ votedTwice (m.heads s))}
    EpbsRules.SameVotes Slots.Name.root r.2.key.symm m.fg.toFrame
      ⟨m.headsBy s cut ∪ Prod.snd '' taken, {x ∈ m.headsBy s cut | x.2 ∈ m.hasBy cut ∧ m.root ≤ x.2} ∪ Prod.snd '' {x ∈ taken | x.2 ∈ x.1.votes.resolved ∧ x.2.2 ∈ m.has ∧ m.root ≤ x.2.2}, time⟩
      (AC.views (params r) m.ac m.fg.toFrame t false) (target r s) := by
  intro cut taken
  have base := h.sameVotes hc s cut time
  have mem := fun y => views_mem (sp := params r) (A := m.ac) (Φ := m.fg.toFrame) hs y
  have baseSlot : ∀ y ∈ (m.ac.headView m.fg.toFrame s cut).held, y.slot = s := fun y hy => let ⟨_, _, h, _⟩ := AC.mem_read_held.1 hy; h
  -- the votes that the one proposal lists
  have decl : ∀ C ∈ m.fg.toFrame.tree, C.slot = s + 1 → m.ac.declarations C.root = declOf C := fun C hC hs => h.fine.listed C hC.1 (h.not_genesis hC.1 hs)
  have lists : ∀ C ∈ m.fg.toFrame.tree, C.slot = s + 1 → ∀ y : HeadVote (Fintype.card V), (y ∈ (m.ac.declarations C.root).held ↔ y ∈ C.acPayload.heads.held ∧ y.slot = s) ∧
      (y ∈ (m.ac.declarations C.root).support ↔ y ∈ C.acPayload.heads.support ∧ y ∈ C.acPayload.heads.held ∧ y.slot = s) := by
    intro C hC hCs y
    rw [decl C hC hCs]
    exact declOf_mem hCs y
  have votes : ∀ C ∈ m.fg.toFrame.tree, C.slot = s + 1 → ∀ z, (z ∈ (proposal (⟨C.root⟩ : Name r)).votes.all ↔ ∃ y : HeadVote (Fintype.card V), y ∈ C.acPayload.heads.held ∧ y.slot = s ∧ (r.2.key y.signer, target r s y.target) = z) ∧
      (z ∈ (proposal (⟨C.root⟩ : Name r)).votes.resolved ↔ ∃ y : HeadVote (Fintype.card V), y ∈ C.acPayload.heads.held ∧ y.slot = s ∧ y ∈ C.acPayload.heads.support ∧ (r.2.key y.signer, target r s y.target) = z) := by
    intro C hC hCs z
    rw [proposal_eq hc (h.honest hC.1), hCs]
    simp only [Set.mem_image, Set.mem_ofPred, Nat.add_right_cancel_iff, Nat.add_sub_cancel, and_assoc, and_self]
  have listed : ∀ x X, (∃ Q, (Q, x, X) ∈ taken) ↔ ∃ y C, y.signer = r.2.key.symm x ∧ target r s y.target = X ∧ AC.uniqueProposal (params r) m.ac m.fg.toFrame (s + 1) C ∧
      y ∈ (m.ac.declarations C.root).held ∧ y.slot = s ∧ (m.ac.heads : Pool (Fintype.card V) Node).counts y := by
    intro x X
    constructor
    · rintro ⟨Q, h1, h2, h3, h4⟩
      obtain ⟨C, hC, hCs, rfl⟩ : Q ∈ m.offers (s + 1) := h1 ▸ rfl
      obtain ⟨y, hy, hys, e⟩ := (votes C hC hCs _).1.1 h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨y, C, (r.2.key.symm_apply_apply _).symm, rfl, (h.unique_iff).2 ⟨hC, hCs, h1, h2⟩, (lists C hC hCs y).1.2 ⟨hy, hys⟩, hys, (h.counts_iff ht hys).2 h4⟩
    · rintro ⟨y, C, e1, rfl, hu, h1, h2, h3⟩
      obtain ⟨hC, hCs, h4, h5⟩ := (h.unique_iff).1 hu
      obtain rfl : r.2.key y.signer = x := by rw [e1, r.2.key.apply_symm_apply]
      exact ⟨_, h4, h5, (votes C hC hCs _).1.2 ⟨y, ((lists C hC hCs y).1.1 h1).1, h2, rfl⟩, (h.counts_iff ht h2).1 h3⟩
  have listed' : ∀ x X, (∃ Q, (Q, x, X) ∈ taken ∧ (x, X) ∈ Q.votes.resolved ∧ X ∈ m.has ∧ m.root ≤ X) ↔ ∃ y C, y.signer = r.2.key.symm x ∧ target r s y.target = X ∧ AC.uniqueProposal (params r) m.ac m.fg.toFrame (s + 1) C ∧
      y ∈ (m.ac.declarations C.root).held ∧ y.slot = s ∧ (m.ac.heads : Pool (Fintype.card V) Node).counts y ∧ y ∈ (m.ac.declarations C.root).support ∧ m.ac.headStamp m.fg.toFrame y < ⊤ := by
    intro x X
    constructor
    · rintro ⟨Q, ⟨h1, h2, -, h4⟩, h3, h5⟩
      obtain ⟨C, hC, hCs, rfl⟩ : Q ∈ m.offers (s + 1) := h1 ▸ rfl
      obtain ⟨y, hy, hys, hy', e⟩ := (votes C hC hCs _).2.1 h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨y, C, (r.2.key.symm_apply_apply _).symm, rfl, (h.unique_iff).2 ⟨hC, hCs, h1, h2⟩, (lists C hC hCs y).1.2 ⟨hy, hys⟩, hys, (h.counts_iff ht hys).2 h4,
        (lists C hC hCs y).2.2 ⟨hy', hy, hys⟩, (h.supports hc hys).2 (by rw [h.hasBy_top]; exact h5)⟩
    · rintro ⟨y, C, e1, rfl, hu, h1, h2, h3, h6, h7⟩
      obtain ⟨hC, hCs, h4, h5⟩ := (h.unique_iff).1 hu
      obtain rfl : r.2.key y.signer = x := by rw [e1, r.2.key.apply_symm_apply]
      have hy := ((lists C hC hCs y).1.1 h1).1
      have h8 := (h.supports hc h2).1 h7
      rw [h.hasBy_top] at h8
      exact ⟨_, ⟨h4, h5, (votes C hC hCs _).1.2 ⟨y, hy, h2, rfl⟩, (h.counts_iff ht h2).1 h3⟩, (votes C hC hCs _).2.2 ⟨y, hy, h2, ((lists C hC hCs y).2.1 h6).1, rfl⟩, h8⟩
  have inBlocks : ∀ {C}, AC.uniqueProposal (params r) m.ac m.fg.toFrame (s + 1) C → ∃ u, (C, u) ∈ m.ac.blocks := fun hC => h.fine.noted _ hC.1.1
  refine ⟨target_injective s, fun x X => ?_, fun x X => ?_, fun y hy => ?_, fun y hy y' hy' => ?_, fun y hy => ?_⟩
  · constructor
    · rintro (hx | ⟨⟨Q, _⟩, hx, rfl⟩)
      · obtain ⟨y, hy, e⟩ := (base.all x X).1 hx
        exact ⟨y, (mem y).1.2 (.inl hy), e⟩
      · obtain ⟨y, C, e1, e2, hC, h1, h2, h3⟩ := (listed _ _).1 ⟨Q, hx⟩
        exact ⟨y, (mem y).1.2 (.inr ⟨C, inBlocks hC, hC, h1, h2, h3⟩), e1, e2⟩
    · rintro ⟨y, hy, e⟩
      rcases (mem y).1.1 hy with hy | ⟨C, -, hC, h1, h2, h3⟩
      · exact .inl ((base.all x X).2 ⟨y, hy, e⟩)
      · obtain ⟨Q, hQ⟩ := (listed x X).2 ⟨y, C, e.1, e.2, hC, h1, h2, h3⟩
        exact .inr ⟨_, hQ, rfl⟩
  · constructor
    · rintro (hx | ⟨⟨Q, _⟩, hx, rfl⟩)
      · obtain ⟨y, hy, e⟩ := (base.resolved x X).1 hx
        exact ⟨y, (mem y).2.2 (.inl hy), e⟩
      · obtain ⟨y, C, e1, e2, hC, h1, h2, h3, h4⟩ := (listed' _ _).1 ⟨Q, hx⟩
        exact ⟨y, (mem y).2.2 (.inr ⟨C, inBlocks hC, hC, h1, h2, h3, h4⟩), e1, e2⟩
    · rintro ⟨y, hy, e⟩
      rcases (mem y).2.1 hy with hy | ⟨C, -, hC, h1, h2, h3, h4⟩
      · exact .inl ((base.resolved x X).2 ⟨y, hy, e⟩)
      · obtain ⟨Q, hQ⟩ := (listed' x X).2 ⟨y, C, e.1, e.2, hC, h1, h2, h3, h4⟩
        exact .inr ⟨_, hQ, rfl⟩
  · exact (mem y).1.2 (((mem y).2.1 hy).imp (base.sub ·) fun ⟨C, a, b, c, d, e, _⟩ => ⟨C, a, b, c, d, e⟩)
  · have all : ∀ y ∈ (AC.views (params r) m.ac m.fg.toFrame t false).held, y.slot = s := fun y hy => ((mem y).1.1 hy).elim (baseSlot y) fun ⟨_, _, _, _, h, _⟩ => h
    exact (all y hy).trans (all y' hy').symm
  · rcases (mem y).2.1 hy with hy | ⟨C, -, -, -, h2, -, -, h3⟩
    · exact base.known y hy
    · obtain ⟨⟨B, hB, e, h1, h4⟩, -⟩ := AC.headStamp_lt_iff.1 h3
      have fit : Fitting r s y.target := ⟨B, h.honest hB.1, e, h2 ▸ h1, fun e => h4 (e.trans h2.symm)⟩
      rw [target_fits fit]
      exact ⟨node_spot _, B, hB, e⟩
end Good

/-! ## In a run -/

/-- At a time the level reads a node in the call in which it votes early, if it does, and else before its tick. -/
theorem at_cases (v : V) (T : Nat) : (T % 4 = 1 ∧ votingEarly r v (T / 4) (EpbsRun.at r v T)) ∨ (¬ (T % 4 = 1 ∧ ∃ m, votingEarly r v (T / 4) m) ∧ EpbsRun.at r v T = atTick r v T) := by
  classical
  by_cases h : T % 4 = 1 ∧ ∃ m, votingEarly r v (T / 4) m
  · have e : EpbsRun.at r v T = h.2.choose := dite_eq_left h
    exact .inl ⟨h.1, e ▸ h.2.choose_spec⟩
  · exact .inr ⟨h, dite_eq_right h⟩

omit [Nonempty V] in
/-- A call is one of an event of its node, which is honest and up then. -/
theorem call_event (hv : (epbsSystem ep V).Valid r) {v : V} {k j : Nat} {e} (he : (eventLog r v k)[j]? = some e) :
    ∃ ev, r.2.events[k]? = some ev ∧ ev.node = v ∧ ev.time = evtTime r k ∧ 0 ≤ evtTime r k ∧ r.2.point.HonestAt v (evtTime r k) := by
  by_cases hy : ∃ ev, r.2.events[k]? = some ev ∧ ev.node = v
  · obtain ⟨ev, hev, hy⟩ := hy
    have ht := evtTime_of_getElem hev
    refine ⟨ev, hev, hy, ht.symm, (Family.cutTime_succ_mem hv (List.getElem?_eq_some_iff.1 hev).1).1, ?_⟩
    rw [ht, ← hy]
    exact (show r.2.ExecutionValid from hv).honest_only ev (List.mem_of_getElem? hev)
  · rw [(event_other (r := r) (y := v) (i := k) fun ev he h => hy ⟨ev, he, h⟩).1] at he
    cases he

omit [Nonempty V] in
/-- **Who may vote is up since the start of the slot before.** -/
theorem joined_awake (hv : (epbsSystem ep V).Valid r) {v : V} {k : Nat} (hs : r.2.SendsAt v k (evtTime r k)) (hj : AC.joined (paramsOf r v) (Reads.atCut r v k).node.ac (evtTime r k)) :
    ∀ u, EpbsRun.time r (4 * ((paramsOf r v).slot (evtTime r k) - 1)) ≤ u → u ≤ evtTime r k → r.1.awake v u = true := by
  have hΔ := r.1.ΔAC_pos
  have h0 : 0 ≤ EpbsRun.time r (4 * ((paramsOf r v).slot (evtTime r k) - 1)) := mul_nonneg (Int.natCast_nonneg _) hΔ.le
  refine (awake_since_of_sends hv hs h0 fun i hi u hu => ?_).2
  have h := WithBot.coe_le_coe.1 ((le_restartTime_atCut hv v k i hi u hu).trans hj)
  refine h.trans ?_
  change 4 * r.1.ΔAC * (((paramsOf r v).slot (evtTime r k) : Int) - 1) ≤ ((4 * ((paramsOf r v).slot (evtTime r k) - 1) : Nat) : Int) * r.1.ΔAC
  have : ((paramsOf r v).slot (evtTime r k) : Int) - 1 ≤ (((paramsOf r v).slot (evtTime r k) - 1 : Nat) : Int) := by omega
  push_cast at this ⊢
  nlinarith

/-- **An early vote**, and the call in which the node casts it. -/
structure Early (r : (epbsSystem ep V).Run) (v : V) (s : Nat) (m : Moment r) (k j : Nat) (e : LogEntry (params r)) (ℓ) : Prop where
  entry : (eventLog r v k)[j]? = some e
  call : e.cut = .ac ℓ
  move : ℓ.call ≠ .restart
  is : m = { before r v k j with ac := taking e.acPre (evtTime r k) ℓ.call }
  sends : r.2.SendsAt v k (evtTime r k)
  slot : (params r).slot (evtTime r k) = s
  start : EpbsRun.time r (4 * s) ≤ evtTime r k
  before : evtTime r k < EpbsRun.time r (4 * s + 1)
  cut : cut r (4 * s) ≤ k
  fresh : e.acPre.voted ≠ (s : Int)
  noted : e.acPost.voted = (s : Int)
  honest : r.2.point.HonestAt v (evtTime r k)
  awake : ∀ u, EpbsRun.time r (4 * (s - 1)) ≤ u → u ≤ evtTime r k → r.1.awake v u = true

theorem early_of (hv : (epbsSystem ep V).Valid r) {v : V} {s : Nat} {m : Moment r} (h : votingEarly r v s m) : ∃ k j e ℓ, Early r v s m k j e ℓ := by
  obtain ⟨k, j, e, ℓ, hj, hl, hlt, h1, h2, em⟩ := h
  obtain ⟨ev, hev, hn, ht, h0, hh⟩ := call_event hv hj
  obtain ⟨g, M, e1, -⟩ := call_entry hv hj hl
  have hpost : (e.acPost : State _) = ((epbsAC (paramsOf r v)).step (r.2.ownKey v) M.ac (Goldilocks.Node.frame M) (evtTime r k) ℓ.call).1 := congrArg LogEntry.acPost e1
  have hpre : (e.acPre : State _) = M.ac := congrArg LogEntry.acPre e1
  have hslot : (params r).slot (evtTime r k) = s := by
    have h := (step_casts (sp := paramsOf r v) (r.2.ownKey v) M.ac (Goldilocks.Node.frame M) (evtTime r k) ℓ.call).voted
    rw [← hpost, ← hpre, h2] at h
    exact_mod_cast (h.resolve_left (Ne.symm h1)).symm
  have hr : ℓ.call ≠ .restart := by
    intro hr
    rw [hr] at hpost
    exact h1 (h2 ▸ (congrArg State.voted hpre).trans (congrArg State.voted hpost).symm)
  have hs : r.2.SendsAt v k (evtTime r k) := by
    cases ev with
    | tick w t => obtain rfl : w = v := hn; exact .inl (ht ▸ hev)
    | deliver w o t => obtain rfl : w = v := hn; exact .inr ⟨o, ht ▸ hev⟩
    | restart w t =>
      obtain rfl : w = v := hn
      have p := (event_path hv w hev rfl).1
      rw [p] at hj
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hj)
      cases hl
      exact (hr rfl).elim
  have hts : EpbsRun.time r (4 * s) ≤ evtTime r k := by
    have h := (ProtocolBlocks.ts_le_iff_le_slot (sp := params r) h0 (s : Int)).2 (by rw [hslot])
    refine le_of_eq_of_le ?_ h
    change ((4 * s : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * (s : Int)
    push_cast; ring
  refine ⟨k, j, e, ℓ, hj, hl, hr, em, hs, hslot, hts, hlt, not_lt.1 fun h => ?_, h1, h2, hh, ?_⟩
  · have h := (lt_cut hv hev).1 h
    rw [ht] at h
    rcases h with h | ⟨-, h⟩
    · exact absurd hts (not_le.2 h)
    · rcases hs with hs | ⟨o, hs⟩ <;> (rw [hs] at hev; cases hev; cases h)
  · have hj := (event_casts hv v k).up e (List.mem_of_getElem? hj) (by rw [h2]; exact Ne.symm h1)
    have := joined_awake hv hs hj
    change ∀ u, EpbsRun.time r (4 * ((params r).slot (evtTime r k) - 1)) ≤ u → _ at this
    rwa [hslot] at this

omit [Nonempty V] in
theorem time_mono {T T' : Nat} (h : T ≤ T') : time r T ≤ time r T' := mul_le_mul_of_nonneg_right (by exact_mod_cast h) r.1.ΔAC_pos.le

/-- **Who is awake for long was awake for less.** Who votes early was awake since the start of the slot before. -/
theorem up_mono [Ordered r] (c W η : Time) (hv : (epbsSystem ep V).Valid r) (s : Nat) {d d' : Nat} (h : d ≤ d') : (run r c W η).up s d' ⊆ (run r c W η).up s d := by
  intro v hu
  by_cases hd : d = d'
  · exact hd ▸ hu
  have hle : time r (4 * s + d) ≤ time r (4 * s + d') := time_mono (by omega)
  rcases hu with ⟨⟨h1, h2⟩, h3⟩ | ⟨rfl, m, hm⟩
  · exact .inl ⟨⟨fun hf => h1 (r.2.point.faultyAt_mono hle hf), fun u a b => h2 u a (b.trans hle)⟩, hle.trans h3⟩
  · obtain ⟨k, j, e, ℓ, E⟩ := early_of hv hm
    obtain ⟨ev, hev, -⟩ := call_event hv E.entry
    have hk : time r (4 * s + d) ≤ evtTime r k := (time_mono (by omega)).trans E.start
    exact .inl ⟨⟨fun hf => E.honest (r.2.point.faultyAt_mono hk hf), fun u a b => E.awake u a (b.trans hk)⟩, hk.trans (Family.cutTime_succ_mem hv (List.getElem?_eq_some_iff.1 hev).1).2⟩

/-- **The moment at which a node votes** in slot `s + 1`, or would vote: it is in order, and the node has kept all since the freeze. A node that votes early may fall asleep right after. -/
theorem vote_moment (hc : Faithful r) (c W η : Time) [Ordered r] {v : V} {s : Nat} (hv : v ∈ (run r c W η).up s 5) :
    ∃ t, Good t (EpbsRun.at r v (4 * s + 5)) ∧ (params r).slot t = s + 1 ∧ t ≤ EpbsRun.time r (4 * s + 5) ∧
      Stores (n := Fintype.card V) (EpbsRun.time r (4 * s + 3) ≤ ·) (atTick r v (4 * s + 3)).ac (EpbsRun.at r v (4 * s + 5)).ac ∧ Pools (n := Fintype.card V) (EpbsRun.time r (4 * s + 3) ≤ ·) (atTick r v (4 * s + 3)).ac (EpbsRun.at r v (4 * s + 5)).ac := by
  have hx := hc.exec
  have hΔ : (0 : Int) < r.1.ΔAC := r.1.ΔAC_pos
  have t5 : EpbsRun.time r (4 * s + 5) = EpbsRun.time r (4 * s) + 5 * r.1.ΔAC := by unfold EpbsRun.time; push_cast; ring
  have t4 : EpbsRun.time r (4 * s + 4) = EpbsRun.time r (4 * s) + 4 * r.1.ΔAC := by unfold EpbsRun.time; push_cast; ring
  have t3 : EpbsRun.time r (4 * s + 3) = EpbsRun.time r (4 * s) + 3 * r.1.ΔAC := by unfold EpbsRun.time; push_cast; ring
  have ets : (params r).ts ((s + 1 : Nat) : Int) = EpbsRun.time r (4 * s + 4) := by
    change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) = ((4 * s + 4 : Nat) : Int) * r.1.ΔAC
    push_cast; ring
  rcases at_cases (r := r) v (4 * s + 5) with ⟨-, he⟩ | ⟨hn, hat⟩
  · -- it votes early, in a call
    obtain ⟨k, j, e, ℓ, E⟩ := early_of hx (s := s + 1) (by rwa [show (4 * s + 5) / 4 = s + 1 by omega] at he)
    have hcut : cut r (4 * s + 3) ≤ k := (cut_le (by rw [show 4 * (s + 1) = 4 * s + 4 by ring]; linarith)).trans E.cut
    have hlt : evtTime r k ≤ EpbsRun.time r (4 * s + 5) := E.before.le
    obtain ⟨q1, q2⟩ := since_call hx hcut E.entry E.call E.move
    rw [E.is]
    exact ⟨_, (good_call hc E.entry E.call E.honest).1, E.slot, hlt, q1, q2 fun u a b => E.awake u ((time_mono (by omega)).trans a) b⟩
  · -- it votes after its tick
    obtain ⟨hh, haw⟩ : r.2.point.HonestAt v (EpbsRun.time r (4 * s + 5)) ∧ ∀ u, EpbsRun.time r (4 * s) ≤ u → u ≤ EpbsRun.time r (4 * s + 5) → r.1.awake v u = true :=
      (hv.resolve_right fun ⟨_, hm⟩ => hn ⟨by omega, by rwa [show (4 * s + 5) / 4 = s + 1 by omega]⟩).1
    rw [hat]
    have hs := since_cut hx v (T := 4 * s + 3) (cut_le (show EpbsRun.time r (4 * s + 3) ≤ EpbsRun.time r (4 * s + 5) by linarith))
    refine ⟨_, good_atTick hx hh, ProtocolBlocks.slot_of_mem (params r) (s + 1) (by rw [ets]; linarith) (by
      change _ < 4 * r.1.ΔAC * ((s + 1 + 1 : Nat) : Int)
      unfold EpbsRun.time; push_cast; nlinarith), le_rfl, hs.1, hs.2 _ (fun u h1 => haw u (by linarith)) fun k hk hkl => ?_⟩
    have he := List.getElem?_eq_getElem hkl
    rw [evtTime_of_getElem he]
    exact ((lt_cut hx he).1 hk).elim le_of_lt fun h => h.1.le

/-- **The votes that a node uses when it votes** in slot `s + 1` are those of the level. `b` says what nodes do with proposals: they take votes from the only one. -/
theorem vote_votes (hc : Faithful r) (c W η : Time) [Ordered r] {v : V} {s : Nat} (hv : v ∈ (run r c W η).up s 5) {b : Chain.Ballot V (Spot r)}
    (hb : ∀ S, b.takes (s + 1) v S = {Q | S = {Q} ∧ (mail r).lone v (4 * (s + 1) + 1)}) : ∃ t, (params r).slot t = s + 1 ∧
      let m := EpbsRun.at r v (4 * s + 5)
      Good t m ∧ t ≤ EpbsRun.time r (4 * s + 5) ∧ EpbsRules.SameVotes Slots.Name.root r.2.key.symm m.fg.toFrame ((run r c W η).view b v s) (AC.views (params r) m.ac m.fg.toFrame t false) (target r s) := by
  obtain ⟨t, hg, hs, ht, q1, q2⟩ := vote_moment hc c W η hv
  refine ⟨t, hs, hg, ht, ?_⟩
  have hΔ : (0 : Int) < r.1.ΔAC := r.1.ΔAC_pos
  have hx := hc.exec
  have hy : r.2.point.HonestAt v (EpbsRun.time r (4 * s + 3)) := ((up_mono c W η hx s (by omega : 3 ≤ 5) hv).resolve_right fun h => absurd h.1 (by omega)).1.1
  have t6 : t < EpbsRun.time r (4 * s + 6) := ht.trans_lt (mul_lt_mul_of_pos_right (by push_cast; linarith) hΔ)
  have e3 : freeze (params r) (s + 1) = EpbsRun.time r (4 * s + 3) := by
    unfold freeze EpbsRun.time
    change 4 * r.1.ΔAC * (((s + 1 : Nat) : Int) - 1) + 3 * r.1.ΔAC = _
    push_cast; ring
  have key := hg.sameViews hc hs t6 (4 * s + 5)
  dsimp only at key ⊢
  rw [e3, ← heads_atTick hx (by omega) q2, ← has_atTick hx (by omega) hy q1] at key
  have e4 : EpbsRun.at r v (4 * s + 3) = atTick r v (4 * s + 3) := at_eq (by omega)
  have er : (run r c W η).received (s + 1) v = (EpbsRun.at r v (4 * s + 5)).offers (s + 1) := Set.ext fun Q => and_iff_left (Nat.succ_pos s)
  have tk : (run r c W η).taken b v s = {x | (EpbsRun.at r v (4 * s + 5)).offers (s + 1) = {x.1} ∧ (EpbsRun.at r v (4 * s + 5)).lone (s + 1) ∧ x.2 ∈ x.1.votes.all ∧
      (x.2 ∈ (EpbsRun.at r v (4 * s + 5)).heads s ∨ x.2.1 ∈ votedTwice ((EpbsRun.at r v (4 * s + 5)).heads s))} := by
    unfold Chain.Run.taken
    rw [er, hb]
    have el : (mail r).lone v (4 * (s + 1) + 1) = (EpbsRun.at r v (4 * s + 5)).lone (s + 1) := congrArg (EpbsRun.at r v (4 * s + 5)).lone (by omega : (4 * (s + 1) + 1) / 4 = s + 1)
    rw [el]
    exact Set.ext fun x => and_assoc
  rw [← tk, ← e4] at key
  exact key

end Consensus.Layers.Slots.EpbsRun
end
