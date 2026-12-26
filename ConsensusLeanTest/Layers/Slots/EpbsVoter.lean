module
public import ConsensusLeanTest.Layers.Slots.EpbsHeads
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Check.Guide
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

public section

/-! # Today's ePBS voter and the level find the same vote

`voter_head`: a voter of the level has one head, and the walk of today's node ends at a place for
which the level may vote there (`ballot`). The two walks differ in two ways, and the ballot makes up
for both:

* Today's walk enters a proposal of the slot without a majority. The walk of the level ends below
  it, and the ballot takes a proposal on the head.
* If the walk starts at a lock that is not in the vote domain, today's node settles the payload of
  this block among all that it knows. The walk of the level stays at the lock, and the ballot
  settles the payload. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRules

open Consensus EpbsGoldilocks Chain Epbs Framed Relation TodayEpbs

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop}
  {sp : Goldilocks.AC.ACParams} {name slot : B → Nat} {who : V ≃ Fin sp.n} {A : State sp.n}
  {Φ : Frame sp.n} {t : Time} {l : Limits (Place onPayload)} {S : Look V (Place onPayload)}
  {D : Declaration sp.n Node} {place : Node → Place onPayload} {k m : Nat}
  {locks : Set (Place onPayload)} {X : Place onPayload} {cast : Sample → B × Bool}

/-- **What a voter knows besides**: the vote domain, the proposals of slot `k`, and which payloads
it got in time. -/
structure Voter (sp : Goldilocks.AC.ACParams) (name slot : B → Nat) (A : State sp.n) (Φ : Frame sp.n)
    (r : Run V (Place onPayload)) (P : Mail V B) (v : V) (m : Nat) (dom : Set (Place onPayload))
    (offers : Set (Proposal V (Place onPayload))) : Prop where
  dom : ∀ Y, In name Φ Y → (Y ∈ dom ↔ InTime sp A Φ (m + 1) (node name Y))
  /-- The proposals of the slot are blocks of the frame, each just above its parent. -/
  offer : ∀ Q ∈ offers, In name Φ Q.block → Q.block.payload = .open ∧
    slot Q.block.block = m + 1 ∧ Q.parent ⋖ Q.block
  offered : ∀ c, ∀ C ∈ Φ.tree, C.root = name c → C.slot = m + 1 →
    ∃ Q ∈ offers, Q.block = ⟨c, .open⟩
  bnd : ∀ c, ∀ C ∈ Φ.tree, C.root = name c → C.slot = m →
    (bound r P v m c ↔ AC.fullBound sp A Φ (m + 1) C)
  got : ∀ c, ∀ C ∈ Φ.tree, C.root = name c → C.slot = m →
    ((⟨c, .paid⟩ : Place onPayload) ∈ r.has v (4 * m + 3) ↔ Received sp A (m + 1) C)

omit [Finite V] [OrderBot B] in
/-- Two places just below one place are the same. -/
theorem below_unique (ht : Chain.Tree B) {X Y Z : Place onPayload} (h1 : X ⋖ Z) (h2 : Y ⋖ Z) :
    X = Y := by
  rcases tree ht X Y Z h1.1.le h2.1.le with h | h
  · exact h.eq_or_lt.resolve_right fun h3 => h1.2 h3 h2.1
  · exact (h.eq_or_lt.resolve_right fun h3 => h2.2 h3 h1.1).symm

namespace Moment

variable (M : Moment sp name slot who A Φ t l S D place k m locks X)
include M

/-- The limits of a voter are those of its vote domain. -/
theorem inside_eq {dom : Set (Place onPayload)}
    (hdom : ∀ Y, In name Φ Y → (Y ∈ dom ↔ InTime sp A Φ k (node name Y))) :
    l.inside dom = only name l (Goes sp A Φ k (false = true) (false = true)) := by
  have h := M.sees
  have hin : ∀ Y ∈ l.stop, In name Φ Y := fun Y hY =>
    let ⟨C, hC, e, _⟩ := (h.stop Y).1 hY
    ⟨C, h.ok.viableHeads_subset hC, e⟩
  have hne : (∃ Y ∈ l.stop, Y ∈ dom) ↔ Φ.viableTree (region sp A Φ k) ≠ ∅ := by
    rw [← Set.nonempty_iff_ne_empty]
    constructor
    · rintro ⟨Y, hY, hd⟩
      have h1 := (hdom Y (hin Y hY)).1 hd
      obtain ⟨C, hC, e, -⟩ := (h.stop Y).1 hY
      have hCt := h.ok.viableHeads_subset hC
      have h2 : C ∈ region sp A Φ k := by
        refine (M.region_iff hCt).2 ?_
        by_cases hp : (node name Y).status = .pending
        · rwa [show (⟨C.root, .pending⟩ : Node) = node name Y by rw [e, ← hp]; rfl]
        · exact inTime_down M.grow ⟨C, hCt, rfl, .inl ⟨rfl, e.symm, hp⟩⟩ h1
      exact ⟨C, h2, h.ok.rooted.2 C hCt, C, h2, hC, .refl⟩
    · rintro ⟨-, -, -, C, hC, hv, -⟩
      have hCt := hC.1
      obtain ⟨c, hc⟩ := h.named C hCt
      have hY : (⟨c, .open⟩ : Place onPayload) ∈ l.stop :=
        (h.stop _).2 ⟨C, hv, hc.symm, fun h1 => by cases h1⟩
      refine ⟨_, hY, (hdom _ (hin _ hY)).2 ?_⟩
      have := (M.region_iff hCt).1 hC
      rwa [show (⟨C.root, .pending⟩ : Node) = node (onPayload := onPayload) name ⟨c, .open⟩ by
        rw [← hc]; rfl] at this
  unfold Limits.inside only Goes
  congr 1
  ext Y
  refine and_congr_right fun hY => ?_
  rw [hne, hdom Y (hin Y hY)]
  simp

/-- What today's voter may cross, if it starts in the vote domain. -/
theorem crosses_voter {a : Node}
    (ha : AC.beacon sp Φ a ∈ Φ.viableTree (among sp A Φ k (false = true) (false = true))) {c : B}
    {C : Beacon sp.n} (eC : C.root = name c) (s : Payload) :
    crosses sp A Φ k a (false = true) (false = true) ⟨C.root, status s⟩ ↔
      (⟨c, s⟩ : Place onPayload) ∈
        (only name l (Goes sp A Φ k (false = true) (false = true))).cross ∧
      (AC.freshFullReady sp A Φ k ⟨C.root, status s⟩ ∨ s = .paid ∧ (⟨c, .missed⟩ : Place onPayload) ∉
        (only name l (Goes sp A Φ k (false = true) (false = true))).cross) := by
  have e : ∀ s, (⟨C.root, status s⟩ : Node) = node name (⟨c, s⟩ : Place onPayload) := fun s => by
    rw [eC]; rfl
  have hm : AC.domain sp A Φ (among sp A Φ k (false = true) (false = true)) ⟨C.root, .empty⟩ ↔
      (⟨c, .missed⟩ : Place onPayload) ∈
        (only name l (Goes sp A Φ k (false = true) (false = true))).cross := by
    rw [← M.frozen_iff, ← e .missed]
    exact ⟨fun h => ⟨h, .inr (.inl (by simp [status]))⟩, fun h => h.1⟩
  have hf := M.frozen_iff (p := false = true) (q := false = true) (Y := ⟨c, s⟩)
  rw [← e s] at hf
  unfold crosses
  dsimp only
  rw [hf, hm]
  constructor
  · rintro ⟨h1, h2⟩
    have h2 := (h2.resolve_left Bool.false_ne_true).resolve_left Bool.false_ne_true
    exact ⟨h1.resolve_right fun h3 => h3.2.2.1 ha,
      h2.imp_right fun h3 => ⟨status_full.1 h3.2.1, h3.2.2⟩⟩
  · exact fun ⟨h1, h2⟩ => ⟨.inl h1, .inr (.inr (h2.imp_right fun h3 =>
      ⟨h1, status_full.2 h3.1, h3.2⟩))⟩

/-- The start of the walk may be crossed if it may be settled. -/
theorem start_cross {p q : Prop} {Y : Place onPayload}
    (hY : Y ∈ (only name l (Goes sp A Φ k p q)).cross) (hle : X.block ≤ Y.block) :
    AC.beacon sp Φ (node name X) ∈ Φ.viableTree (among sp A Φ k p q) := by
  have h := M.sees
  have hX : (⟨X.block, .open⟩ : Place onPayload) ∈ (only name l (Goes sp A Φ k p q)).cross := by
    obtain ⟨-, W, hW, h1⟩ := hY
    exact ⟨h.root_le M.start_in, W, hW, (open_le.2 hle).trans h1⟩
  obtain ⟨⟨C, hC, e, -⟩, -⟩ := (h.cross_iff fun _ _ => M.goes_down).1 hX
  rw [← M.among_eq] at hC
  obtain ⟨h1, h2⟩ := M.beacon_start
  have hCt : C ∈ Φ.tree := by
    have := hC.1
    rw [M.among_eq] at this
    exact this.1
  rwa [h.ok.coherent.1 h1 hCt (h2.trans e.symm)]

end Moment

/-- **A voter has one head here, and may vote there as today's node does.** `Ψ` and `view` are the
limits and the votes of the nodes, and `S'` are the proposals that the voter may vote for. -/
theorem voter_head (M : Moment sp name slot who A Φ t l S D place (m + 1) m locks X)
    (r : Run V (Place onPayload)) (P : Mail V B) {v : V} {dom : Set (Place onPayload)}
    {offers : Set (Proposal V (Place onPayload))} (N : Voter sp name slot A Φ r P v m dom offers)
    (Ψ : V → Nat → Limits (Place onPayload)) (view : V → Nat → Look V (Place onPayload))
    (hΨ : Ψ v (4 * m + 5) = l) (hview : view v m = S)
    (hD : D = AC.views sp A Φ t false) (hS : S.time = 4 * m + 5)
    (mail : SameMail name who Φ A.ptc m (Goldilocks.AC.freeze sp (m + 1)) (P v m 3) (P v m 5) cast) :
    ∃ H, (∀ Y, (TodayEpbs.guide slot name (ready r P) v (l.inside dom).cross (l.inside dom).stop m
        S).IsEnd (insert l.root locks) Y ↔ Y = H) ∧
      ∃ Z, node name Z = (AC.walk sp A Φ t false).2.1 ∧
        (ballot slot name (ready r P) Ψ P.lone view).picks (m + 1) v
          {Q ∈ offers | Q.block ∈ (l.inside dom).cross} H Z := by
  classical
  have h := M.sees
  subst hD
  rw [M.inside_eq N.dom]
  set F := Goes sp A Φ (m + 1) (false = true) (false = true) with hF
  have e : (AC.walk sp A Φ t false).2.1 = headWalk Φ (node name X) (m + 1)
      (AC.views sp A Φ t false) (AC.splitCount sp A Φ (m + 1) false) (AC.views sp A Φ t false)
      (crosses sp A Φ (m + 1) (node name X) (false = true) (false = true)) A.holds id Φ.tree.ncard
        (AC.beacon sp Φ (node name X)) (node name X).status := by
    rw [M.start]
    exact walk_eq false false M.time
  obtain ⟨hB, eB⟩ := M.beacon_start
  -- both settle a payload in the same way
  let fresh := fun c : B => AC.freshFullReady sp A Φ (m + 1) ⟨name c, .full⟩
  have hT : ∀ c, ∀ C ∈ Φ.tree, C.root = name c → C.slot < m + 1 →
      (Settles slot name (ready r P) v m S c ↔ fresh c ∧
        Picks Φ (m + 1) (AC.views sp A Φ t false) (AC.splitCount sp A Φ (m + 1) false C) C) := by
    intro c C hC eC h1
    have hfr : fresh c ↔ (C.slot = m → AC.fullBound sp A Φ (m + 1) C ∨ Received sp A (m + 1) C) := by
      change AC.freshFullReady sp A Φ (m + 1) ⟨name c, .full⟩ ↔ _
      rw [← eC, fresh_iff h hC, Nat.add_right_cancel_iff]
    refine M.settles_iff rfl hC eC (fun hm => hfr.2 fun h2 => absurd h2 hm) (fun hm => ?_)
    unfold ready
    rw [hS, ite_eq_left rfl, hfr, N.bnd c C hC eC hm, N.got c C hC eC hm]
    refine and_congr (by simp [hm]) ?_
    unfold AC.splitCount
    exact (mail.says_voter hC eC hm _).symm
  -- the sides of a place without its payload settled
  let g' := TodayEpbs.guide slot name (ready r P) v
    {E ∈ (Ψ v (4 * m + 5)).cross | E.payload ≠ .open} Set.univ m S
  have g'_def : ∀ H Z, g'.IsEnd {H} Z →
      (∀ Q ∈ offers, Q.block ∈ (only name l F).cross → Q.parent ≠ H) →
        (ballot slot name (ready r P) Ψ P.lone view).picks (m + 1) v
          {Q ∈ offers | Q.block ∈ (only name l F).cross} H Z := by
    intro H Z h1 h2
    refine .inr ⟨fun Q hQ => h2 Q hQ.1 hQ.2, ?_⟩
    change (TodayEpbs.guide slot name (ready r P) v
      {E ∈ (Ψ v (4 * m + 5)).cross | E.payload ≠ .open} Set.univ m (view v m)).IsEnd {H} Z
    rw [hview]
    exact h1
  have settled : ∀ H : Place onPayload, H.payload ≠ .open → g'.children H = ∅ := fun H hH =>
    Set.eq_empty_iff_forall_notMem.2 fun E hE => hH (is_open (from_open hE.1 hE.2.1.2)).2
  have hcrossIn : ∀ {Y : Place onPayload}, Y ∈ (only name l F).cross → In name Φ Y := fun hY =>
    let ⟨⟨C, hC, e, _⟩, _⟩ := (h.cross_iff fun _ _ => M.goes_down).1 hY
    ⟨C, hC.1.1, e⟩
  by_cases ha : AC.beacon sp Φ (node name X) ∈
      Φ.viableTree (among sp A Φ (m + 1) (false = true) (false = true))
  · -- the walk starts in the vote domain
    have quiet : ∀ (C : Beacon sp.n) (s : Status), s ≠ .full →
        AC.freshFullReady sp A Φ (m + 1) ⟨C.root, s⟩ := fun C s hs E _ _ h1 =>
      absurd (congrArg Node.status h1) hs
    have w : SameWay name slot A Φ l F (AC.views sp A Φ t false) (m + 1)
        (AC.splitCount sp A Φ (m + 1) false)
        (crosses sp A Φ (m + 1) (node name X) (false = true) (false = true))
        (Settles slot name (ready r P) v m S) fresh :=
      { sees := h
        down := fun _ _ => M.goes_down
        now := M.now
        opens := fun c C _ eC => (M.crosses_voter ha eC .open).trans
          (and_iff_left (.inl (quiet C _ (by simp [status]))))
        missed := fun c C _ eC => (M.crosses_voter ha eC .missed).trans
          (and_iff_left (.inl (quiet C _ (by simp [status]))))
        pays := fun c C _ eC => (M.crosses_voter ha eC .paid).trans (by
          rw [eC]
          simp [fresh, status, hF])
        settles := fun c C hC eC h1 _ => hT c C hC eC h1 }
    obtain ⟨Z, hZi, h1, h2, h3⟩ := w.walk M.votes (m := m) rfl (strict := True)
      (c := (settling slot name (m + 1) (Settles slot name (ready r P) v m S) (only name l F).cross
        (only name l F).stop m S).counts)
      (fun E => ⟨.inl, fun h => h.elim id fun h => absurd trivial h.1⟩) (node name X)
      (AC.views sp A Φ t false) _ X _ hB eB (Set.ncard_le_ncard (fun _ h => h.1) h.ok.finite)
    refine ⟨Z, fun Y => end_iff M.highest h1 h2 Y, ?_⟩
    rcases h3 with ⟨h3, h4⟩ | ⟨-, c, E, hE, eE, hsl, h3, hcov, hcr⟩
    swap
    · -- today's walk goes on to a proposal
      refine ⟨⟨c, .open⟩, ?_, .inl ?_⟩
      · rw [e]
        exact (congrArg₂ Node.mk eE.symm rfl).trans h3.symm
      obtain ⟨Q, hQ, eQ⟩ := N.offered c E hE eE hsl
      have := (N.offer Q hQ (eQ ▸ ⟨E, hE, eE⟩)).2.2
      rw [eQ] at this
      exact ⟨Q, ⟨hQ, eQ ▸ hcr⟩, below_unique h.tree this hcov, eQ.symm⟩
    refine ⟨Z, (e.trans h3).symm, g'_def Z Z ⟨Z, isGreatest_singleton, .refl, ?_⟩ ?_⟩
    swap
    · rintro Q hQ hcr rfl
      obtain ⟨h5, h6, h7⟩ := N.offer Q hQ (hcrossIn hcr)
      obtain ⟨E, hE, eE⟩ := hcrossIn hcr
      have eQ : Q.block = ⟨Q.block.block, .open⟩ := Place.ext rfl h5
      refine h4 trivial E hE ((w.opens _ E hE eE).2 (eQ ▸ hcr)) ?_ _ eE (eQ ▸ h7)
      rw [← h.slot _ E hE eE, h6]
    by_cases hZ : Z.payload = .open
    swap
    · exact settled Z hZ
    -- a walk that ends at a block has not settled its payload, so the block is of this slot
    refine Set.eq_empty_iff_forall_notMem.2 fun E hE => ?_
    have eE := is_open (from_open hE.1 hE.2.1.2)
    have hlt : slot Z.block < m + 1 := by
      rw [eE.1]
      exact (side_counts hE.2.1.2).1 (hE.2.2 trivial)
    have hZc : Z ∈ (only name l F).cross := by
      rcases h1.cases_tail with h5 | ⟨Y, -, h5⟩
      · refine (h.cross_iff fun _ _ => M.goes_down).2 ?_
        rw [M.among_eq] at ha
        rw [h5] at hZ ⊢
        have h6 : node name X = ⟨(AC.beacon sp Φ (node name X)).root, .pending⟩ := by
          rw [eB, ← status_pending.2 hZ]; rfl
        exact ⟨⟨_, ha, eB, .inl (status_pending.2 hZ)⟩, by rw [h6]; exact ha.1.2⟩
      · exact h5.1.2.1
    obtain ⟨-, W, hW, hZW⟩ := id hZc
    have hWi : In name Φ W := let ⟨C, hC, e', _⟩ := (h.stop W).1 hW.1
      ⟨C, h.ok.viableHeads_subset hC, e'⟩
    have side : ∀ Y : Place onPayload, Z ⋖ Y → Y ∈ (only name l F).cross → False := by
      intro Y h5 h6
      have h7 : Y.payload ≠ .open := fun h8 => by
        obtain ⟨G, -, -, ⟨-, -, h9⟩ | ⟨-, C, -, -, h9⟩⟩ := h.edge_of hZi (hcrossIn h6) h5
        · exact h9 (status_pending.2 h8)
        · have := h9.2.2
          rw [show (node name Z).status = status Z.payload from rfl, hZ] at this
          exact this
      have h8 : Y ∈ (∅ : Set (Place onPayload)) := h2 ▸ ⟨h5, h6, fun _ => (side_counts h7).2 (by
        rwa [← (is_open (from_open h5 h7)).1])⟩
      exact h8
    rcases hZW.eq_or_lt with rfl | h5
    · obtain ⟨C, hC, eC, -⟩ := (h.stop Z).1 hW.1
      refine side ⟨Z.block, .missed⟩ ?_ ?_
      · have := open_cover (onPayload := onPayload) (b := Z.block) (p := .missed) (by decide)
        rwa [show (⟨Z.block, .open⟩ : Place onPayload) = Z from Place.ext rfl hZ.symm] at this
      · refine M.frozen_iff.1 ⟨?_, .inr (.inl (by simp [node, status]))⟩
        obtain ⟨⟨C', hC', eC', -⟩, -⟩ := M.frozen_iff.2 hZc
        have h6 : C' ∈ Φ.tree := by
          have := hC'.1
          rw [M.among_eq] at this
          exact this.1
        obtain rfl := h.ok.coherent.1 h6 (h.ok.viableHeads_subset hC) (eC'.trans eC.symm)
        exact ⟨C', hC', eC, .inr ⟨fun h7 => by simp [node, status] at h7, .inl hC⟩⟩
    · obtain ⟨Y, h6, h7⟩ := cover (h.finite.subset fun Y hY => h.down hWi hY.2
        ((block_le (h.root_le hZi)).trans (block_le hY.1.le))) h5
      exact side Y h6 (w.cross_down (Y := W) ⟨h.root_le hWi, W, hW, le_rfl⟩
        ((h.root_le hZi).trans h6.1.le) h7)
  · -- the walk starts at a lock that is not in the vote domain, and ends there
    have out : ∀ Y ∈ (only name l F).cross, ¬ X.block ≤ Y.block := fun Y hY h1 =>
      ha (M.start_cross hY h1)
    have none : (TodayEpbs.guide slot name (ready r P) v (only name l F).cross
        (only name l F).stop m S).children X = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun E hE => out E hE.2.1 (block_le hE.1.1.le)
    refine ⟨X, fun Y => end_iff M.highest .refl none Y, ?_⟩
    have noQ : ∀ Q ∈ offers, Q.block ∈ (only name l F).cross → Q.parent ≠ X := by
      rintro Q hQ hcr rfl
      exact out _ hcr (block_le (N.offer Q hQ (hcrossIn hcr)).2.2.1.le)
    have ends := SameWay.walk_stops (A := A) (D := AC.views sp A Φ t false) (k := m + 1)
      (ptc := AC.splitCount sp A Φ (m + 1) false)
      (dom := crosses sp A Φ (m + 1) (node name X) (false = true) (false = true))
      (C := AC.beacon sp Φ (node name X)) (st := (node name X).status) (node name X)
      (AC.views sp A Φ t false) (fun E hE h1 h2 => by
        obtain ⟨c, hc⟩ := h.named E hE
        have h3 := h1.1.resolve_right fun h3 => h3.2.1 rfl
        have h4 := (M.frozen_iff (Y := ⟨c, .open⟩)).1 (by
          rw [show node (onPayload := onPayload) name ⟨c, .open⟩ = ⟨E.root, .pending⟩ by
            rw [← hc]; rfl]
          exact h3)
        exact out _ h4 ((h.next _ _ _ hB E hE eB hc.symm).2 h2).1.le) Φ.tree.ncard
    rw [ends] at e
    by_cases hX : X.payload = .open
    swap
    · refine ⟨X, ?_, g'_def X X ⟨X, isGreatest_singleton, .refl, settled X hX⟩ noQ⟩
      rw [e, ite_eq_right (show (node name X).status ≠ .pending from fun h1 =>
        hX (status_pending.1 h1)), eB]
      rfl
    rw [ite_eq_left (show (node name X).status = .pending from status_pending.2 hX)] at e
    have eX : X = ⟨X.block, .open⟩ := Place.ext rfl hX
    set C := AC.beacon sp Φ (node name X) with hCd
    -- today's node goes to a side of the lock if this is not ruled out
    have sideOf : ∀ s : Payload, s ≠ .open →
        (crosses sp A Φ (m + 1) (node name X) (false = true) (false = true) ⟨C.root, status s⟩ ↔
          (⟨X.block, s⟩ : Place onPayload) ∈ l.cross ∧
            AC.freshFullReady sp A Φ (m + 1) ⟨C.root, status s⟩) := by
      intro s hs
      have e1 : (⟨C.root, status s⟩ : Node) = node name (⟨X.block, s⟩ : Place onPayload) := by
        rw [eB]; rfl
      have no : ¬ (AC.domain sp A Φ (among sp A Φ (m + 1) (false = true) (false = true))
          ⟨C.root, status s⟩) := by
        rintro ⟨C', hC', eC', -⟩
        have h6 : C' ∈ Φ.tree := by
          have := hC'.1
          rw [M.among_eq] at this
          exact this.1
        exact ha (h.ok.coherent.1 h6 hB eC' ▸ hC')
      rw [h.cross_all, ← e1]
      constructor
      · rintro ⟨h1, h2⟩
        have h2 := (h2.resolve_left Bool.false_ne_true).resolve_left Bool.false_ne_true
        exact ⟨(h1.resolve_left fun h3 => no h3.1).2.2.2, h2.resolve_right fun h3 => no h3.1.1⟩
      · exact fun h1 => ⟨.inr ⟨eB, fun h2 => hs (status_pending.1 h2), ha, h1.1⟩,
          .inr (.inr (.inl h1.2))⟩
    -- if only the payload is left, it is one of an older block
    have only_paid : (⟨X.block, .paid⟩ : Place onPayload) ∈ l.cross →
        (⟨X.block, .missed⟩ : Place onPayload) ∉ l.cross → fresh X.block := by
      intro h1 h2
      change AC.freshFullReady sp A Φ (m + 1) ⟨name X.block, .full⟩
      rw [← eB, fresh_iff h hB, Nat.add_right_cancel_iff]
      intro hm
      exfalso
      obtain ⟨hr, W, hW, hle⟩ := h1
      obtain ⟨G, hG, eG, -⟩ := (h.stop W).1 hW
      have hGt := h.ok.viableHeads_subset hG
      rcases (block_le hle).eq_or_lt with h3 | h3
      · refine h2 ⟨h.root_le ⟨C, hB, eB⟩, ⟨X.block, .missed⟩, (h.stop _).2 ⟨C, ?_, eB,
          fun h4 => by cases h4⟩, le_rfl⟩
        exact h.ok.coherent.1 hGt hB (eG.trans ((congrArg name h3.symm).trans eB.symm)) ▸ hG
      have hXW : X.block ≤ W.block := h3.le
      have anc := (h.anc_iff hB hGt eB eG).2 hXW
      have hGs : G.slot = m + 1 := by
        have h5 := (Goldilocks.Anc.slot_le h.ok.coherent anc).2 fun e' =>
          h3.ne (h.inj (eB.symm.trans ((congrArg _ e').trans eG)))
        have := M.now G hGt
        omega
      have in1 : G ∈ region sp A Φ (m + 1) := ⟨hGt, .inr ⟨G, hGt, hGs, .refl⟩⟩
      have in2 : C ∈ region sp A Φ (m + 1) := ⟨hB, .inr ⟨G, hGt, hGs, anc⟩⟩
      have hv : C ∈ Φ.viableTree (region sp A Φ (m + 1)) :=
        ⟨in2, h.ok.rooted.2 C hB, G, in1, hG, anc⟩
      refine ha ?_
      rwa [show among sp A Φ (m + 1) (false = true) (false = true) = region sp A Φ (m + 1) from
        ite_eq_right fun h4 => (h4.resolve_left Bool.false_ne_true).elim
          (fun h4 => Bool.false_ne_true h4) fun h4 => (h4 ▸ hv : C ∈ (∅ : Set _))]
    obtain ⟨q, hq, h1, h2⟩ := choose (A := A) (Φ := Φ) (D := AC.views sp A Φ t false) (k := m + 1)
      (c := X.block) (C := C) (ptc := AC.splitCount sp A Φ (m + 1) false C) (cross := l.cross)
      (dom := crosses sp A Φ (m + 1) (node name X) (false = true) (false = true))
      (paid := Settles slot name (ready r P) v m S X.block) (fresh := fresh X.block)
      ((sideOf .missed (by decide)).trans
        (and_iff_left fun E _ _ h1 => absurd (congrArg Node.status h1) (by simp [status])))
      ((sideOf .paid (by decide)).trans (and_congr_right fun h1 => by
        rw [eB]
        exact ⟨.inl, fun h2 => h2.elim id (only_paid h1)⟩))
      (fun h1 _ => hT _ C hB eB h1)
      (fun h1 => by
        obtain ⟨C', hC', eC', hs⟩ := h.cross_all.1 ((sideOf .paid (by decide)).1 h1).1
        obtain rfl := h.ok.coherent.1 hC'.1 hB (eC'.trans eB.symm)
        rcases hs with hs | ⟨hs, -⟩
        · cases hs
        · obtain ⟨p, h3, h4, -⟩ := hs rfl
          exact ⟨p, h3, h4⟩) (node name X) (AC.views sp A Φ t false)
    rw [← hq, eB] at e
    have sides : ∀ E ∈ g'.children X, E.payload ≠ .open ∧ E.block = X.block ∧
        E ∈ l.cross ∧ C.slot < m + 1 := by
      intro E hE
      have h3 : E ∈ l.cross := hΨ ▸ hE.2.1.1
      have h4 := (is_open (from_open hE.1 hE.2.1.2)).1.symm
      refine ⟨hE.2.1.2, h4, h3, ?_⟩
      rw [← h.slot _ C hB eB, ← h4]
      exact (side_counts hE.2.1.2).1 (hE.2.2 trivial)
    refine ⟨⟨X.block, q⟩, e.symm, g'_def X _ ⟨X, isGreatest_singleton, ?_, ?_⟩ noQ⟩
    · by_cases hq0 : q = .open
      · rw [hq0, ← eX]
      obtain ⟨h3, h4, h5⟩ := h2 hq0
      refine .single ⟨⟨by conv_lhs => rw [eX]
                          exact open_cover hq0, ⟨hΨ ▸ h4, hq0⟩, fun _ => (side_counts hq0).2 (by
        rw [h.slot _ C hB eB]; exact h3)⟩, fun E hE hne => .inl ?_⟩
      obtain ⟨h6, h7, h8, -⟩ := sides E hE
      refine other_side (slot := slot) (rank := name) (n := m + 1) (s := m) hq0 h6 h7 hne
        (h5 E.payload h6 (fun h9 => hne (Place.ext h7 h9)) ?_)
      rwa [← h7]
    · by_cases hq0 : q = .open
      swap
      · exact settled _ hq0
      rw [hq0, ← eX]
      refine Set.eq_empty_iff_forall_notMem.2 fun E hE => ?_
      obtain ⟨h6, h7, h8, h9⟩ := sides E hE
      obtain ⟨h3, h4⟩ := (h1 hq0).resolve_left (by omega)
      rw [show E = ⟨X.block, E.payload⟩ from Place.ext h7 rfl] at h8
      revert h6 h8
      cases E.payload
      exacts [fun h _ => h rfl, fun _ h => h3 h, fun _ h => h4 h]

end Consensus.Layers.Slots.EpbsRules
end
