module
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksObligations
public import ConsensusLeanTest.Layers.Modules.Feature.ProposalsObligations
public import ConsensusLeanTest.Layers.Modules.Feature.TwoProposalsObligations
public import ConsensusLeanTest.Layers.Modules.Feature.PayloadsObligations
public import ConsensusLeanTest.Layers.Modules.Feature.GiveUpObligations
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lattice

public section

/-! # Throwaway proofs of obligations: the chain and its features

They show that the obligations hold as stated. Not tidied, and not part of the design. -/

set_option linter.all false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Consensus.Layers.Modules
variable {V B : Type} [PartialOrder B] [OrderBot B] {D : Design V B}

theorem share {size : Set V → Nat} (hs : Measure size) {early early' all : Votes V B} (h : early ⊆ all) (h' : early' ⊆ all) {C E : B}
    (hC : Majority size early all C) (hD : Majority size early' all E) : ∃ X, C ≤ X ∧ E ≤ X := by
  have s1 : support early all C ⊆ heard all := fun _ ⟨⟨X, hX, _⟩, _⟩ => ⟨X, h hX⟩
  have s2 : support early' all E ⊆ heard all := fun _ ⟨⟨X, hX, _⟩, _⟩ => ⟨X, h' hX⟩
  obtain ⟨v, ⟨⟨X, hX, hCX⟩, hv⟩, ⟨Y, hY, hDY⟩, -⟩ :
      (support early all C ∩ support early' all E).Nonempty := by
    by_contra hn
    have h1 := hs.add (support early all C) (support early' all E)
    have h2 := hs.mono _ _ (Set.union_subset s1 s2)
    rw [Set.not_nonempty_iff_eq_empty.1 hn, hs.empty] at h1
    unfold Majority at hC hD
    omega
  exact ⟨X, hCX, hv X Y (h hX) (h' hY) ▸ hDY⟩

theorem lift {size : Set V → Nat} (hs : Measure size) {early early' all all' : Votes V B} (h : early ⊆ early') (h' : all' ⊆ all) {C : B}
    (hC : Majority size early all C) : Majority size early' all' C := by
  have h1 : heard all' ⊆ heard all := fun _ ⟨X, hX⟩ => ⟨X, h' hX⟩
  have h2 : support early all C ⊆ support early' all' C := fun _ ⟨⟨X, hX, hCX⟩, hv⟩ =>
    ⟨⟨X, h hX, hCX⟩, fun Y Z hY hZ => hv Y Z (h' hY) (h' hZ)⟩
  have h3 := hs.mono _ _ h1
  have h4 := hs.mono _ _ h2
  unfold Majority at hC ⊢
  omega

namespace Run
variable {r : Run V B}

theorem view_le {v : V} {s : Nat} (h : r.Follows D) (hv : v ∈ r.awake s) :
    r.view v s ⊆ r.seen v s 5 := Set.union_subset (h.keeps s v hv 3 5 (by omega)) fun _ hx => hx.1

theorem majority_of_all (hm : ∀ s, Measure (D.size s)) (h : r.Follows D) {s : Nat} (hs : r.Good D s) {C : B} (hC : r.AllVoteFor s C)
    {v w : V} (hv : v ∈ r.awake s) {early all : Votes V B} (h2 : r.seen v s 2 ⊆ early)
    {d : Nat} (h6 : all ⊆ r.seen w s d) : Majority (D.size s) early all C := by
  have s1 : r.voters s ⊆ support early all C := fun x hx =>
    ⟨⟨_, h2 (hs.arrive x hx v hv), hC x hx⟩, fun X Y hX hY =>
      ((h.genuine w s d x X (h6 hX)).2 hx).trans ((h.genuine w s d x Y (h6 hY)).2 hx).symm⟩
  have s2 : heard all ⊆ r.voters s ∪ r.others s := fun x ⟨X, hX⟩ => (h.genuine w s d x X (h6 hX)).1
  have h4 := (hm s).mono _ _ s1
  have h5 := (hm s).mono _ _ s2
  have h7 := (hm s).add (r.voters s) (r.others s)
  have h8 := hs.majority
  unfold Majority
  omega

theorem result_of_all (hm : ∀ s, Measure (D.size s)) (h : r.Follows D) {s : Nat} (hs : r.Good D s) {C : B} (hC : r.AllVoteFor s C)
    {v : V} (hv : v ∈ r.awake s) : ∃ R, r.result v s = some R ∧ C ≤ R :=
  (h.results s v hv C).1 (majority_of_all hm h hs hC hv subset_rfl (w := v) subset_rfl)

theorem awake_of_result (h : r.Follows D) {s : Nat} {v : V} {R : B} (hR : r.result v s = some R) :
    v ∈ r.awake s := by
  by_contra hv
  rw [h.asleep s v hv] at hR
  exact Option.some_ne_none R hR.symm

theorem view_majority (hm : ∀ s, Measure (D.size s)) (h : r.Follows D) {s : Nat} (hs : r.Good D s) {v w : V} {R C : B}
    (hR : r.result v s = some R) (hC : C ≤ R) (hw : w ∈ r.awake s) :
    Majority (D.size s) (r.view w s) (r.view w s) C := by
  have hv := awake_of_result h hR
  exact lift (hm s) ((hs.relay v hv w hw 2 le_rfl (by omega)).trans Set.subset_union_left)
    ((view_le h hw).trans (hs.relay w hw v hv 5 (by omega) le_rfl))
    ((h.results s v hv C).2 ⟨R, hR, hC⟩)

theorem results_chain (hm : ∀ s, Measure (D.size s)) (h : r.Follows D) {s : Nat} (hs : r.Good D s) {v w : V} {R R' C E : B}
    (hR : r.result v s = some R) (hR' : r.result w s = some R') (hC : C ≤ R) (hD : E ≤ R') :
    OneChain C E := by
  have hw := awake_of_result h hR'
  obtain ⟨X, h1, h2⟩ := share (hm s) subset_rfl subset_rfl (view_majority hm h hs hR hC hw)
    (view_majority hm h hs hR' hD hw)
  exact h.tree _ _ _ h1 h2

theorem all_result (hm : ∀ s, Measure (D.size s)) (h : r.Follows D) {s : Nat} (hs : r.Good D s) {C E R : B} (hC : r.AllVoteFor s C)
    {v : V} (hR : r.result v s = some R) (hD : E ≤ R) : OneChain C E := by
  obtain ⟨R', hR', hCR⟩ := result_of_all hm h hs hC (awake_of_result h hR)
  obtain rfl := Option.some.inj (hR'.symm.trans hR)
  exact h.tree _ _ _ hCR hD

theorem vote_locks (h : r.Follows D) {s : Nat} {v : V} (hv : v ∈ r.voters (s + 1)) {X : B}
    (hX : r.Locked v (s + 1) X) : X ≤ r.vote (s + 1) v :=
  ((h.heads s v hv).aboveLocks X hX).trans (h.votes s v hv)

theorem vote_majority (h : r.Follows D) {s : Nat} {v : V} (hv : v ∈ r.voters (s + 1)) {C : B}
    (hC : Majority (D.size s) (r.view v s) (r.view v s) C)
    (hX : ∀ X, r.Locked v (s + 1) X → OneChain C X) : C ≤ r.vote (s + 1) v :=
  ((h.heads s v hv).aboveMajorities C hC hX).trans (h.votes s v hv)

theorem Good.voter {s : Nat} (hm : ∀ s, Measure (D.size s)) (h : r.Good D s) : ∃ v, v ∈ r.voters s := by
  by_contra hn
  have : r.voters s = ∅ := by ext v; exact ⟨fun h => hn ⟨v, h⟩, fun h => h.elim⟩
  have h1 := h.majority
  rw [this, (hm s).empty] at h1
  omega

/-- `P j X`: X is something that rests on results of slot j, and of all slots i ≤ j from which an unexpired lock may come. -/
theorem follow (hm : ∀ s, Measure (D.size s)) {l : Nat} (hb : D.locks.Backed l) (h : r.Follows D) {g : Nat}
    -- which (block, slot) pairs we follow
    (P : Nat → B → Prop)
    (hP1 : ∀ j X, P j X → g ≤ j ∧ ∃ u R, r.result u j = some R ∧ X ≤ R)
    -- each competing lock still held after j that was written before it: followed itself, or shares a slot
    (hP2 : ∀ j X, P j X → ∀ i < j, ∀ v s, j + 1 ≤ s → i + 2 ≤ s → v ∈ r.awake (s - 1) → ∀ Y ∈ r.locks v i s,
      P i Y ∨ (∃ u R, r.result u i = some R ∧ X ≤ R ∧ g ≤ i) ∨ OneChain X Y) :
    ∀ s, (∀ i, g ≤ i → i < s → r.Good D i) → ∀ j X, P j X → j < s → r.AllVoteFor s X := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hs j X hX hjs
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  obtain ⟨hgj, u, R, hR, hXR⟩ := hP1 j X hX
  have hgt := hs t (by omega) (by omega)
  intro v hv
  have hvt := h.joined t hv
  refine vote_majority h hv ?_ fun M hM => ?_
  · rcases Nat.lt_or_ge j t with hjt | hjt
    · exact majority_of_all hm h hgt (ih t (by omega) (fun i h1 h2 => hs i h1 (by omega)) j X hX hjt) hvt
        ((h.keeps t v hvt 2 3 (by omega)).trans Set.subset_union_left) (view_le h hvt)
    · obtain rfl : j = t := by omega
      exact view_majority hm h hgt hR hXR hvt
  · obtain ⟨i, h1, hL⟩ := hM
    obtain ⟨-, R', hR', hMR⟩ := hb r v i _ M (h.writes v i ▸ hL)
    rcases Nat.lt_trichotomy j i with hji | rfl | hij
    · exact all_result hm h (hs i (by omega) (by omega))
        (ih i (by omega) (fun i' h1 h2 => hs i' h1 (by omega)) j X hX hji) hR' hMR
    · exact results_chain hm h (hs j (by omega) (by omega)) hR hR' hXR hMR
    · rcases hP2 j X hX i hij v (t+1) (by omega) h1 hvt M hL with h3 | ⟨u', R'', h3, h4, h5⟩ | h3
      · exact (all_result hm h (hs j (by omega) (by omega)) (ih j (by omega) (fun i' h1 h2 => hs i' h1 (by omega)) i _ h3 hij) hR hXR).symm
      · exact results_chain hm h (hs i h5 (by omega)) h3 hR' h4 hMR
      · exact h3

/-- From `follow` for confirmed blocks and locks to `SafeIn`. -/
theorem safe_of (hm : ∀ s, Measure (D.size s)) {l : Nat} (hb : D.locks.Backed l) (h : r.Follows D) {p : Calm V B}
    (hp : ∀ g s, p r g s → (∀ i, g ≤ i → r.Good D i) ∧ g ≤ s ∧ ∀ s' ≥ s, p r g s')
    (hl : ∀ g s, p r g s → ∀ v i, i < s → ∀ X ∈ r.locks v i (s + 1), r.AllVoteFor s X)
    (hc : ∀ g s, p r g s → ∀ v C R, r.result v s = some R → C ≤ R → ∀ s' > s, r.AllVoteFor s' C) : r.SafeIn p := by
  have locks : ∀ g s, p r g s → ∀ v X, r.Locked v (s + 1) X → r.AllVoteFor s X := by
    rintro g s hs v X ⟨j, h1, hL⟩
    exact hl g s hs v j (by omega) X hL
  have key : ∀ g s s', p r g s → p r g s' → s ≤ s' → ∀ v w C C' R R', r.result v s = some R → C ≤ R → r.result w s' = some R' → C' ≤ R' → OneChain C C' := by
    intro g s s' hs hs' hle v w C C' R R' hR hC hR' hC'
    rcases hle.lt_or_eq with hlt | rfl
    · exact all_result hm h ((hp g s' hs').1 s' (hp g s' hs').2.1) (hc g s hs v C R hR hC s' hlt) hR' hC'
    · exact results_chain hm h ((hp g s hs).1 s (hp g s hs).2.1) hR hR' hC hC'
  refine ⟨locks, ?_, ?_⟩
  · rintro g s hs v C ⟨⟨R, hR, hC⟩, -⟩ s' hss
    have all := hc g s hs v C R hR hC s' hss
    obtain ⟨hgood, hgs, hup⟩ := hp g s hs
    refine ⟨all, fun w hw => ⟨result_of_all hm h (hgood s' (by omega)) all hw, fun X hX => ?_⟩⟩
    obtain ⟨x, hx⟩ := (hgood s' (by omega)).voter hm
    exact h.tree _ _ _ (all x hx) (locks g s' (hup s' (by omega)) w X hX x hx)
  · rintro g s s' hs hs' v w C C' ⟨⟨R, hR, hC⟩, -⟩ ⟨⟨R', hR', hC'⟩, -⟩
    rcases le_total s s' with hle | hle
    · exact key g s s' hs hs' hle v w C C' R R' hR hC hR' hC'
    · exact (key g s' s hs' hs hle w v C' C R' R hR' hC' hR hC).symm

end Run

theorem o_start : Chain.SafeFromStart := by
  intro V B _ _ _ D l hm hb r h
  have F := Run.follow hm hb h (g := 0) (fun j X => ∃ u R, r.result u j = some R ∧ X ≤ R)
    (fun j X hX => ⟨Nat.zero_le _, hX⟩)
    (fun j X hX i hi v s _ _ _ Y hL => Or.inl ⟨v, (hb r v i s Y (h.writes v i ▸ hL)).2⟩)
  refine Run.safe_of hm hb h (fun g s ⟨h1, h2⟩ => ⟨fun i _ => h2 i, by omega, fun _ _ => ⟨h1, h2⟩⟩) ?_ ?_
  · rintro g s ⟨rfl, hs⟩ v i hi X hL
    exact F s (fun i _ _ => hs i) i _ ⟨v, (hb r v i _ X (h.writes v i ▸ hL)).2⟩ hi
  · rintro g s ⟨rfl, hs⟩ v C R hR hC s' hss
    exact F s' (fun i _ _ => hs i) s C ⟨v, R, hR, hC⟩ hss

theorem o_again : Chain.SafeAgain := by
  intro V B _ _ _ D k l hl hlk hm hb hr r h
  have back := fun v i s X (hL : X ∈ r.locks v i s) => hb r v i s X (h.writes v i ▸ hL)
  have root := fun v i s X (hL : X ∈ r.locks v i s) => hr r v i s X (h.writes v i ▸ hL)
  -- locks written with all results good
  have F := fun g => Run.follow hm hb h (g := g) (fun j X => g + k ≤ j + 1 ∧ ∃ u, r.Rests k u j X)
    (fun j X ⟨h1, u, hX⟩ => ⟨by omega, u, hX.2 j (by omega) le_rfl⟩)
    (fun j X ⟨h1, u, hX⟩ i hi v s h2 _ _ L hL => Or.inr <| Or.inl <| by
      have h3 := (back v i s L hL).1
      obtain ⟨R, h4, h5⟩ := hX.2 i (by omega) (by omega)
      exact ⟨u, R, h4, h5, by omega⟩)
  -- confirmed blocks too
  have G := fun g => Run.follow hm hb h (g := g) (fun j X => (g + k ≤ j + 1 ∧ ∃ u, r.Rests k u j X) ∨
      g + k + l ≤ j + 2 ∧ ∃ u R, r.result u j = some R ∧ X ≤ R)
    (by
      rintro j X (⟨h1, u, hX⟩ | ⟨h1, u, hX⟩)
      · exact ⟨by omega, u, hX.2 j (by omega) le_rfl⟩
      · exact ⟨by omega, u, hX⟩)
    (by
      rintro j X (⟨h1, u, hX⟩ | ⟨h1, u, hX⟩) i hi v s h2 - - L hL
      · have h3 := (back v i s L hL).1
        obtain ⟨R, h4, h5⟩ := hX.2 i (by omega) (by omega)
        exact Or.inr (Or.inl ⟨u, R, h4, h5, by omega⟩)
      · have h3 := (back v i s L hL).1
        exact Or.inl (Or.inl ⟨by omega, v, root v i s L hL⟩))
  refine Run.safe_of hm hb h (fun g s ⟨h1, h2⟩ => ⟨h1, by omega, fun _ _ => ⟨h1, by omega⟩⟩) ?_ ?_
  · rintro g s ⟨hs, h1⟩ v i hi L hL
    have h3 := (back v i _ L hL).1
    exact F g s (fun i hi _ => hs i hi) i _ ⟨by omega, v, root v i _ L hL⟩ hi
  · rintro g s ⟨hs, h1⟩ v C R hR hC s' hss
    exact G g s' (fun i hi _ => hs i hi) s C (Or.inr ⟨by omega, v, R, hR, hC⟩) hss

theorem o_survives : Chain.SurvivesOutage := by
  intro V B _ _ _ D during k l hl hlk hm hS hc r h hd
  obtain ⟨hb, -, -, hst⟩ := hS
  have back := fun v i s X (hL : X ∈ r.locks v i s) => hb r v i s X (h.writes v i ▸ hL)
  have F := Run.follow hm hb h (g := 0) (fun j X => ∃ u R, r.result u j = some R ∧ X ≤ R)
    (fun j X hX => ⟨Nat.zero_le _, hX⟩) (fun j X hX i hi v s _ _ _ Y hL => Or.inl ⟨v, (back v i s Y hL).2⟩)
  have early : ∀ m e, r.Outage D k l m e → ∀ s v C, r.Confirms v s C → ∀ i, s < i → i ≤ m + 1 → r.AllVoteFor i C :=
    fun m e O s v C hC i h1 h2 => F i (fun i' _ h3 => O.before i' (by omega)) s C ⟨v, hC.1⟩ h1
  -- all locks are on one chain with C
  have chain : ∀ m e, r.Outage D k l m e → ∀ s C, s + 1 ≤ m → ∀ j, (∀ i, s < i → i ≤ max j (s + 1) → r.AllVoteFor i C) →
      ∀ v s', ∀ X ∈ r.locks v j s', OneChain C X := by
    intro m e O s C hsm j hall v s' L hL
    have h1 := O.short
    rcases Nat.lt_or_ge s j with hsj | hjs
    · refine hst r h hd s j C (fun i h2 h3 => hall i h2 (by omega)) ?_ v s' L (h.writes v j ▸ hL)
      rcases Nat.lt_or_ge j m with hjm | hmj
      · exact ⟨j, hsj, le_rfl, by omega, O.before j hjm.le⟩
      · rcases Nat.lt_or_ge j e with hje | hej
        · exact ⟨m, by omega, hmj, by omega, O.before m le_rfl⟩
        · exact ⟨j, hsj, le_rfl, by omega, O.after j hej⟩
    · obtain ⟨w, hw⟩ := (O.before (s + 1) hsm).voter hm
      exact h.tree _ _ _ (hall (s + 1) (by omega) (by omega) w hw)
        (F (s + 1) (fun i _ hi => O.before i (by omega)) j _ ⟨v, (back v j s' L hL).2⟩ (by omega) w hw)
  have lockedIn : ∀ m e, r.Outage D k l m e → ∀ s C, s + k + 1 ≤ m → (s0 : Nat) → (∀ i, s < i → i < s0 → r.AllVoteFor i C) → m < s0 →
      ∀ w, (∀ i, m ≤ i + k → i ≤ m → w ∈ r.awake i) → m + 2 ≤ s0 → s0 ≤ e → r.Locked w s0 C := by
    intro m e O s C hsm s0 hall _ w hw h1 h2
    have h0 := O.short
    exact ⟨m, h1, h.writes w m ▸ hc r h hd w m s0 C ⟨by omega, fun i h4 h5 =>
      Run.result_of_all hm h (O.before i h5) (hall i (by omega) (by omega)) (hw i (by omega) h5)⟩ h1 (by omega)
      fun t h1 h2 => hall t (by omega) h2⟩
  have votes : ∀ m e, r.Outage D k l m e → ∀ s v C, s + k + 1 ≤ m → r.Confirms v s C → ∀ s' > s, r.AllVoteFor s' C := by
    intro m e O s v C hsm hC s' hs'
    have h0 := O.short
    induction s' using Nat.strong_induction_on with
    | _ s' ih =>
    rcases Nat.lt_or_ge (m + 1) s' with hm1 | hm1
    swap
    · exact early m e O s v C hC s' hs' hm1
    obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
    intro w hw
    rcases Nat.lt_or_ge e (t + 1) with he | he
    · have hwt := h.joined t hw
      refine Run.vote_majority h hw (Run.majority_of_all hm h (O.after t (by omega)) (ih t (by omega) (by omega))
        hwt ((h.keeps t w hwt 2 3 (by omega)).trans Set.subset_union_left) (Run.view_le h hwt)) ?_
      rintro X ⟨j, h1, hL⟩
      exact chain m e O s C (by omega) j (fun i h3 h4 => ih i (by omega) h3) w _ X hL
    · exact Run.vote_locks h hw (lockedIn m e O s C hsm (t + 1) (fun i h1 h2 => ih i h2 h1) (by omega) w
        (O.stayed (t + 1) (by omega) he w hw) (by omega) he)
  refine ⟨votes, fun m e O s v C hsm hC s' hs' w hw => ?_, fun m e O s v C hsm hC w hw s' h1 h2 C' hC' => ?_⟩
  · have h0 := O.short
    have all := votes m e O s v C hsm hC
    refine ⟨Run.result_of_all hm h (O.after s' hs') (all s' (by omega)) hw, ?_⟩
    rintro X ⟨j, h1, hL⟩
    exact chain m e O s C (by omega) j (fun i h3 _ => all i h3) w _ X hL
  · exact (hC'.2 C (lockedIn m e O s C hsm (s' + 1) (fun i h3 _ => votes m e O s v C hsm hC i h3) (by omega) w hw (by omega) (by omega))).symm

theorem o_fits : Slow.Fits := by
  intro V B _ _ k hk r v tree hall _ j s hs X hX i hij Y hY
  obtain ⟨h1, R, h2, h3⟩ := hall i s Y hY
  obtain ⟨R', h4, h5⟩ := hX.1.2 i (by omega) hij
  obtain rfl := Option.some.inj (h2.symm.trans h4)
  exact tree _ _ _ h5 h3

theorem o_steady : Slow.Steady := by
  rintro V B _ _ _ k D hm r h - s j C hall ⟨i, h1, h2, h3, h4⟩ v s' X hX
  obtain ⟨R, h5, h6⟩ := hX.1.2 i h3 h2
  exact Run.all_result hm h h4 (hall i h1 h2) h5 h6

/-- A block with half of the committee behind it in a good slot makes every awake node give up what conflicts. -/
theorem kicks {size : Nat → Set V → Nat} {committee : Nat → Set V} (hm : ∀ s, Measure (size s)) {D : Design V B} {r : Run V B}
    (h : r.Follows D) {j : Nat} (hj : r.Good D j) {u v : V} (hu : u ∈ r.awake j) (hv : v ∈ r.awake j) {X Y : B}
    (hX : size j (committee j) ≤ 2 * size j (support (r.seen u j 2) (r.seen u j 6) X))
    (hY : ¬ Opposed size committee r v j Y) : OneChain X Y := by
  by_contra hn
  refine hY (hX.trans (Nat.mul_le_mul_left 2 ((hm j).mono _ _ ?_)))
  rintro x ⟨⟨Z, hZ, hXZ⟩, -⟩
  refine Or.inl ⟨Z, Or.inl (hj.relay u hu v hv 2 le_rfl (by omega) hZ), fun hc => hn ?_⟩
  exact hc.elim (fun h1 => h.tree _ _ _ hXZ h1) fun h1 => Or.inl (hXZ.trans h1)

theorem o_recovers : GiveUp.Recovers := by
  intro V B _ _ _ size committee ρ k hk hm hb hstrong D r h
  have hbD : D.locks.Backed k := fun r v j s _ ⟨⟨Y, hY, hXY⟩, _⟩ => let ⟨h1, R, h2, h3⟩ := hb r v j s Y hY; ⟨h1, R, h2, hXY.trans h3⟩
  have get := fun v i s X (hL : X ∈ r.locks v i s) => (h.writes v i ▸ hL : X ∈ D.locks r v i s)
  have back := fun v i s X hL => hbD r v i s X (get v i s X hL)
  have strong : ∀ v i s X, X ∈ r.locks v i s → r.Rests k v i X ∨ HalfSupports size committee r v i X := by
    intro v i s X hL
    obtain ⟨⟨Y, hY, hXY⟩, -⟩ := get v i s X hL
    refine (hstrong r v i s Y hY).imp (fun h => ⟨h.1, fun i h1 h2 => let ⟨R, h3, h4⟩ := h.2 i h1 h2; ⟨R, h3, hXY.trans h4⟩⟩) fun ⟨⟨R, h3, h4⟩, h5⟩ => ⟨⟨R, h3, hXY.trans h4⟩, h5.trans (Nat.mul_le_mul_left 2 ((hm i).mono _ _ ?_))⟩
    exact fun x ⟨⟨Z, hZ, h6⟩, h7⟩ => ⟨⟨Z, hZ, hXY.trans h6⟩, h7⟩
  -- nobody wakes up
  have was : ∀ g, (∀ i, g ≤ i → r.Good D i ∧ r.awake (i + 1) ⊆ r.awake i) → ∀ i j, g ≤ i → i ≤ j → r.awake j ⊆ r.awake i := by
    intro g hg i j hi hij
    induction j, hij using Nat.le_induction with
    | base => exact subset_rfl
    | succ n hn ih => exact ((hg n (by omega)).2).trans ih
  have half : ∀ g, (∀ i, g ≤ i → r.Good D i ∧ r.awake (i + 1) ⊆ r.awake i) → ∀ j X u, g ≤ j → HalfSupports size committee r u j X →
      ∀ i < j, ∀ v s, j + 1 ≤ s → i + 2 ≤ s → v ∈ r.awake (s - 1) → ∀ Y ∈ r.locks v i s, OneChain X Y := by
    intro g hg j X u hj hX i hij v s h1 h2 hv Y hY
    obtain ⟨⟨R, hR, -⟩, hX⟩ := hX
    have hvj := was g hg j (s - 1) hj (by omega) hv
    exact kicks hm h (hg j hj).1 (Run.awake_of_result h hR) hvj hX ((get v i s Y hY).2 j hij (by omega) hvj)
  -- followed: strong locks at once if half supported, or with k good results
  have F := fun g (hg : ∀ i, g ≤ i → r.Good D i ∧ r.awake (i + 1) ⊆ r.awake i) => Run.follow hm hbD h (g := g)
    (fun j X => g ≤ j ∧ ∃ u, HalfSupports size committee r u j X ∨ g + k ≤ j + 1 ∧ r.Rests k u j X)
    (by
      rintro j X ⟨h1, u, ⟨h2, -⟩ | ⟨h2, h3⟩⟩
      · exact ⟨h1, u, h2⟩
      · exact ⟨h1, u, h3.2 j (by omega) le_rfl⟩)
    (by
      rintro j X ⟨h1, u, h2 | ⟨h2, h3⟩⟩ i hi v s h4 h5 h6 Y hY
      · exact Or.inr (Or.inr (half g hg j X u h1 h2 i hi v s h4 h5 h6 Y hY))
      · have h7 := (back v i s Y hY).1
        obtain ⟨R, h8, h9⟩ := h3.2 i (by omega) (by omega)
        exact Or.inr (Or.inl ⟨u, R, h8, h9, by omega⟩))
  have G := fun g (hg : ∀ i, g ≤ i → r.Good D i ∧ r.awake (i + 1) ⊆ r.awake i) => Run.follow hm hbD h (g := g)
    (fun j X => (g ≤ j ∧ ∃ u, HalfSupports size committee r u j X ∨ g + k ≤ j + 1 ∧ r.Rests k u j X) ∨
      g + 2 * k ≤ j + 2 ∧ ∃ u R, r.result u j = some R ∧ X ≤ R)
    (by
      rintro j X (⟨h1, u, ⟨h2, -⟩ | ⟨h2, h3⟩⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, u, h2⟩
      · exact ⟨h1, u, h3.2 j (by omega) le_rfl⟩
      · exact ⟨by omega, h2⟩)
    (by
      rintro j X (⟨h1, u, h2 | ⟨h2, h3⟩⟩ | ⟨h1, h2⟩) i hi v s h4 h5 h6 Y hY
      · exact Or.inr (Or.inr (half g hg j X u h1 h2 i hi v s h4 h5 h6 Y hY))
      · have h7 := (back v i s Y hY).1
        obtain ⟨R, h8, h9⟩ := h3.2 i (by omega) (by omega)
        exact Or.inr (Or.inl ⟨u, R, h8, h9, by omega⟩)
      · have h7 := (back v i s Y hY).1
        exact Or.inl (Or.inl ⟨by omega, v, (strong v i s Y hY).symm.imp id fun h => ⟨by omega, h⟩⟩))
  refine Run.safe_of hm hbD h ?_ ?_ ?_
  · rintro g s ⟨hg, hs⟩
    exact ⟨fun i hi => (hg i hi).1, by omega, fun s' hs' => ⟨hg, by omega⟩⟩
  · rintro g s ⟨hg, hs⟩ v i hi X hX
    have h1 := (back v i _ X hX).1
    exact F g hg s (fun i hi _ => (hg i hi).1) i X ⟨by omega, v, (strong v i _ X hX).symm.imp id fun h => ⟨by omega, h⟩⟩ hi
  · rintro g s ⟨hg, hs⟩ v C R hR hC s' hss
    exact G g hg s' (fun i hi _ => (hg i hi).1) s C (Or.inr ⟨by omega, v, R, hR, hC⟩) hss

theorem o_once : GiveUp.SafeAtOnce := by
  intro V B _ _ _ size committee ρ k hm hb D r h g s ⟨hg, hgs, hf⟩ v C ⟨⟨R, hR, hC⟩, _⟩
  have hbD : D.locks.Backed k := fun r v j s _ ⟨⟨Y, hY, hXY⟩, _⟩ => let ⟨h1, R, h2, h3⟩ := hb r v j s Y hY; ⟨h1, R, h2, hXY.trans h3⟩
  have get := fun v i s X (hL : X ∈ r.locks v i s) => (h.writes v i ▸ hL : X ∈ D.locks r v i s)
  have was : ∀ i j, g ≤ i → i ≤ j → r.awake j ⊆ r.awake i := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => exact subset_rfl
    | succ n hn ih => exact ((hg n (by omega)).2).trans ih
  have half : ∀ j, g ≤ j → ∀ u R X, r.result u j = some R → X ≤ R →
      ∀ i < j, ∀ v s, j + 1 ≤ s → v ∈ r.awake (s - 1) → ∀ Y ∈ r.locks v i s, OneChain X Y := by
    intro j hj u R X hR hX i hij v s h1 hv Y hY
    have hu := Run.awake_of_result h hR
    have hvj := was j (s - 1) hj (by omega) hv
    exact kicks hm h (hg j hj).1 hu hvj ((hf j hj u hu).trans (Nat.le_of_lt ((h.results j u hu X).2 ⟨R, hR, hX⟩))) ((get v i s Y hY).2 j hij (by omega) hvj)
  have F := Run.follow hm hbD h (g := g) (fun j X => g ≤ j ∧ ∃ u R, r.result u j = some R ∧ X ≤ R)
    (fun j X hX => hX) (fun j X ⟨h1, u, R, h2, h3⟩ i hi v s h4 h5 h6 Y hY => Or.inr (Or.inr (half j h1 u R X h2 h3 i hi v s h4 h6 Y hY)))
  have all : ∀ s ≥ g, ∀ v C R, r.result v s = some R → C ≤ R → ∀ s' > s, r.AllVoteFor s' C :=
    fun s hs v C R hR hC s' hss => F s' (fun i hi _ => (hg i hi).1) s C ⟨hs, v, R, hR, hC⟩ hss
  have key : ∀ s s', g ≤ s → s ≤ s' → ∀ v w C C' R R', r.result v s = some R → C ≤ R → r.result w s' = some R' → C' ≤ R' → OneChain C C' := by
    intro s s' hs hle v w C C' R R' hR hC hR' hC'
    rcases hle.lt_or_eq with hlt | rfl
    · exact Run.all_result hm h (hg s' (by omega)).1 (all s hs v C R hR hC s' hlt) hR' hC'
    · exact Run.results_chain hm h (hg s hs).1 hR hR' hC hC'
  refine ⟨fun s' hss => ⟨all s hgs v C R hR hC s' hss, fun w hw => ⟨Run.result_of_all hm h (hg s' (by omega)).1 (all s hgs v C R hR hC s' hss) hw, ?_⟩⟩, ?_⟩
  · rintro X ⟨i, h1, hX⟩
    obtain ⟨-, R', hR', hXR⟩ := hbD r w i _ X (get w i _ X hX)
    rcases Nat.lt_or_ge i s with his | hsi
    · exact half s hgs v R C hR hC i his w (s' + 1) (by omega) hw X hX
    · exact key s i hgs hsi v w C X R R' hR hC hR' hXR
  · rintro s' w C' ⟨-, hgs', -⟩ ⟨⟨R', hR', hC'⟩, -⟩
    rcases le_total s s' with hle | hle
    · exact key s s' hgs hle v w C C' R R' hR hC hR' hC'
    · exact (key s' s hgs' hle w v C' C R' R hR' hC' hR hC).symm

theorem o_progress : Proposals.Progress := by
  intro V B _ _ _ D p hm r hsafe hp X v t hdue
  obtain ⟨g, s, u, P, rfl, hps, hl, hrec, hv, rfl⟩ := hdue
  obtain ⟨hgood, hps'⟩ := hp g s hps
  have h := r.follows
  obtain ⟨hu, hD, hH⟩ := r.proposed.proposes s u P hl
  rw [hD] at hH
  have lockMaj : ∀ {w : V} {X : B}, r.chain.Locked w (s + 1) X →
      Majority (D.size s) (r.chain.seen u s 4) (r.chain.seen u s 4) X := fun hX =>
    Run.majority_of_all hm h hgood (hsafe.locks g s hps _ _ hX) hu (h.keeps s u hu 2 4 (by omega)) subset_rfl
  have headMaj : ∀ {w : V} {H : B}, r.chain.Head D w s (r.chain.seen u s 4) H →
      H = ⊥ ∨ Majority (D.size s) (r.chain.seen u s 4) (r.chain.seen u s 4) H := fun hH =>
    hH.isOne.imp_right fun h => h.elim lockMaj id
  have headLe : ∀ {w w' : V} {H H' : B}, r.chain.Head D w s (r.chain.seen u s 4) H →
      r.chain.Head D w' s (r.chain.seen u s 4) H' → H ≤ H' := by
    intro w w' H H' h1 h2
    rcases headMaj h1 with rfl | hmj
    · exact bot_le
    · refine h2.aboveMajorities H hmj fun X hX => ?_
      obtain ⟨Y, h3, h4⟩ := share (hm s) subset_rfl subset_rfl hmj (lockMaj hX)
      exact h.tree _ _ _ h3 h4
  have all : r.chain.AllVoteFor (s + 1) P.block := by
    intro w hw
    have hws := h.joined s hw
    have hview : r.chain.view w s = r.chain.seen u s 4 := by
      have h34 := hgood.relay w hws u hu 3 (by omega) (by omega)
      unfold Run.view
      rw [r.proposed.lists]
      refine (Set.union_subset h34 ?_).antisymm fun x hx =>
        Or.inr ⟨hgood.relay u hu w hws 4 (by omega) (by omega) hx, P, hrec w hws, hD ▸ hx⟩
      rintro x ⟨-, P', hP', hx⟩
      obtain rfl := Option.some.inj ((hrec w hws).symm.trans hP')
      exact hD ▸ hx
    have hw' := h.heads s w hw
    rw [hview] at hw'
    have hHP := (headLe hH hw').antisymm (headLe hw' hH)
    rcases r.proposed.votes s w hw with ⟨P', hP', -, he⟩ | ⟨hne, -⟩
    · obtain rfl := Option.some.inj ((hrec w hws).symm.trans hP')
      exact he.ge
    · exact absurd hHP (hne P (hrec w hws))
  have hgood' := (hp g (s + 1) hps').1
  refine ⟨Run.result_of_all hm h hgood' all hv, fun X hX => ?_⟩
  obtain ⟨w, hw⟩ := hgood'.voter hm
  exact h.tree _ _ _ (all w hw) (hsafe.locks g (s + 1) hps' _ _ hX w hw)

theorem o_two : TwoProposals.Progress := by
  intro V B _ _ _ D p hm r hsafe hp X v t hdue
  obtain ⟨g, s, u, P, rfl, hps, hl, hrec, hv, rfl⟩ := hdue
  obtain ⟨hgood, hps'⟩ := hp g s hps
  have h := r.follows
  obtain ⟨hu, hD, hH⟩ := r.proposed.proposes s u P (by rw [hl]; rfl)
  rw [hD] at hH
  have lockMaj : ∀ {w : V} {X : B}, r.chain.Locked w (s + 1) X →
      Majority (D.size s) (r.chain.seen u s 4) (r.chain.seen u s 4) X := fun hX =>
    Run.majority_of_all hm h hgood (hsafe.locks g s hps _ _ hX) hu (h.keeps s u hu 2 4 (by omega)) subset_rfl
  have headMaj : ∀ {w : V} {H : B}, r.chain.Head D w s (r.chain.seen u s 4) H →
      H = ⊥ ∨ Majority (D.size s) (r.chain.seen u s 4) (r.chain.seen u s 4) H := fun hH =>
    hH.isOne.imp_right fun h => h.elim lockMaj id
  have headLe : ∀ {w w' : V} {H H' : B}, r.chain.Head D w s (r.chain.seen u s 4) H →
      r.chain.Head D w' s (r.chain.seen u s 4) H' → H ≤ H' := by
    intro w w' H H' h1 h2
    rcases headMaj h1 with rfl | hmj
    · exact bot_le
    · refine h2.aboveMajorities H hmj fun X hX => ?_
      obtain ⟨Y, h3, h4⟩ := share (hm s) subset_rfl subset_rfl hmj (lockMaj hX)
      exact h.tree _ _ _ h3 h4
  have all : r.chain.AllVoteFor (s + 1) P.block := by
    intro w hw
    have hws := h.joined s hw
    have hview : r.chain.view w s = r.chain.seen u s 4 := by
      have h34 := hgood.relay w hws u hu 3 (by omega) (by omega)
      unfold Run.view
      rw [r.proposed.lists]
      refine (Set.union_subset h34 ?_).antisymm fun x hx =>
        Or.inr ⟨hgood.relay u hu w hws 4 (by omega) (by omega) hx, P, hrec w hws, hD ▸ hx⟩
      rintro x ⟨-, P', hP', hx⟩
      obtain rfl := Set.singleton_injective ((hrec w hws).symm.trans hP')
      exact hD ▸ hx
    have hw' := h.heads s w hw
    rw [hview] at hw'
    have hHP := (headLe hH hw').antisymm (headLe hw' hH)
    rcases r.proposed.votes s w hw with ⟨P', hP', -, he⟩ | ⟨hne, -⟩
    · rw [hrec w hws] at hP'
      obtain rfl := hP'
      exact he.ge
    · exact absurd hHP (hne P (by rw [hrec w hws]; rfl))
  have hgood' := (hp g (s + 1) hps').1
  refine ⟨Run.result_of_all hm h hgood' all hv, fun X hX => ?_⟩
  obtain ⟨w, hw⟩ := hgood'.voter hm
  exact h.tree _ _ _ (all w hw) (hsafe.locks g (s + 1) hps' _ _ hX w hw)

theorem o_pay : Payloads.Progress := by
  intro V B _ _ _ D p hm r hsafe hp X v t hdue
  obtain ⟨g, s, u, P, rfl, hps, hl, hrec, hv, rfl⟩ := hdue
  obtain ⟨hgood, hps'⟩ := hp g s hps
  have h := r.follows
  obtain ⟨hu, hD, hH, hR⟩ := r.proposed.proposes s u P hl
  rw [hD] at hH
  have lockMaj : ∀ {w : V} {X : B}, r.chain.Locked w (s + 1) X →
      Majority (D.size s) (r.chain.seen u s 4) (r.chain.seen u s 4) X := fun hX =>
    Run.majority_of_all hm h hgood (hsafe.locks g s hps _ _ hX) hu (h.keeps s u hu 2 4 (by omega)) subset_rfl
  have headMaj : ∀ {w : V} {H : B}, r.chain.Head D w s (r.chain.seen u s 4) H →
      H = ⊥ ∨ Majority (D.size s) (r.chain.seen u s 4) (r.chain.seen u s 4) H := fun hH =>
    hH.isOne.imp_right fun h => h.elim lockMaj id
  have headLe : ∀ {w w' : V} {H H' : B}, r.chain.Head D w s (r.chain.seen u s 4) H →
      r.chain.Head D w' s (r.chain.seen u s 4) H' → H ≤ H' := by
    intro w w' H H' h1 h2
    rcases headMaj h1 with rfl | hmj
    · exact bot_le
    · refine h2.aboveMajorities H hmj fun X hX => ?_
      obtain ⟨Y, h3, h4⟩ := share (hm s) subset_rfl subset_rfl hmj (lockMaj hX)
      exact h.tree _ _ _ h3 h4
  have all : r.chain.AllVoteFor (s + 1) P.block := by
    intro w hw
    have hws := h.joined s hw
    have hview : r.chain.view w s = r.chain.seen u s 4 := by
      have h34 := hgood.relay w hws u hu 3 (by omega) (by omega)
      unfold Run.view
      rw [r.proposed.lists]
      refine (Set.union_subset h34 ?_).antisymm fun x hx =>
        Or.inr ⟨hgood.relay u hu w hws 4 (by omega) (by omega) hx, P, (hrec w hws).1, hD ▸ hx⟩
      rintro x ⟨-, P', hP', hx⟩
      obtain rfl := Option.some.inj ((hrec w hws).1.symm.trans hP')
      exact hD ▸ hx
    have hw' := h.heads s w hw
    rw [hview] at hw'
    have hHP := (headLe hH hw').antisymm (headLe hw' hH)
    rcases r.proposed.votes s w hw with ⟨P', hP', -, -, he⟩ | ⟨hne, -⟩
    · obtain rfl := Option.some.inj ((hrec w hws).1.symm.trans hP')
      exact he.ge
    · refine absurd ?_ (hne P (hrec w hws).1 hHP)
      have e := (r.proposed.onParent _ _ _ (hrec w hws).1).1
      unfold Payloads.Right at hR ⊢
      rw [← e] at hR ⊢
      exact hR.trans (hrec w hws).2.symm
  have hgood' := (hp g (s + 1) hps').1
  refine ⟨Run.result_of_all hm h hgood' all hv, fun X hX => ?_⟩
  obtain ⟨w, hw⟩ := hgood'.voter hm
  exact h.tree _ _ _ (all w hw) (hsafe.locks g (s + 1) hps' _ _ hX w hw)

end Consensus.Layers.Modules
