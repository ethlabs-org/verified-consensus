module
public import ConsensusLeanTest.Layers.Modules.Level.NodesObligations
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksObligations
public import ConsensusLeanTest.Layers.Modules.Feature.ProposalsObligations
public import ConsensusLeanTest.Layers.Modules.Feature.TwoProposalsObligations
public import ConsensusLeanTest.Layers.Modules.Feature.PayloadsObligations
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lattice

public section

/-! # Throwaway proofs of obligations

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
    (hP2 : ∀ j X, P j X → ∀ i < j, ∀ v, ∀ L ∈ r.locks v i, j + 1 ≤ L.last →
      P i L.block ∨ ∃ u R, r.result u i = some R ∧ X ≤ R ∧ g ≤ i) :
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
  · obtain ⟨i, h1, L, hL, rfl, h2⟩ := hM
    obtain ⟨-, R', hR', hMR⟩ := hb r v i L (h.writes v i ▸ hL)
    rcases Nat.lt_trichotomy j i with hji | rfl | hij
    · exact all_result hm h (hs i (by omega) (by omega))
        (ih i (by omega) (fun i' h1 h2 => hs i' h1 (by omega)) j X hX hji) hR' hMR
    · exact results_chain hm h (hs j (by omega) (by omega)) hR hR' hXR hMR
    · rcases hP2 j X hX i hij v L hL (by omega) with h3 | ⟨u', R'', h3, h4, h5⟩
      · exact (all_result hm h (hs j (by omega) (by omega)) (ih j (by omega) (fun i' h1 h2 => hs i' h1 (by omega)) i _ h3 hij) hR hXR).symm
      · exact results_chain hm h (hs i h5 (by omega)) h3 hR' h4 hMR

/-- From `follow` for confirmed blocks and locks to `SafeIn`. -/
theorem safe_of (hm : ∀ s, Measure (D.size s)) {l : Nat} (hb : D.locks.Backed l) (h : r.Follows D) {p : Calm V B}
    (hp : ∀ g s, p r g s → (∀ i, g ≤ i → r.Good D i) ∧ g ≤ s ∧ ∀ s' ≥ s, p r g s')
    (hl : ∀ g s, p r g s → ∀ v i, i < s → ∀ L ∈ r.locks v i, s + 1 ≤ L.last → r.AllVoteFor s L.block)
    (hc : ∀ g s, p r g s → ∀ v C R, r.result v s = some R → C ≤ R → ∀ s' > s, r.AllVoteFor s' C) : r.SafeIn p := by
  have locks : ∀ g s, p r g s → ∀ v X, r.Locked v (s + 1) X → r.AllVoteFor s X := by
    rintro g s hs v X ⟨j, h1, L, hL, rfl, h2⟩
    exact hl g s hs v j (by omega) L hL h2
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
    (fun j X hX i hi v L hL _ => Or.inl ⟨v, (hb r v i L (h.writes v i ▸ hL)).2⟩)
  refine Run.safe_of hm hb h (fun g s ⟨h1, h2⟩ => ⟨fun i _ => h2 i, by omega, fun _ _ => ⟨h1, h2⟩⟩) ?_ ?_
  · rintro g s ⟨rfl, hs⟩ v i hi L hL -
    exact F s (fun i _ _ => hs i) i _ ⟨v, (hb r v i L (h.writes v i ▸ hL)).2⟩ hi
  · rintro g s ⟨rfl, hs⟩ v C R hR hC s' hss
    exact F s' (fun i _ _ => hs i) s C ⟨v, R, hR, hC⟩ hss

theorem o_again : Chain.SafeAgain := by
  intro V B _ _ _ D k l hl hlk hm hb hr r h
  have back := fun v i L (hL : L ∈ r.locks v i) => hb r v i L (h.writes v i ▸ hL)
  have root := fun v i L (hL : L ∈ r.locks v i) => hr r v i L (h.writes v i ▸ hL)
  -- locks written with all results good
  have F := fun g => Run.follow hm hb h (g := g) (fun j X => g + k ≤ j + 1 ∧ ∃ u, r.Rests k u j X)
    (fun j X ⟨h1, u, hX⟩ => ⟨by omega, u, hX.2 j (by omega) le_rfl⟩)
    (fun j X ⟨h1, u, hX⟩ i hi v L hL h2 => Or.inr <| by
      have h3 := (back v i L hL).1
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
      rintro j X (⟨h1, u, hX⟩ | ⟨h1, u, hX⟩) i hi v L hL h2
      · have h3 := (back v i L hL).1
        obtain ⟨R, h4, h5⟩ := hX.2 i (by omega) (by omega)
        exact Or.inr ⟨u, R, h4, h5, by omega⟩
      · have h3 := (back v i L hL).1
        exact Or.inl (Or.inl ⟨by omega, v, root v i L hL⟩))
  refine Run.safe_of hm hb h (fun g s ⟨h1, h2⟩ => ⟨h1, by omega, fun _ _ => ⟨h1, by omega⟩⟩) ?_ ?_
  · rintro g s ⟨hs, h1⟩ v i hi L hL h2
    have h3 := (back v i L hL).1
    exact F g s (fun i hi _ => hs i hi) i _ ⟨by omega, v, root v i L hL⟩ hi
  · rintro g s ⟨hs, h1⟩ v C R hR hC s' hss
    exact G g s' (fun i hi _ => hs i hi) s C (Or.inr ⟨by omega, v, R, hR, hC⟩) hss

theorem o_survives : Chain.SurvivesOutage := by
  intro V B _ _ _ D during k l hl hlk hm hS hc r h hd
  obtain ⟨hb, -, hst⟩ := hS
  have back := fun v i L (hL : L ∈ r.locks v i) => hb r v i L (h.writes v i ▸ hL)
  have F := Run.follow hm hb h (g := 0) (fun j X => ∃ u R, r.result u j = some R ∧ X ≤ R)
    (fun j X hX => ⟨Nat.zero_le _, hX⟩) (fun j X hX i hi v L hL _ => Or.inl ⟨v, (back v i L hL).2⟩)
  have early : ∀ m e, r.Outage D k l m e → ∀ s v C, r.Confirms v s C → ∀ i, s < i → i ≤ m + 1 → r.AllVoteFor i C :=
    fun m e O s v C hC i h1 h2 => F i (fun i' _ h3 => O.before i' (by omega)) s C ⟨v, hC.1⟩ h1
  -- all locks are on one chain with C
  have chain : ∀ m e, r.Outage D k l m e → ∀ s C, s + 1 ≤ m → ∀ j, (∀ i, s < i → i ≤ max j (s + 1) → r.AllVoteFor i C) →
      ∀ v, ∀ L ∈ r.locks v j, OneChain C L.block := by
    intro m e O s C hsm j hall v L hL
    have h1 := O.short
    rcases Nat.lt_or_ge s j with hsj | hjs
    · refine hst r h hd s j C (fun i h2 h3 => hall i h2 (by omega)) ?_ v L (h.writes v j ▸ hL)
      rcases Nat.lt_or_ge j m with hjm | hmj
      · exact ⟨j, hsj, le_rfl, by omega, O.before j hjm.le⟩
      · rcases Nat.lt_or_ge j e with hje | hej
        · exact ⟨m, by omega, hmj, by omega, O.before m le_rfl⟩
        · exact ⟨j, hsj, le_rfl, by omega, O.after j hej⟩
    · obtain ⟨w, hw⟩ := (O.before (s + 1) hsm).voter hm
      exact h.tree _ _ _ (hall (s + 1) (by omega) (by omega) w hw)
        (F (s + 1) (fun i _ hi => O.before i (by omega)) j _ ⟨v, (back v j L hL).2⟩ (by omega) w hw)
  have lockedIn : ∀ m e, r.Outage D k l m e → ∀ s C, s + k + 1 ≤ m → (∀ i, s < i → i ≤ m → r.AllVoteFor i C) →
      ∀ w, (∀ i, m ≤ i + k → i ≤ m → w ∈ r.awake i) → ∀ s', m + 2 ≤ s' → s' ≤ e → r.Locked w s' C := by
    intro m e O s C hsm hall w hw s' h1 h2
    obtain ⟨L, hL, rfl, h4⟩ := hc r w m C ⟨by omega, fun i h4 h5 =>
      Run.result_of_all hm h (O.before i h5) (hall i (by omega) h5) (hw i (by omega) h5)⟩
    exact ⟨m, h1, L, h.writes w m ▸ hL, rfl, by have := O.short; omega⟩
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
      rintro X ⟨j, h1, L, hL, rfl, -⟩
      exact chain m e O s C (by omega) j (fun i h3 h4 => ih i (by omega) h3) w L hL
    · exact Run.vote_locks h hw (lockedIn m e O s C hsm (fun i h1 h2 => early m e O s v C hC i h1 (by omega)) w
        (O.stayed (t + 1) (by omega) he w hw) (t + 1) (by omega) he)
  refine ⟨votes, fun m e O s v C hsm hC s' hs' w hw => ?_, fun m e O s v C hsm hC w hw s' h1 h2 C' hC' => ?_⟩
  · have h0 := O.short
    have all := votes m e O s v C hsm hC
    refine ⟨Run.result_of_all hm h (O.after s' hs') (all s' (by omega)) hw, ?_⟩
    rintro X ⟨j, h1, L, hL, rfl, -⟩
    exact chain m e O s C (by omega) j (fun i h3 _ => all i h3) w L hL
  · exact (hC'.2 C (lockedIn m e O s C hsm (fun i h3 _ => votes m e O s v C hsm hC i h3) w hw (s' + 1) (by omega) (by omega))).symm

theorem o_fits : Slow.Fits := by
  intro V B _ _ k hk r v tree hall j L hL i hij M hM h
  obtain ⟨h1, R, h2, h3⟩ := hall i M hM
  obtain ⟨R', h4, h5⟩ := hL.1.2 i (by rcases h with rfl | h <;> omega) hij
  obtain rfl := Option.some.inj (h2.symm.trans h4)
  exact tree _ _ _ h5 h3

theorem o_steady : Slow.Steady := by
  rintro V B _ _ _ k D hm r h - s j C hall ⟨i, h1, h2, h3, h4⟩ v L hL
  obtain ⟨R, h5, h6⟩ := hL.1.2 i h3 h2
  exact Run.all_result hm h h4 (hall i h1 h2) h5 h6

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
