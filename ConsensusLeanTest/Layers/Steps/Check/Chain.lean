module
public import ConsensusLeanTest.Layers.Steps.Paper.Glue
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lattice

public section

/-! # A check that the contracts are the right ones

Not part of the design and not measured. It proves the obligations of the chain and of the paper
level, to be sure that they are true and that the contracts say enough. The arguments are those of
`Refinement/PaperProof`, with the contracts in place of slow locks and numbers. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Steps.Chain
variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run V B} {k life : Nat}
open Run
theorem size_union_le {size : Nat → Set V → Nat} (h : Counts size) (s A A') : size s (A ∪ A') ≤ size s A + size s A' := by
  have := h.union s A A'; omega
theorem view_le (h : r.Follows P) {v s} (hv : v ∈ r.awake s) : r.view P.ballot v s ⊆ r.seen v s 5 :=
  Set.union_subset (h.keeps s v hv 3 5 (by omega)) fun _ hx => hx.1
theorem countingWorks : CountingWorks := by
  intro V B _ _ _ P r hc h
  have all : ∀ s C, r.Good P.size s → (r.outcome P).AllVoteFor s C → ∀ v ∈ r.awake s, ∀ w d (E S : Votes V B),
    r.seen v s 2 ⊆ E → S ⊆ r.seen w s d → Majority P.size s E S C := by
    intro s C hs hC v hv w d E S h2 h6
    have s1 : r.voters s ⊆ support E S C := fun x hx =>
      ⟨⟨_, h2 (hs.arrive x hx v hv), hC x hx⟩, fun X Y hX hY =>
        ((h.genuine w s d x X (h6 hX)).2 hx).trans ((h.genuine w s d x Y (h6 hY)).2 hx).symm⟩
    have s2 : heard S ⊆ r.voters s ∪ r.others s := fun x ⟨X, hX⟩ => (h.genuine w s d x X (h6 hX)).1
    have h4 := hc.mono s _ _ s1
    have h5 := hc.mono s _ _ s2
    have h7 := size_union_le hc s (r.voters s) (r.others s)
    have h8 := hs.majority
    unfold Majority; omega
  have lift : ∀ s (E E' S S' : Votes V B) C, E ⊆ E' → S' ⊆ S → Majority P.size s E S C → Majority P.size s E' S' C := by
    intro s E E' S S' C he hs hC
    have h1 : heard S' ⊆ heard S := fun _ ⟨X, hX⟩ => ⟨X, hs hX⟩
    have h2 : support E S C ⊆ support E' S' C := fun _ ⟨⟨X, hX, hCX⟩, hv⟩ =>
      ⟨⟨X, he hX, hCX⟩, fun Y Z hY hZ => hv Y Z (hs hY) (hs hZ)⟩
    have h3 := hc.mono s _ _ h1
    have h4 := hc.mono s _ _ h2
    unfold Majority at hC ⊢; omega
  refine ⟨fun s hs => ?_, fun s S C D hC hD => ?_, all, fun s C hs v hv hC w hw => ?_⟩
  · by_contra hn
    have h := hs.majority
    rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at h
    omega
  · have s1 : support S S C ⊆ heard S := fun _ ⟨⟨X, hX, _⟩, _⟩ => ⟨X, hX⟩
    have s2 : support S S D ⊆ heard S := fun _ ⟨⟨X, hX, _⟩, _⟩ => ⟨X, hX⟩
    obtain ⟨v, ⟨⟨X, hX, hCX⟩, hv⟩, ⟨Y, hY, hDY⟩, -⟩ : (support S S C ∩ support S S D).Nonempty := by
      by_contra hn
      have h1 := hc.union s (support S S C) (support S S D)
      have h2 := hc.mono s _ _ (Set.union_subset s1 s2)
      rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at h1
      unfold Majority at hC hD; omega
    exact h.tree _ _ X hCX (hv X Y hX hY ▸ hDY)
  · exact lift s _ _ _ _ C ((hs.relay v hv w hw 2 le_rfl (by omega)).trans Set.subset_union_left)
      ((view_le h hw).trans (hs.relay w hw v hv 5 (by omega) le_rfl)) hC

theorem majorityChooses : MajorityChooses := by
  intro V B _ _ size locks b r c
  refine ⟨⟨fun s v hv C hC => Or.inl hC, fun s v hv C hC _ => hC, fun v s L S H hH => hH.aboveLocks,
    fun s v hv H hH C _ hC hX => hH.aboveMajorities C hC hX⟩, fun s v hv C hC => hC, ?_⟩
  intro s hs p hp w hw L L' hL hL' H hH H' hH'
  have maj : ∀ {X}, (r.outcome (simple size locks b)).AllVoteFor s X → Majority size s (r.seen p s 4) (r.seen p s 4) X := fun hX =>
    c.all s _ hs hX p hp p 4 _ _ (hs.relay p hp p hp 2 le_rfl (by omega) |>.trans (hs.relay p hp p hp 3 (by omega) (by omega))) le_rfl
  have le : ∀ {L L' H H'}, (∀ X ∈ L, (r.outcome (simple size locks b)).AllVoteFor s X) → (∀ X ∈ L', (r.outcome (simple size locks b)).AllVoteFor s X) →
      IsHead size L s (r.seen p s 4) H → IsHead size L' s (r.seen p s 4) H' → H ≤ H' := by
    intro L L' H H' h1 h2 h3 h4
    have : H = ⊥ ∨ Majority size s (r.seen p s 4) (r.seen p s 4) H := h3.isOne.imp_right fun h => h.elim (fun h => maj (h1 H h)) id
    rcases this with rfl | hm
    · exact bot_le
    · exact h4.aboveMajorities H hm fun X hX => c.one s _ _ _ hm (maj (h2 X hX))
  exact (le hL hL' hH hH').antisymm (le hL' hL hH' hH)

theorem awake_of (h : r.Follows P) {s v R} (hR : r.result v s = some R) : v ∈ r.awake s := by
  by_contra hv; rw [h.asleep s v hv] at hR; exact Option.some_ne_none R hR.symm
/-- What all voters voted for is on one chain. -/
theorem both (h : r.Follows P) (c : r.Counted P) {s} (hs : r.Good P.size s) {C D} (hC : (r.outcome P).AllVoteFor s C)
    (hD : (r.outcome P).AllVoteFor s D) : OneChain C D :=
  let ⟨x, hx⟩ := c.someone s hs
  h.tree _ _ _ (hC x hx) (hD x hx)
theorem chain_down (h : r.Follows P) {C D D' : B} (hD : D' ≤ D) (hC : OneChain C D) : OneChain C D' :=
  hC.elim (fun h1 => h.tree _ _ _ h1 hD) fun h1 => Or.inr (hD.trans h1)
/-- A block in a result has a majority, or is part of a lock. -/
theorem in_result (h : r.Follows P) (u : r.Chooses P) {s v R C} (hR : r.result v s = some R) (hC : C ≤ R) :
    Majority P.size s (r.seen v s 2) (r.seen v s 6) C ∨ ∃ X ∈ r.locks P v (s+1), C ≤ X :=
  have hv := awake_of h hR
  u.found s v hv C ((h.results s v hv C).2 ⟨R, hR, hC⟩)
theorem all_result (h : r.Follows P) (c : r.Counted P) (u : r.Chooses P) {s} (hs : r.Good P.size s) {C D R} (hC : (r.outcome P).AllVoteFor s C)
    {v} (hR : r.result v s = some R) (hD : D ≤ R) (hL : ∀ X ∈ r.locks P v (s+1), OneChain C X) : OneChain C D := by
  have hv := awake_of h hR
  rcases in_result h u hR hD with hm | ⟨X, hX, hDX⟩
  · exact c.one s _ _ _ (c.passed s C hs v hv (c.all s C hs hC v hv v 6 _ _ le_rfl le_rfl) v hv) (c.passed s D hs v hv hm v hv)
  · exact chain_down h hDX (hL X hX)
/-- What a node found has a majority for all in the next slot, if its locks are followed. -/
theorem found_view (h : r.Follows P) (c : r.Counted P) (u : r.Chooses P) {s} (hs : r.Good P.size s) {v R C}
    (hR : r.result v s = some R) (hC : C ≤ R) (hL : ∀ X ∈ r.locks P v (s+1), (r.outcome P).AllVoteFor s X) {w} (hw : w ∈ r.awake s) :
    Majority P.size s (r.view P.ballot w s) (r.view P.ballot w s) C := by
  have hv := awake_of h hR
  refine c.passed s C hs v hv ?_ w hw
  rcases in_result h u hR hC with hm | ⟨X, hX, hCX⟩
  · exact hm
  · exact c.all s C hs (fun x hx => hCX.trans (hL X hX x hx)) v hv v 6 _ _ le_rfl le_rfl
/-- A node that votes has the head that its own notes give. -/
theorem notesFor_view {v s} (hv : v ∈ r.awake s) : r.notesFor P.ballot v s (r.view P.ballot v s) = r.notes P.ballot v := by
  funext i
  unfold Run.notesFor
  split
  · rename_i h; subst h
    simp [Run.notes, hv]
  · rfl
theorem voter_head (h : r.Follows P) {s v} (hv : v ∈ r.voters (s+1)) :
    ∃ H ∈ P.heads v s (r.locks P v (s+1)) (r.view P.ballot v s), P.ballot.picks (s+1) v (r.received (s+1) v) H (r.vote (s+1) v) := by
  obtain ⟨H, hH, hp⟩ := h.votes s v hv
  rw [notesFor_view (h.joined s hv)] at hH
  exact ⟨H, hH, hp⟩
theorem vote_majority (h : r.Follows P) (u : r.Chooses P) (hb : Balloting P.ballot) {s v} (hv : v ∈ r.voters (s+1)) {C}
    (hE : r.Established P s C) (hC : Majority P.size s (r.view P.ballot v s) (r.view P.ballot v s) C) (hX : ∀ X ∈ r.locks P v (s+1), OneChain C X) :
    C ≤ r.vote (s+1) v := by
  obtain ⟨H, hH, hp⟩ := voter_head h hv
  exact (u.aboveMajorities s v (h.joined s hv) H hH C hE hC hX).trans (hb.up _ _ _ _ _ (h.onParent _ _) hp)
theorem vote_locks (h : r.Follows P) (u : r.Chooses P) (hb : Balloting P.ballot) {s v} (hv : v ∈ r.voters (s+1)) {X}
    (hX : X ∈ r.locks P v (s+1)) : X ≤ r.vote (s+1) v := by
  obtain ⟨H, hH, hp⟩ := voter_head h hv
  exact (u.aboveLocks v s _ _ H hH X hX).trans (hb.up _ _ _ _ _ (h.onParent _ _) hp)
/-- the vote after a good slot -/
theorem maj_next (h : r.Follows P) (c : r.Counted P) {t C v} (ht : r.Good P.size t) (hC : (r.outcome P).AllVoteFor t C)
    (hv : v ∈ r.awake t) : Majority P.size t (r.view P.ballot v t) (r.view P.ballot v t) C :=
  c.all t C ht hC v hv v 5 _ _ ((h.keeps t v hv 2 3 (by omega)).trans Set.subset_union_left) (view_le h hv)

/-- g = 0: whatever is in a result is followed. -/
theorem follow0 (h : r.Follows P) (c : r.Counted P) (u : r.Chooses P) (hl : r.Resting P) (hb : Balloting P.ballot) :
    ∀ s, (∀ i < s, r.Good P.size i) → ∀ j < s, ∀ {w R X}, r.result w j = some R → X ≤ R → (r.outcome P).AllVoteFor s X := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hs j hj w R X hR hX
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hgt := hs t (by omega)
  have lk : ∀ {v}, ∀ M ∈ r.locks P v (t+1), (r.outcome P).AllVoteFor t M := by
    intro v M hM
    rcases hl v (t+1) _ (fun _ => rfl) M hM with rfl | ⟨u, i, R', h1, hR', hM⟩
    · exact fun _ _ => bot_le
    · exact ih t (by omega) (fun i hi => hs i (by omega)) i (by omega) hR' hM
  have after : ∀ i, j < i → i ≤ t → (r.outcome P).AllVoteFor i X := fun i h1 h2 =>
    ih i (by omega) (fun i' hi => hs i' (by omega)) j h1 hR hX
  intro v hv
  have hvt := h.joined t hv
  have hm : Majority P.size t (r.view P.ballot v t) (r.view P.ballot v t) X := by
    rcases Nat.lt_or_ge j t with hjt | hjt
    · exact maj_next h c hgt (after t hjt le_rfl) hvt
    · obtain rfl : j = t := by omega
      exact found_view h c u hgt hR hX (fun M hM => lk M hM) hvt
  exact vote_majority h u hb hv ⟨j, by omega, hs j hj, ⟨w, R, hR, hX⟩, after⟩ hm
    fun M hM => c.one t _ _ _ hm (maj_next h c hgt (lk M hM) hvt)

/-- In a run that was good so far, all voters have voted for every lock. -/
theorem lock0 (h : r.Follows P) (c : r.Counted P) (u : r.Chooses P) (hl : r.Resting P) (hb : Balloting P.ballot) {t : Nat}
    (hs : ∀ i < t, r.Good P.size i) {v n} (hn : ∀ i, (n i).result = r.result v i) : ∀ X ∈ P.locks v n (t+1), (r.outcome P).AllVoteFor t X := by
  intro X hX
  rcases hl v (t+1) n hn X hX with rfl | ⟨w, i, R', h1, hR', hM⟩
  · exact fun _ _ => bot_le
  · exact follow0 h c u hl hb t hs i (by omega) hR' hM

/-- **Voters vote for the proposal of a sole leader**, and for nothing beyond it. -/
theorem exact_vote (h : r.Follows P) (hb : Balloting P.ballot) {s : Nat} (hg : r.Good P.size s) (ha : r.HeadsAgree P s)
    (L : ∀ v S, ∀ X ∈ P.locks v (r.notesFor P.ballot v s S) (s+1), (r.outcome P).AllVoteFor s X) {p : V} {Q : Proposal V B}
    (ho : r.OnlyLeader s p Q) (hsm : P.ballot.Smooth (s+1)) : ∀ w ∈ r.voters (s+1), r.vote (s+1) w = Q.block := by
  obtain ⟨hlead, honly⟩ := ho
  obtain ⟨hp, hD, H, hH, hbd⟩ := h.proposes s p Q (hlead ▸ rfl)
  rw [hD] at hH
  intro w hw
  have hws := h.joined s hw
  have hrec : r.received (s+1) w = {Q} := (honly w hws).antisymm (Set.singleton_subset_iff.2
    (hg.proposal (p, Q) (hlead ▸ rfl) w hws))
  have hview : r.view P.ballot w s = r.seen p s 4 := by
    unfold Run.view
    rw [hrec, hb.takes, hD]
    exact (Set.union_subset (hg.relay w hws p hp 3 (by omega) (by omega)) fun x hx => hx.2).antisymm
      fun x hx => Or.inr ⟨hg.relay p hp w hws 4 (by omega) (by omega) hx, hx⟩
  obtain ⟨H', hH', hpk⟩ := h.votes s w hw
  rw [hview] at hH'
  obtain rfl := ha p hp w hws _ _ (L p _) (L w _) H hH H' hH'
  rw [hrec] at hpk
  exact hsm p w H Q _ hbd hpk

/-- the claims from "what is confirmed at s ≥ .. is followed, and every lock held in the relevant
slots is followed". -/
theorem safe_live (h : r.Follows P) (c : r.Counted P) (u : r.Chooses P) (hb : Balloting P.ballot) {g : Nat}
    (F : ∀ s, (r.outcome P).Settled life g s → ∀ {u R X}, r.result u s = some R → X ≤ R → ∀ s' > s, (r.outcome P).AllVoteFor s' X)
    (L : ∀ s, (r.outcome P).Settled life g s → ∀ t ≥ s, ∀ v n, (∀ i, (n i).result = r.result v i) → ∀ X ∈ P.locks v n (t+1), (r.outcome P).AllVoteFor t X) :
    (r.outcome P).Safe life g ∧ r.LiveIfSmooth P life g := by
  have gd : ∀ {s}, (r.outcome P).Settled life g s → ∀ s' ≥ s, r.Good P.size s' := fun hs s' h' => hs.1 s' (hs.2.1.trans h')
  have conf : ∀ {s t C v}, (r.outcome P).Settled life g s → s ≤ t → (r.outcome P).AllVoteFor t C → v ∈ r.awake t → r.Confirms P v t C := by
    intro s t C v hs ht hC hv
    have hX : ∀ X ∈ r.locks P v (t+1), OneChain C X := fun X hX => both h c (gd hs t ht) hC (L s hs t ht v _ (fun _ => rfl) X hX)
    exact ⟨(h.results t v hv C).1 (u.finds t v hv C (c.all t C (gd hs t ht) hC v hv v 6 _ _ le_rfl le_rfl) hX), hX⟩
  constructor
  · intro s v C hs ⟨⟨R, hR, hC⟩, _⟩
    have key : ∀ {s s' v v' C C' R R'}, (r.outcome P).Settled life g s → s ≤ s' → r.result v s = some R → C ≤ R →
        r.result v' s' = some R' → C' ≤ R' → OneChain C C' := by
      intro s s' v v' C C' R R' hs hle hR hC hR' hC'
      have hg := gd hs s' hle
      have hw := awake_of h hR'
      have hm' := found_view h c u hg hR' hC' (L s hs s' hle v' _ (fun _ => rfl)) hw
      rcases hle.lt_or_eq with hlt | rfl
      · exact c.one s' _ _ _ (maj_next h c hg (F s hs hR hC s' hlt) hw) hm'
      · exact c.one s _ _ _ (found_view h c u hg hR hC (L s hs s le_rfl v _ (fun _ => rfl)) hw) hm'
    refine ⟨F s hs hR hC, fun s' hs' w hw => conf hs hs'.le (F s hs hR hC s' hs') hw, ?_⟩
    intro s' v' C' hs' ⟨⟨R', hR', hC'⟩, _⟩
    rcases le_total s s' with hle | hle
    · exact key hs hle hR hC hR' hC'
    · exact (key hs' hle hR' hC' hR hC).symm
  · intro s p Q hs ho hsm ha v hv
    exact conf hs (by omega) (fun w hw =>
      (exact_vote h hb (gd hs s le_rfl) ha (fun w S X hX => L s hs s le_rfl w _ (fun _ => rfl) X hX) ho hsm w hw).ge) hv

theorem startWorks : StartWorks := by
  intro V B _ _ P r life c u hl hb h
  exact safe_live h c u hb (fun s hs u' R X hR hX s' hs' => follow0 h c u hl hb s' (fun i _ => hs.1 i (by omega)) s hs' hR hX)
    fun s hs t ht v n hn => lock0 h c u hl hb (fun i _ => hs.1 i (by omega)) hn

theorem exact_chain (h : r.Follows P) (c : r.Counted P) (e : r.Exact P) {s} (hs : r.Good P.size s) {v w R R' C D}
    (hR : r.result v s = some R) (hR' : r.result w s = some R') (hC : C ≤ R) (hD : D ≤ R') : OneChain C D :=
  have hv := awake_of h hR
  have hw := awake_of h hR'
  c.one s _ C D (c.passed s C hs v hv (e s v hv C ((h.results s v hv C).2 ⟨R, hR, hC⟩)) w hw)
    (c.passed s D hs w hw (e s w hw D ((h.results s w hw D).2 ⟨R', hR', hD⟩)) w hw)
theorem all_exact (h : r.Follows P) (c : r.Counted P) (e : r.Exact P) {s} (hs : r.Good P.size s) {C D R} (hC : (r.outcome P).AllVoteFor s C)
    {v} (hR : r.result v s = some R) (hD : D ≤ R) : OneChain C D :=
  have hv := awake_of h hR
  c.one s _ C D (maj_next h c hs hC hv) (c.passed s D hs v hv (e s v hv D ((h.results s v hv D).2 ⟨R, hR, hD⟩)) v hv)

theorem lock_followed (h : r.Follows P) (c : r.Counted P) (u : r.Chooses P) (e : r.Exact P) (hr : ∀ v, Rooted (P.locks v) life) (hb : Balloting P.ballot)
    {g j s : Nat} (hs : ∀ i, g ≤ i → i < s → r.Good P.size i) (hg : g + life ≤ j + 1) (hjs : j < s) (h1 : 1 ≤ life) {w X}
    (hX : ∀ i, j < i + life → i ≤ j → ∃ R, r.result w i = some R ∧ X ≤ R) : (r.outcome P).AllVoteFor s X := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hgt := hs t (by omega) (by omega)
  have after : ∀ i, j < i → i ≤ t → (r.outcome P).AllVoteFor i X := fun i h1 h2 => ih i (by omega) (fun i' h1 h2 => hs i' h1 (by omega)) h1
  obtain ⟨R0, hR0, hXR0⟩ := hX j (by omega) le_rfl
  intro v hv
  have hvt := h.joined t hv
  refine vote_majority h u hb hv ⟨j, by omega, hs j (by omega) hjs, ⟨w, R0, hR0, hXR0⟩, after⟩ ?_ fun M hM => ?_
  · rcases Nat.lt_or_ge j t with hjt | hjt
    · exact maj_next h c hgt (after t hjt le_rfl) hvt
    · obtain rfl : j = t := by omega
      have hw := awake_of h hR0
      exact c.passed j X hgt w hw (e j w hw X ((h.results j w hw X).2 ⟨R0, hR0, hXR0⟩)) v hvt
  · obtain ⟨i, h1, h2, h3, hw⟩ := hr v _ _ M hM
    obtain ⟨R, hR, hMR⟩ := hw i (by omega) le_rfl
    change r.result v i = some R at hR
    rcases Nat.lt_or_ge j i with hji | hij
    · exact all_exact h c e (hs i (by omega) (by omega)) (after i hji (by omega)) hR hMR
    · obtain ⟨R', hR', hXR⟩ := hX i (by omega) hij
      exact exact_chain h c e (hs i (by omega) (by omega)) hR' hR hXR hMR

/-- In a settled run every lock that somebody holds is followed. -/
theorem locks_followed (h : r.Follows P) (c : r.Counted P) (u : r.Chooses P) (e : r.Exact P) (hl : r.Resting P) (hr : ∀ v, Rooted (P.locks v) life)
    (hb : Balloting P.ballot) {g s : Nat} (hs : (r.outcome P).Settled life g s) :
    ∀ t ≥ s, ∀ v n, (∀ i, (n i).result = r.result v i) → ∀ X ∈ P.locks v n (t+1), (r.outcome P).AllVoteFor t X := by
  intro t ht v n hn X hX
  obtain ⟨hs, h1, h2⟩ := hs
  rcases Nat.eq_zero_or_pos g with rfl | hg0
  · exact lock0 h c u hl hb (fun i _ => hs i (by omega)) hn X hX
  · obtain ⟨j, h3, h4, h5, hw⟩ := hr v _ _ X hX
    simp only [hn] at hw
    exact lock_followed h c u e hr hb (g := g) (fun i h _ => hs i h) (by omega) (by omega) (by omega) hw

theorem recoveryWorks : RecoveryWorks := by
  intro V B _ _ P r life c u e hl hr hb h g
  rcases Nat.eq_zero_or_pos g with rfl | hg0
  · exact startWorks V B P r life c u hl hb h
  have lf := fun s hs => locks_followed (s := s) h c u e hl hr hb (g := g) hs
  refine safe_live h c u hb (fun s hs w R X hR hX s' hs' => ?_) lf
  induction s' using Nat.strong_induction_on with
  | _ s' ih =>
  obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
  have hgs := hs.2.1
  have hgt := hs.1 t (by omega)
  have after : ∀ i, s < i → i ≤ t → (r.outcome P).AllVoteFor i X := fun i h1 h2 => ih i (by omega) h1
  intro v hv
  have hvt := h.joined t hv
  have hm : Majority P.size t (r.view P.ballot v t) (r.view P.ballot v t) X := by
    rcases Nat.lt_or_ge s t with hst | hst
    · exact maj_next h c hgt (after t hst le_rfl) hvt
    · obtain rfl : s = t := by omega
      exact found_view h c u hgt hR hX (lf s hs s le_rfl w _ fun _ => rfl) hvt
  exact vote_majority h u hb hv ⟨s, by omega, hs.1 s hgs, ⟨w, R, hR, hX⟩, after⟩ hm
    fun M hM => c.one t _ _ _ hm (maj_next h c hgt (lf s hs t (by omega) v _ (fun _ => rfl) M hM) hvt)

/-- **Every lock fits what was confirmed before an outage**, as long as voters vote for it. -/
theorem locks_fit (h : r.Follows P) (c : r.Counted P) (u : r.Chooses P) (hl : r.Resting P) (hb : Balloting P.ballot)
    {k : Nat} (hB : r.Backed P P.locks k life) {m e s w : Nat} {v : V} {C R : B} (O : (r.outcome P).Outage k life m e) (hsm : s < m)
    (hR : r.result v s = some R) (hC : C ≤ R) (hw : ∀ i, s < i → i < w → (r.outcome P).AllVoteFor i C) :
    ∀ t ≤ w + 1, ∀ x, ∀ X ∈ r.locks P x t, OneChain C X := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht x X hX
  rcases hB m e O x t X hX with rfl | ⟨y, j, h2, ⟨R', hR', hXR⟩, hi⟩
  · exact Or.inr bot_le
  rcases Nat.lt_or_ge m j with hmj | hjm
  · obtain ⟨i, h3, h4, hi⟩ := hi hmj
    exact hi C (hw i (by omega) (by omega)) (ih (i+1) (by omega) (by omega))
  · rcases Nat.lt_or_ge s j with hsj | hjs
    · exact all_result h c u (O.before j hjm) (hw j hsj (by omega)) hR' hXR (ih (j+1) (by omega) (by omega) y)
    · exact both h c (O.before (s+1) (by omega)) (follow0 h c u hl hb (s+1) (fun i _ => O.before i (by omega)) s (by omega) hR hC)
        (follow0 h c u hl hb (s+1) (fun i _ => O.before i (by omega)) j (by omega) hR' hXR)

theorem outageWorks : OutageWorks := by
  intro V B _ _ P r k life c u hl ha hB hb h m e v s C O hsm hC
  obtain ⟨⟨R, hR, hCR⟩, -⟩ := hC
  have h0 := O.short
  have est : ∀ t, s ≤ t → (∀ i, s < i → i ≤ t → (r.outcome P).AllVoteFor i C) → r.Established P t C := fun t ht hw =>
    ⟨s, ht, O.before s (by omega), ⟨v, R, hR, hCR⟩, hw⟩
  have early : ∀ i, s < i → i ≤ m + 1 → (r.outcome P).AllVoteFor i C := fun i h1 h2 =>
    follow0 h c u hl hb i (fun i' h => O.before i' (by omega)) s h1 hR hCR
  have fit : ∀ t, (∀ i, s < i → i < t → (r.outcome P).AllVoteFor i C) → ∀ t' ≤ t + 1, ∀ x, ∀ X ∈ r.locks P x t', OneChain C X :=
    fun t hw => locks_fit h c u hl hb hB O (by omega) hR hCR hw
  have found : ∀ i, r.Good P.size i → (r.outcome P).AllVoteFor i C → (∀ x, ∀ X ∈ r.locks P x (i+1), OneChain C X) → ∀ w ∈ r.awake i,
      ∃ R, r.result w i = some R ∧ C ≤ R := fun i hi hC hX w hw =>
    (h.results i w hw C).1 (u.finds i w hw C (c.all i C hi hC w hw w 6 _ _ le_rfl le_rfl) (hX w))
  have armed : ∀ w, (∀ i, m ≤ i + k → i ≤ m → w ∈ r.awake i) → ∀ s', m + 2 ≤ s' → s' ≤ e → (∀ i, s < i → i < s' → (r.outcome P).AllVoteFor i C) → C ∈ r.locks P w s' :=
    fun w hw s' h1 h2 hall => ha w m C hw (by omega) (fun i h3 h4 => found i (O.before i h4) (early i (by omega) (by omega))
      (fit i (fun i' a b => early i' a (by omega)) (i+1) le_rfl) w (hw i (by omega) h4)) s' h1 (by omega)
        (fun i a b => est i (by omega) fun i' c d => hall i' c (by omega)) (fun i a b => hall i (by omega) b)
          fun x t ht => fit s' hall t (by omega) x
  have all : ∀ s' > s, (r.outcome P).AllVoteFor s' C := by
    intro s' hs'
    induction s' using Nat.strong_induction_on with
    | _ s' ih =>
    rcases Nat.lt_or_ge (m + 1) s' with hm | hm
    swap; · exact early s' hs' hm
    obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
    have ih' : ∀ i, s < i → i < t + 1 → (r.outcome P).AllVoteFor i C := fun i h1 h2 => ih i h2 h1
    intro w hw
    rcases Nat.lt_or_ge e (t + 1) with he | he
    · exact vote_majority h u hb hw (est t (by omega) fun i a b => ih' i a (by omega))
        (maj_next h c (O.after t (by omega)) (ih' t (by omega) (by omega)) (h.joined t hw)) (fit (t+1) ih' (t+1) (by omega) w)
    · exact vote_locks h u hb hw (armed w (O.stayed (t+1) (by omega) he w hw) _ (by omega) he ih')
  have fine : ∀ t w, ∀ X ∈ r.locks P w t, OneChain C X := fun t w => fit t (fun i a _ => all i a) t (by omega) w
  exact ⟨all, fun s' hs' w hw => ⟨found s' (O.after s' hs') (all s' (by omega)) (fine _) w hw, fine _ w⟩, fun w hw s' h1 h2 D hD =>
    (hD.2 C (armed w hw (s'+1) (by omega) (by omega) fun i a _ => all i a)).symm⟩

theorem headsExist : HeadsExist := by
  classical
  intro V B _ _ _ size locks b r life hc c hl fin v s votes
  have fmaj : {C | Majority size s votes votes C}.Finite := by
    refine (Set.finite_iUnion (f := fun v : V => {C | v ∈ support votes votes C}) fun v => ?_).subset fun C hC => ?_
    · by_cases hv : ∃ X, (v, X) ∈ votes
      · obtain ⟨X, hX⟩ := hv
        exact (fin X).subset fun C ⟨⟨Y, hY, hCY⟩, hone⟩ => hone Y X hY hX ▸ hCY
      · exact Set.finite_empty.subset fun C ⟨⟨X, hX, _⟩, _⟩ => hv ⟨X, hX⟩
    · obtain ⟨v, hv⟩ : (support votes votes C).Nonempty := by
        by_contra hn
        have hC : Majority size s votes votes C := hC
        rw [Majority, Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at hC; omega
      exact Set.mem_iUnion.2 ⟨v, hv⟩
  have flock : (locks (r.notesFor b v s votes) (s+1)).Finite := by
    refine ((Set.finite_Iio (s+1)).biUnion (t := fun j => {X | ∃ R, r.result v j = some R ∧ X ≤ R}) fun j _ => ?_).subset fun X hX => ?_
    · rcases r.result v j with _ | R
      · exact Set.finite_empty.subset fun X ⟨R, hR, _⟩ => Option.some_ne_none R hR.symm
      · exact (fin R).subset fun X ⟨R', hR, hX⟩ => Option.some.inj hR ▸ hX
    · obtain ⟨j, h1, h2, hw⟩ := hl.rests _ _ X hX
      exact Set.mem_biUnion (Set.mem_Iio.2 (by omega : j < s+1)) hw
  let S : Set B := {⊥} ∪ locks (r.notesFor b v s votes) (s+1) ∪ {C | Majority size s votes votes C ∧ ∀ X ∈ locks (r.notesFor b v s votes) (s+1), OneChain C X}
  have hS : S.Finite := ((Set.finite_singleton _).union flock).union (fmaj.subset fun C hC => hC.1)
  obtain ⟨H, hH⟩ := hS.exists_maximal ⟨⊥, Or.inl (Or.inl rfl)⟩
  have top : ∀ X ∈ S, OneChain X H → X ≤ H := fun X hX h => h.elim id fun h => hH.2 hX h
  refine ⟨H, fun X hX => top X (Or.inl (Or.inr hX)) ?_, fun C hC hl' => top C (Or.inr ⟨hC, hl'⟩) ?_, ?_⟩
  · rcases hH.1 with (rfl | h') | h'
    · exact Or.inr bot_le
    · exact hl.chain _ _ X hX H h'
    · exact (h'.2 X hX).symm
  · rcases hH.1 with (rfl | h') | h'
    · exact Or.inr bot_le
    · exact hl' H h'
    · exact c.one s votes C H hC h'.1
  · exact hH.1.elim (fun h => h.elim Or.inl fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h.1)
end Consensus.Layers.Steps.Chain

namespace Consensus.Layers.Steps.Paper
open Chain
theorem numbersCount : NumbersCount := fun V _ => ⟨fun _ => Set.ncard_empty V, fun _ _ _ h => Set.ncard_le_ncard h (Set.toFinite _),
  fun _ A A' => Set.ncard_union_add_ncard_inter A A'⟩
theorem slowLocks : SlowLocks := by
  intro V B _ _ k ht
  refine ⟨⟨fun n s X hX Y hY => ?_, fun n s X hX => ?_⟩, fun n s X hX => hX, fun n m C hk hC s h1 h2 => ⟨m, h1, h2, hk, hC⟩⟩
  · obtain ⟨i, h1, h2, _, hX⟩ := hX
    obtain ⟨j, h3, h4, _, hY⟩ := hY
    obtain ⟨R, hR, hXR⟩ := hX (min i j) (by omega) (by omega)
    obtain ⟨R', hR', hYR⟩ := hY (min i j) (by omega) (by omega)
    obtain rfl := Option.some.inj (hR.symm.trans hR')
    exact ht _ _ _ hXR hYR
  · obtain ⟨j, h1, h2, _, hX⟩ := hX
    exact ⟨j, h1, h2, hX j (by omega) le_rfl⟩
theorem slowLocksBacked : SlowLocksBacked := by
  intro V B _ _ _ P r k h c u m e O v s X hX
  obtain ⟨j, h1, h2, h3, hX⟩ := hX
  have h0 := O.short
  refine Or.inr ⟨v, j, h1, hX j (by omega) le_rfl, fun hmj => ?_⟩
  rcases Nat.lt_or_ge j e with hje | hej
  · obtain ⟨R, hR, hXR⟩ := hX m (by omega) hmj.le
    exact ⟨m, le_rfl, hmj.le, fun C hC hL => all_result h c u (O.before m le_rfl) hC hR hXR (hL v)⟩
  · obtain ⟨R, hR, hXR⟩ := hX j (by omega) le_rfl
    exact ⟨j, hmj.le, le_rfl, fun C hC hL => all_result h c u (O.after j hej) hC hR hXR (hL v)⟩
theorem oneProposalOk : OneProposal := by
  intro V B _ _
  refine ⟨⟨fun s v S H X hS h => ?_, fun s v Q => ?_⟩, fun s p v H Q X h1 h2 => ?_⟩
  · rcases h with ⟨Q, rfl, rfl, rfl⟩ | ⟨_, rfl⟩
    · exact (hS Q rfl).le
    · exact le_rfl
  · ext x; simp [oneProposal]
  · rcases h2 with ⟨Q', h, _, rfl⟩ | ⟨h, _⟩
    · rw [Set.singleton_eq_singleton_iff.1 h]
    · exact absurd h1 (h Q rfl)
/-- **The claims of the paper level hold**, by the glue and the obligations proved above. -/
theorem claimed (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k : Nat) : Claims V B k :=
  claims ⟨countingWorks, majorityChooses, headsExist, startWorks, recoveryWorks, outageWorks⟩ numbersCount slowLocks slowLocksBacked oneProposalOk V B k
end Consensus.Layers.Steps.Paper
end
