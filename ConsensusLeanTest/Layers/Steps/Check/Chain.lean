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
  refine ⟨fun s S C D hC hD => ?_, fun s C hs hC v hv w d S h1 h2 => all s C hs hC v hv w d S S h1 h2,
    fun s C hs hC v hv => (h.results s v hv C).1 (all s C hs hC v hv v 6 _ _ le_rfl le_rfl),
    fun s v R C hs hR hC w hw => ?_⟩
  · have s1 : support S S C ⊆ heard S := fun _ ⟨⟨X, hX, _⟩, _⟩ => ⟨X, hX⟩
    have s2 : support S S D ⊆ heard S := fun _ ⟨⟨X, hX, _⟩, _⟩ => ⟨X, hX⟩
    obtain ⟨v, ⟨⟨X, hX, hCX⟩, hv⟩, ⟨Y, hY, hDY⟩, -⟩ : (support S S C ∩ support S S D).Nonempty := by
      by_contra hn
      have h1 := hc.union s (support S S C) (support S S D)
      have h2 := hc.mono s _ _ (Set.union_subset s1 s2)
      rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at h1
      unfold Majority at hC hD; omega
    exact h.tree _ _ X hCX (hv X Y hX hY ▸ hDY)
  · have hv : v ∈ r.awake s := by
      by_contra hv; rw [h.asleep s v hv] at hR; exact Option.some_ne_none R hR.symm
    exact lift s _ _ _ _ C ((hs.relay v hv w hw 2 le_rfl (by omega)).trans Set.subset_union_left)
      ((view_le h hw).trans (hs.relay w hw v hv 5 (by omega) le_rfl))
      ((h.results s v hv C).2 ⟨R, hR, hC⟩)

theorem awake_of (h : r.Follows P) {s v R} (hR : r.result v s = some R) : v ∈ r.awake s := by
  by_contra hv; rw [h.asleep s v hv] at hR; exact Option.some_ne_none R hR.symm
theorem results_chain (h : r.Follows P) (c : r.Counted P) {s} (hs : r.Good P.size s) {v w R R' C D}
    (hR : r.result v s = some R) (hR' : r.result w s = some R') (hC : C ≤ R) (hD : D ≤ R') : OneChain C D :=
  have hw := awake_of h hR'
  c.one s _ C D (c.passed s v R C hs hR hC w hw) (c.passed s w R' D hs hR' hD w hw)
theorem all_result (h : r.Follows P) (c : r.Counted P) {s} (hs : r.Good P.size s) {C D R} (hC : (r.outcome P).AllVoteFor s C)
    {v} (hR : r.result v s = some R) (hD : D ≤ R) : OneChain C D := by
  obtain ⟨R', hR', hCR⟩ := c.found s C hs hC v (awake_of h hR)
  obtain rfl := Option.some.inj (hR'.symm.trans hR)
  exact h.tree _ _ _ hCR hD
/-- A node that votes has the head that its own notes give. -/
theorem notesFor_view {v s} (hv : v ∈ r.awake s) : r.notesFor P.ballot v s (r.view P.ballot v s) = r.notes P.ballot v := by
  funext i
  unfold Run.notesFor
  split
  · rename_i h; subst h
    simp [Run.notes, hv]
  · rfl
theorem notesFor_result {v s i} {S : Votes V B} : (r.notesFor P.ballot v s S i).result = r.result v i := rfl
theorem voter_head (h : r.Follows P) {s v} (hv : v ∈ r.voters (s+1)) :
    ∃ H, IsHead P.size (r.locks P v (s+1)) s (r.view P.ballot v s) H ∧ P.ballot.picks (s+1) v (r.received (s+1) v) H (r.vote (s+1) v) := by
  obtain ⟨H, hH, hp⟩ := h.votes s v hv
  rw [notesFor_view (h.joined s hv)] at hH
  exact ⟨H, hH, hp⟩
theorem vote_majority (h : r.Follows P) (hb : Balloting P.ballot) {s v} (hv : v ∈ r.voters (s+1)) {C}
    (hC : Majority P.size s (r.view P.ballot v s) (r.view P.ballot v s) C) (hX : ∀ X ∈ r.locks P v (s+1), OneChain C X) :
    C ≤ r.vote (s+1) v := by
  obtain ⟨H, hH, hp⟩ := voter_head h hv
  exact (hH.aboveMajorities C hC hX).trans (hb.up _ _ _ _ _ (h.onParent _ _) hp)
theorem vote_locks (h : r.Follows P) (hb : Balloting P.ballot) {s v} (hv : v ∈ r.voters (s+1)) {X}
    (hX : X ∈ r.locks P v (s+1)) : X ≤ r.vote (s+1) v := by
  obtain ⟨H, hH, hp⟩ := voter_head h hv
  exact (hH.aboveLocks X hX).trans (hb.up _ _ _ _ _ (h.onParent _ _) hp)
/-- the vote after a good slot -/
theorem maj_next (h : r.Follows P) (c : r.Counted P) {t C v} (ht : r.Good P.size t) (hC : (r.outcome P).AllVoteFor t C)
    (hv : v ∈ r.awake t) : Majority P.size t (r.view P.ballot v t) (r.view P.ballot v t) C :=
  c.all t C ht hC v hv v 5 _ ((h.keeps t v hv 2 3 (by omega)).trans Set.subset_union_left) (view_le h hv)

/-- g = 0: whatever is in a result is followed. -/
theorem follow0 (h : r.Follows P) (c : r.Counted P) (hl : Locking P.locks life) (hb : Balloting P.ballot)
    {n : Nat} (hs : ∀ i < n, r.Good P.size i) : ∀ j s, j < s → s ≤ n → ∀ {u R X}, r.result u j = some R → X ≤ R →
      (r.outcome P).AllVoteFor s X := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ihs =>
  intro hjs hsn u R X hR hX
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hgt := hs t (by omega)
  intro v hv
  have hvt := h.joined t hv
  refine vote_majority h hb hv ?_ fun M hM => ?_
  · rcases Nat.lt_or_ge j t with hjt | hjt
    · exact maj_next h c hgt (ihs t (by omega) hjt (by omega) hR hX) hvt
    · obtain rfl : j = t := by omega
      exact c.passed j u R X hgt hR hX v hvt
  · obtain ⟨i, h1, h2, R', hR', hMR⟩ := hl.rests _ _ M hM
    change r.result v i = some R' at hR'
    rcases Nat.lt_trichotomy j i with hji | rfl | hij
    · exact all_result h c (hs i (by omega)) (ihs i (by omega) hji (by omega) hR hX) hR' hMR
    · exact results_chain h c (hs j (by omega)) hR hR' hX hMR
    · exact (all_result h c (hs j (by omega)) (ihj i hij j hij (by omega) hR' hMR) hR hX).symm

/-- **Voters vote for the proposal of a sole leader**, and for nothing beyond it. -/
theorem exact_vote (h : r.Follows P) (c : r.Counted P) (hb : Balloting P.ballot) {s : Nat} (hg : r.Good P.size s)
    (L : ∀ v S, ∀ X ∈ P.locks (r.notesFor P.ballot v s S) (s+1), (r.outcome P).AllVoteFor s X) {p : V} {Q : Proposal V B}
    (ho : r.OnlyLeader s p Q) (hsm : P.ballot.Smooth (s+1)) : ∀ w ∈ r.voters (s+1), r.vote (s+1) w = Q.block := by
  obtain ⟨hlead, honly⟩ := ho
  obtain ⟨hp, hD, H, hH, hbd⟩ := h.proposes s p Q (hlead ▸ rfl)
  have lockMaj : ∀ {w S X}, X ∈ P.locks (r.notesFor P.ballot w s S) (s+1) → Majority P.size s (r.seen p s 4) (r.seen p s 4) X := fun hX =>
    c.all s _ hg (L _ _ _ hX) p hp p 4 _ (h.keeps s p hp 2 4 (by omega)) le_rfl
  rw [hD] at hH
  have headLe : ∀ {w w' H H'}, r.Head P w s (r.seen p s 4) H → r.Head P w' s (r.seen p s 4) H' → H ≤ H' := by
    intro w w' H H' h1 h2
    have : H = ⊥ ∨ Majority P.size s (r.seen p s 4) (r.seen p s 4) H := h1.isOne.imp_right fun h => h.elim lockMaj id
    rcases this with rfl | hm
    · exact bot_le
    · exact h2.aboveMajorities H hm fun X hX => c.one s _ _ _ hm (lockMaj hX)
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
  obtain rfl := (headLe hH hH').antisymm (headLe hH' hH)
  rw [hrec] at hpk
  exact hsm p w H Q _ hbd hpk

/-- the claims from "what is confirmed at s ≥ .. is followed, and every lock held in the relevant
slots is followed". -/
theorem safe_live (h : r.Follows P) (c : r.Counted P) (hb : Balloting P.ballot) {g : Nat}
    (F : ∀ s, (r.outcome P).Settled life g s → ∀ {u R X}, r.result u s = some R → X ≤ R → ∀ s' > s, (r.outcome P).AllVoteFor s' X)
    (L : ∀ s, (r.outcome P).Settled life g s → ∀ t ≥ s, ∀ v n, (∀ i, (n i).result = r.result v i) → ∀ X ∈ P.locks n (t+1), (r.outcome P).AllVoteFor t X) :
    (r.outcome P).Safe life g ∧ r.LiveIfSmooth P life g := by
  have gd : ∀ {s}, (r.outcome P).Settled life g s → ∀ s' ≥ s, r.Good P.size s' := fun hs s' h' => hs.1 s' (hs.2.1.trans h')
  have both : ∀ {t C D v}, r.Good P.size t → (r.outcome P).AllVoteFor t C → (r.outcome P).AllVoteFor t D → v ∈ r.awake t → OneChain C D :=
    fun {t C D v} ht hC hD hv => c.one t _ C D (c.all t C ht hC v hv v 2 _ le_rfl le_rfl) (c.all t D ht hD v hv v 2 _ le_rfl le_rfl)
  constructor
  · intro s v C hs ⟨⟨R, hR, hC⟩, _⟩
    have key : ∀ {s s' v v' C C' R R'}, (r.outcome P).Settled life g s → s ≤ s' → r.result v s = some R → C ≤ R →
        r.result v' s' = some R' → C' ≤ R' → OneChain C C' := by
      intro s s' v v' C C' R R' hs hle hR hC hR' hC'
      rcases hle.lt_or_eq with hlt | rfl
      · exact all_result h c (gd hs s' hle) (F s hs hR hC s' hlt) hR' hC'
      · exact results_chain h c (gd hs s le_rfl) hR hR' hC hC'
    refine ⟨F s hs hR hC, fun s' hs' w hw => ⟨c.found s' C (gd hs s' hs'.le) (F s hs hR hC s' hs') w hw,
      fun X hX => both (gd hs s' hs'.le) (F s hs hR hC s' hs') (L s hs s' hs'.le w _ (fun _ => rfl) X hX) hw⟩, ?_⟩
    intro s' v' C' hs' ⟨⟨R', hR', hC'⟩, _⟩
    rcases le_total s s' with hle | hle
    · exact key hs hle hR hC hR' hC'
    · exact (key hs' hle hR' hC' hR hC).symm
  · intro s p Q hs ho hsm v hv
    have hg := gd hs s le_rfl
    have all : (r.outcome P).AllVoteFor (s+1) Q.block := fun w hw =>
      (exact_vote h c hb hg (fun w S X hX => L s hs s le_rfl w _ (fun _ => rfl) X hX) ho hsm w hw).ge
    have hg1 := gd hs (s+1) (by omega)
    exact ⟨c.found _ _ hg1 all v hv, fun X hX => both hg1 all (L s hs (s+1) (by omega) v _ (fun _ => rfl) X hX) hv⟩

theorem startWorks : StartWorks := by
  intro V B _ _ _ P r life c hl hb h
  refine safe_live h c hb (fun s hs u R X hR hX s' hs' => follow0 h c hl hb (n := s') (fun i _ => hs.1 i (by omega)) s s' hs' le_rfl hR hX) fun s hs t ht v n hn X hX => ?_
  obtain ⟨j, h1, h2, R, hR, hXR⟩ := hl.rests _ _ X hX
  rw [hn] at hR
  exact follow0 h c hl hb (n := t) (fun i _ => hs.1 i (by omega)) j t (by omega) le_rfl hR hXR

theorem lock_followed (h : r.Follows P) (c : r.Counted P) (hr : Rooted P.locks life) (hb : Balloting P.ballot)
    {g j s : Nat} (hs : ∀ i, g ≤ i → i < s → r.Good P.size i) (hg : g + life ≤ j + 1) (hjs : j < s) (h1 : 1 ≤ life) {u X}
    (hX : ∀ i, j < i + life → i ≤ j → ∃ R, r.result u i = some R ∧ X ≤ R) : (r.outcome P).AllVoteFor s X := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hgt := hs t (by omega) (by omega)
  intro v hv
  have hvt := h.joined t hv
  refine vote_majority h hb hv ?_ fun M hM => ?_
  · rcases Nat.lt_or_ge j t with hjt | hjt
    · exact maj_next h c hgt (ih t (by omega) (fun i h1 h2 => hs i h1 (by omega)) hjt) hvt
    · obtain rfl : j = t := by omega
      obtain ⟨R, hR, hXR⟩ := hX j (by omega) le_rfl
      exact c.passed j u R X hgt hR hXR v hvt
  · obtain ⟨i, h1, h2, h3, hw⟩ := hr _ _ M hM
    obtain ⟨R, hR, hMR⟩ := hw i (by omega) le_rfl
    change r.result v i = some R at hR
    rcases Nat.lt_or_ge j i with hji | hij
    · exact all_result h c (hs i (by omega) (by omega)) (ih i (by omega) (fun i' h1 h2 => hs i' h1 (by omega)) hji) hR hMR
    · obtain ⟨R', hR', hXR⟩ := hX i (by omega) hij
      exact results_chain h c (hs i (by omega) (by omega)) hR' hR hXR hMR

/-- In a settled run every lock that somebody holds is followed. -/
theorem locks_followed (h : r.Follows P) (c : r.Counted P) (hl : Locking P.locks life) (hr : Rooted P.locks life)
    (hb : Balloting P.ballot) {g s : Nat} (hs : (r.outcome P).Settled life g s) :
    ∀ t ≥ s, ∀ v n, (∀ i, (n i).result = r.result v i) → ∀ X ∈ P.locks n (t+1), (r.outcome P).AllVoteFor t X := by
  intro t ht v n hn X hX
  obtain ⟨hs, h1, h2⟩ := hs
  rcases Nat.eq_zero_or_pos g with rfl | hg0
  · obtain ⟨j, h1, h2, R, hR, hXR⟩ := hl.rests _ _ X hX
    rw [hn] at hR
    exact follow0 h c hl hb (n := t) (fun i _ => hs i (by omega)) j t (by omega) le_rfl hR hXR
  · obtain ⟨j, h3, h4, h5, hw⟩ := hr _ _ X hX
    simp only [hn] at hw
    exact lock_followed h c hr hb (g := g) (fun i h _ => hs i h) (by omega) (by omega) (by omega) hw

theorem recoveryWorks : RecoveryWorks := by
  intro V B _ _ _ P r life c hl hr hb h g
  rcases Nat.eq_zero_or_pos g with rfl | hg0
  · exact startWorks V B P r life c hl hb h
  have lf := fun s hs => locks_followed (s := s) h c hl hr hb (g := g) hs
  refine safe_live h c hb (fun s hs u R X hR hX s' hs' => ?_) lf
  induction s' using Nat.strong_induction_on with
  | _ s' ih =>
  obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
  have hgs := hs.2.1
  have hgt := hs.1 t (by omega)
  intro v hv
  have hvt := h.joined t hv
  refine vote_majority h hb hv ?_ fun M hM => ?_
  · rcases Nat.lt_or_ge s t with hst | hst
    · exact maj_next h c hgt (ih t (by omega) hst) hvt
    · obtain rfl : s = t := by omega
      exact c.passed s u R X hgt hR hX v hvt
  · obtain ⟨i, h1, h2, h3, hw⟩ := hr _ _ M hM
    obtain ⟨R', hR', hMR⟩ := hw i (by omega) le_rfl
    change r.result v i = some R' at hR'
    have h4 := hs.2.2
    rcases Nat.lt_trichotomy s i with hsi | rfl | his
    · exact all_result h c (hs.1 i (by omega)) (ih i (by omega) hsi) hR' hMR
    · exact results_chain h c (hs.1 s hgs) hR hR' hX hMR
    · exact (all_result h c (hs.1 s hgs) (lock_followed h c hr hb (g := g) (fun i h _ => hs.1 i h) (by omega) his (by omega) hw) hR hX).symm

theorem outageWorks : OutageWorks := by
  intro V B _ _ _ P r k hold life hk c hl ha hB hb h m e v s C O hsm hC
  obtain ⟨⟨R, hR, hCR⟩, -⟩ := hC
  have h0 := O.short
  have early : ∀ i, s < i → i ≤ m + 1 → (r.outcome P).AllVoteFor i C := fun i h1 h2 =>
    follow0 h c hl hb (n := i) (fun i' h => O.before i' (by omega)) s i h1 le_rfl hR hCR
  have armed : ∀ w, (∀ i, m ≤ i + k → i ≤ m → w ∈ r.awake i) → ∀ s', m + 2 ≤ s' → s' ≤ e → (∀ i, m < i → i < s' → (r.outcome P).AllVoteFor i C) → C ∈ r.locks P w s' :=
    fun w hw s' h1 h2 => ha _ m C (by omega) (fun i h3 h4 => c.found i C (O.before i h4) (early i (by omega) (by omega)) w
      (hw i (by omega) h4)) s' h1 (by omega)
  have fine : ∀ t ≥ e, (∀ i, s < i → i ≤ t → (r.outcome P).AllVoteFor i C) → ∀ w, ∀ X ∈ r.locks P w (t+1), OneChain C X := by
    intro t ht hall w X hX
    obtain ⟨j, h1, h2, ⟨R', hR', hXR⟩, hi⟩ := hB m e O w _ X hX
    rcases Nat.lt_or_ge m j with hmj | hjm
    · obtain ⟨i, h3, h4, hi⟩ := hi hmj
      exact hi C (hall i (by omega) (by omega))
    · exact all_result h c (O.before j hjm) (hall j (by omega) (by omega)) hR' hXR
  have all : ∀ s' > s, (r.outcome P).AllVoteFor s' C := by
    intro s' hs'
    induction s' using Nat.strong_induction_on with
    | _ s' ih =>
    rcases Nat.lt_or_ge (m + 1) s' with hm | hm
    swap; · exact early s' hs' hm
    obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
    intro w hw
    rcases Nat.lt_or_ge e (t + 1) with he | he
    · exact vote_majority h hb hw (maj_next h c (O.after t (by omega)) (ih t (by omega) (by omega)) (h.joined t hw))
        (fine t (by omega) (fun i h1 h2 => ih i (by omega) h1) w)
    · exact vote_locks h hb hw (armed w (O.stayed (t+1) (by omega) he w hw) _ (by omega) he fun i a b => ih i (by omega) (by omega))
  exact ⟨all, fun s' hs' w hw => ⟨c.found s' C (O.after s' hs') (all s' (by omega)) w hw,
    fine s' hs' (fun i h1 _ => all i h1) w⟩, fun w hw s' h1 h2 D hD => (hD.2 C (armed w hw (s'+1) (by omega) (by omega) fun i a _ => all i (by omega))).symm⟩

theorem headsExist : HeadsExist := by
  classical
  intro V B _ _ _ P r life hc c hl h fin v s votes
  have fmaj : {C | Majority P.size s votes votes C}.Finite := by
    refine (Set.finite_iUnion (f := fun v : V => {C | v ∈ support votes votes C}) fun v => ?_).subset fun C hC => ?_
    · by_cases hv : ∃ X, (v, X) ∈ votes
      · obtain ⟨X, hX⟩ := hv
        exact (fin X).subset fun C ⟨⟨Y, hY, hCY⟩, hone⟩ => hone Y X hY hX ▸ hCY
      · exact Set.finite_empty.subset fun C ⟨⟨X, hX, _⟩, _⟩ => hv ⟨X, hX⟩
    · obtain ⟨v, hv⟩ : (support votes votes C).Nonempty := by
        by_contra hn
        have hC : Majority P.size s votes votes C := hC
        rw [Majority, Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at hC; omega
      exact Set.mem_iUnion.2 ⟨v, hv⟩
  have flock : (P.locks (r.notesFor P.ballot v s votes) (s+1)).Finite := by
    refine ((Set.finite_Iio (s+1)).biUnion (t := fun j => {X | ∃ R, r.result v j = some R ∧ X ≤ R}) fun j _ => ?_).subset fun X hX => ?_
    · rcases r.result v j with _ | R
      · exact Set.finite_empty.subset fun X ⟨R, hR, _⟩ => Option.some_ne_none R hR.symm
      · exact (fin R).subset fun X ⟨R', hR, hX⟩ => Option.some.inj hR ▸ hX
    · obtain ⟨j, h1, h2, hw⟩ := hl.rests _ _ X hX
      exact Set.mem_biUnion (Set.mem_Iio.2 (by omega : j < s+1)) hw
  let S : Set B := {⊥} ∪ P.locks (r.notesFor P.ballot v s votes) (s+1) ∪ {C | Majority P.size s votes votes C ∧ ∀ X ∈ P.locks (r.notesFor P.ballot v s votes) (s+1), OneChain C X}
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
  intro V B _ _ _ P r k h c m e O v s X hX
  obtain ⟨j, h1, h2, h3, hX⟩ := hX
  have h0 := O.short
  refine ⟨j, h1, h2, hX j (by omega) le_rfl, fun hmj => ?_⟩
  rcases Nat.lt_or_ge j e with hje | hej
  · obtain ⟨R, hR, hXR⟩ := hX m (by omega) hmj.le
    exact ⟨m, le_rfl, hmj.le, fun C hC => all_result h c (O.before m le_rfl) hC hR hXR⟩
  · obtain ⟨R, hR, hXR⟩ := hX j (by omega) le_rfl
    exact ⟨j, hmj.le, le_rfl, fun C hC => all_result h c (O.after j hej) hC hR hXR⟩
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
  claims ⟨countingWorks, headsExist, startWorks, recoveryWorks, outageWorks⟩ numbersCount slowLocks slowLocksBacked oneProposalOk V B k
end Consensus.Layers.Steps.Paper
end
