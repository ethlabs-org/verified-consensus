module
public import ConsensusLeanTest.Refinement.Paper
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite

public section

/-! # Proofs of the claims in `Paper`

They use the rules in that file and nothing of today's model. The steps:

* `share`, `lift`: two majorities in one set of votes are on one chain, and a majority that a node
  saw early is a majority for everybody a little later.
* `lock_followed`: once locks from before slot `g` have expired, all later votes extend each new
  lock. Two locks that are held at one time rest on results of a common slot.
* `safe`, `live`: from that, safety, and that voters and an honest proposer have the same head.
* `outage_votes`: the locks keep the votes on the confirmed block while nothing is delivered. -/

namespace Consensus.Goldilocks.Test.Paper

variable {V B : Type} [PartialOrder B] [OrderBot B] [Finite V]

/-! ## Counting -/

omit [OrderBot B] in
/-- Two majorities in one set of votes share a voter, whose vote extends both blocks. -/
theorem share {early early' all : Votes V B} (h : early ⊆ all) (h' : early' ⊆ all) {C D : B}
    (hC : Majority early all C) (hD : Majority early' all D) : ∃ X, C ≤ X ∧ D ≤ X := by
  have s1 : support early all C ⊆ heard all := fun _ ⟨⟨X, hX, _⟩, _⟩ => ⟨X, h hX⟩
  have s2 : support early' all D ⊆ heard all := fun _ ⟨⟨X, hX, _⟩, _⟩ => ⟨X, h' hX⟩
  obtain ⟨v, ⟨⟨X, hX, hCX⟩, hv⟩, ⟨Y, hY, hDY⟩, -⟩ :
      (support early all C ∩ support early' all D).Nonempty := by
    by_contra hn
    have h1 := Set.ncard_union_add_ncard_inter (support early all C) (support early' all D)
    have h2 := Set.ncard_le_ncard (Set.union_subset s1 s2) (Set.toFinite _)
    rw [Set.not_nonempty_iff_eq_empty.1 hn, Set.ncard_empty] at h1
    unfold Majority at hC hD
    omega
  exact ⟨X, hCX, hv X Y (h hX) (h' hY) ▸ hDY⟩

omit [OrderBot B] in
/-- A majority stays one when more support has come in time and fewer votes are heard. -/
theorem lift {early early' all all' : Votes V B} (h : early ⊆ early') (h' : all' ⊆ all) {C : B}
    (hC : Majority early all C) : Majority early' all' C := by
  have h1 : heard all' ⊆ heard all := fun _ ⟨X, hX⟩ => ⟨X, h' hX⟩
  have h2 : support early all C ⊆ support early' all' C := fun _ ⟨⟨X, hX, hCX⟩, hv⟩ =>
    ⟨⟨X, h hX, hCX⟩, fun Y Z hY hZ => hv Y Z (h' hY) (h' hZ)⟩
  have h3 := Set.ncard_le_ncard h1 (Set.toFinite _)
  have h4 := Set.ncard_le_ncard h2 (Set.toFinite _)
  unfold Majority at hC ⊢
  omega

namespace Run

variable {r : Run V B} {k : Nat}

omit [Finite V] in
theorem Follows.chain (h : r.Follows k) {C D X : B} (hC : C ≤ X) (hD : D ≤ X) : OneChain C D :=
  h.tree C D X hC hD

omit [Finite V] in
theorem view_le {v : V} {s : Nat} (h : r.Follows k) (hv : v ∈ r.awake s) :
    r.view v s ⊆ r.seen v s 5 := Set.union_subset (h.keeps s v hv 3 5 (by omega)) fun _ hx => hx.1

/-- If all voters of a good slot vote for extensions of `C`, everybody sees a majority for `C`. -/
theorem majority_of_all (h : r.Follows k) {s : Nat} (hs : r.Good s) {C : B} (hC : r.AllVoteFor s C)
    {v w : V} (hv : v ∈ r.awake s) {early all : Votes V B} (h2 : r.seen v s 2 ⊆ early)
    {d : Nat} (h6 : all ⊆ r.seen w s d) : Majority early all C := by
  have s1 : r.voters s ⊆ support early all C := fun x hx =>
    ⟨⟨_, h2 (hs.arrive x hx v hv), hC x hx⟩, fun X Y hX hY =>
      ((h.genuine w s d x X (h6 hX)).2 hx).trans ((h.genuine w s d x Y (h6 hY)).2 hx).symm⟩
  have s2 : heard all ⊆ r.voters s ∪ r.others s := fun x ⟨X, hX⟩ => (h.genuine w s d x X (h6 hX)).1
  have h4 := Set.ncard_le_ncard s1 (Set.toFinite _)
  have h5 := Set.ncard_le_ncard s2 (Set.toFinite _)
  have h7 := Set.ncard_union_le (r.voters s) (r.others s)
  have h8 := hs.majority
  unfold Majority
  omega

theorem result_of_all (h : r.Follows k) {s : Nat} (hs : r.Good s) {C : B} (hC : r.AllVoteFor s C)
    {v : V} (hv : v ∈ r.awake s) : ∃ R, r.result v s = some R ∧ C ≤ R :=
  (h.results s v hv C).1 (majority_of_all h hs hC hv subset_rfl (w := v) subset_rfl)

omit [Finite V] in
theorem awake_of_result (h : r.Follows k) {s : Nat} {v : V} {R : B} (hR : r.result v s = some R) :
    v ∈ r.awake s := by
  by_contra hv
  rw [h.asleep s v hv] at hR
  exact Option.some_ne_none R hR.symm

/-- What a node found in a good slot is a majority in every vote view of the slot. -/
theorem view_majority (h : r.Follows k) {s : Nat} (hs : r.Good s) {v w : V} {R C : B}
    (hR : r.result v s = some R) (hC : C ≤ R) (hw : w ∈ r.awake s) :
    Majority (r.view w s) (r.view w s) C := by
  have hv := awake_of_result h hR
  exact lift ((hs.relay v hv w hw 2 le_rfl (by omega)).trans Set.subset_union_left)
    ((view_le h hw).trans (hs.relay w hw v hv 5 (by omega) le_rfl))
    ((h.results s v hv C).2 ⟨R, hR, hC⟩)

/-- Two results of a good slot are on one chain. -/
theorem results_chain (h : r.Follows k) {s : Nat} (hs : r.Good s) {v w : V} {R R' C D : B}
    (hR : r.result v s = some R) (hR' : r.result w s = some R') (hC : C ≤ R) (hD : D ≤ R') :
    OneChain C D := by
  have hw := awake_of_result h hR'
  obtain ⟨X, h1, h2⟩ := share subset_rfl subset_rfl (view_majority h hs hR hC hw)
    (view_majority h hs hR' hD hw)
  exact h.chain h1 h2

/-- A block that all votes of a good slot extend is on one chain with every result of it. -/
theorem all_result (h : r.Follows k) {s : Nat} (hs : r.Good s) {C D R : B} (hC : r.AllVoteFor s C)
    {v : V} (hR : r.result v s = some R) (hD : D ≤ R) : OneChain C D := by
  obtain ⟨R', hR', hCR⟩ := result_of_all h hs hC (awake_of_result h hR)
  obtain rfl := Option.some.inj (hR'.symm.trans hR)
  exact h.chain hCR hD

/-! ## Voting -/

omit [Finite V] in
/-- A vote extends the locks. -/
theorem vote_locks (h : r.Follows k) {s : Nat} {v : V} (hv : v ∈ r.voters (s + 1)) {X : B}
    (hX : r.Locked k v (s + 1) X) : X ≤ r.vote (s + 1) v := by
  obtain ⟨H, hH, ⟨P, hP, rfl, he⟩ | ⟨-, he⟩⟩ := h.votes s v hv
  · exact he ▸ (hH.aboveLocks X hX).trans (h.onParent _ _ P hP).le
  · exact he ▸ hH.aboveLocks X hX

omit [Finite V] in
/-- A vote extends each block with a majority in the voter's view, unless a lock is against it. -/
theorem vote_majority (h : r.Follows k) {s : Nat} {v : V} (hv : v ∈ r.voters (s + 1)) {C : B}
    (hC : Majority (r.view v s) (r.view v s) C)
    (hX : ∀ X, r.Locked k v (s + 1) X → OneChain C X) : C ≤ r.vote (s + 1) v := by
  obtain ⟨H, hH, ⟨P, hP, rfl, he⟩ | ⟨-, he⟩⟩ := h.votes s v hv
  · exact he ▸ (hH.aboveMajorities C hC hX).trans (h.onParent _ _ P hP).le
  · exact he ▸ hH.aboveMajorities C hC hX

/-- A lock written for slot `j`. -/
def Wrote (r : Run V B) (k : Nat) (v : V) (j : Nat) (X : B) : Prop :=
  k ≤ j + 1 ∧ ∀ i, j < i + k → i ≤ j → ∃ R, r.result v i = some R ∧ X ≤ R

omit [Finite V] [OrderBot B] in
theorem Locked.wrote {v : V} {s : Nat} {X : B} (h : r.Locked k v s X) :
    ∃ j, j + 2 ≤ s ∧ s ≤ j + k ∧ r.Wrote k v j X :=
  let ⟨j, h1, h2, h3, h4⟩ := h
  ⟨j, h1, h2, h3, h4⟩

omit [Finite V] in
/-- **The locks that a node holds are on one chain**, whatever happens: any two of them rest on its
result of a common slot. So a new lock never conflicts with one that is still held. -/
theorem Follows.locks_chain (h : r.Follows k) {v : V} {s : Nat} {X Y : B} (hX : r.Locked k v s X)
    (hY : r.Locked k v s Y) : OneChain X Y := by
  obtain ⟨i, h1, h2, hX⟩ := hX.wrote
  obtain ⟨j, h3, h4, hY⟩ := hY.wrote
  obtain ⟨R, hR, hXR⟩ := hX.2 (min i j) (by omega) (by omega)
  obtain ⟨R', hR', hYR⟩ := hY.2 (min i j) (by omega) (by omega)
  obtain rfl := Option.some.inj (hR.symm.trans hR')
  exact h.chain hXR hYR

omit [OrderBot B] in
/-- The blocks with a majority in one set of votes are finitely many, if every block has finitely
many ancestors: each is an ancestor of a vote of a validator heard only once. -/
theorem finite_majorities (fin : ∀ X : B, {Y | Y ≤ X}.Finite) {early all : Votes V B}
    (h : early ⊆ all) : {C | Majority early all C}.Finite := by
  classical
  refine (Set.finite_iUnion (f := fun v : V => {C | v ∈ support early all C}) fun v => ?_).subset
    fun C hC => ?_
  · by_cases hv : ∃ X, (v, X) ∈ early
    · obtain ⟨X, hX⟩ := hv
      exact (fin X).subset fun C ⟨⟨Y, hY, hCY⟩, hone⟩ => hone Y X (h hY) (h hX) ▸ hCY
    · exact Set.finite_empty.subset fun C ⟨⟨X, hX, _⟩, _⟩ => hv ⟨X, hX⟩
  · obtain ⟨v, hv⟩ : (support early all C).Nonempty := by
      by_contra hn
      have hC : Majority early all C := hC
      rw [Majority, Set.not_nonempty_iff_eq_empty.1 hn, Set.ncard_empty] at hC
      omega
    exact Set.mem_iUnion.2 ⟨v, hv⟩

omit [OrderBot B] in
/-- **A slot always has a result**: if some block has a majority, there is a highest one. -/
theorem result_exists (tree : ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b)
    (fin : ∀ X : B, {Y | Y ≤ X}.Finite) {early all : Votes V B} (h : early ⊆ all) {C : B}
    (hC : Majority early all C) :
    ∃ R, Majority early all R ∧ ∀ D, Majority early all D → D ≤ R := by
  obtain ⟨R, hR⟩ := (finite_majorities fin h).exists_maximal ⟨C, hC⟩
  refine ⟨R, hR.1, fun D hD => ?_⟩
  obtain ⟨X, h1, h2⟩ := share h h hD hR.1
  exact (tree _ _ _ h1 h2).elim id fun h => hR.2 hD h

/-- **A node always has a head**, on real block trees, where every block has finitely many
ancestors. Its locks and votes determine it, so the voting rule can be followed. No rule is
assumed. -/
theorem head_exists (tree : ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b)
    (fin : ∀ X : B, {Y | Y ≤ X}.Finite) (v : V) (s : Nat) (votes : Votes V B) :
    ∃ H, r.Head k v s votes H := by
  let S : Set B := {⊥} ∪ {X | r.Locked k v s X} ∪
    {C | Majority votes votes C ∧ ∀ X, r.Locked k v s X → OneChain C X}
  have hlock : ∀ X Y, r.Locked k v s X → r.Locked k v s Y → OneChain X Y := by
    intro X Y hX hY
    obtain ⟨i, h1, h2, hX⟩ := hX.wrote
    obtain ⟨j, h3, h4, hY⟩ := hY.wrote
    obtain ⟨R, hR, hXR⟩ := hX.2 (min i j) (by omega) (by omega)
    obtain ⟨R', hR', hYR⟩ := hY.2 (min i j) (by omega) (by omega)
    obtain rfl := Option.some.inj (hR.symm.trans hR')
    exact tree _ _ _ hXR hYR
  have hS : S.Finite := by
    refine ((Set.finite_singleton _).union ?_).union ((finite_majorities fin subset_rfl).subset
      fun C hC => hC.1)
    refine ((Set.finite_Iio s).biUnion (t := fun j => {X | ∃ R, r.result v j = some R ∧ X ≤ R})
      fun j _ => ?_).subset fun X hX => ?_
    · rcases r.result v j with _ | R
      · exact Set.finite_empty.subset fun X ⟨R, hR, _⟩ => Option.some_ne_none R hR.symm
      · exact (fin R).subset fun X ⟨R', hR, hX⟩ => Option.some.inj hR ▸ hX
    · obtain ⟨j, h1, h2, hw⟩ := Locked.wrote hX
      exact Set.mem_biUnion (Set.mem_Iio.2 (by omega : j < s)) (hw.2 j (by omega) le_rfl)
  obtain ⟨H, hH⟩ := hS.exists_maximal ⟨⊥, Or.inl (Or.inl rfl)⟩
  have top : ∀ X ∈ S, OneChain X H → X ≤ H := fun X hX h => h.elim id fun h => hH.2 hX h
  refine ⟨H, fun X hX => top X (Or.inl (Or.inr hX)) ?_, fun C hC hl => top C (Or.inr ⟨hC, hl⟩) ?_,
    ?_⟩
  · rcases hH.1 with (rfl | h) | h
    · exact Or.inr bot_le
    · exact hlock X H hX h
    · exact (h.2 X hX).symm
  · rcases hH.1 with (rfl | h) | h
    · exact Or.inr bot_le
    · exact hl H h
    · obtain ⟨X, h1, h2⟩ := share subset_rfl subset_rfl hC h.1
      exact tree _ _ _ h1 h2
  · exact hH.1.elim (fun h => h.elim Or.inl fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h.1)

omit [Finite V] in
/-- **It has only one head.** -/
theorem head_unique {v : V} {s : Nat} {votes : Votes V B} {H H' : B}
    (h : r.Head k v s votes H) (h' : r.Head k v s votes H') : H = H' := by
  have key : ∀ {H H' : B}, r.Head k v s votes H → r.Head k v s votes H' → H ≤ H' := by
    intro H H' h h'
    rcases h.isOne with rfl | hl | hm
    · exact bot_le
    · exact h'.aboveLocks H hl
    · exact h'.aboveMajorities H hm fun X hX => Or.inr (h.aboveLocks X hX)
  exact (key h h').antisymm (key h' h)

/-- **All votes after a lock extend it**, once locks from before slot `g` have expired. -/
theorem lock_followed (h : r.Follows k) (hk : 1 ≤ k) {g j s : Nat}
    (hs : ∀ i, g ≤ i → i < s → r.Good i) (hg : g + k ≤ j + 1) (hjs : j < s) {u : V} {X : B}
    (hX : r.Wrote k u j X) : r.AllVoteFor s X := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hgt := hs t (by omega) (by omega)
  intro v hv
  have hvt := h.joined t hv
  refine vote_majority h hv ?_ fun M hM => ?_
  · rcases Nat.lt_or_ge j t with hjt | hjt
    · exact majority_of_all h hgt (ih t (by omega) (fun i h1 h2 => hs i h1 (by omega)) hjt) hvt
        ((h.keeps t v hvt 2 3 (by omega)).trans Set.subset_union_left) (view_le h hvt)
    · obtain rfl : j = t := by omega
      obtain ⟨R, hR, hXR⟩ := hX.2 j (by omega) le_rfl
      exact view_majority h hgt hR hXR hvt
  · obtain ⟨i, h1, h2, hw⟩ := hM.wrote
    obtain ⟨R, hR, hMR⟩ := hw.2 i (by omega) le_rfl
    rcases Nat.lt_or_ge j i with hji | hij
    · exact all_result h (hs i (by omega) (by omega))
        (ih i (by omega) (fun i' h1 h2 => hs i' h1 (by omega)) hji) hR hMR
    · obtain ⟨R', hR', hXR⟩ := hX.2 i (by omega) hij
      exact results_chain h (hs i (by omega) (by omega)) hR' hR hXR hMR

/-- **All votes after a confirmation extend it**, under the same condition on every lock that a
voter can hold then. -/
theorem confirm_followed (h : r.Follows k) {g s s' : Nat} (hs : ∀ i, g ≤ i → i < s' → r.Good i)
    (hgs : g ≤ s) (hg : g = 0 ∨ g + 2 * k ≤ s + 2) (hss : s < s') {u : V} {R C : B}
    (hR : r.result u s = some R) (hC : C ≤ R) : r.AllVoteFor s' C := by
  induction s' using Nat.strong_induction_on with
  | _ s' ih =>
  obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
  have hgt := hs t (by omega) (by omega)
  intro v hv
  have hvt := h.joined t hv
  refine vote_majority h hv ?_ fun M hM => ?_
  · rcases Nat.lt_or_ge s t with hst | hst
    · exact majority_of_all h hgt (ih t (by omega) (fun i h1 h2 => hs i h1 (by omega)) hst) hvt
        ((h.keeps t v hvt 2 3 (by omega)).trans Set.subset_union_left) (view_le h hvt)
    · obtain rfl : s = t := by omega
      exact view_majority h hgt hR hC hvt
  · obtain ⟨i, h1, h2, hw⟩ := hM.wrote
    obtain ⟨R', hR', hMR⟩ := hw.2 i (by omega) le_rfl
    have h3 := hw.1
    rcases Nat.lt_trichotomy s i with hsi | rfl | his
    · exact all_result h (hs i (by omega) (by omega))
        (ih i (by omega) (fun i' h1 h2 => hs i' h1 (by omega)) hsi) hR' hMR
    · exact results_chain h (hs s (by omega) (by omega)) hR hR' hC hMR
    · exact (all_result h (hs s (by omega) (by omega)) (lock_followed h (by omega) (g := g)
        (fun i' h1 h2 => hs i' h1 (by omega)) (by omega) his hw) hR hC).symm

omit [Finite V] [PartialOrder B] [OrderBot B] in
theorem Good.voter {s : Nat} (h : r.Good s) : ∃ v, v ∈ r.voters s :=
  Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt ((Nat.zero_le _).trans_lt h.majority))

/-- **Safety, and recovery after an outage.** -/
theorem safe (h : r.Follows k) : r.Safe k := by
  intro g s v C ⟨hs, hgs, hg⟩ ⟨⟨R, hR, hC⟩, _⟩
  have key : ∀ {s s' : Nat} {v v' : V} {C C' R R' : B}, r.Settled k g s → s ≤ s' →
      r.result v s = some R → C ≤ R → r.result v' s' = some R' → C' ≤ R' → OneChain C C' := by
    intro s s' v v' C C' R R' ⟨hs, hgs, hg⟩ hle hR hC hR' hC'
    rcases hle.lt_or_eq with hlt | rfl
    · exact all_result h (hs s' (by omega))
        (confirm_followed h (fun i h1 _ => hs i h1) hgs hg hlt hR hC) hR' hC'
    · exact results_chain h (hs s hgs) hR hR' hC hC'
  have all : ∀ s' > s, r.AllVoteFor s' C := fun s' hss =>
    confirm_followed h (fun i h1 _ => hs i h1) hgs hg hss hR hC
  refine ⟨all, fun s' hss w hw => ⟨result_of_all h (hs s' (by omega)) (all s' hss) hw,
    fun X hX => ?_⟩, ?_⟩
  · obtain ⟨j, h1, h2, hw⟩ := hX.wrote
    have h3 := hw.1
    obtain ⟨x, hx⟩ := (hs s' (by omega)).voter
    exact h.chain (all s' hss x hx) (lock_followed h (by omega) (g := g) (fun i h1 _ => hs i h1)
      (by omega) (by omega) hw x hx)
  intro s' v' C' hs' ⟨⟨R', hR', hC'⟩, _⟩
  rcases le_total s s' with hle | hle
  · exact key ⟨hs, hgs, hg⟩ hle hR hC hR' hC'
  · exact (key hs' hle hR' hC' hR hC).symm

/-- **Progress.** The voters and the honest proposer have the same votes, and every lock that one of
them holds has a majority in these votes. So they have the same head. -/
theorem live (h : r.Follows k) : r.Live k := by
  intro g s p P ⟨hs, hgs, hg⟩ hl v hv
  obtain ⟨hp, hD, hH, -⟩ : p ∈ r.awake s ∧ P.votes = r.seen p s 4 ∧
      r.Head k p (s + 1) P.votes P.parent ∧ True :=
    let ⟨a, b, c⟩ := h.proposes s p P hl; ⟨a, b, c, trivial⟩
  rw [hD] at hH
  have hgood := hs s hgs
  -- a lock held in a slot `t + 1` is followed in slot `t`
  have followed : ∀ {t : Nat} {w : V} {X : B}, s ≤ t → r.Locked k w (t + 1) X →
      r.AllVoteFor t X := by
    intro t w X hst hX
    obtain ⟨j, h1, h2, hw⟩ := hX.wrote
    have h3 := hw.1
    exact lock_followed h (by omega) (g := g) (fun i h1 _ => hs i h1) (by omega) (by omega) hw
  have lockMaj : ∀ {w : V} {X : B}, r.Locked k w (s + 1) X →
      Majority (r.seen p s 4) (r.seen p s 4) X := fun hX =>
    majority_of_all h hgood (followed le_rfl hX) hp (h.keeps s p hp 2 4 (by omega)) subset_rfl
  have headMaj : ∀ {w : V} {H : B}, r.Head k w (s + 1) (r.seen p s 4) H →
      H = ⊥ ∨ Majority (r.seen p s 4) (r.seen p s 4) H := fun hH =>
    hH.isOne.imp_right fun h => h.elim lockMaj id
  have headLe : ∀ {w w' : V} {H H' : B}, r.Head k w (s + 1) (r.seen p s 4) H →
      r.Head k w' (s + 1) (r.seen p s 4) H' → H ≤ H' := by
    intro w w' H H' h1 h2
    rcases headMaj h1 with rfl | hm
    · exact bot_le
    · refine h2.aboveMajorities H hm fun X hX => ?_
      obtain ⟨Y, h3, h4⟩ := share subset_rfl subset_rfl hm (lockMaj hX)
      exact h.chain h3 h4
  have all : r.AllVoteFor (s + 1) P.block := by
    intro w hw
    have hws := h.joined s hw
    have hrec := hgood.proposal p P hl w hws
    have hview : r.view w s = r.seen p s 4 := by
      have h34 := hgood.relay w hws p hp 3 (by omega) (by omega)
      refine (Set.union_subset h34 ?_).antisymm fun x hx =>
        Or.inr ⟨hgood.relay p hp w hws 4 (by omega) (by omega) hx, P, hrec, hD ▸ hx⟩
      rintro x ⟨-, P', hP', hx⟩
      obtain rfl := Option.some.inj (hrec.symm.trans hP')
      exact hD ▸ hx
    obtain ⟨H, hw', hv⟩ := h.votes s w hw
    rw [hview] at hw'
    have hHP := (headLe hH hw').antisymm (headLe hw' hH)
    rcases hv with ⟨P', hP', -, he⟩ | ⟨hne, -⟩
    · obtain rfl := Option.some.inj (hrec.symm.trans hP')
      exact he.ge
    · exact absurd hHP (hne P hrec)
  refine ⟨result_of_all h (hs _ (by omega)) all hv, fun X hX => ?_⟩
  obtain ⟨w, hw⟩ := (hs (s + 1) (by omega)).voter
  exact h.chain (all w hw) (followed (by omega) hX w hw)

/-! ## Outages -/

section Outage

variable {m e s : Nat} {v : V} {C : B}

/-- **Every lock ever written is on one chain with `C`**, if the votes up to then extend `C`: the
`k` results that a lock rests on include one of a good slot, because an outage is shorter. -/
theorem lock_chain (h : r.Follows k) (O : r.Outage k m e) (hsm : s + 1 ≤ m) {j : Nat} (hk : 1 ≤ k)
    (hall : ∀ i, s < i → i ≤ max j (s + 1) → r.AllVoteFor i C) {u : V} {X : B}
    (hX : r.Wrote k u j X) : OneChain C X := by
  have h1 := O.short
  have at_ : ∀ i, s < i → i ≤ j → j < i + k → r.Good i → OneChain C X := fun i h2 h3 h4 hi =>
    let ⟨_, hR, hXR⟩ := hX.2 i h4 h3
    all_result h hi (hall i h2 (by omega)) hR hXR
  rcases Nat.lt_or_ge s j with hsj | hjs
  · rcases Nat.lt_or_ge j m with hjm | hmj
    · exact at_ j hsj le_rfl (by omega) (O.before j hjm.le)
    · rcases Nat.lt_or_ge j e with hje | hej
      · exact at_ m (by omega) hmj (by omega) (O.before m le_rfl)
      · exact at_ j hsj le_rfl (by omega) (O.after j hej)
  · obtain ⟨w, hw⟩ := (O.before (s + 1) hsm).voter
    have h3 := hX.1
    exact h.chain (hall (s + 1) (by omega) (by omega) w hw) (lock_followed h hk (g := 0)
      (fun i _ hi => O.before i (by omega)) (by omega) (by omega) hX w hw)

/-- A node that was awake before the outage holds a lock on `C` in it. -/
theorem locked_in (h : r.Follows k) (O : r.Outage k m e) (hsm : s + k + 1 ≤ m)
    (hall : ∀ i, s < i → i ≤ m → r.AllVoteFor i C) {w : V}
    (hw : ∀ i, m ≤ i + k → i ≤ m → w ∈ r.awake i) {s' : Nat} (h1 : m + 2 ≤ s') (h2 : s' ≤ e) :
    r.Locked k w s' C := by
  have h3 := O.short
  exact ⟨m, h1, by omega, by omega, fun i h4 h5 =>
    result_of_all h (O.before i h5) (hall i (by omega) h5) (hw i (by omega) h5)⟩

/-- **All votes after the confirmation extend it, also those cast in the outage.** -/
theorem outage_votes (h : r.Follows k) (O : r.Outage k m e) (hsm : s + k + 1 ≤ m)
    (hC : r.Confirms k v s C) {s' : Nat} (hs' : s < s') : r.AllVoteFor s' C := by
  obtain ⟨⟨R, hR, hCR⟩, -⟩ := hC
  have h0 := O.short
  have early : ∀ i, s < i → i ≤ m + 1 → r.AllVoteFor i C := fun i h1 h2 =>
    confirm_followed h (g := 0) (fun i' _ h3 => O.before i' (by omega)) (by omega) (Or.inl rfl) h1
      hR hCR
  induction s' using Nat.strong_induction_on with
  | _ s' ih =>
  rcases Nat.lt_or_ge (m + 1) s' with hm | hm
  swap
  · exact early s' hs' hm
  obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
  intro w hw
  rcases Nat.lt_or_ge e (t + 1) with he | he
  · have hwt := h.joined t hw
    refine vote_majority h hw (majority_of_all h (O.after t (by omega)) (ih t (by omega) (by omega))
      hwt ((h.keeps t w hwt 2 3 (by omega)).trans Set.subset_union_left) (view_le h hwt))
      fun X hX => ?_
    obtain ⟨j, h1, h2, hX⟩ := hX.wrote
    exact lock_chain h O (by omega) (by omega) (fun i h3 h4 => ih i (by omega) h3) hX
  · exact vote_locks h hw (locked_in h O hsm (fun i h1 h2 => early i h1 (by omega))
      (O.stayed (t + 1) (by omega) he w hw) (by omega) he)

/-- **The output survives an outage.** -/
theorem survives (h : r.Follows k) : r.Survives k := by
  intro m e v s C O hsm hC
  have h0 := O.short
  have all : ∀ s' > s, r.AllVoteFor s' C := fun _ hs' => outage_votes h O hsm hC hs'
  refine ⟨all, fun s' hs' w hw => ⟨result_of_all h (O.after s' hs') (all s' (by omega)) hw,
    fun X hX => ?_⟩, fun w hw s' h1 h2 D hD => ?_⟩
  · obtain ⟨j, h1, h2, hX⟩ := hX.wrote
    exact lock_chain h O (by omega) (by omega) (fun i h3 _ => all i h3) hX
  · exact (hD.2 C (locked_in h O hsm (fun i h3 _ => all i h3) hw (by omega) (by omega))).symm

end Outage

end Run

/-! ## Finality -/

namespace Finality

variable {f : Finality V B}

omit [OrderBot B] in
/-- **Accountable safety.** -/
theorem accountable (h : f.Rules) : f.Accountable := by
  intro b b' p p' hb hb' hne
  wlog hle : p.1 ≤ p'.1 generalizing b b' p p'
  · exact this b' b p' p hb' hb (fun h => hne h.symm) (Nat.le_of_not_le hle)
  obtain ⟨h1, -, -, -, hq⟩ := h.finalize b p.1 p.2 hb
  obtain ⟨-, hlt, hT', -, -⟩ := h.finalize b' p'.1 p'.2 hb'
  obtain ⟨T, hT, hq'⟩ := h.leave b' p.1 h1 (hle.trans_lt hlt)
  have hd : p.2 ≠ T := fun e => hne (h.tree _ _ _ (e ▸ hT) hT')
  have hsub : {v | (v, p) ∈ f.finalizing b} ∩ {v | (v, (p.1, T)) ∈ f.leaving b'} ⊆
      {v | f.Offends v} := fun v hv => ⟨b, b', p.1, p.2, T, hd, hv.1, hv.2⟩
  have h2 := Set.ncard_union_add_ncard_inter {v | (v, p) ∈ f.finalizing b}
    {v | (v, (p.1, T)) ∈ f.leaving b'}
  have h3 := Set.ncard_le_card ({v | (v, p) ∈ f.finalizing b} ∪ {v | (v, (p.1, T)) ∈ f.leaving b'})
  have h4 := Set.ncard_le_ncard hsub (Set.toFinite _)
  unfold TwoThirds at hq hq'
  change 2 * Nat.card V ≤ 3 * {v | (v, p) ∈ f.finalizing b}.ncard at hq
  omega

/-- **Finality never leaves the confirmed chain.** -/
theorem agrees (h : f.Rules) {r : Run V B} {k : Nat} (hr : r.Follows k) : f.Agrees r k := by
  intro honest hl hcard m e v s C O hsm hC b p hb
  have hq := (h.finalize b p.1 p.2 hb).2.2.2.1
  obtain ⟨u, hu, huh⟩ : ∃ u, (u, p) ∈ f.leaving b ∧ u ∈ honest := by
    by_contra hn
    push Not at hn
    have := Set.ncard_le_ncard (s := {v | (v, p) ∈ f.leaving b}) (t := honestᶜ) hn (Set.toFinite _)
    unfold TwoThirds at hq
    change 2 * Nat.card V ≤ 3 * {v | (v, p) ∈ f.leaving b}.ncard at hq
    omega
  obtain ⟨t, ht⟩ := hl b p.1 p.2 u huh hu
  obtain ⟨j, h1, h2, hX⟩ := ht.wrote
  exact Run.lock_chain hr O (by omega) (by omega)
    (fun i h3 _ => Run.outage_votes hr O hsm hC h3) hX

end Finality

end Consensus.Goldilocks.Test.Paper
end
