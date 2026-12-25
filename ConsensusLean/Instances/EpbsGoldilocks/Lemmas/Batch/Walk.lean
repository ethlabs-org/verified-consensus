module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks

/-! # A head walk that follows a supported candidate

The slot-`(s+1)` comparability step of G4(b): a walk started on the line of the candidate
`b` reaches `b` when every split on the way selects the status `b`'s ancestry binds and every
descent selects the child towards `b`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat} {Φ : Frame n}

/-- The refined rank of a PENDING node is even. -/
theorem rank_pending_even (x : Beacon n) :
    2 ∣ Confirmation.rank Φ ⟨x.root, .pending⟩ := by
  unfold Confirmation.rank
  simp

/-- The first beacon edge out of a node below a node of another root. -/
theorem extends_child (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {B : Beacon n}
    (hB : B ∈ Φ.tree) {i : Status} {y : Node} (h : Extends Φ ⟨B.root, i⟩ y)
    (hne : y.root ≠ B.root) :
    ∃ st C, C ∈ Φ.tree ∧ ChildBinds B C st ∧ (i = .pending ∨ i = st) ∧
      Extends Φ ⟨C.root, .pending⟩ y := by
  rcases h.cases_head with h | ⟨c, hc, hcy⟩
  · exact (hne (by rw [← h])).elim
  obtain ⟨A, hA, hAr, hc⟩ := hc
  obtain rfl := hRoot hA hB hAr
  rcases hc with ⟨hi, hcr, hcs⟩ | ⟨hcp, C, hC, hCr, hbind⟩
  · -- a status edge, then a child edge
    rcases hcy.cases_head with h | ⟨d, hd, hdy⟩
    · exact (hne (by rw [← h, hcr])).elim
    obtain ⟨A', hA', hA'r, hd⟩ := hd
    have : A' = A := hRoot hA' hA (hA'r.trans hcr)
    subst this
    rcases hd with ⟨hp, -, -⟩ | ⟨hdp, C, hC, hCr, hbind⟩
    · exact (hcs hp).elim
    refine ⟨c.status, C, hC, hbind, Or.inl hi, ?_⟩
    have hd' : d = ⟨C.root, .pending⟩ := by
      cases d; simp only [Node.mk.injEq]; exact ⟨hCr.symm, hdp⟩
    exact hd' ▸ hdy
  · refine ⟨i, C, hC, hbind, Or.inr rfl, ?_⟩
    have hc' : c = ⟨C.root, .pending⟩ := by
      cases c; simp only [Node.mk.injEq]; exact ⟨hCr.symm, hcp⟩
    exact hc' ▸ hcy

/-- A path out of a split never returns to the same beacon. -/
theorem split_exclusive (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {B : Beacon n}
    (hB : B ∈ Φ.tree) {s₁ s₂ : Status} (h₁ : s₁ ≠ .pending) {y : Node}
    (hy₁ : Extends Φ ⟨B.root, s₁⟩ y) (hy₂ : Extends Φ ⟨B.root, s₂⟩ y) (h₂ : s₂ ≠ .pending) :
    s₁ = s₂ := by
  have key : ∀ {u v : Status}, u ≠ .pending → Extends Φ ⟨B.root, u⟩ ⟨B.root, v⟩ → u = v := by
    intro u v hu h
    rcases h.cases_head with h | ⟨c, hc, hcy⟩
    · simp only [Node.mk.injEq] at h; exact h.2
    obtain ⟨A, hA, hAr, hc⟩ := hc
    obtain rfl := hRoot hA hB hAr
    rcases hc with ⟨hp, -, -⟩ | ⟨hcp, C, hC, hCr, hbind⟩
    · exact (hu hp).elim
    obtain ⟨X, hX, hXr, hle⟩ := slot_le_of_extends hRoot hcy hC hCr
    obtain rfl := hRoot hX hA hXr
    exact (Nat.lt_irrefl _ (lt_of_lt_of_le hbind.2.1 hle)).elim
  rcases extends_total hRoot hy₁ hy₂ with h | h
  · exact key h₁ h
  · exact (key h₂ h).symm

/-- Two children of one split on the same line are equal. -/
theorem child_unique (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {B C D : Beacon n}
    (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree) (hD : D ∈ Φ.tree) {st₁ st₂ : Status}
    (hBC : ChildBinds B C st₁) (hBD : ChildBinds B D st₂) {y : Node}
    (hCy : Extends Φ ⟨C.root, .pending⟩ y) (hDy : Extends Φ ⟨D.root, .pending⟩ y) : C = D := by
  have key : ∀ {X Y : Beacon n} {u v : Status}, X ∈ Φ.tree → Y ∈ Φ.tree → ChildBinds B X u →
      ChildBinds B Y v → Extends Φ ⟨X.root, .pending⟩ ⟨Y.root, .pending⟩ → X = Y := by
    intro X Y u v hX hY hBX hBY h
    rcases h.cases_tail with h | ⟨c, hc, hcY⟩
    · simp only [Node.mk.injEq] at h; exact hRoot hX hY h.1.symm
    obtain ⟨A, hA, hAr, hcY⟩ := hcY
    rcases hcY with ⟨-, -, hne⟩ | ⟨-, Y', hY', hY'r, hbind⟩
    · exact (hne rfl).elim
    obtain rfl := hRoot hY' hY hY'r
    have hAB : A = B := hRoot hA hB (Option.some.inj (hbind.1.symm.trans hBY.1))
    subst hAB
    obtain ⟨Z, hZ, hZr, hle⟩ := slot_le_of_extends hRoot hc hX rfl
    obtain rfl := hRoot hZ hA (hZr.trans hAr.symm)
    exact (Nat.lt_irrefl _ (lt_of_lt_of_le hBX.2.1 hle)).elim
  rcases extends_total hRoot hCy hDy with h | h
  · exact key hC hD hBC hBD h
  · exact (key hD hC hBD hBC h).symm

/-- **A walk follows the line of a candidate.** A walk from a node after `x₀`, on the line to
`⟨Q, PENDING⟩`, reaches whatever every walk from `⟨Q, PENDING⟩` reaches, when at each split of the
line it selects the status and the child towards `Q`. The splits before a checkpoint `c` of the
line need no premise if the walk is known to reach `c`. -/
theorem headWalk_reaches_of_steps (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a : Node} {s : Nat}
    {H V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {Q : Beacon n} (hQ : Q ∈ Φ.tree) {x₀ c z : Node}
    (hc : Extends Φ c ⟨Q.root, .pending⟩)
    (hEnd : ∀ k, Extends Φ z (headWalk Φ a s H P V dom held id k Q .pending))
    (hStep : ∀ B C st, B ∈ Φ.tree → C ∈ Φ.tree → ChildBinds B C st →
      Extends Φ x₀ ⟨B.root, st⟩ → Extends Φ c ⟨B.root, st⟩ →
      Extends Φ ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      let score (D : Beacon n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
      let gate (D : Beacon n) := B ∉ Φ.viableHeads ∨ D.slot = s ∨ V.participants.card < 2 * score D
      (x₀ ≠ ⟨B.root, st⟩ → chooseStatus Φ a s B H (P B) dom held id V = st) ∧
      (dom ⟨C.root, .pending⟩ ∧ gate C) ∧
      ∀ D ∈ Φ.tree, ChildBinds B D st → dom ⟨D.root, .pending⟩ → gate D →
        score D < score C ∨ (score D = score C ∧ D.root ≤ C.root))
    (fuel : Nat) (B : Beacon n) (i : Status) (hB : B ∈ Φ.tree) (hPrefix : Extends Φ x₀ ⟨B.root, i⟩)
    (hpath : Extends Φ ⟨B.root, i⟩ ⟨Q.root, .pending⟩)
    (hfuel : Confirmation.rank Φ ⟨Q.root, .pending⟩ ≤ Confirmation.rank Φ ⟨B.root, i⟩ + 2 * fuel)
    (hReach : Extends Φ c (headWalk Φ a s H P V dom held id fuel B i)) :
    Extends Φ z (headWalk Φ a s H P V dom held id fuel B i) := by
  classical
  induction fuel generalizing B i with
  | zero =>
    by_cases he : (⟨B.root, i⟩ : Node) = ⟨Q.root, .pending⟩
    · obtain ⟨hr, rfl⟩ := (Node.mk.injEq ..).mp he
      exact hRoot hB hQ hr ▸ hEnd 0
    · have := rank_lt_of_extends hTree hRoot hpath he
      omega
  | succ k ih =>
    by_cases hr : Q.root = B.root
    · obtain rfl := hRoot hQ hB hr
      by_cases hi : i = .pending
      · exact hi ▸ hEnd _
      · exact (hi (congrArg Node.status (extends_antisymm hTree hRoot hpath
          (.single ⟨Q, hQ, rfl, Or.inl ⟨rfl, rfl, hi⟩⟩)))).elim
    obtain ⟨st, C, hC, hbind, hist, hCQ⟩ := extends_child hRoot hB hpath hr
    have hst : st ≠ .pending := fun h => by rw [h] at hbind; exact hbind.2.2
    have hBi : Extends Φ ⟨B.root, i⟩ ⟨B.root, st⟩ :=
      split_extends hB _ _ fun h => (hist.resolve_left h).symm
    have hBC : Extends Φ ⟨B.root, st⟩ ⟨C.root, .pending⟩ :=
      .single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩
    -- the child's PENDING node is at least one rank above the split, and PENDING ranks are even
    have next := ih C .pending hC (hPrefix.trans (hBi.trans hBC)) hCQ (by
      have h₁ := rank_lt_of_extends hTree hRoot hBC fun h => hst (congrArg Node.status h)
      have h₂ : Confirmation.rank Φ ⟨B.root, i⟩ ≤ Confirmation.rank Φ ⟨B.root, st⟩ := by
        by_cases h : (⟨B.root, i⟩ : Node) = ⟨B.root, st⟩
        · rw [h]
        · exact (rank_lt_of_extends hTree hRoot hBi h).le
      have h₃ := rank_pending_even (Φ := Φ) Q
      have h₄ := rank_pending_even (Φ := Φ) C
      omega)
    by_cases hReplay : Extends Φ c ⟨B.root, st⟩
    swap
    · -- before the checkpoint the walk must take the child towards it
      have hCc : Extends Φ ⟨C.root, .pending⟩ c := by
        have hBc := (extends_total hRoot hc (hBC.trans hCQ)).resolve_left hReplay
        rcases hBc.cases_head with he | ⟨x, ⟨D, hD, hDr, hs | ⟨hx, E, hE, hEr, hDE⟩⟩, hxc⟩
        · exact (hReplay (he ▸ .refl)).elim
        · exact (hst hs.1).elim
        · obtain rfl := hRoot hD hB hDr
          obtain rfl : x = ⟨E.root, .pending⟩ := (Node.mk.injEq ..).mpr ⟨hEr.symm, hx⟩
          exact child_unique hRoot hB hE hC hDE hbind (hxc.trans hc) hCQ ▸ hxc
      revert hReach
      rw [headWalk]
      dsimp only
      generalize (if i = .pending then chooseStatus Φ a s B H (P B) dom held id V else i) = actual
      split
      · rename_i h
        intro hReach
        have hE := h.choose_spec.1
        have he := child_unique hRoot hB hE.1 hC hE.2.2.1 hbind
          (headWalk_extends a s H V P dom held k h.choose .pending hE.1) (hCc.trans hReach)
        rw [he] at hReach ⊢
        exact next hReach
      · intro hReach
        obtain ⟨D, hD, hDr, hCD⟩ := slot_le_of_extends hRoot (hCc.trans hReach) hC rfl
        exact (hbind.2.1.not_ge ((hRoot hD hB hDr) ▸ hCD)).elim
    obtain ⟨hStatus, ⟨hDom, hGate⟩, hBest⟩ :=
      hStep B C st hB hC hbind (hPrefix.trans hBi) hReplay hCQ
    have hsel : (if i = .pending then chooseStatus Φ a s B H (P B) dom held id V else i) = st := by
      by_cases hi : i = .pending
      · rw [ite_eq_left hi]
        refine hStatus fun he => hst ?_
        exact (congrArg Node.status (extends_antisymm hTree hRoot hBi (he ▸ hPrefix))).symm.trans hi
      · rw [ite_eq_right hi, hist.resolve_left hi]
    let score (D : Beacon n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
    let eligible (D : Beacon n) := D ∈ Φ.tree ∧ dom ⟨D.root, .pending⟩ ∧ ChildBinds B D st ∧
      (B ∉ Φ.viableHeads ∨ D.slot = s ∨ V.participants.card < 2 * score D)
    have hCe : eligible C := ⟨hC, hDom, hbind, hGate⟩
    have hex : ∃ X, eligible X ∧ ∀ D, eligible D → score D < score X ∨
        (score D = score X ∧ D.root ≤ X.root) :=
      ⟨C, hCe, fun D hD => hBest D hD.1 hD.2.2.1 hD.2.1 hD.2.2.2⟩
    have hXe := hex.choose_spec.1
    have hXC : hex.choose = C := by
      have hCX : score hex.choose < score C ∨ (score hex.choose = score C ∧ _ ≤ C.root) :=
        hBest _ hXe.1 hXe.2.2.1 hXe.2.1 hXe.2.2.2
      exact hRoot hXe.1 hC (by rcases hex.choose_spec.2 C hCe with h | h <;> dsimp only <;> omega)
    revert hReach
    rw [headWalk]
    simp only [hsel]
    let tail := if h : ∃ X, eligible X ∧ ∀ D, eligible D → score D < score X ∨
        (score D = score X ∧ D.root ≤ X.root) then
      headWalk Φ a s H P V dom held id k h.choose .pending else ⟨B.root, st⟩
    change Extends Φ c tail → Extends Φ z tail
    dsimp only [tail]
    rw [dite_eq_left hex, hXC]
    exact next

/-- **The walk reaches the supported candidate.** -/
theorem headWalk_reaches (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a : Node} {s : Nat}
    {H V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {b : Beacon n} (hb : b ∈ Φ.tree)
    (hStatus : ∀ B C st, B ∈ Φ.tree → C ∈ Φ.tree → ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ ⟨b.root, .pending⟩ →
        chooseStatus Φ a s B H (P B) dom held id V = st)
    (hChild : ∀ B C st, B ∈ Φ.tree → C ∈ Φ.tree → ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ ⟨b.root, .pending⟩ →
      (dom ⟨C.root, .pending⟩ ∧ (B ∉ Φ.viableHeads ∨ C.slot = s ∨
        V.participants.card < 2 * V.score (Extends Φ ⟨C.root, .pending⟩) true)) ∧
      ∀ D ∈ Φ.tree, ChildBinds B D st → D ≠ C →
        V.score (Extends Φ ⟨D.root, .pending⟩) true < V.score (Extends Φ ⟨C.root, .pending⟩) true)
    (fuel : Nat) (B : Beacon n) (i : Status) (hB : B ∈ Φ.tree)
    (hpath : Extends Φ ⟨B.root, i⟩ ⟨b.root, .pending⟩)
    (hfuel : Confirmation.rank Φ ⟨b.root, .pending⟩ ≤ Confirmation.rank Φ ⟨B.root, i⟩ + 2 * fuel) :
    Extends Φ ⟨b.root, .pending⟩ (headWalk Φ a s H P V dom held id fuel B i) := by
  refine headWalk_reaches_of_steps hTree hRoot hb (x₀ := ⟨B.root, i⟩) hpath
    (fun _ => headWalk_extends _ _ _ _ _ _ _ _ _ _ hb) ?_ fuel B i hB .refl hpath hfuel
    (headWalk_extends _ _ _ _ _ _ _ _ _ _ hB)
  intro B C st hB hC hbind _ _ hCb
  obtain ⟨hGate, hBest⟩ := hChild B C st hB hC hbind hCb
  refine ⟨fun _ => hStatus B C st hB hC hbind hCb, hGate, fun D hD hBD _ _ => ?_⟩
  by_cases hDC : D = C
  · exact Or.inr ⟨by rw [hDC], by rw [hDC]⟩
  · exact Or.inl (hBest D hD hBD hDC)

namespace AC

variable {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n}

/-- An older split with a majority on one resolved side, and no more on the other, selects it. -/
private theorem chooseStatus_of_majority {a : Node} {s : Nat} {H V : Declaration sp.n Node}
    {p : PtcCount sp.n} {dom : Node → Prop} {held : Envelope sp.n → Prop} {B : Beacon sp.n}
    {st : Status} (hs : B.slot + 1 < s) (hst : st ≠ .pending) (hd : dom ⟨B.root, st⟩)
    (hup : V.participants.card < 2 * V.score (Extends Φ ⟨B.root, st⟩) true)
    (hoff : ∀ u ≠ Status.pending, u ≠ st →
      V.score (Extends Φ ⟨B.root, u⟩) true < V.score (Extends Φ ⟨B.root, st⟩) true) :
    chooseStatus Φ a s B H p dom held id V = st := by
  unfold chooseStatus ForkChoice.olderStatus
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  dsimp only
  cases st with
  | pending => exact (hst rfl).elim
  | full =>
    have he := hoff .empty (by decide) (by decide)
    exact ite_eq_left ⟨⟨hd, Or.inr (by omega)⟩, Or.inr he.le⟩
  | empty =>
    have hf := hoff .full (by decide) (by decide)
    rw [ite_eq_right (fun h => h.2.elim (· hd) (by omega)), ite_eq_left hd]

open Classical in
/-- **A walk under a supermajority reaches its candidate.** More than two thirds of the seats
are signers whose only held vote is resolved and above the node `⟨b, j⟩`, which a voter of a slot
after `b`'s (for a resolved `j`: after the next one) splits towards, and every node at or below
`⟨b, j⟩` is in the walk domain. -/
theorem headWalk_majority (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {a : Node} {s : Nat}
    {H V : Declaration sp.n Node} {P : Beacon sp.n → PtcCount sp.n} {dom : Node → Prop}
    {held : Envelope sp.n → Prop} {b : Beacon sp.n} {j : Status} (hb : b ∈ Φ.tree)
    (hbs : b.slot < s) (hj : j ≠ .pending → b.slot + 1 < s)
    (seats Hn : Finset (Fin sp.n)) (hHs : Hn ⊆ seats) (hFault : 2 * (seats \ Hn).card < seats.card)
    (hPart : V.participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ a ∈ V.held, a.signer = k ∧ a ∈ V.support ∧
      Extends Φ ⟨b.root, j⟩ a.target ∧ ∀ a' ∈ V.held, a'.signer = k → a' = a)
    (hDom : ∀ x, Extends Φ x ⟨b.root, j⟩ → dom x)
    {B : Beacon sp.n} {i : Status} (hB : B ∈ Φ.tree)
    (hpath : Extends Φ ⟨B.root, i⟩ ⟨b.root, .pending⟩) :
    Extends Φ ⟨b.root, j⟩ (headWalk Φ a s H P V dom held id Φ.tree.ncard B i) := by
  have hsd := Finset.card_sdiff_add_card_eq_card hHs
  have hpS := Finset.card_le_card hPart
  have hbj : Extends Φ ⟨b.root, .pending⟩ ⟨b.root, j⟩ := split_extends hb _ _ fun h => (h rfl).elim
  have up {x : Node} (hx : Extends Φ x ⟨b.root, j⟩) : Hn.card ≤ V.score (Extends Φ x) true :=
    (score_bounds_of seats Hn hPart hVotes true).1 fun _ => hx.trans
  -- a node off the line of `⟨b, j⟩` gets only faulty support
  have down {x : Node} (h₁ : ¬ Extends Φ x ⟨b.root, j⟩) (h₂ : ¬ Extends Φ ⟨b.root, j⟩ x) :
      V.score (Extends Φ x) true ≤ (seats \ Hn).card :=
    (score_bounds_of seats Hn hPart hVotes true).2 fun _ hy hxy =>
      (extends_total hRoot hy hxy).elim h₂ h₁
  have split {B : Beacon sp.n} {st : Status} (hB : B ∈ Φ.tree) (hs : B.slot + 1 < s)
      (hst : st ≠ .pending) (hline : Extends Φ ⟨B.root, st⟩ ⟨b.root, j⟩) :
      chooseStatus Φ a s B H (P B) dom held id V = st := by
    have hu := up hline
    refine chooseStatus_of_majority hs hst (hDom _ hline) (by omega) fun u hu' hne => ?_
    have := down (fun h => hne (split_exclusive hRoot hB hu' h hline hst))
      (fun h => hne (split_exclusive hRoot hB hst (hline.trans h) .refl hu').symm)
    omega
  refine headWalk_reaches_of_steps hTree hRoot hb (x₀ := ⟨B.root, i⟩) hpath (fun k => ?_) ?_ _ B i
    hB .refl hpath ?_ (headWalk_extends _ _ _ _ _ _ _ _ _ _ hB)
  · by_cases hp : j = .pending
    · exact hp ▸ headWalk_extends _ _ _ _ _ _ _ _ _ _ hb
    · have hsel := split hb (hj hp) hp .refl
      have he : headWalk Φ a s H P V dom held id k b .pending =
          headWalk Φ a s H P V dom held id k b j := by
        cases k <;> rw [headWalk, headWalk] <;> simp only [hsel, ite_self, ite_true]
      exact he ▸ headWalk_extends _ _ _ _ _ _ _ _ _ _ hb
  · intro B C st hB hC hbind _ _ hCb
    have hCj := hCb.trans hbj
    obtain ⟨X, hX, hXr, hle⟩ := slot_le_of_extends hRoot hCb hC rfl
    obtain rfl := hRoot hX hb hXr
    have hBs := hbind.2.1
    refine ⟨fun _ => split hB (by omega) (fun h => by rw [h] at hbind; exact hbind.2.2)
      (.head ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩ hCj), ?_⟩
    have hs := up hCj
    refine ⟨⟨hDom _ hCj, Or.inr (Or.inr (by dsimp only; omega))⟩, fun D hD hbD _ _ => ?_⟩
    by_cases hDC : D = C
    · exact Or.inr ⟨by rw [hDC], by rw [hDC]⟩
    have := down (fun h => hDC (child_unique hRoot hB hD hC hbD hbind h hCj))
      (fun h => hDC (child_unique hRoot hB hD hC hbD hbind .refl (hCj.trans h)))
    exact Or.inl (by dsimp only; omega)
  · have : {D ∈ Φ.tree | Extends Φ ⟨D.root, .pending⟩ ⟨b.root, .pending⟩}.ncard ≤ Φ.tree.ncard :=
      Set.ncard_le_ncard (fun _ h => h.1) hTree
    simp only [Confirmation.rank, ite_true]
    omega

end AC

end Consensus.EpbsGoldilocks

end
