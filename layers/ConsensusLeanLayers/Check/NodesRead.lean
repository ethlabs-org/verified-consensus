module
public import ConsensusLeanLayers.Check.Backed
public import ConsensusLeanLayers.Check.NodesPaper
public import ConsensusLeanLayers.Check.QuickOutput
public import ConsensusLeanLayers.Check.TodayCallsReads
public import ConsensusLeanLayers.Optimistic.NodesOutput

public section

/-! # What whoever asks a node that confirms early can rely on

Not part of the design and not measured.

`Rounds` says what each settled slot gives on paper. Here this is read at a node between two calls:

* **What fits.** Nothing that a node knows is against a block that is known in the slot (`Kn`): that
  all voted for, or that somebody confirmed early in it or in the next one (`Sure.fits`).
* **Its own locks.** What a node confirmed early it holds a lock on until the slot is counted
  (`own_lock`). -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic.Link

open Chain Finality Framed Node TodayCalls

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {x : Text V B}
  {r : TodayCalls.Run (nodes k c committee x)}

/-- The paper protocol of the run, whose nodes hold early locks from their slot on. -/
noncomputable abbrev Wd (r : TodayCalls.Run (nodes k c committee x)) : Chain.Parts V B := wide k c committee x.rank (TodayCalls.lim r) r.paper.domain (writes r)
/-- Its outcome. -/
noncomputable abbrev Oc (r : TodayCalls.Run (nodes k c committee x)) : Outcome V B := (writes r).outcome (Wd r) r.paper
/-- What is known of a block in slot `n`. -/
abbrev Knows' (r : TodayCalls.Run (nodes k c committee x)) (n : Nat) (C : B) : Prop := Kn (Wd r) (writes r) r.paper n C
abbrev Car (r : TodayCalls.Run (nodes k c committee x)) (n : Nat) (C : B) : Prop := Carried (Wd r) (writes r) r.paper n C

/-- **What the claims about reads need of a run**: its rules, its settled slots on paper, and that finality rules out nothing
that is known in a slot, at a node that knows all that is carried. -/
structure Sure (r : TodayCalls.Run (nodes k c committee x)) (life g h : Nat) (lo : Nat := 0) : Prop where
  valid : ∃ enough, x.Valid enough
  follows : r.Follows
  two : 2 ≤ k ∧ 2 ≤ c
  rounds : Rounds k c committee x.rank (TodayCalls.lim r) r.paper.domain (writes r) r.paper life g h lo
  fits : ∀ s, (Oc r).Settled life g s → ∀ v K, Sane x K → Grows K (r.at v (4 * s + 6)).known → (∀ X, Car r s X → X ∈ K.chains) →
    ∀ D ∈ K.chains, Knows' r s D → (K.limits x.record).Fits D

theorem Sure.tree {r : TodayCalls.Run (nodes k c committee x)} {life g h lo : Nat} (D : Sure r life g h lo) : Tree B := D.valid.choose_spec.rules.tree
theorem Sure.final_le {r : TodayCalls.Run (nodes k c committee x)} {life g h lo : Nat} (D : Sure r life g h lo) {b : B} {p : Nat × B} (hF : x.record.final b = some p) : p.2 ≤ b := (D.valid.choose_spec.rules.finalize b p.1 p.2 hF).2.2.1

/-! ## Finality -/

section
variable {f : Record V B} {K : V → Nat → Known B} {enough : B → Set V → Prop} (hx : x.Valid enough)
  (hr : Runs k c committee x.rank r.paper (x.record.byAll x.justified enough) x.justified r.knows Set.univ (writes r))
include hx hr

/-- **Finality rules out nothing that is on one chain** with all locks and roots of before. -/
theorem fits_under {v : V} {T : Nat} {K : Known B} {D : B} (hs : Sane x K) (hsub : K.chains ⊆ r.paper.has v T) (hD : D ∈ K.chains) (hroot : OneChain D K.root)
    (locks : ∀ u, ∀ t < T, ∀ Y, (writes r).signs (Pq r) r.paper u t Y → OneChain D Y) (roots : ∀ u, ∀ t < T, OneChain D (r.knows u t).root) : (K.limits x.record).Fits D := by
  refine Today.fits_of hx hs hD hroot fun b hb Y _ hq => ?_
  obtain ⟨t, h1, w, h2 | h2⟩ := hr.tied.signed v T b (hsub hb) _ Y v trivial hq
  · exact locks w t h1 Y h2
  · exact one_down hr.chain.tree (roots w t h1) le_rfl h2

end

variable {finals : V → Nat → Set (Nat × B)}

/-- **From a good start.** -/
theorem sure_start (hk : 2 ≤ k) (hc : 2 ≤ c) {enough : B → Set V → Prop} (hx : x.Valid enough) (h : r.Follows) (ha : Assumed r committee finals enough) {honest : Nat → Set V} (hq : NodesBacked r committee honest enough)
    (few : Chain.FewOthers (fun _ A => A.ncard) committee r.others) : Sure r k 0 0 := by
  have := ha.someone
  have runs := (quickNodesRun V B k c committee x r finals _ _ hk hc hx h ha hq).1.toRuns
  have G := given runs few
  have D : Rounds k c committee x.rank (TodayCalls.lim r) r.paper.domain (writes r) r.paper k 0 0 := rounds_start G (notes runs.ruled G)
  refine ⟨⟨_, hx⟩, h, ⟨hk, hc⟩, D, fun s hs v K hK hg _ C hC kn => ?_⟩
  have sl : Slot k c committee x.rank (TodayCalls.lim r) r.paper.domain (writes r) r.paper s := G.slot fun i h => hs.1 i (by omega) h
  have st : ∀ i ≤ s, (Oc r).Settled k 0 i := fun i hi => D.between ⟨fun j h1 h2 => hs.1 j h1 (by omega), le_rfl, Or.inl rfl⟩ hs (Nat.zero_le i) hi
  have one : ∀ {i Y}, i ≤ s → Knows' r i Y → OneChain C Y := fun hi hY => D.kn_one hs (st _ hi) kn hY
  refine fits_under hx runs (T := 4 * s + 6) hK hg.1 hC (one_down G.chain.tree (one le_rfl (D.root_kn hs le_rfl)) le_rfl hg.2) (fun u t ht Y hY => ?_) fun u t ht => one le_rfl (D.root_kn hs (by omega))
  have early : ∀ {j}, j ≤ s + 1 → Quickly (writes r) j Y → OneChain C Y := fun {j} h2 q => by
    rcases Nat.lt_or_ge s j with h4 | h4
    · exact one le_rfl (Or.inr (by rwa [show s + 1 = j by omega]))
    · exact one h4 (Or.inl (Or.inl (Or.inr q)))
  rcases hY with (⟨h2, X, hX, h3⟩ | ⟨h2, y, hy, h3⟩) | ⟨h2, y, hy, h3⟩
  · exact one_down G.chain.tree (one le_rfl (Or.inl (Or.inl (sl.holds_carried (i := (t - 2) / 4) (by omega) (Or.inl hX))))) le_rfl h3
  · exact early (by omega) ⟨u, y, hy, h3⟩
  · exact early (by omega) ⟨u, y, hy, h3⟩

/-- **Where a live lock comes from**, at any moment: from the locks that the node held in this slot or the one before on paper, or
from what it confirmed early in this slot. -/
theorem live_from (hf : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) {v : V} {t i : Nat} {L : Lock B} (hL : L ∈ (nodes k c committee x).keeper.holds (r.within v t i).locks (t / 4)) :
    (∃ s ≤ t / 4, ∃ M ∈ (stk r v s).all, L.block ≤ M.block) ∨ ∃ w ∈ (writes r).all v (t / 4), L.block ≤ w.block := by
  obtain ⟨a, hL, hl⟩ := hL
  have hL : (a, L) ∈ (lks (r.within v t i)).locks := hL
  rcases Nat.lt_or_ge t 2 with h0 | h0
  · rw [within_min, (calls_quiet (r := r) (v := v) (t := t) (Q := False) (by omega) False.elim _ (Nat.min_le_right i _)).1, (lk_first v _ (by omega)).1] at hL
    exact hL.elim
  obtain ⟨s, hs⟩ : ∃ s, s = (t - 2) / 4 := ⟨_, rfl⟩
  by_cases ht : t < 4 * s + 4
  swap
  · have F := slot_from hf (by omega : 1 ≤ k) v s
    have F : From r v s (r.within v t i) := by
      rcases (by omega : t = 4 * s + 4 ∨ t = 4 * s + 5) with rfl | rfl
      · exact F.1 i
      · exact F.2.2 i
    rcases F _ hL (by dsimp only; omega) with h | h
    · exact Or.inl ⟨s, by omega, h⟩
    · exact Or.inr (by rwa [show t / 4 = s + 1 by omega])
  have e : (lks (r.within v t i)).locks = (lk r v (4 * s + 2)).locks := by
    rw [within_min, (calls_quiet (r := r) (v := v) (t := t) (Q := False) (by omega) False.elim _ (Nat.min_le_right i _)).1]
    rcases (by omega : t = 4 * s + 2 ∨ t = 4 * s + 3) with rfl | rfl
    · rfl
    · exact (wait_locks v s).1
  have e4 : t / 4 = s := by omega
  rw [e] at hL
  rw [e4] at hl ⊢
  rcases hl.lt_or_eq with hl | hl
  · exact Or.inl ⟨s, le_rfl, from_start hf (by omega) v s _ hL hl⟩
  rcases s with _ | m
  · rw [(lk_first v _ le_rfl).1] at hL; exact hL.elim
  have Rl := (until_count hf (fit hf (by omega) v m)).1
  have old : ∀ {a} {M : Lock B}, (a, M) ∈ (lks (r.within v (4 * m + 5) (len r v (4 * m + 5)))).locks → m < M.last → L.block ≤ M.block →
      (∃ s ≤ m + 1, ∃ M ∈ (stk r v s).all, L.block ≤ M.block) ∨ ∃ w ∈ (writes r).all v (m + 1), L.block ≤ w.block := fun h1 h2 hY => by
    obtain (h3 | h3) | h3 := (Rl.all _).2 ⟨⟨_, h1⟩, h2⟩
    · obtain ⟨N, hN, h4, -⟩ := writes_older _ h3
      obtain ⟨N', hN', h5, -⟩ := after_older N hN
      exact Or.inl ⟨m, m.le_succ, N', Or.inl (Or.inl hN'), hY.trans (h4.trans h5)⟩
    · obtain ⟨N, hN, h4, -⟩ := count_recent _ h3
      exact Or.inl ⟨m, m.le_succ, N, Or.inl (Or.inr hN), hY.trans h4⟩
    · obtain ⟨w, hw, h4, -⟩ := count_new _ h3
      exact Or.inr ⟨w, hw, hY.trans h4⟩
  have e6 : 4 * (m + 1) + 2 = 4 * m + 6 := by omega
  rw [e6] at hL
  rcases state_succ (r := r) v (4 * m + 5) with ⟨hu, e⟩ | ⟨-, e⟩
  swap
  · change (a, L) ∈ (lks (r.state v (4 * m + 5 + 1))).locks at hL
    rw [e] at hL; exact old hL (by omega) le_rfl
  by_cases hj : (r.within v (4 * m + 5) (len r v (4 * m + 5))).Joined (4 * m + 5 + 1)
  swap
  · change (a, L) ∈ (lks (r.state v (4 * m + 5 + 1))).locks at hL
    rw [e, show (r.within v (4 * m + 5) (len r v (4 * m + 5))).act (4 * m + 5 + 1) = _ from ite_eq_right hj] at hL; exact old hL (by omega) le_rfl
  have hu := joined_up hf hu hj
  rw [show (4 * m + 5 + 1) / 4 - 1 = m by omega, show 4 * m + 5 + 1 - 4 * m = 6 by omega] at hu
  rcases h0 : r.paper.result v m with _ | R'
  · have e : (lk r v (4 * m + 6)).locks = _ := (congrArg LockState.locks (count_write hf hu)).trans (ite_eq_left h0)
    rw [e] at hL
    exact old hL (by omega) le_rfl
  · rcases (count_from hf hk hc hu h0).2 (a, L) hL with ⟨M, h1, h2, e⟩ | ⟨-, h1⟩
    · refine old h1 (by omega) ?_
      rw [show L = _ from e]; exact pull_le.1
    · dsimp only at h1; omega

/-- So a lock on a high block by 3 delays into slot `a` renews the chain on paper, and so does an early confirmation of one. -/
theorem renewal_from {H a : Nat} {enough : B → Set V → Prop} (hf : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) (grows : ∀ X Y : B, X ≤ Y → x.record.height X ≤ x.record.height Y) (h : (∃ v, ∃ t ≤ 4 * a + 3, ∃ i, ∃ L ∈ (nodes k c committee x).keeper.holds (r.within v t i).locks (t / 4), H < x.record.height L.block) ∨ ∃ v, ∃ w ∈ (writes r).all v a, H < x.record.height w.block) :
    ∃ j N, Setting.Renewal H k committee r.paper (x.record.byAll x.justified enough) (writes r) a j N := by
  rcases h with ⟨v, t, ht, i, L, hL, hH⟩ | ⟨v, w, hw, hH⟩
  swap
  · exact ⟨a, w.block, hH, Or.inr ⟨v, w, hw, le_rfl⟩, Or.inr ⟨rfl, v, w, hw, le_rfl⟩⟩
  rcases live_from hf hk hc hL with ⟨s, hs, M, hM, hle⟩ | ⟨w, hw, hle⟩
  · obtain ⟨j, N, hN⟩ := renewal_of (k := k) (c := c) (committee := committee) (way := Way.walk x.rank) (dom := r.paper.domain) (Φ := TodayCalls.lim r) (q := writes r) (r := r.paper) (f := x.record.byAll x.justified enough) (H := H) ⟨v, Or.inl ⟨M.block, ⟨M, hM, rfl⟩, hH.trans_le (grows _ _ hle)⟩⟩
    exact ⟨j, N, hN.mono (by omega)⟩
  · have h1 : Quickly (writes r) (t / 4) w.block := ⟨v, w, hw, le_rfl⟩
    exact ⟨t / 4, w.block, Setting.Renewal.mono ⟨hH.trans_le (grows _ _ hle), Or.inr h1, Or.inr ⟨rfl, h1⟩⟩ (by omega)⟩

/-- **A renewed run of nodes, read on paper**: what recovery starts from there, and the block that renews the chain. The lock on it may
be gone by the next full delay, so this is not `Today.Renewed`. -/
theorem renewed_paper {g H a : Nat} (hk : 2 ≤ k) (hc : 2 ≤ c) {enough : B → Set V → Prop} (hx : x.Valid enough) (h : r.Follows) (ha : Assumed r committee finals enough) {honest : Nat → Set V} (hq : NodesBacked r committee honest enough)
    (few : Chain.FewOthers (fun _ A => A.ncard) committee r.others g) (hfew : x.record.Sole x.justified enough) (hren : NodesRenewed r g H a) :
    Setting k c g H committee x.rank r.paper.domain r.paper (x.record.byAll x.justified enough) x.justified r.knows Set.univ (writes r) ∧ ∃ j N, Setting.Renewal H k committee r.paper (x.record.byAll x.justified enough) (writes r) a j N := by
  have := ha.someone
  have runs := (quickNodesRun V B k c committee x r finals _ _ hk hc hx h ha hq).1.toRuns
  have hR := renewal_from (enough := enough) h hk hc runs.tied.grows hren.raised
  refine ⟨⟨⟨runs.ruled, given_from runs ha.peopled few, hfew.byAll, fun v b hb => hren.old v b ?_⟩, fun s hs v hv i h1 h2 => (Nat.lt_or_ge a i).elim (fun h3 => Or.inr (let ⟨j, N, hN⟩ := hR; ⟨j, hN.time.elim (fun h => by omega) fun h => by omega, N, hN.high, hN.firm⟩))
    fun h3 => Or.inl ((hren.stayed s hs v (hv.resolve_right fun h => absurd h.1 (by decide)) i h1 h2 h3).imp_right fun h => ⟨rfl, h⟩)⟩, hR⟩
  change b ∈ (r.at v (4 * g + 2)).known.chains at hb
  rwa [at_id (by omega)] at hb

/-- **After a renewal.** Only locks above height `H` matter then, and low blocks go with the block of the renewal. -/
theorem sure_renewed {g H a : Nat} (hk : 2 ≤ k) (hc : 2 ≤ c) {enough : B → Set V → Prop} (hx : x.Valid enough) (h : r.Follows) (ha : Assumed r committee finals enough) {honest : Nat → Set V} (hq : NodesBacked r committee honest enough)
    (few : Chain.FewOthers (fun _ A => A.ncard) committee r.others g) (hfew : x.record.Sole x.justified enough) (hren : NodesRenewed r g H a) : Sure r 1 a (a + 1) g ∧ (Oc r).good a := by
  obtain ⟨S, j, N, hN⟩ := renewed_paper hk hc hx h ha hq few hfew hren
  have runs := S.runs
  have G := S.given
  have D := S.rounds_renewal hN hren.good
  have hgj := S.age hN.high hN.firm
  have hja : j ≤ a := hN.time.elim (·.le) fun h => h.1.le
  refine ⟨⟨⟨_, hx⟩, h, ⟨hk, hc⟩, D, fun s hs v K hK hg all C hC kn => ?_⟩, hren.good a (hgj.trans hja) le_rfl⟩
  have good : ∀ i, g ≤ i → i ≤ s → (Oc r).good i := fun i h1 h2 => (Nat.le_total i a).elim (hren.good i h1) fun h => hs.1 i h h2
  have T := (D.round s hs).toTurn
  have hF : Fol k c H committee x.rank r.paper.domain r.paper x.record r.knows (writes r) s := S.fol _ fun i h1 h2 => good i h1 h2.le
  have one : ∀ {C Y}, Knows' r s C → Knows' r s Y → OneChain C Y := fun h1 h2 => D.kn_one hs hs h1 h2
  have root : ∀ {C}, Knows' r s C → OneChain C K.root := fun h1 => one_down G.chain.tree (one h1 (D.root_kn hs le_rfl)) le_rfl hg.2
  have high : ∀ {C}, C ∈ K.chains → Knows' r s C → H < x.record.height C → (K.limits x.record).Fits C := fun hC kn hh => by
    refine Today.fits_of hx hK hC (root kn) fun b hb Y hle hp => ?_
    have hY : H < (x.record.byAll x.justified enough).height Y := hh.trans_le hle
    have early : ∀ {i}, i ≤ s + 1 → Quickly (writes r) i Y → Knows' r s Y := fun {i} h2 h1 => by
      rcases Nat.lt_or_ge s i with h3 | h3
      · exact Or.inr (by rwa [show s + 1 = i by omega])
      · exact Or.inl (Or.inl (S.rest_car T hF (t := 4 * i + 2) (by omega) (by omega) ⟨i, Or.inr ⟨h1, by omega⟩⟩))
    have hgs := T.from'
    rcases S.passed_old (hg.1 hb) hp.byAll with rfl | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i, h2, h1⟩
    · exact Or.inr bot_le
    · exact one kn (Or.inl (Or.inl (S.rest_car T hF (t := 4 * i + 7) (by omega) (by omega) ⟨i, Or.inl ⟨h1, by omega⟩⟩)))
    · exact one kn (early (by omega) h1)
    · exact one kn (early (by omega) h1)
  by_cases hh : H < x.record.height C
  · exact high hC kn hh
  have cN : Car r s N := (hja.trans hs.2.1).lt_or_eq.elim (fun h => Or.inl (hF j h N hN.high hN.firm)) fun h => by
    have has : a ≤ s := hs.2.1
    rcases hN.time with h' | h'
    · omega
    · exact Or.inr (by rw [show s = a by omega]; exact h'.2)
  have hle : C ≤ N := (one kn (Or.inl (Or.inl cN))).resolve_right fun h => hh (hN.high.trans_le (runs.tied.grows _ _ h))
  rcases high (all N cN) (Or.inl (Or.inl cN)) hN.high with ⟨-, W, hW, h3⟩ | h3
  · exact (root kn).symm.imp (fun h => ⟨h, W, hW, hle.trans h3⟩) id
  · exact Or.inr (hle.trans h3)

/-! ## From moment to moment -/

omit [Finite V] [PartialOrder B] [OrderBot B] in
/-- What every call and every act keeps, holds at all later moments. -/
theorem moments {n : Nat → Nat} {Q : Nat → Nat → Prop} {t₀ i₀ : Nat} (h0 : Q t₀ i₀) (call : ∀ t i, (t₀ < t ∨ t = t₀ ∧ i₀ ≤ i) → i < n t → Q t i → Q t (i + 1))
    (idle : ∀ t i, n t ≤ i → Q t i → Q t (i + 1)) (full : ∀ t i, n t ≤ i → Q t i → Q t (n t)) (act : ∀ t, t₀ ≤ t → Q t (n t) → Q (t + 1) 0) :
    ∀ t i, (t₀ < t ∨ t = t₀ ∧ i₀ ≤ i) → Q t i := by
  have go : ∀ t i₁, (t₀ < t ∨ t = t₀ ∧ i₀ ≤ i₁) → Q t i₁ → ∀ i ≥ i₁, Q t i := fun t i₁ h1 h2 i hi => by
    induction i, hi using Nat.le_induction with
    | base => exact h2
    | succ i hi ih => exact (Nat.lt_or_ge i (n t)).elim (fun h => call t i (h1.imp id fun h => ⟨h.1, h.2.trans hi⟩) h ih) fun h => idle t i h ih
  have start : ∀ t, t₀ < t → Q t 0 := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base =>
      refine act t₀ le_rfl ?_
      rcases le_total i₀ (n t₀) with h | h
      · exact go t₀ i₀ (Or.inr ⟨rfl, le_rfl⟩) h0 _ h
      · exact full t₀ i₀ h h0
    | succ t ht ih => exact act t (Nat.le_of_lt ht) (go t 0 (Or.inl ht) ih _ (Nat.zero_le _))
  rintro t i (h | ⟨rfl, h⟩)
  · exact go t 0 (Or.inl h) (start t h) i (Nat.zero_le i)
  · exact go t i₀ (Or.inr ⟨rfl, le_rfl⟩) h0 i h

omit [Finite V] in
theorem confirmed_time {v : V} {t i : Nat} {w : Write V B} (h : confirmed r v t i = some w) : 1 ≤ t / 4 ∧ (t = 4 * (t / 4) ∨ t = 4 * (t / 4) + 1) ∧ (t + 1) / 4 = t / 4 := by
  have h1 := (confirmed_is h).1
  have h2 := slot_pos h
  omega
omit [Finite V] in
theorem confirmed_mem {v : V} {t i : Nat} {w : Write V B} (h : confirmed r v t i = some w) : w ∈ (writes r).all v (t / 4) :=
  in_writes (confirmed_time h).2.1 (confirmed_lt h) h

omit [Finite V] in
/-- What a node knows only grows. -/
theorem later_moment {v : V} {t t' i i' : Nat} (h : t < t' ∨ t' = t ∧ i ≤ i') : Grows (r.within v t i).known (r.within v t' i').known := by
  rcases h with h | ⟨rfl, h⟩
  · have h1 := (later_within (r := r) v t (Nat.le_add_right i (len r v t))).1
    rw [within_len (Nat.le_add_left _ i)] at h1
    exact (((h1.trans le_rfl ((succ_view (r := r) v t).later t)).grows.trans (later_state (r := r) v (by omega : t + 1 ≤ t')).1.grows)).trans (later_within (r := r) v t' (Nat.zero_le i')).1.grows
  · exact (later_within (r := r) v t' h).1.grows

/-! ## Own locks -/

omit [Finite V] in
/-- What a node makes of its locks at a vote, for a lock of this slot or the last. -/
theorem settle_own {n : TodayCalls.State (nodes k c committee x)} {s s' : Nat} {L : Lock B} (hs : s' ≤ s) (hL : (s, L) ∈ (lks n).locks) (hl : s + 1 ≤ L.last) (hf : n.limits.Fits L.block) :
    ∃ L', (s, L') ∈ (lks (n.settle s')).locks ∧ L'.block = L.block ∧ L'.last = L.last ∧ (n.limits.root ≤ L.block → L'.kind = L.kind) := by
  refine ⟨n.limits.pull L L, ⟨L, hL, by omega, ?_⟩, pull_eq hf le_rfl, rfl, fun h => ite_eq_left h⟩
  dsimp only
  rw [ite_eq_right (by omega)]
omit [Finite V] in
theorem live_own {st : LockState B} {l : Limits B} {s s' : Nat} {L : Lock B} (hs : s' ≤ s + 1) (hL : (s, L) ∈ st.locks) (hl : s + 1 ≤ L.last) (hf : l.Fits L.block) :
    ∃ L', (s, L') ∈ live st l s' ∧ L'.block = L.block ∧ L'.last = L.last ∧ (l.root ≤ L.block → L'.kind = L.kind) :=
  ⟨_, ⟨L, hL, by omega, rfl⟩, pull_eq hf le_rfl, rfl, fun h => ite_eq_left h⟩
omit [Finite V] in
theorem check_own {st : LockState B} {l : Limits B} {s s' : Nat} {S : Look V B} {L : Lock B} (hs : s' ≤ s + 1) (hL : (s, L) ∈ st.locks) (hl : s + 1 ≤ L.last) (hf : l.Fits L.block) :
    ∃ L', (s, L') ∈ (check (addsUp k c) cnt committee x.rank st l s' S).locks ∧ L'.block = L.block ∧ L'.last = L.last ∧ (l.root ≤ L.block → L'.kind = L.kind) := by
  unfold check
  split
  · exact ⟨L, hL, rfl, rfl, fun _ => rfl⟩
  · obtain ⟨L', h1, h2⟩ := live_own hs hL hl hf
    exact ⟨L', Or.inl h1, h2⟩

/-- No lock binds for longer than `k` slots. -/
theorem tags (h : r.Follows) (hk : 1 ≤ k) (v : V) (s : Nat) : ∀ t i, (4 * s + 2 < t ∨ t = 4 * s + 2 ∧ 0 ≤ i) → t ≤ 4 * s + 5 → ∀ y ∈ (lks (r.within v t i)).locks, y.2.last ≤ y.1 + k := by
  have settle : ∀ (n : TodayCalls.State (nodes k c committee x)) s', (∀ y ∈ (lks n).locks, y.2.last ≤ y.1 + k) → ∀ y ∈ (lks (n.settle s')).locks, y.2.last ≤ y.1 + k := by
    rintro n s' h y ⟨L, h1, -, e⟩
    refine le_trans (le_of_eq ?_) (h (y.1, L) h1)
    rw [e]
    refine pull_le.2.trans ?_
    split
    · exact (backTo_le _ L).2
    · rfl
  refine moments (n := len r v) (Q := fun t i => t ≤ 4 * s + 5 → ∀ y ∈ (lks (r.within v t i)).locks, y.2.last ≤ y.1 + k)
    (fun _ y hy => ((fit h hk v s).rel.tags y hy).2) (fun t i _ hi ih ht => ?_) (fun t i hi ih => ?_) (fun t i hi ih => ?_) fun t _ ih ht => ?_
  · have ih := ih ht
    obtain ⟨d, -, ed, e⟩ := within_succ (r := r) hi
    have key : ∀ y ∈ (lks (got (t + 1) (r.within v t i) d)).locks, y.2.last ≤ y.1 + k := by
      obtain ⟨-, -, ⟨-, g⟩ | ⟨-, -, w, -, -, g⟩⟩ := call_locks ed e <;> rw [g]
      · exact ih
      · unfold check
        split
        · exact ih
        · rintro y (⟨L, h1, -, e2⟩ | rfl)
          · rw [e2]; exact ih _ h1
          · exact min_le_left _ _
    rcases take_cases (t + 1) (r.within v t i) d with e' | ⟨-, s', -, e'⟩ <;> rw [e, e']
    · exact key
    · exact settle _ s' key
  · rwa [within_len (hi.trans i.le_succ), ← within_len hi]
  · rwa [← within_len hi]
  · have ih := ih (by omega)
    change ∀ y ∈ (lks (r.state v (t + 1))).locks, _
    rcases state_succ (r := r) v t with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    swap; · exact ih
    rcases act_cases (r.within v t (len r v t)) (t + 1) with ⟨e, -⟩ | ⟨-, s', -, -, e⟩ | ⟨-, s', h1, -⟩
    · rw [e]; exact ih
    · rw [e]; exact settle _ s' ih
    · omega

/-- **A node holds a lock on what it confirmed early**, until it counts the slot, if finality does not rule out the block at any
moment until then. -/
theorem own_lock (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) {v : V} {t₀ i₀ : Nat} {w : Write V B} (hw : confirmed r v t₀ i₀ = some w) :
    ∀ t i, (t₀ < t ∨ t = t₀ ∧ i₀ + 1 ≤ i) → t ≤ 4 * (t₀ / 4) + 5 →
      (∀ t' i', (t₀ < t' ∨ t' = t₀ ∧ i₀ + 1 ≤ i') → (t' < t ∨ t' = t ∧ i' ≤ i) → (r.within v t' i').limits.Fits w.block) →
        ∃ L, (t₀ / 4, L) ∈ (lks (r.within v t i)).locks ∧ L.block = w.block ∧ t₀ / 4 + 1 ≤ L.last ∧ ((r.within v t i).known.root ≤ w.block → L.kind = "fast") := by
  obtain ⟨p0, p1, p2⟩ := confirmed_time hw
  have hi₀ := confirmed_lt hw
  set s := t₀ / 4
  have settle : ∀ {n : TodayCalls.State (nodes k c committee x)} {s'}, s' ≤ s → n.limits.Fits w.block → (∃ L, (s, L) ∈ (lks n).locks ∧ L.block = w.block ∧ s + 1 ≤ L.last ∧ (n.known.root ≤ w.block → L.kind = "fast")) →
      ∃ L, (s, L) ∈ (lks (n.settle s')).locks ∧ L.block = w.block ∧ s + 1 ≤ L.last ∧ (n.known.root ≤ w.block → L.kind = "fast") := fun hs hf ⟨L, h1, h2, h3, hk⟩ =>
    let ⟨L', h4, h5, h6, h7⟩ := settle_own hs h1 h3 (h2 ▸ hf)
    ⟨L', h4, h5.trans h2, h6 ▸ h3, fun h => (h7 (h2 ▸ h)).trans (hk h)⟩
  -- a call, also one that confirms
  have after : ∀ {t i}, i < len r v t → t ≤ 4 * s + 5 → 4 * s ≤ t → (r.within v t (i + 1)).limits.Fits w.block →
      (∀ d, (r.step v t)[i]? = some d → r.within v t (i + 1) = (r.within v t i).take (t + 1) d → ∃ L, (s, L) ∈ (lks (got (t + 1) (r.within v t i) d)).locks ∧ L.block = w.block ∧ s + 1 ≤ L.last ∧ ((r.within v t (i + 1)).known.root ≤ w.block → L.kind = "fast")) →
        ∃ L, (s, L) ∈ (lks (r.within v t (i + 1))).locks ∧ L.block = w.block ∧ s + 1 ≤ L.last ∧ ((r.within v t (i + 1)).known.root ≤ w.block → L.kind = "fast") := fun {t i} hi ht ht' hf key => by
    obtain ⟨d, -, ed, e⟩ := within_succ (r := r) hi
    have key := key d ed e
    rw [e] at hf key ⊢
    rcases take_cases (t + 1) (r.within v t i) d with e' | ⟨-, s', hg, e'⟩ <;> rw [e'] at hf key ⊢
    · exact key
    · have := hg.time
      exact settle (by omega) (by rwa [show (got (t + 1) (r.within v t i) d).limits = _ from (settle_view _ s').reads.1.symm]) key
  refine moments (n := len r v) (Q := fun t i => t ≤ 4 * s + 5 → (∀ t' i', (t₀ < t' ∨ t' = t₀ ∧ i₀ + 1 ≤ i') → (t' < t ∨ t' = t ∧ i' ≤ i) → (r.within v t' i').limits.Fits w.block) →
    ∃ L, (s, L) ∈ (lks (r.within v t i)).locks ∧ L.block = w.block ∧ s + 1 ≤ L.last ∧ ((r.within v t i).known.root ≤ w.block → L.kind = "fast")) (fun _ hf => ?_) (fun t i hlt hi ih ht hf => ?_) (fun t i hi ih ht hf => ?_) (fun t i hi ih ht hf => ?_) fun t ht' ih ht hf => ?_
  · -- the call that confirms
    have hf := hf t₀ (i₀ + 1) (Or.inr ⟨rfl, le_rfl⟩) (Or.inr ⟨rfl, le_rfl⟩)
    refine after hi₀ (by omega) (by omega) hf fun d ed e => ?_
    obtain ⟨-, -, ⟨g, -⟩ | ⟨-, -, w', g, hp, g2⟩⟩ := call_locks ed e
    · rw [hw] at g; cases g
    obtain rfl := Option.some.inj (hw.symm.trans g)
    rw [g2]
    unfold check
    rw [hp, p2]
    refine ⟨_, Or.inr rfl, pull_eq (by rw [(confirmed_is hw).2.2.2.1]; exact hf) le_rfl, ?_, fun h => ite_eq_left (by rw [(confirmed_is hw).2.2.2.1]; exact h)⟩
    refine addsUp_next (n := s + k) (by omega) (by omega) ?_
    rintro L ⟨j, hj, M, hM, h1, e2⟩
    have e2 : L = w.limits.pull M M := e2
    rw [e2]
    obtain ⟨n, hn⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
    have := tags h (by omega : 1 ≤ k) v n t₀ i₀ (by omega) (by omega) _ hM
    dsimp only at this
    exact ⟨h1, (show M.last ≤ s + k by omega)⟩
  · obtain ⟨L, h1, h2, h3, hq⟩ := ih ht fun t' i' h1 h2 => hf t' i' h1 (by omega)
    have hf := hf t (i + 1) (by omega) (Or.inr ⟨rfl, le_rfl⟩)
    refine after hi ht (by omega) hf fun d ed e => ?_
    obtain ⟨-, -, ⟨-, g⟩ | ⟨-, -, w', g, -, g2⟩⟩ := call_locks ed e
    · rw [g]; exact ⟨L, h1, h2, h3, fun h => hq ((later_moment (r := r) (v := v) (Or.inr ⟨rfl, i.le_succ⟩ : t < t ∨ t = t ∧ i ≤ i + 1)).2.trans h)⟩
    · rw [g2]
      have := confirmed_is g
      obtain ⟨L', h4, h5, h6, h7⟩ := check_own (k := k) (c := c) (committee := committee) (x := x) (s' := (t + 1) / 4) (S := w'.votes) (l := w'.limits) (by omega) h1 h3 (by rw [h2, this.2.2.2.1]; exact hf)
      exact ⟨L', h4, h5.trans h2, h6 ▸ h3, fun h => (h7 (by rw [h2, this.2.2.2.1]; exact h)).trans (hq ((later_moment (r := r) (v := v) (Or.inr ⟨rfl, i.le_succ⟩ : t < t ∨ t = t ∧ i ≤ i + 1)).2.trans h))⟩
  · rw [within_len (hi.trans i.le_succ), ← within_len hi]
    exact ih ht fun t' i' h1 h2 => hf t' i' h1 (by omega)
  · rw [← within_len hi]
    refine ih ht fun t' i' h1 h2 => ?_
    rcases h2 with h2 | ⟨rfl, h2⟩
    · exact hf t' i' h1 (Or.inl h2)
    rcases Nat.lt_or_ge (len r v t') i' with h4 | h4
    · rw [within_len h4.le]
      rcases h1 with h1 | ⟨rfl, h1⟩
      · exact hf t' _ (Or.inl h1) (Or.inr ⟨rfl, le_rfl⟩)
      · exact hf t' _ (Or.inr ⟨rfl, hi₀⟩) (Or.inr ⟨rfl, le_rfl⟩)
    · exact hf t' i' h1 (Or.inr ⟨rfl, h4⟩)
  · obtain ⟨L, h1, h2, h3, hq⟩ := ih (by omega) fun t' i' h1 h2 => hf t' i' h1 (by omega)
    have hf := hf t (len r v t) (ht'.lt_or_eq.imp id fun h => by subst h; exact ⟨rfl, hi₀⟩) (Or.inl t.lt_succ_self)
    suffices h : ∃ L, (s, L) ∈ (lks (r.state v (t + 1))).locks ∧ L.block = w.block ∧ s + 1 ≤ L.last ∧ ((r.within v t (len r v t)).known.root ≤ w.block → L.kind = "fast") from
      let ⟨L, a, b, c, d⟩ := h; ⟨L, a, b, c, fun h => d ((later_moment (r := r) (v := v) (Or.inl t.lt_succ_self : t < t + 1 ∨ t + 1 = t ∧ len r v t ≤ 0)).2.trans h)⟩
    rcases state_succ (r := r) v t with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    swap; · exact ⟨L, h1, h2, h3, hq⟩
    rcases act_cases (r.within v t (len r v t)) (t + 1) with ⟨e, -⟩ | ⟨-, s', h4, -, e⟩ | ⟨-, s', h4, e⟩ <;> rw [e]
    · exact ⟨L, h1, h2, h3, hq⟩
    · exact settle (by omega) hf ⟨L, h1, h2, h3, hq⟩
    · change ∃ L, (s, L) ∈ (if ((r.within v t (len r v t)).count s').result = none then _ else _ : Set (Nat × Lock B)) ∧ _
      by_cases hr : ((r.within v t (len r v t)).count s').result = none
      · rw [ite_eq_left hr]; exact ⟨L, h1, h2, h3, hq⟩
      · rw [ite_eq_right hr]
        obtain ⟨L', h5, h6, h7, h8⟩ := live_own (s' := s' + 1) (by omega) h1 h3 (h2 ▸ hf)
        exact ⟨L', Or.inl h5, h6.trans h2, h7 ▸ h3, fun h => (h8 (h2 ▸ h)).trans (hq h)⟩

/-! ## A reader -/

namespace Sure
variable {life g h lo : Nat} (D : Sure r life g h lo)
include D

theorem before {s t v} (ht : t ≤ 4 * s + 6) : Grows (r.state v t).known (r.at v (4 * s + 6)).known := by
  rw [at_id (by omega)]; exact (later_state v ht).1.grows

/-- What a node knows at a moment until slot `s` is counted. -/
theorem at_count {s t i v} (ht : t ≤ 4 * s + 5) : Grows (r.within v t i).known (r.at v (4 * s + 6)).known := grows_count ht

/-- A reader knows all that is carried. -/
theorem knows {v t i j} (hs : (Oc r).Settled life g j) (hv : v ∈ r.upTo j 2) (ht : 4 * j + 2 ≤ t) {X : B} (hX : Car r j X) : X ∈ (r.within v t i).known.chains := by
  have T := D.rounds.round j hs
  have hg : Grows (r.state v (4 * j + 2)).known (r.within v t i).known := ((later_state (r := r) v ht).1.trans ht (later_within (r := r) v t (Nat.zero_le i)).1).grows
  have hsane := ((fine (r := r) v t).2 i).sane
  rcases T.carried_one hX (T.root v (4 * j + 2) (by omega)) with h1 | h1
  · refine hsane.below _ (hg.1 ?_) X h1
    change (r.at v (4 * j + 2)).known.root ∈ _
    rw [at_id (by omega)]
    rcases ((fine (r := r) v (4 * j + 2)).1.sane).root with h2 | ⟨b, hb, e, h2⟩
    · rw [h2]; exact ((fine (r := r) v (4 * j + 2)).1.sane).genesis
    · exact ((fine (r := r) v (4 * j + 2)).1.sane).below b hb _ (D.final_le h2)
  · have := T.there hX (Or.inl hv) h1
    change X ∈ (r.at v (4 * j + 2)).known.chains at this
    rw [at_id (by omega)] at this
    exact hg.1 this

omit D in
/-- **Where a live lock of a reader comes from**: from the slot that has begun, from the locks that it held when it voted, or
from its last count. -/
theorem lock_source (hf : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) {v t i j} (R : Reader r v t i j) : ∀ L ∈ (nodes k c committee x).keeper.holds (r.within v t i).locks (t / 4),
    (4 * j + 4 ≤ t ∧ ∃ M ∈ (stk r v j).all, L.block ≤ M.block) ∨ (4 * j + 4 ≤ t ∧ ∃ w ∈ (writes r).all v (j + 1), L.block ≤ w.block) ∨
      ∃ m, j = m + 1 ∧ ((∃ M ∈ (aft r v m).older, L.block ≤ M.block) ∨ (∃ M ∈ (stk r v m).recent, L.block ≤ M.block) ∨ (∃ w ∈ (writes r).all v (m + 1), L.block ≤ w.block) ∨
        ∃ R, r.paper.result v m = some R ∧ L.block ≤ R) := by
  obtain ⟨t1, t2⟩ := R.slot
  rintro L ⟨a, hL, hl⟩
  have hL : (a, L) ∈ (lks (r.within v t i)).locks := hL
  by_cases ht : t < 4 * j + 4
  · -- before the next slot
    have e : (lks (r.within v t i)).locks = (lk r v (4 * j + 2)).locks := by
      rw [within_min, (calls_quiet (r := r) (v := v) (t := t) (Q := False) (by omega) False.elim _ (Nat.min_le_right i _)).1]
      rcases (by omega : t = 4 * j + 2 ∨ t = 4 * j + 3) with rfl | rfl
      · rfl
      · exact (wait_locks v j).1
    rw [e] at hL
    rcases j with _ | m
    · rw [(lk_first v _ le_rfl).1] at hL; exact hL.elim
    refine Or.inr (Or.inr ⟨m, rfl, ?_⟩)
    have hu : v ∈ r.upTo m 6 := R.last (Nat.succ_pos m)
    have Rl := (until_count hf (fit hf (by omega) v m)).1
    have old : ∀ {a} {M : Lock B}, (a, M) ∈ (lks (r.within v (4 * m + 5) (len r v (4 * m + 5)))).locks → m < M.last → L.block ≤ M.block →
        (∃ M ∈ (aft r v m).older, L.block ≤ M.block) ∨ (∃ M ∈ (stk r v m).recent, L.block ≤ M.block) ∨ (∃ w ∈ (writes r).all v (m + 1), L.block ≤ w.block) ∨
        ∃ R, r.paper.result v m = some R ∧ L.block ≤ R := fun h1 h2 hY => by
      obtain (h3 | h3) | h3 := (Rl.all _).2 ⟨⟨_, h1⟩, h2⟩
      · obtain ⟨N, hN, h4, -⟩ := writes_older _ h3
        exact Or.inl ⟨N, hN, hY.trans h4⟩
      · obtain ⟨N, hN, h4, -⟩ := count_recent _ h3
        exact Or.inr (Or.inl ⟨N, hN, hY.trans h4⟩)
      · obtain ⟨w, hw, h4, -⟩ := count_new _ h3
        exact Or.inr (Or.inr (Or.inl ⟨w, hw, hY.trans h4⟩))
    rcases h0 : r.paper.result v m with _ | R'
    · have e : (lk r v (4 * m + 6)).locks = _ := (congrArg LockState.locks (count_write hf hu)).trans (ite_eq_left h0)
      rw [show 4 * (m + 1) + 2 = 4 * m + 6 by omega, e] at hL
      exact h0 ▸ old hL (by omega) le_rfl
    · rcases (count_from hf hk hc hu h0).2 (a, L) hL with ⟨M, h1, h2, e⟩ | ⟨h1, -⟩
      · refine h0 ▸ old h1 (by omega) ?_
        rw [show L = _ from e]; exact pull_le.1
      · exact Or.inr (Or.inr (Or.inr ⟨R', rfl, h1⟩))
  · -- after it began
    have F := slot_from hf (by omega : 1 ≤ k) v j
    have F : From r v j (r.within v t i) := by
      rcases (by omega : t = 4 * j + 4 ∨ t = 4 * j + 5) with rfl | rfl
      · exact F.1 i
      · exact F.2.2 i
    exact (F _ hL (by dsimp only; omega)).imp (⟨by omega, ·⟩) fun h => Or.inl ⟨by omega, h⟩

/-- Each live lock of a reader is known. -/
theorem locks {v t i j} (hs : (Oc r).Settled life g j) (hj : h ≤ j) (R : Reader r v t i j) : ∀ L ∈ (nodes k c committee x).keeper.holds (r.within v t i).locks (t / 4), Knows' r j L.block := by
  intro L hL
  have T := D.rounds.round j hs
  rcases lock_source D.follows D.two.1 D.two.2 R L hL with ⟨ht, M, hM, h1⟩ | ⟨-, w, hw, h1⟩ | ⟨m, rfl, h0⟩
  · have hu : v ∈ r.paper.up j 4 := Or.inl ⟨fun τ a b => R.up.1 τ a (by omega), fun τ a b => R.up.2 τ a (by omega)⟩
    exact Or.inl (Or.inl (T.down h1 (D.rounds.stock v j hj hs hu M hM)))
  · exact Or.inr ⟨v, w, hw, h1⟩
  · obtain ⟨c1, c2, c3⟩ := D.rounds.counted v m hj hs (Or.inl (R.last (Nat.succ_pos m)))
    refine Or.inl (Or.inl ?_)
    rcases h0 with ⟨M, hM, h1⟩ | ⟨M, hM, h1⟩ | ⟨w, hw, h1⟩ | ⟨R', hR, h1⟩
    · exact T.down h1 (c1 M hM)
    · exact T.down h1 (c2 M hM)
    · exact Or.inr ⟨v, w, hw, h1⟩
    · exact T.down h1 (c3 R' hR)

/-- **Nothing that a reader knows is against what is known in its slot.** -/
theorem open' {v t i j} (hs : (Oc r).Settled life g j) (hj : h ≤ j) (R : Reader r v t i j) {C : B} (hC : Knows' r j C) : Fits r v t i C := by
  have t2 := R.slot.2
  refine ⟨?_, fun h1 => ?_, fun L hL => D.rounds.kn_one hs hs hC (D.locks hs hj R L hL)⟩
  · exact one_down D.rounds.given.chain.tree (D.rounds.kn_one hs hs hC (D.rounds.root_kn hs le_rfl)) le_rfl (D.at_count t2).2
  · exact D.fits j hs v _ ((fine (r := r) v t).2 i).sane (D.at_count t2) (fun X hX => D.knows hs R.two R.slot.1 hX) C h1 hC

/-- **The head has what all voted for.** -/
theorem head_all {v t i j H} (hs : (Oc r).Settled life g j) (hj : h ≤ j) (R : Reader r v t i j) (hH : Leads r v t i j H) {C : B} (hC : (Oc r).AllVoteFor j C) : C ≤ H := by
  have F := D.open' hs hj R (C := C) (Or.inl (Or.inl (Or.inl hC)))
  rcases F.root with h1 | h1
  · exact h1.trans hH.root
  obtain ⟨h2, h3⟩ := R.majority D.follows (D.rounds.round j hs).good.toOnTime hC h1
  exact hH.passes C h2 F (Or.inl h3)

/-- The slot of a confirmation, as somebody sees it who asks before the slot is counted. -/
theorem quick {v t₀ i₀ w} (hw : confirmed r v t₀ i₀ = some w) : Quickly (writes r) (t₀ / 4) w.block := ⟨v, w, confirmed_mem hw, le_rfl⟩

/-- Who confirms a block early knows all that is carried in this slot. -/
theorem confirmer_knows {v t₀ i₀ w} (hw : confirmed r v t₀ i₀ = some w) (hs : (Oc r).Settled life g (t₀ / 4)) {X : B} (hX : Car r (t₀ / 4) X) : X ∈ (r.within v t₀ (i₀ + 1)).known.chains := by
  obtain ⟨y, hy, h1⟩ := (D.rounds.round _ hs).toTurn.write_knows (confirmed_mem hw) hX
  rw [(confirmed_is hw).2.2.1] at hy
  exact ((fine (r := r) v t₀).2 (i₀ + 1)).sane.below _ hy.2.1.1 X h1
theorem confirmer_has {v t₀ i₀ w} (hw : confirmed r v t₀ i₀ = some w) : w.block ∈ (r.within v t₀ (i₀ + 1)).known.chains := by
  have := confirmed_mem hw
  obtain ⟨n, hn⟩ : ∃ n, t₀ / 4 = n + 1 := ⟨t₀ / 4 - 1, by have := (confirmed_time hw).1; omega⟩
  rw [hn] at this
  obtain ⟨y, hy, h1⟩ := write_vote D.rounds.given this
  rw [(confirmed_is hw).2.2.1] at hy
  exact ((fine (r := r) v t₀).2 (i₀ + 1)).sane.below _ hy.2.1.1 _ h1

/-- **What a node confirmed early fits it until the slot is counted**, if the slot is settled, or if the node is a reader in the
slot before and that one is. -/
theorem confirmed_fits {v t₀ i₀ w} (hw : confirmed r v t₀ i₀ = some w) {j : Nat} (hs : (Oc r).Settled life g j) (hj : j = t₀ / 4 ∨ j + 1 = t₀ / 4 ∧ v ∈ r.upTo j 2) {t i : Nat} (h1 : t₀ < t ∨ t = t₀ ∧ i₀ + 1 ≤ i) (h2 : t ≤ 4 * j + 5) :
    (r.within v t i).limits.Fits w.block := by
  have h0 := confirmed_time hw
  have hg := later_moment (r := r) (v := v) h1
  refine D.fits j hs v _ ((fine (r := r) v t).2 i).sane (D.at_count h2) (fun X hX => ?_) _ (hg.1 (D.confirmer_has hw)) ?_
  · rcases hj with rfl | ⟨hj, hv⟩
    · exact hg.1 (D.confirmer_knows hw hs hX)
    · exact D.knows hs hv (by omega) hX
  · rcases hj with rfl | ⟨hj, -⟩
    · exact Or.inl (Or.inl (Or.inr (quick D hw)))
    · exact Or.inr (hj ▸ quick D hw)

/-- **The head has what the reader confirmed early** in its slot or in the next one. -/
theorem head_own {v t i j H} (hs : (Oc r).Settled life g j) (hj : h ≤ j) (R : Reader r v t i j) (hH : Leads r v t i j H) {t₀ i₀ w} (hw : confirmed r v t₀ i₀ = some w)
    (h1 : t₀ < t ∨ t = t₀ ∧ i₀ + 1 ≤ i) (h2 : j = t₀ / 4 ∨ j + 1 = t₀ / 4) : w.block ≤ H := by
  have t2 := R.slot.2
  have kn : Knows' r j w.block := h2.elim (fun h => Or.inl (Or.inl (Or.inr (h ▸ quick D hw)))) fun h => Or.inr (h ▸ quick D hw)
  have h3 := h2.imp id fun h => And.intro h R.two
  rcases (D.open' hs hj R kn).root with h4 | h4
  · exact h4.trans hH.root
  obtain ⟨L, hL, e, hl, hf⟩ := own_lock D.follows D.two.1 D.two.2 hw t i h1 (by omega) fun t' i' h4 h5 => D.confirmed_fits hw hs h3 h4 (by omega)
  have hin := (later_moment (r := r) (v := v) h1).1 (D.confirmer_has hw)
  exact hH.passes _ hin (D.open' hs hj R kn) (Or.inr ⟨L, ⟨_, hL, by omega⟩, hf h4, e⟩)

end Sure

end Consensus.Layers.Optimistic.Link
end
