module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Laws
public import ConsensusLeanTest.Layers.BlankSlate.Carry.Laws

public section

/-! # From the laws of the parts to the laws of the carrying family

Proved once for every protocol of the voting family. `stepLaws` needs the laws of counting and of
proposing and no fact about locks. `lockLaws` needs one fact of each kind of lock. `outageLaws`
needs one kind that is written whenever due. What stays to be shown for a protocol is named in its
own obligations. -/

namespace Consensus.Slate.Voting

open Consensus.Slate.Carry

variable {V B : Type} [PartialOrder B] [OrderBot B] {c : Counting V B}
  {kinds : List (LockKind V B)} {p : Proposing V B} {r : Run V B}

theorem awake_of_result (h : r.Follows c kinds p) {v : V} {s : Nat} {R : B}
    (hR : r.result v s = some R) : v ∈ r.awake s := by
  by_contra hv
  rw [h.asleep s v hv] at hR
  exact Option.some_ne_none R hR.symm

/-- What all voters of a good slot vote for, every awake node finds. -/
theorem found (hc : CountLaws c) (h : r.Follows c kinds p) {s : Nat} {C : B} (hg : r.Good c s)
    (hall : ∀ x ∈ r.voters s, C ≤ r.vote s x) {v : V} (hv : v ∈ r.awake s) :
    ∃ R, r.result v s = some R ∧ C ≤ R :=
  (h.results s v hv C).1 (hc.unanimous s (r.voters s) (r.others s) (r.seen v s 2) (r.seen v s 6) C
    hg.majority (fun x ⟨X, hX⟩ => (h.genuine v s 6 x X hX).1)
    fun x hx => ⟨⟨_, hg.arrive x hx v hv, hall x hx⟩, fun X Y hX hY =>
      ((h.genuine v s 6 x X hX).2 hx).trans ((h.genuine v s 6 x Y hY).2 hx).symm⟩)

/-- Two results of a good slot are on one chain. -/
theorem agree (hc : CountLaws c) (h : r.Follows c kinds p) {s : Nat} (hg : r.Good c s) {v w : V}
    {R R' : B} (hR : r.result v s = some R) (hR' : r.result w s = some R') : OneChain R R' := by
  have hv := awake_of_result h hR
  have hw := awake_of_result h hR'
  have m1 := hc.lift s _ (r.seen w s 3) _ (r.seen w s 5) R
    (hg.relay v hv w hw 2 le_rfl (by omega)) (hg.relay w hw v hv 5 (by omega) le_rfl)
    ((h.results s v hv R).2 ⟨R, hR, le_rfl⟩)
  have m2 := hc.lift s _ (r.seen w s 3) _ (r.seen w s 5) R' (h.keeps s w hw 2 3 (by omega))
    (h.keeps s w hw 5 6 (by omega)) ((h.results s w hw R').2 ⟨R', hR', le_rfl⟩)
  obtain ⟨X, h1, h2⟩ := hc.share s _ _ _ R R' (h.keeps s w hw 3 5 (by omega))
    (h.keeps s w hw 3 5 (by omega)) m1 m2
  exact h.tree R R' X h1 h2

/-- A voter votes for what some node found in the good slot before, unless a lock is against it. -/
theorem carried (hc : CountLaws c) (hp : ProposeLaws p) (h : r.Follows c kinds p) {s : Nat}
    (hg : r.Good c s) {v u : V} {R C : B} (hv : v ∈ r.voters (s + 1))
    (hR : r.result u s = some R) (hC : C ≤ R) (hX : ∀ X, r.locked v (s + 1) X → OneChain C X) :
    C ≤ r.vote (s + 1) v := by
  have hu := awake_of_result h hR
  have hvs := h.joined s hv
  have hview : p.view r v s ⊆ r.seen v s 5 :=
    (hp.viewHigh r v s).trans (Set.union_subset (h.keeps s v hvs 3 5 (by omega)) subset_rfl)
  have m := hc.lift s _ (p.view r v s) _ (p.view r v s) C
    ((hg.relay u hu v hvs 2 le_rfl (by omega)).trans (hp.viewLow r v s))
    (hview.trans (hg.relay v hvs u hu 5 (by omega) le_rfl)) ((h.results s u hu C).2 ⟨R, hR, hC⟩)
  obtain ⟨H, hH, hcast⟩ := h.votes s v hv
  have hCH : C ≤ H := hH.aboveMajorities C m hX
  rcases hp.cast r s v H hcast with he | ⟨P, hP, rfl, he⟩
  · rw [he]
    exact hCH
  · rw [he]
    exact hCH.trans (h.onParent (s + 1) v P hP).le

/-- A voter votes for an extension of each lock it holds. -/
theorem obeyed (hp : ProposeLaws p) (h : r.Follows c kinds p) {s : Nat} {v : V} {X : B}
    (hv : v ∈ r.voters s) (hX : r.locked v s X) : X ≤ r.vote s v := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := by
    obtain ⟨K, -, j, h1, -⟩ := (h.locks v s X).1 hX
    exact ⟨s - 1, by omega⟩
  obtain ⟨H, hH, hcast⟩ := h.votes t v hv
  have hXH := hH.aboveLocks X hX
  rcases hp.cast r t v H hcast with he | ⟨P, hP, rfl, he⟩
  · rw [he]
    exact hXH
  · rw [he]
    exact hXH.trans (h.onParent (t + 1) v P hP).le

/-- **One good slot**, from the laws of counting and of proposing. -/
theorem stepLaws (hc : CountLaws c) (hp : ProposeLaws p) (h : r.Follows c kinds p) :
    StepLaws (r.sys c kinds p) where
  tree := h.tree
  joined := h.joined
  resultAwake _ _ _ hR := awake_of_result h hR
  found _ _ hg hall _ hv := found hc h hg hall hv
  agree _ _ _ _ _ hg hR hR' := agree hc h hg hR hR'
  carried _ _ _ _ _ hg hv hR hC hX := carried hc hp h hg hv hR hC hX

/-- **Locks rest on results**, from one fact of each kind. -/
theorem lockLaws {life : Nat} (hk : ∀ K ∈ kinds, KindLaws K ∧ K.life ≤ life)
    (h : r.Follows c kinds p) : LockLaws life (r.sys c kinds p) where
  held v s X hX := by
    obtain ⟨K, hK, j, h1, h2, hw, -⟩ := (h.locks v s X).1 hX
    exact ⟨j, h1, h2.trans (Nat.add_le_add_left (hk K hK).2 j), ⟨K, hK, hw⟩,
      (hk K hK).1.rests r v j X (by omega) hw⟩

/-- **Locks through an outage**, from a kind that is written whenever due and not given up while
all vote for the block, and the fact that every kind is written only on what was voted for. -/
theorem outageLaws {span hold : Nat} (hp : ProposeLaws p) (h : r.Follows c kinds p)
    {K₀ : LockKind V B} (hK₀ : K₀ ∈ kinds) (hc₀ : K₀.Complete span) (hl : K₀.life = hold)
    (hb : ∀ v m C s, m + 2 ≤ s → s ≤ m + hold →
      (∀ t, m < t → t < s → (r.sys c kinds p).AllVoteFor t C) → K₀.binds r v m s C)
    (hw : ∀ m e s C, (r.sys c kinds p).Outage span hold m e → s + 1 ≤ m → ∀ j,
      (∀ i, s < i → i ≤ max j (s + 1) → (r.sys c kinds p).AllVoteFor i C) →
        ∀ u X, (r.sys c kinds p).wrote u j X → OneChain C X) :
    OutageLaws span hold (r.sys c kinds p) where
  obeyed _ _ _ hv hX := obeyed hp h hv hX
  kept v m C hres hsp s h1 h2 hall :=
    (h.locks v s C).2 ⟨K₀, hK₀, m, h1, by omega, hc₀ r v m C hres hsp, hb v m C s h1 h2 hall⟩
  written := hw

end Consensus.Slate.Voting

end
