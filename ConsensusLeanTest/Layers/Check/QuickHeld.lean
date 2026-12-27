module
public import ConsensusLeanTest.Layers.Check.QuickRecovery

public section

/-! # What a node confirmed early it still holds after the count

Not part of the design and not measured. In a good slot this is so for each block above height `H`:
finality rules out nothing that three quarters voted for, so no limits move the lock. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}

/-- Among the votes of a write is one for a block that the node knows. -/
theorem write_vote {lo : Nat} (G : Given k c committee way Φ dom q r lo) {v s} {w : Write V B} (hw : w ∈ q.all v (s + 1)) : ∃ x ∈ w.votes.resolved, w.block ≤ x.2 := by
  have h3 := (quick_allowed G.rule w hw).2
  obtain ⟨x, Y, hY, hLY⟩ : (backers w.votes w.block).Nonempty := by
    by_contra hn
    unfold ThreeQuarters at h3
    rw [Set.not_nonempty_iff_eq_empty.1 hn, Set.empty_inter] at h3
    have h4 : 3 * (committee (s + 1)).ncard ≤ 4 * (∅ : Set V).ncard := h3
    have := G.peopled (s + 1)
    rw [Set.ncard_empty] at h4
    omega
  exact ⟨(x, Y), hY, hLY⟩

/-- A block that is carried is known at each write of the slot: among the votes is one for it. -/
theorem Turn.write_knows {s lo : Nat} (T : Turn k c committee way Φ dom q r s lo) {v X} {w : Write V B} (hw : w ∈ q.all v s) (hX : Carried (wider k c committee way Φ dom q) q r s X) : ∃ x ∈ w.votes.resolved, X ≤ x.2 := by
  obtain ⟨n, rfl⟩ := T.start ⟨v, w, hw, le_rfl⟩
  have h3 := (quick_allowed T.rule w hw).2
  have g := T.rule.genuine v _ w hw
  rcases hX with hX | ⟨v', w', hw', hX⟩
  · obtain ⟨x, hx, -, h⟩ := quarters_voter (r := r) T.counts (w := ⟨w.block, ⟨w.votes.resolved, w.votes.resolved, 0⟩, w.limits⟩) ⟨subset_rfl, fun x X h => g.2 x X (g.1 h)⟩ (T.few' _ T.from') h3
    exact ⟨_, h, hX x hx⟩
  · have h4 := (quick_allowed T.rule w' hw').2
    have g' := T.rule.genuine v' _ w' hw'
    have h5 := quarters_share T.counts h3 h4
    obtain ⟨x, ⟨⟨⟨Y, hY, -⟩, ⟨Z, hZ, h7⟩⟩, -⟩, hn⟩ : ∃ x ∈ backers w.votes w.block ∩ backers w'.votes w'.block ∩ committee (n + 1), x ∉ r.others (n + 1) \ r.voters (n + 1) := by
      by_contra hn
      push Not at hn
      have := T.counts.mono (n + 1) _ (r.others (n + 1) \ r.voters (n + 1)) fun x hx => hn x hx
      have := T.few' (n + 1) T.from'
      omega
    have a := g.2 _ _ (g.1 hY)
    have b := g'.2 _ _ (g'.1 hZ)
    have hv : x ∈ r.voters (n + 1) := by_contra fun h => hn ⟨a.1.resolve_left h, h⟩
    exact ⟨(x, Y), hY, hX.trans (h7.trans (((b.2 hv).trans (a.2 hv).symm).le))⟩

/-- A new lock stays where it is through the writes, if none of them rules its block out. -/
theorem writes_new_keep {e : Fresh B} {s : Nat} {D : B} : ∀ {ws : List (Write V B)} {S : Stock B}, ((∃ L ∈ S.new, L.block = D) ∨ ∃ w ∈ ws, w.block = D) → (∀ w ∈ ws, w.limits.Fits D) →
    ∃ L ∈ (ws.foldl (Stock.write e s) S).new, L.block = D
  | [], _, h, _ => h.elim id fun ⟨_, h, _⟩ => (List.not_mem_nil h).elim
  | w :: ws, S, h, hf => by
    have h0 := hf w List.mem_cons_self
    refine writes_new_keep (ws := ws) (S := S.write e s w) ?_ fun w' h' => hf w' (List.mem_cons_of_mem _ h')
    rcases h with ⟨L, hL, rfl⟩ | ⟨w', hw', rfl⟩
    · obtain ⟨M, hM, h1, -⟩ := store_keeps hL h0
      exact Or.inl ⟨M, Or.inl hM, h1⟩
    · rcases List.mem_cons.1 hw' with rfl | hw'
      · exact let ⟨M, hM, h1, _⟩ := put_keeps (e := e) (H := {⟨"fast", w'.block, _⟩}) rfl h0; Or.inl ⟨M, Or.inr hM, h1⟩
      · exact Or.inr ⟨w', hw', rfl⟩

omit [Finite V] [OrderBot B] in
/-- A new fast lock binds in the next slot too. -/
theorem addsUp_next (hk : 1 ≤ k) (hc : 1 ≤ c) {j n : Nat} {H : Set (Lock B)} (hH : ∀ L ∈ H, j ≤ L.last ∧ L.last ≤ n) : j + 1 ≤ addsUp k c j H := by
  unfold addsUp
  dsimp only
  refine le_min (by omega) ?_
  split
  · next hE =>
    obtain ⟨e, L, hL, h1, rfl⟩ := id hE
    have := le_csSup (s := {e | ∃ L ∈ H, L.kind = "fast" ∧ e = L.last}) ⟨n, by rintro _ ⟨L, hL, -, rfl⟩; exact (hH L hL).2⟩ ⟨L, hL, h1, rfl⟩
    have := (hH L hL).1
    omega
  · omega

/-- So do those that are written in slot `m + 1`, if the locks from before end neither earlier nor too late. -/
theorem writes_last (hk : 1 ≤ k) (hc : 1 ≤ c) {b : Bool} {m : Nat} : ∀ {ws : List (Write V B)} {S : Stock B}, (∀ L ∈ S.all, m + 1 ≤ L.last ∧ L.last ≤ m + 1 + k) → (∀ L ∈ S.new, m + 2 ≤ L.last) →
    (∀ L ∈ (ws.foldl (Stock.write (Fresh.fast k c b) (m + 1)) S).all, m + 1 ≤ L.last ∧ L.last ≤ m + 1 + k) ∧ ∀ L ∈ (ws.foldl (Stock.write (Fresh.fast k c b) (m + 1)) S).new, m + 2 ≤ L.last
  | [], _, h, h' => ⟨h, h'⟩
  | w :: ws, S, h, h' => by
    have st : ∀ L ∈ (S.stored w.limits).all, m + 1 ≤ L.last ∧ L.last ≤ m + 1 + k := by
      rintro L ((hL | hL) | hL) <;> obtain ⟨M, hM, -, e⟩ := store_from hL <;> rw [e]
      exacts [h M (Or.inl (Or.inl hM)), h M (Or.inl (Or.inr hM)), h M (Or.inr hM)]
    have new : ∀ L ∈ (Fresh.fast k c b).put w.limits {⟨"fast", w.block, addsUp k c (m + 1) ((S.stored w.limits).older ∪ (S.stored w.limits).recent)⟩}, m + 2 ≤ L.last ∧ L.last ≤ m + 1 + k := fun L hL => by
      obtain ⟨_, rfl, -, e⟩ := put_from hL
      rw [e]
      exact ⟨addsUp_next hk hc fun L hL => st L (Or.inl hL), FastLocks.addsUpWithin B k c (m + 1) _⟩
    refine writes_last hk hc (ws := ws) (S := S.write (Fresh.fast k c b) (m + 1) w) ?_ ?_
    · rintro L ((hL | hL) | hL | hL)
      exacts [st L (Or.inl (Or.inl hL)), st L (Or.inl (Or.inr hL)), st L (Or.inr hL), ⟨by have := (new L hL).1; omega, (new L hL).2⟩]
    · rintro L (hL | hL)
      · obtain ⟨M, hM, -, e⟩ := store_from hL
        exact e ▸ h' M hM
      · exact (new L hL).1

/-- The locks of a node in slot `m` bind in slot `m + 1`. -/
theorem stock_last {b : Ballot V B} {i : Bool} {v : V} {m : Nat} : ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c i) q b r) v m).all, m + 1 ≤ L.last ∧ L.last ≤ m + 1 + k := by
  rintro L ((hL | hL) | hL)
  · obtain ⟨h0, j, hj, ⟨-, -, -, Hs, h⟩ | ⟨Hs, N, hN, -, h, -⟩⟩ := (stock_own m).1 L hL
    · have := FastLocks.addsUpWithin B k c j Hs
      omega
    · have := (Today.today_sound (Φ := Φ)).last _ _ _ N hN
      omega
  · obtain ⟨-, -, -, Hs, h⟩ := (stock_own m).2 L hL
    have := FastLocks.addsUpWithin B k c m Hs
    refine ⟨?_, by omega⟩
    cases m with
    | zero => exact hL.elim
    | succ m => exact (stock_succ.2 L hL).1
  · rw [stock_new] at hL; exact hL.elim
end

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c g H : Nat} {committee : Nat → Set V} {way : Way V B} {dom : V → Nat → Set B}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {q : Quick V B}

/-- **What a node confirmed early above height `H` it holds after the count**, whether it voted or slept. -/
theorem Setting.write_held (S : Setting k c g H committee way dom r f justified K honest q) [works : way.Works k c committee (lim f K) dom q r] {m : Nat} (T : Turn k c committee way (lim f K) dom q r (m + 1) g)
    (hF : Fol k c H committee way dom r f K q (m + 1)) (hk : 1 ≤ k) (hc : 1 ≤ c) {v : V} {w : Write V B} (hw : w ∈ q.all v (m + 1)) (hh : H < f.height w.block) : w.block ∈ (level k c committee way (lim f K) dom q).holds r v (m + 1) := by
  classical
  have G := S.given
  have cw : Carried (wider k c committee way (lim f K) dom q) q r (m + 1) w.block := Or.inr ⟨v, w, hw, le_rfl⟩
  have one := fun X hX => T.carried_one (Y := X) cw hX
  -- each write knows the block
  have at' : ∀ d, d = 1 ∨ d = 2 → ∀ w' ∈ q v (m + 1) d, w.block ∈ r.has v (4 * (m + 1) + d) ∧ w'.limits.Fits w.block := by
    intro d hd w' hw'
    obtain ⟨M, hM, e, e'⟩ := S.runs.moments v (m + 1) d hd w' hw'
    obtain ⟨x, hx, h⟩ := T.write_knows (List.mem_append.2 (hd.imp (by rintro rfl; exact hw') (by rintro rfl; exact hw'))) cw
    rw [e'] at hx
    have h1 := hM.below _ hx.2.1 _ h
    have := S.fits_at T hF ⟨hM.blocks.2, hM.below, hM.root, hM.pair⟩ (by omega) h1 hh one (D := Set.univ) trivial fun _ _ _ => trivial
    rw [inside_univ] at this
    exact ⟨hM.blocks.2 h1, e ▸ this⟩
  have there : w.block ∈ r.has v (4 * m + 6) := (List.mem_append.1 hw).elim (fun h => G.chain.stores v _ _ (by omega) (at' 1 (Or.inl rfl) w h).1) fun h => (at' 2 (Or.inr rfl) w h).1
  -- through the writes before the vote, and the vote
  obtain ⟨b1, b2⟩ := writes_last hk hc (b := way.moved) (ws := q v (m + 1) 1) (stock_last (Φ := lim f K) (committee := committee) (c := c) (q := q) (r := r) (b := way.ballot) (i := way.moved) (v := v)) fun L hL => by rw [stock_new] at hL; exact hL.elim
  have after : ∀ {A : Stock B}, A = Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v m (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v m) →
      (∀ L ∈ A.all, m + 1 ≤ L.last ∧ L.last ≤ m + 1 + k) ∧ (∀ L ∈ A.new, m + 2 ≤ L.last) ∧ (w ∈ q v (m + 1) 1 → ∃ L ∈ A.new, L.block = w.block) := by
    intro A hA
    have keep : w ∈ q v (m + 1) 1 → ∃ L ∈ (q.ready (Fresh.fast k c way.moved) v m (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v m)).new, L.block = w.block := fun h =>
      writes_new_keep (Or.inr ⟨w, h, rfl⟩) fun w' h' => (at' 1 (Or.inl rfl) w' h').2
    unfold Quick.after at hA
    split at hA <;> subst hA
    · refine ⟨?_, fun L hL => ?_, fun h => ?_⟩
      · rintro L ((hL | hL) | hL)
        · obtain ⟨M, hM, rfl⟩ := hL
          exact b1 M (Or.inl (Or.inl hM))
        · obtain ⟨M, hM, -, e⟩ := store_from hL
          exact e ▸ b1 M (Or.inl (Or.inr hM))
        · obtain ⟨M, hM, -, e⟩ := store_from hL
          exact e ▸ b1 M (Or.inr hM)
      · obtain ⟨M, hM, -, e⟩ := store_from hL
        exact e ▸ b2 M hM
      · obtain ⟨L, hL, hb⟩ := keep h
        obtain ⟨M, hM, e, -⟩ := store_keeps (l := lim f K v (4 * m + 5)) hL (hb ▸ S.fits_all T hF (by omega) (G.chain.stores v _ _ (by omega) (at' 1 (Or.inl rfl) w h).1) hh one)
        exact ⟨M, hM, e.trans hb⟩
    · exact ⟨b1, b2, keep⟩
  obtain ⟨c1, c2, c3⟩ := after rfl
  -- through those after it, and the count
  obtain ⟨-, d2⟩ := writes_last hk hc (b := way.moved) (ws := q v (m + 1) 2) c1 c2
  obtain ⟨L, hL, hb⟩ : ∃ L ∈ (atCountBy way.ballot way.moved k c committee (lim f K) q r v m).new, L.block = w.block :=
    writes_new_keep ((List.mem_append.1 hw).imp c3 fun h => ⟨w, h, rfl⟩) fun w' h' => (at' 2 (Or.inr rfl) w' h').2
  have hl := d2 L hL
  obtain ⟨M, hM, e, hl'⟩ : ∃ M ∈ (keptBy way.ballot way.moved k c committee (lim f K) q r v m).new, M.block = w.block ∧ m + 2 ≤ M.last := by
    unfold keptBy
    split
    · exact ⟨L, hL, hb, hl⟩
    · obtain ⟨M, hM, e, e'⟩ := store_keeps (l := lim f K v (4 * m + 6)) hL (hb ▸ S.fits_all T hF (by omega) there hh one)
      exact ⟨M, hM, e.trans hb, e'.symm ▸ hl⟩
  exact ⟨M, Or.inl (Or.inr ⟨hM, hl'⟩), e⟩
end

end Consensus.Layers.Optimistic
end
