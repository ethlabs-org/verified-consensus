module
public import ConsensusLeanLayers.Check.NodesPaper
public import ConsensusLeanLayers.Check.NodesTrim
public import ConsensusLeanLayers.Optimistic.Finality
import ConsensusLeanLayers.Check.TodayCallsSign
import ConsensusLeanLayers.Check.TodayFinalityProof

public section

/-! # Nodes that confirm early, when they sign for finality

Not part of the design and not measured.

As `TodayCalls.new_lock`: the fast lock that a node wrote with its last count is still there when it
signs (`new_lock`). Since then it may have moved with the vote, and each time when the node
confirmed a block early. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic.Link

open Chain Finality Framed Node TodayCalls

variable {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {x : Text V B}
  {r : TodayCalls.Run (nodes k c committee x)}

/-- **What each call of slot `s + 1` keeps, and the vote of this slot, holds until its count.** At the start of the slot this needs only the calls so far. -/
theorem vote_keeps (h : r.Follows) {v : V} {s : Nat} (M : TodayCalls.State (nodes k c committee x) → Prop) (h0 : M (r.state v (4 * s + 4)))
    (call : ∀ t i d, (t = 4 * s + 4 ∨ t = 4 * s + 5) → i < len r v t → (r.step v t)[i]? = some d → r.within v t (i + 1) = (r.within v t i).take (t + 1) d → M (r.within v t i) → M (got (t + 1) (r.within v t i) d)) :
    (∀ N, ((∃ i < N, r.voting v s = r.within v (4 * s + 4) (i + 1)) → v ∈ r.paper.up s 5 → ∀ n, SameView n (r.voting v s) → M n → M (n.settle s)) → ∀ i ≤ N, M (r.within v (4 * s + 4) i)) ∧
    ((v ∈ r.paper.up s 5 → ∀ n, SameView n (r.voting v s) → M n → M (n.settle s)) → M (r.state v (4 * s + 5)) ∧ ∀ i, M (r.within v (4 * s + 5) i)) := by
  have first : ∀ N, ((∃ i < N, r.voting v s = r.within v (4 * s + 4) (i + 1)) → v ∈ r.paper.up s 5 → ∀ n, SameView n (r.voting v s) → M n → M (n.settle s)) → ∀ i ≤ N, M (r.within v (4 * s + 4) i) := by
    intro N settle i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro hN
      rcases Nat.lt_or_ge i (len r v (4 * s + 4)) with hi | hi
      swap
      · rw [within_len (hi.trans (Nat.le_succ i)), ← within_len hi]; exact ih (by omega)
      obtain ⟨d, -, ed, e⟩ := within_succ hi
      have g := call _ i d (Or.inl rfl) hi ed e (ih (by omega))
      rcases take_cases (4 * s + 4 + 1) (r.within v (4 * s + 4) i) d with e' | ⟨-, s', hg, e'⟩
      · rw [e, e']; exact g
      obtain rfl : s' = s := by have := hg.time; omega
      -- this is its vote
      have hv : (r.within v (4 * s' + 4) (i + 1)).voted = s' + 1 := by rw [e, e']; rfl
      rcases voting_cases (r := r) v s' with ⟨a, ha, h1, h2, h3, h4⟩ | ⟨h1, -⟩
      swap
      · exact absurd hv (h1 _)
      rcases lt_trichotomy i a with h5 | rfl | h5
      · exact absurd hv (h1 _ h5)
      · have hw := e.trans e'
        rw [hw]
        exact settle ⟨i, hN, h3⟩ (Or.inr ⟨rfl, h4⟩) _ (by rw [h3, hw]; exact settle_view _ _) g
      · exact (done_no (done h2 i h5) hg).elim
  refine ⟨first, fun settle => ?_⟩
  have h1 : ∀ i, M (r.within v (4 * s + 4) i) := fun i => first i (fun _ => settle) i le_rfl
  have h2 : M (r.state v (4 * s + 5)) := by
    rcases state_succ (r := r) v (4 * s + 4) with ⟨hu, e⟩ | ⟨-, e⟩ <;> rw [show 4 * s + 5 = 4 * s + 4 + 1 by omega, e]
    swap
    · exact h1 _
    rcases act_cases (r.within v (4 * s + 4) (len r v (4 * s + 4))) (4 * s + 4 + 1) with ⟨e', -⟩ | ⟨hj, s', ht, h3, e'⟩ | ⟨-, s', ht, -⟩
    · rw [e']; exact h1 _
    · obtain rfl : s' = s := by omega
      rw [e']
      have hup := joined_up h hu hj
      rw [show (4 * s' + 4 + 1) / 4 - 1 = s' by omega, show 4 * s' + 4 + 1 - 4 * s' = 5 by omega] at hup
      rcases voting_cases (r := r) v s' with ⟨a, ha, -, h4, -⟩ | ⟨-, h4, -⟩
      · rcases done h4 _ ha with h5 | h5
        · exact absurd h5 h3
        · have := hj.2; omega
      · exact settle (Or.inl hup) _ (by rw [h4, show 4 * s' + 5 = 4 * s' + 4 + 1 by omega, e, e']; exact settle_view _ _) (h1 _)
    · omega
  refine ⟨h2, fun i => ?_⟩
  induction i with
  | zero => exact h2
  | succ i ih =>
    rcases Nat.lt_or_ge i (len r v (4 * s + 5)) with hi | hi
    · obtain ⟨d, -, ed, e⟩ := within_succ hi
      rcases take_cases (4 * s + 5 + 1) (r.within v (4 * s + 5) i) d with e' | ⟨-, s', hg, -⟩
      · rw [e, e']; exact call _ i d (Or.inr rfl) hi ed e ih
      · have := hg.time; omega
    · rw [within_len (hi.trans (Nat.le_succ i)), ← within_len hi]; exact ih

/-- **The fast lock of the last count is still there when a node signs.** -/
theorem new_lock [Finite V] (h : r.Follows) {enough : B → Set V → Prop} (hx : x.Valid enough) (hk : 2 ≤ k) (hc : 2 ≤ c) {u : V} {j t i : Nat} (h1 : 4 * j + 6 ≤ t) (h2 : t ≤ 4 * j + 9) (hu : u ∈ r.upTo j 6) (ho : r.OwnFirst u t i) {L : Lock B}
    (hL : L ∈ newLocks k c committee (TodayCalls.lim r) (.fast k c) twoProposals (writes r) r.paper u j) {C : B} (hC : C ≤ L.block) (hf : ∀ t', 4 * j + 6 ≤ t' → t' ≤ t → C ∈ (TodayCalls.lim r u t').cross) (hf' : C ∈ ((r.within u t i).known.limits x.record).cross)
    (hq : 4 * j + 8 ≤ t → (∀ w ∈ (writes r).all u (j + 2), C ∈ w.limits.cross) ∧ Tolerated cnt committee (j + 1) (r.paper.view twoProposals u (j + 1)) C) :
    ∃ L', (j, L') ∈ (lks (r.within u t i)).locks ∧ L'.kind = "fast" ∧ C ≤ L'.block ∧ j + 2 ≤ L'.last := by
  classical
  have tree := hx.rules.tree
  -- where a lock moves inside limits
  have stay : ∀ {l : Framed.Limits B} {L L' : Lock B}, C ∈ l.cross → C ≤ L.block → C ≤ L'.block → L.kind = "fast" → L'.kind = "fast" → (l.pull L L').kind = "fast" ∧ C ≤ (l.pull L L').block := fun h1 h2 h3 h4 h5 => by
    refine ⟨?_, Today.le_highestUpTo tree (hx.finite _) h2 (Or.inl ⟨h1, h3⟩)⟩
    change (if _ then _ else _) = _
    rw [ite_eq_left (h1.1.trans h2)]
    exact h5
  let Has : TodayCalls.State (nodes k c committee x) → Prop := fun n => ∃ L', (j, L') ∈ (lks n).locks ∧ L'.kind = "fast" ∧ C ≤ L'.block ∧ j + 2 ≤ L'.last
  -- the count writes the lock
  have b0 : Has (r.state u (4 * (j + 1) + 2)) := by
    have F := fit h (by omega : 1 ≤ k) u j
    have Rl := (until_count h F).1
    obtain ⟨⟨M, hM, e⟩, hne⟩ := hL
    obtain ⟨hkind, -, -, hG⟩ := id hM
    obtain ⟨R, hR, -⟩ := hG.1.1.1
    have hR : r.paper.result u j = some R := hR
    have hW := count_past F h hu {L | ∃ i < j, (i, L) ∈ live (lks (r.within u (4 * j + 5) (len r u (4 * j + 5)))) (TodayCalls.lim r u (4 * j + 6)) (j + 1)}
    have hMw : M ∈ (La k c committee).writes j (fun i _ => r.paper.notes u i) ((atc r u j).stored (TodayCalls.lim r u (4 * j + 6))).older := Or.inr hM
    have e1 := (Rl.live_eq (TodayCalls.lim r u (4 * j + 6))).1
    have hb : j + 2 ≤ M.last := count_binds Rl hk hc (n := r.paper.notes u j) M (by rw [hW, e1]; exact hMw)
    have hkL : L.kind = "fast" := by rw [← e]; exact hkind
    refine ⟨(TodayCalls.lim r u (4 * j + 6)).pull L L, ?_, ?_⟩
    · change _ ∈ (lk r u (4 * j + 6)).locks
      rw [count_write h hu, Rl.write_eq (n := fun i _ => r.paper.notes u i) (o := r.paper.notes u j) hR fun H => count_past F h hu H]
      exact Or.inr ⟨rfl, L, ⟨⟨M, hMw, e⟩, hne⟩, rfl⟩
    · obtain ⟨k1, b1⟩ := stay (hf (4 * j + 6) le_rfl h1) hC hC hkL hkL
      exact ⟨k1, b1, by rw [← e]; exact hb⟩
  have same : ∀ {n n' : TodayCalls.State (nodes k c committee x)}, (lks n).locks = (lks n').locks → Has n' → Has n := fun e h => by
    change ∃ L', (j, L') ∈ (lks _).locks ∧ _
    rw [e]; exact h
  have quiet : ∀ t, t = 4 * (j + 1) + 2 ∨ t = 4 * (j + 1) + 3 → Has (r.state u t) → Has (r.within u t i) := fun t ht h => by
    rw [within_min]
    exact same (calls_quiet (r := r) (v := u) (t := t) (Q := False) (by omega) False.elim _ (Nat.min_le_right i _)).1 h
  obtain rfl | rfl | ht : t = 4 * (j + 1) + 2 ∨ t = 4 * (j + 1) + 3 ∨ 4 * (j + 1) + 4 ≤ t := by omega
  · exact quiet _ (Or.inl rfl) b0
  · exact quiet _ (Or.inr rfl) (same (wait_locks u (j + 1)).1 b0)
  obtain ⟨hq, htol⟩ := hq (by omega)
  obtain ⟨start, rest⟩ := vote_keeps h (v := u) (s := j + 1) Has (same (wait_locks u (j + 1)).2 b0) fun t i d ht hi ed e ⟨L', h3, h4, h5, h6⟩ => by
    obtain ⟨-, -, ⟨-, g⟩ | ⟨-, -, w, g1, g2, g3⟩⟩ := call_locks ed e
    · exact ⟨L', by rw [g]; exact h3, h4, h5, h6⟩
    · obtain ⟨k1, b1⟩ := stay (hq w (in_writes (by omega) hi g1)) h5 h5 h4 h4
      refine ⟨w.limits.pull L' L', ?_, k1, b1, h6⟩
      rw [g3]
      unfold check
      rw [g2]
      exact Or.inl ⟨L', h3, by omega, rfl⟩
  -- with the vote it moves again
  have settle : C ∈ (r.voting u (j + 1)).limits.cross → u ∈ r.paper.up (j + 1) 5 → ∀ n, SameView n (r.voting u (j + 1)) → Has n → Has (n.settle (j + 1)) := by
    rintro hcr hu5 n sv ⟨L', h3, h4, h5, h6⟩
    obtain ⟨r1, r2, -⟩ := sv.reads
    have hv : n.view (j + 1) = r.paper.view twoProposals u (j + 1) := by rw [← r2, view_eq h hu5]
    obtain ⟨k1, b1⟩ := stay (l := n.limits) (L' := givingUp cnt committee (j + 1) (n.view (j + 1)) L') (by rw [← r1]; exact hcr) h5 (Today.le_highestUpTo tree (hx.finite _) h5 (by rw [hv]; exact htol)) h4 h4
    exact ⟨_, ⟨L', h3, by omega, by dsimp only; rw [ite_eq_left (Nat.lt_succ_self j)]⟩, k1, b1, h6⟩
  obtain rfl | rfl : t = 4 * (j + 1) + 4 ∨ t = 4 * (j + 1) + 5 := by omega
  · refine start i (fun ⟨i', hi', e⟩ => settle ?_) i le_rfl
    obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
    have e2 : (r.voting u (j + 1)).known = (r.within u (4 * (j + 1) + 4) (p + 1)).known := by
      rw [e]
      exact (own_same fun a ha => ho a (List.take_subset_take_left _ (by omega) ha)).trans (own_same ho).symm
    change C ∈ ((r.voting u (j + 1)).known.limits x.record).cross
    rwa [e2]
  · exact (rest (settle (by rw [← lim_vote]; exact hf _ (by omega) le_rfl))).2 i

/-- The locks of a run do not depend on who the others are. -/
theorem locks_others {rank : B → Nat} {f : Record V B} {K : V → Nat → Known B} {q : Quick V B} {R : Chain.Run V B} {o : Nat → Set V} :
    signerLocks k c committee rank f K q { R with others := o } = signerLocks k c committee rank f K q R := by
  have e : ∀ Φ v s, q.stock (La k c committee) Φ (Fresh.fast k c) twoProposals { R with others := o } v s = q.stock (La k c committee) Φ (Fresh.fast k c) twoProposals R v s := by
    intro Φ v s
    induction s with
    | zero => rfl
    | succ s ih =>
      unfold Quick.stock
      rw [ih]
      rfl
  have hold : ∀ v t T, (signerLocks k c committee rank f K q { R with others := o }).holds v t T = (signerLocks k c committee rank f K q R).holds v t T := fun v t T => by
    change (((_ ∧ ∃ X ∈ Lock.block '' (q.stock (La k c committee) _ (Fresh.fast k c) twoProposals { R with others := o } v _).all, _) ∨ _) ∨ _) = _
    rw [e]
    rfl
  have write : ∀ v j, newLocks k c committee (fun v t => (K v t).limits f) (.fast k c) twoProposals q { R with others := o } v j = newLocks k c committee (fun v t => (K v t).limits f) (.fast k c) twoProposals q R v j := fun v j => by
    unfold newLocks
    dsimp only
    rw [show q.stock (Today.locks (fun _ A => A.ncard) committee k c) _ (Fresh.fast k c) twoProposals { R with others := o } v j = _ from e _ v j]
    rfl
  exact congrArg₂ (fun a b => (⟨a, b, _, _⟩ : Today.SignerLocks V B)) (funext fun v => funext fun t => funext fun T => hold v t T)
    (funext fun v => funext fun j => funext fun C => congrArg (fun S : Set (Lock B) => ∃ L ∈ S, C ≤ L.block) (write v j))

/-- **What moves finality in a run moves it with only those others whose vote reaches somebody.** -/
theorem trim_growing [Finite V] {e : Today.FinalityRun V B} {g z : Nat} (hm : ∀ s, (trim r).voters s ∪ (trim r).others s ⊆ committee s)
    (h : Today.Growing committee (signerLocks k c committee x.rank x.record r.knows (writes r) r.paper) r.paper x.record x.justified r.knows r.honest e g z) :
    Today.Growing committee (signerLocks k c committee x.rank x.record (trim r).knows (writes (trim r)) (trim r).paper) (trim r).paper x.record x.justified (trim r).knows (trim r).honest e g z := by
  rw [trim_knows, trim_writes, trim_paper, locks_others]
  obtain ⟨-, h2, h3, h4, h5, h6, ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, b1, b2, b3, b4⟩, h7⟩ := h
  exact ⟨hm, h2, h3, h4, h5, h6, ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, b1, b2, b3, b4⟩, h7⟩

/-- Nor for any quorum rule. -/
theorem trim_backedGrowing [Finite V] {e : Today.FinalityRun V B} {g z : Nat} {honest : Nat → Set V} {enough tested : B → Set V → Prop} (hm : ∀ s, (trim r).voters s ∪ (trim r).others s ⊆ committee s)
    (h : Today.BackedGrowing committee (signerLocks k c committee x.rank x.record r.knows (writes r) r.paper) r.paper x.record x.justified r.knows honest e enough tested g z) :
    Today.BackedGrowing committee (signerLocks k c committee x.rank x.record (trim r).knows (writes (trim r)) (trim r).paper) (trim r).paper x.record x.justified (trim r).knows honest e enough tested g z := by
  rw [trim_knows, trim_writes, trim_paper, locks_others]
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9, ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, b1, b2, b3, b4⟩, h10⟩ := h
  exact ⟨hm, h2, h3, h4, h5, h6, h7, h8, h9, ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, b1, b2, b3, b4⟩, h10⟩

end Consensus.Layers.Optimistic.Link
end
