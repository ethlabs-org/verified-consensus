module
public import ConsensusLeanTest.Layers.Check.QuickChain

public section

/-! # Optimistic confirmation: the block of a sole honest proposer

Not part of the design and not measured.

All votes of the slot go to this block. A voter can have an optimistic lock on it already, which
rests on the votes of the slot that came before its own. Then its head is the block, and it votes
for its head. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}

namespace Slot
variable {s : Nat} (T : Slot k c committee rank Φ dom q r s)
include T

/-- **Voters vote for the proposal of a sole leader**, and for nothing beyond it. -/
theorem leader {p : V} {Q : Proposal V B} (ho : r.OnlyLeader s p Q) : ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = Q.block := by
  have h := T.chain
  have hc := T.counts
  have ht := h.tree
  have hb := (TwoProposers.twoProposalsOk V B).1
  obtain ⟨hlead, honly⟩ := ho
  obtain ⟨hp, hlt, hD, H, hH, hbd⟩ := h.proposes s p Q (hlead ▸ rfl)
  rw [hD] at hH
  obtain ⟨X, hX, h1, h2⟩ := hH
  rw [show forHead Φ dom p s (r.look p s 4 (4 * s + 4)).time = Φ p (4 * s + 4) from forHead_propose] at hX h1 h2
  set S := r.look p s 4 (4 * s + 4)
  have hl : heard S.all ⊆ committee s ∧ FewTwice count committee s S.all := T.looked (show Backed _ (r.seen p s 4) from backed_of le_rfl)
  -- blocks with enough votes at the proposer
  let Has : B → Prop := fun C => Majority count s S.resolved S.all C ∨ Heavy count committee s S C
  have has : ∀ {C}, (Carried (wide k c committee rank Φ dom q) q r s) C → (Φ p (4 * s + 4)).root ≤ C → Has C := by
    intro C hC hr
    rcases hC with hC | hC
    · exact Or.inl (T.counted.all s C T.good.toOnTime hC p (h.before s 2 4 (by omega) hp) (4 * s + 4) (by omega) (fun x hx => hr.trans (hC x hx)) p 4 _ _ (resolved_mono h hp (by omega) (by omega) le_rfl) (backed_of le_rfl))
    · exact Or.inr (T.quick_heavy hC (h.before s 3 4 (by omega) hp) (by omega) hr (resolved_mono h hp (by omega) (by omega) le_rfl) (h.keeps s 4 (by omega) p hp 3 (by omega)))
  have single : ∀ {C}, Has C → ∃ x Y, (x, Y) ∈ S.resolved ∧ C ≤ Y ∧ x ∉ votedTwice S.all := fun hC => hC.elim (Chain.supporter hc) fun hC => hC.supporter hc hl.2
  have one : ∀ {C E}, Has C → Has E → OneChain C E := fun hC hE => hC.elim
    (fun hC => hE.elim (share look_sub hc ht hC) fun hE => (Heavy.majority hc ht look_sub hl.1 hE hC).symm)
    fun hC => hE.elim (Heavy.majority hc ht look_sub hl.1 hC) (Heavy.one hc ht look_sub hl.2 hC)
  obtain ⟨Z, ⟨hZ, hrZ⟩, top⟩ := greatest (S := {C | Has C ∧ (Φ p (4 * s + 4)).root ≤ C}) ((T.knows.finite p (4 * s + 4)).subset fun C hC =>
      have ⟨_, _, hY, hCY, _⟩ := single hC.1
      T.knows.below p _ _ hY.2.1 C hCY) ⟨_, has (T.root_carried (by omega)) le_rfl, le_rfl⟩ fun C hC E hE => one hC.1 hE.1
  have low : ∀ {C}, (Carried (wide k c committee rank Φ dom q) q r s) C → C ≤ Z := fun hC => (T.carried_one hC (T.root_carried (v := p) (t := 4 * s + 4) (by omega))).elim (·.trans hrZ) fun hr => top ⟨has hC hr, hr⟩
  -- the proposer passes the highest of them
  have free : ∀ {v t E}, t ≤ 4 * (s + 1) + 1 → E ∈ r.has v t → Z ≤ E → E ∈ (Φ v t).stop := fun ht hE hZE => T.law.free _ (s + 1) _ ht _ hE fun u i hi X hX => (low (T.holds_carried (by omega) hX)).trans hZE
  have hZp : Z ∈ r.has p (4 * s + 4) := let ⟨_, _, hY, hCY, _⟩ := single hZ; T.knows.below p _ _ hY.2.1 Z hCY
  have hXZ : X ≤ Z := by
    rcases hX.1 with rfl | hX
    · exact hrZ
    · rcases binds_from hX with ⟨Y, hY, h3⟩ | ⟨h3, -⟩
      · exact h3.trans (low (T.holds_carried le_rfl hY))
      · change 4 * s + 4 = 4 * s + 5 at h3; omega
  have hZs := free (by omega) hZp le_rfl
  have cr : ∀ E, X < E → E ≤ Z → E ∈ (Φ p (4 * s + 4)).cross := fun E h3 h4 => ⟨(hX.2 (Or.inl rfl)).trans h3.le, Z, hZs, h4⟩
  have hZH := hZ.elim (fun hZ => (walkPasses V B count rank _ _ s S X Z H look_sub hc ht (T.finite p _) hXZ hZ cr h1 h2).2)
    fun hZ => (heavy_passes look_sub hc ht (T.finite p _) hXZ hl.1 hl.2 hZ cr h1 h2).2
  have hHQ : H = Q.parent := hbd.symm
  obtain ⟨place, hplace⟩ := T.rule.order (s + 1)
  suffices key : ∀ n, ∀ w ∈ r.voters (s + 1), place w = n → r.vote (s + 1) w = Q.block from fun w hw => key _ w hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro w hw rfl
  have hws := h.joined s hw
  obtain ⟨H', ⟨X', hX', h1', h2'⟩, hpk, hea⟩ := h.votes s w hw
  -- who votes early votes for a proposal, and there is only this one
  by_cases he : w ∈ r.early (s + 1)
  · obtain ⟨Q', hQ', hv⟩ := hea he
    rw [hv, honly w hws hQ']
  have hrw : (Φ w (4 * s + 5)).root ≤ Z := low (T.root_carried (by omega))
  have hZQ : Z ≤ Q.block := (walk_le hZH).trans (hHQ.le.trans hlt.le)
  have hrec : r.received (s + 1) w = {Q} := (honly w hws).antisymm (Set.singleton_subset_iff.2 (T.good.proposal (p, Q) (hlead ▸ rfl) w hws he (hrw.trans hZQ)))
  have hQr : Q ∈ r.received (s + 1) w := hrec ▸ rfl
  have hcov : H ⋖ Q.block := hHQ ▸ T.rule.direct _ _ Q hQr
  have hQw : Q.block ∈ r.has w (4 * s + 5) := (h.onParent _ _ Q hQr).2
  have al : Alike {X | (Φ p (4 * s + 4)).root ≤ X ∧ (Φ w (4 * s + 5)).root ≤ X} S (r.view twoProposals w s) := leader_view h hb T.good hp hD hws he hrec
  have alZ : Alike {E | Z ≤ E} S (r.view twoProposals w s) := ⟨al.1, fun x hx E => ⟨(al.2 x hx E).1, fun hE => (al.2 x hx E).2 ⟨hrZ.trans hE, hrw.trans hE⟩⟩⟩
  rw [show (wide k c committee rank Φ dom q).ballot = twoProposals from rfl] at hX' h1' h2'
  rw [show forHead Φ dom w s (r.view twoProposals w s).time = (Φ w (4 * s + 5)).inside (dom w s) from forHead_vote] at hX' h1' h2'
  have hd := T.domain
  -- from `Z` on, each block with enough votes has a vote, so both may stop there
  have stop : ∀ {E}, Z ≤ E → (∃ x Y, (x, Y) ∈ S.resolved ∧ E ≤ Y ∧ x ∉ votedTwice S.all) → E ∈ (Φ p (4 * s + 4)).stop ∧ E ∈ (Φ w (4 * s + 5)).stop := fun hE ⟨x, Y, hY, hEY, hx⟩ =>
    ⟨free (by omega) (T.knows.below p _ _ hY.2.1 _ hEY) hE, free (by omega) (Walk.sees h T.knows (Or.inr rfl) (((alZ.2 x hx Y).2 (hE.trans hEY)).1 hY) hEY) hE⟩
  have near : ∀ {E : B}, E ≤ Q.block → E ∈ dom w s := fun h3 => hd.proposed w s Q hQr _ h3
  have voted : ∀ {E}, (byScore count rank (Φ p (4 * s + 4)).cross (Φ p (4 * s + 4)).stop s S).counts E → ∃ x Y, (x, Y) ∈ S.resolved ∧ E ≤ Y ∧ x ∉ votedTwice S.all := by
    intro E hE
    by_contra hn
    -- otherwise only those who voted twice count, and they are fewer than the voters
    have e : support S.resolved S.all E = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x ⟨⟨Y, hY, h3⟩, h4⟩ => hn ⟨x, Y, hY, h3, once_iff.2 h4⟩
    have h3 : count s (heard S.all) < 2 * score count s S E := hE
    rw [score_eq hc, e, hc.empty] at h3
    have h4 : votedTwice S.all ⊆ r.others s \ r.voters s := twice_others h fun x X hX => ⟨p, 4, hX⟩
    have h5 := hc.union s (votedTwice S.all) (r.voters s)
    rw [show votedTwice S.all ∩ r.voters s = ∅ from Set.eq_empty_iff_forall_notMem.2 fun x hx => (h4 hx.1).2 hx.2, hc.empty] at h5
    have h6 := hc.mono s (votedTwice S.all ∪ r.voters s) (heard S.all) (Set.union_subset (fun x ⟨X, _, hX, _⟩ => ⟨X, hX⟩) fun x hx =>
      ⟨_, h.keeps s 4 (by omega) p hp 2 (by omega) (T.good.arrive x hx p (h.before s 2 4 (by omega) hp))⟩)
    have h7 := hc.mono s _ _ (h4.trans Set.sdiff_subset)
    have h8 : count s (r.others s) < count s (r.voters s) := T.good.majority
    omega
  have hZs' := stop le_rfl (single hZ)
  have hZd : Z ∈ ((Φ w (4 * s + 5)).inside (dom w s)).stop := ⟨hZs'.2, fun _ => near hZQ⟩
  have in' : ∀ {E}, E ∈ (Φ w (4 * s + 5)).stop → E ∈ dom w s → E ∈ ((Φ w (4 * s + 5)).inside (dom w s)).stop := fun h3 h4 => ⟨h3, fun _ => h4⟩
  obtain ⟨a1, a2⟩ := walkAlong (cross' := ((Φ w (4 * s + 5)).inside (dom w s)).cross) (stop' := ((Φ w (4 * s + 5)).inside (dom w s)).stop) alZ hZs hZd (fun E h3 hE => by
    have hEs := stop h3.le (voted hE)
    exact ⟨fun _ => ⟨hrZ.trans h3.le, E, hEs.1, le_rfl⟩, fun _ h4 => ⟨hrw.trans h3.le, E, in' hEs.2 (near (h4.trans hcov.1.le)), le_rfl⟩, fun _ => hEs.1,
      fun ⟨_, W, ⟨_, h4⟩, h5⟩ => in' hEs.2 (hd.below w s W (h4 ⟨Z, hZs'.2, near hZQ⟩) E h5)⟩) hZH h2
  have hent : Q.block ∈ (wide k c committee rank Φ dom q).enters w s := by
    change Q.block ∈ (forHead Φ dom w s (4 * s + 5)).cross
    rw [show forHead Φ dom w s (4 * s + 5) = (Φ w (4 * s + 5)).inside (dom w s) from forHead_vote]
    exact ⟨hrw.trans hZQ, _, in' (free (by omega) hQw hZQ) (near le_rfl), le_rfl⟩
  -- where the walk of the voter starts
  have hXQ : X' ≤ Q.block := by
    rcases hX'.1 with rfl | hX'
    · exact hrw.trans hZQ
    · rcases binds_from hX' with ⟨Y, hY, h3⟩ | ⟨-, E, hE, h3⟩
      · exact (h3.trans (low (T.holds_carried le_rfl hY))).trans hZQ
      · obtain ⟨x, hx, h4, h5⟩ := T.early_voter hE
        exact (h3.trans h4).trans (ih _ (hplace w hw E hE x hx h5) x hx rfl).le
  have cr' : ∀ E, X' < E → E ≤ Z → E ∈ ((Φ w (4 * s + 5)).inside (dom w s)).cross := fun E h3 h4 => ⟨(hX'.2 (Or.inl rfl)).trans h3.le, Z, hZd, h4⟩
  have agree : X' ≤ H → H' = H := by
    intro hXH
    rcases ht _ _ H hXH (walk_le hZH) with h3 | h3
    · have hl' := T.view_looked hws
      have hf := (T.finite w (4 * s + 5)).subset (inside_sub (D := dom w s))
      have h4 := hZ.elim (fun hZ => (walkPasses V B count rank _ _ s _ X' Z H' view_sub hc ht hf h3 ((alZ.majority fun _ h => h).1 hZ) cr' h1' h2').2)
        fun hZ => (heavy_passes view_sub hc ht hf h3 hl'.1 hl'.2 (hZ.alike alZ fun _ h => h) cr' h1' h2').2
      exact ends_unique h4 a1 h2' a2 (fun _ _ => rfl) fun _ _ _ => Iff.rfl
    · exact ends_unique h1' (on_walk ht a1 h3 hXH) h2' a2 (fun _ _ => rfl) fun _ _ _ => Iff.rfl
  rw [show r.open (wide k c committee rank Φ dom q) w s = {Q} from Set.ext fun Q' => ⟨fun h => hrec ▸ h.1, fun h => by obtain rfl : Q' = Q := h; exact ⟨hQr, hent⟩⟩] at hpk
  by_cases hXH : X' ≤ H
  · obtain rfl := agree hXH
    rcases hpk with ⟨Q', hQ', -, h3⟩ | ⟨h3, -⟩
    · rw [h3, Set.mem_singleton_iff.1 hQ']
    · exact absurd hHQ.symm (h3 Q rfl)
  -- the voter holds a lock on the proposal
  obtain rfl : X' = Q.block := by
    have h3 := (ht _ _ _ hXQ hcov.1.le).resolve_left hXH
    exact hXQ.lt_or_eq.resolve_left fun h4 => hcov.2 (lt_of_le_not_ge h3 hXH) h4
  have hQs : Q.block ∈ ((Φ w (4 * s + 5)).inside (dom w s)).stop := in' (free (by omega) hQw hZQ) (near le_rfl)
  have end' : (byScore count rank ((Φ w (4 * s + 5)).inside (dom w s)).cross ((Φ w (4 * s + 5)).inside (dom w s)).stop s (r.view twoProposals w s)).children Q.block = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun E hE => ?_
    have hZE : Z ≤ E := hZQ.trans hE.1.1.le
    have hcE : (byScore count rank (Φ p (4 * s + 4)).cross (Φ p (4 * s + 4)).stop s S).counts E := by
      change count s (heard S.all) < 2 * score count s S E
      rw [alike_all alZ, alZ.score fun _ h => hZE.trans h]
      exact hE.2.2 hQs
    obtain ⟨x, Y, hY, hEY, hx⟩ := voted hcE
    have hQ1 := (stop hZQ ⟨x, Y, hY, hE.1.1.le.trans hEY, hx⟩).1
    refine (h2 ▸ (⟨hcov, ⟨hrZ.trans hZQ, _, hQ1, le_rfl⟩, fun _ => ?_⟩ : Q.block ∈ (byScore count rank (Φ p (4 * s + 4)).cross (Φ p (4 * s + 4)).stop s S).children H) : Q.block ∈ (∅ : Set B))
    have h3 := hc.mono s (votedTwice S.all ∪ support S.resolved S.all E) (votedTwice S.all ∪ support S.resolved S.all Q.block) (Set.union_subset_union_right _ fun x ⟨⟨Y, hY, h3⟩, h4⟩ => ⟨⟨Y, hY, hE.1.1.le.trans h3⟩, h4⟩)
    change count s (heard S.all) < 2 * score count s S Q.block
    change count s (heard S.all) < 2 * score count s S E at hcE
    unfold score at hcE ⊢
    omega
  obtain rfl : Q.block = H' := by
    rcases h1'.cases_head with h3 | ⟨E, hE, -⟩
    · exact h3
    · exact (end' ▸ hE.1 : E ∈ (∅ : Set B)).elim
  rcases hpk with ⟨Q', hQ', h3, -⟩ | ⟨-, h3⟩
  · rw [Set.mem_singleton_iff.1 hQ'] at h3
    exact absurd h3 hlt.ne
  · exact h3
end Slot

namespace Given
variable (G : Given k c committee rank Φ dom q r)
include G

theorem live : (Quick.outcome q (wide k c committee rank Φ dom q) r).Live k 0 := by
  intro s p Q hs ho _ s' h1 h2 v hv
  have g : ∀ i ≤ s', (Quick.outcome q (wide k c committee rank Φ dom q) r).good i := fun i hi => (Nat.lt_or_ge s i).elim (fun h => h2 i h hi) fun h => hs.1 i (Nat.zero_le i) h
  have h3 : (Outcome.AllVoteFor (Run.outcome r (wide k c committee rank Φ dom q))) (s + 1) Q.block := fun w hw => ((G.slot fun i hi => g i (by omega)).leader ho w hw).ge
  refine (G.slot g).confirms ?_ hv
  rcases Nat.lt_or_ge (s + 1) s' with h4 | h4
  · obtain ⟨n, rfl⟩ : ∃ n, s' = n + 1 := ⟨s' - 1, by omega⟩
    exact G.later (s := s + 1) (fun i hi => g i (by omega)) (Or.inl (Or.inl h3)) n (by omega) fun i hi => g i (by omega)
  · obtain rfl : s' = s + 1 := by omega
    exact h3

theorem quick_live : q.Live count committee (Quick.outcome q (wide k c committee rank Φ dom q) r) k 0 := by
  intro s p Q hs hon ho hq v hv hv'
  have T := G.slot fun i => hs.1 i (Nat.zero_le i)
  have h := G.chain
  have exact' : ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = Q.block := T.leader ho
  have hon : r.OnTime (wide k c committee rank Φ dom q).toCount (s + 1) := hon
  obtain ⟨x₀, hx₀⟩ := G.counted.someone _ hon
  have low : ∀ {X}, Carried (wide k c committee rank Φ dom q) q r s X → X ≤ Q.block := fun hX => (T.next (Or.inl hX) x₀ hx₀).trans (exact' x₀ hx₀).le
  have hv2 := h.before (s + 1) 2 6 (by omega) hv'
  have hr : (Φ v (4 * (s + 1) + 2)).root ≤ Q.block := low (T.root_carried le_rfl)
  have there : ∀ x ∈ r.voters (s + 1), r.vote (s + 1) x ∈ r.has v (4 * (s + 1) + 2) := fun x hx => hon.blocks x hx v hv2 (hr.trans (exact' x hx).ge)
  have passes : ThreeQuarters count committee (s + 1) (r.look v (s + 1) 2 (4 * (s + 1) + 2)) Q.block := by
    have h2 := Set.ncard_le_ncard (s := r.voters (s + 1) ∩ committee (s + 1)) (t := backers (r.look v (s + 1) 2 (4 * (s + 1) + 2)) Q.block ∩ committee (s + 1))
      (fun x ⟨hx, hc⟩ => ⟨⟨_, ⟨hon.arrive x hx v hv2, there x hx, (h.roots v _).le.trans (hr.trans (exact' x hx).ge)⟩, (exact' x hx).ge⟩, hc⟩) (Set.toFinite _)
    exact hq.trans (Nat.mul_le_mul_left 4 h2)
  refine G.rule.must v s hv hv2 Q.block hr passes (fun M hM => ?_) fun w hw => ?_
  · obtain (hM | hM) | hM := hM
    · exact Or.inr (low (T.holds_carried le_rfl (stock_holds (Or.inl hM))))
    · exact Or.inr (low (T.holds_carried le_rfl (stock_holds (Or.inr hM))))
    · rw [stock_new] at hM; exact hM.elim
  · obtain ⟨x, hx, h2⟩ := (G.sound (s + 1)).voted v w hw
    exact Or.inr (h2.trans (exact' x hx).le)
end Given
end

end Consensus.Layers.Optimistic
end
