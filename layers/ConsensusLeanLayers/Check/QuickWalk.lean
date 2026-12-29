module
public import ConsensusLeanLayers.Check.QuickRound

public section

/-! # The walk of today fits these proofs

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}

/-! What the locks rest on, for the walk of today. -/

theorem holds_fixed {v s X} (hX : X ∈ (wide k c committee rank Φ dom q).holds r v s) : (∃ j < s, Fixed q r j X) ∨ Quickly q s X ∨ Crowded committee r (s + 1) ∧ Quickly q (s + 1) X := way_holds_fixed hX
theorem stock_holds {v s} {L : Lock B} (hL : L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v s).older ∨ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v s).recent) : L.block ∈ (wide k c committee rank Φ dom q).holds r v s := way_stock_holds hL
theorem binds_from {v s S X} (hX : X ∈ (wide k c committee rank Φ dom q).binds r v s S) : (∃ Y ∈ (wide k c committee rank Φ dom q).holds r v s, X ≤ Y) ∨ S.time = 4 * s + 5 ∧ ∃ w ∈ q v (s + 1) 1, X ≤ w.block := way_binds_from hX
theorem vetoes_from {v s X} (hX : X ∈ (wide k c committee rank Φ dom q).vetoes r v s) : (∃ Y ∈ (wide k c committee rank Φ dom q).holds r v s, X ≤ Y) ∨ ∃ w ∈ q.all v (s + 1), X ≤ w.block := way_vetoes_from hX

/-- **Voters vote for the proposal of a sole leader**, and for nothing beyond it. -/
theorem walk_leader {s lo : Nat} (T : Common k c committee rank Φ dom q r s lo) {p : V} {Q : Proposal V B} (ho : r.OnlyLeader s p Q) : ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = Q.block := by
  have h := T.chain
  have hc := T.counts
  have ht := h.tree
  have hb := (TwoProposers.twoProposalsOk V B).1
  obtain ⟨hlead, honly⟩ := ho
  obtain ⟨hp, hlt, hD, H, hH, hbd⟩ := h.proposes s p Q (hlead ▸ rfl)
  -- who votes early votes for a proposal, and there is only this one
  have one : ∀ w ∈ r.voters (s + 1), w ∈ r.early (s + 1) → r.vote (s + 1) w = Q.block := fun w hw he =>
    let ⟨_, _, _, hea⟩ := h.votes s w hw
    let ⟨_, hQ', hv⟩ := hea he
    hv.trans (congrArg _ (honly w (h.joined s hw) hQ'))
  by_cases hall : ∀ w ∈ r.voters (s + 1), w ∈ r.early (s + 1)
  · exact fun w hw => one w hw (hall w hw)
  push Not at hall
  obtain ⟨w₀, hw₀, he₀⟩ := hall
  rw [hD] at hH
  obtain ⟨X, hX, h1, h2⟩ := hH
  rw [show forHead Φ dom p s (r.look p s 4 (4 * s + 4)).time = Φ p (4 * s + 4) from forHead_propose] at hX h1 h2
  set S := r.look p s 4 (4 * s + 4)
  obtain ⟨Z, hZ, hrZ, low, behind⟩ := T.top hp (T.root p hp ⟨w₀, hw₀, he₀⟩)
  have low : ∀ {C}, Carried (wide k c committee rank Φ dom q) q r s C → C ≤ Z := fun {C} => low C
  have A := T.ahead Z (fun _ => low) behind p hp
  obtain ⟨W, hWs, hZW⟩ := (A w₀ hw₀ he₀).leads
  have single := hZ.supporter hc
  have hXZ : X ≤ Z := by
    rcases hX.1 with rfl | hX
    · exact hrZ
    · exact low (T.binds p hp X hX)
  have hRX := hX.2 (Or.inl rfl)
  have cr : ∀ E, X < E → E ≤ Z → E ∈ (Φ p (4 * s + 4)).cross := fun E h3 h4 => ⟨hRX.trans h3.le, W, hWs, h4.trans hZW⟩
  have hZH := (wins_passes look_sub hc ht (T.finite p _) hXZ hZ cr h1 h2).2
  have hHQ : H = Q.parent := hbd.symm
  have hZH' := walk_le hZH
  -- the proposer builds on a stop
  have hHc : H ∈ (Φ p (4 * s + 4)).cross := by
    rcases hZH.cases_tail with rfl | ⟨Y, -, h3⟩
    · exact ⟨hrZ, W, hWs, hZW⟩
    · exact h3.1.2.1
  have hHs : H ∈ (Φ p (4 * s + 4)).stop := by
    by_contra hs
    obtain ⟨h3, U, hU, hHU⟩ := hHc
    obtain ⟨D, hcov, hDU⟩ := cover ((T.finite p (4 * s + 4)).subset fun D (h : H < D ∧ D ≤ U) => ⟨h3.trans h.1.le, U, hU, h.2⟩) (hHU.lt_of_ne fun e => hs (e ▸ hU))
    exact (h2 ▸ (⟨hcov, ⟨h3.trans hcov.1.le, U, hU, hDU⟩, fun h => absurd h hs⟩ : D ∈ (byScore count rank (Φ p (4 * s + 4)).cross (Φ p (4 * s + 4)).stop s S).children H) : D ∈ (∅ : Set B))
  have voted : ∀ {E}, (byScore count rank (Φ p (4 * s + 4)).cross (Φ p (4 * s + 4)).stop s S).counts E → ∃ x Y, (x, Y) ∈ S.resolved ∧ E ≤ Y ∧ x ∉ votedTwice S.all := fun hE => Walk.good_vote hc h T.good.toOnTime hp hE
  have hasp : ∀ {E}, (∃ x Y, (x, Y) ∈ S.resolved ∧ E ≤ Y ∧ x ∉ votedTwice S.all) → E ∈ r.has p (4 * s + 4) := fun ⟨_, _, hY, hEY, _⟩ => T.knows.below p _ _ hY.2.1 _ hEY
  -- the proposer has its head: it was voted for, or `Z` is no stop
  have hHp : H ∈ r.has p (4 * s + 4) := by
    by_cases hZs : Z ∈ (Φ p (4 * s + 4)).stop
    · clear hHQ hHc hHs hZH' h1 h2 hbd
      induction hZH with
      | refl => exact hasp single
      | tail h3 h4 ih => exact hasp (voted (h4.1.2.2 ((A w₀ hw₀ he₀).after Z le_rfl hZs _ ih (walk_le h3))))
    · exact ((A w₀ hw₀ he₀).early hZs).1 hHs
  obtain ⟨place, hplace⟩ := T.rule.order (s + 1)
  suffices key : ∀ n, ∀ w ∈ r.voters (s + 1), place w = n → r.vote (s + 1) w = Q.block from fun w hw => key _ w hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro w hw rfl
  have hws := h.joined s hw
  obtain ⟨H', ⟨X', hX', h1', h2'⟩, hpk, -⟩ := h.votes s w hw
  by_cases he : w ∈ r.early (s + 1)
  · exact one w hw he
  have A := A w hw he
  have hrw : (Φ w (4 * s + 5)).root ≤ Z := low (T.root' w hw)
  have hHQ' : H ≤ Q.block := hHQ.le.trans hlt.le
  have hZQ : Z ≤ Q.block := hZH'.trans hHQ'
  have hrec : r.received (s + 1) w = {Q} := (honly w hws).antisymm (Set.singleton_subset_iff.2 (T.good.proposal (p, Q) (hlead ▸ rfl) w hws he (hrw.trans hZQ)))
  have hQr : Q ∈ r.received (s + 1) w := hrec ▸ rfl
  have hcov : H ⋖ Q.block := hHQ ▸ T.rule.direct _ _ Q hQr
  have hQw : Q.block ∈ r.has w (4 * s + 5) := (h.onParent _ _ Q hQr).2
  have al : Alike {X | (Φ p (4 * s + 4)).root ≤ X ∧ (Φ w (4 * s + 5)).root ≤ X} S (r.view twoProposals w s) := leader_view h hb T.good hp hD hws he hrec
  have alZ : Alike {E | Z ≤ E} S (r.view twoProposals w s) := ⟨al.1, fun x hx E => ⟨(al.2 x hx E).1, fun hE => (al.2 x hx E).2 ⟨hrZ.trans hE, hrw.trans hE⟩⟩⟩
  rw [show (wide k c committee rank Φ dom q).ballot = twoProposals from rfl] at hX' h1' h2'
  rw [show forHead Φ dom w s (r.view twoProposals w s).time = (Φ w (4 * s + 5)).inside (dom w s) from forHead_vote] at hX' h1' h2'
  have hd := T.domain
  have hasw : ∀ {E}, E ≤ Q.block → E ∈ r.has w (4 * s + 5) := fun h3 => T.knows.below w _ _ hQw _ h3
  have near : ∀ {E : B}, E ≤ Q.block → E ∈ dom w s := fun h3 => hd.proposed w s Q hQr _ h3
  have hHw : H ∈ (Φ w (4 * s + 5)).stop := A.alike H hZH' hHs (hasw hHQ')
  have hQs : Q.block ∈ ((Φ w (4 * s + 5)).inside (dom w s)).stop := ⟨A.after' H hZH' hHw _ hQw hHQ', fun _ => near le_rfl⟩
  have inner : ∀ {E}, E ∈ ((Φ w (4 * s + 5)).inside (dom w s)).stop → E ∈ dom w s := fun h3 => h3.2 ⟨H, hHw, near hHQ'⟩
  have cw : ∀ {E}, Z ≤ E → E ≤ Q.block → E ∈ ((Φ w (4 * s + 5)).inside (dom w s)).cross := fun h3 h4 => ⟨hrw.trans h3, _, hQs, h4⟩
  -- what the voter may cross, and what counts if it comes with the proposal, the proposer may cross
  have back : ∀ {D}, D ∈ r.has p (4 * s + 4) → Z ≤ D → D ∈ ((Φ w (4 * s + 5)).inside (dom w s)).stop → D ∈ (Φ p (4 * s + 4)).stop := fun h3 h5 h4 =>
    A.alike' _ h5 h4.1 h3
  obtain ⟨a1, a2⟩ := climb (cross' := ((Φ w (4 * s + 5)).inside (dom w s)).cross) (stop' := ((Φ w (4 * s + 5)).inside (dom w s)).stop) alZ
    (fun E h3 h4 => ⟨fun h5 => ⟨A.alike E h3 h5 (hasw (h4.trans hHQ')), fun _ => near (h4.trans hHQ')⟩,
      fun h5 => back (T.knows.below p _ _ hHp _ h4) h3 h5⟩)
    (fun E h3 _ h4 => cw h3.le (h4.trans hHQ')) (fun Y E h3 h4 hYE hE hcE => by
      obtain ⟨-, U, hU, hEU⟩ := hE
      have hZE := h3.trans hYE.1.le
      have hro : (Φ p (4 * s + 4)).root ≤ E := hrZ.trans hZE
      by_cases hUp : U ∈ r.has p (4 * s + 4)
      · exact ⟨hro, U, back hUp (hZE.trans hEU) hU, hEU⟩
      have low' : E ≤ Q.block → E ∈ (Φ p (4 * s + 4)).cross := fun h6 => by
        rcases h4.eq_or_lt with rfl | h7
        · exact ⟨hro, E, A.after _ hZH' hHs _ (hasp (voted (hcE hHs))) hYE.1.le, le_rfl⟩
        · refine ⟨hro, H, hHs, ?_⟩
          rcases ht _ _ _ h6 hHQ' with h8 | h8
          · exact h8
          · exact h8.lt_or_eq.elim (fun h8 => absurd h8 (hYE.2 h7)) fun h8 => h8.ge
      by_cases hZs : Z ∈ (Φ p (4 * s + 4)).stop
      · have h6 := hasp (voted (hcE (A.after _ le_rfl hZs _ (T.knows.below p _ _ hHp _ h4) h3)))
        exact ⟨hro, E, A.after _ le_rfl hZs _ h6 hZE, le_rfl⟩
      rcases (A.early hZs).2.2 U (inner hU) with h5 | ⟨Q', hQ', h5⟩
      · exact absurd ((T.good.relay 3 (by omega) (by omega) w (h.before s 3 5 (by omega) hws) p hp (by omega)).2 U h5 (hro.trans hEU)) hUp
      obtain rfl : Q' = Q := honly w hws hQ'
      rcases h5 with h5 | h5 | h5
      · exact low' (hEU.trans h5)
      · exact (ht _ _ _ hEU h5).elim low' fun h6 => h6.lt_or_eq.elim (fun h6 => absurd h6 (hYE.2 (h4.trans_lt hcov.1))) fun h6 => low' h6.ge
      · exact absurd (h5 p _ (hHQ ▸ hHp)) hUp) hZH h2
  have hent : Q.block ∈ (wide k c committee rank Φ dom q).enters w s := by
    change Q.block ∈ (forHead Φ dom w s (4 * s + 5)).cross
    rw [show forHead Φ dom w s (4 * s + 5) = (Φ w (4 * s + 5)).inside (dom w s) from forHead_vote]
    exact cw hZQ le_rfl
  -- where the walk of the voter starts
  have hXQ : X' ≤ Q.block := by
    rcases hX'.1 with rfl | hX'
    · exact hrw.trans hZQ
    · rcases T.locks w hw X' (by rw [Run.locks, used_view hws]; exact hX') with h3 | ⟨E, hE, h3⟩
      · exact (low h3).trans hZQ
      · obtain ⟨x, hx, h4, h5⟩ := T.early_voter hE (Nat.le_succ_of_le T.from')
        exact (h3.trans h4).trans (ih _ (hplace w hw E hE x hx h5) x hx rfl).le
  have cr' : ∀ E, X' < E → E ≤ Z → E ∈ ((Φ w (4 * s + 5)).inside (dom w s)).cross := fun E h3 h4 => ⟨(hX'.2 (Or.inl rfl)).trans h3.le, _, hQs, h4.trans hZQ⟩
  have agree : X' ≤ H → H' = H := by
    intro hXH
    rcases ht _ _ H hXH hZH' with h3 | h3
    · have h4 := (wins_passes view_sub hc ht ((T.finite w (4 * s + 5)).subset (inside_sub (D := dom w s))) h3 (hZ.alike alZ fun _ h => h) cr' h1' h2').2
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
  have end' : (byScore count rank ((Φ w (4 * s + 5)).inside (dom w s)).cross ((Φ w (4 * s + 5)).inside (dom w s)).stop s (r.view twoProposals w s)).children Q.block = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun E hE => ?_
    have hZE : Z ≤ E := hZQ.trans hE.1.1.le
    have hcE : (byScore count rank (Φ p (4 * s + 4)).cross (Φ p (4 * s + 4)).stop s S).counts E := by
      change count s (heard S.all) < 2 * score count s S E
      rw [alike_all alZ, alZ.score fun _ h => hZE.trans h]
      exact hE.2.2 hQs
    obtain ⟨x, Y, hY, hEY, hx⟩ := voted hcE
    have hQ1 := A.after _ hZH' hHs _ (hasp ⟨x, Y, hY, hE.1.1.le.trans hEY, hx⟩) hHQ'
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
/-- **The walk of today fits.** -/
instance : (Way.walk (V := V) rank).Works k c committee Φ dom q r where
  reads G := clearReads (rank := rank) G.counts G.domain G.knows G.finite G.chain G.law
  votes G s w hw :=
    have ⟨H, hH, hp⟩ := voter_head G.chain hw
    ⟨H, hH, (TwoProposers.twoProposalsOk V B).1.up _ _ _ _ _ (fun Q hQ => (G.chain.onParent _ _ Q hQ.1).1) hp⟩
  passes := by
    rintro lo G s C hs w hw hC hr hin L hL H ⟨X, hX, hwk, he⟩
    have one : OneChain C X := hX.1.elim (fun e => by rw [e, forHead_root]; exact Or.inr hr) (hL X)
    refine one.elim (·.trans (walk_le hwk)) fun hle => ?_
    have hin : (forHead Φ dom w s (r.view twoProposals w s).time).Fits C := by
      change (forHead Φ dom w s (4 * s + 5)).Fits C
      rwa [forHead_vote]
    rcases hin with hin | hin
    · exact walk_le (wins_passes view_sub G.counts G.chain.tree ((G.finite w _).subset forHead_sub) hle hC
        (fun E h1 h2 => cross_between hin ((hX.2 (Or.inl rfl)).trans h1.le) h2) hwk he).2
    · exact (hin.trans (hX.2 (Or.inl rfl))).trans (walk_le hwk)
  leader _ _ T _ _ ho := walk_leader T ho
end

end Consensus.Layers.Optimistic
end
