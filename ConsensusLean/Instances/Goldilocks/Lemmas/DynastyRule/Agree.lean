module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Certs
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Certificates
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Certificates agree when each table is charged only when it is used

`f` and `g` give the faulty validators at the acceptance of each block of two chains. Each table is
charged with the faults of the blocks that it tested, and nobody is excused who was still honest at
the later of two acceptances. No fault at the end of a run occurs here: a validator that is
compromised after its tables tested their last block costs nothing. -/

namespace Consensus.Goldilocks.DynastyRule
open FG

variable {n : Nat}

/-- What the acceptance times of two chains `C` and `D` give. `f c` is the set of validators faulty
when the last block of the prefix `c` of `C` was accepted, `g` the same for `D`. -/
structure InUse (gp : FGParams) (C D : List (FGBlock gp.n))
    (f g : List (FGBlock gp.n) → Finset (Fin gp.n)) : Prop where
  left : ∀ c B p, c ++ [B] <+: C → run gp c = some p → ∀ T ∈ p.2.installed,
    Valset.Below (T.weights gp.n) (f (c ++ [B])) (1 / 3)
  right : ∀ d B p, d ++ [B] <+: D → run gp d = some p → ∀ T ∈ p.2.installed,
    Valset.Below (T.weights gp.n) (g (d ++ [B])) (1 / 3)
  later : ∀ c d, c <+: C → d <+: D → f c ⊆ g d ∨ g d ⊆ f c
  honest : ∀ c d, c <+: C → d <+: D → ∀ a ∈ c.flatMap (·.atts), ∀ b ∈ d.flatMap (·.atts),
    slashable a b → a.val ∈ f c ∪ g d

theorem slashable_symm {a b : Att n} (h : slashable a b) : slashable b a := by
  obtain ⟨hv, h₁ | h₂ | h₃⟩ := h
  · exact ⟨hv.symm, Or.inr (Or.inl h₁)⟩
  · exact ⟨hv.symm, Or.inl h₂⟩
  · exact ⟨hv.symm, Or.inr (Or.inr ⟨h₃.1.symm, h₃.2.2.1, h₃.2.1, h₃.2.2.2.symm⟩)⟩

theorem InUse.symm {gp : FGParams} {C D : List (FGBlock gp.n)} {f g} (h : InUse gp C D f g) :
    InUse gp D C g f where
  left := h.right
  right := h.left
  later c d hc hd := (h.later d c hd hc).symm
  honest c d hc hd a ha b hb hs := by
    have := h.honest d c hd hc b hb a ha (slashable_symm hs)
    rw [Finset.union_comm, hs.1]; exact this

theorem Unforked.symm {g : Nat} {c d : List (FGBlock n)} (h : Unforked g c d) : Unforked g d c := by
  rw [unforked_iff] at h ⊢
  exact ⟨fun B hB => h.1 B (by simpa [or_comm] using hB),
    fun p B p' B' hp hp' => h.2 p B p' B' hp.symm hp'.symm⟩

theorem Unforked.mono {g : Nat} {c d C D : List (FGBlock n)} (h : Unforked g C D) (hc : c <+: C)
    (hd : d <+: D) : Unforked g c d := by
  rw [unforked_iff] at h ⊢
  refine ⟨fun B hB => h.1 B ?_, fun p B p' B' hp hp' => h.2 p B p' B'
    (hp.imp (·.trans hc) (·.trans hd)) (hp'.imp (·.trans hc) (·.trans hd))⟩
  exact (List.mem_append.mp hB).elim (fun h => List.mem_append_left _ (hc.subset h))
    fun h => List.mem_append_right _ (hd.subset h)

/-- A finality count on `c` below its own height, and a crossing on `d` of the same height. -/
private def AgreeAt (gp : FGParams) (C D : List (FGBlock gp.n)) (j : Nat) : Prop :=
  ∀ c B d E x x' S T, c ++ [B] <+: C → d ++ [E] <+: D →
    (counting gp).FinalizesBy c B j x S → (counting gp).LeavesBy d E j x' T → x = x'

open Dynasty in
/-- Agreement below `j` puts every block finalized below `j` on the other chain. -/
private theorem finalBelow {gp : FG.FGParams} {C D c d : List (FG.FGBlock gp.n)} {j : Nat}
    {t : Dynasty.ChainState gp.n CanonApp} (hu : Unforked gp.genesis C D) (pc : c <+: C)
    (pd : d <+: D) (ih : ∀ h < j, AgreeAt gp C D h)
    (hd : replay (canon gp id) (link gp.genesis d) = some t) (hj : j ≤ t.h) :
    FinalBelow (canon gp id) (link gp.genesis c) (link gp.genesis d) j := by
  rw [finalBelow_iff]
  intro h root hh hf ⟨X, hX, hXr⟩
  obtain ⟨pre, suf, s, he, hs, h1, hhF, hF⟩ := (finality_iff _ _ _ _).mp hf
  obtain ⟨hm, hl⟩ := link_of_prefix (r := gp.genesis) (c := c) ⟨suf, he.symm⟩
  -- the prefix that finalizes `root`, and its certificate
  have hcs : (counting gp).chainState (pre.map (·.toFGBlock)) =
      some { s.toChainState with chain := pre.map (·.toFGBlock) } := by
    rcases same gp id pre with ⟨s', p, hs', hp, H⟩ | ⟨hs', -⟩
    · obtain rfl := Option.some.inj (hs.symm.trans hs')
      rw [chainState_eq, hp, Option.map_some, H.state]
    · rw [hs] at hs'; exact absurd hs' (by simp)
  obtain ⟨c₀, B₀, S, hc₀, hfin, -⟩ := ((counting gp).certified hcs).final (by dsimp only; omega)
  dsimp only at hfin
  rw [hhF, hF] at hfin
  -- the crossing of height `h` on `d`
  have hds : (counting gp).chainState d = some { t.toChainState with chain := d } := by
    rcases same gp id (link gp.genesis d) with ⟨s', p, hs', hp, H⟩ | ⟨hs', -⟩
    · obtain rfl := Option.some.inj (hd.symm.trans hs')
      rw [link_map] at hp H
      rw [chainState_eq, hp, Option.map_some, H.state]
    · rw [hd] at hs'; exact absurd hs' (by simp)
  obtain ⟨d₀, E₀, x', T, hd₀, hlea, hx', -⟩ := ((counting gp).certified hds).leaves h h1
    (by dsimp only; omega)
  obtain rfl := ih h hh c₀ B₀ d₀ E₀ root x' S T (hc₀.trans (hm.trans pc)) (hd₀.trans pd) hfin hlea
  have hne : root ≠ gp.genesis := by
    rw [unforked_iff] at hu
    have hXc : X.toFGBlock ∈ c := by
      rw [← link_map gp.genesis c]
      exact List.mem_map_of_mem hX
    exact fun e => hu.1 X.toFGBlock (List.mem_append_left _ (pc.subset hXc)) (hXr.trans e)
  simp only [FG.FGParams.roots, List.mem_cons, List.mem_map] at hx'
  rcases hx' with e | ⟨Y, hY, hYr⟩
  · exact absurd e hne
  · rw [← link_map gp.genesis d] at hY
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hY
    exact ⟨Z, hZ, hYr⟩

open Dynasty in
/-- Two counted certificates of one height share a signer who was honest at the later of the two
acceptances. -/
private theorem share {gp : FG.FGParams} {C D c d : List (FG.FGBlock gp.n)} {B E : FG.FGBlock gp.n}
    {f g : List (FG.FGBlock gp.n) → Finset (Fin gp.n)} {j : Nat}
    {s t : Dynasty.ChainState gp.n CanonApp} {a b : Cfg gp.n CanonApp} {S T : Finset (Fin gp.n)}
    (hu : Unforked gp.genesis C D) (h : InUse gp C D f g) (pc : c ++ [B] <+: C)
    (pd : d ++ [E] <+: D) (ih : ∀ h < j, AgreeAt gp C D h) (ih' : ∀ h < j, AgreeAt gp D C h)
    (hc : replay (canon gp id) (link gp.genesis (c ++ [B])) = some s)
    (hd : replay (canon gp id) (link gp.genesis (d ++ [E])) = some t)
    (hS : CountedAt (canon gp id) (link gp.genesis (c ++ [B])) j a S (link gp.genesis (c ++ [B])))
    (hT : CountedAt (canon gp id) (link gp.genesis (d ++ [E])) j b T (link gp.genesis (d ++ [E]))) :
    ∃ v ∈ S ∩ T, v ∉ f (c ++ [B]) ∪ g (d ++ [E]) := by
  have hau := authenticated (hu.mono pc pd)
  have hjs := (counted_lt_tip hc hS).le
  have hjt := (counted_lt_tip hd hT).le
  obtain ⟨p, ua, ub⟩ : ∃ p, Uses a p ∧ Uses b p := by
    by_cases hle : b.dynasty ≤ a.dynasty
    · obtain ⟨p, ua, ub, -⟩ := common_snapshot_of_agree _ hc hd hau hS hT
        (finalBelow hu pc pd ih hd hjt) hle
      exact ⟨p, ua, ub⟩
    · obtain ⟨p, ub, ua, -⟩ := common_snapshot_of_agree _ hd hc (outerAuthenticated_symm _ hau)
        hT hS (finalBelow hu.symm pd pc ih' hc hjs) (by omega)
      exact ⟨p, ua, ub⟩
  -- the common table is charged at both acceptances
  have charged : ∀ {X c : List (FG.FGBlock gp.n)} {B : FG.FGBlock gp.n} {a : Cfg gp.n CanonApp}
      {S : Finset (Fin gp.n)} {F : Finset (Fin gp.n)}, c ++ [B] <+: X →
      (∀ p, run gp c = some p → ∀ T ∈ p.2.installed, Valset.Below (T.weights gp.n) F (1 / 3)) →
      CountedAt (canon gp id) (link gp.genesis (c ++ [B])) j a S (link gp.genesis (c ++ [B])) →
      Uses a p → Valset.Below p.weights F (1 / 3) := by
    rintro X c B a S F - hF ⟨pre, B', suf, s, t, -, hcan, hs, -, rfl, -⟩ hp
    rw [link_snoc] at hcan
    obtain ⟨rfl, -⟩ := List.append_inj' hcan rfl
    rcases same gp id (link gp.genesis c) with ⟨s', q, hs', hq, H⟩ | ⟨hs', -⟩
    · obtain rfl := Option.some.inj (hs.symm.trans hs')
      rw [link_map] at hq H
      rcases hp with rfl | rfl
      · rw [← H.previous, Capture.snapshot_weights]
        exact hF q hq _ (by simp [Tables.installed])
      · rw [← H.current, Capture.snapshot_weights]
        exact hF q hq _ (by simp [Tables.installed])
    · rw [hs] at hs'; exact absurd hs' (by simp)
  have b1 := charged pc (fun p hp => h.left c B p pc hp) hS ua
  have b2 := charged pd (fun p hp => h.right d E p pd hp) hT ub
  have b3 : Valset.Below p.weights (f (c ++ [B]) ∪ g (d ++ [E])) (1 / 3) := by
    rcases h.later _ _ pc pd with hs | hs
    · rwa [Finset.union_eq_right.mpr hs]
    · rwa [Finset.union_eq_left.mpr hs]
  have q1 := dualQuorum_uses (countedAt_snapshots _ hS).2.2.2.2 ua
  have q2 := dualQuorum_uses (countedAt_snapshots _ hT).2.2.2.2 ub
  by_contra hn
  push Not at hn
  have hsub : mass p.weights (S ∩ T) ≤ mass p.weights (f (c ++ [B]) ∪ g (d ++ [E])) :=
    Finset.sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => Nat.zero_le _
  have hint := quorum_intersection p S T q1 q2
  have h3 : 3 * mass p.weights (f (c ++ [B]) ∪ g (d ++ [E])) < total p.weights := by
    have : (3 : ℚ) * mass p.weights (f (c ++ [B]) ∪ g (d ++ [E])) < total p.weights := by
      linarith [b3.2]
    exact_mod_cast this
  omega

private theorem agree (gp : FGParams) : ∀ j, ∀ {C D : List (FGBlock gp.n)}
    {f g : List (FGBlock gp.n) → Finset (Fin gp.n)}, Unforked gp.genesis C D → InUse gp C D f g →
    AgreeAt gp C D j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro C D f g hu h c B d E x x' S T pc pd hS hT
    obtain ⟨s, a, h1, k1, n1⟩ := final_counted hS
    obtain ⟨t, b, h2, k2, n2⟩ := leaves_counted hT
    obtain ⟨v, hv, hF⟩ := share hu h pc pd (fun i hi => ih i hi hu h)
      (fun i hi => ih i hi hu.symm h.symm) h1 h2 k1 k2
    obtain ⟨p, hp, e1, e2⟩ := n1 v (Finset.mem_inter.mp hv).1
    obtain ⟨q, hq, e3, e4, e5, -⟩ := n2 v (Finset.mem_inter.mp hv).2
    by_contra hx
    exact hF (e1 ▸ h.honest _ _ pc pd p hp q hq ⟨e1.trans e3.symm, Or.inl ⟨(j, x), by simp [e2], e4,
      by rw [e5]; exact fun h => hx h.symm⟩⟩)

/-- **A finality count agrees with a crossing** (`CertsAgree.final`), when every table is charged
only at the acceptances of the blocks that it tested. -/
theorem final_agrees_inUse (gp : FGParams) {C D c d : List (FGBlock gp.n)} {B E : FGBlock gp.n}
    {f g : List (FGBlock gp.n) → Finset (Fin gp.n)} {j x x' : Nat} {S T : Finset (Fin gp.n)}
    (hu : Unforked gp.genesis C D) (h : InUse gp C D f g) (pc : c ++ [B] <+: C)
    (pd : d ++ [E] <+: D) (hS : (counting gp).FinalizesBy c B j x S)
    (hT : (counting gp).LeavesBy d E j x' T) : x = x' :=
  agree gp j hu h c B d E x x' S T pc pd hS hT

/-- **Two justifications of one height agree** (`CertsAgree.justified`), under the same charge. -/
theorem justified_agrees_inUse (gp : FGParams) {C D c d : List (FGBlock gp.n)} {B E : FGBlock gp.n}
    {f g : List (FGBlock gp.n) → Finset (Fin gp.n)} {j x x' : Nat} {S T : Finset (Fin gp.n)}
    (hu : Unforked gp.genesis C D) (h : InUse gp C D f g) (pc : c ++ [B] <+: C)
    (pd : d ++ [E] <+: D) (hS : (counting gp).JustifiesBy c B j x S)
    (hT : (counting gp).JustifiesBy d E j x' T) : x = x' := by
  obtain ⟨s, a, h1, k1, n1⟩ := leaves_counted (Or.inl hS)
  obtain ⟨t, b, h2, k2, n2⟩ := leaves_counted (Or.inl hT)
  obtain ⟨v, hv, hF⟩ := share hu h pc pd (fun i _ => agree gp i hu h)
    (fun i _ => agree gp i hu.symm h.symm) h1 h2 k1 k2
  obtain ⟨p, hp, e1, e2, e3, e4⟩ := n1 v (Finset.mem_inter.mp hv).1
  obtain ⟨q, hq, f1, f2, f3, f4⟩ := n2 v (Finset.mem_inter.mp hv).2
  by_contra hx
  exact hF (e1 ▸ h.honest _ _ pc pd p hp q hq ⟨e1.trans f1.symm, Or.inr (Or.inr
    ⟨e2.trans f2.symm, e4 hS, f4 hT, by rw [e3, f3]; exact hx⟩)⟩)

end Consensus.Goldilocks.DynastyRule
end
