module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Certs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.ReadPaths

public section

/-! # Conflicting finalized chains share a table

`conflict_shares`: two finalized chains that conflict each have, past their fork, a block that
passed a test, one table is used in both tests, and a third of its weight signed a slashable pair. -/

namespace Consensus.Goldilocks.DynastyRule
open FG TableRule

variable {n : Nat}

/-- The child `b` of a chain with state and tables `p` contains a passing test. -/
def Tested (p : ChainState n × Tables) (b : FGBlock n) : Prop :=
  (∃ q ∈ (tally p.1 b).pending, p.2.Passes ((tally p.1 b).fin q.1)) ∨
    p.2.Passes (tally p.1 b).target ∨ p.2.Passes (tally p.1 b).prog

theorem tested_iff (p : ChainState n × Tables) (b : FGBlock n) : Tested p b ↔
    (∃ q ∈ (tally p.1 b).pending, p.2.Passes ((tally p.1 b).fin q.1)) ∨
      p.2.Passes (tally p.1 b).target ∨ p.2.Passes (tally p.1 b).prog := Iff.rfl

private theorem link_prefix {r : Nat} {c C : List (FGBlock n)} (h : c <+: C) :
    link r c <+: link r C := by
  obtain ⟨t, rfl⟩ := h
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t B ih =>
    rw [← List.append_assoc, link_snoc]
    exact ih.trans (List.prefix_append _ _)

private theorem link_of_prefix {r : Nat} {c : List (FGBlock n)} {pre : List (Dynasty.FGBlock n)}
    (h : pre <+: link r c) : pre.map (·.toFGBlock) <+: c ∧
      link r (pre.map (·.toFGBlock)) = pre := by
  have hm : pre.map (·.toFGBlock) <+: c := by
    have := h.map (·.toFGBlock); rwa [link_map] at this
  refine ⟨hm, ?_⟩
  have hl : (link r (pre.map (·.toFGBlock))).length = pre.length := by
    have := congrArg List.length (link_map r (pre.map (·.toFGBlock)))
    simpa using this
  exact List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le (link_prefix hm) h hl.le) hl

/-- The opening of a finalized chain, in the terms of `run`. -/
private theorem opening {gp : FGParams} {c d : List (FGBlock gp.n)}
    {pre suf : List (Dynasty.FGBlock gp.n)} {B : Dynasty.FGBlock gp.n} {j : Nat}
    {u : Dynasty.ChainState gp.n Dynasty.CanonApp} {votes : Finset (Fin gp.n)}
    {t : Snapshot (Fin gp.n)} (he : link gp.genesis c = pre ++ B :: suf)
    (hu : Dynasty.replay (Dynasty.canon gp id) pre = some u)
    (hc : Dynasty.CountedAt (Dynasty.canon gp id) (link gp.genesis c) j u.cfg votes (pre ++ [B]))
    (ht : Dynasty.Uses u.cfg t) (hn : ¬ pre ++ [B] <+: link gp.genesis d) :
    ∃ c₁ b c₂ p, c = c₁ ++ b :: c₂ ∧ run gp c₁ = some p ∧ ¬ c₁ ++ [b] <+: d ∧ Tested p b ∧
      ∃ C ∈ p.2.installed, C.snapshot gp.n = t := by
  have hB : pre ++ [B] <+: link gp.genesis c := ⟨suf, by rw [he]; simp⟩
  obtain ⟨-, hl⟩ := link_of_prefix hB
  have hcm := link_map gp.genesis c
  rw [he, List.map_append, List.map_cons] at hcm
  rcases same gp id pre with ⟨s, p, hs, hp, H⟩ | ⟨hs, -⟩
  swap
  · rw [hu] at hs; exact absurd hs (by simp)
  obtain rfl := Option.some.inj (hu.symm.trans hs)
  have hP : ∀ A, p.2.Passes A ↔ Dynasty.dualQuorum u.cfg A := fun A => by
    rw [← quorum_on gp hp, quorum_eq gp id, Dynasty.dynastyQuorum_on gp id hs]
  refine ⟨_, _, _, p, hcm.symm, hp, fun h => hn ?_, ?_, ?_⟩
  · rw [← hl, List.map_append]; exact link_prefix h
  · obtain ⟨pre', B', suf', s', t', -, hcan, hs', -, hcfg, hQ, arm⟩ := hc
    obtain ⟨rfl, hB'⟩ := List.append_inj' hcan rfl
    obtain rfl : B = B' := (List.cons.inj hB').1
    obtain rfl := Option.some.inj (hu.symm.trans hs')
    have h := Dynasty.foldl_chain B.atts { u.toChainState with s := B.slot }
      (pre.map (·.toFGBlock))
    have e1 : (tally p.1 B.toFGBlock).pending = (Dynasty.countingState u B).pending := by
      rw [tally_eq, H.state]; exact congrArg (·.pending) h
    have e2 : (tally p.1 B.toFGBlock).fin = (Dynasty.countingState u B).fin := by
      rw [tally_eq, H.state]; exact congrArg (·.fin) h
    have e3 : (tally p.1 B.toFGBlock).target = (Dynasty.countingState u B).target := by
      rw [tally_eq, H.state]; exact congrArg (·.target) h
    have e4 : (tally p.1 B.toFGBlock).prog = (Dynasty.countingState u B).prog := by
      rw [tally_eq, H.state]; exact congrArg (·.prog) h
    obtain ⟨F, hF, hf, -⟩ := Dynasty.finalizedCountingState_eq u.cfg (Dynasty.countingState u B)
    rw [tested_iff, e1, e2, e3, e4]
    rcases arm with ⟨q, hb, hq, hv⟩ | ⟨-, -, ⟨-, hv⟩ | ⟨-, -, hv⟩⟩
    · exact Or.inl ⟨q, (Dynasty.bestFinal_mem _ _ hb).1,
        (hP _).mpr (Dynasty.bestFinal_mem _ _ hb).2⟩
    · refine Or.inr (Or.inl ((hP _).mpr ?_))
      rw [← hv.trans (congrArg (·.target) hf)]; exact hQ
    · refine Or.inr (Or.inr ((hP _).mpr ?_))
      rw [← hv.trans (congrArg (·.prog) hf)]; exact hQ
  · rcases ht with rfl | rfl
    · exact ⟨p.2.previous, by simp [Tables.installed], H.previous⟩
    · exact ⟨p.2.current, by simp [Tables.installed], H.current⟩

private theorem capture_unique {gp : FGParams} {C D : List (FGBlock gp.n)}
    (hu : Unforked gp.genesis C D) {S T : Capture} (hS : S.Of gp.genesis C)
    (hT : T.Of gp.genesis D) (h : S.block = T.block) : S.requests = T.requests := by
  have mem : ∀ {pre : List (FGBlock gp.n)} {B E}, pre ++ [B] <+: E → B ∈ E :=
    fun h => h.subset (by simp)
  rw [Capture.of_iff] at hS hT
  rw [unforked_iff] at hu
  rcases hS with ⟨b1, r1⟩ | ⟨p1, B1, h1, b1, r1⟩ <;> rcases hT with ⟨b2, r2⟩ | ⟨p2, B2, h2, b2, r2⟩
  · rw [r1, r2]
  · exact absurd (b2.symm.trans (h.symm.trans b1)) (hu.1 B2 (List.mem_append_right _ (mem h2)))
  · exact absurd (b1.symm.trans (h.trans b2)) (hu.1 B1 (List.mem_append_left _ (mem h1)))
  · obtain ⟨rfl, rfl⟩ := hu.2 _ _ _ _ (Or.inl h1) (Or.inr h2) (b1.symm.trans (h.trans b2))
    rw [r1, r2]

/-- **Conflicting finalized chains share a table.** The chains `C` and `D` finalize the tips of
their prefixes `c` and `d`, and these conflict. Then each prefix has, past the fork, a block with a
passing test, one table is used in both tests, and a third of its weight signed a slashable pair. -/
theorem conflict_shares (gp : FGParams) {C D c d : List (FGBlock gp.n)}
    {s t l r : ChainState gp.n × Tables} (hC : run gp C = some s) (hD : run gp D = some t)
    (hc : run gp c = some l) (hd : run gp d = some r) (pc : c <+: C) (pd : d <+: D)
    (hu : Unforked gp.genesis C D) (fc : s.1.F = l.1.L) (fd : t.1.F = r.1.L)
    (jc : s.1.hF ≤ l.1.h) (jd : t.1.hF ≤ r.1.h) (hn : ¬ Consensus.Compatible c d) :
    ∃ H E c₁ b c₂ d₁ e d₂ p q, c = c₁ ++ b :: c₂ ∧ d = d₁ ++ e :: d₂ ∧
      run gp c₁ = some p ∧ run gp d₁ = some q ∧ ¬ c₁ ++ [b] <+: d ∧ ¬ d₁ ++ [e] <+: c ∧
      Tested p b ∧ Tested q e ∧ (∃ T ∈ p.2.installed, T.requests = H) ∧
      (∃ T ∈ q.2.installed, T.requests = H) ∧ 0 < total (Valset.weightsOf gp.n H) ∧
      total (Valset.weightsOf gp.n H) ≤ 3 * mass (Valset.weightsOf gp.n H) E ∧
      ∀ v ∈ E, ∃ x ∈ C.flatMap (·.atts), ∃ y ∈ D.flatMap (·.atts), x.val = v ∧ slashable x y := by
  obtain ⟨s', hs, Hs⟩ := linked_same hC
  obtain ⟨t', ht, Ht⟩ := linked_same hD
  obtain ⟨l', hl, Hl⟩ := linked_same hc
  obtain ⟨r', hr, Hr⟩ := linked_same hd
  have nil : ∀ {X Y : List (FGBlock gp.n)}, X = [] ∨ Y = [] → Consensus.Compatible X Y := by
    rintro X Y (rfl | rfl)
    exacts [Or.inl List.nil_prefix, Or.inr List.nil_prefix]
  have tip : ∀ {X : List (FGBlock gp.n)} {p : ChainState gp.n × Tables}
      {u : Dynasty.ChainState gp.n Dynasty.CanonApp}, run gp X = some p → Same gp X u p → X ≠ [] →
      ∃ B ∈ link gp.genesis X, B.root = u.L := by
    intro X p u hp H hX
    obtain ⟨B, hB, hBr⟩ := run_latest gp hp hX
    rw [← link_map gp.genesis X] at hB
    obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hB
    exact ⟨B', hB', hBr.trans (congrArg (·.L) H.state)⟩
  have F : ∀ {X : List (FGBlock gp.n)} {p : ChainState gp.n × Tables}
      {u : Dynasty.ChainState gp.n Dynasty.CanonApp}, Same gp X u p →
      p.1.F = u.F ∧ p.1.L = u.L ∧ p.1.hF = u.hF ∧ p.1.h = u.h := fun H =>
    ⟨congrArg (·.F) H.state, congrArg (·.L) H.state, congrArg (·.hF) H.state,
      congrArg (·.h) H.state⟩
  have hau := authenticated hu
  have hinc : ¬ Consensus.Compatible (link gp.genesis c) (link gp.genesis d) := by
    intro h
    refine hn (h.imp (fun h => ?_) fun h => ?_)
    all_goals have := h.map (·.toFGBlock); rwa [link_map, link_map] at this
  have conflict := Dynasty.read_prefix_conflict _ hs ht hl hr hau (link_prefix pc)
    (link_prefix pd) ((F Hs).1.symm.trans (fc.trans (F Hl).2.1))
    ((F Ht).1.symm.trans (fd.trans (F Hr).2.1)) (tip hc Hl fun h => hn (nil (Or.inl h)))
    (tip hd Hr fun h => hn (nil (Or.inr h))) hinc
  obtain ⟨j, q, E, -, -, -, pos, ev, bound, ⟨p1, B1, s1, u1, v1, e1, h1, k1, o1, m1⟩,
      p2, B2, s2, u2, v2, e2, h2, k2, o2, m2⟩ :=
    Dynasty.read_path_accountability _ hs ht hau conflict hl hr (link_prefix pc) (link_prefix pd)
      ((F Hs).2.2.1 ▸ (F Hl).2.2.2 ▸ jc) ((F Ht).2.2.1 ▸ (F Hr).2.2.2 ▸ jd)
  obtain ⟨c₁, b, c₂, x, a1, a2, a3, a4, S, hS, hSq⟩ := opening e1 h1 k1 o1 m1
  obtain ⟨d₁, e, d₂, y, b1, b2, b3, b4, T, hT, hTq⟩ := opening e2 h2 k2 o2 m2
  have of : ∀ {X : List (FGBlock gp.n)} {p : ChainState gp.n × Tables} {Z : Capture} {Y},
      run gp X = some p → Z ∈ p.2.installed → X <+: Y → Z.Of gp.genesis Y := by
    intro X p Z Y hp hZ hXY
    have h := capture_of gp hp
    simp only [Tables.installed, List.mem_cons, List.not_mem_nil, or_false] at hZ
    have h' : Z.Of gp.genesis X := by rcases hZ with rfl | rfl; exacts [h.1, h.2.1]
    rw [Capture.of_iff] at h' ⊢
    exact h'.imp_right fun ⟨pre, D, hp, hr⟩ => ⟨pre, D, hp.trans hXY, hr⟩
  have hreq : S.requests = T.requests := capture_unique hu
    (of a2 hS (List.IsPrefix.trans ⟨b :: c₂, a1.symm⟩ pc))
    (of b2 hT (List.IsPrefix.trans ⟨e :: d₂, b1.symm⟩ pd))
    ((Capture.snapshot_root gp.n S).symm.trans
      ((congrArg Snapshot.captureRoot (hSq.trans hTq.symm)).trans (Capture.snapshot_root gp.n T)))
  have hw : Valset.weightsOf gp.n S.requests = q.weights :=
    (Capture.snapshot_weights gp.n S).symm.trans (congrArg Snapshot.weights hSq)
  have back : ∀ {X : List (FGBlock gp.n)} {a}, a ∈ (link gp.genesis X).flatMap (·.atts) →
      a ∈ X.flatMap (·.atts) := by
    intro X a ha
    rw [← link_map gp.genesis X, List.flatMap_map]; exact ha
  refine ⟨S.requests, E, c₁, b, c₂, d₁, e, d₂, x, y, a1, b1, a2, b2, a3, b3, a4, b4, ⟨S, hS, rfl⟩,
    ⟨T, hT, hreq.symm⟩, hw ▸ pos, ?_, fun v hv => ?_⟩
  · rw [hw]; omega
  · obtain ⟨x, hx, y, hy, hxv, -, hxy, -⟩ := ev v hv
    exact ⟨x, back hx, y, back hy, hxv, hxy⟩

end Consensus.Goldilocks.DynastyRule
end
