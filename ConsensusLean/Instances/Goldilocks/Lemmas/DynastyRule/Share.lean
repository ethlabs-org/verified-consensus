module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Today
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Captures
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # What shared proofs use about the dynasty rule

`faulty_fail` (sleepy, outage), `honest_pass` (healthy), `quorum_weighedBy`, and
`counted_share_of_budget`: two counted certificates of one height share a signer outside the
faulty set, from the table budgets and the absence of slashable pairs alone. -/

namespace Consensus.Goldilocks.Dynasty

private theorem mass_le {n : Nat} (w : Weight (Fin n)) {A B : Finset (Fin n)} (h : A ⊆ B) :
    mass w A ≤ mass w B :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _

/-- Every table that `c` tested a block with charges `F` less than a third. -/
def TestedBelow (gp : FGParams) (c : List (FGBlock gp.n)) (F : Finset (Fin gp.n)) : Prop :=
  ∀ pre B suf s, c = pre ++ B :: suf → replay gp pre = some s →
    Valset.Below s.cfg.previous.weights F (1 / 3) ∧ Valset.Below s.cfg.current.weights F (1 / 3)

/-- Nobody outside `F` signed a slashable pair, one half on each chain. -/
def NoEvidence {n : Nat} (c d : List (FGBlock n)) (F : Finset (Fin n)) : Prop :=
  ∀ a ∈ c.flatMap (·.atts), ∀ b ∈ d.flatMap (·.atts), FG.slashable a b → a.val ∈ F

theorem testedBelow_iff {gp : FGParams} {c : List (FGBlock gp.n)} {F : Finset (Fin gp.n)} :
    TestedBelow gp c F ↔ ∀ pre B suf s, c = pre ++ B :: suf → replay gp pre = some s →
      Valset.Below s.cfg.previous.weights F (1 / 3) ∧
      Valset.Below s.cfg.current.weights F (1 / 3) := Iff.rfl

theorem noEvidence_iff {n : Nat} {c d : List (FGBlock n)} {F : Finset (Fin n)} :
    NoEvidence c d F ↔ ∀ a ∈ c.flatMap (·.atts), ∀ b ∈ d.flatMap (·.atts),
      FG.slashable a b → a.val ∈ F := Iff.rfl

private theorem no_badAt {gp : FGParams} {c d : List (FGBlock gp.n)} {F : Finset (Fin gp.n)}
    (hb : TestedBelow gp c F) (he : NoEvidence c d F) (j : Nat) : ¬ BadAt gp c d j := by
  intro bad
  obtain ⟨a, b, pa, pb, qa, qb, E, cc, cd, hc, -, -, -, ua, -, -, -, -, hpos, -, ev, bound⟩ :=
    (badAt_iff gp c d j).mp bad
  obtain ⟨pre, B, suf, s, t, hcs, -, hs, -, rfl, -⟩ := hc
  have hE : E ⊆ F := fun x hx => by
    obtain ⟨a, ha, b, hb, hax, -, hsl, -⟩ := ev x hx
    exact hax ▸ he a ha b hb hsl
  have hF : Valset.Below pa.weights F (1 / 3) := by
    rcases ua with rfl | rfl
    exacts [(hb pre B suf s hcs hs).1, (hb pre B suf s hcs hs).2]
  have h3 : 3 * mass pa.weights F < total pa.weights := by
    have : (3 : ℚ) * mass pa.weights F < total pa.weights := by linarith [hF.2]
    exact_mod_cast this
  have := mass_le pa.weights hE
  omega

theorem counted_lt_tip {gp : FGParams} {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) {j : Nat}
    {a : Cfg gp.n gp.registry.App} {S : Finset (Fin gp.n)} {cc : List (FGBlock gp.n)}
    (h : CountedAt gp c j a S cc) : j < s.h := by
  obtain ⟨pre, B, suf, u, t, he, -, hu, ht, rfl, -, arm⟩ := h
  have tip : ∀ p q v, c = p ++ q → replay gp p = some v → v.h ≤ s.h := fun p q v he hv =>
    (history_le_tip gp hc v (by
      rw [he]; exact (history_mono gp p q).subset (history_tip gp hv))).1
  rcases arm with ⟨p, hb, rfl, -⟩ | ⟨rfl, hlt, -⟩
  · have hm := (bestFinal_mem u.cfg (countingState u B) hb).1
    rw [(countingState_fields u B).2.2.2.2] at hm
    have ho := replay_ordered gp hu
    have h1 := (ho.pending p hm).2
    have h2 := ho.hj_lt_h
    have h3 := tip pre (B :: suf) u he hu
    omega
  · exact hlt.trans_le (tip (pre ++ [B]) suf t (by simp [he]) (by rw [replay_append, hu]; exact ht))

private theorem noEvidence_symm {n : Nat} {c d : List (FGBlock n)} {F : Finset (Fin n)}
    (h : NoEvidence c d F) : NoEvidence d c F := by
  intro a ha b hb hs
  have hs' : FG.slashable b a := by
    obtain ⟨hv, h₁ | h₂ | h₃⟩ := hs
    · exact ⟨hv.symm, Or.inr (Or.inl h₁)⟩
    · exact ⟨hv.symm, Or.inl h₂⟩
    · exact ⟨hv.symm, Or.inr (Or.inr ⟨h₃.1.symm, h₃.2.2.1, h₃.2.1, h₃.2.2.2.symm⟩)⟩
  exact hs.1 ▸ h b hb a ha hs'

/-- **Two counted certificates of one height share a signer outside `F`**, if every table the two
chains tested with charges `F` less than a third and nobody outside `F` signed a slashable pair
across them. No order between the tables and no condition on lower heights is needed. -/
theorem counted_share_of_budget (gp : FGParams) {j : Nat} {c d cc cd : List (FGBlock gp.n)}
    {s t : ChainState gp.n gp.registry.App} {a b : Cfg gp.n gp.registry.App}
    {S T F : Finset (Fin gp.n)}
    (hc : replay gp c = some s) (hd : replay gp d = some t) (ha : OuterAuthenticated gp c d)
    (hS : CountedAt gp c j a S cc) (hT : CountedAt gp d j b T cd)
    (bc : TestedBelow gp c F) (bd : TestedBelow gp d F) (he : NoEvidence c d F) :
    ∃ v ∈ S ∩ T, v ∉ F := by
  have below : ∀ {c cfg Q cand}, TestedBelow gp c F → CountedAt gp c j cfg Q cand →
      Valset.Below cfg.previous.weights F (1 / 3) ∧ Valset.Below cfg.current.weights F (1 / 3) := by
    rintro c cfg Q cand hb ⟨pre, B, suf, u, -, hcs, -, hu, -, rfl, -⟩
    exact hb pre B suf u hcs hu
  obtain ⟨p, ua, ub⟩ : ∃ p, Uses a p ∧ Uses b p := by
    by_cases hle : b.dynasty ≤ a.dynasty
    · obtain ⟨p, ua, ub, -⟩ := common_snapshot_of_countedAt gp hc hd ha hS hT
        (counted_lt_tip hd hT) (fun ⟨i, _, _, h⟩ => no_badAt bc he i h) hle
      exact ⟨p, ua, ub⟩
    · obtain ⟨p, ub, ua, -⟩ := common_snapshot_of_countedAt gp hd hc
        (outerAuthenticated_symm gp ha) hT hS (counted_lt_tip hc hS)
        (fun ⟨i, _, _, h⟩ => no_badAt bd (noEvidence_symm he) i h) (by omega)
      exact ⟨p, ua, ub⟩
  exact dualQuorum_share ua ub (below bc hS) (below bd hT)
    (countedAt_snapshots gp hS).2.2.2.2 (countedAt_snapshots gp hT).2.2.2.2

end Consensus.Goldilocks.Dynasty

namespace Consensus.Goldilocks.DynastyRule
open FG

variable (gp : FGParams)

/-- The rule on a chain that is not refused. -/
theorem quorum_on {c : List (FGBlock gp.n)} {p : ChainState gp.n × Tables} (h : run gp c = some p)
    (A : Finset (Fin gp.n)) : (quorum gp).On c A ↔ p.2.Passes A := by
  unfold QuorumRule.On
  rw [quorum_pass, h]
  exact decide_eq_true_iff

/-- **Healthy**: with less than a third of both tables in `F`, everybody else is a quorum. -/
theorem honest_pass {c : List (FGBlock gp.n)} {p : ChainState gp.n × Tables}
    (h : run gp c = some p) {F : Finset (Fin gp.n)}
    (hF : ∀ C ∈ p.2.installed, Valset.Below (C.weights gp.n) F (1 / 3)) :
    (quorum gp).On c (Finset.univ \ F) := by
  refine (quorum_on gp h _).mpr (Tables.passes_iff.mpr fun C hC => ?_)
  obtain ⟨h0, hb⟩ := hF C hC
  have he : mass (C.weights gp.n) (Finset.univ \ F) + mass (C.weights gp.n) F =
      total (C.weights gp.n) := Finset.sum_sdiff (Finset.subset_univ F)
  have h3 : 3 * mass (C.weights gp.n) F < total (C.weights gp.n) := by
    have : (3 : ℚ) * mass (C.weights gp.n) F < total (C.weights gp.n) := by linarith
    exact_mod_cast this
  exact ⟨h0, by omega⟩

/-- **Sleepy and outage**: if `F` is short of two thirds in one of the two tables, or that table
has no weight, then `F` is not a quorum. -/
theorem faulty_fail {c : List (FGBlock gp.n)} {p : ChainState gp.n × Tables}
    (h : run gp c = some p) {F : Finset (Fin gp.n)}
    (hF : ∃ C ∈ p.2.installed, total (C.weights gp.n) = 0 ∨
      3 * mass (C.weights gp.n) F < 2 * total (C.weights gp.n)) : ¬ (quorum gp).On c F := by
  intro hq
  obtain ⟨C, hC, hF⟩ := hF
  have := Tables.passes_iff.mp ((quorum_on gp h F).mp hq) C hC
  omega

/-- The tables that test the child of a chain, as snapshots; none for a refused chain. -/
def snapshots (c : List (FGBlock gp.n)) : List (Snapshot (Fin gp.n)) :=
  match run gp c with
  | some s => s.2.installed.map (Capture.snapshot gp.n)
  | none => []

theorem snapshots_eq {c : List (FGBlock gp.n)} {p : ChainState gp.n × Tables}
    (h : run gp c = some p) : snapshots gp c =
      [p.2.previous.snapshot gp.n, p.2.current.snapshot gp.n] := by
  unfold snapshots
  rw [h]
  rfl

/-- **The rule is two thirds of each of its tables.** -/
theorem quorum_weighedBy (c : List (FGBlock gp.n)) (A : Finset (Fin gp.n)) :
    (quorum gp).On c A ↔ snapshots gp c ≠ [] ∧ ∀ p ∈ snapshots gp c,
      0 < total p.weights ∧ 2 * total p.weights ≤ 3 * mass p.weights A := by
  unfold snapshots
  cases h : run gp c with
  | none =>
    simp [quorum_none h A]
  | some s =>
    rw [quorum_on gp h, Tables.passes_iff]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Capture.snapshot_weights]
    exact ⟨fun H => ⟨by simp [Tables.installed], H⟩, fun H => H.2⟩

/-- **Two quorums of one test meet.** -/
theorem quorum_meet {c : List (FGBlock gp.n)} {S T : Finset (Fin gp.n)}
    (hS : (quorum gp).On c S) (hT : (quorum gp).On c T) : (S ∩ T).Nonempty :=
  (quorum gp).meet hS hT

end Consensus.Goldilocks.DynastyRule
end
