module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Effective
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Link
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Held
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Counted
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchorRoute
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Count
import Mathlib.Tactic.Ring

public section

/-! # Fresh finality on a chain, from four anchors

Three height steps within the timeout finalize the first anchor on the chain itself
(`coverage_of_anchor_window`). So the block that makes the third step has what `FreshFinal` asks
for (`fresh_of_anchors`). On a run, `FinalAnchors` is all that the healthy proofs still owe
(`TraceLink.freshFinal`). -/

namespace Consensus.Goldilocks.DynastyRule
open FG TableRule

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- The first block at or above a height, on the way to a held block that is there. -/
private theorem reaches {A B : NodeBlock P ACP} (h : st.Anc A B) {j : Nat}
    (hA : (st.σ A.root).h < j) (hB : j ≤ (st.σ B.root).h) :
    ∃ Y ∈ st.tree, ∃ Z ∈ st.tree, Z.parent = some Y.root ∧ st.Anc A Z ∧ st.Anc Z B ∧
      (st.σ Y.root).h < j ∧ j ≤ (st.σ Z.root).h := by
  induction h with
  | refl => omega
  | @tail Y Z hAY hp ih =>
    by_cases hj : j ≤ (st.σ Y.root).h
    · obtain ⟨Y', hY', Z', hZ', hpar, h1, h2, h3, h4⟩ := ih hj
      exact ⟨Y', hY', Z', hZ', hpar, h1, h2.tail hp, h3, h4⟩
    · exact ⟨Y, hp.1, Z, hp.2.1, hp.2.2, hAY.tail hp, .refl, by omega, hB⟩

/-- **Fresh finality from anchors.** If the height grows by three from a held block `A` to a held
block `B`, within the timeout, then the chain of `B` has a block `Z` that advances the height and at
which the chain has finalized `A` or a later block. -/
theorem fresh_of_anchors (hQ : P.fg.quorum = quorum P.fg) (hr : st.Reachable acp₀)
    {A B : NodeBlock P ACP} (hAB : st.Anc A B) (hpos : 0 < A.slot)
    (hadv : (st.σ A.root).h + 3 ≤ (st.σ B.root).h) (hsl : B.slot ≤ A.slot + P.fg.δt) :
    ∃ a Z p q, a ++ [Z] <+: (st.σ B.root).chain ∧ run P.fg a = some p ∧
      run P.fg (a ++ [Z]) = some q ∧ p.1.h < q.1.h ∧ 0 < q.1.hF ∧
      A.slot ≤ slotOf (a ++ [Z]) q.1.F ∧ Z.slot ≤ B.slot := by
  obtain ⟨Y, hY, Z, hZ, hpar, hAZ, hZB, hlt, hle⟩ := reaches hAB (by omega) hadv
  have hZs := ProtocolBlocks.slot_le_of_anc hr hZB
  obtain ⟨F, hF, hAF⟩ := ProtocolBlocks.coverage_of_anchor_window hr hZ hAZ hle (hZs.trans hsl)
  have hch := ProtocolBlocks.held_chain_step hr hY hZ hpar
  obtain ⟨p, hp, hpσ⟩ := held_run hQ hr hY
  obtain ⟨q, hq, hqσ⟩ := held_run hQ hr hZ
  have hFr : F.root = (st.σ Z.root).F := hr.blocks_root hF
  have hFm : F ∈ st.tree := by change st.blocks F.root = some F; rwa [hFr]
  have hAFs := ProtocolBlocks.slot_le_of_anc hr hAF
  have inj := (Store.accepted_tree _ _ _ _ hr).2.1.1
  have hgen := (Store.accepted_tree _ _ _ _ hr).2.2.1
  have hne : F ≠ P.genesisBlock acp₀ := by
    rintro rfl
    have : (P.genesisBlock acp₀).slot = 0 := rfl
    omega
  have hhF : 0 < (st.σ Z.root).hF ∧ st.Anc F Z := by
    refine ⟨?_, ?_⟩
    · rcases ProtocolBlocks.fin_pair_self_entry hr hZ with ⟨h, -⟩ | ⟨W, hW, -, h, -⟩
      · exact absurd (inj hFm hgen (hFr.trans h)) hne
      · have := (FG.chain_invariants P.fg _ _ (ProtocolBlocks.held_certified hr hW).1).1
        omega
    · obtain ⟨-, ⟨F', hF', he, ha⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hr _ hZ
      obtain rfl := inj hF' hFm (he.trans hFr.symm)
      exact ha
  have hs : A.slot ≤ slotOf (st.σ Z.root).chain F.root := by
    obtain ⟨G, -, -, hG⟩ := held_snoc hr hFm hne
    have hmem : F.fgView ∈ (st.σ Z.root).chain :=
      (held_anc_prefix hr hhF.2).subset (by rw [hG]; simp)
    unfold slotOf
    cases he : (st.σ Z.root).chain.reverse.find? fun B => B.root = F.root with
    | none =>
      have := List.find?_eq_none.mp he F.fgView (List.mem_reverse.mpr hmem)
      exact (this (decide_eq_true rfl)).elim
    | some X =>
      obtain ⟨c, d, hcd⟩ := List.append_of_mem (List.mem_reverse.mp (List.mem_of_find?_eq_some he))
      obtain ⟨-, -, C, hC, -, rfl, -, -⟩ := ProtocolBlocks.held_prefix hr hZ (d := c) (D := X)
        ⟨d, by rw [hcd]; simp⟩
      have h1 := List.find?_some he
      have hr' : C.root = F.root := of_decide_eq_true h1
      obtain rfl := inj hC hFm hr'
      exact hAFs
  refine ⟨(st.σ Y.root).chain, Z.fgView, p, q, ?_, hp, ?_, ?_, ?_, ?_, hZs⟩
  · have h := held_anc_prefix hr hZB
    rw [hch] at h; exact h
  · rw [hch] at hq; exact hq
  · rw [hpσ, hqσ]; omega
  · rw [hqσ]; exact hhF.1
  · rw [hqσ]
    rw [hch, hFr] at hs
    exact hs

section Run
open Model
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V}

/-- **What the healthy proofs owe to dynasties for `effective`**: from `heal` on, whatever the query
time `t`, the finalized chain of a node that is ready `D + R` delays later contains the chain of a
block `B` that an honest node held, and `B` closes a window of anchors: it is three heights above an
ancestor `A`, within the timeout, `A` is proposed at `t` or later, and `B` at most `D` delays after
`t`. -/
def FinalAnchors (c : Time) (N : Host F (pubOf E)) (rho : Run F E) (heal : Time) (D R : Nat) :
    Prop :=
  ∀ v j t, j ≤ rho.events.length → rho.point.Ready c v (rho.cutTime j) → heal ≤ t →
    t + delays rho (D + R) ≤ rho.cutTime j →
    ∃ u k, HonestCut rho u k ∧ ∃ A, ∃ B ∈ (nodeAt N rho u k).fg.tree,
      (nodeAt N rho u k).fg.Anc A B ∧ 0 < A.slot ∧ B.slot ≤ A.slot + N.P.fg.δt ∧
      ((nodeAt N rho u k).fg.σ A.root).h + 3 ≤ ((nodeAt N rho u k).fg.σ B.root).h ∧
      t ≤ N.P.slotTime A.slot ∧ N.P.slotTime B.slot ≤ t + delays rho D ∧
      ((nodeAt N rho u k).fg.σ B.root).chain <+: finalChain (nodeAt N rho v j)

/-- **`FreshFinal` from the anchors**, on every valid run. -/
theorem TraceLink.freshFinal {N : Host F (pubOf E)} {rho : Run F E} {hn : N.P.n = Fintype.card V}
    {tr : RunTrace N.A} {H : Time → Set (Fin N.P.n)} {U : Set N.A.Blk} {cut : Nat → Nat}
    (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid)
    (hQ : N.P.fg.quorum = dynasty.quorum N.P.fg) {c heal : Time} {D R : Nat}
    (h : FinalAnchors c N rho heal D R) : FreshFinal c N rho heal D R := by
  refine freshFinal_iff.mpr fun v j t hj hr ht hle => ?_
  obtain ⟨u, k, hu, A, B, -, hAB, hpos, hsl, hadv, hA, hBt, hch⟩ := h v j t hj hr ht hle
  obtain ⟨a, Z, p, q, hpre, hp, hq, hh, hF, hs, hZ⟩ := fresh_of_anchors
    (hQ.trans (dynasty_quorum _)) (L.holds hv hu).1 hAB hpos hadv hsl
  have mono := N.P.slotTime_strictMono.monotone
  exact ⟨a, Z, p, q, hpre.trans hch, hp, hq, hh, hF, hA.trans (mono hs), (mono hZ).trans hBt⟩

/-- **What a healthy proof shows about final liveness**, for a final latency of `l` delays: every
query `q` from `heal` on has a window of two blocks `A` and `B` of a kind `good` (the proposals of
honest nodes), `B` three heights above `A` and within the timeout. `A` comes six delays before the
deadline `q + l`, and is on the finalized chain of every reader that is ready then. -/
def FinalWindows (c : Time) (N : Host F (pubOf E)) (rho : Run F E) (heal : Time) (l : Nat)
    (good : N.A.Blk → Prop) : Prop :=
  ∀ q, heal ≤ q → q + delays rho l ≤ rho.horizon →
    (∃ v, rho.point.Ready c v (q + delays rho l)) →
    ∃ u k, HonestCut rho u k ∧ ∃ A ∈ (nodeAt N rho u k).fg.tree,
      ∃ B ∈ (nodeAt N rho u k).fg.tree, good A ∧ good B ∧
      (nodeAt N rho u k).fg.Anc A B ∧ A.slot ≤ B.slot ∧ B.slot ≤ A.slot + N.P.fg.δt ∧
      ((nodeAt N rho u k).fg.σ A.root).h + 3 ≤ ((nodeAt N rho u k).fg.σ B.root).h ∧
      q < N.P.slotTime A.slot ∧ N.P.slotTime A.slot + 6 * E.ΔAC ≤ q + delays rho l ∧
      N.P.slotTime B.slot + E.ΔAC ≤ q + delays rho l ∧
      ∀ v, rho.point.Ready c v (q + delays rho l) →
        ((nodeAt N rho u k).fg.σ A.root).chain <+:
          finalChain (nodeAt N rho v ((reads rho).endCut (q + delays rho l)))

theorem finalWindows_iff {c : Time} {N : Host F (pubOf E)} {rho : Run F E} {heal : Time} {l : Nat}
    {good : N.A.Blk → Prop} : FinalWindows c N rho heal l good ↔
    ∀ q, heal ≤ q → q + delays rho l ≤ rho.horizon →
      (∃ v, rho.point.Ready c v (q + delays rho l)) →
      ∃ u k, HonestCut rho u k ∧ ∃ A ∈ (nodeAt N rho u k).fg.tree,
        ∃ B ∈ (nodeAt N rho u k).fg.tree, good A ∧ good B ∧
        (nodeAt N rho u k).fg.Anc A B ∧ A.slot ≤ B.slot ∧ B.slot ≤ A.slot + N.P.fg.δt ∧
        ((nodeAt N rho u k).fg.σ A.root).h + 3 ≤ ((nodeAt N rho u k).fg.σ B.root).h ∧
        q < N.P.slotTime A.slot ∧ N.P.slotTime A.slot + 6 * E.ΔAC ≤ q + delays rho l ∧
        N.P.slotTime B.slot + E.ΔAC ≤ q + delays rho l ∧
        ∀ v, rho.point.Ready c v (q + delays rho l) →
          ((nodeAt N rho u k).fg.σ A.root).chain <+:
            finalChain (nodeAt N rho v ((reads rho).endCut (q + delays rho l))) := Iff.rfl

/-- **What a healthy proof shows about proposals**: good blocks after `heal` are on one chain,
except in the last six delays of the run. -/
def Chained (N : Host F (pubOf E)) (rho : Run F E) (heal : Time) (good : N.A.Blk → Prop) : Prop :=
  ∀ u k X u' k' Y, HonestCut rho u k → HonestCut rho u' k' →
    X ∈ (nodeAt N rho u k).fg.tree → Y ∈ (nodeAt N rho u' k').fg.tree → good X → good Y →
    heal ≤ N.P.slotTime X.slot → X.slot < Y.slot →
      N.P.slotTime Y.slot + 6 * E.ΔAC ≤ rho.horizon →
      ((nodeAt N rho u k).fg.σ X.root).chain <+: ((nodeAt N rho u' k').fg.σ Y.root).chain

theorem chained_iff {N : Host F (pubOf E)} {rho : Run F E} {heal : Time} {good : N.A.Blk → Prop} :
    Chained N rho heal good ↔
    ∀ u k X u' k' Y, HonestCut rho u k → HonestCut rho u' k' →
      X ∈ (nodeAt N rho u k).fg.tree → Y ∈ (nodeAt N rho u' k').fg.tree → good X → good Y →
      heal ≤ N.P.slotTime X.slot → X.slot < Y.slot →
        N.P.slotTime Y.slot + 6 * E.ΔAC ≤ rho.horizon →
        ((nodeAt N rho u k).fg.σ X.root).chain <+: ((nodeAt N rho u' k').fg.σ Y.root).chain :=
  Iff.rfl

/-- **`FinalAnchors` from windows and chaining.** The window of the query time `t` gives `A` and
`B`. A query made `l + 1` delays before the reader's time gives a finalized good block above `B`. -/
theorem TraceLink.finalAnchors {N : Host F (pubOf E)} {rho : Run F E} {hn : N.P.n = Fintype.card V}
    {tr : RunTrace N.A} {H : Time → Set (Fin N.P.n)} {U : Set N.A.Blk} {cut : Nat → Nat}
    (L : TraceLink N rho hn tr H U cut) {c heal : Time} {l : Nat}
    (hl : 1 ≤ l) (hv : rho.ExecutionValid) (h0 : 0 ≤ heal)
    (ready : ∀ v t, heal ≤ t → t ≤ rho.horizon → rho.point.HonestAt v t → rho.point.Ready c v t)
    {good : N.A.Blk → Prop}
    (chained : heal + delays rho l ≤ rho.horizon → Chained N rho heal good)
    (window : FinalWindows c N rho heal l good) :
    FinalAnchors c N rho heal (l - 1) (l + 1) := by
  intro v j t hj hr ht hle
  have hΔ := E.ΔAC_pos
  have hh : rho.cutTime j ≤ rho.horizon :=
    ((sysOf_laws _ _ V).trace ⟨E, rho⟩ hv).cutTime_le_horizon j hj
  have e1 : delays rho (l - 1 + (l + 1)) = delays rho l + delays rho l := by
    unfold delays; push_cast [Nat.cast_sub hl]; ring
  have e2 : delays rho (l - 1) = delays rho l - E.ΔAC := by
    unfold delays; push_cast [Nat.cast_sub hl]; ring
  have hl0 : E.ΔAC ≤ delays rho l := by
    unfold delays
    have : (1 : Time) ≤ (l : Time) := by exact_mod_cast hl
    nlinarith
  rw [e1] at hle
  have honest : ∀ {s}, s ≤ rho.cutTime j → rho.point.HonestAt v s :=
    fun hs hf => hr.1 (rho.faultyAt_mono hs hf)
  have rd : ∀ {s}, heal ≤ s → s ≤ rho.cutTime j → rho.point.Ready c v s :=
    fun h1 h2 => ready v _ h1 (h2.trans hh) (honest h2)
  obtain ⟨u, k, hu, A, hA, B, hB, gA, gB, hAB, hAs, hsl, hadv, hqA, -, hqB, -⟩ :=
    window t ht (by linarith) ⟨v, rd (by linarith) (by linarith)⟩
  -- the later query, one delay early, so that its read is before the cut `j`
  obtain ⟨u', k', hu', A', hA', -, -, gA', -, -, -, -, -, hqA', hA6, -, hread⟩ :=
    window (rho.cutTime j - delays rho l - E.ΔAC) (by linarith) (by linarith)
      ⟨v, rd (by linarith) (by linarith)⟩
  have mono := N.P.slotTime_strictMono
  have hlt : B.slot < A'.slot := mono.lt_iff_lt.mp (by linarith)
  have hpos : 0 < A.slot := by
    by_contra h
    have h : A.slot = 0 := by omega
    rw [h, N.P.slotTime_zero] at hqA
    linarith
  refine ⟨u, k, hu, A, B, hB, hAB, hpos, hsl, hadv, hqA.le, by rw [e2]; linarith, ?_⟩
  have hcut : (reads rho).endCut (rho.cutTime j - delays rho l - E.ΔAC + delays rho l) ≤ j := by
    by_contra h
    push Not at h
    have h1 : (reads rho).endCut (rho.cutTime j - delays rho l - E.ΔAC + delays rho l) ≤
        rho.events.length := Nat.findGreatest_le _
    have h2 := Nat.findGreatest_of_ne_zero (P := fun i => rho.cutTime i ≤ _)
      (n := rho.events.length) rfl (Nat.ne_of_gt ((Nat.zero_le j).trans_lt h))
    have h3 : rho.cutTime j ≤ _ := ((sysOf_laws _ _ V).trace ⟨E, rho⟩ hv).cutTime_mono j _ h.le h1
    have h4 := h3.trans h2
    linarith
  exact (chained (by linarith) u k B u' k' A' hu hu' hB hA' gB gA'
    (ht.trans (hqA.le.trans (mono.monotone hAs))) hlt (by linarith)).trans
    ((hread v (rd (by linarith) (by linarith))).trans (L.grows hv hcut ⟨hj, hr.1⟩))

/-- **`SetCorrect.effective` from windows and chaining**, at the public deadline of dynasties, on a
healthy run within the weight bound. -/
theorem TraceLink.effective {K : Advert} {L' : Leaders F} {N : Host F (pubOf E)} {rho : Run F E}
    {hn : N.P.n = Fintype.card V} {tr : RunTrace N.A} {H : Time → Set (Fin N.P.n)}
    {U : Set N.A.Blk} {cut : Nat → Nat} (L : TraceLink N rho hn tr H U cut)
    (hv : rho.ExecutionValid) (hQ : N.P.fg.quorum = dynasty.quorum N.P.fg)
    (hc : 1 ≤ K.params.catchUp) {i : K.Idx} {gst : Time} (hl : 1 ≤ K.params.latency .final i)
    (hheal : readyFrom K rho gst ≤ healFrom K rho .final i gst)
    (service : HealthyService L' K rho gst) (hF : FaultsBelow K dynasty N rho)
    (final : FinalFacts K dynasty N rho) (head : HeadFacts N rho) {good : N.A.Blk → Prop}
    (chained : healFrom K rho .final i gst + delays rho (K.params.latency .final i) ≤ rho.horizon →
      Chained N rho (healFrom K rho .final i gst) good)
    (window : FinalWindows (delays rho K.params.catchUp) N rho (healFrom K rho .final i gst)
      (K.params.latency .final i) good) {u : V} {k : Nat} {v : V} {j : Nat}
    (hu : HonestCut rho u k) (hj : j ≤ rho.events.length)
    (hr : rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j))
    (ht : takesEffect K dynasty (deadline K) N rho i gst u k ≤ rho.cutTime j) :
    tablesOf dynasty N (headAt N rho v j) ≠ [] ∧ ∀ H ∈ tablesOf dynasty N (headAt N rho v j),
      requests (finalChain (nodeAt N rho u k)) <+: H :=
  effective_of_freshFinal hc (by omega) (by omega)
    (L.freshFinal hv hQ (L.finalAnchors hl hv
      ((le_max_right gst 0).trans (le_add_of_nonneg_right
        (mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le)))
      (fun _ _ h1 h2 h3 => service.ready (hheal.trans h1) h2 h3) chained window))
    final hF head hu hj hr ht

end Run

end Consensus.Goldilocks.DynastyRule
end
