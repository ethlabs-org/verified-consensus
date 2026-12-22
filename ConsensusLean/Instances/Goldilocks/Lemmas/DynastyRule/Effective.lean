module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Link
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Spec
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # Requests take effect in three handoffs

The only healthy fact that this needs is `FreshFinal`: from the heal point on, the finalized chain
of a ready node soon has a block that advances the height, and at which the chain has finalized a
block proposed after the query. Such a block forces a rotation (`start_of_fresh`), so three queries
in a row give three rotations after every block that an honest node had finalized
(`effective_of_freshFinal`). -/

namespace Consensus.Goldilocks.DynastyRule
open FG TableRule

/-! ## Rotations along a chain -/

section Chain
variable {gp : FGParams}

private theorem snoc {c : List (FGBlock gp.n)} {B : FGBlock gp.n} {q : ChainState gp.n × Tables}
    (h : run gp (c ++ [B]) = some q) : ∃ p, run gp c = some p ∧ p.1.s < B.slot ∧ q.1.s = B.slot ∧
      q.1.chain = c ++ [B] ∧ q.2 = p.2.rotate p.1 q.1 := by
  have hc := run_chain gp h
  rw [run_append] at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨⟨hs, -⟩, he⟩ := FGParams.stateTransition_eq_some _ |>.mp hσ
  refine ⟨p, hp, hs, ?_, hc, rfl⟩
  dsimp only
  obtain ⟨F, hF, σ₁, rfl, -, hc⟩ := QuorumStep.heightEvents_cases (p.2.rule.On p.1.chain) gp.δt
    { B.atts.foldl ChainState.processAtt { p.1 with s := B.slot } with
      L := B.root, chain := p.1.chain ++ [B] }
  have hf : ∀ (l : List (Att gp.n)) (σ : ChainState gp.n),
      (l.foldl ChainState.processAtt σ).s = σ.s := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => 
      intro σ
      rw [List.foldl_cons, ih]
      unfold ChainState.processAtt
      dsimp only
      repeat' split
      all_goals rfl
  rcases hc with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;>
    exact (congrArg (·.s) (he.symm.trans h)).trans (hf _ _)

/-- Every block of a chain is at most as late as the chain's state, and so is its last rotation. -/
theorem slots_le {c : List (FGBlock gp.n)} : ∀ {p : ChainState gp.n × Tables}, run gp c = some p →
    (∀ B ∈ c, B.slot ≤ p.1.s) ∧ p.2.start ≤ p.1.s := by
  induction c using List.reverseRecOn with
  | nil =>
    intro p h
    rw [run_nil] at h
    cases h
    exact ⟨fun B hB => absurd hB List.not_mem_nil, le_rfl⟩
  | append_singleton c B ih =>
    intro q h
    obtain ⟨p, hp, h1, h2, -, hT⟩ := snoc h
    obtain ⟨i1, i2⟩ := ih hp
    refine ⟨fun D hD => ?_, ?_⟩
    · rcases List.mem_append.mp hD with hD | hD
      · have := i1 D hD; omega
      · obtain rfl := List.mem_singleton.mp hD; omega
    · rw [hT, Tables.rotate_eq]
      split
      · exact le_rfl
      · omega

private theorem slotOf_le {c : List (FGBlock gp.n)} {s : Nat} (h : ∀ B ∈ c, B.slot ≤ s) (r : Nat) :
    slotOf c r ≤ s := by
  unfold slotOf
  cases he : c.reverse.find? fun B => B.root = r with
  | none => exact Nat.zero_le _
  | some B => exact h B (List.mem_reverse.mp (List.mem_of_find?_eq_some he))

/-- **Fresh finality forces a rotation.** If a block advances the height and the chain has then
finalized a block of slot `s` or later, the last rotation was at slot `s` or later. -/
theorem start_of_fresh {c : List (FGBlock gp.n)} {Z : FGBlock gp.n}
    {p q : ChainState gp.n × Tables} (hp : run gp c = some p) (hq : run gp (c ++ [Z]) = some q)
    (hh : p.1.h < q.1.h) (hF : 0 < q.1.hF) : slotOf (c ++ [Z]) q.1.F ≤ q.2.start := by
  obtain ⟨p', hp', -, -, hc, hT⟩ := snoc hq
  obtain rfl := Option.some.inj (hp.symm.trans hp')
  have hle := slotOf_le (slots_le hq).1 q.1.F
  rw [hT, Tables.rotate_eq, hc]
  split
  · exact hle
  · rename_i hn
    by_contra hl
    exact hn ⟨hh, hF, by omega⟩

/-- Along a chain the number of rotations grows, and it grows if the last rotation is later. -/
theorem rotations {a : List (FGBlock gp.n)} {p : ChainState gp.n × Tables}
    (hp : run gp a = some p) :
    ∀ (d : List (FGBlock gp.n)) {q : ChainState gp.n × Tables}, run gp (a ++ d) = some q →
      p.2.next.index ≤ q.2.next.index ∧
        (p.1.s < q.2.start → p.2.next.index + 1 ≤ q.2.next.index) := by
  suffices H : ∀ (d : List (FGBlock gp.n)) {q : ChainState gp.n × Tables},
      run gp (a ++ d) = some q → p.2.next.index ≤ q.2.next.index ∧
        (q.2.next.index = p.2.next.index → q.2.start = p.2.start) by
    intro d q hq
    obtain ⟨h1, h2⟩ := H d hq
    refine ⟨h1, fun h => ?_⟩
    by_contra hn
    have := h2 (by omega)
    have := (slots_le hp).2
    omega
  intro d
  induction d using List.reverseRecOn with
  | nil =>
    intro q hq
    rw [List.append_nil] at hq
    obtain rfl := Option.some.inj (hp.symm.trans hq)
    exact ⟨le_rfl, fun _ => rfl⟩
  | append_singleton d B ih =>
    intro q hq
    rw [← List.append_assoc] at hq
    obtain ⟨r, hr, -, -, -, hT⟩ := snoc hq
    obtain ⟨h1, h2⟩ := ih hr
    rw [hT, Tables.rotate_eq]
    split
    · exact ⟨by dsimp only; omega, fun h => by dsimp only at h; omega⟩
    · exact ⟨h1, h2⟩

/-- An accepted chain has only accepted prefixes. -/
theorem run_prefix {c d : List (FGBlock gp.n)} (h : c <+: d) {q : ChainState gp.n × Tables}
    (hq : run gp d = some q) : ∃ p, run gp c = some p := by
  obtain ⟨e, rfl⟩ := h
  induction e using List.reverseRecOn generalizing q with
  | nil => exact ⟨q, by rwa [List.append_nil] at hq⟩
  | append_singleton e B ih =>
    rw [← List.append_assoc] at hq
    obtain ⟨p, hp, -⟩ := snoc hq
    exact ih hp

end Chain

/-! ## On a run -/

section Run
open Model
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V}

/-- **The healthy row that effectiveness needs**: from `heal` on, whatever the query time `t`, the
finalized chain of a node that is ready `D + R` delays later has a block `Z`, of slot at most `D`
delays after `t`, that advances the height, and at which the chain has finalized a block proposed at
`t` or later. -/
def FreshFinal (c : Time) (N : Host F (pubOf E)) (rho : Run F E) (heal : Time) (D R : Nat) : Prop :=
  ∀ v j t, j ≤ rho.events.length → rho.point.Ready c v (rho.cutTime j) → heal ≤ t →
    t + delays rho (D + R) ≤ rho.cutTime j →
    ∃ a Z p q, a ++ [Z] <+: finalChain (nodeAt N rho v j) ∧ run N.P.fg a = some p ∧
      run N.P.fg (a ++ [Z]) = some q ∧ p.1.h < q.1.h ∧ 0 < q.1.hF ∧
      t ≤ N.P.slotTime (slotOf (a ++ [Z]) q.1.F) ∧ N.P.slotTime Z.slot ≤ t + delays rho D

theorem freshFinal_iff {c : Time} {N : Host F (pubOf E)} {rho : Run F E} {heal : Time} {D R : Nat} :
    FreshFinal c N rho heal D R ↔
      ∀ v j t, j ≤ rho.events.length → rho.point.Ready c v (rho.cutTime j) → heal ≤ t →
        t + delays rho (D + R) ≤ rho.cutTime j →
        ∃ a Z p q, a ++ [Z] <+: finalChain (nodeAt N rho v j) ∧ run N.P.fg a = some p ∧
          run N.P.fg (a ++ [Z]) = some q ∧ p.1.h < q.1.h ∧ 0 < q.1.hF ∧
          t ≤ N.P.slotTime (slotOf (a ++ [Z]) q.1.F) ∧ N.P.slotTime Z.slot ≤ t + delays rho D :=
  Iff.rfl

/-- What effectiveness needs of a node, in any network: its head extends its finalized block, and it
finalizes no block before the block's slot starts. -/
structure HeadFacts (N : Host F (pubOf E)) (rho : Run F E) : Prop where
  accepted : ∀ v j, HonestCut rho v j → ∃ q, run N.P.fg (headAt N rho v j) = some q
  extends_ : ∀ v j, HonestCut rho v j → finalChain (nodeAt N rho v j) <+: headAt N rho v j
  slots : ∀ v j, HonestCut rho v j → ∀ B ∈ finalChain (nodeAt N rho v j),
    N.P.slotTime B.slot ≤ rho.cutTime j

/-- **Requests take effect by the deadline**, from `FreshFinal`, on every accepted chain `h` that
extends what the ready node has finalized: three queries, each just after the block that answered
the one before, give three rotations after every block that `u` had finalized. -/
theorem effective_of_final {K : Advert} {N : Host F (pubOf E)} {rho : Run F E}
    (hc : 1 ≤ K.params.catchUp) {i : K.Idx} {gst : Time} {D R : Nat}
    (hD : D < 4 * (K.params.latency .final i + 1))
    (hR : D + R ≤ 4 * (K.params.latency .final i + 1))
    (row : FreshFinal (delays rho K.params.catchUp) N rho (healFrom K rho .final i gst) D R)
    (A : FinalFacts K dynasty N rho) (hF : FaultsBelow K dynasty N rho) (B : HeadFacts N rho)
    {u : V} {k : Nat} {v : V} {j : Nat} (hu : HonestCut rho u k) (hj : j ≤ rho.events.length)
    (hv : rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j))
    (ht : takesEffect K dynasty (deadline K) N rho i gst u k ≤ rho.cutTime j)
    {h : List (FGBlock N.P.n)} {q : ChainState N.P.n × Tables}
    (hh : finalChain (nodeAt N rho v j) <+: h) (hq : run N.P.fg h = some q) :
    tablesOf dynasty N h ≠ [] ∧ ∀ H ∈ tablesOf dynasty N h,
      requests (finalChain (nodeAt N rho u k)) <+: H := by
  have hvj : HonestCut rho v j := ⟨hj, hv.1⟩
  have tables : tablesOf dynasty N h = _ := dynasty_tables_of hq
  rw [tables]
  refine ⟨by simp [Tables.installed], fun H hH => ?_⟩
  obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hH
  -- the chain of `u` is empty, or ends with a block `x`
  rcases List.eq_nil_or_concat (finalChain (nodeAt N rho u k)) with h0 | ⟨a, x, hx⟩
  · rw [h0]; exact List.nil_prefix
  rw [List.concat_eq_append] at hx
  have hxs : N.P.slotTime x.slot ≤ rho.cutTime k := B.slots u k hu x (by rw [hx]; simp)
  have hfull : FaultsBefore K dynasty N rho (max k j) :=
    faultsBefore_iff.2 fun v i c b _ hf => hF v i c b hf
  have hcomp := A.agree _ hfull u k v j (le_max_left _ _) (le_max_right _ _) hu hvj
  obtain ⟨px, hpx⟩ := Option.ne_none_iff_exists'.1 (A.accepted u k hu)
  -- times
  set Δ := E.ΔAC with hΔ
  have hΔ1 : 1 ≤ Δ := E.ΔAC_pos
  set T₀ := max (rho.cutTime k) (healFrom K rho .final i gst) with hT₀
  have hk0 : rho.cutTime k ≤ T₀ := le_max_left _ _
  have hh0 : healFrom K rho .final i gst ≤ T₀ := le_max_right _ _
  have hd0 : 0 ≤ delays rho D := mul_nonneg (Int.natCast_nonneg D) (by linarith)
  have hr0 : 0 ≤ delays rho R := mul_nonneg (Int.natCast_nonneg R) (by linarith)
  have hsum : delays rho (D + R) = delays rho D + delays rho R := by
    unfold delays; push_cast; ring
  have hD1 : delays rho D + 1 ≤ delays rho (4 * (K.params.latency .final i + 1)) := by
    have h1 : ((D : Time) + 1) * Δ ≤ ((4 * (K.params.latency .final i + 1) : Nat) : Time) * Δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (by linarith)
    have h2 : ((D : Time) + 1) * Δ = delays rho D + Δ := by unfold delays; ring
    have h3 : delays rho (4 * (K.params.latency .final i + 1)) =
      ((4 * (K.params.latency .final i + 1) : Nat) : Time) * Δ := rfl
    linarith
  have hR1 : delays rho (D + R) ≤ delays rho (4 * (K.params.latency .final i + 1)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hR) (by linarith)
  have hc1 : 1 ≤ delays rho K.params.catchUp := by
    have : (1 : Time) * Δ ≤ (K.params.catchUp : Time) * Δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by linarith)
    change 1 ≤ (K.params.catchUp : Time) * Δ
    linarith
  have h3 : delays rho (3 * (4 * (K.params.latency .final i + 1))) =
      3 * delays rho (4 * (K.params.latency .final i + 1)) := by
    unfold delays; push_cast; ring
  change T₀ + delays rho (3 * (4 * (K.params.latency .final i + 1))) +
    delays rho K.params.catchUp ≤ rho.cutTime j at ht
  -- the three queries
  obtain ⟨c₁, Z₁, p₁, q₁, e₁, r₁, s₁, a₁, f₁, g₁, l₁⟩ := row v j (T₀ + 1) hj hv
    (by linarith) (by linarith)
  obtain ⟨c₂, Z₂, p₂, q₂, e₂, r₂, s₂, a₂, f₂, g₂, l₂⟩ := row v j (T₀ + 1 + delays rho D + 1) hj hv
    (by linarith) (by linarith)
  obtain ⟨c₃, Z₃, p₃, q₃, e₃, r₃, s₃, a₃, f₃, g₃, l₃⟩ :=
    row v j (T₀ + 1 + delays rho D + 1 + delays rho D + 1) hj hv
      (by linarith) (by linarith)
  have w₁ := start_of_fresh r₁ s₁ a₁ f₁
  have w₂ := start_of_fresh r₂ s₂ a₂ f₂
  have w₃ := start_of_fresh r₃ s₃ a₃ f₃
  have late : ∀ {m n : Nat} {t : Time}, N.P.slotTime m < t → t ≤ N.P.slotTime n → m < n :=
    fun h1 h2 => N.P.slotTime_strictMono.lt_iff_lt.1 (h1.trans_le h2)
  have x₁ := (late (m := x.slot) (by linarith) g₁).trans_le w₁
  have x₂ := (late (m := Z₁.slot) (by linarith) g₂).trans_le w₂
  have x₃ := (late (m := Z₂.slot) (by linarith) g₃).trans_le w₃
  -- a later start is a longer prefix
  have order : ∀ {c d h : List (FGBlock N.P.n)} {y Z : FGBlock N.P.n}
      {r : ChainState N.P.n × Tables}, c ++ [y] <+: h → d ++ [Z] <+: h →
      run N.P.fg (d ++ [Z]) = some r → ∀ {s}, run N.P.fg (c ++ [y]) = some s →
        y.slot < r.2.start → c ++ [y] <+: d ++ [Z] := by
    intro c d h y Z r hc hd hr s hs hlt
    rcases List.prefix_or_prefix_of_prefix hc hd with h | h
    · exact h
    · obtain ⟨-, -, -, hZ, -⟩ := snoc hr
      have := (slots_le hr).2
      obtain ⟨-, -, -, hy, -⟩ := snoc hs
      have := (slots_le hs).1 Z (h.subset (by simp))
      omega
  -- `x` lies before the first answer, and each answer before the next
  obtain ⟨r, hr⟩ := run_of_dynasty (A.accepted u k hu)
  rw [hx] at hr
  obtain ⟨p₀, hp₀, -, hxr, -⟩ := snoc hr
  have o₁ : a ++ [x] <+: c₁ ++ [Z₁] := by
    rcases hcomp with h | h
    · exact order (hx ▸ h) e₁ s₁ hr x₁
    · exact order List.prefix_rfl (hx ▸ e₁.trans h) s₁ hr x₁
  have o₂ := order e₁ e₂ s₂ s₁ x₂
  have o₃ := order e₂ e₃ s₃ s₂ x₃
  -- so three rotations follow `x` on the head's chain
  obtain ⟨d₁, hd₁⟩ := o₁
  obtain ⟨d₂, hd₂⟩ := o₂
  obtain ⟨d₃, hd₃⟩ := o₃
  obtain ⟨d₄, hd₄⟩ := e₃.trans hh
  obtain ⟨-, -, -, z₁, -⟩ := snoc s₁
  obtain ⟨-, -, -, z₂, -⟩ := snoc s₂
  have n₀ := (rotations hp₀ [x] hr).1
  have n₁ := (rotations hr d₁ (hd₁.symm ▸ s₁)).2 (hxr.symm ▸ x₁)
  have n₂ := (rotations s₁ d₂ (hd₂.symm ▸ s₂)).2 (z₁.symm ▸ x₂)
  have n₃ := (rotations s₂ d₃ (hd₃.symm ▸ s₃)).2 (z₂.symm ▸ x₃)
  have n₄ := (rotations s₃ d₄ (hd₄.symm ▸ hq)).1
  have he : h = a ++ x :: (d₁ ++ d₂ ++ d₃ ++ d₄) := by
    refine hd₄.symm.trans ((congrArg (· ++ d₄) (hd₃.symm.trans (congrArg (· ++ d₃)
      (hd₂.symm.trans (congrArg (· ++ d₂) hd₁.symm))))).trans ?_)
    simp [List.append_assoc]
  have h := installed_of_three_rotations N.P.fg hp₀ (he ▸ hq) (by omega) T hT
  rw [hx]
  exact h.filter _

/-- **Requests take effect by the deadline** at the head (`SetCorrect.effective`). -/
theorem effective_of_freshFinal {K : Advert} {N : Host F (pubOf E)} {rho : Run F E}
    (hc : 1 ≤ K.params.catchUp) {i : K.Idx} {gst : Time} {D R : Nat}
    (hD : D < 4 * (K.params.latency .final i + 1))
    (hR : D + R ≤ 4 * (K.params.latency .final i + 1))
    (row : FreshFinal (delays rho K.params.catchUp) N rho (healFrom K rho .final i gst) D R)
    (A : FinalFacts K dynasty N rho) (hF : FaultsBelow K dynasty N rho) (B : HeadFacts N rho)
    {u : V} {k : Nat} {v : V} {j : Nat} (hu : HonestCut rho u k) (hj : j ≤ rho.events.length)
    (hv : rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j))
    (ht : takesEffect K dynasty (deadline K) N rho i gst u k ≤ rho.cutTime j) :
    tablesOf dynasty N (headAt N rho v j) ≠ [] ∧ ∀ H ∈ tablesOf dynasty N (headAt N rho v j),
      requests (finalChain (nodeAt N rho u k)) <+: H := by
  have hvj : HonestCut rho v j := ⟨hj, hv.1⟩
  obtain ⟨q, hq⟩ := B.accepted v j hvj
  exact effective_of_final hc hD hR row A hF B hu hj hv ht (B.extends_ v j hvj) hq

/-- The node facts, from two facts about its store: the head is a held block above the finalized
one, and a held block's slot has started. -/
theorem TraceLink.headFacts {N : Host F (pubOf E)} {rho : Run F E} {hn : N.P.n = Fintype.card V}
    {tr : RunTrace N.A} {H : Time → Set (Fin N.P.n)} {U : Set N.A.Blk} {cut : Nat → Nat}
    (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid)
    (hQ : N.P.fg.quorum = dynasty.quorum N.P.fg)
    (head : ∀ v j, HonestCut rho v j → ∃ B ∈ (nodeAt N rho v j).fg.tree,
      B.root = (N.A.head (nodeAt N rho v j).ac (nodeAt N rho v j).fg.toFrame
        (N.now (rho.stateBefore j v).st)).root ∧
      (nodeAt N rho v j).fg.Anc (nodeAt N rho v j).fg.F B)
    (slots : ∀ v j, HonestCut rho v j → ∀ B ∈ (nodeAt N rho v j).fg.tree,
      N.P.slotTime B.slot ≤ rho.cutTime j) : HeadFacts N rho := by
  refine ⟨fun v j h => ?_, fun v j h => ?_, fun v j h b hb => ?_⟩
  · obtain ⟨B, hB, hr, -⟩ := head v j h
    obtain ⟨q, hq, -⟩ := held_run (hQ.trans (dynasty_quorum _)) (L.holds hv h).1 hB
    unfold headAt headChain chainOf
    rw [← hr]
    exact ⟨q, hq⟩
  · obtain ⟨B, -, hr, ha⟩ := head v j h
    unfold headAt headChain finalChain chainOf
    rw [← hr]
    exact held_anc_prefix (L.holds hv h).1 ha
  · obtain ⟨c, d, hcd⟩ := List.append_of_mem hb
    have hR := (L.holds hv h).1
    obtain ⟨-, -, C, hC, -, rfl, -, -⟩ := ProtocolBlocks.held_prefix hR
      (Store.cache_invariants _ _ _ _ hR).1 (d := c) (D := b) ⟨d, by
        change _ = finalChain (nodeAt N rho v j)
        rw [hcd]; exact List.append_assoc c [b] d⟩
    exact slots v j h C hC

end Run

end Consensus.Goldilocks.DynastyRule
end
