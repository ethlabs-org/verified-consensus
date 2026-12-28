module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Link
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Policy
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # Requests take effect in `k` rounds, for a policy that settles in `k`

The only healthy fact that this needs is `FreshFinal`: from the heal point on, the finalized chain
of a ready node soon has a block that advances the height, and at which the chain has finalized a
block proposed after the query. So `k` queries in a row, each just after the block that answered the
one before, give `k` rounds of fresh finality (`Handoffs`) after every block that an honest node had
finalized (`rounds_of_fresh`). -/

namespace Consensus.Goldilocks.TableRule
open FG DynastyRule

/-- The public deadline of a policy that settles in `k` rounds, in message delays and without the
catch-up: `k` handoffs, each of four final latencies and four delays, however many requests wait. -/
abbrev settleBy (k : Nat) (K : Advert) (i : K.Idx) (_waiting : Nat) : Nat :=
  k * (4 * (K.params.latency .final i + 1))

section Chain
variable {M : Mechanism} {gp : FGParams}

private theorem slotOf_le {n : Nat} {c : List (FGBlock n)} {s : Nat} (h : ∀ B ∈ c, B.slot ≤ s)
    (r : Nat) : slotOf c r ≤ s := by
  unfold slotOf
  cases he : c.reverse.find? fun B => B.root = r with
  | none => exact Nat.zero_le _
  | some B => exact h B (List.mem_reverse.mp (List.mem_of_find?_eq_some he))

/-- A chain that ends before the slot of a block on the same chain is a prefix of what comes before
that block. -/
private theorem prefix_of_slot {d a h : List (FGBlock gp.n)} {Z : FGBlock gp.n}
    {s : ChainState gp.n × M.State} (hh : d <+: h ∧ a ++ [Z] <+: h ∨ a ++ [Z] <+: d)
    (hs : M.run gp d = some s) (hlt : s.1.s < Z.slot) :
    d <+: a := by
  have no : ¬ a ++ [Z] <+: d := fun h => by
    have := slots_le hs Z (h.subset (by simp)); omega
  obtain ⟨h1, h2⟩ := hh.resolve_right no
  refine (List.prefix_concat_iff.mp ((List.prefix_or_prefix_of_prefix h1 h2).resolve_right
    no)).resolve_left ?_
  rintro rfl
  exact no List.prefix_rfl

end Chain

section Run
open Model
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {M : Mechanism}

/-- **The healthy row that effectiveness needs**: from `heal` on, whatever the query time `t`, the
finalized chain of a node that is ready `D + R` delays later has a block `Z`, of slot at most `D`
delays after `t`, that advances the height, and at which the chain has finalized a block proposed at
`t` or later. -/
def FreshFinal (M : Mechanism) (c : Time) (N : Host F (pubOf E)) (rho : Run F E) (heal : Time)
    (D R : Nat) : Prop :=
  ∀ v j t, j ≤ rho.events.length → rho.point.Ready c v (rho.cutTime j) → heal ≤ t →
    t + delays rho (D + R) ≤ rho.cutTime j →
    ∃ a Z p q, a ++ [Z] <+: finalChain (nodeAt N rho v j) ∧ M.run N.P.fg a = some p ∧
      M.run N.P.fg (a ++ [Z]) = some q ∧ p.1.h < q.1.h ∧ 0 < q.1.hF ∧
      t ≤ N.P.slotTime (slotOf (a ++ [Z]) q.1.F) ∧ N.P.slotTime Z.slot ≤ t + delays rho D

theorem freshFinal_iff {c : Time} {N : Host F (pubOf E)} {rho : Run F E} {heal : Time} {D R : Nat} :
    FreshFinal M c N rho heal D R ↔
      ∀ v j t, j ≤ rho.events.length → rho.point.Ready c v (rho.cutTime j) → heal ≤ t →
        t + delays rho (D + R) ≤ rho.cutTime j →
        ∃ a Z p q, a ++ [Z] <+: finalChain (nodeAt N rho v j) ∧ M.run N.P.fg a = some p ∧
          M.run N.P.fg (a ++ [Z]) = some q ∧ p.1.h < q.1.h ∧ 0 < q.1.hF ∧
          t ≤ N.P.slotTime (slotOf (a ++ [Z]) q.1.F) ∧ N.P.slotTime Z.slot ≤ t + delays rho D :=
  Iff.rfl

/-- What effectiveness needs of a node, in any network: its head extends its finalized block, and it
finalizes no block before the block's slot starts. -/
structure HeadFacts (M : Mechanism) (N : Host F (pubOf E)) (rho : Run F E) : Prop where
  accepted : ∀ v j, HonestCut rho v j → M.run N.P.fg (headAt N rho v j) ≠ none
  extends_ : ∀ v j, HonestCut rho v j → finalChain (nodeAt N rho v j) <+: headAt N rho v j
  slots : ∀ v j, HonestCut rho v j → ∀ B ∈ finalChain (nodeAt N rho v j),
    N.P.slotTime B.slot ≤ rho.cutTime j

/-- **Fresh finality gives rounds.** Let `d₀` be a chain that ends by `T₀`, on one chain with what
the ready node `v` has finalized. Each round starts at most `W` delays after the one before, and
only the last one must also be read. So `v` has finalized `k + 1` rounds after `d₀` when it reads
`k` steps of `W` and one window of fresh finality later. -/
theorem rounds_of_fresh {c heal : Time} {N : Host F (pubOf E)} {rho : Run F E} {D R W : Nat}
    (hD : D < W) (row : FreshFinal M c N rho heal D R) (hc : 1 ≤ c)
    {v : V} {j : Nat} (hj : j ≤ rho.events.length) (hv : rho.point.Ready c v (rho.cutTime j))
    {T₀ : Time} (hT : heal ≤ T₀) {d₀ : List (FGBlock N.P.n)} {s₀ : ChainState N.P.n × M.State}
    (hs₀ : M.run N.P.fg d₀ = some s₀) (ht₀ : N.P.slotTime s₀.1.s ≤ T₀)
    (hcomp : Consensus.Compatible d₀ (finalChain (nodeAt N rho v j))) :
    ∀ k : Nat, T₀ + delays rho (k * W + (D + R)) + c ≤ rho.cutTime j →
      ∃ d, Handoffs M N.P.fg d₀ (k + 1) d ∧ d <+: finalChain (nodeAt N rho v j) := by
  have hΔ : (1 : Time) ≤ E.ΔAC := E.ΔAC_pos
  have hW : delays rho D + 1 ≤ delays rho W := by
    have h1 : ((D : Time) + 1) * E.ΔAC ≤ (W : Time) * E.ΔAC :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (by linarith)
    have h2 : ((D : Time) + 1) * E.ΔAC = delays rho D + E.ΔAC := by unfold delays; ring
    change _ ≤ (W : Time) * E.ΔAC
    linarith
  have pos : ∀ n : Nat, 0 ≤ delays rho n := fun n =>
    mul_nonneg (Int.natCast_nonneg _) (by linarith)
  have add : ∀ m n : Nat, delays rho (m + n) = delays rho m + delays rho n := fun m n => by
    unfold delays; push_cast; ring
  have succ : ∀ k : Nat, delays rho ((k + 1) * W) = delays rho (k * W) + delays rho W := fun k => by
    rw [Nat.succ_mul, add]
  -- one more round, from a chain that is on one chain with what `v` has finalized
  have next : ∀ (k : Nat) d s, Handoffs M N.P.fg d₀ k d → M.run N.P.fg d = some s →
      Consensus.Compatible d (finalChain (nodeAt N rho v j)) →
      N.P.slotTime s.1.s ≤ T₀ + delays rho (k * W) →
      T₀ + delays rho (k * W + (D + R)) + c ≤ rho.cutTime j →
      ∃ d' s', Handoffs M N.P.fg d₀ (k + 1) d' ∧ M.run N.P.fg d' = some s' ∧
        d' <+: finalChain (nodeAt N rho v j) ∧
        N.P.slotTime s'.1.s ≤ T₀ + delays rho ((k + 1) * W) := by
    intro k d s hd hs hcomp hslot ht
    rw [add] at ht
    rw [succ]
    have := pos (k * W)
    obtain ⟨a, Z, p, q, e, r, r', ha, hF, hge, hle⟩ := row v j (T₀ + delays rho (k * W) + 1) hj hv
      (by linarith) (by linarith)
    have hlt : s.1.s < slotOf (a ++ [Z]) q.1.F :=
      N.P.slotTime_strictMono.lt_iff_lt.1 (by linarith)
    have hZ := run_latest r'
    have hz := slotOf_le (fun B hB => hZ.2 ▸ slots_le r' B hB) q.1.F
    refine ⟨a ++ [Z], q, hd.round hs (prefix_of_slot (hcomp.imp (fun h => ⟨h, e⟩) e.trans) hs
      (hlt.trans_le hz)) r r' ha hF hlt, r', e, ?_⟩
    rw [hZ.2]
    linarith
  suffices H : ∀ k : Nat, T₀ + delays rho (k * W + (D + R)) + c ≤ rho.cutTime j →
      ∃ d s, Handoffs M N.P.fg d₀ (k + 1) d ∧ M.run N.P.fg d = some s ∧
        d <+: finalChain (nodeAt N rho v j) ∧
        N.P.slotTime s.1.s ≤ T₀ + delays rho ((k + 1) * W) from
    fun k ht =>
      have ⟨d, _, h1, _, h2, _⟩ := H k ht
      ⟨d, h1, h2⟩
  intro k
  induction k with
  | zero => exact next 0 d₀ s₀ .zero hs₀ hcomp (by linarith [pos (0 * W)])
  | succ k ih =>
    intro ht
    obtain ⟨d, s, h1, h2, h3, h4⟩ := ih (by rw [add, succ] at ht; rw [add]; linarith [pos W])
    exact next (k + 1) d s h1 h2 (Or.inl h3) h4 ht

/-- The deadline of a policy that settles in `k` rounds covers `k - 1` steps of a final latency and
the last window of two. -/
theorem settleBy_ge {k : Nat} (hk : 1 ≤ k) (K : Advert) (i : K.Idx) (w : Nat) :
    (k - 1) * K.params.latency .final i + 2 * K.params.latency .final i ≤ settleBy k K i w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [settleBy, Nat.add_sub_cancel]
  nlinarith

/-- **Requests take effect by the deadline**, from `FreshFinal`, on every accepted chain `h` that
extends what the ready node has finalized. -/
theorem effective_of_final {K : Advert} {N : Host F (pubOf E)} {rho : Run F E} {k : Nat}
    (hk : 1 ≤ k) (hM : M.Settles k) (hc : 1 ≤ K.params.catchUp) {i : K.Idx} {gst : Time}
    {D R : Nat}
    (hD : D < K.params.latency .final i) (hR : D + R ≤ 2 * K.params.latency .final i)
    (row : FreshFinal M (delays rho K.params.catchUp) N rho (healFrom K rho .final i gst) D R)
    (A : FinalFacts K M N rho) (hF : FaultsBelow K M N rho) (B : HeadFacts M N rho)
    {u : V} {l : Nat} {v : V} {j : Nat} (hu : HonestCut rho u l) (hj : j ≤ rho.events.length)
    (hv : rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j))
    (ht : takesEffect K M (settleBy k K) N rho i gst u l ≤ rho.cutTime j)
    {h : List (FGBlock N.P.n)} (hh : finalChain (nodeAt N rho v j) <+: h)
    (hq : M.run N.P.fg h ≠ none) :
    ∀ H ∈ tablesOf M N h, requests (finalChain (nodeAt N rho u l)) <+: H := by
  intro H hH
  rcases List.eq_nil_or_concat (finalChain (nodeAt N rho u l)) with h0 | ⟨a, x, hx⟩
  · rw [h0]; exact List.nil_prefix
  rw [List.concat_eq_append] at hx
  have hcomp := A.agree _ (faultsBefore_iff.2 fun v i c b _ hf => hF v i c b hf) u l v j
    (le_max_left _ _) (le_max_right _ _) hu ⟨hj, hv.1⟩
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (A.accepted u l hu)
  have hlast : s.1.s = x.slot := (run_latest (hx ▸ hs)).2
  have hslot := B.slots u l hu x (by rw [hx]; simp)
  have hc1 : 1 ≤ delays rho K.params.catchUp := by
    have h1 : (1 : Time) ≤ E.ΔAC := E.ΔAC_pos
    have h2 : (1 : Time) * E.ΔAC ≤ (K.params.catchUp : Time) * E.ΔAC :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by linarith)
    change 1 ≤ (K.params.catchUp : Time) * E.ΔAC
    linarith
  have hle : delays rho ((k - 1) * K.params.latency .final i + (D + R)) ≤
      delays rho (settleBy k K i (waiting M N rho u l)) :=
    mul_le_mul_of_nonneg_right (Int.ofNat_le.2 ((Nat.add_le_add_left hR _).trans
      (settleBy_ge hk K i _))) E.ΔAC_pos.le
  obtain ⟨d, h1, h2⟩ := rounds_of_fresh hD row hc1 hj hv (le_max_right (rho.cutTime l) _) hs
    (by rw [hlast]; exact hslot.trans (le_max_left _ _)) hcomp (k - 1)
    (by unfold takesEffect at ht; linarith)
  rw [Nat.sub_add_cancel hk] at h1
  exact Mechanism.settles_iff.mp hM N.P.fg _ d h h1 (h2.trans hh) hq H hH

/-- **Requests take effect by the deadline** at the head (`SetCorrect.effective`). -/
theorem effective_of_freshFinal {K : Advert} {N : Host F (pubOf E)} {rho : Run F E} {k : Nat}
    (hk : 1 ≤ k) (hM : M.HandsOver) (hS : M.Settles k) (hc : 1 ≤ K.params.catchUp) {i : K.Idx}
    {gst : Time} {D R : Nat} (hD : D < K.params.latency .final i)
    (hR : D + R ≤ 2 * K.params.latency .final i)
    (row : FreshFinal M (delays rho K.params.catchUp) N rho (healFrom K rho .final i gst) D R)
    (A : FinalFacts K M N rho) (hF : FaultsBelow K M N rho) (B : HeadFacts M N rho)
    {u : V} {l : Nat} {v : V} {j : Nat} (hu : HonestCut rho u l) (hj : j ≤ rho.events.length)
    (hv : rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j))
    (ht : takesEffect K M (settleBy k K) N rho i gst u l ≤ rho.cutTime j) :
    tablesOf M N (headAt N rho v j) ≠ [] ∧ ∀ H ∈ tablesOf M N (headAt N rho v j),
      requests (finalChain (nodeAt N rho u l)) <+: H :=
  have hvj : HonestCut rho v j := ⟨hj, hv.1⟩
  ⟨tables_ne_nil hM.forward (B.accepted v j hvj), effective_of_final hk hS hc hD hR row A hF B hu hj
    hv ht (B.extends_ v j hvj) (B.accepted v j hvj)⟩

/-- The node facts, from two facts about its store: the head is a held block above the finalized
one, and a held block's slot has started. -/
theorem TraceLink.headFacts {N : Host F (pubOf E)} {rho : Run F E} {hn : N.P.n = Fintype.card V}
    {tr : RunTrace N.A} {H : Time → Set (Fin N.P.n)} {U : Set N.A.Blk} {cut : Nat → Nat}
    (L : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid)
    (hQ : N.P.fg.quorum = M.quorum N.P.fg)
    (head : ∀ v j, HonestCut rho v j → ∃ B ∈ (nodeAt N rho v j).fg.tree,
      B.root = (N.A.head (nodeAt N rho v j).ac (nodeAt N rho v j).fg.toFrame
        (N.now (rho.stateBefore j v).st)).root ∧
      (nodeAt N rho v j).fg.Anc (nodeAt N rho v j).fg.F B)
    (slots : ∀ v j, HonestCut rho v j → ∀ B ∈ (nodeAt N rho v j).fg.tree,
      N.P.slotTime B.slot ≤ rho.cutTime j) : HeadFacts M N rho := by
  refine ⟨fun v j h => ?_, fun v j h => ?_, fun v j h b hb => ?_⟩
  · obtain ⟨B, hB, hr, -⟩ := head v j h
    obtain ⟨q, hq, -⟩ := held_run hQ (L.holds hv h).1 hB
    unfold headAt headChain chainOf
    rw [← hr]
    rw [hq]; exact Option.some_ne_none _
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

end Consensus.Goldilocks.TableRule
end
