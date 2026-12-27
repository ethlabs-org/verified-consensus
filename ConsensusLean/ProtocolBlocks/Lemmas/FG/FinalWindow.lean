module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Run
public import ConsensusLean.Milestones.TimelyLeaders
public import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.DrainTime
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Replay
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition

public section

/-! # The window that brings finality after healing

Four proposals a bounded distance apart finalize a block above the first one. -/

/-! ## Goldilocks Obligations: the slot of an anchor after the drain

An anchor of the route-A window is a proposal at a slot `s` whose time is after the drain of a
reset `a`. The reset is after the reset cut `c_z` of GST `g`, so `s` is placed by the slot schedule
alone, for constant and growing faults alike:

* `drained_anchor_slot`: from `c_z(g) < a` and `drainTime a ≤ t_s`, `slot a + 2k + 5 ≤ s` and
  `ḡ + 4Δ ≤ t_s`. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

open Goldilocks.AC (ACParams gbar)

variable {sp : ACParams}

/-- **The slot of an anchor after the drain.** With the reset after the reset cut,
`c_z(g) < a`, and the drain of `a` by the anchor's slot time, `drainTime a ≤ t_s`:
`slot a + 2k + 5 ≤ s` and `ḡ + 4Δ ≤ t_s`. -/
theorem drained_anchor_slot {g a : Time} {s : Nat} (hca : Healing.cutZ sp.toParams g < a)
    (hR : drainTime sp a ≤ sp.ts s) :
    sp.slot a + 2 * sp.k + 5 ≤ s ∧ gbar g + 4 * sp.Δ ≤ sp.ts s := by
  have hΔ := sp.toParams.hΔ
  have hcz := ProtocolBlocks.lt_cutZ sp g
  have ha0 : 0 ≤ a := by
    have : 0 ≤ gbar g := le_max_right g 0
    linarith
  have hau : sp.slot a + 2 * sp.k + 5 ≤ s := by
    rw [drainTime_eq] at hR
    exact_mod_cast (ProtocolBlocks.ts_le_iff sp).1 hR
  refine ⟨hau, ?_⟩
  have ha' : a < sp.ts ((sp.slot a : Int) + 1) := not_le.1 fun h => by
    have := (ProtocolBlocks.ts_le_iff_le_slot sp ha0 _).1 h
    omega
  have hle : sp.ts ((sp.slot a : Int) + 2) ≤ sp.ts s := (ProtocolBlocks.ts_le_iff sp).2 (by omega)
  have hgap : sp.ts ((sp.slot a : Int) + 2) = sp.ts ((sp.slot a : Int) + 1) + 4 * sp.Δ := by
    simp only [ACParams.ts]; ring
  rw [hgap] at hle
  linarith

end Consensus.ProtocolBlocks

/-! ## The first crossing after an anchor

The first crossing, structural part: `Store.first_crossing_of_anc`. On `A ⪯ B₃` with a higher
height at `B₃`, the first crossing `T_B` after `A` is held, `A ⪯ T_B ⪯ B₃`, it is at height
`σ[A].h + 1`, and it is its own entry block. So `A ⪯` the entry block of `T_B`
(`Store.entry_anc_of_self`). -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Goldilocks.Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- **The first crossing above a held block**: the entry of the next height on the chain. -/
theorem first_crossing_of_anc (hr : st.Reachable acp₀) {A B : NodeBlock P ACP}
    (hAB : st.Anc A B) (hh : (st.σ A.root).h < (st.σ B.root).h) :
    ∃ X ∈ st.tree, st.Anc A X ∧ st.Anc X B ∧ (st.σ X.root).h = (st.σ A.root).h + 1 ∧
      (st.σ X.root).Th = X.root := by
  have hne : A ≠ B := by rintro rfl; exact lt_irrefl _ hh
  obtain ⟨X, hX, hXB, hXh, hXT⟩ :=
    entry_at_height P ACP hr (Goldilocks.Anc.mem hAB hne).2 (Nat.le_add_left 1 _) hh
  refine ⟨X, hX, ?_, hXB, hXh, hXT⟩
  rcases Goldilocks.Anc.total (accepted_tree P ACP acp₀ st hr).2.1 hAB hXB with h | h
  · exact h
  · have := Healing.h_le_of_store_anc hr h
    omega

/-- The entry block of a self entry, at a reachable store. -/
theorem entry_anc_of_self (hr : st.Reachable acp₀) {B₀ X : NodeBlock P ACP} (hX : X ∈ st.tree)
    (hXT : (st.σ X.root).Th = X.root) (hB : st.Anc B₀ X) :
    ∀ T ∈ st.tree, T.root = (st.σ X.root).Th → st.Anc B₀ T := by
  intro T hT he
  obtain rfl : T = X := (accepted_tree P ACP acp₀ st hr).2.1.1 hT hX (he.trans hXT)
  exact hB

end

end Consensus.ProtocolBlocks

/-! ## Window coverage: what a window of honest proposals finalizes

`finalized_covers_of_window''`: with held `X ⪯ W ⪯ B₃`, `σ[X].h + 1 < σ[W].h` and `B₀` below the
entry block of `σ[X]`, the block of root `σ[B₃].F` is held and `B₀ ⪯` it, if every crossing between
`X` and `W` from the height `σ[X].h` or `σ[X].h + 1` is early or justifies. The private steps:

* `chain_states_of_anc'`, the store bridge: for a held `X ⪯ W`, a chain `c` reaches `σ[X]` and
  `c ++ d` reaches `σ[W]`; every block of `d` is held between `X` and `W`, with its parent.
* `theorem_F_of_anc''`: held `X ⪯ D₁ ⪯ D₂ ⪯ W`, where `D₁` justifies the entry of the height
  `σ[X].h` and `D₂` that of `σ[X].h + 1`, and `D₂` finalizes the held block of root `σ[X].Th`. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Goldilocks.FG

variable (gp : FGParams)

/-- `chainState_append` through a map. -/
private theorem chainState_map_append_singleton {α : Type} (f : α → FGBlock gp.n) (c : List α)
    (B : α) : gp.chainState ((c ++ [B]).map f) =
      (gp.chainState (c.map f)).bind (gp.stateTransition · (f B)) := by
  rw [List.map_append, List.map_singleton, gp.chainState_append]

/-- `theorem_F_chain'` through a map: the two justifying blocks are images of blocks of `d`. -/
private theorem theorem_F_map_chain' {α : Type} (f : α → FGBlock gp.n) {c d : List α}
    {σ τ : ChainState gp.n} (hc : gp.chainState (c.map f) = some σ)
    (hd : gp.chainState ((c ++ d).map f) = some τ) (hh : σ.h + 1 < τ.h)
    (hs : ∀ d₁ B d₂ ρ ρ', d = d₁ ++ B :: d₂ → gp.chainState ((c ++ d₁).map f) = some ρ →
      gp.chainState ((c ++ d₁ ++ [B]).map f) = some ρ' → (ρ.h = σ.h ∨ ρ.h = σ.h + 1) →
      ρ'.h = ρ.h + 1 → (f B).slot < ρ.ThSlot + gp.δt ∨ ρ'.hj = ρ.h) :
    ∃ d₁ B₁ d₂ B₂ d₃ σ₁ σ₂, d = d₁ ++ B₁ :: (d₂ ++ B₂ :: d₃) ∧
      gp.chainState ((c ++ d₁ ++ [B₁]).map f) = some σ₁ ∧
      σ₁.h = σ.h + 1 ∧ σ₁.hj = σ.h ∧ σ₁.J = σ.Th ∧
      gp.chainState ((c ++ (d₁ ++ B₁ :: d₂) ++ [B₂]).map f) = some σ₂ ∧
      σ₂.h = σ.h + 2 ∧ σ₂.hj = σ.h + 1 ∧ σ₂.J = σ₁.Th ∧
      σ₂.F = σ.Th ∧ σ₂.hF = σ.h := by
  rw [List.map_append] at hd
  obtain ⟨e₁, B₁, e₂, B₂, e₃, σ₁, σ₂, he, h1, h1h, h1j, h1J, h2, h2h, h2j, h2J, h2F, h2hF⟩ :=
    gp.theorem_F_chain' hc hd hh (by
      intro e₁ B e₂ ρ ρ' he hρ hρ' hρh
      obtain ⟨d₁, r, rfl, rfl, hr'⟩ := List.map_eq_append_iff.1 he
      obtain ⟨D, d₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hr'
      exact hs d₁ D d₂ ρ ρ' rfl (by simpa [List.map_append] using hρ)
        (by simpa [List.map_append] using hρ') hρh)
  obtain ⟨d₁, r, rfl, rfl, hr₁⟩ := List.map_eq_append_iff.1 he
  obtain ⟨D₁, r', rfl, rfl, hr₂⟩ := List.map_eq_cons_iff.1 hr₁
  obtain ⟨d₂, r'', rfl, rfl, hr₃⟩ := List.map_eq_append_iff.1 hr₂
  obtain ⟨D₂, d₃, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hr₃
  exact ⟨d₁, D₁, d₂, D₂, d₃, σ₁, σ₂, rfl, by simpa [List.map_append] using h1, h1h, h1j, h1J,
    by simpa [List.map_append] using h2, h2h, h2j, h2J, h2F, h2hF⟩

end

section

open Goldilocks.Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- **The store bridge with parent links.** For a held `X ⪯ W`, a chain `c` reaches `σ[X]` and
`c ++ d` reaches `σ[W]`, with every block of `d` held between them; and for every block `B` of `d`
(with `d = d₁ ++ B :: d₂`), every block of `d₁` is an ancestor of `B`, and the parent `Z` of `B`
(the last block of `d₁`, or `X`) is held, has `B.parent = some Z.root` and `X ⪯ Z`, and `c ++ d₁`
reaches `σ[Z]`. -/
private theorem chain_states_of_anc' (hr : st.Reachable acp₀) {X W : NodeBlock P ACP}
    (hX : X ∈ st.tree) (hXW : st.Anc X W) :
    ∃ c d : List (NodeBlock P ACP),
      P.fg.chainState (c.map Block.fgView) = some (st.σ X.root) ∧
      P.fg.chainState ((c ++ d).map Block.fgView) = some (st.σ W.root) ∧
      ∀ d₁ B d₂, d = d₁ ++ B :: d₂ → B ∈ st.tree ∧ st.Anc X B ∧ st.Anc B W ∧
        B.slot ≤ W.slot ∧
        P.fg.chainState ((c ++ d₁ ++ [B]).map Block.fgView) = some (st.σ B.root) ∧
        (∀ Y ∈ d₁, st.Anc Y B) ∧
        ∃ Z ∈ st.tree, B.parent = some Z.root ∧ st.Anc X Z ∧
          P.fg.chainState ((c ++ d₁).map Block.fgView) = some (st.σ Z.root) := by
  obtain ⟨c, -, -, -, hc⟩ := chain_state_of_chain P ACP acp₀ st hr X hX
  refine ⟨c, ?_⟩
  induction hXW with
  | refl => exact ⟨[], hc, by rw [List.append_nil]; exact hc, fun d₁ B d₂ h => by simp at h⟩
  | @tail W W' hXW' hWW' ih =>
    obtain ⟨d, -, hd, hpre⟩ := ih
    obtain ⟨hW, hW', hp⟩ := hWW'
    obtain ⟨-, -, -, ht⟩ := Store.Reachable.step_σ hr hW' hp
    have hsl : W.slot < W'.slot := (accepted_tree P ACP acp₀ st hr).2.1.2 W hW W' hW' hp
    have hd' : P.fg.chainState ((c ++ (d ++ [W'])).map Block.fgView) = some (st.σ W'.root) := by
      have e := chainState_map_append_singleton P.fg Block.fgView (c ++ d) W'
      rw [hd] at e
      rw [← List.append_assoc]
      exact e.trans ht
    refine ⟨d ++ [W'], hc, hd', fun d₁ B d₂ he => ?_⟩
    rcases List.eq_nil_or_concat d₂ with rfl | ⟨d₂', z, rfl⟩
    · obtain ⟨rfl, hB⟩ := List.append_inj' he rfl
      obtain rfl : W' = B := List.singleton_inj.1 hB
      refine ⟨hW', hXW'.tail ⟨hW, hW', hp⟩, Relation.ReflTransGen.refl, le_rfl, ?_, ?_,
        W, hW, hp, hXW', hd⟩
      · rw [← List.append_assoc] at hd'; exact hd'
      · intro Y hY
        obtain ⟨e₁, e₂, rfl⟩ := List.append_of_mem hY
        exact (hpre e₁ Y e₂ rfl).2.2.1.tail ⟨hW, hW', hp⟩
    · have he' : d ++ [W'] = (d₁ ++ B :: d₂') ++ [z] := by simpa using he
      obtain ⟨rfl, -⟩ := List.append_inj' he' rfl
      obtain ⟨hB, hXB, hBW, hBs, hσ, hY, hZ⟩ := hpre d₁ B d₂' rfl
      exact ⟨hB, hXB, hBW.tail ⟨hW, hW', hp⟩, by omega, hσ, hY, hZ⟩

/-- **The finalized height grows along an ancestry.** In a reachable store, for a held
`X ⪯ Z`, `σ[X].hF ≤ σ[Z].hF`. -/
private theorem hF_mono (hr : st.Reachable acp₀) {X Z : NodeBlock P ACP} (hXZ : st.Anc X Z) :
    (st.σ X.root).hF ≤ (st.σ Z.root).hF := by
  induction hXZ with
  | refl => exact le_rfl
  | @tail Y Y' _ hYY' ih =>
    obtain ⟨hY, hY', hp⟩ := hYY'
    obtain ⟨-, -, -, ht⟩ := Store.Reachable.step_σ hr hY' hp
    obtain ⟨c, -, -, -, hc⟩ := chain_state_of_chain P ACP acp₀ st hr Y hY
    exact ih.trans (FG.height_step P.fg _ _ _ _ hc ht).2.2.1

/-- **A self-entry at most the finalized height is below the finalized block.** In a reachable
store, let `T ⪯ Z` be held with `σ[T].Th = T.root` and `σ[T].h ≤ σ[Z].hF`. Then the block of
root `σ[Z].F` is held and `T ⪯` it. -/
private theorem self_entry_anc_finalized (hr : st.Reachable acp₀)
    {T Z : NodeBlock P ACP}
    (hT : T ∈ st.tree) (hZ : Z ∈ st.tree) (hTZ : st.Anc T Z)
    (hTs : (st.σ T.root).Th = T.root) (hh : (st.σ T.root).h ≤ (st.σ Z.root).hF) :
    ∃ F, st.blocks (st.σ Z.root).F = some F ∧ st.Anc T F := by
  have hcoh := (accepted_tree P ACP acp₀ st hr).2.1
  obtain ⟨c, -, -, -, hc⟩ := chain_state_of_chain P ACP acp₀ st hr T hT
  have h1 := (FG.chain_invariants P.fg _ _ hc).1
  obtain ⟨-, ⟨F, hF, hFr, hFZ⟩, -⟩ := entry_state_of_source P ACP acp₀ st hr Z hZ
  change st.blocks F.root = some F at hF
  refine ⟨F, by rw [← hFr]; exact hF, ?_⟩
  rcases ProtocolBlocks.fin_pair_self_entry hr hZ with ⟨-, h0⟩ | ⟨W, hW, hWr, hWh, hWT⟩
  · omega
  change st.blocks W.root = some W at hW
  rw [hWr, ← hFr] at hW
  obtain rfl : W = F := Option.some.inj (hW.symm.trans hF)
  rcases Anc.total hcoh hTZ hFZ with hTF | hFT
  · exact hTF
  · have h2 := Healing.h_le_of_store_anc hr hFT
    have hEq := Healing.Th_eq_of_anc hr hFT (by omega)
    rw [hTs, hWT] at hEq
    have hb : st.blocks T.root = some T := hT
    rw [hEq] at hb
    obtain rfl : T = W := Option.some.inj (hb.symm.trans hF)
    exact Relation.ReflTransGen.refl

/-- **Theorem F along an ancestry, crossings early or justifying (store form).**
The timing premise: every held `D ⪯ W` with held parent
`Z ⪰ X` at height `σ[X].h` or `σ[X].h + 1` that enters the next height
(`σ[D].h = σ[Z].h + 1`) has `D.slot < σ[Z].ThSlot + δt` or justifies (`σ[D].hj = σ[Z].h`).
A crossing at age `≥ δt` with a target quorum (justify precedes timeout) meets the second
disjunct. -/
private theorem theorem_F_of_anc'' (hr : st.Reachable acp₀) {X W : NodeBlock P ACP}
    (hX : X ∈ st.tree) (hXW : st.Anc X W) (hh : (st.σ X.root).h + 1 < (st.σ W.root).h)
    (hs : ∀ D ∈ st.tree, ∀ Z ∈ st.tree, D.parent = some Z.root → st.Anc X Z → st.Anc D W →
      ((st.σ Z.root).h = (st.σ X.root).h ∨ (st.σ Z.root).h = (st.σ X.root).h + 1) →
      (st.σ D.root).h = (st.σ Z.root).h + 1 →
      D.slot < (st.σ Z.root).ThSlot + P.fg.δt ∨ (st.σ D.root).hj = (st.σ Z.root).h) :
    ∃ D₁ ∈ st.tree, ∃ D₂ ∈ st.tree, st.Anc X D₁ ∧ st.Anc D₁ D₂ ∧ st.Anc D₂ W ∧
      (st.σ D₁.root).h = (st.σ X.root).h + 1 ∧ (st.σ D₁.root).hj = (st.σ X.root).h ∧
      (st.σ D₁.root).J = (st.σ X.root).Th ∧
      (st.σ D₂.root).h = (st.σ X.root).h + 2 ∧ (st.σ D₂.root).hj = (st.σ X.root).h + 1 ∧
      (st.σ D₂.root).J = (st.σ D₁.root).Th ∧
      (st.σ D₂.root).F = (st.σ X.root).Th ∧ (st.σ D₂.root).hF = (st.σ X.root).h ∧
      ∃ T ∈ st.tree, T.root = (st.σ X.root).Th ∧ st.Anc T X := by
  obtain ⟨c, d, hc, hd, hpre⟩ := chain_states_of_anc' hr hX hXW
  obtain ⟨d₁, D₁, d₂, D₂, d₃, σ₁, σ₂, rfl, h1, h1h, h1j, h1J, h2, h2h, h2j, h2J, h2F, h2hF⟩ :=
    theorem_F_map_chain' P.fg Block.fgView hc hd hh (by
      intro d₁ D d₂ ρ ρ' he hρ hρ' hρh
      obtain ⟨hD, -, hDW, -, hσD, -, Z, hZ, hpar, hXZ, hσZ⟩ := hpre d₁ D d₂ he
      obtain rfl : ρ = st.σ Z.root := Option.some.inj (hρ.symm.trans hσZ)
      obtain rfl : ρ' = st.σ D.root := Option.some.inj (hρ'.symm.trans hσD)
      exact hs D hD Z hZ hpar hXZ hDW hρh)
  obtain ⟨hD₁, hXD₁, -, -, hσ₁, -⟩ := hpre d₁ D₁ (d₂ ++ D₂ :: d₃) rfl
  obtain ⟨hD₂, -, hD₂W, -, hσ₂, hY, -⟩ := hpre (d₁ ++ D₁ :: d₂) D₂ d₃
    (List.append_assoc d₁ (D₁ :: d₂) (D₂ :: d₃)).symm
  obtain rfl : σ₁ = st.σ D₁.root := Option.some.inj (h1.symm.trans hσ₁)
  obtain rfl : σ₂ = st.σ D₂.root := Option.some.inj (h2.symm.trans hσ₂)
  obtain ⟨⟨T, hT, hTr, hTX, -⟩, -⟩ := entry_state_of_source P ACP acp₀ st hr X hX
  exact ⟨D₁, hD₁, D₂, hD₂, hXD₁, hY D₁ (List.mem_append_right d₁ List.mem_cons_self), hD₂W,
    h1h, h1j, h1J, h2h, h2j, h2J, h2F, h2hF, T, hT, hTr, hTX⟩

/-- **Window coverage, crossings early or justifying.** The timing
premise is that of `theorem_F_of_anc''`: only the held `D ⪯ W` that enter the next height from a
held parent `Z ⪰ X` at height `σ[X].h` or `σ[X].h + 1` are constrained, and each is early
(`D.slot < σ[Z].ThSlot + δt`) or justifies (`σ[D].hj = σ[Z].h`). -/
theorem finalized_covers_of_window'' (hr : st.Reachable acp₀)
    {B₀ B₃ X W : NodeBlock P ACP}
    (hX : X ∈ st.tree) (hB₃ : B₃ ∈ st.tree) (hXW : st.Anc X W) (hWB : st.Anc W B₃)
    (hh : (st.σ X.root).h + 1 < (st.σ W.root).h)
    (hs : ∀ D ∈ st.tree, ∀ Z ∈ st.tree, D.parent = some Z.root → st.Anc X Z → st.Anc D W →
      ((st.σ Z.root).h = (st.σ X.root).h ∨ (st.σ Z.root).h = (st.σ X.root).h + 1) →
      (st.σ D.root).h = (st.σ Z.root).h + 1 →
      D.slot < (st.σ Z.root).ThSlot + P.fg.δt ∨ (st.σ D.root).hj = (st.σ Z.root).h)
    (hB₀ : ∀ T ∈ st.tree, T.root = (st.σ X.root).Th → st.Anc B₀ T) :
    ∃ F, st.blocks (st.σ B₃.root).F = some F ∧ st.Anc B₀ F := by
  obtain ⟨-, -, D₂, -, -, -, hD₂W, -, -, -, -, -, -, -, hhF, -⟩ :=
    theorem_F_of_anc'' hr hX hXW hh hs
  obtain ⟨⟨E, hE, hEr, hEX, hEh, hET⟩, -⟩ := entry_state_of_source P ACP acp₀ st hr X hX
  obtain ⟨F, hF, hEF⟩ := self_entry_anc_finalized hr hE hB₃
    (hEX.trans (hXW.trans hWB)) (hET.trans hEr.symm)
    (by rw [hEh, ← hhF]; exact hF_mono hr (hD₂W.trans hWB))
  exact ⟨F, hF, (hB₀ E hE hEr).trans hEF⟩

end

end Consensus.ProtocolBlocks

/-! ## Goldilocks Obligations: the store side of the anchor route to window coverage (fixed `δt`)

`δt` is a fixed constant, independent of the honest-proposer gap `g`. Honest proposers are used
only at the four anchors `P₀ ⪯ … ⪯ P₃`; the slots between anchors may be faulty.

* `Store.slot_lt_ThSlot_of_anc`: a held `Z ⪰ A` strictly above the height of `A` has its entry
  slot strictly above `A.slot`.
* `Store.anchor_window_hs`: with `X` the first crossing after `A` and `W.slot ≤ A.slot + δt`,
  every crossing `D ⪯ W` constrained by `finalized_covers_of_window''` is early. The bound is
  exact for this argument: the entry of height `σ[A].h + 1` can be at slot `A.slot + 1`.
* `Store.coverage_of_anchor_window`: coverage for `P₃` at a store holding three anchor steps. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Goldilocks.Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- Slots grow along a store ancestry. -/
theorem slot_le_of_anc (hr : st.Reachable acp₀) {A Z : NodeBlock P ACP} (h : st.Anc A Z) :
    A.slot ≤ Z.slot := by
  induction h with
  | refl => exact le_rfl
  | @tail Y Y' _ hYY' ih =>
    obtain ⟨hY, hY', hp⟩ := hYY'
    have := (accepted_tree P ACP acp₀ st hr).2.1.2 Y hY Y' hY' hp
    omega

/-- **(a) The entry slot above an anchor.** In a reachable store, for a held `A ⪯ Z` with
`σ[A].h < σ[Z].h`, `A.slot < σ[Z].ThSlot`. -/
private theorem slot_lt_ThSlot_of_anc (hr : st.Reachable acp₀) {A Z : NodeBlock P ACP}
    (h : st.Anc A Z) (hh : (st.σ A.root).h < (st.σ Z.root).h) :
    A.slot < (st.σ Z.root).ThSlot := by
  suffices key : (st.σ A.root).h < (st.σ Z.root).h → A.slot < (st.σ Z.root).ThSlot from key hh
  clear hh
  induction h with
  | refl => exact fun h => absurd h (lt_irrefl _)
  | @tail Y Y' hAY hYY' ih =>
    intro hlt
    obtain ⟨hY, hY', hp⟩ := hYY'
    obtain ⟨-, -, -, ht⟩ := Store.Reachable.step_σ hr hY' hp
    have hsl := (accepted_tree P ACP acp₀ st hr).2.1.2 Y hY Y' hY' hp
    have hAs := slot_le_of_anc hr hAY
    rcases P.fg.stateTransition_ThSlot ht with ⟨e, e', -⟩ | ⟨-, e', -⟩
    · rw [e']; exact ih (e ▸ hlt)
    · rw [e']; change A.slot < Y'.slot; omega

/-- **The `hs` discharge of the anchor window.** In a reachable store, let `X ⪰ A` be at height
`σ[A].h + 1` and `W.slot ≤ A.slot + δt`. Every held `D ⪯ W` with held parent `Z ⪰ X` at height
`σ[X].h` or `σ[X].h + 1` that enters the next height is early (first disjunct), since
`D.slot ≤ W.slot ≤ A.slot + δt < σ[Z].ThSlot + δt`. -/
private theorem anchor_window_hs (hr : st.Reachable acp₀) {A X W : NodeBlock P ACP}
    (hAX : st.Anc A X) (hXh : (st.σ X.root).h = (st.σ A.root).h + 1)
    (hsl : W.slot ≤ A.slot + P.fg.δt) :
    ∀ D ∈ st.tree, ∀ Z ∈ st.tree, D.parent = some Z.root → st.Anc X Z → st.Anc D W →
      ((st.σ Z.root).h = (st.σ X.root).h ∨ (st.σ Z.root).h = (st.σ X.root).h + 1) →
      (st.σ D.root).h = (st.σ Z.root).h + 1 →
      D.slot < (st.σ Z.root).ThSlot + P.fg.δt ∨ (st.σ D.root).hj = (st.σ Z.root).h := by
  intro D _ Z _ _ hXZ hDW _ _
  have hle := Healing.h_le_of_store_anc hr hXZ
  have hlt := slot_lt_ThSlot_of_anc hr (hAX.trans hXZ) (by omega)
  have hD := slot_le_of_anc hr hDW
  exact Or.inl (by omega)

/-- **Window coverage from an anchor window (store form).** In a reachable store, for held
`A ⪯ B₃` with `σ[A].h + 3 ≤ σ[B₃].h` and `B₃.slot ≤ A.slot + δt`, the block `F` of root
`σ[B₃].F` is held and `A ⪯ F` (`finalized_covers_of_window''` with `X` the first crossing after
`A` and `W := B₃`). -/
theorem coverage_of_anchor_window (hr : st.Reachable acp₀) {A B₃ : NodeBlock P ACP}
    (hB₃ : B₃ ∈ st.tree) (hAB : st.Anc A B₃) (hadv : (st.σ A.root).h + 3 ≤ (st.σ B₃.root).h)
    (hsl : B₃.slot ≤ A.slot + P.fg.δt) :
    ∃ F, st.blocks (st.σ B₃.root).F = some F ∧ st.Anc A F := by
  obtain ⟨X, hX, hAX, hXB, hXh, hXT⟩ := first_crossing_of_anc hr hAB (by omega)
  exact finalized_covers_of_window'' hr hX hB₃ hXB Relation.ReflTransGen.refl (by omega)
    (anchor_window_hs hr hAX hXh hsl) (entry_anc_of_self hr hX hXT hAX)

end

/-! ## Leaders that come in time

`TimelyLeaders O c δ` (`Milestones/TimelyLeaders`): each height is bounded by its own entry slot, so
the whole window may be longer than the timeout. -/

/-- More leaders do no harm. -/
theorem TimelyLeaders.mono {O O' : Set Nat} {c δ : Nat} (h : TimelyLeaders O c δ) (hO : O ⊆ O') :
    TimelyLeaders O' c δ := by
  obtain ⟨h0, m₁, h1, m₂, h2, hc1, hc2, hs⟩ := h
  refine ⟨hO h0, m₁, hO h1, m₂, hO h2, hc1, hc2, fun e he he' => ?_⟩
  obtain ⟨a, ha, b, hb, h⟩ := hs e he he'
  exact ⟨a, hO ha, b, hO hb, h⟩

/-- **A repeating pattern comes in time.** `R` holds honest slots below `c`, with `0 ∈ R`, and from
every slot up to `c` the next slot of `R`, or `c` itself, is less than `g` slots away. Then `R`,
repeated at `c` and at `2c`, with a last leader at `3c`, comes in time for every timeout
`δ ≥ c + g`. -/
theorem timelyLeaders_repeat {R : Set Nat} {c g δ : Nat} (h0 : 0 ∈ R)
    (hR : ∀ e, e ≤ c → ∃ a, (a ∈ R ∨ a = c) ∧ a ≤ c ∧ e ≤ a ∧ a < e + g) (hδ : c + g ≤ δ) :
    TimelyLeaders
      {j | j ∈ R ∨ (∃ i ∈ R, j = i + c) ∨ (∃ i ∈ R, j = i + 2 * c) ∨ j = 3 * c} c δ := by
  refine ⟨.inl h0, c, .inr (.inl ⟨0, h0, by omega⟩), 2 * c, .inr (.inr (.inl ⟨0, h0, by omega⟩)),
    le_rfl, by omega, fun e _ he => ?_⟩
  rcases Nat.le_total e c with h | h
  · obtain ⟨a, ha, hac, hea, hag⟩ := hR e h
    refine ⟨a, ?_, a + c, ?_, hea, le_rfl, by omega⟩
    · exact ha.elim .inl fun h => .inr (.inl ⟨0, h0, by omega⟩)
    · exact .inr (ha.elim (fun h => .inl ⟨a, h, rfl⟩) fun h => .inr (.inl ⟨0, h0, by omega⟩))
  · obtain ⟨a, ha, hac, hea, hag⟩ := hR (e - c) (by omega)
    refine ⟨a + c, ?_, a + c + c, ?_, by omega, le_rfl, by omega⟩
    · exact .inr (ha.elim (fun h => .inl ⟨a, h, rfl⟩) fun h => .inr (.inl ⟨0, h0, by omega⟩))
    · exact .inr (.inr (ha.elim (fun h => .inl ⟨a, h, by omega⟩) fun h => .inr (by omega)))

/-- **The four leaders at `0, c, 2c, 3c` come in time** for every timeout `δ ≥ 2c`. -/
theorem timelyLeaders_four {c δ : Nat} (hc : 1 ≤ c) (hδ : 2 * c ≤ δ) :
    TimelyLeaders {j | j ∈ [0, c, 2 * c, 3 * c]} c δ := by
  refine (timelyLeaders_repeat (R := {0}) (g := c) rfl (fun e he => ?_) (by omega)).mono ?_
  · rcases Nat.eq_zero_or_pos e with rfl | h
    · exact ⟨0, .inl rfl, Nat.zero_le _, le_rfl, by omega⟩
    · exact ⟨c, .inr rfl, le_rfl, he, by omega⟩
  · rintro j (h | ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩ | rfl)
    · obtain rfl : j = 0 := h
      simp
    · obtain rfl : i = 0 := h
      simp
    · obtain rfl : i = 0 := h
      simp
    · simp

section

open Goldilocks.Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- On one chain, a block at or after the entry slot of a height has at least that height. -/
private theorem height_le_of_ThSlot_le (hr : st.Reachable acp₀) {Z Q B : NodeBlock P ACP}
    (hZ : st.Anc Z B) (hQ : st.Anc Q B) (hs : (st.σ Z.root).ThSlot ≤ Q.slot) :
    (st.σ Z.root).h ≤ (st.σ Q.root).h := by
  rcases Goldilocks.Anc.total (accepted_tree P ACP acp₀ st hr).2.1 hZ hQ with h | h
  · exact Healing.h_le_of_store_anc hr h
  · by_contra hlt
    exact absurd (slot_lt_ThSlot_of_anc hr h (not_le.1 hlt)) (not_lt.2 hs)

/-- On one chain, a height is entered at or before every block that has at least that height. -/
private theorem ThSlot_le_of_height_le (hr : st.Reachable acp₀) {Z Q B : NodeBlock P ACP}
    (hZm : Z ∈ st.tree) (hQm : Q ∈ st.tree) (hZ : st.Anc Z B) (hQ : st.Anc Q B)
    (hh : (st.σ Z.root).h ≤ (st.σ Q.root).h) : (st.σ Z.root).ThSlot ≤ Q.slot := by
  rcases Goldilocks.Anc.total (accepted_tree P ACP acp₀ st hr).2.1 hZ hQ with h | h
  · exact (ThSlot_le_slot hr hZm).trans (slot_le_of_anc hr h)
  · rw [ThSlot_eq_of_anc hr h (le_antisymm hh (Healing.h_le_of_store_anc hr h))]
    exact ThSlot_le_slot hr hQm

/-- **The chain of `B` finalizes `A` when it is three heights above it.** `B` is, and every block
`Z` between them that is, has finalized `A` or a later block. -/
def FinalizesAt (st : Store P ACP) (A B : NodeBlock P ACP) : Prop :=
  (st.σ A.root).h + 3 ≤ (st.σ B.root).h ∧
  ∀ Z ∈ st.tree, st.Anc A Z → st.Anc Z B → (st.σ A.root).h + 3 ≤ (st.σ Z.root).h →
    ∃ F, st.blocks (st.σ Z.root).F = some F ∧ st.Anc A F

theorem finalizesAt_iff {A B : NodeBlock P ACP} : FinalizesAt st A B ↔
    (st.σ A.root).h + 3 ≤ (st.σ B.root).h ∧
    ∀ Z ∈ st.tree, st.Anc A Z → st.Anc Z B → (st.σ A.root).h + 3 ≤ (st.σ Z.root).h →
      ∃ F, st.blocks (st.σ Z.root).F = some F ∧ st.Anc A F := Iff.rfl

/-- Three heights within the timeout finalize the first block. -/
theorem finalizesAt_of_anchor_window (hr : st.Reachable acp₀) {A B : NodeBlock P ACP}
    (hadv : (st.σ A.root).h + 3 ≤ (st.σ B.root).h) (hsl : B.slot ≤ A.slot + P.fg.δt) :
    FinalizesAt st A B :=
  ⟨hadv, fun _ hZ hAZ hZB h =>
    coverage_of_anchor_window hr hZ hAZ h ((slot_le_of_anc hr hZB).trans hsl)⟩

/-- **Leaders that come in time finalize the first one (store form).** In a reachable store, let the
blocks `Q j`, for `j ∈ O`, be on the chain of a held `B` at the slots `(Q 0).slot + j`, let the
height grow from `Q a` to `Q b` whenever `a + c ≤ b`, and let `O` come in time. Then the chain of
`B` finalizes `Q 0`. -/
theorem finalizesAt_of_timelyLeaders (hr : st.Reachable acp₀) {O : Set Nat} {c : Nat}
    (hO : TimelyLeaders O c P.fg.δt) {Q : Nat → NodeBlock P ACP} {B : NodeBlock P ACP}
    (hQ : ∀ j ∈ O, Q j ∈ st.tree) (hch : ∀ j ∈ O, st.Anc (Q j) B)
    (hsl : ∀ j ∈ O, (Q j).slot = (Q 0).slot + j)
    (hstep : ∀ a ∈ O, ∀ b ∈ O, a + c ≤ b →
      (st.σ (Q a).root).h + 1 ≤ (st.σ (Q b).root).h) :
    FinalizesAt st (Q 0) B := by
  obtain ⟨h0, m₁, hm₁, m₂, hm₂, hc1, hc2, hs⟩ := hO
  have hcoh := (accepted_tree P ACP acp₀ st hr).2.1
  have hle {j : Nat} (hj : j ∈ O) : (st.σ (Q j).root).h ≤ (st.σ B.root).h :=
    Healing.h_le_of_store_anc hr (hch j hj)
  have h1 := hstep 0 h0 m₁ hm₁ (by omega)
  have h2 := hstep m₁ hm₁ m₂ hm₂ hc2
  -- the second height after `Q 0` is left before the end of the chain
  refine ⟨?_, fun Z hZt hAZ hZB' hZh' => ?_⟩
  · rcases Nat.eq_zero_or_pos m₂ with h | hpos
    · subst h
      obtain rfl : m₁ = 0 := by omega
      omega
    obtain ⟨a, ha, b, hb, hea, hab, -⟩ := hs m₂ hpos le_rfl
    have := hstep a ha b hb hab
    have := hle hb
    have := height_le_of_ThSlot_le hr (hch m₂ hm₂) (hch a ha)
      ((ThSlot_le_slot hr (hQ m₂ hm₂)).trans (by rw [hsl m₂ hm₂, hsl a ha]; omega))
    omega
  obtain ⟨X, hX, hAX, hXZ', hXh, hXT⟩ := first_crossing_of_anc hr hAZ (by omega)
  refine finalized_covers_of_window'' hr hX hZt hXZ' Relation.ReflTransGen.refl (by omega)
    (fun D hD Z hZ hpar hXZ hDZ hZh hDh => Or.inl ?_) (entry_anc_of_self hr hX hXT hAX)
  have hDB := hDZ.trans hZB'
  have hZD : st.Anc Z D := .single ⟨hZ, hD, hpar⟩
  have hZB := hZD.trans hDB
  -- the height of `Z` is entered after `Q 0` and at or before `Q m₂`
  have hlo := slot_lt_ThSlot_of_anc hr (hAX.trans hXZ) (by omega)
  have hhi := ThSlot_le_of_height_le hr hZ (hQ m₂ hm₂) hZB (hch m₂ hm₂) (by omega)
  rw [hsl m₂ hm₂] at hhi
  obtain ⟨a, ha, b, hb, hea, hab, hbδ⟩ :=
    hs ((st.σ Z.root).ThSlot - (Q 0).slot) (by omega) (by omega)
  -- `Q a` has the height of `Z`, so `Q b` is above it, and `D` comes no later than `Q b`
  have h4 := height_le_of_ThSlot_le hr hZB (hch a ha) (by rw [hsl a ha]; omega)
  have h5 := hstep a ha b hb hab
  have hDb : D.slot ≤ (Q b).slot := by
    rcases Goldilocks.Anc.total hcoh hDB (hch b hb) with h | h
    · exact slot_le_of_anc hr h
    · rcases Relation.ReflTransGen.cases_tail h with h | ⟨Y, hY, hYm, -, hYp⟩
      · rw [h]
      · obtain rfl : Y = Z := hcoh.1 hYm hZ (Option.some.inj (hYp.symm.trans hpar))
        have := Healing.h_le_of_store_anc hr hY
        omega
  rw [hsl b hb] at hDb
  omega

end

end Consensus.ProtocolBlocks

end
