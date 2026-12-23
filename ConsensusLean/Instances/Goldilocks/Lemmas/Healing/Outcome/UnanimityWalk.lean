module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkEnd
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # Goldilocks Healing: the post-drain slot and the voter's walk to the proposal

Two run-free steps of every post-drain unanimity argument:

* `post_drain_slot`: a slot `u` with `t_u ≥ R` after a reset `a > c_z` is `s + 1` with
  `ḡ ≤ t_s`, `ḡ + 2Δ ≤ t_{s+1}` and `t_{slot(ḡ)+1} + Δ ≤ t_{s+1}`;
* `voter_head_eq_proposal`: the proposer's walk from its start reaches the duty head `Q`, the
  parent of the proposal `P`, through a pivot `D`. A voter whose walk passes from its anchor
  through a block `X` that is `P` or on the pivot path, which sees `P` as the only eligible child
  of `Q` with no best child of its own, and to which every best child of the proposer on the path
  from `X` to `Q` stays best, ends its walk at `P`.

The run supplies the premises: the pivot, the voter's passage through `X`, the stop at the
parent and the transport of best children. -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload)

variable {sp : ACParams}

/-- **The post-drain slot**: a slot at or after the drain time of a reset after `c_z` is a
successor slot whose start is past the healing time and the join of the slot after `ḡ`. -/
theorem post_drain_slot {g a : Time} {u : Nat} (hca : cutZ sp.toParams g < a)
    (hR : drainTime sp a ≤ sp.ts u) :
    ∃ s, u = s + 1 ∧ sp.slot a + 2 * sp.k + 5 ≤ s + 1 ∧ AC.gbar g ≤ sp.ts s ∧
      AC.gbar g + 2 * sp.Δ ≤ sp.ts (s + 1 : Nat) ∧
      sp.ts (sp.slot (AC.gbar g) + 1 : Nat) + sp.Δ ≤ sp.ts (s + 1 : Nat) := by
  have hDelta := sp.toParams.hΔ
  have hcut := ProtocolBlocks.lt_cutZ (sp := sp) g
  have hga0 := AC.gbar_nonneg g
  have ha0 : 0 ≤ a := by linarith
  have hu : sp.slot a + 2 * sp.k + 5 ≤ u := by
    rw [drainTime_eq] at hR
    exact_mod_cast (AC.ts_le_iff sp).1 hR
  obtain ⟨s, rfl⟩ : ∃ s, u = s + 1 := ⟨u - 1, by omega⟩
  have hs1 := AC.ts_succ (sp := sp) s
  -- `a < t_{slot(a)+1} ≤ t_s`
  have ha' : a < sp.ts ((sp.slot a : Int) + 1) := not_le.1 fun h => by
    have := (AC.ts_le_iff_le_slot sp ha0 _).1 h
    omega
  have hle : sp.ts ((sp.slot a : Int) + 1) ≤ sp.ts s := (AC.ts_le_iff sp).2 (by omega)
  refine ⟨s, rfl, hu, by linarith, by linarith, ?_⟩
  rw [ProtocolBlocks.cutZ_eq] at hca
  have hqa := (AC.ts_le_iff_le_slot sp ha0 _).1 hca.le
  have hqs : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) ≤ sp.ts s :=
    (AC.ts_le_iff sp).2 (by push_cast at hqa ⊢; omega)
  linarith

/-- **The voter's walk ends at the proposal.** The proposer's walk of the full viable tree of `Φ`
from `d.start` reaches the duty head `d.head`, the parent of `P`, through the pivot `D`. A voter
of slot `s + 1` with frame `Ψ` and read point `R` whose walk passes from its anchor through `X`,
where `X` is `P` or lies between `D` and `d.head`, ends its walk at `P` when `P` is viable for it
and

* `hstep`, `hP`: `P` is its only eligible child of `d.head` and has no best child;
* `hbest`: every best child of the proposer at a block between `X` and `d.head` (exclusive), on
  the pivot path, is best for it too. -/
theorem voter_head_eq_proposal {Φ Ψ : AC.Frm sp.n (List (FG.Att sp.n))} (hΦ : FrameOK Φ)
    (hΨ : FrameOK Ψ) {A R : AC.ACState sp.n} {ti tj : Time} {s : Nat}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp A Φ ti).2 = some (d, pay)) (hslot : sp.slot ti = s + 1)
    {D X P : AC.Blk sp.n (List (FG.Att sp.n))} (hsD : Φ.Anc d.start D)
    (hXc : X = P ∨ (Φ.Anc D X ∧ Φ.Anc X d.head))
    (haX : Ψ.Anc (AC.getAnchor sp R Ψ tj) X)
    (hXend : Ψ.Anc X (AC.getHead sp R Ψ tj (Ψ.viableTree (AC.voteDomain sp R Ψ (s + 1)))
      (AC.mergedVoteView sp R Ψ (s + 1)) (((s + 1 : Nat) : Int) - 1)))
    (hPv : P ∈ Ψ.viableTree (AC.voterBlockTree sp R Ψ (s + 1)))
    (hstep : P ∈ {B | B ∈ Ψ.viableTree (AC.voterBlockTree sp R Ψ (s + 1)) ∧
        B.parent = some d.head.root ∧
        AC.headEligible sp Ψ tj (AC.mergedVoteView sp R Ψ (s + 1)) s B} ∧
      ∀ B ∈ {B | B ∈ Ψ.viableTree (AC.voterBlockTree sp R Ψ (s + 1)) ∧
        B.parent = some d.head.root ∧
        AC.headEligible sp Ψ tj (AC.mergedVoteView sp R Ψ (s + 1)) s B}, B = P)
    (hP : ¬ ∃ C, AC.IsBest sp (AC.headScore sp Ψ (AC.mergedVoteView sp R Ψ (s + 1)) s)
      {B | B ∈ Ψ.viableTree (AC.voterBlockTree sp R Ψ (s + 1)) ∧ B.parent = some P.root ∧
        AC.headEligible sp Ψ tj (AC.mergedVoteView sp R Ψ (s + 1)) s B} C)
    (hbest : ∀ B C, Φ.Anc X B → Φ.Anc D B → Φ.Anc B d.head → B ≠ d.head → Φ.Anc C d.head →
      AC.IsBest sp (AC.headScore sp Φ (AC.View.ofLists pay) s)
        {B' | B' ∈ Φ.viableTree Φ.tree ∧ B'.parent = some B.root ∧
          AC.headEligible sp Φ ti (AC.View.ofLists pay) s B'} C →
      AC.IsBest sp (AC.headScore sp Ψ (AC.mergedVoteView sp R Ψ (s + 1)) s)
        {B' | B' ∈ Ψ.viableTree (AC.voterBlockTree sp R Ψ (s + 1)) ∧ B'.parent = some B.root ∧
          AC.headEligible sp Ψ tj (AC.mergedVoteView sp R Ψ (s + 1)) s B'} C) :
    AC.getHead sp R Ψ tj (Ψ.viableTree (AC.voterBlockTree sp R Ψ (s + 1)))
      (AC.mergedVoteView sp R Ψ (s + 1)) (((s + 1 : Nat) : Int) - 1) = P := by
  have hcast : ((s + 1 : Nat) : Int) - 1 = s := by omega
  have hTp : Φ.viableTree Φ.tree ⊆ Φ.tree := fun _ h => h.1
  have hTy : Ψ.viableTree (AC.voterBlockTree sp R Ψ (s + 1)) ⊆ Ψ.tree := fun _ h => h.1.1
  rw [AC.getHead_eq_ghost, hcast] at hXend ⊢
  rw [AC.viableTree_voteDomain_eq_of_viable ⟨P, hPv⟩] at hXend
  -- the voter's walk ends at one block, and so does its part from `X` on
  refine ((AC.walkEnd_ghost hΨ.coherent hTy (hΨ.finite.subset hTy)
    (Set.ncard_le_ncard hTy hΨ.finite) _).of_anc hΨ.coherent hTy haX hXend).unique
    (AC.walkEnd_iff.2 ?_)
  rcases hXc with rfl | ⟨hDX, hXQ⟩
  · exact ⟨0, rfl, hP⟩
  have hw := AC.walkEnd_ghost (sp := sp) hΦ.coherent hTp (hΦ.finite.subset hTp)
    (sc := AC.headScore sp Φ (AC.View.ofLists pay) s)
    (el := AC.headEligible sp Φ ti (AC.View.ofLists pay) s)
    (Set.ncard_le_ncard hTp hΦ.finite) d.start
  have hQ := AC.acProposal_head_eq_ghost hd
  rw [hslot, hcast] at hQ
  rw [← hQ] at hw
  obtain ⟨f, hgh, hstopQ⟩ :=
    AC.walkEnd_iff.1 (hw.of_anc hΦ.coherent hTp (hsD.trans hDX) hXQ)
  refine ⟨f + 1, AC.ghost_follow f X hgh hstopQ (fun m hm hne C hC => ?_) hstep hP, hP⟩
  have hst := (Compose.acProposal_start_anc_head hΦ hd).1
  have hXt := Compose.mem_of_anc_left (hsD.trans hDX) hst
  have hXm := AC.anc_ghost (score := AC.headScore sp Φ (AC.View.ofLists pay) s)
    (eligible := AC.headEligible sp Φ ti (AC.View.ofLists pay) s) hTp m hXt
  -- the walk's remaining steps from its `m`-th block and from the best child `C`
  have hend (k : Nat) (hk : k ≤ f) := (AC.ghost_add (T := Φ.viableTree Φ.tree)
    (sc := AC.headScore sp Φ (AC.View.ofLists pay) s)
    (el := AC.headEligible sp Φ ti (AC.View.ofLists pay) s) k (f - k) X).symm.trans
      ((congrArg (AC.ghost sp _ _ _ · X) (Nat.add_sub_cancel' hk)).trans hgh)
  have hC1 := hend (m + 1) hm
  rw [AC.ghost_succ_of_best m X hC] at hC1
  exact hbest _ C hXm (hDX.trans hXm)
    (hend m hm.le ▸ AC.anc_ghost hTp _ (Compose.mem_of_anc_left hXm hXt)) hne
    (hC1 ▸ AC.anc_ghost hTp _ (hTp hC.1.1)) hC

end Consensus.Goldilocks.Healing

end
