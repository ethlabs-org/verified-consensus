module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkEnd

public section

/-! # Goldilocks: a voter's walk that passes the proposal path ends at the proposal

The walk comparison behind "every honest slot-`s` vote is the proposal `P`". The proposal walk
(`ac_proposal`: the full viable tree, the payload's view `pay`, from the unlocked anchor
`d.start`) ends at the duty head `Q = d.head`. A voter's walk (any tree `T` of its frame, any
score and eligibility) that passes a block `X` of the path from a block `D` of the proposal walk
through `Q` to `P`, agrees with the proposal walk's best children strictly between `D` and `Q`,
has `P` as its only eligible child at `Q` and no best child at `P`, ends at `P`
(`voter_walk_eq_proposal`). It reads the two frames and walks only; the pass, the agreement and
the stop are its users' (`Service/Agree` for constant faults and its growing-fault form). -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Payload)

variable {sp : ACParams} {FGP : Type}

set_option linter.unusedVariables false in
/-- **A voter's walk that passes the proposal path ends at the proposal.** Let the proposal call
in the well-formed frame `Φp` at `t` (slot `s`) return `(d, pay)`, and let `D` be on the proposal
walk's path from `d.start` to `d.head`. Let a walk over `T ⊆ Φy.tree` (`Φy` well formed, both
frames inside `U`) from `a` reach a block `X` that is `P` or between `D` and `d.head` in `Φp`,
with `X` on its path (`hXend`). If its best child agrees with the proposal walk's at every block
between `D` and `d.head` (other than `d.head`) above `a` in `U` (`hsuf`), its only eligible child
at `d.head` is `P` (`hstep`) and it has no best child at `P` (`hstop`), then with one step per
block of `Φy.tree` it ends at `P`. -/
theorem voter_walk_eq_proposal {U : Set (AC.Blk sp.n FGP)} {A : AC.ACState sp.n}
    {Φp Φy : AC.Frm sp.n FGP} {t : Time} {s : Nat} {d : DutyHead sp.n FGP (Payload sp.n)}
    {pay : Payload sp.n} (hd : (AC.acProposal sp A Φp t).2 = some (d, pay))
    (hts : sp.slot t = s) (hΦp : FrameOK Φp) (hΦpU : Φp.tree ⊆ U) (hΦy : FrameOK Φy)
    (hΦyU : Φy.tree ⊆ U) {D : AC.Blk sp.n FGP} (hsD : Φp.Anc d.start D)
    (hDQ : Φp.Anc D d.head) {T : Set (AC.Blk sp.n FGP)} (hT : T ⊆ Φy.tree)
    {sc : AC.Blk sp.n FGP → Nat} {el : AC.Blk sp.n FGP → Prop} {P a X : AC.Blk sp.n FGP}
    (hXc : X = P ∨ (Φp.Anc D X ∧ Φp.Anc X d.head)) (haX : Φy.Anc a X)
    (hXend : Φy.Anc X (AC.ghost sp T sc el Φy.tree.ncard a))
    (hstep : P ∈ {B | B ∈ T ∧ B.parent = some d.head.root ∧ el B} ∧
      ∀ B ∈ {B | B ∈ T ∧ B.parent = some d.head.root ∧ el B}, B = P)
    (hstop : ¬ ∃ C, AC.IsBest sp sc {B | B ∈ T ∧ B.parent = some P.root ∧ el B} C)
    (hsuf : ∀ X, Φp.Anc D X → Φp.Anc X d.head → Anc U a X → X ≠ d.head →
      ∀ C, AC.IsBest sp (AC.headScore sp Φp (AC.View.ofLists pay) ((s : Int) - 1))
          {B | B ∈ Φp.viableTree Φp.tree ∧ B.parent = some X.root ∧
            AC.headEligible sp Φp t (AC.View.ofLists pay) ((s : Int) - 1) B} C →
        AC.IsBest sp sc {B | B ∈ T ∧ B.parent = some X.root ∧ el B} C) :
    AC.ghost sp T sc el Φy.tree.ncard a = P := by
  subst hts
  have hTp : Φp.viableTree Φp.tree ⊆ Φp.tree := fun _ h => h.1
  have hQt := AC.acProposal_head_mem hΦp hd
  have hQ := AC.acProposal_head_eq_ghost hd
  generalize AC.headScore sp Φp (AC.View.ofLists pay) ((sp.slot t : Int) - 1) = sc₁ at hQ hsuf
  generalize AC.headEligible sp Φp t (AC.View.ofLists pay) ((sp.slot t : Int) - 1) = el₁
    at hQ hsuf
  have hwP := AC.walkEnd_ghost (sp := sp) (sc := sc₁) (el := el₁) hΦp.coherent hTp
    (hΦp.finite.subset hTp) (Set.ncard_le_ncard hTp hΦp.finite) d.start
  rw [← hQ] at hwP
  -- the voter's walk from `X` ends where its walk from `a` does; it ends at `P`
  refine ((AC.walkEnd_ghost hΦy.coherent hT (hΦy.finite.subset hT)
    (Set.ncard_le_ncard hT hΦy.finite) a).of_anc hΦy.coherent hT haX hXend).unique ?_
  rcases hXc with rfl | ⟨hDX, hXQ⟩
  · exact AC.walkEnd_iff.2 ⟨0, rfl, hstop⟩
  -- the proposal walk from `X` ends at `Q`; the voter's walk follows it, then steps to `P`
  obtain ⟨f, hf, hstopQ⟩ :=
    AC.walkEnd_iff.1 (hwP.of_anc hΦp.coherent hTp (hsD.trans hDX) hXQ)
  refine AC.walkEnd_iff.2
    ⟨f + 1, AC.ghost_follow f X hf hstopQ (fun k hk hne => ?_) hstep hstop, hstop⟩
  have hXt := AC.mem_of_anc hXQ hQt
  have hXk := AC.anc_ghost hTp (sp := sp) (score := sc₁) (eligible := el₁) k hXt
  have hkQ := AC.anc_ghost hTp (sp := sp) (score := sc₁) (eligible := el₁) (f - k)
    ((Relation.ReflTransGen.cases_tail hXk).elim (fun h => h.symm ▸ hXt) fun ⟨_, _, h⟩ => h.2.1)
  rw [← AC.ghost_add, Nat.add_sub_cancel' hk.le, hf] at hkQ
  exact hsuf _ (hDX.trans hXk) hkQ ((haX.mono hΦyU).trans (hXk.mono hΦpU)) hne

end Consensus.Goldilocks.Compose

end
