module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.LiftFrame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.HeldRow
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee

public section

/-! # Goldilocks under `Sleepy` with growing faults: honest rows and their sources

`HonestRowsSourcedAt tr H G y i`: every attestation of a block in the tree of `y` before cut `i`
whose signer is honest at `tr.time i` has a source satisfying `G`, held by a node honest at
`tr.time i` at a cut `k ≤ i` (the signers and the source holder are classified at the reading cut,
Lemma G). The frame lemmas of `Compose/Sleepy/Frame` lift at the cut's time `d = tr.time i`, with
`2 f_d < n`; their honest sources are held while honest at `d` (`IsHonestSourceAt`). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}

/-- The honest rows of `y`'s tree before cut `i` are sourced in `G`, classified at `tr.time i`. -/
def HonestRowsSourcedAt (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop) (y : Fin sp.n) (i : Nat) : Prop :=
  ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload, a.val ∈ H (tr.time i) →
    ∃ D, G D ∧ ∃ x k, x ∈ H (tr.time i) ∧ k ≤ i ∧ D ∈ (tr.state x k).fg.tree ∧
      ((tr.state x k).fg.σ D.root).Th = a.T

theorem honestRowsSourcedAt_iff {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop} {y : Fin sp.n} {i : Nat} :
    HonestRowsSourcedAt tr H G y i ↔
      ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload, a.val ∈ H (tr.time i) →
        ∃ D, G D ∧ ∃ x k, x ∈ H (tr.time i) ∧ k ≤ i ∧ D ∈ (tr.state x k).fg.tree ∧
          ((tr.state x k).fg.σ D.root).Th = a.T :=
  Iff.rfl

/-- `D` is the source of target `T` held, while honest at `d`, by a node before a cut whose earlier
cuts are at times `≤ d`. -/
def IsHonestSourceAt (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (D : AC.Blk sp.n (List (FG.Att sp.n))) (T : Nat) (d : Time) : Prop :=
  ∃ x k, x ∈ H d ∧ (∀ k' < k, tr.time k' ≤ d) ∧ D ∈ (tr.state x k).fg.tree ∧
    ((tr.state x k).fg.σ D.root).Th = T

theorem isHonestSourceAt_iff {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {D : AC.Blk sp.n (List (FG.Att sp.n))} {T : Nat} {d : Time} :
    IsHonestSourceAt tr H D T d ↔ ∃ x k, x ∈ H d ∧ (∀ k' < k, tr.time k' ≤ d) ∧
      D ∈ (tr.state x k).fg.tree ∧ ((tr.state x k).fg.σ D.root).Th = T :=
  Iff.rfl

variable {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- **An honest row was signed while honest** (`honest_row_signed_before` at `d = tr.time i`): an
attestation of a block in the tree of a node honest at cut `i`, whose signer is honest at `i`, was
signed at an earlier cut, at which its signer was honest, before the block's acceptance. -/
theorem honest_row_signed_before_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {X : AC.Blk sp.n (List (FG.Att sp.n))} (hX : X ∈ (tr.state y i).fg.tree)
    {a : FG.Att sp.n} (ha : a ∈ X.fgPayload) (hav : a.val ∈ H (tr.time i)) :
    ∃ m < i, tr.AcceptAt y m X ∧ ∃ k < m, tr.SignAt a.val k a ∧ a.val ∈ H (tr.time k) := by
  have hm := hrun.time_mono
  obtain ⟨m, hmi, hA, k, hkm, hS⟩ := honest_row_signed_before
    (hrun.upTo (hrun.time_nonneg i)) (hnc.upTo _) hy
    (by rw [Trace.upTo_state tr y fun _ hk => hm hk.le]; exact hX) ha hav
  obtain ⟨-, hA⟩ := (RunTrace.upTo_acceptAt tr).mp hA
  obtain ⟨hkd, hS⟩ := (RunTrace.upTo_signAt tr).mp hS
  exact ⟨m, hmi, hA, k, hkm, hS, hrun.antitone hkd hav⟩

end Consensus.Goldilocks.Compose.Growing

end
