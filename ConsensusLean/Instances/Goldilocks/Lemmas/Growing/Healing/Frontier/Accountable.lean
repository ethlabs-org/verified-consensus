module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.CertsAgree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Accountable
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Accountable
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Read
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Transport

public section

/-! # The conviction bridge (continuation)

After the hand-over time the healthy fault bound `f < 2q − n` fails, so the healthy comparisons of
finalized and justified FG state lose their honest crossing validator. The continuation premise
`ConvictedBelow` replaces it: fewer than a third of the validators are convicted by the evidence
of any two honest views. This file states the canonical-trace bound and derives from it that the
certificates of a run agree (`CertsAgree`), which is what the frontier and continuation proofs use.

* `Compose.Growing.ChainConvictedBelowUpTo`: the trace-level form. Fewer than `n/3` validators have
  a slashable pair among the attestations on two chains held by two nodes, each honest at a time
  at or after its cuts.
* `Obligations.Growing.chainConvictedBelow_at` (`Continuation/ConvictedRun`): `ConvictedBelow` of
  the engine run gives it on `simTraceAt` with the time-indexed honest keys.
* `Compose.Growing.ChainConvictedBelowUpTo.certsAgree`: two certificates of one height that name
  different blocks share at least `2q − n ≥ n/3` signers with slashable pairs on the two chains. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **Conviction below a third on held chains, through `b`.** For two nodes `y` (state before cut
`i`) and `z` (before cut `j`), each honest at a time in `[0, b]` at or after every cut before its
state, and blocks `X₁`, `X₂` of their trees, fewer than `n/3` validators have a slashable pair among
the attestations on the chains of `X₁` and `X₂`. The trace form of `System.ConvictedBelow` at `α =
1/3`. -/
def ChainConvictedBelowUpTo (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (b : Time) :
    Prop :=
  ∀ (y z : Fin sp.n) (i j : Nat) (t t' : Time), 0 ≤ t → t ≤ b → (∀ k < i, tr.time k ≤ t) →
    y ∈ H t → 0 ≤ t' → t' ≤ b → (∀ k < j, tr.time k ≤ t') → z ∈ H t' →
    ∀ X₁ ∈ (tr.state y i).fg.tree, ∀ X₂ ∈ (tr.state z j).fg.tree, ∀ W : Finset (Fin sp.n),
      (∀ v ∈ W, ∃ a ∈ Regimes.ChainAtts tr y i X₁ ∪ Regimes.ChainAtts tr z j X₂,
        ∃ b ∈ Regimes.ChainAtts tr y i X₁ ∪ Regimes.ChainAtts tr z j X₂,
          a.val = v ∧ FG.slashable a b) →
      3 * W.card < sp.n

theorem chainConvictedBelowUpTo_iff {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {b : Time} :
    ChainConvictedBelowUpTo tr H b ↔
    ∀ (y z : Fin sp.n) (i j : Nat) (t t' : Time), 0 ≤ t → t ≤ b → (∀ k < i, tr.time k ≤ t) →
      y ∈ H t → 0 ≤ t' → t' ≤ b → (∀ k < j, tr.time k ≤ t') → z ∈ H t' →
      ∀ X₁ ∈ (tr.state y i).fg.tree, ∀ X₂ ∈ (tr.state z j).fg.tree, ∀ W : Finset (Fin sp.n),
        (∀ v ∈ W, ∃ a ∈ Regimes.ChainAtts tr y i X₁ ∪ Regimes.ChainAtts tr z j X₂,
          ∃ b ∈ Regimes.ChainAtts tr y i X₁ ∪ Regimes.ChainAtts tr z j X₂,
            a.val = v ∧ FG.slashable a b) →
        3 * W.card < sp.n :=
  Iff.rfl

/-- **Stock: conviction below a third gives agreeing certificates.** Two certificates of one height
that name different blocks share at least `2q − n ≥ n/3` signers, each with a slashable pair on the
two chains that hold them. The premise bounds the convicted validators and says nothing about how
many are faulty, so it holds after a hand-over, when almost half may be. -/
theorem ChainConvictedBelowUpTo.certsAgree [sp.toParams.fg.StockRule]
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) {b : Time}
    (hcv : ChainConvictedBelowUpTo tr H b) : CertsAgree tr H b := by
  have key : ∀ {y i X z k W c B d D} {S T : Finset (Fin sp.n)},
      tr.HoldsBy H b y i X → tr.HoldsBy H b z k W →
      c ++ [B] <+: ((tr.state y i).fg.σ X.root).chain →
      d ++ [D] <+: ((tr.state z k).fg.σ W.root).chain →
      sp.toParams.fg.quorum.On (c ++ [B]) S → sp.toParams.fg.quorum.On (d ++ [D]) T →
      ¬ ∀ v ∈ S ∩ T, ∃ a ∈ sp.toParams.fg.chainAtts (c ++ [B]),
        ∃ e ∈ sp.toParams.fg.chainAtts (d ++ [D]), a.val = v ∧ FG.slashable a e := by
    rintro y i X z k W c B d D S T ⟨t, ht, htb, hi, hy, hX⟩ ⟨u, hu, hub, hk, hz, hW⟩ hc hd
      hS hT hs
    have h3 : 3 * (S ∩ T).card < sp.n := by
      refine hcv y z i k t u ht htb hi hy hu hub hk hz X hX W hW (S ∩ T) fun v hv => ?_
      obtain ⟨a, ha, e, he, hav, hsl⟩ := hs v hv
      exact ⟨a, Or.inl (ProtocolBlocks.held_chainAtts
          (Healing.Growing.fg_reachable_at hrun ht hi hy) hX ((hc.sublist.flatMap _).subset ha)),
        e, Or.inr (ProtocolBlocks.held_chainAtts
          (Healing.Growing.fg_reachable_at hrun hu hk hz) hW ((hd.sublist.flatMap _).subset he)),
        hav, hsl⟩
    have h2 : 2 * sp.toParams.fg.q - sp.n ≤ (S ∩ T).card :=
      (FG.quorum_intersection sp.toParams.fg S T (sp.toParams.fg.on_iff.1 hS)
        (sp.toParams.fg.on_iff.1 hT)).1
    have hq : sp.toParams.fg.q = (2 * sp.n + 2) / 3 := rfl
    have hn := sp.toParams.hn
    have hn' : sp.toParams.n = sp.n := rfl
    omega
  constructor
  · intro y i X z k W c B d D j x x' S T hX hW hc hd hS hT
    by_contra hne
    have hT' : sp.toParams.fg.quorum.On (d ++ [D]) T := by
      rcases hT with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> exact h
    exact key hX hW hc hd hS.choose_spec.choose_spec.2.2.1 hT' (hS.slashable_of_leavesBy hT hne)
  · intro y i X z k W c B d D j x x' S T hX hW hc hd hS hT
    by_contra hne
    exact key hX hW hc hd hS.choose_spec.choose_spec.2.2.1 hT.choose_spec.choose_spec.2.2.1
      (hS.slashable_of_justifiesBy hT hne)

end Consensus.Goldilocks.Compose.Growing

end
