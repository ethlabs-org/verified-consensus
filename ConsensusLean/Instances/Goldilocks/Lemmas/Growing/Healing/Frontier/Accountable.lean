module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.CertsAgree
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Accountable
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.HeldChains
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Read
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Transport

public section

/-! # The conviction bridge (continuation)

After the hand-over time the healthy fault bound `f < 2q − n` fails, so the healthy comparisons of
finalized and justified FG state lose their honest crossing validator. The continuation premise
`ConvictedBelow` replaces it: fewer than a third of the validators are convicted by the evidence
of any two honest views. This file states the canonical-trace bound and proves finalized ancestry
at strict height through a bounded time.

* `Compose.Growing.ChainConvictedBelow`: the trace-level form. Fewer than `n/3` validators have
  a slashable pair among the attestations on two chains held by two nodes, each honest at a time
  at or after its cuts.
* `Obligations.Growing.chainConvictedBelow_at` (`Continuation/ConvictedRun`): `ConvictedBelow` of
  the engine run gives it on `simTraceAt` with the time-indexed honest keys.
* `Growing.GoldilocksRun.finalized_anc_of_lt_conv_upTo`: G1.2 at strict height without a fault
  bound (a low `Σ.F` below the reset seed), by excluding a crossing set of at least
  `2q − n ≥ n/3` validators with slashable pairs on the two chains (`FGStore/HeldChains`). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **Conviction below a third on held chains.** For two nodes `y` (state before cut `i`) and `z`
(before cut `j`), each honest at a time `≥ 0` at or after every cut before its state, and blocks
`X₁`, `X₂` of their trees, fewer than `n/3` validators have a slashable pair among the
attestations on the chains of `X₁` and `X₂`. The trace form of `System.ConvictedBelow` at
`α = 1/3`; used in place of the healthy fault bound in continuation. -/
def ChainConvictedBelow (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) : Prop :=
  ∀ (y z : Fin sp.n) (i j : Nat) (t t' : Time), 0 ≤ t → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    0 ≤ t' → (∀ k < j, tr.time k ≤ t') → z ∈ H t' →
    ∀ X₁ ∈ (tr.state y i).fg.tree, ∀ X₂ ∈ (tr.state z j).fg.tree, ∀ W : Finset (Fin sp.n),
      (∀ v ∈ W, ∃ a ∈ Regimes.ChainAtts tr y i X₁ ∪ Regimes.ChainAtts tr z j X₂,
        ∃ b ∈ Regimes.ChainAtts tr y i X₁ ∪ Regimes.ChainAtts tr z j X₂,
          a.val = v ∧ FG.slashable a b) →
      3 * W.card < sp.n

theorem chainConvictedBelow_iff {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} :
    ChainConvictedBelow tr H ↔
    ∀ (y z : Fin sp.n) (i j : Nat) (t t' : Time), 0 ≤ t → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
      0 ≤ t' → (∀ k < j, tr.time k ≤ t') → z ∈ H t' →
      ∀ X₁ ∈ (tr.state y i).fg.tree, ∀ X₂ ∈ (tr.state z j).fg.tree, ∀ W : Finset (Fin sp.n),
        (∀ v ∈ W, ∃ a ∈ Regimes.ChainAtts tr y i X₁ ∪ Regimes.ChainAtts tr z j X₂,
          ∃ b ∈ Regimes.ChainAtts tr y i X₁ ∪ Regimes.ChainAtts tr z j X₂,
            a.val = v ∧ FG.slashable a b) →
        3 * W.card < sp.n :=
  Iff.rfl

/-- **Conviction below a third through `b`**: `ChainConvictedBelow` for the readers honest at
times `≤ b`. It follows from the fault bound through `b` alone (`chainConvictedBelowUpTo_of_faults`,
`Continuation/HealedCoverSupply`), and the healed frontier through `b` reads it only there. -/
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

/-- Conviction below a third holds through every `b`. -/
theorem ChainConvictedBelow.upTo {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    (h : ChainConvictedBelow tr H) (b : Time) : ChainConvictedBelowUpTo tr H b :=
  fun y z i j t t' ht _ hi hy ht' _ hj hz => h y z i j t t' ht hi hy ht' hj hz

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
      sp.toParams.fg.quorum.On c S → sp.toParams.fg.quorum.On d T →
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
    have hT' : sp.toParams.fg.quorum.On d T := by
      rcases hT with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> exact h
    exact key hX hW hc hd hS.choose_spec.choose_spec.2.2.1 hT' (hS.slashable_of_leavesBy hT hne)
  · intro y i X z k W c B d D j x x' S T hX hW hc hd hS hT
    by_contra hne
    exact key hX hW hc hd hS.choose_spec.choose_spec.2.2.1 hT.choose_spec.choose_spec.2.2.1
      (hS.slashable_of_justifiesBy hT hne)

end Consensus.Goldilocks.Compose.Growing

namespace Consensus.Goldilocks.Growing.GoldilocksRun

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **G1.2 at strict height under conviction below a third.** A block `F` finalized by the state
of a held `X` in the store of a reader honest at `t` is an ancestor, inside the blocks held while
honest, of every block `W` held by a reader honest at `u` whose state height exceeds the
finalized height (each reader honest at a time `≥ 0` at or after every cut before its state). The
crossing set of `finalization_meets_crossing` has `2q − n ≥ n/3` members with slashable pairs on
the chains of `X` and `W`. Consumed by the low-`Σ.F` case of the seeded cache facts (the
replacement of `low_finalized_below_origin_at`) and by the `F`/origin comparison of the continued
reads. -/
theorem finalized_anc_of_lt_conv_upTo [sp.toParams.fg.StockRule]
    (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {b : Time}
    (hcv : Compose.Growing.ChainConvictedBelowUpTo tr H b)
    {y z : Fin sp.n} {k m : Nat} {t u : Time} (ht : 0 ≤ t) (hk : ∀ q < k, tr.time q ≤ t)
    (hy : y ∈ H t) (htb : t ≤ b) (hu : 0 ≤ u) (hm : ∀ q < m, tr.time q ≤ u) (hz : z ∈ H u)
    (hub : u ≤ b)
    {X F W : AC.Blk sp.n (List (FG.Att sp.n))} (hX : X ∈ (tr.state y k).fg.tree)
    (hF : F ∈ (tr.state y k).fg.tree) (hFr : F.root = ((tr.state y k).fg.σ X.root).F)
    (hW : W ∈ (tr.state z m).fg.tree)
    (hlt : ((tr.state y k).fg.σ X.root).hF < ((tr.state z m).fg.σ W.root).h) :
    Anc (tr.HonestBlocksAt H) F W := by
  by_contra hn
  have hU := Compose.Growing.honest_blocks_coherent hrun hnc
  have hsub₁ : (tr.state y k).fg.tree ⊆ tr.HonestBlocksAt H := fun _ h => ⟨y, k, t, ht, hk, hy, h⟩
  have hsub₂ : (tr.state z m).fg.tree ⊆ tr.HonestBlocksAt H := fun _ h => ⟨z, m, u, hu, hm, hz, h⟩
  obtain ⟨c, S₁, d, S₂, hS₁, hS₂, hw⟩ :=
    Store.finalized_crossing (Healing.Growing.fg_reachable_at hrun ht hk hy)
    (Healing.Growing.fg_reachable_at hrun hu hm hz) hX hFr hW hlt fun Y hY hYW hYF => by
      obtain rfl : Y = F := hU.1 (hsub₂ hY) (hsub₁ hF) hYF
      exact hn (Anc.mono hsub₂ hYW)
  have h3 : 3 * (S₁ ∩ S₂).card < sp.n := hcv y z k m t u ht htb hk hy hu hub hm hz X hX W hW
      (S₁ ∩ S₂) fun v hv => by
    obtain ⟨a, ha, b, hb, hav, hab⟩ := hw v hv
    exact ⟨a, Or.inl ha, b, Or.inr hb, hav, hab⟩
  have hS : 2 * sp.toParams.fg.q - sp.n ≤ (S₁ ∩ S₂).card :=
    (FG.quorum_intersection sp.toParams.fg S₁ S₂ (sp.toParams.fg.on_iff.1 hS₁)
      (sp.toParams.fg.on_iff.1 hS₂)).1
  have hq : sp.toParams.fg.q = (2 * sp.n + 2) / 3 := rfl
  have hn' : sp.toParams.n = sp.n := rfl
  omega

end Consensus.Goldilocks.Growing.GoldilocksRun

end
