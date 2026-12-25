module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Boundaries
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetSource
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Seed
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResultPrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.OriginCompare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighInduction
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteDomain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.TargetCompare
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.LeftEntry

public section

/-! # Reset-source boundary for downstream kernel consumers

The finite reset lower bound and seed are supplied by ResetSource and Seed.
The remaining induction boundaries read every writer, cast and vote at its own cut.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g a b : Time}

/-- R2: every later-label honest cast extends each high origin within the finite horizon.
The origin write need not precede the cast; its writer's honesty is carried by HighOrigin. Inside
the deep quarantine by the domain induction; under the high-source cover by S2. -/
theorem ResetPremisesUpTo.high_origin_votes_before_at
    (hp : ResetPremisesUpTo tr H proposer dg g a b) :
    ∀ k, tr.time k ≤ b → ∀ x i j B, HighOrigin tr H g x i j B → tr.time i ≤ b →
      ∀ y ell e, y ∈ H (tr.time k) → AC.CastAt tr.projAC y k ell e → j < e.msg.slot →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  rcases hp.quarantine_or_cover_at le_rfl with hpre | hc
  · -- inside the deep quarantine: the domain induction
    exact KernelProof.high_origin_votes_of_domain_before_at hp
      (fun _ hy _ _ _ _ hcast hib hheld hS hqb hm hBS hcompare _ _ =>
        KernelProof.held_target_vote_domain_before_of_quarantine_at hp hy hcast hib
          hheld hS hqb hm hBS hcompare hpre)
  · -- under the high-source cover: S2, a high origin being a member of the healed family
    intro k hkb x i j B ho hib y ell e hy hc' hj
    exact hc.s2 B j (Compose.Growing.HealedOrigin.of_high hib ho) y k e
      (Compose.Growing.hVoteAt_iff.2 ⟨hy, ell, hc'⟩) hkb hj

/-- R1: high origins within the horizon are comparable, with each writer honest at its write. -/
theorem ResetPremisesUpTo.origins_compatible_at
    (hp : ResetPremisesUpTo tr H proposer dg g a b)
    {x z : Fin sp.n} {i j r l : Nat} {B O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g x i j B) (hib : tr.time i ≤ b)
    (hO : HighOrigin tr H g z r l O) (hrb : tr.time r ≤ b) :
    Compatible (tr.HonestBlocksAt H) B O := by
  apply KernelProof.origins_compatible_before_at hp (k := max i r + 1) ?_
    ho hib (Or.inl (by omega)) hO hrb (by omega)
  intro x₀ i₀ j₀ B₀ ho₀ hi₀ y c e _ hy hcb hv hj
  obtain ⟨ell, hc⟩ := hv
  exact hp.high_origin_votes_before_at c hcb x₀ i₀ j₀ B₀ ho₀ hi₀ y ell e hy hc hj

/-- An actual bounded supporter compares its target with an older bounded high origin. -/
theorem ResetPremisesUpTo.target_compatible_older_origin_at
    (hp : ResetPremisesUpTo tr H proposer dg g a b)
    {x z : Fin sp.n} {r m q l : Nat} {B O : AC.Blk sp.n (List (FG.Att sp.n))}
    {e : AC.Em sp (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g x r m O) (hrb : tr.time r ≤ b)
    (hz : z ∈ H (tr.time q)) (hv : AC.VoteAt tr.projAC z q e) (hqb : tr.time q ≤ b)
    (hs : e.msg.slot = l) (hml : m < l)
    (hB : AC.VoteExtends (tr.HonestBlocksAt H) e.msg B) :
    Compatible (tr.HonestBlocksAt H) B O := by
  obtain ⟨ell, hc⟩ := hv
  obtain ⟨HO, hHO, hOr, hOO⟩ :=
    hp.high_origin_votes_before_at q hqb x r m O ho hrb z ell e hz hc (by omega)
  obtain ⟨HB, hHB, hBr, hBB⟩ := hB
  have hcoh := Compose.Growing.honest_blocks_coherent hp.run hp.noColl
  obtain rfl : HO = HB := hcoh.1 hHO hHB (hOr.trans hBr.symm)
  exact AC.anc_total hcoh hBB hOO

end Consensus.Goldilocks.Healing.Growing

end
