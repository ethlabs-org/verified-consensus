module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Certificates

public section

/-! # The honest signers of old certificates

For any quorum rule. A certificate that a chain holds was tested when one of its blocks was
accepted. If the validators faulty at that acceptance did not pass the test, one signer was honest
then, and so was honest when it signed. Later faults do not matter: with a changing validator set,
validators who turned faulty since can be a quorum of an old table.

`Hon c v` is the caller's: "`v` was honest when the last block of `c` was accepted". Each theorem
gives a prefix of the chain and an attestation that this prefix holds, by a signer honest at the
prefix's acceptance:

* `left_row`: at each height the chain has left, for the entry of that height;
* `justified_row`: a target vote for the justified block;
* `finalized_row`: a finality pair for the finalized block. -/

namespace Consensus.Goldilocks.FG

variable {gp : FGParams}

/-- At each acceptance on the chain `C`, a set that passes the test has a signer who was honest. -/
def PassHonest (gp : FGParams) (Hon : List (FGBlock gp.n) → Fin gp.n → Prop)
    (C : List (FGBlock gp.n)) : Prop :=
  ∀ c B S, c ++ [B] <+: C → gp.quorum.On c S → ∃ v ∈ S, Hon (c ++ [B]) v

/-- A prefix `c ++ [B]` of `C` holds an attestation with the property `P c`, by a signer who was
honest when `B` was accepted. -/
def HonestAtt (gp : FGParams) (Hon : List (FGBlock gp.n) → Fin gp.n → Prop)
    (C : List (FGBlock gp.n)) (P : List (FGBlock gp.n) → Att gp.n → Prop) : Prop :=
  ∃ c B, c ++ [B] <+: C ∧ ∃ a ∈ gp.chainAtts (c ++ [B]), Hon (c ++ [B]) a.val ∧ P c a

/-- A certificate on `C` whose signers have attestations with `R` gives an honest one. -/
private theorem PassHonest.honestAtt {Hon : List (FGBlock gp.n) → Fin gp.n → Prop}
    {C : List (FGBlock gp.n)} (hq : PassHonest gp Hon C) {d : List (FGBlock gp.n)}
    {D : FGBlock gp.n} {S : Finset (Fin gp.n)} (hd : d ++ [D] <+: C) (hQ : gp.quorum.On d S)
    {R : Att gp.n → Prop} (hv : ∀ v ∈ S, ∃ a ∈ gp.chainAtts (d ++ [D]), a.val = v ∧ R a)
    {T : List (FGBlock gp.n) → Att gp.n → Prop} (hT : ∀ a, R a → T d a) :
    HonestAtt gp Hon C T := by
  obtain ⟨v, hvS, hvH⟩ := hq d D S hd hQ
  obtain ⟨a, ha, rfl, hR⟩ := hv v hvS
  exact ⟨d, D, hd, a, ha, hvH, hT a hR⟩

variable {Hon : List (FGBlock gp.n) → Fin gp.n → Prop} {C : List (FGBlock gp.n)}
  {σ : ChainState gp.n}

/-- **The honest signer of a crossing.** Every height that the chain has left has a height pair for
its entry, by a signer honest at the acceptance of a prefix that holds it. The parent of that
prefix is at this height. -/
theorem left_row (h : gp.chainState C = some σ) (hq : PassHonest gp Hon C) {j : Nat} (h₁ : 1 ≤ j)
    (h₂ : j < σ.h) : HonestAtt gp Hon C fun c a =>
      ∃ τ, gp.chainState c = some τ ∧ τ.h = j ∧ a.h = j ∧ a.T = τ.Th :=
  let ⟨d, _, _, _, hd, hS, _, hv⟩ := (gp.certified h).leaves j h₁ h₂
  let ⟨τ, hτ, hQ, e₁, e₂⟩ : ∃ τ, gp.chainState d = some τ ∧ gp.quorum.On d _ ∧ τ.h = j ∧ τ.Th = _ :=
    hS.elim (fun ⟨τ, _, h, _, hQ, e₁, e₂, _⟩ => ⟨τ, h, hQ, e₁, e₂⟩)
      fun ⟨τ, _, h, _, hQ, e₁, e₂, _⟩ => ⟨τ, h, hQ, e₁, e₂⟩
  hq.honestAtt hd hQ hv fun _ h => ⟨τ, hτ, e₁, h.1, h.2.trans e₂.symm⟩

/-- **The honest signer of a justification**: a target vote for the justified block. -/
theorem justified_row (h : gp.chainState C = some σ) (hq : PassHonest gp Hon C) (hj : 1 ≤ σ.hj) :
    HonestAtt gp Hon C fun _ a => a.h = σ.hj ∧ a.T = σ.J ∧ a.timeout = false :=
  let ⟨_, _, _, hd, ⟨_, _, _, _, hQ, _⟩, hv⟩ := (gp.certified h).justified hj
  hq.honestAtt hd hQ hv fun _ h => h

/-- **The honest signer of a finalization**: a finality pair for the finalized block. The chain may
have left the height before the finality votes were counted, so the test may use later tables than
the one that left it. -/
theorem finalized_row (h : gp.chainState C = some σ) (hq : PassHonest gp Hon C) (hF : 1 ≤ σ.hF) :
    HonestAtt gp Hon C fun _ a => a.fin = some (σ.hF, σ.F) :=
  let ⟨_, _, _, hd, ⟨_, _, _, _, hQ, _⟩, hv⟩ := (gp.certified h).final hF
  hq.honestAtt hd hQ hv fun _ h => h

end Consensus.Goldilocks.FG

end
