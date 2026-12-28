module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Client
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State

@[expose] public section

/-! # Goldilocks milestone M₁: FG chain and client safety (statements)

Transcribed from `specs/goldilocks/tex/goldilocks-claims.tex`,
nodes G0.2, G0.5, G0.8–G0.10, G1.1 and G1.3, against the FG of `Spec/FG/` (fg.tex with
loose BJ and the weakened E1). Every statement is about the pure FG: chains, chain states
and the client; none reads a run. The run-level nodes (the store G0.3/G0.4, finalized
monotone C0.2, honest acceptance G0.6, finalized safety G1.4, the evidence binding G1.5)
are a later milestone, with `AsChainShape`. `docs/goldilocks-mapping.md` maps each
field to its node.

Statements only: no proofs here. -/

namespace Consensus.Goldilocks.FG

variable (gp : FGParams)

/-- **G1.1, quorum intersection.** Two quorums meet in at least `2q − n` validators,
and `2q − n ≥ n/3`. -/
def QuorumIntersection : Prop :=
  ∀ S₁ S₂ : Finset (Fin gp.n), gp.q ≤ S₁.card → gp.q ≤ S₂.card →
    2 * gp.q - gp.n ≤ (S₁ ∩ S₂).card ∧ gp.n ≤ 3 * (2 * gp.q - gp.n)

/-- **G0.2 (a), (c) part, (d), and `Q_target ⊆ Q_prog`.**
(The ancestry `F ⪯ J ⪯ T_h ⪯ L` and the entry blocks `E_j` need parent links, which a chain
list leaves implicit; they come with the run-level milestone.) Every chain state that a
chain reaches: `1 ≤ h`, `h_F ≤ h_j < h`; `h_j = 0` only at genesis (likewise `h_F`); at
`h_F = h_j` the finalized block is the justified one; the target bits are progress bits. -/
def ChainInvariants : Prop :=
  ∀ (c : List (FGBlock gp.n)) (σ : ChainState gp.n), gp.chainState c = some σ →
    1 ≤ σ.h ∧ σ.hF ≤ σ.hj ∧ σ.hj < σ.h ∧
    (σ.hj = 0 → σ.J = gp.genesis) ∧ (σ.hF = 0 → σ.F = gp.genesis) ∧
    (σ.hF = σ.hj → σ.F = σ.J) ∧ σ.target ⊆ σ.prog

/-- **G0.2 (b), (h), (i), height step and entry constancy.** Along one accepted block: the height
grows by at most one; `h_j` and `h_F` do not decrease; while the height stays, its entry and its
justification `(J, h_j)` stay; a new height is entered by the block itself, and it has its previous
height justified exactly when the block justified the old height; the entry state of a height whose
previous height is justified has not finalized its predecessor. -/
def HeightStep : Prop :=
  ∀ (c : List (FGBlock gp.n)) (σ σ' : ChainState gp.n) (B : FGBlock gp.n),
    gp.chainState c = some σ → gp.stateTransition σ B = some σ' →
    (σ'.h = σ.h ∨ σ'.h = σ.h + 1) ∧ σ.hj ≤ σ'.hj ∧ σ.hF ≤ σ'.hF ∧
    (σ'.h = σ.h → σ'.Th = σ.Th ∧ σ'.J = σ.J ∧ σ'.hj = σ.hj) ∧
    (σ'.h = σ.h + 1 → σ'.Th = B.root ∧ (σ'.previousHeightJustified ↔ σ'.hj = σ.h) ∧
      (σ'.previousHeightJustified → σ'.hF < σ'.hj))

/-- **G0.8, finality before the gate (I7-LB).** A finality quorum for the pending justification
`(h_j, J)` finalizes it in the finality step of the same block, and with a target quorum the same
block justifies, also at a height whose previous height is justified. -/
def FinalityBeforeGate : Prop :=
  ∀ (Q : Finset (Fin gp.n) → Prop) [DecidablePred Q] (σ : ChainState gp.n),
    σ.hF < σ.hj → Q σ.fin →
    (QuorumStep.finalize Q σ).hF = σ.hj ∧ (QuorumStep.finalize Q σ).F = σ.J ∧
    (Q σ.target → QuorumStep.justifies Q (QuorumStep.finalize Q σ))

/-- **G0.9, retention.** Until the next justification, also through timeouts, the counted votes to
finalize the latest justification stay counted. -/
def Retention : Prop :=
  ∀ (c : List (FGBlock gp.n)) (σ σ' : ChainState gp.n) (B : FGBlock gp.n),
    gp.chainState c = some σ → gp.stateTransition σ B = some σ' →
    σ'.hj = σ.hj → σ.fin ⊆ σ'.fin

/-- **G0.10, aggregation.** A record *allows a target* at the entry height `h` when it holds no lock
at `h` for another block and has sent nothing at `h` (represented by empty target and timeout
entries at `h`). Such a record makes the client send a target whose content is
`(h, T_h, target; (h_j, J))` when the latest justification is pending and the record permits it, and
`(h, T_h, target; none)` otherwise: never a timeout, and the same content at every validator with a
permitting record. -/
def Aggregation : Prop :=
  ∀ (σe : ChainState gp.n) (Λ : Record) (v : Fin gp.n),
    (Λ.lock σe.h = none ∨ Λ.lock σe.h = some σe.Th) → Λ.timeout σe.h = ∅ →
    Λ.target σe.h = none →
    ∃ a Λ', Λ.createAtt v σe = some (a, Λ') ∧
      a.content = (σe.h, σe.Th, false,
        if σe.hF < σe.hj ∧ Λ.permits σe.hj σe.J then some (σe.hj, σe.J) else none)

/-- The inputs of an honest client: entry states whose justification is below their height
(G0.2 (a) gives this for the entry states of chains). -/
def EntryInputs (inputs : List (ChainState gp.n)) : Prop :=
  ∀ σe ∈ inputs, 1 ≤ σe.h ∧ σe.hj < σe.h

/-- **G0.5, client safety.** A client that starts from the empty record and keeps it
sends no slashable pair (E1 weakened, E2), also of one attestation with itself. -/
def ClientSafety : Prop :=
  ∀ (v : Fin gp.n) (inputs : List (ChainState gp.n)), EntryInputs gp inputs →
    ∀ a ∈ (Record.run v Record.empty inputs).2, ∀ b ∈ (Record.run v Record.empty inputs).2,
      ¬ slashable a b

/-- **G1.3, accountable safety (chain level).** If two chains finalize conflicting
blocks (neither finalized block is on the other chain, genesis included), at least
`2q − n` validators each have a slashable pair among the attestations of the two
chains. -/
def AccountableSafety : Prop :=
  ∀ (c₁ c₂ : List (FGBlock gp.n)) (σ₁ σ₂ : ChainState gp.n),
    gp.chainState c₁ = some σ₁ → gp.chainState c₂ = some σ₂ →
    σ₁.F ∉ gp.roots c₂ → σ₂.F ∉ gp.roots c₁ →
    ∃ S : Finset (Fin gp.n), 2 * gp.q - gp.n ≤ S.card ∧
      ∀ v ∈ S, ∃ a ∈ gp.chainAtts c₁ ++ gp.chainAtts c₂,
        ∃ b ∈ gp.chainAtts c₁ ++ gp.chainAtts c₂, a.val = v ∧ slashable a b

/-- The statements of milestone M₁ at parameters `gp`. -/
structure FGSafetyAt : Prop where
  quorumIntersection : QuorumIntersection gp
  chainInvariants : ChainInvariants gp
  heightStep : HeightStep gp
  finalityBeforeGate : FinalityBeforeGate gp
  retention : Retention gp
  aggregation : Aggregation gp
  clientSafety : ClientSafety gp
  accountableSafety : ∀ [gp.StockRule], AccountableSafety gp

/-- **Milestone M₁ (FG safety).** The statements hold at every FG parameter; accountable safety,
which counts signers, under the stock quorum rule. -/
def FGSafety : Prop := ∀ gp : FGParams, FGSafetyAt gp

end Consensus.Goldilocks.FG

end
