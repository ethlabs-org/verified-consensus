module
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Trace
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Service
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Growing

@[expose] public section

/-! # Goldilocks milestone FGStore under growing faults (statements)

The statements of the milestone that bind the honest set: G1.4 (finalized safety), the core of G1.10
(quorum-free entries) and G1.6–G1.8 (the FG service lemmas). The honest set `H` depends on time and
only shrinks (`Growing.FGLocalRun`). A fixed set is the case of a constant `H`. The notions they
read, and how they read the claims, are in `Statements/FGStore/{Trace,Service}`.

* **G1.4**: two nodes, each honest at its own cut, have compatible finalized tips when fewer than
  `2q − n` validators are compromised by the later of the two cuts.
* **G1.10**: the namers of an entry are charged at the acceptance: the validators compromised by
  then, or signing by `T₀` an attestation naming it. They are not a quorum on the accepted chain.
  The attestations signed in `(T₀, T]` are those of validators honest
  at their signing; no premise excludes a compromise in `(T₀, T]`. The accepting node is honest at
  its cut.
* **The good window**: the proposal is an honest proposal of a proposer honest at its proposal
  cut. An attestation of the window is on the parent's chain, or, when its signer is honest at the
  window's deadline `t_{u+a} + 6Δ`, signed by that deadline (`emitted`).
* **G1.6–G1.8**: over that good window; the node of G1.8 is honest at its cut.

Statements only: no proofs here. -/

namespace Consensus.Goldilocks.Store.Growing

variable (P : Params) (ACP : Type)

/-- **G1.4, finalized safety.** In an FG trace (with unforgeable honest signatures and the honest
validators' records serialized, `FGLocalRun`), the finalized tips of two nodes, each honest at its
own cut, are compatible (inside the coherent set `U`) if fewer than `2q − n` validators are faulty
by the later of the two cuts. -/
def FinalizedSafety : Prop :=
  ∀ (acp₀ : ACP) (H : Time → Set (Fin P.n)) (U : Set (NodeBlock P ACP)) (tr : FGTrace P ACP),
    Consensus.Goldilocks.Growing.FGLocalRun acp₀ H U tr →
    ∀ y z i j, y ∈ H (tr.time i) → z ∈ H (tr.time j) →
      (H (max (tr.time i) (tr.time j)))ᶜ.ncard < 2 * P.fg.q - P.n →
      Compatible U (tr.store y i).F (tr.store z j).F

/-- The validators that name the entry block `E` by `T₀`, charged at the time `d`: compromised
by `d`, or signing by `T₀` an attestation whose target is `E`. -/
noncomputable def namers (H : Time → Set (Fin P.n)) (tr : FGTrace P ACP) (T₀ d : Time)
    (E : NodeBlock P ACP) : Set (Fin P.n) :=
  {v | v ∉ H d ∨ ∃ j a, tr.SignAt v j a ∧ tr.time j ≤ T₀ ∧ a.T = E.root}

open Classical in
/-- **G1.10 under growing faults, quorum-free entries (the core).** -/
def QuorumFreeEntries : Prop :=
  ∀ (acp₀ : ACP) (H : Time → Set (Fin P.n)) (U : Set (NodeBlock P ACP)) (tr : FGTrace P ACP)
    (𝓔 : Set (NodeBlock P ACP)) (T₀ T : Time) (y : Fin P.n),
    Consensus.Goldilocks.Growing.FGLocalRun acp₀ H U tr → P.IsPublic T₀ → P.IsPublic T →
    (∀ v j a, v ∈ H (tr.time j) → tr.SignAt v j a → T₀ < tr.time j → tr.time j ≤ T →
      ∀ E ∈ 𝓔, a.T ≠ E.root) →
    ∀ i X, y ∈ H (tr.time i) → tr.AcceptAt y i X →
      (tr.time i < T + P.Δ ∨
        (tr.time i = T + P.Δ ∧ X.proposer = y ∧ P.slotTime X.slot = T + P.Δ)) →
    ∀ E ∈ 𝓔, (∀ Y ∈ (tr.store y (i + 1)).tree, (tr.store y (i + 1)).Anc Y X →
      ((tr.store y (i + 1)).σ Y.root).Th = E.root →
      ∀ B, ¬ P.fg.quorum.On (((tr.store y (i + 1)).σ Y.root).chain ++ [B])
        (Finset.univ.filter (· ∈ namers P ACP H tr T₀ (tr.time i) E))) →
    ∀ h, ∀ A ∈ (tr.store y (i + 1)).tree, (tr.store y (i + 1)).Anc A X →
      ((tr.store y (i + 1)).σ A.root).h = h → ((tr.store y (i + 1)).σ A.root).Th = E.root →
      ((tr.store y (i + 1)).σ X.root).h = h ∧ ((tr.store y (i + 1)).σ X.root).Th = E.root ∧
        ∀ B, ¬ P.fg.quorum.On (((tr.store y (i + 1)).σ X.root).chain ++ [B])
          ((tr.store y (i + 1)).σ X.root).prog

/-- `B` is an honest proposal at cut `i` with parent `Pr`, by a proposer honest at that cut. -/
def HonestProposal (H : Time → Set (Fin P.n)) (tr : FGTrace P ACP) (p : Fin P.n) (i : Nat)
    (B Pr : NodeBlock P ACP) : Prop :=
  p ∈ H (tr.time i) ∧ tr.AcceptAt p i B ∧ B.proposer = p ∧ P.slotTime B.slot = tr.time i ∧
    Pr ∈ (tr.store p i).tree ∧ B.parent = some Pr.root ∧
    ∀ r ∈ (tr.store p i).atts, r.h = ((tr.store p i).σ Pr.root).h →
      r.T = ((tr.store p i).σ Pr.root).Th → ¬ (tr.store p i).OnChain Pr r → r ∈ B.fgPayload

/-- **The good window under growing faults.** As `Store.GoodWindow`, with the honest proposal of
a proposer honest at its proposal cut, and `emitted` reading the signer's honesty at the window's
deadline `t_{u+a} + 6Δ`. -/
structure GoodWindow (H : Time → Set (Fin P.n)) (tr : FGTrace P ACP) (cF : Nat)
    (T : NodeBlock P ACP) (a kF : Nat) (p : Fin P.n) (i : Nat) (Bs Pr : NodeBlock P ACP)
    (R : Finset (FG.Att P.n)) : Prop where
  /-- P1, P5: an honest proposal. -/
  proposal : HonestProposal P ACP H tr p i Bs Pr
  /-- `T` is an entry block at `p`. -/
  entry : IsEntry P ACP (tr.store p i) T
  /-- P1: the parent extends `T`. -/
  extends_entry : (tr.store p i).Anc T Pr
  /-- P1: the slot is in the window. -/
  window : T.slot + a + cF ≤ Bs.slot ∧ Bs.slot ≤ T.slot + a + cF + kF
  /-- P2: the attestations' validators are a quorum for the proposal. -/
  quorum : P.fg.quorum.On (((tr.store p i).σ Pr.root).chain ++ [Bs.fgView]) (R.image FG.Att.val)
  /-- P2: target attestations for `E`, carrying `P_E` at an entry whose previous height is
  justified. -/
  fgAtts : ∀ r ∈ R, r.h = ((tr.store p i).σ T.root).h ∧ r.T = T.root ∧ r.timeout = false ∧
    (((tr.store p i).σ T.root).previousHeightJustified →
      r.fin = some (((tr.store p i).σ T.root).hj, ((tr.store p i).σ T.root).J))
  /-- P2: on the chain already, or, for a signer honest at the deadline `t_{u+a} + 6Δ`, signed by
  that deadline. -/
  emitted : ∀ r ∈ R, (tr.store p i).OnChain Pr r ∨
    (r.val ∈ H (P.slotTime (T.slot + a) + 6 * P.Δ) →
      ∃ j, tr.SignAt r.val j r ∧ tr.time j ≤ P.slotTime (T.slot + a) + 6 * P.Δ)
  /-- P3–P4: on the chain already, or in the proposer's pool before its proposal. -/
  pooled : ∀ r ∈ R, (tr.store p i).OnChain Pr r ∨ r ∈ (tr.store p i).atts
  /-- P6. -/
  params : a + cF + kF ≤ P.δt

/-- **G1.6, entry whose previous height is justified (theorem A).** Let `E` be an entry whose
previous height is justified with predecessor `P_E` and `GW(E, a, k_F)`. Then on the chain of `B*`:
`E` is justified at `B*` or at an earlier block `X` (so by slot `u + D`), `h` is not left before `X`
(in particular not by timeout), and `P_E` is finalized at `X` or before (`σ[X].F = J_E`, `σ[X].h_F =
h − 1`). -/
def PreviousHeightJustifiedEntry : Prop :=
  ∀ (acp₀ : ACP) (H : Time → Set (Fin P.n)) (U : Set (NodeBlock P ACP)) (tr : FGTrace P ACP),
    Consensus.Goldilocks.Growing.FGLocalRun acp₀ H U tr →
    ∀ (cF : Nat) (T : NodeBlock P ACP) (a kF : Nat) (p : Fin P.n)
      (i : Nat) (Bs Pr : NodeBlock P ACP) (R : Finset (FG.Att P.n)),
    GoodWindow P ACP H tr cF T a kF p i Bs Pr R →
    ((tr.store p i).σ T.root).previousHeightJustified →
    ∃ X, JustifiesEntry P ACP (tr.store p (i + 1)) T ((tr.store p i).σ T.root).h X ∧
      (tr.store p (i + 1)).Anc X Bs ∧
      ((tr.store p (i + 1)).σ X.root).F = ((tr.store p i).σ T.root).J ∧
      ((tr.store p (i + 1)).σ X.root).hF = ((tr.store p i).σ T.root).hj

/-- **G1.7, entry whose previous height is not justified, two windows (theorem B).** Let `U` be an
entry whose previous height is not justified (height `h`, entry block `T`) with `GW(U, a₀, k_F)`
(target attestations, no finality pair needed). Then `U` justifies at a block `X` of `B*₀`'s chain
(so `u₁ = X.slot ≤ u₀ + D₀`), appending `Q = (h, T_h)`, and `X` enters a height whose previous
height is justified `E₁` (its own entry) with predecessor `Q`. If moreover `GW(E₁, a₁, k_F)` for
that actual entry `X`, with serving block `B*₁`, then on the chain of `B*₁` the pair `Q` is
finalized at a block `Z ⪯ B*₁` (so by `u₁ + D₁ ≤ u₀ + D₀ + D₁`): `σ[Z].F = T_h`, which covers `T_h`
and every ancestor.
-/
def PreviousHeightNotJustifiedEntry : Prop :=
  ∀ (acp₀ : ACP) (H : Time → Set (Fin P.n)) (U : Set (NodeBlock P ACP)) (tr : FGTrace P ACP),
    Consensus.Goldilocks.Growing.FGLocalRun acp₀ H U tr →
    ∀ (cF : Nat) (T : NodeBlock P ACP) (a₀ kF : Nat) (p : Fin P.n)
      (i : Nat) (Bs Pr : NodeBlock P ACP) (R : Finset (FG.Att P.n)),
    GoodWindow P ACP H tr cF T a₀ kF p i Bs Pr R →
    ¬ ((tr.store p i).σ T.root).previousHeightJustified →
    ∃ X, JustifiesEntry P ACP (tr.store p (i + 1)) T ((tr.store p i).σ T.root).h X ∧
      (tr.store p (i + 1)).Anc X Bs ∧
      (((tr.store p i).σ T.root).h, T.root) ∈ ((tr.store p (i + 1)).σ X.root).pending ∧
      ((tr.store p (i + 1)).σ X.root).h = ((tr.store p i).σ T.root).h + 1 ∧
      ((tr.store p (i + 1)).σ X.root).Th = X.root ∧
      ((tr.store p (i + 1)).σ X.root).previousHeightJustified ∧
      ∀ (a₁ : Nat) (p₁ : Fin P.n) (i₁ : Nat) (Bs₁ Pr₁ : NodeBlock P ACP)
        (R₁ : Finset (FG.Att P.n)), GoodWindow P ACP H tr cF X a₁ kF p₁ i₁ Bs₁ Pr₁ R₁ →
        ∃ Z ∈ (tr.store p₁ (i₁ + 1)).tree, (tr.store p₁ (i₁ + 1)).Anc Z Bs₁ ∧
          ((tr.store p₁ (i₁ + 1)).σ Z.root).F = T.root ∧
          ((tr.store p₁ (i₁ + 1)).σ Z.root).hF = ((tr.store p i).σ T.root).h

/-- **G1.8 (a), crossing bound (corollary C).** Let `C` be a block at a node `y` honest at its cut
whose chain extends an entry `T` of slot `u` (height `h`), and let `g ≥ 1`, `r ≥ 1` with
`C.slot ≥ u + max(δ_t, r) + g − 1`. If in every `g` consecutive slots after `u` up to `C.slot`
the chain of `C` has an honest proposal whose proposer's pool, for a proposal of slot at least
`u + r`, holds current-entry attestations (height `h`, root `T_h`, target or timeout) by a
progress quorum for its parent's chain before its proposal, then the chain of `C` leaves height `h`,
by justification or timeout, within `max(δ_t, r) + g − 1` slots of `u`. (`r ≥ 1`: attestations for
an entry of slot `u` are signed from `t_u` on; at `max(δ_t, r) = 0` the bound would be one slot
short.) -/
def Crossing : Prop :=
  ∀ (acp₀ : ACP) (H : Time → Set (Fin P.n)) (U : Set (NodeBlock P ACP)) (tr : FGTrace P ACP),
    Consensus.Goldilocks.Growing.FGLocalRun acp₀ H U tr →
    ∀ y (k : Nat) (C T : NodeBlock P ACP) (g r : Nat), y ∈ H (tr.time k) →
    C ∈ (tr.store y k).tree → IsEntry P ACP (tr.store y k) T → (tr.store y k).Anc T C →
    1 ≤ g → 1 ≤ r → T.slot + max P.δt r + g - 1 ≤ C.slot →
    (∀ w, T.slot < w → w + g - 1 ≤ C.slot →
      ∃ (Y Pr : NodeBlock P ACP) (p : Fin P.n) (j : Nat), HonestProposal P ACP H tr p j Y Pr ∧
        (tr.store y k).Anc Y C ∧ w ≤ Y.slot ∧ Y.slot ≤ w + g - 1 ∧
        (T.slot + r ≤ Y.slot →
          P.fg.quorum.On (((tr.store p j).σ Pr.root).chain ++ [Y.fgView])
            (((tr.store p j).atts.filter fun x => x.h = ((tr.store y k).σ T.root).h ∧
              x.T = T.root).map FG.Att.val).toFinset)) →
    ∃ X ∈ (tr.store y k).tree, (tr.store y k).Anc T X ∧ (tr.store y k).Anc X C ∧
      ((tr.store y k).σ T.root).h < ((tr.store y k).σ X.root).h ∧
      X.slot ≤ T.slot + max P.δt r + g - 1

/-- **G1.8 (b), coverage after failed entries (corollary C).** Let `T₁ ⪯ T` on the chain of
`B*₀`, where `T` is an entry whose previous height is not justified and `T₁` is any ancestor of
`T`, and let `T` and its actual successor entry, entered by justifying it, satisfy G1.7's two
windows, with serving block `B*₁`. Then `T₁` is covered on the chain of `B*₁` within
`Σ τ_i + D₀ + D₁ = (T.slot − T₁.slot) + D₀ + D₁` slots of `T₁.slot`, that is by slot
`T.slot + D₀ + D₁`: some `Z ⪯ B*₁` has a finalized block that extends `T₁`. The paper's premises
that `T₁` is an entry strictly below `T` and that the entries after `T₁` up to `T` cross by
timeout are not needed: the conclusion follows from G1.7 at `T` and `T₁ ⪯ T`. -/
def Coverage : Prop :=
  ∀ (acp₀ : ACP) (H : Time → Set (Fin P.n)) (U : Set (NodeBlock P ACP)) (tr : FGTrace P ACP),
    Consensus.Goldilocks.Growing.FGLocalRun acp₀ H U tr →
    ∀ (cF : Nat) (T₁ T : NodeBlock P ACP) (a₀ kF : Nat) (p : Fin P.n)
      (i : Nat) (Bs Pr : NodeBlock P ACP) (R : Finset (FG.Att P.n)),
    GoodWindow P ACP H tr cF T a₀ kF p i Bs Pr R →
    ¬ ((tr.store p i).σ T.root).previousHeightJustified →
    (tr.store p i).Anc T₁ T →
    ∀ X, JustifiesEntry P ACP (tr.store p (i + 1)) T ((tr.store p i).σ T.root).h X →
      (tr.store p (i + 1)).Anc X Bs →
    ∀ (a₁ : Nat) (p₁ : Fin P.n) (i₁ : Nat) (Bs₁ Pr₁ : NodeBlock P ACP)
      (R₁ : Finset (FG.Att P.n)), GoodWindow P ACP H tr cF X a₁ kF p₁ i₁ Bs₁ Pr₁ R₁ →
      ∃ Z ∈ (tr.store p₁ (i₁ + 1)).tree, (tr.store p₁ (i₁ + 1)).Anc Z Bs₁ ∧
        Z.slot ≤ T.slot + (a₀ + cF + kF) + (a₁ + cF + kF) ∧
        ∃ F ∈ (tr.store p₁ (i₁ + 1)).tree, F.root = ((tr.store p₁ (i₁ + 1)).σ Z.root).F ∧
          (tr.store p₁ (i₁ + 1)).Anc T₁ F

/-- The FGStore trace statements under growing faults. Finalized safety counts the faulty
validators, so it is for the stock quorum rule. -/
structure FGStoreTraceAt : Prop where
  finalizedSafety : ∀ [P.fg.StockRule], FinalizedSafety P ACP
  quorumFreeEntries : QuorumFreeEntries P ACP

/-- The FGStore service statements under growing faults (`CacheAcceptance` binds no
honest set and is the static one). -/
structure FGStoreServiceAt : Prop where
  previousHeightJustifiedEntry : PreviousHeightJustifiedEntry P ACP
  previousHeightNotJustifiedEntry : PreviousHeightNotJustifiedEntry P ACP
  crossing : Crossing P ACP
  coverage : Coverage P ACP

/-- **FGStore, part 2, under growing faults.** -/
def FGStoreTrace : Prop := ∀ (P : Params) (ACP : Type), FGStoreTraceAt P ACP

/-- **FGStore, part 3, under growing faults.** -/
def FGStoreService : Prop := ∀ (P : Params) (ACP : Type), FGStoreServiceAt P ACP

end Consensus.Goldilocks.Store.Growing

end
