module
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Trace

@[expose] public section

/-! # Goldilocks milestone FGStore, part 3: the FG service lemmas (notions)

Adapted from `specs/goldilocks/tex/goldilocks-claims.tex`, §"L1: components / Finality gadget",
with a weakened P5: the good window `GW(E, a, k_F)`, G1.6 (entry whose previous height is
justified, theorem A), G1.7 (entry whose previous height is not justified, two windows, theorem B),
G1.8 (crossing and coverage, corollary C) and G1.9 (a) (cache acceptance, per call).
G1.9 (b) is not fixed in the claims yet, and G1.10 at C1.1's scope is a composition statement.

This file has the notions, the good window for a fixed honest set, and G1.9 (a), which binds no
honest set. G1.6–G1.8 are stated once, for growing faults (`Statements/FGStore/Growing`); their
proof reads the window of a run cut at the proposal, where the honest set is fixed.

**Shape: over FG traces.** The conclusions are about one chain and the FG transition, but the
good window is a premise on attestations as they reach an honest proposer: when they are signed (P2,
the emission deadline), that they are in the proposer's pool before its proposal (P3–P4), and that
the proposal includes every pooled attestation for its parent's current entry (P5). Pools, signing
times and honest proposals exist only in an FG trace, so the statements are over FG traces
(`FGLocalRun`), with the adapted `GW` premises (P5 weakened, below) that the composition node C1.2
discharges; P7 (durable, serialized honest clients) is part of `FGLocalRun`.

**Reading.**
* An entry `E = (h, T_h, u)` is given by its entry block `T`: a held block whose state's entry is
  itself (`σ[T].T_h = T`, `IsEntry`), with `h = σ[T].h` and `u = T.slot`; its entry state `σ[T]`
  gives `previous_height_justified(E)` and `P_E = (σ[T].h_j, σ[T].J)`.
* The serving block `B*` is the honest proposer `p`'s own proposal, accepted at `p`'s cut `i`
  (at its slot's start); "the chain of `B*`" is read in `p`'s store after that cut.
* `c_F = ⌈(6Δ + Δ_F)/(4Δ)⌉` comes from the delivery bound `Δ_F`, which the FG lemmas do not read
  (P4 states the delivery it gives), so `c_F` is a parameter.
* A faulty attestation has no signing time: P2 counts it when it is already on the chain of `B*`'s
  parent or, through P3–P4, in the proposer's pool. "Already on the chain of `B*`" reads as on the
  chain of `B*`'s parent (every attestation of `B*` itself is on `B*`'s chain, which would empty the
  deadline).
* P5 requires only the pooled attestations for the parent's current entry `(σ[Pr].h, σ[Pr].T_h)`
  (target or timeout), which `valid_attestation` always accepts. The claims' P5 is
  `proposal_attestations`' rule, every pooled attestation valid against the parent's state; the
  older votes that rule adds (a lower height, with a pending finality pair) are used by no lemma
  here: each pending pair is finalized through the finality pair of the current entry's target
  attestations, and finalizing the newest pending pair covers the older ones. So P5 is weaker than
  the claims' and the lemmas stronger (docs/decisions.md, "Final liveness"). A malformed pooled
  attestation for the current entry would make `B*` refused, so in a trace whose pools hold one no
  window is good (a node's wire checks exclude it).
* "Finalized `P_E = (h−1, J_E)` at or before the block `X` that justifies `E`" reads as
  `σ[X].F = J_E` with `σ[X].h_F = h − 1` (the gate opens only when `h_F = h_j`, and no later pair
  is pending at `X`); "justified at `X`" as `σ[X].J = T_h`, `σ[X].h_j = h`; "`h` does not cross
  by timeout first" as: every block from `T` to `X`, `X` excluded, keeps height `h` and entry
  `T_h`. "By slot `u + D`" follows from `X ⪯ B*` and P1.

Statements only: no proofs here. -/

namespace Consensus.Goldilocks.Store

variable (P : Params) (ACP : Type)

/-- `T` is an entry block in `st`: held, and the entry of its own state's height. -/
def IsEntry (st : Store P ACP) (T : NodeBlock P ACP) : Prop :=
  T ∈ st.tree ∧ (st.σ T.root).Th = T.root

/-- `B` is an honest proposal at cut `i` with parent `Pr`: the own proposal of the honest `p`,
accepted at its slot's start, whose parent `Pr` is held, and which includes every attestation of
`p`'s pool for `Pr`'s current entry (its height and entry, target or timeout) that is not on `Pr`'s
chain. The composition's inclusion rule, uncapped, includes these and also the older votes that
`valid_attestation` accepts. -/
def HonestProposal (H : Set (Fin P.n)) (tr : FGTrace P ACP) (p : Fin P.n) (i : Nat)
    (B Pr : NodeBlock P ACP) : Prop :=
  p ∈ H ∧ tr.AcceptAt p i B ∧ B.proposer = p ∧ P.slotTime B.slot = tr.time i ∧
    Pr ∈ (tr.store p i).tree ∧ B.parent = some Pr.root ∧
    ∀ r ∈ (tr.store p i).atts, r.h = ((tr.store p i).σ Pr.root).h →
      r.T = ((tr.store p i).σ Pr.root).Th → ¬ (tr.store p i).OnChain Pr r → r ∈ B.fgPayload

/-- **The good window `GW(E, a, k_F)`** for the entry with entry block `T`, with slack `c_F`,
served by the block `Bs` that `p` proposes at cut `i` on the parent `Pr`, with the attestations `R`:
* P1, P5: `Bs` is an honest proposal (accepted, so it passes `state_transition`) of a slot in
  `I(E, a, k_F) = [u + a + c_F, u + a + c_F + k_F]`, whose parent `Pr` extends `T`;
* P2: the validators of `R` are a quorum for a block on `Pr`'s chain; each attestation is a target
  attestation for `E` (height `h`, root `T_h`, no timeout), carrying `P_E` at an entry whose
  previous height is justified, and is on `Pr`'s chain already or, when its signer is honest, signed
  by `t_{u+a} + 6Δ`;
* P3–P4: each attestation is on `Pr`'s chain or in `p`'s pool at its proposal cut (processed at an
  earlier cut, before every object received at `t_{v*}`: the trace's tick order);
* P6: `δ_t ≥ D = a + c_F + k_F`. -/
structure GoodWindow (H : Set (Fin P.n)) (tr : FGTrace P ACP) (cF : Nat) (T : NodeBlock P ACP)
    (a kF : Nat) (p : Fin P.n) (i : Nat) (Bs Pr : NodeBlock P ACP) (R : Finset (FG.Att P.n)) :
    Prop where
  /-- P1, P5: an honest proposal. -/
  proposal : HonestProposal P ACP H tr p i Bs Pr
  /-- `T` is an entry block at `p`. -/
  entry : IsEntry P ACP (tr.store p i) T
  /-- P1: the parent extends `T`. -/
  extends_entry : (tr.store p i).Anc T Pr
  /-- P1: the slot is in the window. -/
  window : T.slot + a + cF ≤ Bs.slot ∧ Bs.slot ≤ T.slot + a + cF + kF
  /-- P2: the attestations' validators are a quorum for a block on the parent's chain. -/
  quorum : P.fg.quorum.On ((tr.store p i).σ Pr.root).chain (R.image FG.Att.val)
  /-- P2: target attestations for `E`, carrying `P_E` at an entry whose previous height is
  justified. -/
  fgAtts : ∀ r ∈ R, r.h = ((tr.store p i).σ T.root).h ∧ r.T = T.root ∧ r.timeout = false ∧
    (((tr.store p i).σ T.root).previousHeightJustified →
      r.fin = some (((tr.store p i).σ T.root).hj, ((tr.store p i).σ T.root).J))
  /-- P2: on the chain already, or (honest) signed by `t_{u+a} + 6Δ`. -/
  emitted : ∀ r ∈ R, (tr.store p i).OnChain Pr r ∨
    (r.val ∈ H → ∃ j, tr.SignAt r.val j r ∧ tr.time j ≤ P.slotTime (T.slot + a) + 6 * P.Δ)
  /-- P3–P4: on the chain already, or in the proposer's pool before its proposal. -/
  pooled : ∀ r ∈ R, (tr.store p i).OnChain Pr r ∨ r ∈ (tr.store p i).atts
  /-- P6. -/
  params : a + cF + kF ≤ P.δt

/-- `X` justifies the entry `T` at height `h` in `st`, and every block from `T` to `X`, `X`
excluded, keeps height `h` and entry `T` (so `h` is not left before `X`, by timeout or
otherwise). -/
def JustifiesEntry (st : Store P ACP) (T : NodeBlock P ACP) (h : Nat) (X : NodeBlock P ACP) :
    Prop :=
  X ∈ st.tree ∧ st.Anc T X ∧ (st.σ X.root).hj = h ∧ (st.σ X.root).J = T.root ∧
    ∀ Y ∈ st.tree, st.Anc T Y → st.Anc Y X → Y ≠ X →
      (st.σ Y.root).h = h ∧ (st.σ Y.root).Th = T.root

open Classical in
/-- The FG state after `update_finality(Σ, σ)`'s `h_max` and justification steps, which its
finalization step reads (`updateFinality`'s `st₂`). -/
noncomputable def afterJustification (st : Store P ACP) (σ : FG.ChainState P.n) :
    Store P ACP :=
  let st₁ : Store P ACP := { st with hmax := max st.hmax σ.h }
  match st₁.blocks σ.J with
  | some X =>
      if st₁.Anc st₁.F X ∧ LexLt (st₁.hj, st₁.J.root) (σ.hj, σ.J) then
        { st₁ with J := X, hj := σ.hj }
      else st₁
  | none => st₁

/-- **G1.9 (a), cache acceptance (per call).** When `update_finality(Σ, σ[B])` runs (for a held
`B` whose state `σ = σ[B]` has `h_j < h` and finalizes an ancestor `X` of `B`, as in
`fg_on_block`) with `Σ.F ≺ X`, `X ⪯ Σ.J` after the call's justification step, and
`has_viable_descendant(Σ, X)` after its `h_max` step, then `X ⪯ Σ.F` afterwards. (The
finalization step reads viability after the justification step too: if `σ.h ≥ Σ.h_max`,
`B` itself is a viable descendant at the updated maximum; otherwise the maximum is unchanged,
and the existing witness stays viable, either with unchanged justification or through the gap
`σ.h_j + 1 < h_max`; witnesses at or above the maximum remain viable.) -/
def CacheAcceptance : Prop :=
  ∀ (st : Store P ACP) (B : NodeBlock P ACP) (X : NodeBlock P ACP),
    B ∈ st.tree → (st.σ B.root).hj < (st.σ B.root).h → st.blocks (st.σ B.root).F = some X →
    st.Anc X B → st.Anc st.F X → st.F ≠ X →
    (afterJustification P ACP st (st.σ B.root)).Anc X
      (afterJustification P ACP st (st.σ B.root)).J →
    ({ st with hmax := max st.hmax (st.σ B.root).h } : Store P ACP).HasViableDescendant X →
    (st.updateFinality (st.σ B.root)).Anc X (st.updateFinality (st.σ B.root)).F

end Consensus.Goldilocks.Store

end
