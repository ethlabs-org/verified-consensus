module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace

@[expose] public section

/-! # Goldilocks milestone FGStore, part 2: FG traces (statements)

Transcribed from `specs/goldilocks/tex/goldilocks-claims.tex`, the
multi-node FG store nodes over FG traces (`FGLocalRun`): G1.4 (finalized safety) and the core of
G1.10 (quorum-free entries, with the timeouters of (K1′)), with the node's own proposal in its
scope, which is a test case that the trace contract has to express
(the pool at the proposal step, the signing times of its honest attestations through unforgeability,
and that no object received at the proposal time precedes the proposal). G1.6–G1.9 and
G1.10's C1.1 scope ((a)–(c), with (K0)) are later statements of this part.

Statements only: no proofs here. -/

namespace Consensus.Goldilocks.Store

variable (P : Params) (ACP : Type)

open Classical in
/-- The validators that are faulty, or honest and sign at or before `T₀` an attestation whose
height pair names `E` (claims G1.10, (K1)). -/
noncomputable def namers (H : Set (Fin P.n)) (tr : FGTrace P ACP) (T₀ : Time)
    (E : NodeBlock P ACP) : Set (Fin P.n) :=
  {v | v ∉ H ∨ ∃ j a, tr.SignAt v j a ∧ tr.time j ≤ T₀ ∧ a.T = E.root}

/-- The validators that sign at or before `T₀` a timeout at height `h` (claims G1.10, (K1′)):
under the witnessed timeout such a timeout counts at height `h` on every chain, whatever block
it names. -/
def timeouters (tr : FGTrace P ACP) (T₀ : Time) (h : Nat) : Set (Fin P.n) :=
  {v | ∃ j a, tr.SignAt v j a ∧ tr.time j ≤ T₀ ∧ a.timeout = true ∧ a.h = h}

/-- **G1.4, finalized safety.** In an FG trace (with unforgeable honest signatures and the
honest validators' records serialized, `FGLocalRun`), if the faulty validators number fewer than
`2q − n`, the finalized tips of any two honest nodes, at any two cuts, are compatible (inside the
coherent set `U`). -/
def FinalizedSafety : Prop :=
  ∀ (acp₀ : ACP) (H : Set (Fin P.n)) (U : Set (NodeBlock P ACP)) (tr : FGTrace P ACP),
    FGLocalRun acp₀ H U tr → Hᶜ.ncard < 2 * P.fg.q - P.n →
    ∀ y ∈ H, ∀ z ∈ H, ∀ i j, Compatible U (tr.store y i).F (tr.store z j).F

/-- **G1.10, quorum-free entries (the core).** Let `𝓔` be a set of entry-height pairs, `T₀`, `T`
public times and `y` honest. Assume (K1′_𝓔): for every `(E, h) ∈ 𝓔` the validators that are
faulty, or sign at or before `T₀` an attestation naming `E` or a timeout at height `h`, have weight
less than `q`, and no honest attestation signed in `(T₀, T]` names a block of `𝓔` or is a timeout
at a height of `𝓔`. Let `X` be a block that `y` accepts before `T + Δ`, or its own proposal of the
slot that starts at `T + Δ` (accepted in that tick, before any object received then). If
`(E, h) ∈ 𝓔` and `E` is the entry of height `h` on the chain of `X` (some accepted ancestor of
`X` has state height `h` and entry `E`), then `E` gets neither a target nor a progress quorum on
that chain, so it is never left there: `X`'s state still has height `h` and entry `E`, and its
progress set (which contains its target set) is below `q`. -/
def QuorumFreeEntries : Prop :=
  ∀ (acp₀ : ACP) (H : Set (Fin P.n)) (U : Set (NodeBlock P ACP)) (tr : FGTrace P ACP)
    (𝓔 : Set (NodeBlock P ACP × Nat)) (T₀ T : Time) (y : Fin P.n),
    FGLocalRun acp₀ H U tr → P.IsPublic T₀ → P.IsPublic T → y ∈ H →
    (∀ e ∈ 𝓔, (namers P ACP H tr T₀ e.1 ∪ timeouters P ACP tr T₀ e.2).ncard < P.fg.q) →
    (∀ v ∈ H, ∀ j a, tr.SignAt v j a → T₀ < tr.time j → tr.time j ≤ T → ∀ e ∈ 𝓔,
      a.T ≠ e.1.root ∧ (a.timeout = true → a.h ≠ e.2)) →
    ∀ i X, tr.AcceptAt y i X →
      (tr.time i < T + P.Δ ∨
        (tr.time i = T + P.Δ ∧ X.proposer = y ∧ P.slotTime X.slot = T + P.Δ)) →
    ∀ e ∈ 𝓔, ∀ A ∈ (tr.store y (i + 1)).tree, (tr.store y (i + 1)).Anc A X →
      ((tr.store y (i + 1)).σ A.root).h = e.2 → ((tr.store y (i + 1)).σ A.root).Th = e.1.root →
      ((tr.store y (i + 1)).σ X.root).h = e.2 ∧ ((tr.store y (i + 1)).σ X.root).Th = e.1.root ∧
        ((tr.store y (i + 1)).σ X.root).prog.card < P.fg.q

end Consensus.Goldilocks.Store

end
