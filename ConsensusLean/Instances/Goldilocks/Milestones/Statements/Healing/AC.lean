module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Events

@[expose] public section

/-! # Goldilocks milestone Healing: the AC healing vocabulary (statements)

Transcribed from `specs/goldilocks/tex/goldilocks-claims.tex` §"Healing: top-level statements":
the healing vocabulary read on an AC trace of the Goldilocks AC. `ḡ = max(g, 0)`, the lock
lifetime bound `Θ` (`4(k + 1)Δ` with the optimistic confirmation on, `(4k − 2)Δ` with it off),
`Healthy(g)` (`GST(g)`, every honest validator awake from `ḡ`,
`3f ≤ n − 1`), `Catch(κ)` (accepted-old-block catch-up), **trivial frames**, **driven** AC traces,
the proposer premise `Prop(G_p)`, slow locks (`SlowLockAt`), the protected blocks (`Protected`),
the retention premise `Inv` and the proposal geometry `Geo`. The run-level healing nodes
are in `Statements/Healing/Run`.

A trivial frame is not a frame of a reachable Goldilocks run: the frame of every call of an
honest `y` is the tree of the blocks `y` has accepted, rooted at genesis, with
`F = genesis` and every block a viable head.

Statements only: no proofs here. -/

namespace Consensus.Goldilocks.AC

variable (sp : ACParams)

/-- `ḡ = max(g, 0)`. -/
def gbar (g : Time) : Time := max g 0

/-- `Θ`, the time from a lock write to its expiry (claims §"Healing: top-level statements",
"Healing notation"): `4(k + 1)Δ` when the optimistic confirmation runs (an optimistic lock can be
written at `t_j`), `(4k − 2)Δ` otherwise (a lock of the confirmation update, written at
`t_j + 6Δ`, is dead at `t_{j+k+1}`). -/
def Θ : Time :=
  if sp.optimistic then 4 * ((sp.k : Time) + 1) * sp.Δ else (4 * (sp.k : Time) - 2) * sp.Δ

variable {sp} {FGP : Type}

/-- `p`'s proposal of slot `s` is the block `P` it makes at `t_s` from `ac_proposal` (claims
§"Healing: top-level statements", "honest proposal"): its `ac_proposal` at cut `k` at `t_s`
returns the duty head `d` and the payload `pay`, and `P` has parent `d.head`, slot `s`, proposer
`p` and payload `pay`; `p` passes it to its own `ac_on_block` at a later cut at the same time.
(The parent is part of "the block made from `ac_proposal`": without it a block of the right slot
and payload on another parent would count.) -/
def HonestProposal (tr : GTrace sp FGP) (p : Fin sp.n) (s : Nat) (P : Blk sp.n FGP) : Prop :=
  ∃ k ℓ d pay, tr.CallAt p k ℓ ∧ ℓ.call = .proposal ∧
    (acProposal sp (tr.state p k) ℓ.frame (tr.time k)).2 = some (d, pay) ∧
    tr.time k = sp.ts s ∧ P.parent = some d.head.root ∧ P.slot = s ∧ P.proposer = p ∧
    P.acPayload = pay ∧ ∃ j, k < j ∧ tr.AcceptAt p j P ∧ tr.time j = sp.ts s

/-- **A driven AC trace** (claims §"Healing: top-level statements"), besides the AC wire checks:
(a) every block other than genesis that an honest `y` passes to `ac_on_block` at time `t` has its
slot's proposer, a slot at most `slot(t)`, and a parent of smaller slot that is genesis or was
passed to `y`'s `ac_on_block` earlier; a block of an honest proposer's slot is that proposer's
proposal; (b) the AC part of the tick order (C0.4): every honest node awake at a public time `t`
runs its tick there; the honest proposer of a slot `s > 0` awake and joined at `t_s` runs
`ac_proposal` after its tick and, when it returns a payload, passes its block (on the returned
head) to its own
`ac_on_block` at once, before any object received at `t_s`. -/
structure Driven (proposer : Nat → Fin sp.n)
    (tr : GTrace sp FGP) (H : Set (Fin sp.n)) : Prop where
  /-- (a) Blocks have their slot's proposer, a slot not in the future, and an earlier parent. -/
  blocks : ∀ y ∈ H, ∀ i B, tr.AcceptAt y i B → B.root ≠ sp.genesisRoot →
    B.proposer = proposer B.slot ∧ B.slot ≤ sp.slot (tr.time i) ∧
    ∃ Pb : Blk sp.n FGP, B.parent = some Pb.root ∧ Pb.slot < B.slot ∧
      (Pb.root = sp.genesisRoot ∨ ∃ k < i, tr.AcceptAt y k Pb)
  /-- (a) A block of an honest proposer's slot is that proposer's proposal. -/
  honest_slot : ∀ y ∈ H, ∀ i B, tr.AcceptAt y i B → B.root ≠ sp.genesisRoot →
    proposer B.slot ∈ H → HonestProposal tr (proposer B.slot) B.slot B
  /-- (b) Every honest node awake at a public time runs its tick there. -/
  tick : ∀ y ∈ H, ∀ t, 0 ≤ t → sp.toParams.IsPublic t → tr.awake y t →
    ∃ i ℓ, tr.CallAt y i ℓ ∧ ℓ.call = .tick ∧ tr.time i = t
  /-- (b) The honest joined proposer of slot `s > 0` runs `ac_proposal` at `t_s`, after its
  tick; when it returns a payload, it passes its block to its own `ac_on_block` at once. -/
  proposal : ∀ s, 0 < s → ∀ p ∈ H, p = proposer s → tr.awake p (sp.ts s) →
    JoinedAt tr p (sp.ts s) →
    ∃ k ℓ, tr.CallAt p k ℓ ∧ ℓ.call = .proposal ∧ tr.time k = sp.ts s ∧
      ((∃ pay, ProposalAt tr p k ℓ pay) → ∃ P, HonestProposal tr p s P)
  /-- (b) No object received at a public time is processed before the tick there. -/
  tick_first : ∀ y ∈ H, ∀ i j ℓ ℓ', tr.CallAt y i ℓ → tr.CallAt y j ℓ' → ℓ'.call = .tick →
    tr.time i = tr.time j → (∃ m, ℓ.call = .message m) → j < i
  /-- (b) No object received at a slot start is processed by its honest proposer before its
  `ac_proposal` there: every AC message or block call of the node at the time of its `ac_proposal`
  comes after it (the own block, passed at once, included). -/
  proposal_first : ∀ y ∈ H, ∀ i j ℓ ℓ', tr.CallAt y i ℓ → tr.CallAt y j ℓ' →
    ℓ'.call = .proposal → tr.time i = tr.time j →
    ((∃ m, ℓ.call = .message m) ∨ ∃ B, ℓ.call = .block B) → j < i

end Consensus.Goldilocks.AC

end
