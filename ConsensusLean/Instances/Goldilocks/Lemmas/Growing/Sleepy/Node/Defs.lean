module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.CommitteeRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Premises
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy` with growing faults: origins and the record invariant

The vocabulary for a time-indexed honest set `H : Time → Set (Fin n)`.
Every node quantifier reads honesty at the cut of the event it constrains:

* `HVoteAt tr H y i e`: a vote cast at a cut at which its node is honest. A vote of a node
  compromised at the time of the cut is not constrained by the run, so every vote quantifier of the
  invariant ranges over `HVoteAt`;
* an **origin** (`OriginWithin`, `OriginBefore`): a result or an optimistic selection
  of a node honest at its event cut. Events are immutable, so a later compromise removes no
  origin;
* the slot voters still honest at `d` (`VotersAt`), the count shapes `SleepyBoundsFrom`
  (`f_d < n / 2` at every `d ≤ b`, and, for the slots from a first slot on, the slot count
  `FaultBoundAt (t_s + Δ) d` for `d ≤ t_s + 6Δ`), the finite service `SleepyServiceBefore` and its
  form from a start time `SleepyServiceFrom` (sends and acceptances from `a`, older acceptances
  caught up by `a + κ`), and the invariant `SleepyInvariantUpTo` (S1–S3, every node at its own cut).
  -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}

/-- **The finite Sleepy service under growing faults**: AC message service and acceptance relay
(senders honest at the send, recipients honest at the reading call), and node acceptance relay
inside the blocks held while honest. -/
structure SleepyServiceBefore (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (ΔF b : Time) : Prop where
  deltaF : 0 < ΔF
  message : ∀ x i v, x ∈ H (tr.time i) → tr.projAC.SendOrAdmit x i v → 0 ≤ tr.time i →
    ∀ y j ℓ, y ∈ H (tr.time j) → tr.projAC.CallAt y j ℓ → tr.projAC.deadline y j (tr.time i) ≤ b →
      tr.projAC.deadline y j (tr.time i) ≤ tr.time j →
      AC.MessageServedBefore tr.projAC y j (tr.time i) v
  acRelay : ∀ x i B, x ∈ H (tr.time i) → tr.projAC.AcceptAt x i B → 0 ≤ tr.time i →
    ∀ y j ℓ, y ∈ H (tr.time j) → tr.projAC.CallAt y j ℓ → tr.projAC.deadline y j (tr.time i) ≤ b →
      tr.projAC.deadline y j (tr.time i) ≤ tr.time j → Anc (tr.HonestBlocksAt H) ℓ.frame.F B →
      ∃ k ≤ j, tr.projAC.AcceptAt y k B ∧ tr.time k < tr.projAC.deadline y k (tr.time i)
  relay : ∀ x i B, x ∈ H (tr.time i) → tr.AcceptAt x i B → 0 ≤ tr.time i →
    ∀ y j, y ∈ H (tr.time j) → tr.IsCall y j → tr.deadline y j (tr.time i) sp.Δ ≤ b →
      tr.deadline y j (tr.time i) sp.Δ ≤ tr.time j →
      Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F B → tr.BlockAcceptedBy y j (tr.time i) B

variable (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))

/-- A vote cast at a cut at which its node is honest. -/
def HVoteAt (y : Fin sp.n) (i : Nat) (e : AC.Em sp (List (FG.Att sp.n))) : Prop :=
  y ∈ H (tr.time i) ∧ AC.VoteAt tr.projAC y i e

/-- An origin of label `s` whose event cut is at a time `≤ b`. -/
def OriginWithin (C : AC.Blk sp.n (List (FG.Att sp.n))) (s : Nat) (b : Time) : Prop :=
  ∃ x i CV, x ∈ H (tr.time i) ∧ tr.time i ≤ b ∧
    (AC.ResultAt tr.projAC x i s C CV ∨ AC.OptimisticLockAt tr.projAC x i s C CV)

/-- `B` is genesis or an ancestor (inside the blocks held while honest) of an origin within `b`. -/
def OnOriginChainWithin (B : AC.Blk sp.n (List (FG.Att sp.n))) (b : Time) : Prop :=
  B.root = sp.genesisRoot ∨ ∃ C s, OriginWithin tr H C s b ∧ Anc (tr.HonestBlocksAt H) B C

/-- **The committee count shapes through `b` for the slots from `σ₀` on**: for every slot `s ≥ σ₀`,
CS at the slot-`s` committee (`FaultBoundK`, faults charged at `d`, readiness at `t_s + Δ`) at
every `d ∈ [t_s + Δ, min b (t_s + 6Δ)]`, and CS2 `2 f_d < |K s|` among the slot-`s` committee at
every `d ∈ [t_s, min b (t_s + 2Δ)]`. -/
structure CommitteeBoundsFrom (K : AC.CommitteeDict sp.n) (σ₀ : Nat) (b : Time) : Prop where
  slotK : ∀ (s : Nat) (d : Time), σ₀ ≤ s → sp.ts s + sp.Δ ≤ d → d ≤ b →
    d ≤ sp.ts s + 6 * sp.Δ → AC.FaultBoundK K s tr.projAC (H d) (sp.ts s + sp.Δ)
  twoK : ∀ (s : Nat) (d : Time), σ₀ ≤ s → sp.ts s ≤ d → d ≤ b → d ≤ sp.ts s + 2 * sp.Δ →
    2 * (K.committee s ∩ (H d)ᶜ).ncard < (K.committee s).ncard

/-- **The Sleepy record invariant up to `b`** (S1–S3). A node's state before cut `i` is read at a
time `t ∈ [0, b]` at or after every earlier cut, with the node honest at `t` (the convention of
`HonestBlocksAt`): the state depends only on the earlier cuts. FG sources are the node's own event
at cut `i`, so `sources` reads honesty at the cut. -/
structure SleepyInvariantUpTo (b : Time) : Prop where
  /-- S1: any two origins within `b` are compatible. -/
  origins_compatible : ∀ C s C' s', OriginWithin tr H C s b → OriginWithin tr H C' s' b →
    Compatible (tr.HonestBlocksAt H) C C'
  /-- S2: every honest vote at a time `≤ b` of a slot after the label of an origin within `b`
  extends it. -/
  vote_extends : ∀ C s, OriginWithin tr H C s b → ∀ y i e, HVoteAt tr H y i e →
    tr.time i ≤ b → s < e.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e.msg C
  /-- S1: the state of a node before a cut whose earlier cuts are at times `≤ t ≤ b`, with the node
  honest at `t`: the record names a block of its tree that is genesis or an origin within `b`. -/
  record : ∀ y i t, 0 ≤ t → (∀ k < i, tr.time k ≤ t) → t ≤ b → y ∈ H t →
    ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧
      (C.root = sp.genesisRoot ∨ ∃ s, OriginWithin tr H C s b)
  /-- S1: `Σ.F` and `Σ.J` are on the chain of the origins within `b` (state read at `t`). -/
  caches : ∀ y i t, 0 ≤ t → (∀ k < i, tr.time k ≤ t) → t ≤ b → y ∈ H t →
    OnOriginChainWithin tr H (tr.state y i).fg.F b ∧
      OnOriginChainWithin tr H (tr.state y i).fg.J b
  /-- S1: every stored lock names a block of the node's tree on the chain of the origins within
  `b` (state read at `t`). -/
  locks : ∀ y i t, 0 ≤ t → (∀ k < i, tr.time k ≤ t) → t ≤ b → y ∈ H t →
    ∀ l ∈ (tr.state y i).ac.locks,
    ∃ L ∈ (tr.state y i).fg.tree, L.root = l.block ∧ OnOriginChainWithin tr H L b
  /-- S1: every FG source is on the chain of the origins within `b`. -/
  sources : ∀ y i, y ∈ H (tr.time i) → (∀ k < i, tr.time k ≤ b) → ∀ ℓ C,
    AC.ToFGAt tr.projAC y i ℓ C → OnOriginChainWithin tr H C b
  /-- S3 (full reads): an origin within `b` that the node holds (state read at `t`) is at or below
  its `fc_root`, or in its full viable tree. -/
  viable : ∀ y i t, 0 ≤ t → (∀ k < i, tr.time k ≤ t) → t ≤ b → y ∈ H t → ∀ C s,
    OriginWithin tr H C s b → C ∈ (Node.frame (tr.state y i)).tree →
    (Node.frame (tr.state y i)).Anc C (Node.frame (tr.state y i)).F ∨
      C ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree

variable {tr H}

theorem hVoteAt_iff {y : Fin sp.n} {i : Nat} {e : AC.Em sp (List (FG.Att sp.n))} :
    HVoteAt tr H y i e ↔ y ∈ H (tr.time i) ∧ AC.VoteAt tr.projAC y i e :=
  Iff.rfl

/-! ### The per-node fields at a cut -/

end Consensus.Goldilocks.Compose.Growing

end
