module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Run
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Growing.Persist

@[expose] public section

/-! # Goldilocks milestone Healing under growing faults: the run-level statements (statements)

The run-level healing vocabulary and G1.9 (b) (`CacheAcceptance`, the growing form of HR.5) for a
time-indexed honest set `H` (antitone), over `Growing.GoldilocksRun`: the definitions the growing
healing proofs read. HR.1–HR.4, H.2 (run), H.3 and H.4 are not
stated under growing faults. The definitions read the honest set as follows:

* **who is honest where**: a node at a cut is honest at the time of the cut; a signer at its
  signing cut; "the state at `t`" and "after all events at `t`" are read over the validators
  honest at `t`, and "every honest node by `t`" is every node honest at `t`;
* **the snapshot height `H_z`** is read over every node while it was honest, up to `c_z`, also over
  nodes compromised by `c_z`. A signer has an entry of its row's height in its own tree when it
  signs. So a row signed by `c_z` by a validator honest at its signing has height at most `H_z`, and
  a higher row was signed after `c_z`, by a validator that was honest at `c_z`;
* **when faults are charged**: `Healthy(g)` charges `3 f_t ≤ n − 1` at every `t`, and
  the (K1) clause of HR.1 (c) charges the namers of an entry at the acceptance of the block that
  they would certify (`Store.Growing.namers`);
* **the proposer** of a healed slot `s` is honest through `t_s + hold`
  (`Regimes.Growing.hold`).

The vocabulary that binds no honest set (`FirstCutAfter`, `cutZ`, the constants, `T_heal`) is the
static one.

Statements only: no proofs here. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar declaredSupportVotes)
open Regimes.Growing (hold)

section Vocabulary

variable {P : Params} {A : NodeAC P} (tr : RunTrace A) (H : Time → Set (Fin P.n))

/-- `H_z` under growing faults: the greatest `Σ.h_max` that a node had by `c_z` while it was honest
(`t` is a time at which it was honest). A node compromised by `c_z` counts with what it held before:
otherwise a row that it signed before `c_z` could be above `H_z`, with no signer honest at `c_z`.
For a fixed honest set, in a run with a cut after `c_z`, this is the greatest `Σ.h_max` after all
events at `c_z`. -/
noncomputable def HZ (g : Time) : Nat :=
  sSup {h | ∃ y j t, 0 ≤ t ∧ t ≤ cutZ P g ∧ (∀ k < j, tr.time k ≤ t) ∧ y ∈ H t ∧
    (tr.state y j).fg.hmax = h}

/-- **The reset `a_z`** under growing faults: the first time at which a validator honest at its
signing and at `c_z` signs an attestation whose height pair has height `H_z + 1`. Honesty at `c_z`
follows from honesty at the signing: such a row is above `H_z`, so it is signed after `c_z`. -/
def IsReset (g a : Time) : Prop :=
  (∃ y k att, y ∈ H (max (cutZ P g) (tr.time k)) ∧ tr.SignAt y k att ∧
      att.h = HZ tr H g + 1 ∧ tr.time k = a) ∧
    ∀ y k att, y ∈ H (max (cutZ P g) (tr.time k)) → tr.SignAt y k att →
      att.h = HZ tr H g + 1 → a ≤ tr.time k

/-- **A start for the floors after the reset**: a time `a` after `c_z`, with the reset at most `lag`
after it and by `b`. A slow lock written just after the reset has its window from before the reset.
The window has to start after `c_z`, not after the reset. So with `lag` as long as the window, the
floors count from `a`, up to a window earlier than the reset. -/
structure ResetWithin (lag g b a : Time) : Prop where
  cutZ_lt : cutZ P g < a
  le : a ≤ b
  reset : ∃ t, IsReset tr H g t ∧ t ≤ a + lag ∧ t ≤ b

/-- **`Catch(κ)` over a run** under growing faults: a block accepted at a time `< ḡ` by a node
honest at its acceptance is accepted before `ḡ + κ` by every validator `y` honest at `ḡ + κ` whose
`Σ.F` at `ḡ + κ` it extends. -/
def CatchRun (g κ : Time) : Prop :=
  ∀ x i B, x ∈ H (tr.time i) → tr.AcceptAt x i B → tr.time i < gbar g →
    ∀ y j, y ∈ H (gbar g + κ) → tr.FirstCutFrom j (gbar g + κ) →
      Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F B → ∃ k < j, tr.AcceptAt y k B

/-- No restart after `t` of a node honest at its restart. -/
def NoRestartAfter (t : Time) : Prop :=
  ∀ y k, y ∈ H (tr.time k) → tr.RestartAt y k → tr.time k ≤ t

end Vocabulary

section Goldilocks

variable {sp : ACParams}
  (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))

/-- **A high origin** `(B, j)` under growing faults: written by `x` honest at its write and at
`c_z`. Its block is above `H_z`, so a write by an honest `x` is after `c_z`. -/
def HighOrigin (g : Time) (x : Fin sp.n) (i j : Nat) (B : AC.Blk sp.n (List (FG.Att sp.n))) :
    Prop :=
  x ∈ H (max (cutZ sp.toParams g) (tr.time i)) ∧ tr.JoinedAt x (tr.time i) ∧
    (∃ CV, Compose.StoredFastLockAt tr x i j B CV) ∧
    HZ tr H g + 1 ≤ ((tr.state x i).fg.σ B.root).h

end Goldilocks

/-- **G1.9 (b) under growing faults, cache acceptance.** In a Goldilocks run under growing
faults, from any starts, under `NoColl`: at every acceptance of a block `B` by a node honest at
that cut, with fewer than a third of the validators compromised by the cut (`3 f ≤ n − 1`, charged
where it is consumed), `F* = σ[B].F` satisfies `F* ⪯ Σ.F` after that `fg_on_block` call. (The
claims' reset and height bound are not needed, as in the static HR.5.) The FG uses the stock
quorum rule. -/
def CacheAcceptance : Prop :=
  ∀ (sp : ACParams) [sp.toParams.fg.StockRule]
    (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (Payload sp.n)) (H : Time → Set (Fin sp.n))
    (tr : GoldilocksTrace sp) (ini : Fin sp.n → (goldilocksNode sp).State),
    Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini →
    Compose.NoCollRun dg tr →
      ∀ y k B, y ∈ H (tr.time k) → 3 * (H (tr.time k))ᶜ.ncard ≤ sp.n - 1 →
        tr.AcceptAt y k B →
        ∀ Fs ∈ (tr.post k).fg.tree, Fs.root = ((tr.post k).fg.σ B.root).F →
          (tr.post k).fg.Anc Fs (tr.post k).fg.F

section Top

variable {sp : ACParams}
  (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))

/-- `P` is the honest proposal of slot `p`, by a proposer honest through `t_p + hold`. -/
def HonestProposalRun (proposer : Nat → Fin sp.n)
    (p : Nat) (P : AC.Blk sp.n (List (FG.Att sp.n))) : Prop :=
  proposer p ∈ H (sp.ts p + hold sp) ∧ AC.HonestProposal tr.projAC (proposer p) p P

end Top

end Consensus.Goldilocks.Healing.Growing

end
