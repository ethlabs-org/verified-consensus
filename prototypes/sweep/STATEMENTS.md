# Premise sweep: old and new statements

**For read-back.** The ePBS proofs must hold for any FG quorum rule, so these internal statements lose the number of
faulty validators. No trusted file changes: `DrainedAt`, `ResetPremisesUpTo`, `IsReset`, `resetHeight`, `DrainWindow` and
`FGDrained` stay word for word.

`Sweep.lean` beside this file has the full new text and compiles. It also proves **each old statement from the new one** under the
stock rule, without `sorry`. So nothing gets weaker there, if the four facts of `StockFacts` hold. The next lane proves
those facts:

- a healthy run has `QuorumFacts` through the horizon;
- on a sleepy run, and on an outage run, the faulty validators are never a quorum for a block when an honest node first
  accepts it (`FaultyFail`);
- if fewer than `2q − n` validators are faulty at an event, the certificates held by then agree (`CertsAgree`).

Three questions for the reader:

1. Are the four facts true for the stock rule, `q = ⌈2n/3⌉`, in each regime? The proof of "not weaker" rests on them.
2. Is each new premise what the text says, and does it count validators nowhere?
3. Does a conclusion lose anything other than what is marked below?

## Where the new text goes

**The old statements stay in `Milestones/Statements`, word for word, and are proved from the new ones** as in `Sweep.lean`,
with the class for the stock rule in place of `StockFacts`.

The new statements go to one new file, `Lemmas/Unrestricted/Healing.lean`, under names of their own. They cannot be
milestone statements: `QuorumFacts` is about `runTrace`, which is defined under `Lemmas`, and that layer may not import
it. No trusted or certified statement uses the old or the new ones. In the diffs below, a new statement has the name of
the old one so that the text is easy to compare.

## New definitions

```lean
def HealthyFor (r : (epbsSystem ep V).Run) (g : Time) : Prop :=
  let S := epbsSystem ep V
  let K := epbsContract ep
  let X := (epbsProgress ep V).toExternal
  (S.log r).PSync (S.pt r) g ∧
    ((∀ hn, QuorumFacts (runTrace r.2 hn) (honestAt r.2) r.2.horizon) ∧
      ∀ v t, max g 0 ≤ t → t ≤ r.2.horizon → r.2.point.HonestAt v t → r.1.awake v t = true) ∧
    r.1.ΔFG ≤ (K.params.fgDelay : Time) * r.1.ΔAC ∧
    (S.pt r).CommitteeHealthyOn (X.selected (S.pt r).env (X.ext r)) K.params.βK (max g 0)
      r.2.horizon
```

```lean
def FaultyShort (r : (epbsSystem ep V).Run) : Prop :=
  ∀ hn, FaultyFail (runTrace r.2 hn) (honestAt r.2) r.2.horizon
```

`HealthyFor` is the trusted `System.Healthy` in the same order. Only `faultCount < β·n` is replaced, by `QuorumFacts`.
`hn` says that there is a validator; without one there is no trace.

**`HealthyFor` is the only definition of this premise.** `HealthyFacts` in `RegimeProofs` becomes
`HealthyFor ⟨E, rho⟩ g`, and `healthyFacts_iff`, which gives its five parts, keeps its statement (`OneDefinition.lean`
proves it). The other way round, `∀ hn, HealthyFacts hn r.2 g`, would ask every proof for a validator before it can read
the synchrony, and about 290 declarations open this premise by position.

## `Milestones/Statements/Healing`

### `DrainedFrom` (new), against the trusted `DrainedAt`

```diff
-def DrainedAt (r : (epbsSystem ep V).Run) (g a : Time) (u : Nat) (z : Time) : Prop :=
-  ep.fgSlots ≤ ep.timeout ∧ g ≤ 4*r.1.ΔAC*u - r.1.ΔAC ∧
-  (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r ∧
-  ResetPremisesUpTo ep r g a z ∧ drainTime ep r a ≤ u ∧ z ≤ r.2.horizon
+def DrainedFrom (r : (epbsSystem ep V).Run) (g : Time) (h : Nat) (a : Time) (u : Nat) (z : Time) :
+    Prop :=
+  ep.fgSlots ≤ ep.timeout ∧ g ≤ 4*r.1.ΔAC*u - r.1.ΔAC ∧ HealthyFor r g ∧
+  ResetPremisesAt r g h a z ∧ drainTime ep r a ≤ u ∧ z ≤ r.2.horizon ∧
+  ResetBound r g h r.2.horizon
```

**The internal twin of the trusted `DrainedAt`**, which stays. Not weaker: under the stock rule `DrainedAt` gives the
twin at the trusted height (`drainedFrom_of_drainedAt`). The last conjunct holds the facts about `h` that the proofs
use; for `resetHeight` they are proved (`resetBound_resetHeight`).

### `HealthyRun`

```diff
-def HealthyRun (g : Time) := CleanRun r ∧ (∃ avail, Relayed r avail) ∧
-  (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r
+def HealthyRun (r : (epbsSystem ep V).Run) (g : Time) := CleanRun r ∧ HealthyFor r g
```

Not weaker: it is only a premise, and the old one implies the new one. `Relayed` goes because every valid run has it
(`relayed_of_valid`).

### `ResetHealBudgetSupply`

```diff
 def ResetHealBudgetSupply (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
   ∀ (r : (epbsSystem ep V).Run) g cap (X : ℕ+), (cap = .available ∨ cap = .stable) →
   3*ep.fgSlots ≤ ep.timeout → HealthyRun r g →
+  ∀ h, ResetBound r g h r.2.horizon →
   let S := epbsSystem ep V
   let K := epbsContract ep
   let heal := S.heal K cap X g r
   S.prog (epbsProgress ep V) K cap X (S.ready K g r) heal r → heal ≤ r.2.horizon →
-  ∃ a, IsReset r g a ∧ a ≤ S.ready K g r + (resetCoeff ep X : Time)*r.1.ΔAC ∧
+  ∃ a, IsResetAt r g h a ∧ a ≤ S.ready K g r + (resetCoeff ep X : Time)*r.1.ΔAC ∧
     (∃ k < r.2.events.length, resetCut r g < evtTime r k ∧ evtTime r k ≤ heal) ∧
-    (∀ u z, drainTime ep r a ≤ u → slotStart r u ≤ z → z ≤ r.2.horizon → DrainedAt ep r g a u z) ∧
+    (∀ u z, drainTime ep r a ≤ u → slotStart r u ≤ z → z ≤ r.2.horizon →
+      DrainedFrom r g h a u z) ∧
     slotStart r (drainTime ep r a) + 6*r.1.ΔAC + 1 ≤ heal ∧
     ∃ i B, HonestProposal r i B ∧ drainTime ep r a ≤ B.slot ∧
       max g 0 + 4*r.1.ΔAC ≤ slotStart r B.slot ∧ slotStart r B.slot + 6*r.1.ΔAC ≤ r.2.horizon ∧
```

**Read this one closely: its conclusion changes.** It now gives `DrainedFrom`, which no longer contains the bound on the
number of faulty validators. A user who needs that bound has it from its own `Healthy` premise. Not weaker for such a
user: `resetHealBudgetSupply_old` rebuilds the whole old conclusion that way.

The height is universal, not existential. With "some height" the old statement, which is about `resetHeight`, would not
follow.

### `ACHealing`

```diff
     lo ≤ evtTime r i → evtTime r i ≤ hi →
     let y := r.2.key B.proposer
     r.2.point.HonestAt y (evtTime r i) →
-    (r.2.point.faultyAt (evtTime r i)).card < 2*(Family.params (Reads.atCut r y i)).toParams.fg.q -
-      Fintype.card V → ∃ p e o, (eventLog r y i)[p]? = some e ∧
+    (∀ hn, CertsAgree (runTrace r.2 hn) (honestAt r.2) (evtTime r i)) →
+    ∃ p e o, (eventLog r y i)[p]? = some e ∧
       e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) ∧
       let pre := fgBeforeCall r y i p
       let post := fgBeforeCall r y i (p+1)
⋯
       ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
         Goldilocks.Anc (HonestBlocks r) R D
   reset : ResetHealBudgetSupply ep V
-  heal_after_reset : ∀ (r : (epbsSystem ep V).Run) g a u z,
-    CleanRun r → (∃ avail, Relayed r avail) → DrainedAt ep r g a u z → HealedFrom r u z
+  heal_after_reset : ∀ (r : (epbsSystem ep V).Run) g h a u z,
+    CleanRun r → DrainedFrom r g h a u z → HealedFrom r u z
```

Not weaker: premises only. In `proposal_height` the count was used only to make the certificates of one store agree, so
that is now the premise. `heal_after_reset` holds at every height.

### `HealthyReadPoint`

```diff
 structure HealthyReadPoint (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop where
-  healed : ∀ (r : (epbsSystem ep V).Run) g a i B z, CleanRun r → (∃ avail, Relayed r avail) →
-    HonestProposal r i B → DrainedAt ep r g a B.slot z → HealedFrom r B.slot z →
+  healed : ∀ (r : (epbsSystem ep V).Run) g h a i B z, CleanRun r →
+    HonestProposal r i B → DrainedFrom r g h a B.slot z → HealedFrom r B.slot z →
     max g 0 + 4*r.1.ΔAC ≤ evtTime r i → evtTime r i + 6*r.1.ΔAC ≤ z →
     (∀ y w j k, evtTime r i + 6*r.1.ΔAC < r.2.cutTime j → evtTime r i + 6*r.1.ΔAC < r.2.cutTime k →
       r.2.cutTime j ≤ z → r.2.cutTime k ≤ z → ReadyCut r y j → ReadyCut r w k →
⋯
       RunExtends r (confirmedReadAtCut r y j) (confirmedReadAtCut r y k)) ∧
     ∀ y t, evtTime r i + 6*r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
       RunExtends r ⟨B.root,.pending⟩ (confirmedRead r y t)
-  proposal : ∀ (r : (epbsSystem ep V).Run) g a i B z,
-    CleanRun r → (∃ avail, Relayed r avail) →
+  proposal : ∀ (r : (epbsSystem ep V).Run) g h a i B z, CleanRun r →
     HonestProposal r i B → ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
-    DrainedAt ep r g a B.slot z → max g 0 + 6*r.1.ΔAC ≤ evtTime r i →
+    DrainedFrom r g h a B.slot z → max g 0 + 6*r.1.ΔAC ≤ evtTime r i →
     ∀ y t, evtTime r i + 6*r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
       RunExtends r ⟨B.root,.pending⟩ (confirmedRead r y t)
   /-- In a post-heal four-anchor window, the proposal of the first slot reaches every
   ready finalized read one delay after the fourth slot or later. To exercise this
   field, use four selected ready proposers and a ready reader at that deadline. -/
   finalized : ∀ (r : (epbsSystem ep V).Run) g (X : ℕ+), 3*ep.fgSlots ≤ ep.timeout →
     HealthyRun r g →
     let S := epbsSystem ep V
```

Not weaker: premises only. `healed` and `proposal` hold at every height. The conclusion of `finalized` is unchanged.

## `Milestones/Statements/ReadPoint`

### `OutageReadPoint`

```diff
 structure OutageReadPoint (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop where
-  protection : ∀ (r : (epbsSystem ep V).Run) avail T b₀ b₁,
-    (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r → Relayed r avail →
+  protection : ∀ (r : (epbsSystem ep V).Run) T b₀ b₁,
+    CleanRun r → FaultyShort r →
     OutagePolicy r T b₀ b₁ → ACServiceBefore r b₀ → PostStopService r b₁ →
     ∀ x, ReadyRead ep r x T → ∀ t, b₁ + 9*r.1.ΔAC ≤ t →
     ∀ y, ReadyRead ep r y t → RunExtends r (confirmedRead r x T) (confirmedRead r y t)
```

Not weaker: `Relayed` goes, and the added `FaultyShort` follows from the outage regime under the stock rule. **It must be
added.** For an arbitrary rule the regime does not stop the faulty validators from being a quorum, and then the
statement cannot be proved.

## `Milestones/Statements/Service`

### `AdmissionService`

```diff
 def AdmissionService : Prop := ∀ (r : (epbsSystem ep V).Run) gst s,
   let S := epbsSystem ep V
   let t : Time := 4 * r.1.ΔAC * (s + 1 : Nat)
-  S.Valid r → ¬ S.Excuse r → S.Healthy (epbsProgress ep V).toExternal (epbsContract ep) gst r →
+  S.Valid r → ¬ S.Excuse r → HealthyFor r gst →
   gst ≤ 4 * r.1.ΔAC * s → ∀ i B, Proposed ep r i B → B.slot = s + 1 →
   let p := r.2.key B.proposer
   ReadyRead ep r p t → ∀ q ∈ Reads.talliesAt r p i, q.kind = .proposer → q.time = t →
     AdmissionSync ep r s State.heads q.heads
```

Not weaker: a premise only.

### `RegimeService`

```diff
 structure RegimeService (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop where
   healthy : ∀ (r : (epbsSystem ep V).Run) g, (epbsSystem ep V).Valid r →
-    ¬ (epbsSystem ep V).Excuse r → (∃ avail, Relayed r avail) →
-    (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r →
-    NetService r g r.2.horizon
+    ¬ (epbsSystem ep V).Excuse r → HealthyFor r g → NetService r g r.2.horizon
   sleepy : ∀ (r : (epbsSystem ep V).Run), (epbsSystem ep V).Valid r →
-    ¬ (epbsSystem ep V).Excuse r → (∃ avail, Relayed r avail) →
+    ¬ (epbsSystem ep V).Excuse r →
     (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r →
     ACServiceBefore r r.2.horizon
   outage : ∀ (r : (epbsSystem ep V).Run) T b₀ b₁, (epbsSystem ep V).Valid r →
-    ¬ (epbsSystem ep V).Excuse r → (∃ avail, Relayed r avail) →
+    ¬ (epbsSystem ep V).Excuse r →
     (epbsSystem ep V).Outage (epbsProgress ep V).toExternal (epbsContract ep) T b₀ b₁ r →
     ACServiceBefore r b₀ ∧ PostStopService r b₁
   admission : AdmissionService (V := V) ep
```

Not weaker: premises only. `sleepy` and `outage` need no fact about the rule, because they are about delivery.

## `Milestones/Statements/Sleepy`

### `SleepyRun`

```diff
-def SleepyRun := CleanRun r ∧ (∃ avail, Relayed r avail) ∧
+def SleepyRun (r : (epbsSystem ep V).Run) := CleanRun r ∧ FaultyShort r ∧
   (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r
```

Not weaker: it is only a premise. `FaultyShort` is added for the same reason as in `OutageReadPoint`, and follows from
the sleepy regime under the stock rule. `SleepyLayer1` has a new form with the same text, because it is stated with
`SleepyRun`.
