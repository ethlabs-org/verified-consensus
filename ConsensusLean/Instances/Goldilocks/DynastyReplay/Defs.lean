module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Client
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Runs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # The registry replay of dynasties: definitions

No statement reads this folder. Its finality proofs are about a replay of a chain that keeps the
installed tables as snapshots, with their numbers and capture blocks, next to the FG state.
`Lemmas/DynastyRule/Today` shows that the replay and the mechanism `DynastyRule.dynasty` agree on
every chain. Only that file and its users import the folder, for three facts: certificates agree,
chains with one entry block use one rule, and conflicting finalized chains share a table. The folder
goes when these are proved on the rule itself. -/

namespace Consensus

/-- A fork-local capture identity, not merely a vector of stake. -/
structure Snapshot (V : Type) where
  index : Nat
  captureRoot : Nat
  weights : Weight V

namespace Valset

/-- Committed log entries: request transactions with their inclusion epoch, and the
mechanism's handoff markers. `members` reads only the requests. -/
inductive Entry where
  | request (tx : Tx) (epoch : Nat)
  | handoff (epoch finalizedEpoch : Nat)
  deriving DecidableEq

abbrev CommittedLog := List Entry

def requestTx : Entry → Option Tx
  | .request x _ => some x
  | .handoff _ _ => none

/-- One entry: markers and non-requests change nothing. -/
def memberStep {n : Nat} (s : MemberState n) : Entry → MemberState n
  | .request x _ => match Request.decode n x with
    | some q => applyRequest s q
    | none => s
  | .handoff _ _ => s

/-- Canonical membership of the occurrences of `L` indexed by `A`, in log order. -/
def membersOn {n : Nat} (L : CommittedLog) (A : Finset Nat) : Weight (Fin n) :=
  (L.zipIdx.foldl (fun s (e, i) => if i ∈ A then memberStep s e else s)
    (genesis n, [])).1

end Valset
end Consensus

namespace Consensus.Goldilocks.Dynasty

/-- Full outer block data supplied to deterministic registry replay. Payloads are encoded
as natural numbers; the node uses its canonical AC encoding. -/
structure FGBlock (n : Nat) extends FG.FGBlock n where
  parent : Nat
  acPayload : Nat := 0

/-- Deterministic application operations. Capture reads the popped, post-update state;
activation receives the frozen weights installed in this handoff. -/
structure Registry (n : Nat) where
  App : Type
  seed : App
  update : App → FGBlock n → FG.ChainState n → App
  pop : App → App
  capture : App → Weight (Fin n)
  activate : App → Weight (Fin n) → App

/-- Canonical-membership application state: the committed log, the indexed occurrences
applied by the latest capture, and the pending epochs. The epochs are filled from the actual
block and finalized root, and consumed only when that block triggers a handoff. -/
structure CanonApp where
  log : Valset.CommittedLog
  applied : Finset Nat
  epoch : Nat
  finalizedEpoch : Nat
  slots : Nat → Nat

/-- The one dynasty registry. Blocks append their decoded requests to the committed log;
a handoff appends its marker and captures canonical membership of the whole log so far
(all-at-once). Activation installs the frozen vector and changes no state. -/
noncomputable def canonicalRegistry (n : Nat) (epochOf : Nat → Nat) : Registry n where
  App := CanonApp
  seed := ⟨[], ∅, 0, 0, fun _ => 0⟩
  update a B s :=
    let entries := (Blocks.decodeTxs B.input).map
      (fun x => Valset.Entry.request x (epochOf B.slot))
    let slots := Function.update a.slots B.root B.slot
    ⟨a.log ++ entries, a.applied, epochOf B.slot, epochOf (slots s.F), slots⟩
  pop a :=
    { a with
      log := a.log ++ [.handoff a.epoch a.finalizedEpoch]
      applied := Finset.range (a.log.length + 1) }
  capture a := Valset.membersOn a.log a.applied
  activate a _ := a

/-- Fork-local configuration. Snapshot identities include capture roots as well as indices;
equal weight vectors alone do not authenticate a handoff. -/
structure Cfg (n : Nat) (App : Type) where
  dynasty : Nat
  startSlot : Nat
  previous : Snapshot (Fin n)
  current : Snapshot (Fin n)
  next : Snapshot (Fin n)
  app : App

/-- FG parameters with an explicit deterministic registry; stock parameters are unchanged. -/
structure FGParams extends FG.FGParams where
  registry : Registry n

/-- Extended replay state and the authenticated root-to-slot table used by the trigger. -/
structure ChainState (n : Nat) (App : Type) extends FG.ChainState n where
  cfg : Cfg n App
  slots : Nat → Nat

/-- Positive-total, undiscounted two-thirds quorum. -/
def quorum {V : Type} [Fintype V] (p : Snapshot V) (A : Finset V) : Prop :=
  0 < total p.weights ∧ 2 * total p.weights ≤ 3 * mass p.weights A

/-- Every certificate is checked against both pre-step installed snapshots, never `next`. -/
def dualQuorum {n : Nat} {App : Type} (c : Cfg n App) (A : Finset (Fin n)) : Prop :=
  quorum c.previous A ∧ quorum c.current A

instance {n : Nat} {App : Type} (c : Cfg n App) (A : Finset (Fin n)) :
    Decidable (dualQuorum c A) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∧ (_ ∧ _)))

/-- `FG.QuorumStep.bestFinal` with the test `Q := dualQuorum c`: fold `pending`, test `fin p.1`,
retain the highest height and keep the first tie. -/
def bestFinal {n : Nat} {App : Type} (c : Cfg n App)
    (s : FG.ChainState n) : Option (Nat × Nat) :=
  s.pending.foldl (fun acc p =>
    if dualQuorum c (s.fin p.1) then
      match acc with
      | none => some p
      | some r => if r.1 < p.1 then some p else some r
    else acc) none

/-- `FG.QuorumStep.finalizePrune` with the test `Q := dualQuorum c`: `bestFinal` selects `F` and
`hF`, then the filter drops pairs at or below `hF`. -/
def finalizedCountingState {n : Nat} {App : Type} (c : Cfg n App)
    (s : FG.ChainState n) : FG.ChainState n :=
  let t := match bestFinal c s with
    | some p => { s with F := p.2, hF := p.1 }
    | none => s
  { t with pending := t.pending.filter (fun p => t.hF < p.1) }

/-- `FG.QuorumStep.justifies` with the test `Q := dualQuorum c`: a target quorum and the loose-BJ
disjunction. -/
def JustificationGuard {n : Nat} {App : Type} (c : Cfg n App)
    (s : FG.ChainState n) : Prop :=
  dualQuorum c s.target ∧ (¬ s.previousHeightJustified ∨ s.hF = s.hj)

instance {n : Nat} {App : Type} (c : Cfg n App) (s : FG.ChainState n) :
    Decidable (JustificationGuard c s) := inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

/-- `FG.QuorumStep.heightEvents` with the test `Q := dualQuorum c`, line for line: finalize/prune,
test the justification guard, append the pending pair and retain `KW`, reset `fin`, then
advance; otherwise test progress and the same timeout, then advance or retain. -/
def heightEvents {n : Nat} {App : Type} (gp : FG.FGParams)
    (c : Cfg n App) (s : FG.ChainState n) : FG.ChainState n :=
  let t := finalizedCountingState c s
  if JustificationGuard c t then
    let ps := t.pending ++ [(t.h, t.Th)]
    FG.ChainState.advance
      { t with J := t.Th, hj := t.h, pending := ps.drop (ps.length - FG.FGParams.KW),
                fin := Function.update t.fin t.h ∅ }
  else if dualQuorum c t.prog ∧ t.ThSlot + gp.δt ≤ t.s then FG.ChainState.advance t
  else t

/-- Update → pop → capture → activate, at most once per block. The trigger reads the
finalized block's slot. After the registry update, rotation happens only if this block
advances the chain's height, the finalized height is positive, and the finalized block's
slot is at or after this dynasty's start slot; otherwise only the registry update is kept.
In the last dynasty of an AC cycle rotation does not wait for the next AC snapshot's seed
to be ready (the extra wait before rollover in EIP-8453), as in the dynasty reference
model. This gives a coarser trigger, not a weaker check: there is no AC snapshot cycle or
seed-readiness gate in this model. The safety statements and the adoption and handoff
deadlines concern this ungated protocol. A gate would only delay rotation, so safety is
not expected to change, but the timing bounds do not carry over to a gated variant as is;
a gated variant is a separate policy profile and any transfer to it a separate claim. -/
def rotate {n : Nat} (R : Registry n) (old : ChainState n R.App)
    (s : FG.ChainState n) (B : FGBlock n) (slots : Nat → Nat) : Cfg n R.App :=
  let a := R.update old.cfg.app B s
  if old.h < s.h ∧ 0 < s.hF ∧ old.cfg.startSlot ≤ slots s.F then
    let popped := R.pop a
    { dynasty := old.cfg.dynasty + 1, startSlot := B.slot,
      previous := old.cfg.current, current := old.cfg.next,
      next := ⟨old.cfg.dynasty + 2, B.root, R.capture popped⟩,
      app := R.activate popped old.cfg.next.weights }
  else { old.cfg with app := a }

/-- Bits immediately before finalize-and-prune, counting this block's attestations. -/
def countingState {n : Nat} {App : Type} (s : ChainState n App) (B : FGBlock n) :
    FG.ChainState n :=
  { B.atts.foldl FG.ChainState.processAtt { s.toChainState with s := B.slot }
    with L := B.root, chain := s.chain ++ [B.toFGBlock] }

/-- Stock admission and height events, followed by deterministic registry rotation.
Parent linkage is checked by the store and by `ParentLinked`, not changed in the stock core. -/
def stateTransition (gp : FGParams) (s : ChainState gp.n gp.registry.App) (B : FGBlock gp.n) :
    Option (ChainState gp.n gp.registry.App) :=
  if s.s < B.slot ∧ ∀ a ∈ B.atts, a.WellFormed ∧ s.toChainState.validAtt a then
    let next := heightEvents gp.toFGParams s.cfg (countingState s B)
    let slots := Function.update s.slots B.root B.slot
    some { next with cfg := rotate gp.registry s next B slots, slots := slots }
  else none

/-- Authentic seed configuration. The pre-captured next snapshot has index one at genesis. -/
def initial (gp : FGParams) : ChainState gp.n gp.registry.App :=
  let p : Snapshot (Fin gp.n) := ⟨0, gp.genesis, gp.registry.capture gp.registry.seed⟩
  { FG.ChainState.init gp.toFGParams with
    cfg := ⟨0, 0, p, p, ⟨1, gp.genesis, p.weights⟩, gp.registry.seed⟩,
    slots := fun _ => 0 }

/-- Replay omits genesis from the list; its state is the fold's initial value. -/
def replay (gp : FGParams) (blocks : List (FGBlock gp.n)) :
    Option (ChainState gp.n gp.registry.App) :=
  blocks.foldl (fun acc b => acc.bind (fun s => stateTransition gp s b)) (some (initial gp))

/-- Full outer parent linkage, beginning at genesis. -/
def ParentLinked {n : Nat} : Nat → List (FGBlock n) → Prop
  | _, [] => True
  | root, b :: bs => b.parent = root ∧ ParentLinked b.root bs

/-- Root authentication within and across chains, including input and encoded AC payload. -/
def OuterAuthenticated (gp : FGParams) (c d : List (FGBlock gp.n)) : Prop :=
  ParentLinked gp.genesis c ∧ ParentLinked gp.genesis d ∧
    (∀ a ∈ c ++ d, a.root ≠ gp.genesis) ∧
    ∀ a ∈ c ++ d, ∀ b ∈ c ++ d, a.root = b.root → a = b

/-- Opposite finalized roots occur only on their own outer histories. -/
def Conflict {n : Nat} (c d : List (FGBlock n)) (x y : Nat) : Prop :=
  (∃ a ∈ c, a.root = x) ∧ (∃ b ∈ d, b.root = y) ∧
    (∀ b ∈ d, b.root ≠ x) ∧ (∀ a ∈ c, a.root ≠ y)

/-- Snapshots actually used by a pre-step certificate. -/
def Uses {n : Nat} {App : Type} (c : Cfg n App) (p : Snapshot (Fin n)) : Prop :=
  p = c.previous ∨ p = c.current

/-- Capture reconstructed from the seed or a replayed handoff, after pop and before activation. -/
def Captured (gp : FGParams) (chain : List (FGBlock gp.n))
    (p : Snapshot (Fin gp.n)) : Prop :=
  (p = (initial gp).cfg.previous ∨ p = (initial gp).cfg.next) ∨
    ∃ pre B suf s t, chain = pre ++ B :: suf ∧ replay gp pre = some s ∧
      stateTransition gp s B = some t ∧ s.cfg.dynasty < t.cfg.dynasty ∧ p = t.cfg.next

/-- The exact counting candidate, including its last block. Its pre-state may be shared
with another chain even when the candidate itself is not. Counted certificates use the
same post-finalize state and full justification guard as `heightEvents`; a target quorum
barred by loose BJ is not a justification. -/
def CountedAt (gp : FGParams) (chain : List (FGBlock gp.n)) (j : Nat)
    (c : Cfg gp.n gp.registry.App) (votes : Finset (Fin gp.n))
    (candidate : List (FGBlock gp.n)) : Prop :=
  ∃ pre B suf s t, chain = pre ++ B :: suf ∧ candidate = pre ++ [B] ∧
    replay gp pre = some s ∧
    stateTransition gp s B = some t ∧ c = s.cfg ∧ dualQuorum c votes ∧
    ((∃ p, bestFinal c (countingState s B) = some p ∧ p.1 = j ∧
        votes = (countingState s B).fin j) ∨
      (j = s.h ∧ s.h < t.h ∧
        (let post := finalizedCountingState c (countingState s B)
         (JustificationGuard c post ∧ votes = post.target) ∨
          (¬ JustificationGuard c post ∧
            post.ThSlot + gp.δt ≤ post.s ∧ votes = post.prog))))

/-- Indexed evidence in the actual stock slashing rule. The stage-0 strong E1 timeout
disjunct is deliberately absent. The port must establish stock weakened e1 at the minimal
conflicting height; a case requiring only the timeout disjunct is a counterexample to report,
not permission to change slashing or the validator record. -/
def EvidenceAt {n : Nat} (c d : List (FGBlock n)) (j : Nat) (v : Fin n) : Prop :=
  ∃ a ∈ c.flatMap (fun b => b.atts), ∃ b ∈ d.flatMap (fun b => b.atts),
    a.val = v ∧ b.val = v ∧ FG.slashable a b ∧
      ((FG.e1 a b ∧ b.h = j) ∨ (FG.e1 b a ∧ a.h = j) ∨ (FG.e2 a b ∧ a.h = j))

/-! ### The replay as a quorum rule

To know the tables for a block, read its parent's chain (roots, slots, attestations, inputs); the
transaction ledger alone does not determine them. -/

/-- A block as the registry reads it; the parent link and the AC payload are not read. -/
def liftBlock {n : Nat} (B : FG.FGBlock n) : FGBlock n :=
  { toFGBlock := B, parent := 0 }

/-- The configuration that a chain installs for its next block. -/
noncomputable def installedCfg (gp : FG.FGParams) (epochOf : Nat → Nat)
    (c : List (FG.FGBlock gp.n)) : Option (Cfg gp.n CanonApp) :=
  (replay { gp with registry := canonicalRegistry gp.n epochOf } (c.map liftBlock)).map (·.cfg)

theorem quorum_mono {n : Nat} {p : Snapshot (Fin n)} {S T : Finset (Fin n)} (h : S ⊆ T)
    (hS : quorum p S) : quorum p T :=
  ⟨hS.1, hS.2.trans (Nat.mul_le_mul_left 3
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _))⟩

/-- The dynasty's quorum rule: two thirds of both tables that the parent's chain `c` installs.
A refused chain has no quorum. -/
noncomputable def dynastyQuorum (gp : FG.FGParams) (epochOf : Nat → Nat) :
    FG.QuorumRule gp.n where
  pass c A := match installedCfg gp epochOf c with
    | some T => decide (dualQuorum T A)
    | none => false
  mono {c S T} h hS := by
    cases hT : installedCfg gp epochOf c with
    | none => simp [hT] at hS
    | some U =>
      simp only [hT, decide_eq_true_eq] at hS ⊢
      exact ⟨quorum_mono h hS.1, quorum_mono h hS.2⟩
  meet {c S T} hS hT := by
    cases hU : installedCfg gp epochOf c with
    | none => simp [hU] at hS
    | some U =>
      simp only [hU, decide_eq_true_eq] at hS hT
      by_contra h
      have h1 := hS.1
      have h2 := hT.1
      have hi : mass U.previous.weights (S ∩ T) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp h]; rfl
      have hu : mass U.previous.weights (S ∪ T) + mass U.previous.weights (S ∩ T) =
          mass U.previous.weights S + mass U.previous.weights T := Finset.sum_union_inter
      have hle : mass U.previous.weights (S ∪ T) ≤ total U.previous.weights :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      have := h1.1; have := h1.2; have := h2.2
      omega

end Consensus.Goldilocks.Dynasty
end
