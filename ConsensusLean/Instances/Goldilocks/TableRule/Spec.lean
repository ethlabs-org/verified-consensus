module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
public import ConsensusLean.Spec.Blocks.Payload
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # Finality while the validator set changes

Validators deposit and exit by requests in blocks. A chain fixes *what* the changes are: its
requests, in order. A `Mechanism` decides only *how* they take effect: how many of them each table
of weights applies when the next block is tested. A block's signers are a finality quorum if they
hold two thirds of the weight in every table. Nothing else in Goldilocks changes. -/

namespace Consensus

/-- Frozen, undiscounted stake, including inactivity scores fixed at capture. -/
abbrev Weight (V : Type) := V → Nat

/-- Stake in a finite set of validators. -/
def mass {V : Type} (w : Weight V) (A : Finset V) : Nat := ∑ v ∈ A, w v

/-- Total captured stake. -/
def total {V : Type} [Fintype V] (w : Weight V) : Nat := mass w Finset.univ

namespace Valset
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The two request kinds. A deposit carries its amount; an exit carries none. -/
inductive RequestKind where
  | deposit (amount : Nat)
  | exit
  deriving DecidableEq

/-- A decoded request: the owner's key slot, its kind and the owner's nonce. -/
structure Request (n : Nat) where
  owner : Fin n
  kind : RequestKind
  nonce : Nat
  deriving DecidableEq

/-- The problem-fixed transaction format. `x` unpairs to `(o, rest)`: `o = 0` is ownerless,
otherwise the owner is slot `o - 1`, which must exist. `rest` unpairs to `(k, nonce)`: `k = 0`
is an exit and `k = a + 1` a deposit of amount `a`. Ownerless and malformed transactions are
not requests.

Requests are not authenticated: Tx is opaque and there is no signature check. Under the
canonical rule every well-formatted fresh request applies, including an unfunded deposit or
a forged exit, and every guarantee holds whatever a request's authorship. -/
def Request.decode (n : Nat) (x : Tx) : Option (Request n) :=
  let (o, rest) := Nat.unpair x
  let (k, nonce) := Nat.unpair rest
  if h : 0 < o ∧ o - 1 < n then
    some ⟨⟨o - 1, h.2⟩, if k = 0 then .exit else .deposit (k - 1), nonce⟩
  else none

/-- Genesis membership: one unit per key slot. A setup-dependent seed would change only
this definition. -/
def genesis (n : Nat) : Weight (Fin n) := fun _ => 1

/-- Canonical membership state: the weights and the replay keys already used. -/
abbrev MemberState (n : Nat) := Weight (Fin n) × List (Fin n × Nat)

/-- One request. A replayed `(owner, nonce)` is ignored; a deposit adds its amount to the
owner, and an exit zeroes the owner and always applies. -/
def applyRequest {n : Nat} (s : MemberState n) (q : Request n) : MemberState n :=
  if (q.owner, q.nonce) ∈ s.2 then s else
    (Function.update s.1 q.owner (match q.kind with
      | .deposit a => s.1 q.owner + a
      | .exit => 0), s.2 ++ [(q.owner, q.nonce)])

/-- Protocol key slots, fixed before a run chooses its key-to-person map. -/
abbrev Slot (V : Type) [Fintype V] := Fin (Fintype.card V)

/-- Read a slot vector over persons through the run's fixed key map. -/
def pull (e : Slot V ≃ V) (w : Weight (Slot V)) : Weight V :=
  fun v => w (e.symm v)

/-- The weights after applying the requests `H` in order to genesis. -/
def weightsOf (n : Nat) (H : List Tx) : Weight (Fin n) :=
  (H.foldl (fun s x => match Request.decode n x with
    | some q => applyRequest s q
    | none => s) (genesis n, [])).1

end Valset
end Consensus

namespace Consensus.Goldilocks.TableRule
open FG

variable {n : Nat}

/-- The transactions in the inputs of a chain's blocks. In ePBS, transactions carried only by a
payload are not among them and do not change the validator set. -/
def txs (c : List (FGBlock n)) : List Tx := c.flatMap fun B => Blocks.decodeTxs B.input

/-- The validator-set requests of a chain, in chain order. -/
def requests (c : List (FGBlock n)) : List Tx :=
  (txs c).filter fun x => (Valset.Request.decode n x).isSome

/-- Two thirds of the weight in every table, a table being the requests that it applies. Nobody
passes without a table, or in a table without weight. -/
def Passes (Ts : List (List Tx)) (A : Finset (Fin n)) : Prop :=
  Ts ≠ [] ∧ ∀ H ∈ Ts, 0 < total (Valset.weightsOf n H) ∧
    2 * total (Valset.weightsOf n H) ≤ 3 * mass (Valset.weightsOf n H) A

instance (Ts : List (List Tx)) (A : Finset (Fin n)) : Decidable (Passes Ts A) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem passes_mono {Ts : List (List Tx)} {A B : Finset (Fin n)} (h : A ⊆ B)
    (hA : Passes Ts A) : Passes Ts B :=
  ⟨hA.1, fun H hH => ⟨(hA.2 H hH).1, (hA.2 H hH).2.trans (Nat.mul_le_mul_left 3
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _))⟩⟩

theorem passes_meet {Ts : List (List Tx)} {A B : Finset (Fin n)} (hA : Passes Ts A)
    (hB : Passes Ts B) : (A ∩ B).Nonempty := by
  obtain ⟨H, hH⟩ := List.exists_mem_of_ne_nil Ts hA.1
  by_contra h
  have h0 := hA.2 H hH
  have h1 := hB.2 H hH
  have hi : mass (Valset.weightsOf n H) (A ∩ B) = 0 := by
    rw [Finset.not_nonempty_iff_eq_empty.mp h]; rfl
  have hu : mass (Valset.weightsOf n H) (A ∪ B) + mass (Valset.weightsOf n H) (A ∩ B) =
      mass (Valset.weightsOf n H) A + mass (Valset.weightsOf n H) B := Finset.sum_union_inter
  have hle : mass (Valset.weightsOf n H) (A ∪ B) ≤ total (Valset.weightsOf n H) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  omega

/-- How changes take effect: a state kept along a chain, updated from the chain states before and
after each block, and for each table that tests the next block the number of requests it applies. A
number above the count of the chain's requests means all of them, later ones too as they arrive. -/
structure Mechanism where
  State : Type
  start : State
  step : ∀ {n}, State → ChainState n → ChainState n → State
  applied : State → List Nat

namespace Mechanism
variable (M : Mechanism)

/-- The tables in the state `s` on the chain `c`: prefixes of the chain's requests. -/
def tablesAt (s : M.State) (c : List (FGBlock n)) : List (List Tx) :=
  (M.applied s).map fun k => (requests c).take k

/-- The rule of a mechanism in a fixed state. -/
def rule (s : M.State) : QuorumRule n where
  pass c A := decide (Passes (M.tablesAt s c) A)
  mono h hS := by
    simp only [decide_eq_true_eq] at hS ⊢
    exact passes_mono h hS
  meet hA hB := by
    simp only [decide_eq_true_eq] at hA hB
    exact passes_meet hA hB

/-- The chain state and the mechanism's state along a chain: each block is tested in the state
after its parent. `none`: a block is refused. -/
def run (gp : FGParams) (c : List (FGBlock gp.n)) : Option (ChainState gp.n × M.State) :=
  c.foldl (fun o B => o.bind fun s =>
    (({ gp with quorum := M.rule s.2 } : FGParams).stateTransition s.1 B).map
      fun σ' => (σ', M.step s.2 s.1 σ')) (some (ChainState.init gp, M.start))

/-- The tables that test the child of a chain: none if the chain is refused. -/
def tables (gp : FGParams) (c : List (FGBlock gp.n)) : List (List Tx) :=
  match M.run gp c with
  | some s => M.tablesAt s.2 c
  | none => []

/-- **The finality rule of a mechanism.** -/
def quorum (gp : FGParams) : QuorumRule gp.n where
  pass c A := decide (Passes (M.tables gp c) A)
  mono h hS := by
    simp only [decide_eq_true_eq] at hS ⊢
    exact passes_mono h hS
  meet hA hB := by
    simp only [decide_eq_true_eq] at hA hB
    exact passes_meet hA hB

/-- There is always a table, and a block takes nothing back: a request that every table of a chain
applies is applied by every table of its child. -/
def Forward : Prop :=
  ∀ (gp : FGParams) (c : List (FGBlock gp.n)) s, M.run gp c = some s → M.applied s.2 ≠ [] ∧
    ∀ B s', M.run gp (c ++ [B]) = some s' → ∀ k' ∈ M.applied s'.2, ∃ k ∈ M.applied s.2, k ≤ k'

end Mechanism
end Consensus.Goldilocks.TableRule
end
