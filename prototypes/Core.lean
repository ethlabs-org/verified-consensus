/-!
# Prototype 1: the protocol-blind core and the simulation bridge

The core has no slot, block, committee, available chain or finality gadget. It has machines, runs,
what a run shows, and claims. A protocol's plain specification can be replaced by a more general
machine when each step of one simulates a step of the other: every claim then carries over.
-/
namespace Proto

/-- What reaches one node. -/
inductive Input (Msg : Type) where
  | tick (t : Nat)
  | recv (t : Nat) (m : Msg)

/-- A node program. `Read` is what a client can ask the node for. -/
structure Machine (V Msg Read : Type) where
  State : Type
  init : V → State
  step : V → State → Input Msg → State × List Msg
  read : State → Read

/-- One line of what a run shows: who, on which input, sent what, and what its reads became. -/
structure Row (V Msg Read : Type) where
  who : V
  input : Input Msg
  sent : List Msg
  read : Read

variable {V Msg Read : Type} [DecidableEq V]

namespace Machine

/-- The states after one event. -/
def update {S : Type} (σ : V → S) (v : V) (s : S) : V → S := fun w => if w = v then s else σ w

/-- What a schedule of events shows, from the given states. -/
def rows (M : Machine V Msg Read) : (V → M.State) → List (V × Input Msg) → List (Row V Msg Read)
  | _, [] => []
  | σ, (v, i) :: rest =>
      let r := M.step v (σ v) i
      ⟨v, i, r.2, M.read r.1⟩ :: M.rows (update σ v r.1) rest

def trace (M : Machine V Msg Read) (sched : List (V × Input Msg)) : List (Row V Msg Read) :=
  M.rows M.init sched

end Machine

/-- The execution model: which observable traces the network and the adversary can produce, and
which of them show an accident (a hash collision) that excuses a claim. It is fixed before the
protocol and reads no node state. -/
structure World (V Msg Read : Type) where
  Legal : List (Row V Msg Read) → Prop
  Excuse : List (Row V Msg Read) → Prop

/-- One guarantee with the condition it needs. `active` says the guarantee is exercised. -/
structure Claim (V Msg Read : Type) where
  assume : List (Row V Msg Read) → Prop
  guarantee : List (Row V Msg Read) → Prop
  active : List (Row V Msg Read) → Prop

/-- The claim holds on every legal run, and some clean legal run meets its assumption and
exercises it. The second half makes vacuous claims fail. -/
structure Claim.Holds (c : Claim V Msg Read) (W : World V Msg Read) (M : Machine V Msg Read) :
    Prop where
  sound : ∀ s, W.Legal (M.trace s) → c.assume (M.trace s) →
    c.guarantee (M.trace s) ∨ W.Excuse (M.trace s)
  exercised : ∃ s, W.Legal (M.trace s) ∧ ¬ W.Excuse (M.trace s) ∧ c.assume (M.trace s) ∧
    c.active (M.trace s)

/-- A profile is an indexed table of claims: "ebb and flow" is one, "single-slot finality"
another. The core does not choose. -/
def Satisfies {ι : Type} (P : ι → Claim V Msg Read) (W : World V Msg Read)
    (M : Machine V Msg Read) : Prop := ∀ i, (P i).Holds W M

/-- `M` is simulated by `N`: related states send the same messages and answer reads alike. -/
structure Sim (M N : Machine V Msg Read) where
  R : V → M.State → N.State → Prop
  init : ∀ v, R v (M.init v) (N.init v)
  step : ∀ v s t i, R v s t → R v (M.step v s i).1 (N.step v t i).1
  sent : ∀ v s t i, R v s t → (M.step v s i).2 = (N.step v t i).2
  read : ∀ v s t, R v s t → M.read s = N.read t

theorem Sim.rows_eq {M N : Machine V Msg Read} (h : Sim M N) (sched : List (V × Input Msg)) :
    ∀ (σ : V → M.State) (τ : V → N.State), (∀ v, h.R v (σ v) (τ v)) →
      M.rows σ sched = N.rows τ sched := by
  induction sched with
  | nil => intros; rfl
  | cons e rest ih =>
      obtain ⟨v, i⟩ := e
      intro σ τ hR
      have hs := h.step v _ _ i (hR v)
      simp only [Machine.rows, h.sent v _ _ i (hR v), h.read v _ _ hs, List.cons.injEq, true_and]
      apply ih
      intro w
      by_cases hw : w = v
      · subst hw; simpa [Machine.update] using hs
      · simpa [Machine.update, hw] using hR w

theorem Sim.trace_eq {M N : Machine V Msg Read} (h : Sim M N) (sched : List (V × Input Msg)) :
    M.trace sched = N.trace sched := h.rows_eq sched _ _ h.init

/-- **The bridge.** Whatever profile the general machine satisfies, the plain one satisfies. -/
theorem Sim.satisfies {ι : Type} {P : ι → Claim V Msg Read} {W : World V Msg Read}
    {M N : Machine V Msg Read} (h : Sim M N) (hN : Satisfies P W N) : Satisfies P W M := by
  intro i
  constructor
  · intro s; rw [h.trace_eq s]; exact (hN i).sound s
  · obtain ⟨s, hs⟩ := (hN i).exercised
    exact ⟨s, by rw [h.trace_eq s]; exact hs⟩

end Proto
