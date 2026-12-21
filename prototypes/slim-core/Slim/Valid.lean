module
public import Slim.Run

@[expose] public section

/-! # Valid runs, and what the network owes

A valid run has a sensible schedule (`Scheduled`), no forged signature, and only selected signers.
Network conditions are separate: each regime of `Correct.lean` says what the network owes. -/

namespace Slim

open Consensus.Model (Obj)

namespace Run

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
  {W : World V} (rho : Run F W)

/-- Events happen in order, within the run, at honest and awake nodes. Every honest awake node ticks
at every time, and restarts exactly when it wakes. A compromised node has no events: the adversary
speaks for it through deliveries. -/
structure Scheduled : Prop where
  horizon_nonneg : 0 ≤ W.horizon
  sorted : rho.events.Pairwise Event.Before
  nodup : rho.events.Nodup
  inside : ∀ e ∈ rho.events, 0 ≤ e.time ∧ e.time ≤ W.horizon
  honest : ∀ e ∈ rho.events, W.HonestAt e.node e.time
  awake : ∀ e ∈ rho.events, W.awake e.node e.time = true
  ticks : ∀ v t, 0 ≤ t → t ≤ W.horizon → W.HonestAt v t → W.awake v t = true →
    .tick v t ∈ rho.events
  restarts : ∀ v t, 0 ≤ t → t ≤ W.horizon → W.HonestAt v t →
    (.restart v t ∈ rho.events ↔ 0 < t ∧ W.Wakes v t)

/-- Whoever is honest when an object with its signature is delivered sent that object earlier. A
compromised key can sign anything, including objects that claim an earlier slot. -/
def Unforgeable : Prop :=
  ∀ i w o t, rho.events[i]? = some (.deliver w o t) → ∀ o', o.Contains o' →
    ∀ u, o'.signer?.map rho.key = some u → W.HonestAt u t →
      ∃ j e, j < i ∧ rho.events[j]? = some e ∧ e.node = u ∧ o' ∈ rho.sentAt j

/-- Every signed object that is delivered is signed by a key selected for its role, faulty signers
included, unless the protocol checks that message itself. -/
def Credentials : Prop :=
  ∀ w o t, .deliver w o t ∈ rho.events → ∀ o', o.Contains o' →
    (∀ b, o'.msg = .data b → (F W.pub).checks b = false) →
      ∀ k r, o'.auth = .signed k r → k ∈ rho.sel r

/-- The run selects an allowed set of keys for every role. -/
def Selected : Prop := ∀ r, ((F W.pub).selSpec r).Admits (rho.sel r)

/-- **A valid run.** -/
structure Valid : Prop extends rho.Scheduled where
  unforgeable : rho.Unforgeable
  credentials : rho.Credentials
  selected : rho.Selected

/-- What can be wrong with a run that keeps the schedule. -/
def BindingFailure : Prop := ¬ rho.Unforgeable ∨ ¬ rho.Credentials ∨ ¬ rho.Selected

/-! ## The network -/

/-- Node `w` sent or received `o` by `d`, and has not restarted since. -/
def Holds (w : V) (o : rho.Object) (d : Time) : Prop :=
  ∃ t, t ≤ d ∧ (rho.Sent w o t ∨ rho.Received w o t) ∧ ∀ u, t < u → u ≤ d → ¬ W.Wakes w u

/-- What a node must have at `max a g + D - 1`, just before `D` has passed since both `a` and the
recovery time `g`: `have' w d` for every node `w` that is honest at that time `d` and awake from `a`
to `d`. Later starts `a ≥ t` cover nodes that wake later. Deadlines after `cut` are not owed. -/
def Owed (have' : V → Time → Prop) (D g cut t : Time) : Prop :=
  ∀ w a, t ≤ a → let d := max a g + D - 1
    d ≤ cut → d ≤ W.horizon → W.HonestAt w d → W.AwakeOn w a d → have' w d

/-- The messages of class `C` that honest nodes send arrive within `D`, counted from `g` if they
are sent earlier. They stay owed if the sender is compromised later. -/
def Arrives (C : rho.Object → Prop) (D g cut : Time) : Prop :=
  ∀ v o t, rho.Sent v o t → W.HonestAt v t → C o → Owed (W := W) (rho.Holds · o ·) D g cut t

/-- **Synchrony after `g`**, for deadlines up to `cut`: ordinary messages, and transactions submitted
to honest awake nodes, arrive within `Δ`. -/
def SyncAfter (g cut : Time) : Prop :=
  rho.Arrives (fun o => ¬ (F W.pub).slow o) W.Δ g cut ∧
  ∀ u x t, 0 ≤ t → W.HonestAt u t → W.awake u t = true → x ∈ W.submit u t →
    Owed (W := W) (fun w d => ∃ s, 0 ≤ s ∧ s ≤ d ∧ x ∈ rho.inbox w s) W.Δ g cut t

end Run

end Slim

end
