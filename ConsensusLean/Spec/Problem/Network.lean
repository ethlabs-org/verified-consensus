module
public import ConsensusLean.Spec.Problem.Basic

@[expose] public section

/-! # The network (L0)

Network conditions on a run's communication log (`CommLog`, opaque messages).
The delivery rule is normal delivery:

> every message an honest node sends at `t`, unless the protocol marks it slow, is
> received, strictly before the delivery bound, by every honest node that is awake
> over the delivery interval, and is re-served, strictly before the bound, to nodes
> that wake later.

A slow message (`CommLog.slow`) is owed only where a regime says so, within a bound
that the regime names (`SlowWithin`).

Honesty is read at the time of each event (`EnvPoint.HonestAt`): the sender at
its send, a submission's recipient at the submission, a receiver at the
deadline (so throughout the interval, faults only growing). An owed send or
submission stays owed after its sender or recipient is compromised.

The delivery interval is half-open, `[t, max(t, GST) + ΔAC)`, as in the paper's
`Sync`; on integer time, "strictly before `d`" is "by `d − 1`". `Delivers`
states it for a deadline function `dl` (`msgs`, every message that is not
slow): for every start `a ≥ t`, an honest node awake throughout `[a, dl a]`
holds the message at `dl a`. With `dl a = max a GST + ΔAC − 1`: a node awake
over `[t, max(t, GST) + ΔAC − 1]` has it by `max(t, GST) + ΔAC − 1`, and a node
that wakes at `u` (and stays awake) has it by `max(u, GST) + ΔAC − 1`. So a
tick at `max(t, GST) + ΔAC`, which runs before the deliveries of its time, reads
it. At `ΔAC = 1` this is same-time delivery (a receipt at the send's time
counts, `Held`); realizability starts at `ΔAC = 2` (`Realizable`). Transactions
(`txs`) follow the rule of `dl`. Partial synchrony (`PSync g`), synchrony up to a cut
(`SyncUntil b`) and the outage network (`OutageNet b₀ b₁`) are instances; `EagerFrom g` is
the shape of the model's canonical logs. In the model, receipt is the arrival of an object that the
node accepts (`Run.accepts`; it accepts everything honest nodes send), independent of what the
recipient holds and of protocol admission: the model passes each accepted arrival to the total
`process` handler (whose own releases leave then). Its resulting state is read by the next tick,
at the latest the tick at the bound itself; buffering and retries belong to the
protocol. Sends are covered at every time, submissions from `0`. -/

namespace Consensus

namespace CommLog

variable {V M : Type} (p : EnvPoint V) (L : CommLog V M)

/-- `w` has `m` at `d`: it sent or received `m` at some `t' ≤ d`, with no wake
of `w` in `(t', d]` (a restart loses earlier receipts). Receipt *at* `d`
counts ("received by that time"). -/
def Held (w : V) (m : M) (d : Time) : Prop :=
  ∃ t', t' ≤ d ∧ (L.sent w m t' ∨ L.recv w m t') ∧ ∀ u, t' < u → u ≤ d → ¬ Wakes p.env w u

/-- `w` has transaction `x` at `d`: it is in `w`'s inbox at some `τ ∈ [0, d]`
(the inbox survives restarts). -/
def TxHeld (w : V) (x : Tx) (d : Time) : Prop :=
  ∃ τ, 0 ≤ τ ∧ τ ≤ d ∧ x ∈ L.inbox w τ

/-- The messages of class `C` are delivered by the deadline function `dl`, for deadlines up to the
time `cut` (a time, not a trace cut index) and up to the horizon: a send at `t` by a node honest at
`t` is held at `dl a`, for every start `a ≥ t`, by every node honest at `dl a` (hence throughout the
interval) and awake throughout the delivery interval `[a, dl a]`. The obligation stays after the
sender is compromised. At `a = t` this is delivery by `dl t` (for `PSync`, strictly before the
bound) to nodes awake over `[t, dl t]`; at a later `a` it is re-service, by `dl a`, to a node that
wakes at `a` (a restart loses earlier receipts, see `Held`). -/
def Arrives (C : M → Prop) (dl : Time → Time) (cut : Time) : Prop :=
  ∀ v m t, L.sent v m t → p.HonestAt v t → C m → ∀ w a, t ≤ a →
    dl a ≤ cut → dl a ≤ p.horizon → p.HonestAt w (dl a) → p.AwakeOnClosed w a (dl a) →
      L.Held p w m (dl a)

/-- Delivery with deadline function `dl` for ordinary messages and transactions, for deadlines up to
the time `cut` and up to the horizon. Nothing is owed for slow messages. -/
structure Delivers (dl : Time → Time) (cut : Time) : Prop where
  /-- Every message that is not slow. -/
  msgs : L.Arrives p (fun m => ¬ L.slow m) dl cut
  /-- Persistent network ingress: a transaction submitted at `τ ≥ 0` to a node
  honest and awake at `τ` is held at `dl a`, for every start `a ≥ τ`, by every node
  honest at `dl a` and awake throughout `[a, dl a]`; the obligation stays after the
  submission's recipient is compromised. -/
  txs : ∀ u x τ, 0 ≤ τ → p.HonestAt u τ → p.env.awake u τ = true → x ∈ p.submit u τ →
    ∀ w a, τ ≤ a → dl a ≤ cut → dl a ≤ p.horizon → p.HonestAt w (dl a) →
      p.AwakeOnClosed w a (dl a) → L.TxHeld w x (dl a)

/-- Partial synchrony with GST `g`: held strictly before `max a g + ΔAC` (deadline
`max a g + ΔAC − 1`), up to the horizon. `PSync 0` is synchrony. -/
def PSync (g : Time) : Prop := L.Delivers p (fun a => max a g + p.env.ΔAC - 1) p.horizon

/-- Slow messages arrive within `D` after both their sending and GST `g`: held strictly before
`max a g + D`, for every start `a` at or after the send. -/
def SlowWithin (D g : Time) : Prop :=
  L.Arrives p L.slow (fun a => max a g + D - 1) p.horizon

/-- Synchrony (held strictly before `a + ΔAC`) for deadlines up to `b`. -/
def SyncUntil (b : Time) : Prop := L.Delivers p (fun a => a + p.env.ΔAC - 1) b

/-- The outage network: synchronous for deadlines up to `b₀`, partially
synchronous with GST `b₁` (asynchronous during `[b₀, b₁)`). -/
def OutageNet (b₀ b₁ : Time) : Prop := L.SyncUntil p b₀ ∧ L.PSync p b₁

/-- Eager from `g`: every send at `t` by a node honest at `t` is received by
every node honest and awake at a time `a` with `max t g < a ≤ horizon` (strictly after the send
and after `g`: a send made in reaction to a receipt at `t` cannot be served at
`t` itself); no message is received before `g`; transactions submitted to
nodes honest and awake at the submission are relayed at once to every node
honest and awake.
`g > horizon`: a silent network. -/
structure EagerFrom (g : Time) : Prop where
  recv : ∀ v m t, L.sent v m t → p.HonestAt v t → ∀ w a, max t g < a →
    a ≤ p.horizon → p.HonestAt w a → p.env.awake w a = true → L.recv w m a
  quiet : ∀ w m t, L.recv w m t → g ≤ t
  txs : ∀ u x τ, 0 ≤ τ → p.HonestAt u τ → p.env.awake u τ = true → x ∈ p.submit u τ →
    ∀ w a, τ ≤ a → p.HonestAt w a → p.env.awake w a = true → x ∈ L.inbox w a

/-- The log agrees with `L'` at all times `≤ b` (prefix agreement): sends,
receipts and inboxes, and it has the same message class. Inbox agreement is
quantified separately, so it is not vacuous when the message type is empty. -/
def AgreesUpTo (L' : CommLog V M) (b : Time) : Prop :=
  (∀ v m t, t ≤ b → (L.sent v m t ↔ L'.sent v m t) ∧ (L.recv v m t ↔ L'.recv v m t)) ∧
    (∀ v t, t ≤ b → L.inbox v t = L'.inbox v t) ∧ L.slow = L'.slow

end CommLog

end Consensus

end
