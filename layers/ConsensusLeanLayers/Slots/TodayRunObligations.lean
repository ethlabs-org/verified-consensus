module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.TraceDefs
public import ConsensusLeanLayers.Combined.TodayCallsConfirm
public import ConsensusLeanLayers.Finality.ByChain
public import ConsensusLeanLayers.Slots.TodayRun

@[expose] public section

/-! # A run of today's engine is a run of nodes: the statements

`EngineRuns` is the statement, for the run that `TodayRun` reads off. All statements here are
proved, in the files `TodayRun*` beside this one. `EngineRuns` follows from four pieces that do not
need each other, and a fifth that puts them together:

* `Blocks`: the names of blocks form a valid tree with finality data.
* `CallsAgree`: one call of a handler does to a node today what it does here.
* `ReadsAgree`: so do all calls together, at the times at which a node votes, proposes, counts and
  signs. This needs `CallsAgree` only.
* `Messages`: what is assumed of messages holds.
* `EngineRuns`, from `ReadsAgree` and the others: nodes vote, propose and sign as the rules say.

`GoodRead` and `OutputsRead` connect the two ends: which slots are good, and what users see. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- **The runs that the link is about**: they follow the rules, no signature is forged and no two
observed headers have one digest. Nothing is said about the quorums. Optimistic confirmation is `on`
or off, and off if nothing is said. -/
structure Faithful (on : Bool := false) : Prop where
  valid : rho.StructuralValid
  signed : ¬ rho.Forgery
  digests : ¬ rho.HashCollision
  optimistic : S.optimistic = on

/-- **The runs for a fixed validator set**: also, the quorums are the stock ones. -/
structure Clean (on : Bool := false) : Prop extends Faithful S rho on where
  quorum : S.Stock

instance {on : Bool} : Coe (Clean S rho on) (Faithful S rho on) := ⟨Clean.toFaithful⟩

/-! ## Blocks -/

/-- **The quorum rule of the engine**, read off its chains: enough voted for a block, if some chain
counted these votes as a quorum (`Record.byChain`). For a fixed set these are two thirds of all. -/
abbrev counts [Ordered S rho hn] : Name S rho hn → Set V → Prop :=
    (text S rho hn).record.byChain Reading.tested

/-- **Names form a valid tree.** -/
def BlocksValid (on : Bool := false) : Prop := Clean S rho on →
  ∃ _ : Ordered S rho hn, (text S rho hn).Valid

/-! ## When a node of the engine and a node here agree -/

section Agree

variable {S rho hn} [Ordered S rho hn] {on : Bool} (c W η : Time)
  (n : NodeState (goldilocksNode (params (E := E) S hn)))

/-- **They know the same blocks**, and the same of finality. -/
structure SameKnown (K : Framed.Known (Name S rho hn)) : Prop where
  chains : ∀ a, a ∈ K.chains ↔ ∃ A ∈ n.fg.tree, A.root = a.root
  root : K.root = ⟨n.fg.F.root⟩
  justified : K.justified = if 0 < n.fg.hj then some (n.fg.hj, ⟨n.fg.J.root⟩) else none
  /-- The greatest height is that of some block. -/
  greatest : (∀ a ∈ K.chains, (chain S rho hn a).h ≤ n.fg.hmax) ∧
    ∃ a ∈ K.chains, (chain S rho hn a).h = n.fg.hmax

/-- **They have the same votes, and got them in the same steps.** After a restart today's node
stamps all blocks anew, and a node here does not. This makes no difference: it takes part only
again when each time that it asks for is later than the restart. -/
structure SameSeen (m : TodayCalls.State (protocol S rho hn c W η on)) : Prop where
  votes : ∀ s x X T, ((x, X), T) ∈ m.votes s ↔ ∃ t : Time,
    ((⟨rho.ownKey x, s, X.root⟩ : AC.Vote (Fintype.card V)), t) ∈ n.ac.entries s ∧
      time E T - E.ΔAC ≤ t ∧ t < time E T
  /-- Only for blocks at or above the root. After a restart today's node forgets the others, and no
  rule asks when they came. -/
  came : ∀ a ∈ m.known.chains, m.known.root ≤ a → ∀ T > m.since,
    m.came a ≤ T ↔ n.ac.blockStamp a.root < AC.ETime.of (time E T)
  since : m.since = 0 ∧ n.ac.restartTime = ⊥ ∨ ∃ t : Time, n.ac.restartTime = (t : WithBot Time) ∧
    time E m.since - E.ΔAC < t ∧ t ≤ time E m.since ∧ 0 < t
  voted : ∀ s, m.voted = s + 1 ↔ n.ac.votedSlot = ((s + 1 : Nat) : Int)

/-- **They have the same locks and results** in step `T`, as far as these can still matter: locks
that are not expired and that the root has not passed, and results of the last `k` slots.

A node here keeps more. A lock that the root has passed stays under another name, and today's node
drops it. A slow lock comes with one on each block below, also on genesis, and today's node writes
only the highest and none on genesis. So slow locks agree in what they lock: which blocks lie at or
below one of them. -/
structure SameLocks (T : Nat) (m : TodayCalls.State (protocol S rho hn c W η on)) : Prop where
  fast : ∀ i (L : Chain.Lock (Name S rho hn)), m.known.root ≤ L.block → (T - 1) / 4 ≤ L.last →
    L.kind = "fast" → ((i, L) ∈ Node.LockState.locks m.locks ↔
      (⟨L.block.root, i, true, L.last⟩ : AC.Lock) ∈ n.ac.locks)
  slow : ∀ i last, ∀ C ≠ ⊥, m.known.root ≤ C → (T - 1) / 4 ≤ last →
    ((∃ L, (i, L) ∈ Node.LockState.locks m.locks ∧ L.kind = "slow" ∧ L.last = last ∧
        C ≤ L.block) ↔
      ∃ D : Name S rho hn, C ≤ D ∧ (⟨D.root, i, false, last⟩ : AC.Lock) ∈ n.ac.locks)
  /-- All other locks lie below the root, and all are on blocks that the node has. -/
  passed : ∀ i L, (i, L) ∈ Node.LockState.locks m.locks →
    (L.kind = "fast" ∨ L.kind = "slow" ∨ L.block < m.known.root) ∧ L.block ∈ m.known.chains
  results : ∀ i, (T - 2) / 4 ≤ i + S.k →
    Node.LockState.results m.locks i = (n.ac.saved i).map Name.mk

/-- **The two nodes agree** in step `T`. -/
structure Agree (T : Nat) (m : TodayCalls.State (protocol S rho hn c W η on)) : Prop where
  known : SameKnown (rho := rho) n m.known
  seen : SameSeen c W η n m
  locks : SameLocks c W η n T m

end Agree

/-! ## One call -/

/-- **The nodes start alike.** -/
def StartAgrees (on : Bool := false) : Prop := ∀ [Ordered S rho hn] (c W η : Time),
  Faithful S rho on → ∀ v, Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) 0) 0
    ((run S rho hn c W η on).state v 0)

/-- **One call keeps them in agreement**, for each kind of call. `m` is any node that agrees with
the engine's node before the call. -/
structure CallsAgree (on : Bool := false) : Prop where
  /-- Taking a block is two cuts: the finality part takes it, then the chain part may vote. -/
  block : ∀ [Ordered S rho hn] (c W η : Time), Faithful S rho on → ∀ v T k B,
    ∀ m : TodayCalls.State (protocol S rho hn c W η on),
    InStep S rho hn v T k → (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B →
      Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) k) T m →
        Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 2)) T
          ((.block ⟨B.root⟩ :: callsOf S rho hn (k + 1)).foldl (TodayCalls.State.take T) m)
  /-- Any call but a tick and those for a block. Of these only a vote that comes in and a restart do
  something, and the vote may make the node vote. -/
  other : ∀ [Ordered S rho hn] (c W η : Time), Faithful S rho on → ∀ v T k,
    ∀ m : TodayCalls.State (protocol S rho hn c W η on),
    InStep S rho hn v T k → (∀ B, ¬ (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B) →
      (∀ ℓ, (simTraceAt S rho hn).label k = some (.ac ℓ) →
        ℓ.call ≠ .tick ∧ ∀ B, ℓ.call ≠ .block B) →
        Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) k) T m →
          Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) T
            ((callsOf S rho hn k).foldl (TodayCalls.State.take T) m)
  /-- The tick at the end of step `T` is what a node does then. A vote that it casts comes to it as
  the first call of the next step. -/
  tick : ∀ [Ordered S rho hn] (c W η : Time), Faithful S rho on → ∀ v T k,
    ∀ m : TodayCalls.State (protocol S rho hn c W η on), ∀ ℓ,
    (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ) → ℓ.call = .tick →
      (simTraceAt S rho hn).time k = time E T →
        Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) k) T m →
          Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) (T + 1)
            ((callsOf S rho hn k).foldl (TodayCalls.State.take (T + 1)) (m.act T))

/-! ## All calls together -/

/-- **The nodes agree whenever the rules read them.** -/
structure ReadsAgree (on : Bool := false) : Prop where
  /-- When a node proposes. -/
  proposing : ∀ [Ordered S rho hn] (c W η : Time), Faithful S rho on → ∀ v T k ℓ,
    (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ) → ℓ.call = .proposal →
      (simTraceAt S rho hn).time k = time E T →
        Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) k) T
          ((run S rho hn c W η on).state v T)
  /-- After it has counted a slot. -/
  counting : ∀ [Ordered S rho hn] (c W η : Time), Faithful S rho on → ∀ v s k ℓ,
    (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ) → ℓ.call = .tick →
      (simTraceAt S rho hn).time k = time E (4 * s + 6) →
        Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) (4 * s + 6)
          ((run S rho hn c W η on).state v (4 * s + 6))
  /-- When it votes: its locks have moved, and its own vote is not yet among the votes. -/
  voting : ∀ [Ordered S rho hn] (c W η : Time), Faithful S rho on → ∀ v s k ℓ,
    (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ) → ∀ e ∈ ℓ.emits, e.msg.slot = s + 1 →
      Agree c W η { (simTraceAt S rho hn).state (rho.ownKey v) k with ac := e.readPoint }
        (4 * s + 5) ((run S rho hn c W η on).voting v s)
  /-- When it signs. It has taken its own block and its own vote of this time, which are the first
  calls of the next step here. -/
  signing : ∀ [Ordered S rho hn] (c W η : Time), Faithful S rho on → ∀ v T k ℓ,
    (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ) → ℓ.call = .toFG →
      (simTraceAt S rho hn).time k = time E T →
        let r := run S rho hn c W η on
        let n := (simTraceAt S rho hn).state (rho.ownKey v) k
        ∃ i, r.OwnFirst v T i ∧ SameKnown (rho := rho) n (r.within v T i).known ∧
          SameLocks c W η n (T + 1) (r.within v T i)

/-! ## Messages -/

/-- **What the rules assume of messages**, and of sleep. The look-ahead covers the 4 delays from the
read of the voters to the count. With a look-back this covers the 2 delays before the read. -/
structure Messages (on : Bool := false) : Prop where
  sleeps : ∀ [Ordered S rho hn] (c W η : Time), Faithful S rho on →
    let r := run S rho hn c W η on
    ∀ v t, ¬ r.up v t → r.own v t = none ∧
      (r.calls v (t + 1) = [] ∧ ¬ r.up v (t + 1) ∨ ∃ l, r.calls v (t + 1) = .restart :: l)
  genuine : ∀ [Ordered S rho hn] (c W η : Time), Faithful S rho on → 4 * E.ΔAC ≤ W →
    (η ≤ 0 ∨ 2 * E.ΔAC ≤ η) → let r := run S rho hn c W η on
    ∀ v t s x X, t ≤ 4 * s + 6 → .vote s x X ∈ r.calls v t →
      (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote s x)
  unforged : ∀ [Ordered S rho hn] (c W η : Time), Faithful S rho on →
    let r := run S rho hn c W η on
    ∀ v t b, r.own v t = some b ∨ .block b ∈ r.calls v t → ∀ u ∈ r.honest, ∀ p,
      (u, p) ∈ (text S rho hn).record.leaving b → ∃ t' < t, p ∈ r.signs u t'

/-! ## The step -/

/-- **A run of today's engine is a run of nodes.** So the claims of `Combined/TodayCalls` hold in
it, for the thresholds that the engine uses. -/
def EngineRuns (on : Bool := false) : Prop := ∀ c W η : Time, Clean S rho on → 4 * E.ΔAC ≤ W →
  (η ≤ 0 ∨ 2 * E.ΔAC ≤ η) → ∃ _ : Ordered S rho hn,
    (text S rho hn).Valid ∧ (run S rho hn c W η on).Follows ∧
      ∀ s, (params (E := E) S hn).committeeSize = ((today S rho c W η).committee s).card

/-! ## The two ends -/

/-- **A good slot of the world is a good slot of the run**, if its votes are due before the run
ends. So today's situations give good slots (`Map`). -/
def GoodRead (on : Bool := false) : Prop := ∀ [Ordered S rho hn] (c W η : Time), Faithful S rho on →
  let r := run S rho hn c W η on; let w := today S rho c W η
  ∀ s, w.time s 2 ≤ rho.horizon →
    (∀ d ≤ 6, w.time s d ≤ rho.horizon → r.upTo s d = w.up s d) ∧
      (w.OnTime s → r.outcome.onTime s) ∧ (w.Good s → r.outcome.good s)

/-- **What users see is safe.** Today's confirmed output is not the result of a slot, but it is
always below something that the same node confirmed here in some slot, or below its root. That it
also grows is not stated: this needs that the head goes above the last confirmed block. -/
def OutputsRead : Prop := ∀ [Ordered S rho hn] (c W η : Time), Clean S rho →
  let r := run S rho hn c W η
  ∀ (v : V) (t : Time), 0 ≤ t → t ≤ rho.horizon → rho.point.HonestAt v t →
    let n := (Today.stateAt S rho v t hn).node
    let A := goldilocksNode (params (E := E) S hn)
    let C : Name S rho hn := ⟨(A.confirmed n.ac (Node.frame n) t).root⟩
    (∃ s D, time E (4 * s + 6) ≤ t ∧ r.outcome.confirms v s D ∧ C ≤ D) ∨ C ≤ ⟨n.fg.F.root⟩

end Consensus.Layers.Slots.TodayRun
end
