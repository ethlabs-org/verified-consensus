module
public import ConsensusLeanTest.Layers.Steps.Generic.Correct
public import ConsensusLean.Spec.Model.System

@[expose] public section

/-! # The full execution model as a world

A protocol that runs in today's execution model (`Spec/Model`) is a `System`. This file fixes what
users see of such a run, and the situations: the network, the faults and who is awake. The protocol
gives numbers. What a situation also needs of the draw of duties, such as an honest proposer now and
then, is not fixed here, since not every protocol has slots or committees. A family of protocols
gives it as a `Draw`, which sees who is honest, who is awake and who was drawn, and nothing else. -/

namespace Consensus.Layers.Steps.Model

open Consensus.Model

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {Idx : Type}

/-- The service of today's `Capability`. -/
def cap : Service → Capability
  | .final => .final
  | .stable => .stable
  | .available => .available

/-- Transactions in order, compared by prefix. -/
def txs : Ledgers Ledger Tx := ⟨(· <+: ·), fun l x => x ∈ l, List.Nodup⟩

/-- **The system of a protocol**, for readers that need `c` message delays to catch up. -/
def system (F : ProtocolFamily O) (E : Env V) (c : Nat) : System V Ledger Tx where
  Run := Run F E
  Rules rho := rho.StructuralValid
  broken rho := rho.Forgery ∨ rho.HashCollision
  shown rho :=
    { ledgers := txs
      occurs := fun i => i ≤ rho.events.length
      time := rho.cutTime
      lasts := fun t => t ≤ rho.horizon
      last := fun t => Nat.findGreatest (fun i => rho.cutTime i ≤ t) rho.events.length
      delay := E.ΔAC
      honest := rho.point.HonestAt
      ready := rho.point.Ready (c * E.ΔAC)
      offered := rho.point.SubmittedToSome
      read := fun s => (O.output (cap s)).map rho.readIdx }

/-! ## What the draw of duties has to give -/

/-- What a condition on the draw may look at: the environment, and who was drawn for each role. -/
structure Drawn (F : ProtocolFamily O) where
  {V : Type}
  [fintype : Fintype V]
  [decEq : DecidableEq V]
  {E : Env V}
  point : EnvPoint V
  key : Fin (Fintype.card V) ≃ V
  sel : (protoOf F E).Role → Finset (Fin (Fintype.card V))

attribute [instance] Drawn.fintype Drawn.decEq

/-- The draw of a run. -/
def drawn (rho : Run F E) : Drawn F := ⟨rho.point, rho.key, rho.sel⟩

/-- **What a family of protocols needs of the draw**, in each situation, and to make progress. -/
structure Draw (F : ProtocolFamily O) (Idx : Type) where
  sleepy : Drawn F → Prop
  outage : Drawn F → Prop
  healthy : (g : Int) → Drawn F → Prop
  lucky : Idx → (a : Int) → (b : Option Int) → Drawn F → Prop

/-- No condition: for protocols in which everybody has the same duties. -/
def Draw.any (F : ProtocolFamily O) (Idx : Type) : Draw F Idx :=
  ⟨fun _ => True, fun _ => True, fun _ _ => True, fun _ _ _ _ => True⟩

/-! ## The situations -/

variable (D : Draw F Idx)

/-- Who has to be awake in a sleepy run. -/
structure SleepyNumbers where
  /-- The ready must be more than this fraction of the ready and the faulty. -/
  share : ℚ
  /-- A node is ready once it was awake for this many message delays. -/
  catchUp : Nat
  /-- Who is faulty this many message delays later counts as faulty already. -/
  ahead : Nat

/-- **Sleepy**: messages arrive in time throughout, and enough of those awake are honest at every
time. -/
def Sleepy (n : SleepyNumbers) (rho : Run F E) : Prop :=
  rho.log.PSync rho.point 0 ∧
    (∀ t, 0 ≤ t → t ≤ rho.horizon →
      (rho.point.retain (rho.point.lookAhead (n.ahead * E.ΔAC) t)).ReadyAbove n.share
        (n.catchUp * E.ΔAC) t) ∧
    D.sleepy (drawn rho)

/-- What a healthy run allows. -/
structure HealthyNumbers where
  /-- Less than this fraction of the validators is faulty. -/
  faulty : ℚ
  /-- Messages that the protocol marks as slow arrive within this many message delays. -/
  slow : Nat

/-- **Healthy from `g` on**: messages arrive in time from `g` on, few validators are faulty by the
end, and every honest one is awake. -/
def Healthy (n : HealthyNumbers) (rho : Run F E) (g : Int) : Prop :=
  rho.log.PSync rho.point g ∧
    ((rho.point.faultCount rho.horizon : ℚ) < n.faulty * Fintype.card V ∧
      ∀ v t, max g 0 ≤ t → t ≤ rho.horizon → rho.point.HonestAt v t → E.awake v t = true) ∧
    rho.log.SlowWithin rho.point (n.slow * E.ΔAC) g ∧ D.healthy g (drawn rho)

/-- What a protocol with a stable ledger withstands, in message delays. -/
structure OutageNumbers where
  /-- What was read this long before an outage is protected. -/
  lag : Nat
  /-- The longest outage. -/
  budget : Nat
  /-- Who was awake this long ago, and is not ready now, counts against the honest. -/
  lookBack : Nat

/-- **An outage from `b₀` to `b₁`**: messages due by `b₀` arrive in time, and later ones from `b₁`
on. Participation is sleepy throughout, with the look-back. -/
def Outage (a : SleepyNumbers) (n : OutageNumbers) (rho : Run F E) (T b₀ b₁ : Int) : Prop :=
  (0 ≤ T ∧ T + n.lag * E.ΔAC ≤ b₀ ∧ b₀ ≤ b₁ ∧ b₁ ≤ b₀ + n.budget * E.ΔAC) ∧
    rho.log.OutageNet rho.point b₀ b₁ ∧
    (∀ t, 0 ≤ t → t ≤ rho.horizon →
      (rho.point.retain (rho.point.lookAhead (a.ahead * E.ΔAC) t)).EtaReadyAbove a.share
        (n.lookBack * E.ΔAC) (max (a.catchUp * E.ΔAC) (n.lookBack * E.ΔAC - 1)) t) ∧
    D.outage (drawn rho)

/-- The draw allows progress. -/
def lucky (c : Nat) : Luck (system F E c) Idx := fun rho i a b => D.lucky i a b (drawn rho)

/-! ## Guarantees that need messages and keys to be stated -/

/-- **What two readers have seen convicts `α` of all validators**, or two items were seen with one
hash. -/
def Convict (α : ℚ) (rho : Run F E) (u : V) (i : Nat) (v : V) (j : Nat) : Prop :=
  (∃ A : Finset V, (∀ x ∈ A, rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j) x) ∧
    (Fintype.card V : ℚ) * α ≤ A.card) ∨ rho.HashCollision

/-- **Nodes invent no transaction**: what an honest node reads was given to some node, or is listed
by an object that a faulty validator signed and the reader has seen. `list` says which transactions
an object lists; a reader of the claims checks it. -/
def NoneInvented (list : (protoOf F E).Object → List Tx) (rho : Run F E) : Prop :=
  (∀ s g, O.output (cap s) = some g → ∀ v i, i ≤ rho.events.length →
    rho.point.HonestAt v (rho.cutTime i) → ∀ x ∈ rho.readIdx g v i,
    (∃ u t, 0 ≤ t ∧ t ≤ rho.cutTime i ∧ x ∈ rho.inbox u t) ∨
      ∃ o ∈ rho.ViewIdx v i, x ∈ list o ∧
        ∃ u ∈ rho.faultyAt (rho.cutTime i), rho.signerOf o = some u) ∨
    rho.Forgery ∨ rho.HashCollision

/-- **Nobody is framed**: what honest nodes have seen by time `d` convicts no validator that is
honest at `d`, unless its signature was forged. -/
def NobodyFramed (rho : Run F E) : Prop :=
  ∀ v d, rho.point.HonestAt v d →
    ¬ rho.Slashable {o | ∃ u i, i ≤ rho.events.length ∧ rho.cutTime i ≤ d ∧
      rho.point.HonestAt u (rho.cutTime i) ∧ o ∈ rho.ViewIdx u i} v ∨ rho.Forged v d

/-! ## The three ledgers of Ethereum -/

/-- The numbers of a protocol with all three ledgers. -/
structure Numbers where
  sleepy : SleepyNumbers
  healthy : HealthyNumbers
  outage : OutageNumbers
  /-- What was stable is back this many message delays after an outage. -/
  recovery : Nat
  /-- A conflict of final ledgers convicts this fraction of the validators. -/
  convicted : ℚ

/-- **A protocol with an available, a stable and a final ledger is correct.** For each ledger, `D`
says what it needs of the draw and `p` how fast it is. `list` says which transactions an object
lists. A protocol with other ledgers claims other lines. -/
structure Correct (F : ProtocolFamily O) (D : Service → Draw F Idx) (p : Service → Pace Idx)
    (n : Numbers) (list : ∀ pub, (F pub).Object → List Tx) (E : Env V) : Prop where
  goesOn : ∀ s, s ≠ .final → (system F E n.sleepy.catchUp).Promises s
    (GoesOn (Sleepy (D s) n.sleepy) (lucky (D s) n.sleepy.catchUp) (p s))
  safeAgain : ∀ s, s ≠ .final → (system F E n.sleepy.catchUp).Promises s
    (SafeAgain (Healthy (D s) n.healthy) (lucky (D s) n.sleepy.catchUp) (p s))
  liveAgain : ∀ s, (system F E n.sleepy.catchUp).Promises s
    (LiveAgain (Healthy (D s) n.healthy) (lucky (D s) n.sleepy.catchUp) (p s))
  lasts : (system F E n.sleepy.catchUp).Promises .stable
    (Lasts (Outage (D .stable) n.sleepy n.outage) n.recovery)
  neverBack : (system F E n.sleepy.catchUp).Always .final (NeverBack (Convict n.convicted))
  fit : Fit (system F E n.sleepy.catchUp)
  noneInvented : ∀ rho : Run F E, rho.StructuralValid → NoneInvented (list _) rho
  nobodyFramed : ∀ rho : Run F E, rho.StructuralValid → NobodyFramed rho

end Consensus.Layers.Steps.Model
end
