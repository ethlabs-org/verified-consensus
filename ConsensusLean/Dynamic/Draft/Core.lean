module
public import ConsensusLean.Spec.Blocks.Progress
public import ConsensusLean.Spec.Problem.CorrectProtocol
public import ConsensusLean.Spec.Model.Conditions
public import ConsensusLean.Spec.Model.System

@[expose] public section
/-! DRAFT. The core reviewer's one-run definition, with the regimes and the accountability row of
its table as parameters. -/

set_option autoImplicit false
namespace Consensus.OneLayer
open Model Blocks

/-! ## Part 1: candidate trusted text -/

/-- Who leads: a slot grid and the role that proposes in each slot. -/
structure Leaders {O : OutputSchema} (F : ProtocolFamily O) where
  grid : Public → TimeGrid
  role : (pub : Public) → Slot → (F pub).Role

/-- What a protocol advertises: numbers, and the leader pattern each capability needs. -/
structure Advert where
  Idx : Type
  idx_nonempty : Nonempty Idx
  params : Params Idx
  progress : Capability → Idx → Recurrence

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (L : Leaders F) (K : Advert)

section Run
variable (rho : Run F E)

/-- What users read. -/
def reads : Trace V Tx O.Id := ⟨rho.point, rho.events.length, rho.cutTime, rho.readIdx⟩

/-- Everything nodes saw while honest, up to time `d`. -/
def evidenceBy (d : Time) : Set (protoOf F E).Object :=
  {o | ∃ v i, i ≤ rho.events.length ∧ rho.cutTime i ≤ d ∧ rho.point.HonestAt v (rho.cutTime i) ∧
    o ∈ rho.ViewIdx v i}

/-- The committee observed at `t`: the selection of the protocol's participation role. -/
def committee (t : Time) : Finset V := match (protoOf F E).participationRole t with
  | none => Finset.univ
  | some r => (rho.sel r).map rho.key.toEmbedding

/-- `n` message delays. -/
def delays (_ : Run F E) (n : Nat) : Time := (n : Time) * E.ΔAC

def Progress (cap : Capability) (i : K.Idx) (a b : Time) : Prop :=
  PatternRecurrence rho.point rho.key (fun s => rho.sel (L.role (pubOf E) s)) (L.grid (pubOf E))
    (K.progress cap i) (delays rho K.params.catchUp) a b

def Sleepy : Prop :=
  rho.log.PSync rho.point 0 ∧
  rho.point.SleepyOn K.params.θ (delays rho K.params.catchUp) (delays rho K.params.ahead) 0
    rho.horizon ∧
  rho.point.CommitteeSleepyOn (committee rho) K.params.θ 0 (delays rho K.params.catchUp)
    (delays rho K.params.committeeAhead) 0 rho.horizon

def Healthy (g : Time) : Prop :=
  rho.log.PSync rho.point g ∧ rho.point.HealthyOn K.params.β g rho.horizon ∧
  E.ΔFG ≤ delays rho K.params.fgDelay ∧
  rho.point.CommitteeHealthyOn (committee rho) K.params.βK (max g 0) rho.horizon

def Outage (T b₀ b₁ : Time) : Prop :=
  let η := delays rho K.params.η
  let c := max (delays rho K.params.catchUp) (η - 1)
  OutageTimes K.params E.ΔAC T b₀ b₁ ∧ rho.log.OutageNet rho.point b₀ b₁ ∧
  rho.point.EtaSleepyOn K.params.θ η c (delays rho K.params.ahead) 0 rho.horizon ∧
  ∀ δ, 0 ≤ δ → δ ≤ η → rho.point.CommitteeSleepyOn (fun t => committee rho (max 0 (t - δ)))
    K.params.θ η c (delays rho K.params.committeeAhead) 0 rho.horizon

def ready (g : Time) : Time := max g 0 + delays rho K.params.catchUp + 1
def heal (cap : Capability) (i : K.Idx) (g : Time) : Time :=
  max g 0 + delays rho (K.params.heal cap i)

end Run

/-- The three regimes that a property table assumes, for every run. -/
structure Regimes (F : ProtocolFamily O) where
  healthy : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V}, Run F E → Time → Prop
  sleepy : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V}, Run F E → Prop
  outage : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V},
    Run F E → Time → Time → Time → Prop

/-- The regimes of a fixed validator set. -/
def fixedSet (F : ProtocolFamily O) : Regimes F := ⟨Healthy K, Sleepy K, Outage K⟩

/-- Accountability of a fixed validator set: a count. -/
def countAccountable (rho : Run F E) (g : O.Id) : Prop :=
  (reads rho).AccountablySafe rho.ViewIdx rho.Slashable K.params.α g 0

section Table
variable (rho : Run F E) (healthy : Time → Prop) (sleepy : Prop) (outage : Time → Time → Time → Prop)
  (accountable : O.Id → Prop)

/-- **The property table, for one run**. -/
structure RunTable : Prop where
  nonFraming : ∀ v d, rho.point.HonestAt v d → ¬ rho.Slashable (evidenceBy rho d) v
  nested : ∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → O.output c₁ = some g₁ → O.output c₂ = some g₂ →
    (reads rho).Nested g₁ g₂
  finalMonotone : ∀ g, O.output .final = some g → (reads rho).Monotone g 0
  finalAccountable : ∀ g, O.output .final = some g →
    accountable g ∨ rho.HashCollision
  healthyLive : ∀ cap g, O.output cap = some g → ∀ i gst, healthy gst →
    Progress L K rho cap i (ready K rho gst) rho.horizon →
    (reads rho).TxLive (delays rho K.params.catchUp) g (heal K rho cap i gst)
      (delays rho (K.params.latency cap i)) ∨ rho.HashCollision
  sleepySafe : ∀ cap g, cap ≠ .final → O.output cap = some g → sleepy →
    (reads rho).ReadySafe (delays rho K.params.catchUp) g 0 ∨ rho.HashCollision
  sleepyLive : ∀ cap g, cap ≠ .final → O.output cap = some g → ∀ i, sleepy →
    Progress L K rho cap i 0 rho.horizon →
    (reads rho).TxLive (delays rho K.params.catchUp) g 0
      (delays rho (K.params.latency cap i)) ∨ rho.HashCollision
  healedSafe : ∀ cap g, cap ≠ .final → O.output cap = some g → ∀ i gst, healthy gst →
    Progress L K rho cap i (ready K rho gst) (heal K rho cap i gst) →
    (reads rho).ReadySafe (delays rho K.params.catchUp) g (heal K rho cap i gst) ∨
      rho.HashCollision
  persists : ∀ g, O.output .stable = some g → ∀ T b₀ b₁, outage T b₀ b₁ →
    (reads rho).ProtectedReadyFrom (delays rho K.params.catchUp) g ((O.output .available).getD g) T
      (b₁ + delays rho K.params.recovery) ∨ rho.HashCollision

end Table

/-- **Correctness of one run with a fixed validator set.** -/
def RunCorrect (rho : Run F E) : Prop :=
  RunTable L K rho (Healthy K rho) (Sleepy K rho) (Outage K rho) (countAccountable K rho)


/-- **Every valid run is correct**, for every finite validator set and environment. -/
def Correct : Prop :=
  K.params.Admissible ∧ ((O.output .final).isSome ∨ (O.output .available).isSome) ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Run F E),
    rho.ExecutionValid → RunCorrect L K rho

/-- The regimes occur, with the guarantee they protect at stake and faults growing meanwhile.
A statement about the numbers and the leader schedule. -/
structure Occurs (R : Regimes F) (V : Type) [Fintype V] [DecidableEq V] :
    Prop where
  sleepy : ∀ cap i (Δ ΔF : Time), 1 < Δ → 1 < ΔF → ∃ (E : Env V) (rho : Run F E),
    E.ΔAC = Δ ∧ E.ΔFG = ΔF ∧ rho.ExecutionValid ∧ ¬ rho.HashCollision ∧ R.sleepy rho ∧
    Progress L K rho cap i 0 rho.horizon ∧
    GrowthActive (delays rho K.params.catchUp) 0 (delays rho (K.params.latency cap i)) rho.point
  healthy : ∀ cap i (Δ ΔF g : Time), 1 < Δ → 1 < ΔF → ΔF ≤ (K.params.fgDelay : Time) * Δ → 0 ≤ g →
    ∃ (E : Env V) (rho : Run F E), E.ΔAC = Δ ∧ E.ΔFG = ΔF ∧ rho.ExecutionValid ∧
    ¬ rho.HashCollision ∧ R.healthy rho g ∧ Progress L K rho cap i (ready K rho g) rho.horizon ∧
    GrowthActive (delays rho K.params.catchUp) (heal K rho cap i g)
      (delays rho (K.params.latency cap i)) rho.point
  outage : ∀ (Δ ΔF : Time) (k : Nat), 1 < Δ → 1 < ΔF → ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Time),
    E.ΔAC = Δ ∧ E.ΔFG = ΔF ∧ rho.ExecutionValid ∧ ¬ rho.HashCollision ∧ R.outage rho T b₀ b₁ ∧
    (k : Time) * Δ ≤ T ∧
    OutageActive (delays rho K.params.catchUp) (delays rho K.params.recovery) T b₀ b₁ rho.point


end Consensus.OneLayer
end
