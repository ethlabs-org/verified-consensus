module
public import ConsensusLeanTest.Layers.Modules.Generic.Engine
public import ConsensusLean.Spec.Correct

@[expose] public section

/-! # Draws of slot-based protocols

For protocols with one proposer role per slot and committees that take turns: what they ask of the
draw. Safety asks that every committee has enough honest members that are awake. Liveness asks that
a pattern of honest proposers comes back often enough. The numbers and the pattern are those of
today's `Advert`; the slot grid and the roles are those of today's `Leaders`. -/

namespace Consensus.Layers.Modules.Slots

open Model Blocks Engine

variable {O : OutputSchema} {F : ProtocolFamily O} (L : Leaders F) (K : Advert)

/-- The committee at a time: the validators drawn for its role, or all if there is none. -/
def committeeOf {V : Type} [Fintype V] [DecidableEq V] (E : Env V) (key : Fin (Fintype.card V) ≃ V)
    (sel : (protoOf F E).Role → Finset (Fin (Fintype.card V))) (t : Time) : Finset V :=
  match L.committee (pubOf E) t with
  | none => Finset.univ
  | some r => (sel r).map key.toEmbedding

/-- In every committee the honest members that are awake outnumber the faulty ones. -/
def sleepyCommittees : Draw F := fun E p key sel a b =>
  p.CommitteeSleepyOn (committeeOf L E key sel) K.params.θ 0 ((K.params.catchUp : Time) * E.ΔAC)
    ((K.params.committeeAhead : Time) * E.ΔAC) a b

/-- In every committee fewer than `βK` are faulty. -/
def healthyCommittees : Draw F := fun E p key sel a b =>
  p.CommitteeHealthyOn (committeeOf L E key sel) K.params.βK a b

/-- As when sleepy, for all committees of the last `η` delays. -/
def outageCommittees : Draw F := fun E p key sel a b =>
  let η := (K.params.η : Time) * E.ΔAC
  ∀ δ, 0 ≤ δ → δ ≤ η → p.CommitteeSleepyOn (fun t => committeeOf L E key sel (max 0 (t - δ)))
    K.params.θ η (max ((K.params.catchUp : Time) * E.ΔAC) (η - 1))
    ((K.params.committeeAhead : Time) * E.ΔAC) a b

/-- The pattern of proposers comes back. -/
def pattern (c : Capability) (i : K.Idx) : Draw F := fun E p key sel a b =>
  PatternRecurrence p key (fun s => sel (L.role (pubOf E) s)) (L.grid (pubOf E)) (K.progress c i)
    ((K.params.catchUp : Time) * E.ΔAC) a b

/-- What a slot-based protocol offers. -/
def offer : Offer F where
  catchUp := K.params.catchUp
  θ := K.params.θ
  ahead := K.params.ahead
  β := K.params.β
  α := K.params.α
  slowDelay := K.params.slowDelay
  outage _ := ⟨K.params.lag, K.params.budget, K.params.η, K.params.recovery⟩
  sleepyDraw := sleepyCommittees L K
  healthyDraw := healthyCommittees L K
  outageDraw := outageCommittees L K
  Version := K.Idx
  someVersion := K.idx_nonempty
  luck := pattern L K
  heal := K.params.heal
  latency := K.params.latency

end Consensus.Layers.Modules.Slots
end
