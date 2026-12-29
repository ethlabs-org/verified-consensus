module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Growing.Run
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
public import ConsensusLean.Milestones.Shape.Run

@[expose] public section

set_option autoImplicit false
namespace Consensus.Goldilocks.Generic
open Shape Blocks Generic
variable {P : Params} {A : NodeAC P} {O : OutputSchema} {Info : Type}
  [DecidableEq Info] [Countable Info]
  {F : ChainShapeFamily O Info} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V}

structure RunMap (rho : Model.Run (compiled F) E) (payload : A.Blk → Set Nat) where
  validator : Fin P.n ≃ V
  keyIndex : Fin P.n ≃ Fin (Fintype.card V)
  key_eq : ∀ y, rho.key (keyIndex y) = validator y
  trace : RunTrace A
  proposer : Nat → Fin P.n
  digest : Digest (List (FG.Att P.n)) A.Payload
  signer : A.Msg → Fin P.n
  honest : Time → Set (Fin P.n)
  committee : Time → Finset (Fin P.n)
  committee_eq : ∀ y t, 0 ≤ t →
    (y ∈ committee t ↔ validator y ∈
      (Model.sysExternal O (compiled F) V).selected E (rho.key, rho.sel) t)
  cut : Nat → Nat
  cut_mono : Monotone cut
  event : Nat → Nat
  event_bound : ∀ k, trace.label k ≠ none → event k < rho.events.length
  event_group : ∀ k, trace.label k ≠ none →
    cut (event k) ≤ k ∧ k < cut (event k + 1)
  before_time : ∀ i, i ≤ rho.events.length → ∀ k < cut i,
    trace.time k ≤ rho.cutTime i
  after_time : ∀ i, i ≤ rho.events.length → rho.cutTime i ≤ trace.time (cut i)
  event_time : ∀ k e, trace.label k ≠ none → rho.events[event k]? = some e →
    trace.time k = e.time
  state : (F (Model.pubOf E)).State → NodeState A
  state_eq : ∀ v i, i ≤ rho.events.length → rho.point.HonestAt v (rho.cutTime i) →
    state (rho.stateBefore i v).st.1 = trace.state (validator.symm v) (cut i)
  /-- `honest t` is the run honest set at `min t rho.horizon`: past the horizon it
  returns the horizon set, as in `EnvPoint.lookAhead`. The mapped set is frozen,
  not `rho.point.HonestAt`; the two agree for `t ≤ rho.horizon`. -/
  honest_eq : ∀ y t, y ∈ honest t ↔
    rho.point.HonestAt (validator y) (min t rho.horizon)
  awake_eq : ∀ y t, trace.awake y t ↔ E.awake (validator y) t = true ∧
    0 ≤ t ∧ t ≤ rho.horizon
  horizon_eq : ∀ t, trace.InHorizon t ↔ t ≤ rho.horizon
  delta_eq : P.Δ = E.ΔAC
  header : A.Blk → Header Info
  header_input : ∀ B, (header B).input = B.input
  payload_eq : ∀ B, payload B = {tx | tx ∈ decodeTxs (header B).input}
  proposalObject : A.Blk → (Model.protoOf (compiled F) E).Object
  proposal_role : ∀ B, ∃ r cs, ProposalRole (header B) r ∧
    proposalObject B = .mk (.signed (keyIndex B.proposer) r) (.item (header B)) cs
  attObject : FG.Att P.n → (Model.protoOf (compiled F) E).Object
  att_signer : ∀ a, rho.signerOf (attObject a) = some (validator a.val)
  att_conflict : ∀ a b, FG.slashable a b →
    (Model.protoOf (compiled F) E).conflicts (attObject a) (attObject b) = true
  tip : O.Id → NodeState A → Time → A.Blk
  chain : NodeState A → A.Blk → List A.Blk
  /-- The protocol's stored output clock. Free data: no law here relates it to cut
  or trace times. A ready read point at this clock is supplied separately. -/
  clock : (F (Model.pubOf E)).State → Time
  output_eq : ∀ g v i, i ≤ rho.events.length →
    (F (Model.pubOf E)).out g (rho.stateBefore i v).st.1 =
      (chain (state (rho.stateBefore i v).st.1)
        (tip g (state (rho.stateBefore i v).st.1)
          (clock (rho.stateBefore i v).st.1))).map header
  available_tip : ∀ g, O.output .available = some g → ∀ st t,
    tip g st t = A.confirmed st.ac (Node.frame st) t

variable {rho : Model.Run (compiled F) E} {payload : A.Blk → Set Nat}

end Consensus.Goldilocks.Generic
