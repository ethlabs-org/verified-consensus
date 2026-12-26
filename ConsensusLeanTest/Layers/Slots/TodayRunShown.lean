module
public import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryLive

@[expose] public section

/-! # What users see once today's engine has recovered: the statement

`EngineLive` is about what nodes confirm when they count a slot. A user can ask a node at any time,
and gets the common part of its record and its head (`layers/OUTPUT.md`). Here is what users can
rely on, at every time and not only when a slot is counted.

After a disturbance an old record can lie on a branch that the chain has left. So the output is safe
only once every node has confirmed a new block. The first leader after the recovery brings one, and
this still happens by the heal point.

As in `EngineRecovers`, `Clean` leaves out runs with optimistic confirmation on. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- **What node `v` shows** to a user who asks after the events of time `t`: today's confirmed
output. -/
noncomputable def shown (v : V) (t : Time) : Name S rho hn :=
  let n := (Today.stateAt S rho v t hn).node
  ⟨((goldilocksNode (params (E := E) S hn)).confirmed n.ac (Node.frame n) t).root⟩

/-- **The output is safe from time `t₀` on**, at all honest nodes and all times that the run
reaches. -/
structure ShownSafe [Ordered S rho hn] (t₀ : Time) : Prop where
  /-- Any two outputs are on one chain. -/
  agree : ∀ u v t t', t₀ ≤ t → t₀ ≤ t' → t ≤ rho.horizon → t' ≤ rho.horizon →
    rho.point.HonestAt u t → rho.point.HonestAt v t' →
      Chain.OneChain (shown S rho hn u t) (shown S rho hn v t')
  /-- A node takes nothing back. -/
  keeps : ∀ v t t', t₀ ≤ t → t ≤ t' → t' ≤ rho.horizon → rho.point.HonestAt v t' →
    shown S rho hn v t ≤ shown S rho hn v t'
  /-- What one node shows, every node shows a slot later. -/
  spreads : ∀ u v t t', t₀ ≤ t → t + 4 * E.ΔAC ≤ t' → t' ≤ rho.horizon →
    rho.point.HonestAt u t → rho.point.HonestAt v t' → shown S rho hn u t ≤ shown S rho hn v t'

/-- **What users see is safe by the heal point.** It is so from the count of some slot `p`, which is
at most `X` slots after the bound of `InTime`. -/
def EngineShownSafe : Prop := ∀ (A : ContractAssumptions S) (X : (goldilocksAdvert A).Idx)
  (gst : Time) (s₀ : Nat), Clean S rho → LedRun S rho A X gst s₀ →
    ∃ _ : Ordered S rho hn, ∃ p,
      4 * p ≤ 4 * s₀ + 32 * S.k + 44 * (X.1 : Nat) + 24 * S.δt + 5 * A.signGap + 50 ∧
        time E (4 * p + 6) ≤ healFrom (goldilocksAdvert A) rho .available X gst ∧
          ShownSafe S rho hn (time E (4 * p + 6))

/-- **Users see their transactions within a bounded time.** If leaders come until the end of the
run, then from some slot `a` on, which is over by the heal point: what users gave to honest nodes
that are awake, by the start of slot `s`, every honest node shows from the count of slot `s + X`
on, at all times. That is at most `4 X + 10` delays later. -/
def EngineShownLive : Prop := ∀ (A : ContractAssumptions S) (X : (goldilocksAdvert A).Idx)
  (gst : Time) (s₀ : Nat), Clean S rho → LedRun S rho A X gst s₀ →
    LedOn (shapeLeaders S) (goldilocksAdvert A) rho .available X
      (readyFrom (goldilocksAdvert A) rho gst) rho.horizon →
      ∃ _ : Ordered S rho hn, ∃ a, InTime S rho A X gst s₀ a ∧
        ∀ s ≥ a, ∀ v t, time E (4 * (s + (X.1 : Nat)) + 6) ≤ t → t ≤ rho.horizon →
          rho.point.HonestAt v t → ∀ x, rho.point.SubmittedToSome x (time E (4 * s)) →
            HoldsTx S rho hn (shown S rho hn v t) x

end Consensus.Layers.Slots.TodayRun
end
