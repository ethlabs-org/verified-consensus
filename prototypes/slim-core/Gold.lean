import Lean
import Rows
import ConsensusLean.Instances.Goldilocks.Family
import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Obligations.Main
/-! # Goldilocks on the new core -/
open Consensus.Model (VoteIO)
open Lean Elab Tactic Meta in
/-- Close `a = b` by reflexivity, checked by the kernel alone. The elaborator does not unfold a stuck
`match` whose type mentions the parameters. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl a)
  replaceMainGoal []
namespace Slim.Gold
open Consensus.Goldilocks Consensus.Goldilocks.AsChainShape Slim.Bridge

/-- A setup whose public functions see only the number of validators and the delay. -/
abbrev one (p : Consensus.Model.Public) : Consensus.Model.Public := ⟨p.n, p.ΔAC, p.ΔAC_pos, 1, one_pos⟩
abbrev plain (S : Setup) : Setup := { S with
  sign := fun p => S.sign (one p)
  release := fun p => S.release (one p)
  vote := { S.vote with
    kindSel := fun p => S.vote.kindSel (one p)
    committeeSize_pos := fun p k h => by
      have := S.vote.committeeSize_pos (one p) k h
      revert this; cases S.vote.kindSel (one p) k <;> exact id } }

/-- A node checks a vote's proof against its claimed signer and role. The proof is about the vote with
its own proof left blank (`.vote d 0`). -/
noncomputable abbrev io (S : Setup) : IO (goldilocksFamily (plain S)) := fun X hX pub _ m =>
  ⟨fun k r d z => decide ((goldilocksFamily (plain S) (pub.at X hX)).claim d = some (k, r)) &&
    m.check k r (.vote d 0) z, fun r d => (m.own r).map fun f => f (.vote d 0)⟩

/-- **Goldilocks**, on the new core. -/
noncomputable abbrev gold (S : Setup) : Slim.ProtocolFamily (schema AsChainShape.schema) :=
  family (goldilocksFamily (plain S)) 1 one_pos (io S 1 one_pos)
noncomputable abbrev goldLeaders (S : Setup) : Slim.Leaders (gold S) := lead (goldilocksLeaders (plain S))

/-- **No node function of Goldilocks reads the second delay.** -/
theorem reads (S : Setup) :
    Reads (gold S) (goldLeaders S) (io S) (goldilocksLeaders (plain S)) := by
  intro X hX; kernel_rfl

theorem redundant (S : Setup) (X hX) (pub : Slim.Public) :
    Redundant (goldilocksFamily (plain S) (pub.at X hX)) :=
  fun seen c h => Slim.Checks.dependencies_of_releasable (plain S) _ seen c h

/-- **The node's own check is today's**: the vote authentication of the new core is a lawful one of
today's model. -/
noncomputable def tokensOf (S : Setup) {X : Time} {hX : 0 < X} {V : Type} [Fintype V] [DecidableEq V]
    {W : Slim.World V} (rho : Slim.Run (family (goldilocksFamily (plain S)) X hX (io S X hX)) W) :
    Tokens rho := by
  let P := goldilocksFamily (plain S) (W.pub.at X hX)
  let issue : Fin (Fintype.card V) × P.Role × P.VoteData → Nat :=
    fun q => rho.proof q.2.1 q.1 (.vote q.2.2 0)
  let verify : Fin (Fintype.card V) × P.Role × P.VoteData → Nat → Bool := fun q z =>
    decide (P.claim q.2.2 = some (q.1, q.2.1)) &&
      decide (q.1 ∈ rho.sel q.2.1 ∧ z = rho.proof q.2.1 q.1 (.vote q.2.2 0))
  refine ⟨issue, verify, fun v => ?_, fun k r d (z : Nat) => ?_⟩
  · have hown : (fun (r : P.Role) (d : P.VoteData) =>
        if rho.key.symm v ∈ rho.sel r then some (rho.proof r (rho.key.symm v) (.vote d 0)) else none) =
        fun r d => ((rho.membership v).own r).map fun f => f (.vote d 0) := by
      funext r d
      by_cases h : rho.key.symm v ∈ rho.sel r <;> simp [Slim.Run.membership, Slim.Run.mine, h]
    exact congrArg (Consensus.Model.VoteIO.mk _) hown
  · have h : ∀ (a b : Prop) [Decidable a] [Decidable b], (decide a && decide b) = true ↔ a ∧ b := by
      intro a b _ _; simp
    exact h (P.claim d = some (k, r)) (k ∈ rho.sel r ∧ z = rho.proof r k (.vote d 0))

theorem tokens (S : Setup) : HasTokens (io S) := fun _ _ _ _ _ _ rho _ => ⟨tokensOf S rho⟩

/-- **Goldilocks, sleepy**: safety and liveness of the available and stable ledgers, with nothing owed
for slow messages. -/
theorem gold_sleepy (S : Setup) (A : ContractAssumptions (plain S)) {V : Type} [Fintype V]
    [DecidableEq V] {W : Slim.World V} (rho : Slim.Run (gold S) W) (hv : rho.Valid)
    (hr : Slim.Sleepy (goldLeaders S) (advert (goldilocksAdvert A)) rho) (c : Slim.Capability)
    (g : AsChainShape.schema.Id) (hc : c ≠ .final) (hg : AsChainShape.schema.output (cap c) = some g) :
    let K := advert (goldilocksAdvert A)
    (Slim.Safe K rho g 0 ∨ rho.HashCollision) ∧
    ∀ i, Slim.LedOn (goldLeaders S) K rho c i 0 W.horizon →
      Slim.Live K rho g 0 (Slim.delays rho (K.params.latency c i)) ∨ rho.HashCollision :=
  sleepy_rows (reads S) (redundant S) (tokens S) (Growing.goldilocks_correct (plain S) A).1 rho hv hr c g hc hg

/-- **Goldilocks, healthy**: liveness of every ledger and safety after asynchrony, with slow messages
within `slowDelay` delays. -/
theorem gold_healthy (S : Setup) (A : ContractAssumptions (plain S)) {V : Type} [Fintype V]
    [DecidableEq V] {W : Slim.World V} (rho : Slim.Run (gold S) W) (hv : rho.Valid)
    (c : Slim.Capability) (g : AsChainShape.schema.Id)
    (hg : AsChainShape.schema.output (cap c) = some g) (i : (goldilocksAdvert A).Idx) (gst : Time)
    (hr : Slim.Healthy (goldLeaders S) (advert (goldilocksAdvert A)) rho gst) :
    let K := advert (goldilocksAdvert A)
    (Slim.LedOn (goldLeaders S) K rho c i (Slim.readyFrom K rho gst) W.horizon →
      Slim.Live K rho g (Slim.healFrom K rho c i gst) (Slim.delays rho (K.params.latency c i)) ∨
        rho.HashCollision) ∧
    (c ≠ .final → Slim.LedOn (goldLeaders S) K rho c i (Slim.readyFrom K rho gst)
        (Slim.healFrom K rho c i gst) →
      Slim.Safe K rho g (Slim.healFrom K rho c i gst) ∨ rho.HashCollision) :=
  healthy_rows (reads S) (redundant S) (tokens S) (Growing.goldilocks_correct (plain S) A).1 rho hv c g hg i gst hr
end Slim.Gold
#print axioms Slim.Gold.gold_sleepy
#print axioms Slim.Gold.gold_healthy
#print axioms Slim.Gold.reads
