import Slim.Occurs
import ConsensusLean.Instances.Goldilocks.Family
import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
/-! Both protocols fit the slim interface (prototype: the node functions are today's). -/
open Consensus Consensus.Model
/-- Today's public parameters; no node function reads the second delay. -/
def Slim.Public.old (p : Slim.Public) : Model.Public := ⟨p.n, p.Δ, p.Δ_pos, p.Δ, p.Δ_pos⟩

namespace Consensus.EpbsGoldilocks
open Classical in
noncomputable def slimFamily (ep : EpbsParams) :
    Slim.ProtocolFamily ⟨epbsSchema.Id, fun
      | .available => epbsSchema.output .available
      | .stable => epbsSchema.output .stable
      | .final => epbsSchema.output .final⟩ := fun pub =>
  let p := pub.old
  let slot := fun t : Time => (t / (4*p.ΔAC)).toNat
  { State := Family.Local ep p
    Role := Role, Duty := Duty, Item := Wire.Item p.n, Body := Wire.Body p.n
    decRole := inferInstance, decItem := Classical.decEq _, decBody := Classical.decEq _
    cntItem := inferInstance
    selSpec := fun r => match selection ep p.n r with
      | .fixed S => .fixed S
      | .sized m => .sized m
    role := fun d => match d with
      | .propose s => .proposer s | .offer _ | .release => .builder
      | .attest => .fg | _ => .localDuty
    duties := fun t => [.tick t] ++
      (if t > 0 ∧ t % (4*p.ΔAC) = 0 then [.propose (slot t)] else []) ++
      (if t % (4*p.ΔAC) = 2*p.ΔAC then [.offer (slot t+1)] else []) ++
      [.receive t,.release,.attest,.retry]
    deliverDuties := fun t => [.receive t,.release]
    init := fun k own => Family.init ep p k own
    clock := fun L t tx => {L with
      time := t, relay := [], atTick := true
      node := {L.node with ac := {L.node.ac with input := Blocks.encodeTxs tx}}}
    act := fun L d => let r := Family.act L d
      (r.1, r.2.map fun (m, cs) => (match m with
        | .item i => .proposer i.slot | .data (.ac m) => Wire.msgRole m
        | .data (.fg _) => .fg | _ => .localDuty, m, cs))
    process := fun L o ds => {L with atTick := false, relay := [], inbox := L.inbox ++ [((o, ds) : Wire.Object p.n × List (Wire.Item p.n × Nat))]}
    recordOwn := Family.recordOwn
    gossip := fun L _ => if L.relay.isEmpty then [] else [(.data .forwarded,L.relay)]
    restart := fun k L t => {L with
      time := t, pending := [], inbox := [], outbox := [], atTick := false
      node := (Goldilocks.Node.restart k L.node t).1}
    out := fun o L => Family.out L o
    conflicts := fun o u => match o.msg,u.msg with
      | .data (.fg a),.data (.fg b) => decide (Goldilocks.FG.slashable a b)
      | _,_ => false
    slow := Wire.isFGAtt }
end Consensus.EpbsGoldilocks

namespace Consensus.Goldilocks
open Shape AsChainShape Blocks
noncomputable def slimFamily (S : Setup) :
    Slim.ProtocolFamily ⟨schema.Id, fun
      | .available => schema.output .available
      | .stable => schema.output .stable
      | .final => schema.output .final⟩ := fun pub =>
  let q := pub.old
  let F := goldilocksFamily S q
  { State := F.State, Role := F.Role, Duty := F.Duty, Item := F.Item, Body := F.Body
    decRole := F.decRole, decItem := F.decItem, decBody := F.decBody, cntItem := F.cntItem
    selSpec := fun r => match F.selSpec r with
      | .fixed S => .fixed S
      | .sized m => .sized m
    role := F.role, duties := F.duties, deliverDuties := F.deliverDuties
    -- Every canonical vote passes: the engine lets no unselected key sign one.
    init := fun k own => F.init k own
      ⟨fun k r d _ => decide (F.claim d = some (k, r)), fun r _ => if own r then some (show Nat from 0) else none⟩
    clock := F.clock
    act := fun st d => let r := F.act st d
      (r.1, r.2.map fun (m, cs) => (F.candidateRole d m, m, cs))
    gossip := F.gossip, process := F.process, recordOwn := F.recordOwn
    restart := fun k st t => F.restore k (F.durable st) t
    out := F.out, conflicts := F.conflicts, slow := F.isFGAtt }
end Consensus.Goldilocks

/-! The slim headline shape typechecks for both. -/
open Slim in
example (S : Goldilocks.AsChainShape.Setup) (L : Leaders (Goldilocks.slimFamily S)) (K : Advert) :
  Prop := Correct L K ∧ ∀ (V : Type) [Fintype V] [DecidableEq V], K.params.Room (Fintype.card V) →
    Occurs L K (regimes L K) V
#print axioms Consensus.Goldilocks.slimFamily
#print axioms Consensus.EpbsGoldilocks.slimFamily
