module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import B.Run
@[expose] public section
namespace Consensus.EpbsGoldilocksB
open EpbsGoldilocks
open Classical in
/-- Direct L1 family. A delivery is buffered only until its first, time-carrying delivery
duty, so signature validation and first receipt stamps use the arrival time. -/
noncomputable def epbsFamily (ep : EpbsParams) : ModelB.ProtocolFamily epbsSchema := fun p =>
  let slot := fun t : Time => (t / (4*p.ΔAC)).toNat
  { State := Family.Local ep p, Durable := Family.Local ep p
    Role := Role, Duty := Duty, Item := Wire.Item p.n, Body := Wire.Body p.n
    decRole := inferInstance, decItem := Classical.decEq _, decBody := Classical.decEq _
    cntItem := inferInstance
    selSpec := selection ep p.n
    role := fun d => match d with
      | .propose s => .proposer s | .offer _ | .release => .builder
      | .attest => .fg | _ => .localDuty
    candidateRole := fun _ m => match m with
      | .item i => .proposer i.slot | .data (.ac m) => Wire.msgRole m
      | .data (.fg _) => .fg | _ => .localDuty
    participationRole := fun t => some (.c1 (slot t))
    duties := fun t => [.tick t] ++
      (if t > 0 ∧ t % (4*p.ΔAC) = 0 then [.propose (slot t)] else []) ++
      (if t % (4*p.ΔAC) = 2*p.ΔAC then [.offer (slot t+1)] else []) ++
      [.receive t,.release,.attest,.retry]
    deliverDuties := fun t => [.receive t,.release]
    init := fun k m => Family.init ep p k fun r => (m.own r).isSome
    clock := fun L t tx => {L with
      time := t, relay := [], atTick := true
      node := {L.node with ac := {L.node.ac with input := Blocks.encodeTxs tx}}}
    act := Family.act
    process := fun L o ds => {L with atTick := false, relay := [], inbox := L.inbox ++ [(o,ds)]}
    recordOwn := Family.recordOwn
    gossip := fun L _ => if L.relay.isEmpty then [] else [(.data .forwarded,L.relay)]
    durable := id
    restore := fun k L t => {L with
      time := t, pending := [], inbox := [], outbox := [], atTick := false
      node := (Goldilocks.Node.restart k L.node t).1}
    out := fun o L => Family.out L o
    conflicts := fun o u => match o.msg,u.msg with
      | .data (.fg a),.data (.fg b) => decide (Goldilocks.FG.slashable a b)
      | _,_ => false
    isFGAtt := Wire.isFGAtt }


end Consensus.EpbsGoldilocksB
end
