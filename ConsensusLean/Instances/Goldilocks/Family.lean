module
public import ConsensusLean.Instances.Goldilocks.Spec.Engine.Node
public import ConsensusLean.Spec.Model.Leaders

@[expose] public section

/-! # Goldilocks as a protocol of the execution model

`goldilocksFamily S` is the Goldilocks node written directly as a `Model.ProtocolFamily`: who may
sign in each role, what runs at a tick and at a delivery, and the node's handlers. The headline is
stated over it, so a reader needs no shape skeleton, compilation or default step order.

* **Roles.** `.proposer s` is the proposer of slot `s`: one key chosen by the run (none when there
  is no validator). `.poll` is held by every key. `.duty s k` is held by the keys the setup's vote
  binding selects for kind `k`. A decodable vote of slot `s` is signed in `.duty s k` when the
  binding observes a kind `k`, and in `.poll` at the population binding; attestations and
  forwarding wrappers are signed in `.poll`, and gossip is unsigned.
* **A tick at `t ≥ 0`** runs, in this order: two polls, the node's tick step, the proposal if a
  positive slot starts at `t`, two polls. A delivery at `t ≥ 0` is followed by one poll. The tick
  step calls the node only at its public times, and sets the FG update due only when the signing
  calendar allows. Once the tick step of this time has run, and if the release schedule allows, a
  poll first admits the held attestations to the node's pool. It then runs the FG update if that
  is due, and returns the oldest queued body, every queued forwarding wrapper and the admitted
  held attestations, in that order.
* **State.** The node's state (`PubState`), and the transactions received by the last tick, which
  the proposal of a slot encodes. With no validator, no step emits anything.

`Lemmas/Obligations/Family.lean` proves that this is the compiled chain shape
`Shape.compiled (goldilocks S)`, over which the proofs run. -/

namespace Consensus.Goldilocks

open Model Blocks Shape AsChainShape

/-- Run a node step that emits something, if there is a validator; else emit `none'`. -/
noncomputable def atNode (S : Setup) (pub : Public) {α : Type} (st : PubState S pub) (none' : α)
    (f : (hn : 1 ≤ pub.n) → State (S.params pub hn) S.vote → State (S.params pub hn) S.vote × α) :
    PubState S pub × α :=
  if hn : 1 ≤ pub.n then (fun _ => (f hn (st hn)).1, (f hn (st hn)).2) else (st, none')

/-- The role that a queued body is signed in: a decodable head vote in the vote role of its own
slot, whenever it is released; everything else in `.poll`. -/
def pollRole (B : VoteBinding) (n : Nat) : Body → ShapeRole B.Kind
  | .vote w => match decodeVote n w with
    | some v => B.voteRole v.slot
    | none => .poll
  | _ => .poll

/-- **Goldilocks**, as a protocol of the execution model. -/
noncomputable def goldilocksFamily (S : Setup) : ProtocolFamily schema := fun pub =>
  let slotLen := 4 * pub.ΔAC
  { State := PubState S pub × List Tx
    Role := ShapeRole S.vote.Kind
    Duty := ShapeDuty S.vote.Kind
    Item := Header Info
    Body := Body
    decRole := inferInstance
    decItem := inferInstance
    decBody := inferInstance
    cntItem := inferInstance
    selSpec := fun
      | .proposer _ => .sized 1
      | .duty _ k => S.vote.kindSel pub k
      | .poll => .fixed Finset.univ
    role := fun
      | .propose s _ => .proposer s
      | .act s k => .duty s k
      | .pollPropose _ | .poll _ => .poll
    participationRole := fun t => S.vote.participationKind.map (.duty (t / slotLen).toNat)
    duties := fun t => if t < 0 then [] else
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
      (if h : 0 < (t / slotLen).toNat ∧ t % slotLen = 0 then [.propose _ h.1] else []) ++
      [.poll t.toNat, .poll t.toNat]
    deliverDuties := fun t => if t < 0 then [] else [.poll t.toNat]
    init := fun k holds =>
      (fun hn => (nodeOps (S.params pub hn) S.vote (S.sign pub) (S.release pub)).init k holds, [])
    clock := fun st t txs => (fun hn => { st.1 hn with now := t, ticked := false }, txs)
    act := fun st d => match d with
      | .propose s _ =>
        let r := atNode S pub st.1 none fun _ L => propose L s
        ((r.1, st.2), (r.2.map fun (parent, info, cs) =>
          (.proposer s, .item ⟨parent, s, encodeTxs st.2, info⟩, cs)).toList)
      | .pollPropose _ =>
        ((fun hn => { nodeTick (st.1 hn) (S.sign pub) with ticked := true }, st.2), [])
      | .poll t =>
        let r := atNode S pub st.1 [] fun _ L => pollBatch L t (S.release pub)
        ((r.1, st.2), r.2.map fun (b, cs) => (pollRole S.vote pub.n b, .data b, cs))
      | .act _ _ => (st, [])
    gossip := fun st _ => if hn : 1 ≤ pub.n then
        match (st.1 hn).relayBuf with
        | [] => []
        | cs => [(.data .relay, cs)]
      else []
    process := fun st o hs => (fun hn => process (st.1 hn) o hs, st.2)
    recordOwn := fun st o hs => (fun hn => recordOwn (st.1 hn) o hs, st.2)
    restart := fun k st t => (fun hn => restore k (st.1 hn) t, [])
    out := fun g st =>
      ledgerOf (if hn : 1 ≤ pub.n then outOf (st.1 hn).node (st.1 hn).now g else [])
    conflicts := conflicts (binding := S.vote)
    slow := isFGAtt (binding := S.vote) }

/-- Slots of four delays, each led by its proposer role. -/
def goldilocksLeaders (S : Setup) : Leaders (goldilocksFamily S) where
  grid pub := ⟨4 * pub.ΔAC, mul_pos (by decide) pub.ΔAC_pos⟩
  role _ s := ShapeRole.proposer s
  committee pub t := S.vote.participationKind.map (.duty (t / (4 * pub.ΔAC)).toNat)

/-- The transactions in a Goldilocks object: those of a block that is signed in the proposer role of
its own slot, decoded as the ledger decodes them (`ledgerOf`). All other objects list none. -/
def goldilocksTxs (S : Setup) (pub : Public) : (goldilocksFamily S pub).Object → List Tx
  | .mk (.signed _ (.proposer s)) (.item (h : Header Info)) _ =>
      if h.pos = s then decodeTxs h.input else []
  | _ => []

end Consensus.Goldilocks

end
