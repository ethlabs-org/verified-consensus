module
public import ConsensusLean.Instances.Goldilocks.AsChainShape
public import ConsensusLean.Spec.Model.Leaders

@[expose] public section

/-! # Goldilocks as a protocol of the execution model

`goldilocksFamily S` is the Goldilocks node written directly as a `Model.ProtocolFamily`: who may
sign in each role, what runs at a tick and at a delivery, and the node's handlers. The headline is
stated over it, so a reader needs no shape skeleton, compilation or default step order.

* **Roles.** `.proposer s` proposes in slot `s` (one key, chosen by the run); `.duty s k` signs the
  votes of slot `s` under the setup's vote binding; everything else, and every vote at the
  population binding, is signed in `.poll`, which every key has.
* **A tick at `t ≥ 0`** runs, in this order: two polls (release what was queued since the last
  tick), the node's tick, the proposal if a positive slot starts at `t`, two polls (the FG update
  and the release of the tick's messages). A delivery is followed by one poll.
* **State.** The node's state (`PubState`), and the transactions received so far, which the
  proposal of a slot encodes.

`Lemmas/Obligations/Family.lean` proves that this is the compiled chain shape
`Shape.compiled (goldilocks S)`, over which the proofs run. -/

namespace Consensus.Goldilocks

open Model Blocks Shape AsChainShape

/-- Run a node step that emits something, if there is a validator; else emit `none'`. -/
noncomputable def atNode (S : Setup) (pub : Public) {α : Type} (st : PubState S pub) (none' : α)
    (f : (hn : 1 ≤ pub.n) → State (S.params pub hn) S.vote → State (S.params pub hn) S.vote × α) :
    PubState S pub × α :=
  if hn : 1 ≤ pub.n then (fun _ => (f hn (st hn)).1, (f hn (st hn)).2) else (st, none')

/-- **Goldilocks**, as a protocol of the execution model. -/
noncomputable def goldilocksFamily (S : Setup) : ProtocolFamily schema := fun pub =>
  let slotLen := 4 * pub.ΔAC
  { State := PubState S pub × List Tx
    Durable := PubState S pub
    Role := ShapeRole S.vote.Kind
    Duty := ShapeDuty S.vote.Kind
    Item := Header Info
    Body := Body
    decRole := inferInstance
    decItem := inferInstance
    decBody := inferInstance
    cntItem := inferInstance
    VoteData := WireVote
    claim := voteClaim (binding := S.vote) pub.n
    tokensCover := by
      obtain ⟨f, hf⟩ := Countable.exists_injective_nat
        {d : WireVote // (voteClaim (binding := S.vote) pub.n d).isSome}
      exact ⟨⟨f, hf⟩⟩
    voteBody := voteBody
    presented := presented (binding := S.vote)
    selSpec := fun
      | .proposer _ => .sized 1
      | .duty _ k => S.vote.kindSel pub k
      | .poll => .fixed Finset.univ
    role := fun
      | .propose s _ => .proposer s
      | .act s k => .duty s k
      | .pollPropose _ | .poll _ => .poll
    -- A queued vote is signed in the role of its own slot, whenever it is released.
    candidateRole := fun d m => (S.vote.candidateRole pub.n d m).getD <| match d with
      | .propose s _ => .proposer s
      | .act s k => .duty s k
      | .pollPropose _ | .poll _ => .poll
    participationRole := fun t => S.vote.participationKind.map (.duty (t / slotLen).toNat)
    duties := fun t => if t < 0 then [] else
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
      (if h : 0 < (t / slotLen).toNat ∧ t % slotLen = 0 then [.propose _ h.1] else []) ++
      [.poll t.toNat, .poll t.toNat]
    deliverDuties := fun t => if t < 0 then [] else [.poll t.toNat]
    init := fun k own io =>
      (fun hn => (nodeOps (S.params pub hn) S.vote (S.sign pub) (S.release pub)).init k own io, [])
    clock := fun st t txs => (fun hn => { st.1 hn with now := t, ticked := false }, txs)
    act := fun st d => match d with
      | .propose s _ =>
        let r := atNode S pub st.1 none fun _ L => propose L s
        ((r.1, st.2), (r.2.map fun (parent, info, cs) =>
          (.item ⟨parent, s, encodeTxs st.2, info⟩, cs)).toList)
      | .pollPropose _ =>
        ((fun hn => { nodeTick (st.1 hn) (S.sign pub) with ticked := true }, st.2), [])
      | .poll t =>
        let r := atNode S pub st.1 [] fun _ L => pollBatch L t (S.release pub)
        ((r.1, st.2), r.2.map fun (b, cs) => (.data b, cs))
      | .act _ _ => (st, [])
    gossip := fun st _ => if hn : 1 ≤ pub.n then
        match (st.1 hn).relayBuf with
        | [] => []
        | cs => [(.data .relay, cs)]
      else []
    process := fun st o hs => (fun hn => process (st.1 hn) o hs, st.2)
    dependencies := dependencies pub.n (binding := S.vote)
    recordOwn := fun st o hs => (fun hn => recordOwn (st.1 hn) o hs, st.2)
    durable := fun st => st.1
    restore := fun k d t => (fun hn => restore k (d hn) t, [])
    out := fun g st =>
      ledgerOf (if hn : 1 ≤ pub.n then outOf (st.1 hn).node (st.1 hn).now g else [])
    conflicts := conflicts (binding := S.vote)
    isFGAtt := isFGAtt (binding := S.vote) }

/-- Slots of four delays, each led by its proposer role. -/
def goldilocksLeaders (S : Setup) : Leaders (goldilocksFamily S) where
  grid pub := ⟨4 * pub.ΔAC, mul_pos (by decide) pub.ΔAC_pos⟩
  role _ s := ShapeRole.proposer s

end Consensus.Goldilocks

end
