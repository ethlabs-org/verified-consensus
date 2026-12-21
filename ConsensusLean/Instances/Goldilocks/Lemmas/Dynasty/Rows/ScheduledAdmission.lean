module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnProposal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ProposalSlot
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

/-- A successful scheduled proposal admits its observed canonical block in the
actual prefix store. Parent membership comes from the AC return's frame. -/
theorem scheduled_proposal_admitted (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {v : V} {i s : Nat} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hh : v ∉ rho.faultyAt ((S.params (pubOf E) hn).ts s))
    {B : Blk (S.params (pubOf E) hn)}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {p : AC.Payload (Fintype.card V)}
    (hp : ((goldilocksNode (S.params (pubOf E) hn)).proposal
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node.ac
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame
      ((S.params (pubOf E) hn).ts s)).2 = some (d, p))
    (hB : blockObj (S.params (pubOf E) hn) B ∈ rho.Observed)
    (hroot : B.root = taggedRoot S.genesisRoot
      (rho.hash (headerOf (S.params (pubOf E) hn) B)))
    (hslot : B.slot = s) (hparent : B.parent = some d.head.root)
    (hatts : B.fgPayload = Goldilocks.Store.proposalAttestations
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore
      d.head) :
    ∃ next, ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.onBlock
      AsChainShape.encodeAC B = some next := by
  let pre := ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn)
  have reach : Store.Reachable AsChainShape.encodeAC
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload pre.fg := by
    rw [proposalPrefix_fg S epochOf rho hn hv]
    exact engine_reachable S epochOf rho hn v i
  have head : d.head ∈ pre.fg.toStore.toFrame.tree :=
    AC.acProposal_head_mem (Store.frame_ok reach) hp
  apply own_proposal_admitted reach head hparent
    (proposalPrefix_fresh S epochOf rho hn hv hcol hs he hsel hh hB hroot hslot)
    (hslot ▸ proposalPrefix_held_slot_lt S epochOf rho hn hv hs he head.1) hatts
  exact proposalPrefix_pool_wellFormed S epochOf rho hn v i _

/-- The scheduled prefix's node proposal returns the canonical parent, info and
carried objects of a successful AC proposal. -/
theorem proposalPrefix_propose_eq {v : V} {i s : Nat}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {p : AC.Payload (Fintype.card V)}
    (hp : ((goldilocksNode (S.params (pubOf E) hn)).proposal
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node.ac
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame
      ((S.params (pubOf E) hn).ts s)).2 = some (d, p)) :
    let pre := (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn
    (NodeAsChainShape.propose (wireCodec (S.params (pubOf E) hn) S.vote pre.envelope.voteIO)
      (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E))) pre s).2 =
      some (parentRef (S.params (pubOf E) hn).genesisRoot (some d.head.root),
        encodeInfo (pre.fg.toStore.proposalAttestations d.head) p,
        payloadObjs (pre.fg.toStore.proposalAttestations d.head) p) := by
  dsimp only
  unfold NodeAsChainShape.propose
  dsimp only [AsChainShape.adapter]
  rw [proposalPrefix_now S epochOf rho hn]
  rw (config := { transparency := .default }) [hp]
  rfl

end Consensus.Goldilocks.Dynasty

end
