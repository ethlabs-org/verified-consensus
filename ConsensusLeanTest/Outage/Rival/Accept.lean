module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Events
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationDecode
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ReceiptTraversal
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Visit
import ConsensusLean.Lemmas.Shape.Trace
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.GenesisChild
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

public section

/-! # An honest node takes a faulty leader's block

`rival f m` is an empty block on genesis for slot `m`, signed by `f`. `rival_held`: an honest node
that receives it from the network holds it from then on, if the attestations in its view have fewer
than a quorum of signers. Then nothing but genesis is final, so the block is not refused. -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape Shape Blocks
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- The header of an empty block on genesis for slot `m`. -/
@[expose] def rivalHeader (m : Slot) : Header Info := ⟨.root, m, encodeTxs [], ([], [], [])⟩

/-- The block object: `f` signs it as the proposer of slot `m`, and it carries nothing. -/
@[expose] def rivalObj {n : Nat} (f : Fin n) (m : Slot) : Wire n S.vote :=
  .mk (.signed f (.proposer m)) (.item (rivalHeader m)) []

/-- The block that this object stands for. -/
@[expose] noncomputable def rival (f : Fin (Fintype.card V)) (m : Slot) :
    Blk (S.params (pubOf E) hn) :=
  blockOf _ (rho.hash (rivalHeader m)) (rivalHeader m) f [] ([], [])

variable {S rho hn} {f : Fin (Fintype.card V)} {m : Slot}

theorem blockObj_rival :
    blockObj (S.params (pubOf E) hn) (rival S rho hn f m) = rivalObj S f m := by
  rw [blockObj_eq, headerOf_eq]
  simp [rival, blockOf_eq, rivalObj, rivalHeader, parentRoot_eq, parentRef_eq, encodeInfo,
    payloadObjs]

theorem headerOf_rival : headerOf (S.params (pubOf E) hn) (rival S rho hn f m) = rivalHeader m := by
  rw [headerOf_eq]
  simp [rival, blockOf_eq, rivalHeader, parentRoot_eq, parentRef_eq, encodeInfo]

private theorem rival_root : (rival S rho hn f m).root =
    taggedRoot (S.params (pubOf E) hn).genesisRoot (rho.hash (rivalHeader m)) := by
  simp [rival, blockOf_eq]

theorem rival_parent : (rival S rho hn f m).parent =
    some (S.params (pubOf E) hn).toParams.genesisRoot := by
  simp [rival, blockOf_eq, rivalHeader, parentRoot_eq]

theorem rival_slot : (rival S rho hn f m).slot = m := by simp [rival, blockOf_eq, rivalHeader]

theorem rival_payload : (rival S rho hn f m).fgPayload = [] := by simp [rival, blockOf_eq]

private theorem decode_rival : decodeBlock (S.params (pubOf E) hn) (binding := S.vote)
    (Model.digests rho.hash (rivalObj S f m)) (blockObj _ (rival S rho hn f m)) =
      some (rival S rho hn f m) := by
  refine decodeBlock_blockObj _ _ (by rw [rival_parent]; simp) ?_ ?_ ?_ ?_
  · rw [rival_root]; exact taggedRoot_ne _ _
  · rw [← blockObj_rival (hn := hn) (rho := rho), rootOf_digests_blockObj S rho hn, rival_root,
      rawRoot_taggedRoot, headerOf_rival]
  · rw [rival_payload]; simp
  · simp [AC.validPayload, AC.declaredHeadVotes, AC.declaredSupportVotes, rival, blockOf_eq]

variable [DecidableEq V]

/-- A held block with the root of `rival` is `rival`, when the hash is injective and `f` leads slot
`m`. -/
private theorem eq_rival_of_root (hv : rho.ExecutionValid) (hash : Function.Injective rho.hash)
    (hf : rho.sel (.proposer m) = {f}) {v : V} {i : Nat} (hi : i ≤ rho.events.length)
    (hh : v ∉ rho.faultyAt (rho.cutTime i)) {C : Blk (S.params (pubOf E) hn)}
    (hC : C ∈ ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg.tree)
    (hr : C.root = (rival S rho hn f m).root) : C = rival S rho hn f m := by
  have hg : C.root ≠ (S.params (pubOf E) hn).genesisRoot := by
    rw [hr, rival_root]; exact taggedRoot_ne _ _
  obtain ⟨hrun, hy, hs⟩ := prefix_reader_at S rho hn hv hi hh
  rw [← hs] at hC
  obtain ⟨hroot, -, hprop, P, -, hpar, -⟩ := (Regimes.validOutput_of_mem hrun hy hC).2 C .refl hg
  have hroot : C.root = digestOf S rho C.parent C.slot C.input C.fgPayload C.acPayload := hroot
  rw [digestOf_eq, hpar] at hroot
  replace hroot := hroot.trans
    (dgOf_eq rho.hash S.genesisRoot (some P.root) C.slot C.input C.fgPayload C.acPayload)
  have hhead := hash ((rawRoot_taggedRoot _ _).symm.trans ((congrArg _
    (hroot.symm.trans (hr.trans rival_root))).trans (rawRoot_taggedRoot _ _)))
  obtain ⟨h1, h2, h3, h4⟩ := Header.mk.inj hhead
  have h5 : (C.fgPayload, C.acPayload) = ([], ([], [])) := by
    have := decodeInfo_encodeInfo C.fgPayload C.acPayload
    rw [h4] at this
    exact Option.some.inj (this.symm.trans (decodeInfo_encodeInfo [] ([], [])))
  have h6 : C.proposer = f := by
    rw [hprop, runProposer_eq, h2]
    simp [hf]
  have h7 : C.parent = some (S.params (pubOf E) hn).genesisRoot := by
    rw [hpar, ← parentRoot_parentRef S.genesisRoot P.root, h1]
    simp [parentRoot_eq]
  obtain ⟨r, p, s, k, x, a, c⟩ := C
  cases h5
  dsimp only at hr h2 h3 h6 h7
  subst h2 h3 h6 h7
  rw [hr]
  simp [rival, blockOf_eq, rivalHeader, parentRoot_eq]

/-- **An honest node takes the faulty leader's block.** -/
theorem rival_held [S.Stock] (hv : rho.ExecutionValid) (hash : Function.Injective rho.hash)
    (hf : rho.sel (.proposer m) = {f}) {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.deliver v (rivalObj S f m) t)) (hm : 0 < m)
    (ht : m ≤ (S.params (pubOf E) hn).toParams.slotOf t) {s : Finset (Fin (Fintype.card V))}
    (hs : s.card < (S.params (pubOf E) hn).toParams.fg.q)
    (hatt : ∀ a : FG.Att (Fintype.card V), attObj a ∈ rho.ViewIdx v i → a.val ∈ s) :
    rival S rho hn f m ∈
      ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn (i + 1))).fg.tree := by
  have hi : i < rho.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hvt : v ∉ rho.faultyAt t := hv.honest_only _ (List.mem_of_getElem? he)
  have hct : rho.cutTime (i + 1) = t := by simp [Model.Run.cutTime, he, Model.Event.time]
  have hh' : v ∉ rho.faultyAt (rho.cutTime (i + 1)) := hct ▸ hvt
  have hmono : rho.cutTime i ≤ rho.cutTime (i + 1) :=
    ((Model.sysOf_laws schema (compiled (goldilocks S)) V).trace ⟨E, rho⟩ hv).cutTime_mono
      i (i + 1) (Nat.le_succ i) hi
  have hh : v ∉ rho.faultyAt (rho.cutTime i) := fun h => hh' (rho.faultyAt_mono hmono h)
  obtain ⟨hrun, hy, hst⟩ := prefix_reader_at S rho hn hv hi hh'
  have hsub := Compose.tree_mono hrun.toLocalRun hy (cutMap_mono S rho hn (Nat.le_succ i))
  rw [hst, upTo_state_cutMap S rho hn hv (Nat.le_succ i) hi] at hsub
  by_cases hnew : ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg.blocks
      (rival S rho hn f m).root = none
  swap
  · obtain ⟨C, hC⟩ := Option.ne_none_iff_exists'.1 hnew
    obtain ⟨hrun', hy', hst'⟩ := prefix_reader_at S rho hn hv hi.le hh
    have hr := Compose.fg_reachable hrun'.toLocalRun hy' (cutMap S rho hn i)
    rw [hst'] at hr
    have hCr := hr.blocks_root hC
    have hCt : C ∈ ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg.tree := by
      change Store.blocks _ C.root = some C
      rw [hCr]; exact hC
    exact hsub (eq_rival_of_root hv hash hf hi.le hh hCt hCr ▸ hCt)
  obtain ⟨hrun', hy', hst'⟩ := prefix_reader_at S rho hn hv hi.le hh
  have hr := Compose.fg_reachable hrun'.toLocalRun hy' (cutMap S rho hn i)
  rw [hst'] at hr
  have hF := ProtocolBlocks.finalized_eq_genesis hr hs fun B hB a ha =>
    hatt a (held_att_in_view_at S rho hn hv hi.le hh hB ha)
  have hon := ProtocolBlocks.onBlock_genesis_child hr hF rival_parent hnew
    (by rw [rival_slot]; exact hm) rival_payload
  have hseq := simTraceAt_deliver S rho hn hv he
  obtain ⟨rest, hrest⟩ := visit_head (Model.digests rho.hash (rivalObj S f m))
    (stateAt S rho hn v i) (rivalObj S f m)
  have hparts : delivered (Model.digests rho.hash (rivalObj S f m)) (stateAt S rho hn v i)
      (rivalObj S f m) = blockObj _ (rival S rho hn f m) :: rest := by
    rw [blockObj_rival]
    exact (delivered_eq _ _ _).trans hrest
  rw [hparts] at hseq
  obtain ⟨hacc, hlt⟩ := deliverSeq_block_accepts
    decode_rival hseq
    (by rw [rival_slot]; exact not_lt.2 ht) hon
  have hkt : (simTraceAt S rho hn).time (cutMap S rho hn i) ≤ rho.cutTime (i + 1) :=
    cutMap_time_le S rho hn hv hi _ hlt
  have hcall : ((simTraceAt S rho hn).upTo (rho.cutTime (i + 1))).AcceptAt (rho.ownKey v)
      (cutMap S rho hn i) (rival S rho hn f m) := (RunTrace.upTo_acceptAt _).2 ⟨hkt, hacc⟩
  have hin : rival S rho hn f m ∈ (((simTraceAt S rho hn).upTo (rho.cutTime (i + 1))).state
      (rho.ownKey v) (cutMap S rho hn i + 1)).fg.tree := by
    rw [Trace.state_succ_of_call _ hcall,
      (Store.tree_grows _ _ _ _ (Compose.fg_reachable hrun.toLocalRun hy _)).1 _ _
        (hrun.cutLaw _ hy _ _ hcall).2.1]
    exact Set.mem_insert _ _
  have := Compose.tree_mono hrun.toLocalRun hy (Nat.succ_le_of_lt hlt) hin
  rwa [hst] at this

/-- With fewer than a quorum of signers of attestations in its view, an honest node reads nothing as
final. -/
theorem read_final_nil [S.Stock] (hv : rho.ExecutionValid) {v : V} {i : Nat}
    (hi : i ≤ rho.events.length) (hh : v ∉ rho.faultyAt (rho.cutTime i))
    {s : Finset (Fin (Fintype.card V))} (hs : s.card < (S.params (pubOf E) hn).toParams.fg.q)
    (hatt : ∀ a : FG.Att (Fintype.card V), attObj a ∈ rho.ViewIdx v i → a.val ∈ s) :
    rho.readIdx .finalized v i = [] := by
  obtain ⟨hrun, hy, hst⟩ := prefix_reader_at S rho hn hv hi hh
  have hr := Compose.fg_reachable hrun.toLocalRun hy (cutMap S rho hn i)
  rw [hst] at hr
  have hF := ProtocolBlocks.finalized_eq_genesis hr hs fun B hB a ha =>
    hatt a (held_att_in_view_at S rho hn hv hi hh hB ha)
  have e : rho.readIdx .finalized v i = ledgerOf ((chainTrace rho).read .finalized v i) := by
    refine (congrArg (fun tr : Consensus.Trace V Tx _ => tr.read .finalized v i)
      (ledgerTrace rho)).trans ?_
    rw [Consensus.Trace.map_eq]
  rw [e, read_eq_out S rho hn .finalized v i]
  simp only [outOf, simTraceAt_state_all S rho hn hv v i hi]
  rw [hF, chainTo_succ_eq, ite_eq_left (by rfl)]
  rfl

end Consensus.Goldilocks.Simulation
end
