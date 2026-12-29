module
public import ConsensusLeanLayers.Slots.TodayRunRecoveryLive
import ConsensusLeanLayers.Slots.TodayAdmits
import ConsensusLeanLayers.Slots.TodayBlocks
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunHeads
import ConsensusLeanLayers.Slots.TodayRunLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Sleepy
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Chains
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Shape.Trace
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # From the block that a node outputs to the ledger that a user reads

A user reads the transactions on the chain of the output block, at the time of the node's last
event. So a transaction on the chain of the block is in the ledger (`mem_read`), and a longer chain
gives a longer ledger (`read_mono`). Nothing here depends on how the block is found. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-- **The block that node `v` outputs** after `i` events of the run. -/
noncomputable def outputAt (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat) : Blk (params (E := E) S hn) :=
  let st := Simulation.stateAt S rho hn v i
  (goldilocksNode (params (E := E) S hn)).confirmed st.node.ac (Node.frame st.node) st.now

theorem outputAt_eq (v : V) (i : Nat) :
    outputAt S rho hn v i =
      let st := Simulation.stateAt S rho hn v i
      (goldilocksNode (params (E := E) S hn)).confirmed st.node.ac (Node.frame st.node) st.now := by
  rfl

/-- A user reads the ledger of the chain of this block. -/
theorem read_eq (v : V) (i : Nat) :
    (reads rho).read .confirmed v i =
      ledgerOf (chainTo (Simulation.stateAt S rho hn v i).node.fg.blocks
        ((outputAt S rho hn v i).slot + 1) (outputAt S rho hn v i)) := by
  refine (congrArg (fun tr : Consensus.Trace V Tx _ => tr.read .confirmed v i)
    (ledgerTrace rho)).trans ?_
  rw [Consensus.Trace.map_eq]
  exact congrArg ledgerOf (read_eq_out S rho hn .confirmed v i)

/-- The store of an honest node, and the output in it. -/
theorem output_mem (hc : Faithful S rho on) {v : V} {i : Nat} (hi : i ≤ rho.events.length)
    (hh : rho.point.HonestAt v (rho.cutTime i)) :
    let st := (Simulation.stateAt S rho hn v i).node
    st = (simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i) ∧
      (∀ k < cutMap S rho hn i, (simTraceAt S rho hn).time k ≤ rho.cutTime i) ∧
        0 ≤ rho.cutTime i ∧ outputAt S rho hn v i ∈ st.fg.tree := by
  have hst := simTraceAt_state_all S rho hn hc.valid v i hi
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have h0 : 0 ≤ rho.cutTime i :=
    let ⟨h1, h2⟩ := Obligations.now_bounds_cut S rho hn hv v hi
    h1.trans h2
  have hbe : ∀ k < cutMap S rho hn i, (simTraceAt S rho hn).time k ≤ rho.cutTime i :=
    fun k hk => time_le_of_lt_cutMap S rho hn hc.valid hi hk
  refine ⟨hst, hbe, h0, ?_⟩
  have hr := reachable hc h0 hbe (mem_honest S rho hh)
  rw [← hst] at hr
  exact (AC.acConfirmed_lower (Store.frame_realization _ _ _ _ hr) _ _).1.1

/-- The final ledger is that of the chain of the block that the node has finalized. -/
theorem read_final (v : V) (i : Nat) :
    (reads rho).read .finalized v i =
      ledgerOf (chainTo (Simulation.stateAt S rho hn v i).node.fg.blocks
        ((Simulation.stateAt S rho hn v i).node.fg.F.slot + 1)
          (Simulation.stateAt S rho hn v i).node.fg.F) := by
  refine (congrArg (fun tr : Consensus.Trace V Tx _ => tr.read .finalized v i)
    (ledgerTrace rho)).trans ?_
  rw [Consensus.Trace.map_eq]
  exact congrArg ledgerOf (read_eq_out S rho hn .finalized v i)

/-- **The blocks on the chain of a lower block are a prefix of those of a higher one**, also at
another node. -/
theorem chain_mono [Ordered S rho hn] (hc : Faithful S rho on) {u v : V} {i j : Nat}
    (hi : i ≤ rho.events.length) (hj : j ≤ rho.events.length)
    (hu : rho.point.HonestAt u (rho.cutTime i)) (hv : rho.point.HonestAt v (rho.cutTime j))
    {A B : Blk (params (E := E) S hn)} (m₁ : A ∈ (Simulation.stateAt S rho hn u i).node.fg.tree)
    (m₂ : B ∈ (Simulation.stateAt S rho hn v j).node.fg.tree)
    (h : (⟨A.root⟩ : Name S rho hn) ≤ ⟨B.root⟩) :
    chainTo (Simulation.stateAt S rho hn u i).node.fg.blocks (A.slot + 1) A <+:
      chainTo (Simulation.stateAt S rho hn v j).node.fg.blocks (B.slot + 1) B := by
  obtain ⟨e₁, b₁, z₁, -⟩ := output_mem (hn := hn) hc hi hu
  obtain ⟨e₂, b₂, z₂, -⟩ := output_mem (hn := hn) hc hj hv
  rw [e₁] at m₁ ⊢
  rw [e₂] at m₂ ⊢
  have s₁ : ((simTraceAt S rho hn).state (rho.ownKey u) (cutMap S rho hn i)).fg.tree ⊆
      held S rho hn := fun B hB => ⟨_, _, _, z₁, b₁, mem_honest S rho hu, hB⟩
  have s₂ : ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn j)).fg.tree ⊆
      held S rho hn := fun B hB => ⟨_, _, _, z₂, b₂, mem_honest S rho hv, hB⟩
  obtain ⟨A', hA, e, hAB⟩ := (below_iff hc z₂ b₂ (mem_honest S rho hv) m₂).1 h
  obtain rfl := (coherent hc).1 (s₂ hA) (s₁ m₁) e
  exact chainTo_prefix_of_anc (reachable hc z₁ b₁ (mem_honest S rho hu))
    (reachable hc z₂ b₂ (mem_honest S rho hv)) (coherent hc) s₁ s₂ m₁ m₂ (hAB.mono s₂)

/-- **A longer chain gives a longer ledger**, also at another node. -/
theorem ledger_mono [Ordered S rho hn] (hc : Faithful S rho on) {u v : V} {i j : Nat}
    (hi : i ≤ rho.events.length) (hj : j ≤ rho.events.length)
    (hu : rho.point.HonestAt u (rho.cutTime i)) (hv : rho.point.HonestAt v (rho.cutTime j))
    {A B : Blk (params (E := E) S hn)} (m₁ : A ∈ (Simulation.stateAt S rho hn u i).node.fg.tree)
    (m₂ : B ∈ (Simulation.stateAt S rho hn v j).node.fg.tree)
    (h : (⟨A.root⟩ : Name S rho hn) ≤ ⟨B.root⟩) :
    ledgerOf (chainTo (Simulation.stateAt S rho hn u i).node.fg.blocks (A.slot + 1) A) <+:
      ledgerOf (chainTo (Simulation.stateAt S rho hn v j).node.fg.blocks (B.slot + 1) B) :=
  ledgerOf_prefix (chain_mono hc hi hj hu hv m₁ m₂ h)

/-- **A longer output has the blocks of a shorter one first.** -/
theorem blocks_mono [Ordered S rho hn] (hc : Faithful S rho on) {u v : V} {i j : Nat}
    (hi : i ≤ rho.events.length) (hj : j ≤ rho.events.length)
    (hu : rho.point.HonestAt u (rho.cutTime i)) (hv : rho.point.HonestAt v (rho.cutTime j))
    (h : (⟨(outputAt S rho hn u i).root⟩ : Name S rho hn) ≤ ⟨(outputAt S rho hn v j).root⟩) :
    (chainTrace rho).read .confirmed u i <+: (chainTrace rho).read .confirmed v j := by
  rw [read_eq_out S rho hn .confirmed u i, read_eq_out S rho hn .confirmed v j]
  exact chain_mono hc hi hj hu hv (output_mem hc hi hu).2.2.2 (output_mem hc hj hv).2.2.2 h

/-- **A longer output gives a longer ledger.** -/
theorem read_mono [Ordered S rho hn] (hc : Faithful S rho on) {u v : V} {i j : Nat}
    (hi : i ≤ rho.events.length) (hj : j ≤ rho.events.length)
    (hu : rho.point.HonestAt u (rho.cutTime i)) (hv : rho.point.HonestAt v (rho.cutTime j))
    (h : (⟨(outputAt S rho hn u i).root⟩ : Name S rho hn) ≤ ⟨(outputAt S rho hn v j).root⟩) :
    (reads rho).read .confirmed u i <+: (reads rho).read .confirmed v j := by
  rw [read_eq (hn := hn), read_eq (hn := hn)]
  exact ledger_mono hc hi hj hu hv (output_mem hc hi hu).2.2.2 (output_mem hc hj hv).2.2.2 h

/-- **A block below one that the node has** is on the chain that a user reads from there. -/
theorem header_mem (hc : Faithful S rho on) {v : V} {i : Nat} (hi : i ≤ rho.events.length)
    (hh : rho.point.HonestAt v (rho.cutTime i)) {B C : Blk (params (E := E) S hn)}
    (hB : B ∈ held S rho hn) (hg : B.root ≠ S.genesisRoot) :
    let st := (Simulation.stateAt S rho hn v i).node
    C ∈ st.fg.tree → Below S rho hn ⟨B.root⟩ ⟨C.root⟩ →
      headerOf _ B ∈ chainTo st.fg.blocks (C.slot + 1) C := by
  intro st m hab
  obtain ⟨e, b, z, -⟩ := output_mem (hn := hn) hc hi hh
  change C ∈ (Simulation.stateAt S rho hn v i).node.fg.tree at m
  change _ ∈ chainTo (Simulation.stateAt S rho hn v i).node.fg.blocks _ _
  rw [e] at m ⊢
  have hr := reachable hc z b (mem_honest S rho hh)
  obtain ⟨A, hA, e', hAB⟩ := (below_iff hc z b (mem_honest S rho hh) m).1 hab
  obtain rfl := (coherent hc).1 ⟨_, _, _, z, b, mem_honest S rho hh, hA⟩ hB e'
  refine (chainTo_prefix hr hAB).subset ?_
  rw [chainTo_succ_eq, ite_eq_right hg]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **A transaction on the chain of a block that the node has** is in the ledger of that chain. -/
private theorem mem_chain (hc : Faithful S rho on) {v : V} {i : Nat} (hi : i ≤ rho.events.length)
    (hh : rho.point.HonestAt v (rho.cutTime i)) {C : Blk (params (E := E) S hn)} {x : Tx} :
    let st := (Simulation.stateAt S rho hn v i).node
    C ∈ st.fg.tree → HoldsTx S rho hn ⟨C.root⟩ x →
      x ∈ ledgerOf (chainTo st.fg.blocks (C.slot + 1) C) := by
  intro st m hx
  obtain ⟨e, b, z, -⟩ := output_mem (hn := hn) hc hi hh
  obtain ⟨a, B, hab, ⟨hB, hBa⟩, hx⟩ := hx
  rw [mem_ledgerOf]
  change C ∈ (Simulation.stateAt S rho hn v i).node.fg.tree at m
  change ∃ H ∈ chainTo (Simulation.stateAt S rho hn v i).node.fg.blocks _ _, _
  have hm := m
  rw [e] at m
  have hr := reachable hc z b (mem_honest S rho hh)
  obtain ⟨A, hA, e', -⟩ := (below_iff hc z b (mem_honest S rho hh) m).1 hab
  obtain rfl := (coherent hc).1 ⟨_, _, _, z, b, mem_honest S rho hh, hA⟩ hB (e'.trans hBa.symm)
  refine ⟨headerOf _ A, header_mem hc hi hh hB (fun hg => ?_) hm (e'.symm ▸ hab), hx⟩
  -- genesis holds no transaction
  obtain ⟨-, ht, hgen, -⟩ := Store.accepted_tree _ _ _ _ hr
  rw [ht.1 hA hgen hg] at hx
  have h0 : decodeTxs 0 = [] := by
    have := decode_encodeTxs []
    rwa [show encodeTxs [] = 0 from Encodable.encode_list_nil] at this
  exact absurd (h0 ▸ hx : x ∈ ([] : List Tx)) List.not_mem_nil

/-- **A block below the output is on the chain that a user reads.** -/
theorem header_read (hc : Faithful S rho on) {v : V} {i : Nat} (hi : i ≤ rho.events.length)
    (hh : rho.point.HonestAt v (rho.cutTime i)) {B : Blk (params (E := E) S hn)}
    (hB : B ∈ held S rho hn) (hg : B.root ≠ S.genesisRoot)
    (h : Below S rho hn ⟨B.root⟩ ⟨(outputAt S rho hn v i).root⟩) :
    headerOf _ B ∈ (chainTrace rho).read .confirmed v i := by
  rw [read_eq_out S rho hn .confirmed v i]
  exact header_mem hc hi hh hB hg (output_mem (hn := hn) hc hi hh).2.2.2 h

/-- **A transaction on the chain of the output is in the ledger.** -/
theorem mem_read (hc : Faithful S rho on) {v : V} {i : Nat} (hi : i ≤ rho.events.length)
    (hh : rho.point.HonestAt v (rho.cutTime i)) {x : Tx}
    (hx : HoldsTx S rho hn ⟨(outputAt S rho hn v i).root⟩ x) :
    x ∈ (reads rho).read .confirmed v i := by
  rw [read_eq (hn := hn)]
  exact mem_chain hc hi hh (output_mem (hn := hn) hc hi hh).2.2.2 hx

/-- **A transaction on the chain of the block that the node has finalized is in its final
ledger.** -/
theorem mem_final (hc : Faithful S rho on) {v : V} {i : Nat} (hi : i ≤ rho.events.length)
    (hh : rho.point.HonestAt v (rho.cutTime i)) {x : Tx}
    (hx : HoldsTx S rho hn ⟨(Simulation.stateAt S rho hn v i).node.fg.F.root⟩ x) :
    x ∈ (reads rho).read .finalized v i := by
  obtain ⟨e', b, z, -⟩ := output_mem (hn := hn) hc hi hh
  have hr := reachable hc z b (mem_honest S rho hh)
  rw [← e'] at hr
  rw [read_final (hn := hn)]
  exact mem_chain hc hi hh (Store.cache_invariants _ _ _ _ hr).1 hx

end Consensus.Layers.Slots.TodayRun
end
