module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Lemmas.Shape.Trace

public section

/-! # Where the transactions of a Goldilocks read come from -/

namespace Consensus.Goldilocks.Simulation
open Model AsChainShape Shape Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- Every transaction that an honest node reads is in the input of a block that it holds. -/
theorem read_held (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E)
    (hv : rho.ExecutionValid) {g : schema.Id} {v : V} {i : Nat} (hi : i ≤ rho.events.length)
    (hh : rho.point.HonestAt v (rho.cutTime i)) {x : Tx} (hx : x ∈ rho.readIdx g v i)
    (hn : 1 ≤ Fintype.card V) :
    ∃ X ∈ ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg.tree,
      X.root ≠ (S.params (pubOf E) hn).genesisRoot ∧ x ∈ decodeTxs X.input := by
  have e : rho.readIdx g v i = ledgerOf ((chainTrace rho).read g v i) := by
    refine (congrArg (fun tr : Consensus.Trace V Tx _ => tr.read g v i) (ledgerTrace rho)).trans ?_
    rw [Consensus.Trace.map_eq]
  rw [e] at hx
  obtain ⟨h, hh', hx⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hx)
  obtain ⟨hrun, hy, hs⟩ := prefix_reader_at S rho hn hv hi hh
  have hr := Compose.fg_reachable hrun.toLocalRun hy (cutMap S rho hn i)
  rw [hs] at hr
  obtain ⟨X, hX, hg, rfl⟩ : ∃ X ∈ ((simTraceAt S rho hn).state (rho.ownKey v)
      (cutMap S rho hn i)).fg.tree, X.root ≠ (S.params (pubOf E) hn).genesisRoot ∧
        h = headerOf (S.params (pubOf E) hn) X := by
    replace hh' := (congrArg (h ∈ ·) (read_eq_out S rho hn g v i)).mp hh'
    simp only [outOf, simTraceAt_state_all S rho hn hv v i hi] at hh'
    have tip {B : Blk (S.params (pubOf E) hn)}
        (hB : B ∈ ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg.tree)
        {fuel : Nat} (hf : h ∈ chainTo ((simTraceAt S rho hn).state (rho.ownKey v)
          (cutMap S rho hn i)).fg.blocks fuel B) := mem_chainTo hr hB hf
    cases g with
    | finalized =>
      obtain ⟨X, hX, -, hg, he⟩ := tip (Store.cache_invariants _ _ _ _ hr).1 hh'
      exact ⟨X, hX, hg, he⟩
    | confirmed =>
      obtain ⟨X, hX, -, hg, he⟩ := tip (Regimes.ac_tips (Store.frame_realization _ _ _ _ hr)
        (stateAt S rho hn v i).now).1.1 hh'
      exact ⟨X, hX, hg, he⟩
  exact ⟨X, hX, hg, hx⟩

/-- **Where a read transaction comes from**: every transaction that an honest node reads is in the
input of a block in its view. -/
theorem read_source (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E)
    (hv : rho.ExecutionValid) {g : schema.Id} {v : V} {i : Nat} (hi : i ≤ rho.events.length)
    (hh : rho.point.HonestAt v (rho.cutTime i)) {x : Tx} (hx : x ∈ rho.readIdx g v i) :
    ∃ (hn : 1 ≤ Fintype.card V) (X : Blk (S.params (pubOf E) hn)),
      blockObj (S.params (pubOf E) hn) X ∈ rho.ViewIdx v i ∧ x ∈ decodeTxs X.input := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨X, hX, hg, hx⟩ := read_held S rho hv hi hh hx hn
  exact ⟨hn, X, held_in_view_at S rho hn hv hi hh hX hg, hx⟩

end Consensus.Goldilocks.Simulation
end
