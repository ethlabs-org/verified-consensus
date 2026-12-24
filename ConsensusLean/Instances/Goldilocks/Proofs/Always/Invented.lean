module
public import ConsensusLean.Milestones.SysOf
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Model.Invented
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Shape.Payload
import ConsensusLean.Lemmas.Shape.Trace

public section

/-! # Goldilocks nodes invent no transaction

Every transaction that an honest node reads is in the input of a block that it holds. The block is
in its view, signed by its proposer. If the proposer is still honest and no signature was forged,
the proposer released the block, and its input is the proposer's mempool. -/

namespace Consensus.Goldilocks
open Model AsChainShape Shape Simulation Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- `goldilocksTxs` at the types of the compiled shape. -/
private def blockTxs {n : Nat} {K Body : Type} : Obj n (ShapeRole K) (Header Info) Body → List Tx
  | .mk (.signed _ (.proposer s)) (.item h) _ => if h.pos = s then decodeTxs h.input else []
  | _ => []

/-- Where a transaction that `v` reads at cut `i` comes from: an inbox by then, or a message in the
reader's view that contains it and is signed by a validator faulty by then. -/
private def Sourced {O : OutputSchema} {F : ProtocolFamily O} (rho : Model.Run F E)
    (txs : (protoOf F E).Object → List Tx) : Prop :=
  ∀ g v i, i ≤ rho.events.length → rho.point.HonestAt v (rho.cutTime i) →
    ∀ x ∈ rho.readIdx g v i,
      (∃ u t, 0 ≤ t ∧ t ≤ rho.cutTime i ∧ x ∈ rho.inbox u t) ∨
      ∃ o ∈ rho.ViewIdx v i, x ∈ txs o ∧
        ∃ u ∈ rho.faultyAt (rho.cutTime i), rho.signerOf o = some u

private theorem compiled_sourced (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E)
    (hv : rho.ExecutionValid) : Sourced rho blockTxs := by
  intro g v i hi hh x hx
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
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
  have hview := held_in_view_at S rho hn hv hi hh hX hg
  by_cases hf : rho.key X.proposer ∈ rho.faultyAt (rho.cutTime i)
  · exact .inr ⟨_, hview, (by
      change x ∈ ite (X.slot = X.slot) _ _
      rw [ite_eq_left rfl]
      exact hx), _, hf, rfl⟩
  · obtain ⟨j, hj, t, hse, ho⟩ := rho.signed_seen_released hv hi hview hf rfl
    have hin := released_item_payload hv ⟨j, hse, ho⟩
    change X.input = _ at hin
    change x ∈ decodeTxs X.input at hx
    rw [hin, decode_encodeTxs] at hx
    exact .inl (rho.inbox_of_mempool hv.toStructuralValid hi hj hse hx)

/-- **Nodes invent no transaction** (`AlwaysRun.noneInvented`), for any quorum rule. -/
theorem goldilocks_noneInvented (S : Setup) (rho : Model.Run (goldilocksFamily S) E)
    (hs : rho.StructuralValid) :
    (∀ c g, schema.output c = some g → ∀ v i, i ≤ rho.events.length →
      rho.point.HonestAt v (rho.cutTime i) → ∀ x ∈ rho.readIdx g v i,
        (∃ u t, 0 ≤ t ∧ t ≤ rho.cutTime i ∧ x ∈ rho.inbox u t) ∨
        ∃ o ∈ rho.ViewIdx v i, x ∈ goldilocksTxs S (pubOf E) o ∧
          ∃ u ∈ rho.faultyAt (rho.cutTime i), rho.signerOf o = some u) ∨
      rho.Forgery ∨ rho.HashCollision := by
  by_cases hf : rho.Forgery
  · exact .inr (.inl hf)
  have h : ∀ F : ProtocolFamily schema, F = compiled (goldilocks S) →
      ∀ txs : (protoOf F E).Object → List Tx,
        HEq txs (blockTxs : (protoOf (compiled (goldilocks S)) E).Object → List Tx) →
          ∀ rho : Model.Run F E, rho.ExecutionValid → Sourced rho txs := by
    rintro _ rfl _ ht rho hv
    cases ht
    exact compiled_sourced S rho hv
  have e : goldilocksTxs S (pubOf E) = blockTxs := by
    funext o
    obtain ⟨⟨k, r⟩ | _, msg | _, carried⟩ := o
    · cases r <;> rfl
    · cases r <;> rfl
    all_goals rfl
  exact .inl fun _ g _ v i hi hh x hx =>
    h _ (goldilocksFamily_eq S) _ (heq_of_eq e) rho ⟨hs, hf⟩ g v i hi hh x hx

end Consensus.Goldilocks
end
