module
public import ConsensusLean.Milestones.SysOf
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.ReadSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Model.Invented
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Shape.Payload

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
  obtain ⟨hn, X, hview, hx⟩ := read_source S rho hv hi hh hx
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
