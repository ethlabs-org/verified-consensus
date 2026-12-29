module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Growing.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Heights
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Catch-up projection from trace facts

The projection uses only acceptance adjacency, finalized ancestry and frame agreement;
it does not require the stock node's transition law.
-/

namespace Consensus.Goldilocks

variable {P : Params} {A : NodeAC P} {tr : RunTrace A}
  {H : Time → Set (Fin P.n)} {g κ : Time}

/-- Project relay using only paired acceptance cuts and the actual reader frame. -/
theorem acRelayAt_of_trace (ha : Antitone H) (hm : Monotone tr.time)
    (hprev : ∀ {y i} {ℓ : ACLabel A} {B : A.Blk}, y ∈ H (tr.time i) →
      tr.CallAt y i (.ac ℓ) → ℓ.call = .block B →
      ∃ q, i = q + 1 ∧ tr.AcceptAt y q B ∧ tr.time q = tr.time i)
    (hnext : ∀ {y i B}, y ∈ H (tr.time i) → tr.AcceptAt y i B →
      ∃ ℓ : ACLabel A, tr.CallAt y (i + 1) (.ac ℓ) ∧ ℓ.call = .block B ∧
        tr.time (i + 1) = tr.time i)
    (hframe : ∀ {y i ℓ}, y ∈ H (tr.time i) → tr.projAC.CallAt y i ℓ →
      ℓ.frame.F = (tr.state y i).fg.F)
    {x y : Fin P.n} {i j : Nat} {B : A.Blk} {ℓ : ACLabel A} {σ : Time}
    (hx : x ∈ H (tr.time i)) (hacc : tr.projAC.AcceptAt x i B)
    (hy : y ∈ H (tr.time j)) (hc : tr.projAC.CallAt y j ℓ)
    (hanc : Anc (tr.HonestBlocksAt H) ℓ.frame.F B)
    (relay : ∀ k, tr.time k = tr.time i → x ∈ H (tr.time k) → tr.AcceptAt x k B →
      tr.IsCall y j → Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F B →
      tr.BlockAcceptedBy y j σ B) :
    ∃ k ≤ j, tr.projAC.AcceptAt y k B ∧ tr.time k < tr.projAC.deadline y k σ := by
  obtain ⟨ℓ₀, hc₀, hb⟩ := hacc
  obtain ⟨q, _, hq, ht⟩ := hprev hx (Compose.projAC_callAt.mp hc₀) hb
  exact Compose.acRelay_of_acceptNext hc
    (relay q ht (ht ▸ hx) hq ⟨_, Compose.projAC_callAt.mp hc⟩ (hframe hy hc ▸ hanc))
    (fun _ hkj => hnext (ha (hm hkj) hy))

end Consensus.Goldilocks

end
