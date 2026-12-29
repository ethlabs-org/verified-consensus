module
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkFacts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Client
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.RecordsCore
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Heights
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Replay
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame

public section

/-! # Goldilocks Healing: replay finality enters the cache

Successful acceptance puts the carrier's replay-finalized block below the actual cache when
certificates agree (`accepted_finality_cached`), with no reset, time or height
bound. The growing G1.9 (b) (`Healing.Growing.cache_acceptance`) reads it on the
static prefix of the run. -/

namespace Consensus.Goldilocks.Healing

/-- An honest acceptance caches its carrier's replay-finalized block. Unlike the claims' HR.5,
this needs neither a reset nor a lower bound on time or height: replay safety compares the old
cache with the target, and the advancing case is `accepted_replay_finalized_cached`. -/
theorem accepted_finality_cached {P : Params} {ACP : Type} {acp₀ : ACP}
    {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}
    (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H)
    (hA : ∀ i j, (tr.store y i).CertsAgreeWith (tr.store y j)) {k : Nat} {B X : NodeBlock P ACP}
    (ha : tr.AcceptAt y k B) (hX : X ∈ (tr.store y (k + 1)).tree)
    (hXr : X.root = ((tr.store y (k + 1)).σ B.root).F) :
    (tr.store y (k + 1)).Anc X (tr.store y (k + 1)).F := by
  have hpost := Goldilocks.Store.store_reachable hr hy (k + 1)
  have hB : B ∈ (tr.store y (k + 1)).tree := by
    rw [(Goldilocks.Store.tree_grows _ _ _ _
      (Goldilocks.Store.store_reachable hr hy k)).1 _ _
      (Goldilocks.Store.accept_onBlock hr hy ha)]
    exact Set.mem_insert _ _
  have hcompat := ProtocolBlocks.finalized_compatible hpost
    (Goldilocks.Store.store_reachable hr hy k) hr.coherent (hr.tree_subset y hy _)
    (hr.tree_subset y hy _) (hA _ _) (hA _ _) hB hX hXr
  have hout : Anc U X (tr.store y (k + 1)).F := by
    rcases hcompat with hXF | hFX
    · have hm := (Goldilocks.Store.finalized_monotone _ _ _).1 _ _
        (Goldilocks.Store.accept_onBlock hr hy ha)
      exact hXF.trans (hm.mono (hr.tree_subset y hy (k + 1)))
    · exact ProtocolBlocks.accepted_replay_finalized_cached hr hy (hA _ _) ha hX hXr hFX
  exact Goldilocks.Store.anc_of_U hr hy hout
    (Goldilocks.Store.cache_invariants _ _ _ _ hpost).1

end Consensus.Goldilocks.Healing

end
