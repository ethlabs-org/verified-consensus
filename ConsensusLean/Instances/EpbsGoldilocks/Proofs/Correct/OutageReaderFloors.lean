module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Prefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Lemmas.Model.Laws

/-! # The outage reader's finalized floors

At every cut up to an honest cut, the reader's finalized PENDING node is comparable with a node
above genesis: the finalized block of the later cut is genesis or the entry of an honest
attestation, comparable with the node by the live-fast compatibility
(`outage_cache_pending_compatible`), and earlier finalized blocks lie below it
(`finalized_pending_runExtends`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **The outage reader's finalized floors.** At every cut up to an honest cut `k`, the reader's
finalized PENDING node is comparable with `a`, given the live-fast compatibility of `a` at `k`. -/
theorem outage_reader_floors {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    (hfail : FaultyShort r) {a : Node} (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    {y : V} {k : Nat} (hk : HonestCut r y k) (locks : OutageLiveFastCompatible r a k) {i : Nat}
    (hik : i ≤ k) : CompatibleNodes r a ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ := by
  have hik' := finalized_pending_runExtends clean.1 clean.2 hik hk
  have floor : CompatibleNodes r a ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ := by
    by_cases hg : (Reads.atCut r y k).node.fg.F.root = ep.genesisRoot
    · exact Or.inr (hg ▸ genesis)
    · exact outage_cache_pending_compatible clean hfail hk locks (Or.inr rfl) hg
  exact floor.elim (fun h => run_extends_total clean h hik') fun h => Or.inr (hik'.trans h)

end Consensus.EpbsGoldilocks.Correct

end
