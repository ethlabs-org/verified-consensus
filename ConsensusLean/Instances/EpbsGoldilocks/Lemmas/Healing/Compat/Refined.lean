module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Lemmas.Model.Laws

/-! # Post-heal honest sources are comparable at the refined level

The joint induction (Joint.lean) carries honest fast locks at the beacon level only: a later honest
ballot's target beacon descends from the lock's beacon. That admits a FULL source and an EMPTY
source of one beacon, which `CompatibleNodes` (status-strict `RunExtends`) rejects. This file
refines the comparison to nodes, for a source family `Q` (read "`l` is an effective source held by
event `n`": an authenticated writer, its target the post-`live`/post-`unlock` lock target or a
recorded regular result, with its slot). Every member needs a counted honest ballot
(`RefinedCountedBefore`), so a bare finalized `⟨F, PENDING⟩` fallback without a backing writer is
not a member; such floors are compared separately, as stock does
(Goldilocks/Lemmas/Growing/Obligations/Healthy/CurrentSources.lean:114-150).

The stock comparison of record sources (Goldilocks/Lemmas/Growing/Obligations/Healthy/
CurrentSources.lean:126-150, `clean_sources_compatible_at`) compares two authenticated sources and
then their tips. Here, as there, two sources of slots `s ≤ s'` are compared through a counted
honest ballot `c` of the later one: `c` lies above both, and two ancestors of one node are
comparable (`extends_total`, Batch/Refined.lean:68-71).

* `s = s'`: `RefinedSameSlot` (optimistic (a′) quorums of one slot cannot split FULL/EMPTY; regular
  majorities over shared resolved supporters cannot conflict).
* `s < s'`, the earlier source at PENDING: the beacon carry (Joint.lean) puts `c`'s beacon above the
  source's beacon, and each honest beacon child binds a status (`honestChildBinds`, proved in
  ChildBinds.lean), so the beacon chain is a refined chain from the PENDING node.
* `s < s'`, the earlier source at FULL or EMPTY: `StatusCarried`. It is required only of a counted
  ballot of a later source, already above the earlier source's beacon, not of every later honest
  ballot and not of a raw lock: a status split before the next child counts at
  PENDING, so
  an effective FULL or EMPTY source is backed by a quorum of resolved ballots of that status. It is
  the node-level form of stock's carry (Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:
  136-138) and does not follow from `DrainedFrom` alone: without sample service an honest voter
  lacking the payload sample leaves FULL out of its domain and votes EMPTY above a FULL lock. Its
  discharge needs sample service (`relayed_of_valid`) and the FULL line staying in the voters'
  domain.

The consumer form takes any node below an effective source, so the read-time clipping of a source to
an ancestor (`AC.live`, the `⟨F, PENDING⟩` fallback) needs no separate case. -/

public section

namespace Consensus.EpbsGoldilocks

open FGProjection.RunCuts (HeldBlocks)

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-! ### Refined ancestry among the honest blocks -/

/-! ### Named inputs (refined) -/

/-- **Named input: honest beacon children bind a status.** Every honest block whose parent is an
honest block binds FULL or EMPTY to it (`ChildBinds`; the header's `parentPayload` is the parent's
bid digest or `none`). -/
def HonestChildBinds (r : (epbsSystem ep V).Run) : Prop :=
  ∀ B ∈ HonestBlocks r, ∀ C ∈ HonestBlocks r, C.parent = some B.root →
    ChildBinds B C .full ∨ ChildBinds B C .empty

theorem honestChildBinds_iff : HonestChildBinds r ↔
    ∀ B ∈ HonestBlocks r, ∀ C ∈ HonestBlocks r, C.parent = some B.root →
      ChildBinds B C .full ∨ ChildBinds B C .empty := Iff.rfl

/-- `HonestChildBinds` holds in every clean run (ChildBinds.lean: item admission checks the
header's `parentPayload` against the stored parent). -/
theorem honestChildBinds (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r) :
    HonestChildBinds r :=
  honestChildBinds_of_run hv hnc

/-! ### From the refined inputs to the beacon inputs -/

/-! ### PENDING sources from beacon ancestry -/

/-! ### Sources are comparable -/

end Consensus.EpbsGoldilocks

end
