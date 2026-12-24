module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The reader's domain on the path to a node compatible with every confirmation

At an honest cut `j`, let `b` be a node above the start that is compatible with every node confirmed
from the start on. Then every beacon edge `B → C` of the frame on the path to `b` is in the viable
tree at both ends (`walkPath_viable`), since `b`'s beacon has a viable head above it
(`SleepyFrom.viable_atCut`). So the walk's domain holds `⟨C, PENDING⟩` and `⟨B, st⟩`
(`walkPath_domain`): on a FULL edge the reader holds `B`'s envelope and sample, which admitting `C`
into its store required (`regular_full_line_ready`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- **The path to a node compatible with every confirmation is in the viable tree.** -/
theorem walkPath_viable (sleepy : SleepyFrom r s₀) {y : V} {j : Nat} (hj : HonestCut r y j)
    {b : Node} (hP : ∀ c, EventFrom r s₀ j c → CompatibleNodes r c b)
    (hb : RunExtends r s₀.node b) :
    let Φ := Goldilocks.Node.frame (Reads.atCut r y j).node
    ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st → Extends Φ ⟨C.root, .pending⟩ b →
      B ∈ Φ.viableTree Φ.tree ∧ C ∈ Φ.viableTree Φ.tree := by
  intro Φ B hB C hC st hbind hCb
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree :=
    (Goldilocks.Store.accepted_tree _ _ _ _ (AC.nodeChain_iff.mp
      (Family.nodeChain_atCut r y j)).1).2.1.1.mono fun _ h => h.1
  obtain ⟨X, hX, hXr, hCX⟩ := anc_of_extends hinj hC hCb
  obtain ⟨-, -, W, hW, hWv, hXW⟩ := sleepy.viable_atCut hj hX hXr hP hb
  have hBC : Φ.Anc B C := .single ⟨hB, hC, hbind.1⟩
  exact ⟨⟨hB, Goldilocks.Anc.restrict .refl hB.2, W, hW, hWv, (hBC.trans hCX).trans hXW⟩,
    ⟨hC, Goldilocks.Anc.restrict .refl hC.2, W, hW, hWv, hCX.trans hXW⟩⟩

/-- **The reader's domain on the path to `b`** (the `hdom` premise of `walkSteps_of_majority`). -/
theorem walkPath_domain (sleepy : SleepyFrom r s₀) {y : V} {j : Nat} (hj : HonestCut r y j)
    {b : Node} (hP : ∀ c, EventFrom r s₀ j c → CompatibleNodes r c b)
    (hb : RunExtends r s₀.node b) (a : Node) :
    let L := Reads.atCut r y j
    let Φ := Goldilocks.Node.frame L.node
    ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st → Extends Φ ⟨C.root, .pending⟩ b →
      Extends Φ a ⟨B.root, st⟩ → AC.domain (Family.params L) L.node.ac Φ Φ.tree ⟨B.root, st⟩ ∧
        AC.domain (Family.params L) L.node.ac Φ Φ.tree ⟨C.root, .pending⟩ := by
  intro L Φ B hB C hC st hbind hCb haB
  obtain ⟨hBv, hCv⟩ := walkPath_viable sleepy hj hP hb B hB C hC st hbind hCb
  refine ⟨⟨B, hBv, rfl, Or.inr ⟨fun hf => ?_, Or.inr ⟨C, hCv, hbind⟩⟩⟩, ⟨C, hCv, rfl, Or.inl rfl⟩⟩
  change st = .full at hf
  subst hf
  exact regular_full_line_ready sleepy.clean.1 hj.1 C B hB
    (Relation.ReflTransGen.single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩)

end Consensus.EpbsGoldilocks

end
