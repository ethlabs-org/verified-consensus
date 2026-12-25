module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.WalkSpanDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadHeadReplay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWildcardCover
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The score view of a read after an update covers what the next slot's votes extend

A read cut `k` in the update window of slot `m` scores its output walk with the reader's
slot-`(m + 1)` HEAD view (`updateWindow_score_view`). If every honest ballot of that slot is above a
node `x`, that view has an honest majority above `x` (`read_majority`), each with a single ballot,
so it covers `x`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

open Classical in
/-- **A read in the update window of slot `m` covers a node that every honest HEAD of slot `m + 1`
extends.** -/
theorem UpdateWindow.cover {y : V} {g m k : Nat} {u : Time} (W : UpdateWindow r y g m k u)
    (h1 : updateTime r m ≤ (Reads.atCut r y k).time)
    (h2 : (Reads.atCut r y k).time < updateTime r m + 4 * r.1.ΔAC)
    (hrun : SleepyFrom r s₀) (hsvc : ACService r s₀.gst r.2.horizon) (hσ : s₀.slot ≤ m + 1)
    {x : Node} (hFg : RunExtends r ⟨(Reads.atCut r y g).node.fg.F.root, .pending⟩ x)
    (hxΦ : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root)
    (hheads : ∀ (a : HeadVote (Fintype.card V)) (j : Nat), EmittedAt r a j → a.slot = m + 1 →
      RunExtends r x a.target) : ReadWildcardCover r y k x := by
  obtain ⟨Hs, hHs, hmaj, hvote⟩ := read_majority hrun hsvc hσ W hFg hxΦ hheads
  have hcard := Finset.card_sdiff_add_card_eq_card hHs
  rw [readWildcardCover_iff]
  dsimp only
  rw [updateWindow_score_view h1 h2]
  refine ⟨Hs, ∅, by rw [Finset.card_empty]; omega, fun v hv => ?_, fun v hv hE => ?_⟩
  · obtain ⟨a, ha, hav, -, hsup, hext⟩ := hvote v hv
    exact ⟨hHs hv, Or.inr ⟨a, ha, hav, hsup, hext⟩⟩
  · obtain ⟨a, -, -, huniq, -⟩ := hvote v hv
    simp only [Finset.one_lt_card, Finset.mem_filter] at hE
    obtain ⟨b, ⟨hb, hbv⟩, c, ⟨hc, hcv⟩, hne⟩ := hE
    exact absurd ((huniq b hb hbv).trans (huniq c hc hcv).symm) hne

end Consensus.EpbsGoldilocks

end
