module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockStep
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats

/-! # Fast locks across events, with their writing reads

The run lift of `Compat.WriteStep` (LockWrite.lean), as `Compat.RMoved` (RefinedCounted.lean) lifts
`Compat.LockStep`: every fast lock of a node state `L` is a fast lock of an earlier state `P0`
moved to a refined ancestor in `L`'s store, or lies, in `L`'s store, below a node confirmed by a
tally appended since `P0` (`WMoved`). Keep steps preserve the tally suffix (LockRun.lean), so the
writing tally stays in the node's tallies. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

namespace Compat

open Goldilocks Family

/-- Fast locks of `L` moved from `P0`, or below a confirmation of a tally appended since `P0`. -/
def WMoved (r : (epbsSystem ep V).Run) (P0 L : Local ep (Model.pubOf r.1)) : Prop :=
  ∃ qs, L.node.ac.tallies = qs ++ P0.node.ac.tallies ∧
    ∀ l ∈ L.node.ac.locks,
      (∃ l₀ ∈ P0.node.ac.locks, l₀.fast = l.fast ∧ l₀.slot = l.slot ∧
        LocalExtends L l.target l₀.target) ∨
      ∃ q ∈ qs, q.slot = l.slot ∧ (q.kind = .optimistic → l.fast = true) ∧
        (∃ x, Confirms (params L) q x ∧ LocalExtends L l.target x) ∧
        (q.kind = .regular → l.fast = true → ∃ f x, LocalExtends L l.target f ∧
          Extends q.frame f x ∧ Confirms (params L) q x ∧
          (params L).committeeSize ≤ 2 * q.heads.score (Extends q.frame f) ∧
          (∃ B ∈ q.frame.tree, B.root = f.root) ∧ f ≠ ⟨(params L).genesisRoot, .pending⟩) ∧
        ∀ b ∈ q.heads.held ∪ q.heads.support, b.slot = q.slot ∧ ∃ u, (b, u) ∈ L.node.ac.heads

theorem wMoved_iff {r : (epbsSystem ep V).Run} {P0 L : Local ep (Model.pubOf r.1)} :
    WMoved r P0 L ↔ ∃ qs, L.node.ac.tallies = qs ++ P0.node.ac.tallies ∧
      ∀ l ∈ L.node.ac.locks,
        (∃ l₀ ∈ P0.node.ac.locks, l₀.fast = l.fast ∧ l₀.slot = l.slot ∧
          LocalExtends L l.target l₀.target) ∨
        ∃ q ∈ qs, q.slot = l.slot ∧ (q.kind = .optimistic → l.fast = true) ∧
          (∃ x, Confirms (params L) q x ∧ LocalExtends L l.target x) ∧
          (q.kind = .regular → l.fast = true → ∃ f x, LocalExtends L l.target f ∧
            Extends q.frame f x ∧ Confirms (params L) q x ∧
            (params L).committeeSize ≤ 2 * q.heads.score (Extends q.frame f) ∧
          (∃ B ∈ q.frame.tree, B.root = f.root) ∧ f ≠ ⟨(params L).genesisRoot, .pending⟩) ∧
          ∀ b ∈ q.heads.held ∪ q.heads.support, b.slot = q.slot ∧
            ∃ u, (b, u) ∈ L.node.ac.heads := Iff.rfl

variable {r : (epbsSystem ep V).Run} {P0 : Local ep (Model.pubOf r.1)}

theorem wMoved_refl : WMoved r P0 P0 :=
  ⟨[], rfl, fun l hl => Or.inl ⟨l, hl, rfl, rfl, .refl _⟩⟩

theorem WMoved.grow {L U : Local ep (Model.pubOf r.1)} (h : WMoved r P0 L)
    (htal : ∃ qs, U.node.ac.tallies = qs ++ L.node.ac.tallies)
    (hl : U.node.ac.locks = L.node.ac.locks) (ht : L.node.fg.tree ⊆ U.node.fg.tree)
    (hh : L.node.ac.heads ⊆ U.node.ac.heads) : WMoved r P0 U := by
  obtain ⟨qs, hqs, hS⟩ := h
  obtain ⟨qs', hqs'⟩ := htal
  refine ⟨qs' ++ qs, by rw [hqs', hqs, List.append_assoc], fun l hlU => ?_⟩
  rcases hS l (hl ▸ hlU) with ⟨l₀, h₀, hf₀, hs₀, hx⟩ |
      ⟨q, hq, hqs, hko, ⟨x, hc, hx⟩, hfw, hheld⟩
  · exact Or.inl ⟨l₀, h₀, hf₀, hs₀, hx.mono ht⟩
  · refine Or.inr ⟨q, List.mem_append_right _ hq, hqs, hko, ⟨x, hc, hx.mono ht⟩,
      fun hk hf => ?_, fun b hb => ?_⟩
    · obtain ⟨f, x', hf', hfx, hc', hsc, hfB, hfg⟩ := hfw hk hf
      exact ⟨f, x', hf'.mono ht, hfx, hc', hsc, hfB, hfg⟩
    obtain ⟨hbs, u, hu⟩ := hheld b hb
    exact ⟨hbs, u, hh hu⟩

theorem WMoved.writeStep {L U : Local ep (Model.pubOf r.1)} (h : WMoved r P0 L)
    (hf : U.node.fg = L.node.fg)
    (hs : WriteStep (sp := params L) (eraseFrame (Goldilocks.Node.frame L.node)) L.node.ac
      U.node.ac) : WMoved r P0 U := by
  obtain ⟨qs, hqs, hS⟩ := h
  obtain ⟨hhs, qs', hqs', hstep⟩ := writeStep_iff.mp hs
  have conv : ∀ {x y : Node}, Extends (eraseFrame (Goldilocks.Node.frame L.node)) x y →
      LocalExtends U x y := fun hxy => (LocalExtends.of_erase hxy).congr hf
  have back : ∀ {x y : Node}, LocalExtends L x y → LocalExtends U x y := fun hxy => hxy.congr hf
  refine ⟨qs' ++ qs, by rw [hqs', hqs, List.append_assoc], fun l hl => ?_⟩
  rcases hstep l hl with ⟨l₁, h₁, hf₁, hs₁, hx₁, -⟩ | ⟨q, hq, hqΦ, hqs₁, hko, hw, hfw, hheld⟩
  · rcases hS l₁ h₁ with ⟨l₀, h₀, hf₀, hs₀, hx₀⟩ |
        ⟨q, hq, hqs₀, hko, ⟨x, hc, hx⟩, hfw, hheld⟩
    · exact Or.inl ⟨l₀, h₀, hf₀.trans hf₁, hs₀.trans hs₁, (conv hx₁).trans (back hx₀)⟩
    · refine Or.inr ⟨q, List.mem_append_right _ hq, hqs₀.trans hs₁,
        fun hk => hf₁ ▸ hko hk, ⟨x, hc, (conv hx₁).trans (back hx)⟩, fun hk hf => ?_,
        fun b hb => ?_⟩
      · obtain ⟨f, x', hf', hfx, hc', hsc, hfB, hfg⟩ := hfw hk (hf₁.trans hf)
        exact ⟨f, x', (conv hx₁).trans (back hf'), hfx, hc', hsc, hfB, hfg⟩
      obtain ⟨hbs, u, hu⟩ := hheld b hb
      exact ⟨hbs, u, hhs hu⟩
  · obtain ⟨x, hx, hc⟩ := writes_iff.mp hw
    refine Or.inr ⟨q, List.mem_append_left _ hq, hqs₁, hko, ⟨x, hc, conv (hqΦ ▸ hx)⟩,
      fun hk hf => ?_, hheld⟩
    obtain ⟨f, x', hf', hfx, hc', hsc, hfB, hfg⟩ := fastWrites_iff.mp (hfw hk hf)
    exact ⟨f, x', conv (hqΦ ▸ hf'), hfx, hc', hsc, hfB, hfg⟩

/-- **`WMoved` lifts through node events.** -/
theorem wMoved_step (r : (epbsSystem ep V).Run) (P0 : Local ep (Model.pubOf r.1))
    (ok : Wire.Object (Model.pubOf r.1).n → Prop) (G : Time → Prop) :
    NodeStepOn ok G (WMoved r P0) := by
  refine nodeStepOn_of_grow (fun L U hq hq' hl hh ht => hq.grow hq' hl ht (by rw [hh]))
    fun L t c hc hn _ hq => ?_
  obtain ⟨-, hb, -, -⟩ := AC.nodeChain_iff.mp hn
  exact hq.writeStep rfl (writeStep_step (AC.erase_anchored hb) rfl L.node.ac L.key c hc)

end Compat

variable {r : (epbsSystem ep V).Run}

/-- **One event's fast locks with their writing reads.** -/
theorem wMoved_atCut_succ (v : V) {j : Nat} :
    Compat.WMoved r (Reads.atCut r v j) (Reads.atCut r v (j + 1)) := by
  by_cases hr : ∃ t, r.2.events[j]? = some (.restart v t)
  · obtain ⟨t, he⟩ := hr
    obtain ⟨-, hn⟩ := Compat.atCut_succ_restart he
    refine ⟨[], by rw [hn]; rfl, fun l hl => ?_⟩
    rw [hn] at hl
    exact Or.inl ⟨l, hl, rfl, rfl, .refl _⟩
  · exact Family.nodeStepOn_succ r (Compat.wMoved_step r _ _ (fun _ => True)) v j
      (fun _ _ _ _ => ⟨trivial, trivial⟩) (fun t h => hr ⟨t, h⟩) Compat.wMoved_refl

/-- The ballots a read recorded by `v` at event `j` holds or supports are of its slot and in
`v`'s pool after the event. -/
def ReadPooled (r : (epbsSystem ep V).Run) (v : V) (j : Nat) (q : Tally (Fintype.card V)) :
    Prop :=
  ∀ b ∈ q.heads.held ∪ q.heads.support, b.slot = q.slot ∧
    ∃ u, (b, u) ∈ (Reads.atCut r v (j + 1)).node.ac.heads

theorem readPooled_iff {v : V} {j : Nat} {q : Tally (Fintype.card V)} : ReadPooled r v j q ↔
    ∀ b ∈ q.heads.held ∪ q.heads.support, b.slot = q.slot ∧
      ∃ u, (b, u) ∈ (Reads.atCut r v (j + 1)).node.ac.heads := Iff.rfl

end Consensus.EpbsGoldilocks

end
