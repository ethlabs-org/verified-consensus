module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LockKeepGlobal
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockFloorStep
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees

public section

/-! # Goldilocks: every honest node keeps a lock above `B₀` over an interval

The floor form of global lock keeping. The invariant is "each honest
`x` holds a lock of slot `js x`, with expiry at least `m`, on a block `⪰ B₀` of its frame's tree"
(`FloorAt`). The lock may move (`live_locks` to its viable ancestor, `unlock` to its unlock
target); it stays `⪰ B₀` when `B₀` is its own viable ancestor and `unlock` keeps `B₀`
(`AC.exists_step_locks_floor`). The moved lock keeps its slot and expiry, so the premise
`slot(t_j) ≤ m` bounds the interval.
The frame changes between cuts: the honest tree only grows, so a block `⪰ B₀` stays in the
frame's tree and `⪰ B₀` when `B₀` stays in the tree (`floor_frame_transport`). The vote
condition of `UnlockKeeps` for `B₀` holds because each honest cast reads its own floor
lock, a live lock block `⪰ B₀` (`AC.exists_readPoint_liveLockBlocks_floor`). -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- The floor at node `y`, cut `i`: a lock of slot `j` and expiry at least `m` on a block `⪰ B₀`
of the frame's tree. -/
abbrev FloorAt (tr : GoldilocksTrace sp) (y : Fin sp.n) (i : Nat)
    (B₀ : AC.Blk sp.n (List (FG.Att sp.n))) (j m : Nat) : Prop :=
  ∃ l ∈ (tr.state y i).ac.locks, l.slot = j ∧ m ≤ l.expiry ∧
    ∃ B ∈ (tr.state y i).fg.toFrame.tree, B.root = l.block ∧ (tr.state y i).fg.toFrame.Anc B₀ B

/-- **A block above `B₀` stays above `B₀` in a later frame** that still holds `B₀`. -/
theorem floor_frame_transport {ini} (hrun : GoldilocksRun proposer dg H tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {i i' : Nat} (hii' : i ≤ i') {B₀ B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB0 : B₀ ∈ (tr.state y i').fg.toFrame.tree) (hB : B ∈ (tr.state y i).fg.toFrame.tree)
    (h : (tr.state y i).fg.toFrame.Anc B₀ B) :
    B ∈ (tr.state y i').fg.toFrame.tree ∧ (tr.state y i').fg.toFrame.Anc B₀ B := by
  have hsub := tree_mono hrun.toLocalRun hy hii'
  have h1 : Anc (tr.state y i').fg.tree B₀ B := (h.mono fun X hX => hX.1).mono hsub
  exact ⟨⟨hsub hB.1, hB0.2.trans h1⟩, Anc.restrict hB0.2 h1⟩

end Consensus.Goldilocks.Compose

end
