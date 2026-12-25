module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.SlowLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.HonestBallots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The reader's locks of recent slots are on the candidate's line

Obligation O1 of G4(b), slots `s` and later. At a cut before the regular read of slot `s`
(`ts(s+1) + 2Δ`), an honest reader holds no slow lock of slot `s` or later (`SlowLocks`), and
each of its fast locks of such a slot has a counted ballot of its slot above its target, signed
by a seat honest at the horizon (`refinedCountedBefore_of_run_horizon`). When every ballot of
slots `s` and later emitted before the cut by such a signer is comparable with the candidate `b`,
so is the lock's target: below a ballot above `b` it is a second ancestor of that ballot, and
below a ballot below `b` it is below `b`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Comparability with `b` passes down a refined extension. -/
theorem nodesComparable_below (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {b x y : Node} (hy : NodesComparable r b y)
    (hxy : RunExtends r x y) : NodesComparable r b x := by
  rcases nodesComparable_iff.mp hy with h | h
  · exact nodesComparable_of_common hv hnc h hxy
  · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans hxy h))

/-- A later honest cast is of a slot at least as late. -/
theorem emittedAt_slot_mono (hv : (epbsSystem ep V).Valid r) {c a : HeadVote (Fintype.card V)}
    {jc j : Nat} (hc : EmittedAt r c jc) (ha : EmittedAt r a j) (hjc : jc ≤ j) :
    c.slot ≤ a.slot := by
  by_contra h
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hsl : ((a.slot + 1 : Nat) : Int) ≤ c.slot := by exact_mod_cast Nat.lt_of_not_le h
  have h₁ := mul_le_mul_of_nonneg_left hsl (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
  have h₂ := (emittedAt_time hv hc).1.trans
    (cutTime_le hv (Nat.succ_le_succ hjc) (emittedAt_lt_length hv ha))
  have h₃ := (emittedAt_time hv ha).2
  push_cast at h₁
  linarith

/-- **A fast lock of a recent slot is on the candidate's line.** -/
private theorem fastLock_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {s : Nat} (hF : CommitteeHonestHalf r s) {b : Node}
    {v : V} {n : Nat}
    (hLine : ∀ a j, j < n → EmittedAt r a j →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.signer ∈ r.2.sel (.c1 a.slot) →
      s ≤ a.slot → NodesComparable r b a.target)
    (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks) (hf : l.fast = true)
    (hs : s ≤ l.slot) : NodesComparable r b l.target := by
  have hJ : JointLock r s l n := jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr
    ⟨hn, v, hvn, hl, hf, hs⟩))
  obtain ⟨-, a, j, hj, ha, has, hext, hah, hseat⟩ :=
    refinedCountedBefore_of_run_horizon hv hF l n hJ
  exact nodesComparable_below hv hnc (hLine a j hj ha hah (has ▸ hseat) (has ▸ hs)) hext

/-- **Every lock of a recent slot is on the candidate's line**, at a cut of an honest reader
whose ticks and deliveries before it are all before the regular read `ts(s+1) + 2Δ`. -/
theorem recentLock_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {s : Nat} (hF : CommitteeHonestHalf r s) {b : Node}
    {v : V} {n : Nat}
    (hLine : ∀ a j, j < n → EmittedAt r a j →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.signer ∈ r.2.sel (.c1 a.slot) →
      s ≤ a.slot → NodesComparable r b a.target)
    (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hT : ∀ j < n, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)
    {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks) (hs : s ≤ l.slot) :
    NodesComparable r b l.target := by
  cases hf : l.fast with
  | true => exact fastLock_comparable hv hnc hF hLine hn hvn hl hf hs
  | false =>
    have := AC.slowBelow_iff.mp (Family.slowBelow_atCut r hv v hn s hT) l hl hf
    omega

/-- **An honest ballot of a Healthy batch's slot names the candidate's root.** A ballot of slot
`b.slot` emitted by a seat honest at the horizon is that seat's prompt HEAD (`PromptHeads`, one
emission per honest seat and slot), whose target is above `⟨b, PENDING⟩` in a frame without later
blocks. -/
theorem healthyBallot_root (hValid : (epbsSystem ep V).Valid r) {b : Beacon (Fintype.card V)}
    {requireArrival : Bool} {den : Nat}
    (h : HealthyBatch ep r b.slot den ⟨b.root, .pending⟩ requireArrival)
    (hH : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hFrame : ∀ (w : V) i, ∀ q ∈ Reads.talliesAt r w i, q.kind = .voter →
      (∃ a : HeadVote (Fintype.card V), q.emittedHead = some a ∧ a.slot = b.slot ∧
        Extends q.frame ⟨b.root, .pending⟩ a.target) →
      r.2.point.HonestAt w q.time →
      (∀ B ∈ q.frame.tree, 4 * r.1.ΔAC * B.slot ≤ q.time) ∧
        Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) q.frame.tree ∧ b ∈ q.frame.tree)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hah : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon)
    (hseat : a.signer ∈ r.2.sel (.c1 b.slot)) (has : a.slot = b.slot) :
    a.target.root = b.root := by
  have honT : r.2.point.HonestAt (r.2.key a.signer) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) :=
    fun hf => hah (r.2.point.faultyAt_mono hH hf)
  obtain ⟨i, u, o, a', -, hu, -, -, -, -, hka, has', q, hq, hkind, hem, hqu, hext, -⟩ :=
    h.2 a.signer hseat honT
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hqh : r.2.point.HonestAt (r.2.key a.signer) q.time := by
    rw [hqu]
    exact fun hf => hah (r.2.point.faultyAt_mono (by linarith) hf)
  obtain rfl : a = a' := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hValid) a a' j i ha
    (emittedAt_iff.mpr ⟨q, hka ▸ hq, hem, hka ▸ hqh⟩) hka.symm (has.trans has'.symm)
  obtain ⟨hSlots, hRoot, hb⟩ := hFrame _ i q hq hkind ⟨a, hem, has, hext⟩ hqh
  obtain ⟨Y, hY, hYr⟩ := root_of_extends ⟨b, hb, rfl⟩ hext
  refine root_eq_of_extends_slot hRoot hb hext hY hYr ?_
  by_contra hlt
  have h₁ := hqu ▸ hSlots Y hY
  have h₂ : ((b.slot + 1 : Nat) : Int) ≤ Y.slot := by exact_mod_cast Nat.lt_of_not_le hlt
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
  push_cast at h₃
  linarith

end Consensus.EpbsGoldilocks

end
