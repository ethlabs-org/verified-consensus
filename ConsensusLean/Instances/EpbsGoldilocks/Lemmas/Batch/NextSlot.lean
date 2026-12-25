module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextReset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastLocksLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

/-! # Honest ballots of the candidate's slot and the next are above the candidate

G4(b) conjunct 1's ballot step (`nextSlotBallot_above_of_pending_casts`), by strong induction on the
event index: a seated, horizon-honest ballot of slot `b.slot` is above `⟨b, PENDING⟩`; one of slot
`b.slot + 1` is (`nextCast_above`), given the claim for the earlier events, which puts the high
joint locks on `b`'s line (`rootsComparable_high`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks Goldilocks.AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The candidate's next-slot line before event `j`**: every seated, horizon-honest ballot of
slot `b.slot` or `b.slot + 1` emitted before event `j` is at or above `⟨b, PENDING⟩`. -/
def NextLineBefore (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) (j : Nat) : Prop :=
  ∀ c jc, jc < j → EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
    c.signer ∈ r.2.sel (.c1 c.slot) → b.slot ≤ c.slot → c.slot ≤ b.slot + 1 →
    RunExtends r ⟨b.root, .pending⟩ c.target

theorem nextLineBefore_iff {b : Beacon (Fintype.card V)} {j : Nat} : NextLineBefore r b j ↔
    ∀ c jc, jc < j → EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.signer ∈ r.2.sel (.c1 c.slot) → b.slot ≤ c.slot → c.slot ≤ b.slot + 1 →
      RunExtends r ⟨b.root, .pending⟩ c.target := Iff.rfl

/-- **An honest ballot emitted at an event before the start of slot `c + 1` has slot at most
`c`**: the cast is in its slot (`head_cast_sends`). -/
theorem emittedAt_slot_le (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (ha : EmittedAt r a j) {c : Nat}
    (hj : evtTime r j < 4 * r.1.ΔAC * (c + 1 : Nat)) : a.slot ≤ c := by
  obtain ⟨q, hq, hem, -⟩ := emittedAt_iff.mp ha
  obtain ⟨-, -, hlo, -⟩ := head_cast_sends hv hq hem
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  by_contra h
  have : ((c + 1 : Nat) : Int) ≤ a.slot := by exact_mod_cast (by omega : c + 1 ≤ a.slot)
  have := mul_le_mul_of_nonneg_left this (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
  linarith

open Classical in
/-- **The pre-cast locks of an honest next-slot cast are on the candidate's line**
(`castLocks_comparable_from` with the claim for the earlier events, `NextLineBefore`). -/
theorem castLocks_comparable (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {b : Beacon (Fintype.card V)} (hF : CommitteeHonestHalf r b.slot)
    {v : V} {j : Nat} (hjl : j < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hhs : h.slot = b.slot + 1)
    (hsig : r.2.key h.signer = v) (IH : NextLineBefore r b j)
    (hOpt : ∀ q' ∈ Reads.talliesAt r v j, q'.kind = .optimistic → b.slot ≤ q'.slot →
      2 * ((r.2.sel (.c1 q'.slot)).filter
        (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
        min (Fintype.card V) ep.headSeats)
    {A : State (Fintype.card V)}
    (hlocks : ∀ l ∈ A.locks,
      (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
        l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target) ∨
      ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
        (∃ x, Compat.Confirms (Family.params (Reads.atCut r v j)) q' x ∧
          LocalExtends (Reads.atCut r v (j + 1)) l.target x) ∧
        (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j + 1)).node.fg.tree,
          eraseBlock D = eraseBlock B) ∧
        ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads)
    (hOwn : ∀ u, (h, u) ∉ A.heads) :
    ∀ l ∈ A.locks, b.slot ≤ l.slot → NodesComparable r ⟨b.root, .pending⟩ l.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨-, -, -, hhi⟩ := head_cast_sends hv hq hh
  rw [hhs] at hhi
  push_cast at hhi
  have hjt : evtTime r j < 4 * r.1.ΔAC * (b.slot + 2 : Nat) := by push_cast; linarith
  refine castLocks_comparable_from hv hnc le_rfl hF hjl hvh hq hh hhs hsig ?_ hOpt hlocks hOwn
  exact fun a jc hjc ha hah hs hb => nodesComparable_iff.mpr (Or.inl (nextLineBefore_iff.mp IH a jc
    hjc ha hah hs hb
    (emittedAt_slot_le hv ha ((evtTime_mono hv hjc.le hjl).trans_lt hjt))))

-- `hbz` follows from `hz5`; it stays because the callers in `Lemmas/Healing` pass it.
set_option linter.unusedVariables false in
/-- **Seated, horizon-honest ballots of the candidate's slot and the next are above it, from the
slot's casts.** The Healthy batch premise enters only through what it is used
for: every horizon-honest seated ballot of slot `b.slot` names `⟨b, PENDING⟩` (`hCast`). -/
theorem nextSlotBallot_above_of_pending_casts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r rh ((g / (4 * r.1.ΔAC)).toNat + 3) g rh)
    {b : Beacon (Fintype.card V)}
    (hCast : ∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.signer ∈ r.2.sel (.c1 b.slot) → c.slot = b.slot → c.target = ⟨b.root, .pending⟩)
    (hbH : b ∈ HonestBlocks r) (hs1 : 1 ≤ b.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (b.slot - 1 : Nat))
    (hbz : 4 * r.1.ΔAC * b.slot + 3 * r.1.ΔAC ≤ z)
    {a₀ : HeadVote (Fintype.card V)} {j₀ : Nat} (ha₀ : EmittedAt r a₀ j₀)
    (ha₀z : r.2.cutTime (j₀ + 1) ≤ z) (ha₀u : u ≤ a₀.slot) (ha₀s : a₀.slot = b.slot)
    (ha₀b : a₀.target.root = b.root) (hz5 : 4 * r.1.ΔAC * b.slot + 5 * r.1.ΔAC ≤ z)
    (hVoted : LineVotedBy r b z)
    (hFs : CommitteeHonestHalf r b.slot) :
    ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → b.slot ≤ a.slot → a.slot ≤ b.slot + 1 →
      RunExtends r ⟨b.root, .pending⟩ a.target := by
  have hBase : ∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.slot = b.slot → RunExtends r ⟨b.root, .pending⟩ c.target := fun c jc hc hch hcs => by
    rw [hCast c jc hc hch (hcs ▸ emittedAt_seated hv hc) hcs]
    exact ⟨b, hbH, .refl⟩
  intro a j
  induction j using Nat.strong_induction_on generalizing a with
  | _ j ih =>
  intro ha hah _ hlo hhi
  rcases (by omega : a.slot = b.slot ∨ a.slot = b.slot + 1) with has | has
  · exact hBase a j ha hah has
  have hBal : ∀ c jc, jc < j → EmittedAt r c jc →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → b.slot ≤ c.slot →
      RunExtends r ⟨b.root, .pending⟩ c.target := fun c jc hjc hc hch hcs =>
    ih jc hjc c hc hch (emittedAt_seated hv hc) hcs (has ▸ emittedAt_slot_mono hv hc ha hjc.le)
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  have hjz : r.2.cutTime j ≤ z := by
    have h₁ := cutTime_le hv (Nat.le_succ j) hjl
    have h₂ := (emittedAt_time hv ha).2
    rw [has] at h₂
    push_cast at h₂
    exact (h₁.trans h₂).trans (by linarith)
  have hlines : ∀ l n, n ≤ j → HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) rh l n →
      RootsComparable r l.target.root b.root := fun l n hn hl =>
    rootsComparable_high hv hnc hD hbH hF hK hVoted hl (hn.trans hjl.le)
      ((cutTime_le hv hn hjl.le).trans hjz) fun c jc hc hcH hjc hcs T hT hTr =>
        Or.inr (honest_anc_of_runExtends hv hnc (hBal c jc (by omega) hc hcH hcs) hbH rfl hT hTr)
  refine nextCast_above hv hnc hD hF hK hbH hs1 le_rfl (Nat.le_succ _) (fun h => (h rfl).elim)
    (ha₀s ▸ ha₀u) hg hz5 hFs hBase ha₀ ha₀s
    (runExtends_pending_of_ballotAbove hv hnc
      (ballotAbove_iff.mpr ⟨b, hbH, rfl, b, hbH, ha₀b.symm, .refl⟩)) ha has hBal hlines nofun ?_
  intro L L' q st A hR _ hcut hHigh hslot hb hFb hCR
  obtain ⟨hAbove, hCross⟩ := castStore_lineReset_before hv hD hcut
    (honestTargetsOnLineBefore_of_lines (heldBlocks_coherent hv hnc)
      (attSourcedByLock_high hv hnc (highSourceFloor_of hv hnc hD hF)) hlines)
    hHigh hslot hR.reachable hR.bound hR.upper hR.anc (hR.state b hb) hb
  exact hCR.lineWalked_of_reset hR.reachable hb hFb hAbove hCross

end Consensus.EpbsGoldilocks

end
