module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Height
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignedRows
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The held height under any quorum rule

`FaultyFail` on the FG projection of an ePBS run gives each certificate a row that its signer signed
while honest. A signer honest at the signing cannot sign above `heldHeight` by the reset cut, so the
row is signed after it. The signer may turn faulty later, also before the reset cut's relay ends. -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Model Family FGProjection FGProjection.RunCuts FGProjection.Calls

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

variable {r : (epbsSystem ep V).Run} {g : Time}

/-- A signing in the FG projection of the run is one in the run's log, at the same event. -/
private theorem signAt_of_trace (hn : 0 < (pubOf r.1).n) {v : Fin (Fintype.card V)} {i : Nat}
    {a : FG.Att (Fintype.card V)} (hs : (runTrace r.2 hn).SignAt v i a) :
    ∃ e k, i = offs r.2 hn e + k ∧ k < (calls r.2 hn e).length ∧ e < r.2.events.length ∧
      (runTrace r.2 hn).time i = evTime r.2 e ∧ SignAt r (r.2.key v) e a := by
  obtain ⟨src, hnode, hl⟩ := hs
  rcases hc : (cuts r.2 hn)[i]? with _ | ⟨e, k, ℓ⟩
  · rw [label_none hc] at hl; cases hl
  obtain ⟨he, hk, hi, hℓ⟩ := cuts_inv r.2 hn hc
  dsimp only at he hk hi hℓ
  have hlab : ℓ = .attest src (some a) := by
    rw [label_of hc] at hl
    exact Cut.fg.inj (Option.some.inj hl)
  refine ⟨e, k, hi, hk, he, time_of hc, ?_⟩
  obtain ⟨ev, hev⟩ : ∃ ev, r.2.events[e]? = some ev := ⟨_, List.getElem?_eq_getElem he⟩
  have hv : r.2.key v = ev.node := by
    have h : r.2.ownKey ev.node = v := by
      rw [← evNode_of r.2 hn hev, ← node_of hc]; exact hnode
    rw [← h]; exact r.2.key.apply_symm_apply _
  have hmem : FGLabel.attest src (some a) ∈ eventCalls r.2 hn (r.2.stateBefore e) ev := by
    have h := List.getElem_mem hk
    rw [← hℓ, hlab, calls_of r.2 hn hev] at h
    exact h
  rw [hv]
  cases ev with
  | restart u t => rw [eventCalls_restart] at hmem; cases hmem
  | deliver u o t =>
    rw [eventCalls_deliver] at hmem
    exact (noAttest_iff.1 (deliverCalls_noAttest r.2 hn _ u o t) _ _ hmem).elim
  | tick u t =>
    rw [eventCalls_tick] at hmem
    obtain ⟨haw, hsel, pre, post, hds, hA⟩ := attest_of_mem_tickCalls r.2 hn _ u t hmem
    exact signAt_of_attestsAt hev haw hsel hds (attestsAt_iff.2 (actCalls_attest_some hn _ hA))

/-- **The held height under any quorum rule**: `FaultyFail` through `b`, and one node honest at the
reset cut. -/
theorem resetBound_heldHeight (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) (hn : 0 < (pubOf r.1).n) {b : Time}
    (hfail : FaultyFail (runTrace r.2 hn) (honestAt r.2) b)
    (hne : ∃ v, r.2.point.HonestAt v (resetCut r g)) :
    ResetBound r g (heldHeight r g) b where
  attained := heldHeight_attained hne
  held := heldBelow_iff.2 fun _ hx => hmax_le_heldHeight resetCut_nonneg le_rfl le_rfl hx
  rows := by
    have hst := storesFG_runTrace r hn
    have htime {k : Nat} (hk : k < r.2.events.length) : evtTime r k = evTime r.2 k := by
      rw [evTime_of (List.getElem?_eq_getElem hk)]
      simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hk]
    rw [lateRows_iff]
    intro y n t hnl ht0 htb hle hy
    set k := r.2.ownKey y with hkdef
    have hky : r.2.key k = y := r.2.key.apply_symm_apply y
    -- the cuts before `offs n` are those of the events before `n`
    have before {q : Nat} (hq : q < offs r.2 hn n) : ∃ e < n, (runTrace r.2 hn).time q =
        evTime r.2 e := by
      have hql : q < (cuts r.2 hn).length := by
        rw [cuts_length]; exact hq.trans_le (offs_mono r.2 hn hnl)
      have hc := List.getElem?_eq_getElem hql
      obtain ⟨-, hj, hqe, -⟩ := cuts_inv r.2 hn hc
      refine ⟨_, ?_, time_of hc⟩
      by_contra! hge
      have := offs_mono r.2 hn hge
      omega
    obtain ⟨-, hG⟩ := hfail.certRows (fgLocalRun r hn hv hnc) hst (y := k) (i := offs r.2 hn n)
      ht0 htb (fun q hq => by
        obtain ⟨e, he, hqt⟩ := before hq
        rw [hqt, ← htime (he.trans_le hnl)]
        exact hle e he)
      ((mem_honestAt r.2).2 (hky ▸ hy))
    have hstate : ((runTrace r.2 hn).state k (offs r.2 hn n)).fg = (Reads.atCut r y n).node.fg := by
      have h1 := congrArg Prod.fst (projFG_state r.2 hn k (offs r.2 hn n))
      have h2 := congrArg Prod.fst (state_offs r.2 hn hnl k)
      rw [hky] at h2
      exact h1.symm.trans h2
    rw [hstate] at hG
    refine hG.mono fun Z _ a _ hs hh => ?_
    obtain ⟨j, hj, hsign, hH⟩ := hs
    obtain ⟨e, i, hje, hi, hel, hjt, hS⟩ := signAt_of_trace hn hsign
    have hen : e < n := by
      by_contra! hge
      have := offs_mono r.2 hn hge
      omega
    have hSH : r.2.point.HonestAt (r.2.key a.val) (evtTime r e) := by
      rw [htime hel, ← hjt]; exact (mem_honestAt r.2).1 hH
    refine ⟨e, hen, hS, hSH, lt_of_not_ge fun hle' => absurd ?_ (not_le.2 hh)⟩
    exact (signAt_height_le_post hS).trans (hmax_le_heldHeight
      (htime hel ▸ evTime_nonneg r.2 hv e) hle' (Nat.le_findGreatest hel le_rfl) hSH)

/-- The heal point is after the reset cut. -/
theorem resetCut_le_heal (hT : 3 * ep.fgSlots ≤ ep.timeout) (X : ℕ+) (cap : Capability) :
    resetCut r g ≤ (epbsSystem ep V).heal (epbsContract ep) cap X g r := by
  have h := resetCoeff_fits ep X cap hT
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := mul_pos (by decide) hΔ
  have hd : (max g 0) / (4 * r.1.ΔAC) * (4 * r.1.ΔAC) ≤ max g 0 :=
    Int.ediv_mul_le _ h4.ne'
  have h0 : 0 ≤ (max g 0) / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right _ _) h4.le
  have hc : (12 : Time) ≤ ((epbsContract ep).params.heal cap X : Time) := by
    exact_mod_cast (by omega : 12 ≤ (epbsContract ep).params.heal cap X)
  have hm := mul_le_mul_of_nonneg_right hc hΔ.le
  change 4 * r.1.ΔAC * (((max g 0) / (4 * r.1.ΔAC)).toNat + 3 : Nat) ≤
    max g 0 + ((epbsContract ep).params.heal cap X : Time) * r.1.ΔAC
  push_cast
  rw [Int.toNat_of_nonneg h0]
  linarith

/-- **A healthy run has the facts of the reset proofs at the held height**, once a node is honest
at a time after the reset cut. -/
theorem HealthyFor.resetBound (h : HealthyFor r g) (hc : CleanRun r) {v : V} {t : Time}
    (ht : resetCut r g ≤ t) (hv : r.2.point.HonestAt v t) :
    ResetBound r g (heldHeight r g) r.2.horizon :=
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  resetBound_heldHeight hc.1 hc.2 hn (h.quorum hn).faulty
    ⟨v, fun hf => hv (r.2.faultyAt_mono ht hf)⟩

end Consensus.EpbsGoldilocks

end
