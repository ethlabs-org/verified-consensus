module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Certificates
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockFacts
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignedRows
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.FinalizedComparable

public section

/-! # Every held certificate has a row signed while its signer was honest

`FaultyFail` on the FG projection of an ePBS run says that the faulty validators alone never pass a
certificate. So each certificate on a chain that an honest node holds has an `HonestRow`: a row that
its signer signed while honest. The signer may turn faulty later. This holds for every quorum rule,
at a cut (`certRows_atCut`) and in a store that the node reads inside an event (`certRows_inEvent`,
`certRows_beforeCall`). -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Model Family FGProjection FGProjection.RunCuts FGProjection.Calls

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

variable {r : (epbsSystem ep V).Run}

/-- **The faulty validators alone never pass a certificate** that an honest node accepts in the run.
`hn` says that there is a validator; without one there is no trace. -/
def FaultyShort (r : (epbsSystem ep V).Run) : Prop :=
  ∀ hn, FaultyFail (runTrace r.2 hn) (honestAt r.2) r.2.horizon

/-- The signer of `a` signed it before event `n`, and was honest then. -/
def HonestRow (r : (epbsSystem ep V).Run) (n : Nat) (a : FG.Att (Fintype.card V)) : Prop :=
  ∃ k < n, SignAt r (r.2.key a.val) k a ∧ r.2.point.HonestAt (r.2.key a.val) (evtTime r k)

theorem honestRow_iff {n : Nat} {a : FG.Att (Fintype.card V)} : HonestRow r n a ↔
    ∃ k < n, SignAt r (r.2.key a.val) k a ∧ r.2.point.HonestAt (r.2.key a.val) (evtTime r k) :=
  Iff.rfl

theorem HonestRow.mono {m n : Nat} {a : FG.Att (Fintype.card V)} (h : HonestRow r m a)
    (hmn : m ≤ n) : HonestRow r n a :=
  let ⟨k, hk, hs⟩ := h
  ⟨k, hk.trans_le hmn, hs⟩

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

/-- **The rows at a cut, read at any later time** `t ≤ b` at which the reader is honest. -/
theorem certRows_atCut_of_time (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {hn : 0 < (pubOf r.1).n} {b : Time}
    (hfail : FaultyFail (runTrace r.2 hn) (honestAt r.2) b) {y : V} {n : Nat} {t : Time}
    (hnl : n ≤ r.2.events.length) (ht0 : 0 ≤ t) (htb : t ≤ b) (hle : ∀ k < n, evtTime r k ≤ t)
    (hy : r.2.point.HonestAt y t) : (Reads.atCut r y n).node.fg.CertRows (HonestRow r n) := by
  have hst := storesFG_runTrace r hn
  have htime {k : Nat} (hk : k < r.2.events.length) : evtTime r k = evTime r.2 k := by
    rw [evTime_of (List.getElem?_eq_getElem hk)]
    simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hk]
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
  refine hG.mono fun Z _ a _ hs => ?_
  obtain ⟨j, hj, hsign, hH⟩ := hs
  obtain ⟨e, i, hje, hi, hel, hjt, hS⟩ := signAt_of_trace hn hsign
  have hen : e < n := by
    by_contra! hge
    have := offs_mono r.2 hn hge
    omega
  refine ⟨e, hen, hS, ?_⟩
  rw [htime hel, ← hjt]
  exact (mem_honestAt r.2).1 hH

/-- **The rows at a cut.** -/
theorem certRows_atCut (hc : CleanRun r)
    (hfail : FaultyShort r) {y : V} {n : Nat}
    (hy : HonestCut r y n) : (Reads.atCut r y n).node.fg.CertRows (HonestRow r n) := by
  have laws := (sysOf_laws epbsSchema (epbsFamily ep) V).trace r hc.1
  exact certRows_atCut_of_time hc.1 hc.2 (hfail (Fintype.card_pos_iff.mpr ⟨y⟩)) hy.1
    (laws.cutTime_zero ▸ laws.cutTime_mono 0 n (Nat.zero_le _) hy.1)
    (laws.cutTime_le_horizon n hy.1) (fun k hk => laws.cutTime_mono (k + 1) n hk hy.1) hy.2

/-- A row held at the end of event `j` was signed before `j`: a signer honest when it signed during
`j` released the row earlier. -/
private theorem honestRow_of_held (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hj : j < r.2.events.length) {Y : Beacon (Fintype.card V)}
    (hY : Y ∈ (Reads.atCut r y (j + 1)).node.fg.tree) {a : FG.Att (Fintype.card V)}
    (ha : a ∈ Y.fgPayload) (h : HonestRow r (j + 1) a) : HonestRow r j a := by
  obtain ⟨k, hk, hs, hh⟩ := h
  rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with h | rfl
  · exact ⟨k, h, hs, hh⟩
  · obtain ⟨i, hi, t, o, hsend, ho, hm⟩ := held_att_released_before_of_cut hv
      (Fintype.card_pos_iff.mpr ⟨y⟩) hj hY ha hh
    obtain ⟨he, _, hawake, hsel, pre, post, hsplit, hatt⟩ := released_fg_attest r.2 hsend ho hm
    exact ⟨i, hi, signAt_of_attestsAt he hawake hsel hsplit hatt, fun hf => hh (r.2.faultyAt_mono
      (((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono (i + 1) (k + 1)
        (by omega) hj) hf)⟩

/-- **The rows of a store inside event `j`**, such as a cast store: every signing is before `j`. -/
theorem certRows_inEvent (hc : CleanRun r)
    (hfail : FaultyShort r) {y : V} {j : Nat}
    (hy : HonestCut r y (j + 1))
    {st : Goldilocks.Store (params (Reads.atCut r y (j + 1))).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (params (Reads.atCut r y (j + 1)))).genesisPayload)
    (hsub : st.tree ⊆ (Reads.atCut r y (j + 1)).node.fg.tree) : st.CertRows (HonestRow r j) :=
  ((certRows_atCut hc hfail hy).mono fun _ hY _ ha h =>
    honestRow_of_held hc.1 hy.1 hY ha h).of_subset hr (reachable_atCut y (j + 1)) hsub

/-- **The rows of a replayed call store.** -/
theorem certRows_beforeCall (hc : CleanRun r)
    (hfail : FaultyShort r) {y : V} {j : Nat}
    (hy : HonestCut r y (j + 1)) (p : Nat) : (fgBeforeCall r y j p).CertRows (HonestRow r j) :=
  certRows_inEvent hc hfail hy (reachable_fgBeforeCall y j p) (fgBeforeCall_tree_bounds y j p).2

/-- A sleepy run at the stock rule: fewer than half of the validators are faulty. -/
theorem sleepy_faultyShort [ep.Stock] (h : SleepyRun r) : FaultyShort r :=
  sleepy_faultyFail h.1 h.2.2

/-- An outage run at the stock rule: the faulty validators are fewer than a quorum. -/
theorem outage_faultyShort [ep.Stock] {T b₀ b₁ : Time} (hc : CleanRun r)
    (h : OutagePolicy r T b₀ b₁) : FaultyShort r :=
  outage_faultyFail hc h

end Consensus.EpbsGoldilocks

end
