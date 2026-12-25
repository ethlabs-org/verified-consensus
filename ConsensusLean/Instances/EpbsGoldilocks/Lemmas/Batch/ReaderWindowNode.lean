module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderNode
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.RestartBound
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

/-! # The reader's locks at its regular tick, for any candidate node and batch slot

For a candidate `P` rooted at the honest block `b`, of any status, and any batch slot `s`: the
reader's regular tick at `ts(s + 1) + 2Δ`, its deadline tick at `ts(s + 1) + Δ`, the honest ballots
of slots `s` and `s + 1` above `P`, and the unlocking views' half-committee above `P`
(`readerLocks_comparable_node`). Conjunct 4 uses `P = ⟨b, FULL⟩` and `s = b.slot + 1`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The reader's locks at its regular tick are on the candidate's line.** Under Healthy from
`g` with GST at or before `ts(s)`, let the reader `v`, honest at its regular tick `jT` at
`ts(s + 1) + 2Δ`, have its deadline tick `kD` at `ts(s + 1) + Δ`, which raises its guard
to `s + 1` (`voted_at_deadline`; restarts are by GST, `restartTime_le_gst`). Given that the
seated horizon-honest ballots of slots `s` and `s + 1` are above `P` (`hNext`) and the unlock input
of the reader's voter tallies of slot `s` (`hUnl`, `unlock_of_view`, `unlock_of_view_full`), every
lock of the reader before its regular tick is comparable with `P`. -/
theorem readerLocks_at_tick_node (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g : Time} (hH : HealthyFor r g)
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r) {P : Node} (hPb : P.root = b.root)
    {s : Nat} (hF : CommitteeHonestHalf r s)
    (hgs : max g 0 ≤ 4 * r.1.ΔAC * (s : Nat))
    {v : V} {kD jT : Nat}
    (hkD : r.2.events[kD]? = some (.tick v (4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC)))
    (hjT : r.2.events[jT]? = some (.tick v (4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)))
    (hvT : r.2.point.HonestAt v (4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC))
    (hNext : ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → s ≤ a.slot → a.slot ≤ s + 1 →
      RunExtends r P a.target)
    (hUnl : ∀ (q : Tally (Fintype.card V)) j', j' < kD + 1 → q ∈ Reads.talliesAt r v j' →
      q.kind = .voter → q.slot = s →
      ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v (kD + 1))).toParams
          (Header (Fintype.card V)),
        st.Reachable (epbsAC (Family.params (Reads.atCut r v (kD + 1)))).genesisPayload →
        BoundTree st.tree → q.frame = eraseFrame st.toFrame →
        st.tree ⊆ (Reads.atCut r v (kD + 1)).node.fg.tree →
        b ∈ st.tree ∧ st.Anc st.F b ∧ ∃ H : Finset (Fin (Fintype.card V)),
          (Family.params (Reads.atCut r v (kD + 1))).committeeSize ≤ 2 * H.card ∧
          ∀ k ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = k ∧
            Extends q.frame P c.target) :
    ∀ l ∈ (Reads.atCut r v jT).node.ac.locks, NodesComparable r P l.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  -- the deadline tick raises the guard to `s + 1` (restarts are by GST)
  have hGuard : ((s + 1 : Nat) : Int) ≤ (Reads.atCut r v (kD + 1)).node.ac.voted := by
    have hj : (Reads.atCut r v kD).node.ac.restartTime ≤
        ((4 * r.1.ΔAC * (((s + 1 : Nat) : Int) - 1) : Time) : WithBot Time) := by
      refine (restartTime_le_gst hv hH v kD).trans (WithBot.coe_le_coe.mpr ?_)
      push_cast
      simpa using hgs
    exact (voted_at_deadline hv hkD hj).ge
  set Tm : Time := 4 * r.1.ΔAC * (s + 1 : Nat) with hTm
  have hTm' : Tm = 4 * r.1.ΔAC * (s : Int) + 4 * r.1.ΔAC := by
    rw [hTm]; push_cast; rw [mul_add, mul_one]
  have hkl : kD < r.2.events.length := (List.getElem?_eq_some_iff.mp hkD).1
  have hjl : jT < r.2.events.length := (List.getElem?_eq_some_iff.mp hjT).1
  have mono : ∀ a c, a ≤ c → c ≤ r.2.events.length → r.2.cutTime a ≤ r.2.cutTime c :=
    fun a c hac hc => cutTime_le hv hac hc
  have hkt : r.2.cutTime (kD + 1) = Tm + r.1.ΔAC := by simp only [Model.Run.cutTime, hkD]; rfl
  have hjt : r.2.cutTime (jT + 1) = Tm + 2 * r.1.ΔAC := by
    simp only [Model.Run.cutTime, hjT]; rfl
  have hkj : kD < jT := by
    by_contra h
    have := mono (jT + 1) (kD + 1) (by omega) hkl
    rw [hkt, hjt] at this
    linarith
  -- the first event at or after the start of slot `s + 1`
  have hex : ∃ k, Tm ≤ r.2.cutTime (k + 1) ∧ k < r.2.events.length :=
    ⟨kD, by rw [hkt]; linarith, hkl⟩
  classical
  set i0 := Nat.find hex with hi0
  have hi0k : i0 ≤ kD := Nat.find_min' hex ⟨by rw [hkt]; linarith, hkl⟩
  have hspec := Nat.find_spec hex
  have hcut0 : r.2.cutTime i0 < Tm := by
    by_cases h0 : i0 = 0
    · rw [h0]; change (0 : Time) < Tm; rw [hTm]; positivity
    · have hn := Nat.find_min hex (show i0 - 1 < i0 by omega)
      have he : i0 - 1 + 1 = i0 := by omega
      rw [he] at hn
      by_contra hc
      push Not at hc
      exact hn ⟨hc, by omega⟩
  have hafter : ∀ k, i0 ≤ k → k < r.2.events.length → Tm ≤ r.2.cutTime (k + 1) :=
    fun k hk hkl' => hspec.1.trans (mono (i0 + 1) (k + 1) (by omega) hkl')
  -- the window
  have hT : ∀ j < jT, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < Tm + 2 * r.1.ΔAC := events_before_tick hv hjT
  have hnores : ∀ k, i0 ≤ k → k < jT → ∀ t, r.2.events[k]? ≠ some (.restart v t) := by
    intro k hk hkj' t he
    have h1 := hafter k hk (hkj'.trans hjl)
    have h2 : r.2.cutTime (k + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
    have h3 := restart_event_le_gst_of_healthy hv hH (List.mem_of_getElem? he)
    have : (4 * r.1.ΔAC * (s : Nat) : Time) < Tm := by rw [hTm']; linarith
    linarith
  have hwin : ∀ k, i0 ≤ k → k < jT →
      (∀ e, r.2.events[k]? = some e → e.node = v →
        4 * r.1.ΔAC * (s + 1 : Nat) ≤ e.time ∧
          e.time < 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC) ∧
      ∀ t, r.2.events[k]? ≠ some (.restart v t) := by
    intro k hk hkj'
    refine ⟨fun e he hn => ⟨?_, ?_⟩, hnores k hk hkj'⟩
    · have := hafter k hk (hkj'.trans hjl)
      simpa only [Model.Run.cutTime, he] using this
    · refine hT k hkj' e he hn fun hp => ?_
      cases e with
      | restart w τ =>
        change w = v at hn
        subst hn
        exact hnores k hk hkj' τ he
      | tick w τ => simp [Model.Event.phase] at hp
      | deliver w o τ => simp [Model.Event.phase] at hp
  have hlo : (Reads.atCut r v i0).node.ac.voted < ((s + 1 : Nat) : Int) := by
    have h := (Compat.emitOnce_iff.mp (emitOnce_atCut hv v i0 (by omega))).1
    have hs := Family.slot_le_of_lt (Reads.atCut r v i0) (c := s) hcut0
    omega
  have honest_le : ∀ c, c ≤ jT → r.2.point.HonestAt v (r.2.cutTime c) := fun c hc hf =>
    hvT (r.2.point.faultyAt_mono ((mono c (jT + 1) (by omega) hjl).trans hjt.le) hf)
  refine readerLocks_comparable_node hv hnc hF hPb hbH (Nat.le_succ_of_le hi0k) hkj hjl.le
    (honest_le _ hkj) (honest_le _ le_rfl) hT hwin hlo hGuard (fun a j hj ha hah hs hb => ?_)
    (fun q j' hj' hq hk hqs => hUnl q j' hj' hq hk ?_)
  · have hev : evtTime r j < 4 * r.1.ΔAC * (s + 1 + 1 : Nat) := by
      have h₁ : evtTime r j ≤ Tm + 2 * r.1.ΔAC := (evtTime_mono hv hj.le hjl).trans hjt.le
      have h₂ : 4 * r.1.ΔAC * ((s + 1 + 1 : Nat) : Int) = Tm + 4 * r.1.ΔAC := by
        rw [hTm']; push_cast; rw [mul_add, mul_add, mul_one]
      rw [h₂]
      linarith
    exact nodesComparable_iff.mpr (Or.inl (hNext a j ha hah hs hb (emittedAt_slot_le hv ha hev)))
  · obtain ⟨-, -, -, hqt, W, hVT, -⟩ := Family.voter_event hv v hq hk
    obtain ⟨-, hqsl, -⟩ := AC.voterTally_iff.mp hVT
    have hjk : evtTime r j' ≤ Tm + r.1.ΔAC :=
      (evtTime_mono hv (Nat.le_of_lt_succ hj') hkl).trans hkt.le
    have hsl := Family.slot_le_of_lt (Reads.atCut r v j') (c := s + 1) (t := q.time)
      (by push_cast; linarith [hTm'])
    omega

end Consensus.EpbsGoldilocks

end
