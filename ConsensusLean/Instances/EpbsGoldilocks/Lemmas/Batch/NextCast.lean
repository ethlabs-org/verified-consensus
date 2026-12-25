module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStepFull
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastAnchorNode
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastLocksLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastReadyFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FinalizedTwo
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReadFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # An honest next-slot cast in a drained run

`castBallot_above` instantiated in a drained run (`nextCast_above`), for a candidate `⟨b, i⟩` and a
batch slot `σ` whose honest ballots are at or above it. The voter of a seed ballot holds `b` high,
so the high locks on `b`'s line keep the voter's finalized block below `b`
(`finalized_anc_candidate_run_two`), and `b` is relayed to the voter before the freeze
(`line_stored_before_cast_freeze`), which makes the line ready (`castReady_of_early_cut`). The seat
votes are the honest view majority of the slot-`σ` views, and the recorded walk anchor is on the
candidate's line by the pre-cast locks (`castLocks_comparable_from`, `castAnchor_comparable_node`).
The candidate's line in the walk domain stays an input: a PENDING candidate has it from the FG reset
obligations, a FULL one from a viability witness. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks Goldilocks.AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An honest next-slot cast in a drained run is at or above the candidate `⟨b, i⟩`.** The batch
slot `σ` is `b`'s slot, or the next one, which a resolved `i` needs. Let the horizon-honest ballots
of slot `σ` be at or above the candidate, one of them (`c₀`) emitted, and let `a` be an honest
ballot of slot `σ + 1` cast at event `j`. Given that the horizon-honest ballots of slot `σ` or later
before `j` are at or above the candidate, that every high joint lock held by cut `j` is comparable
with `b`, a FULL candidate's payload ready at the voter before the freeze of slot `σ`, and the
candidate's line in the walk domain once it is ready and `b`'s state is above the reset height,
`a`'s target is at or above the candidate. -/
theorem nextCast_above (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedFrom r g rh aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r rh ((g / (4 * r.1.ΔAC)).toNat + 3) g rh)
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r) {i : Status} {σ : Nat}
    (hσ1 : 1 ≤ σ) (hbσ : b.slot ≤ σ) (hσb : σ ≤ b.slot + 1) (hi : i ≠ .pending → b.slot + 1 ≤ σ)
    (huσ : u ≤ σ) (hg : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat)) (hz : 4 * r.1.ΔAC * σ + 5 * r.1.ΔAC ≤ z)
    (hFs : CommitteeHonestHalf r σ)
    (hBase : ∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.slot = σ → RunExtends r ⟨b.root, i⟩ c.target)
    {c₀ : HeadVote (Fintype.card V)} {j₀ : Nat} (hc₀ : EmittedAt r c₀ j₀) (hc₀s : c₀.slot = σ)
    (hc₀b : RunExtends r ⟨b.root, i⟩ c₀.target)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j) (has : a.slot = σ + 1)
    (hBal : ∀ c jc, jc < j → EmittedAt r c jc →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → σ ≤ c.slot →
      RunExtends r ⟨b.root, i⟩ c.target)
    (hlines : ∀ l n, n ≤ j → HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) rh l n →
      RootsComparable r l.target.root b.root)
    (hPayload : i = .full → ∃ m ≤ j, r.2.cutTime m < 4 * r.1.ΔAC * σ + 3 * r.1.ΔAC ∧
      ReadyPayload b (Reads.atCut r (r.2.key a.signer) m).node.ac.holds
        (Reads.atCut r (r.2.key a.signer) m).node.ac.sampled id)
    (hWalk : let L := Reads.atCut r (r.2.key a.signer) j
      let L' := Reads.atCut r (r.2.key a.signer) (j + 1)
      ∀ q st A, CastRead r (r.2.key a.signer) j q st A →
        (Family.params L).slot q.time = σ + 1 → HonestCut r (r.2.key a.signer) (j + 1) →
        rh + 1 ≤ (L'.node.fg.σ b.root).h → (∀ B ∈ L'.node.fg.tree, B.slot ≤ σ + 1) →
        b ∈ st.tree → st.Anc st.F b → CastReady (Family.params L) st A q.time b i →
        AC.LineWalked (Family.params L) A (eraseFrame st.toFrame) q.time ⟨b.root, i⟩) :
    RunExtends r ⟨b.root, i⟩ a.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hzH : z ≤ r.2.horizon := hD.le_horizon
  have hcoh := heldBlocks_coherent hv hnc
  have hA := attSourcedByLock_high hv hnc (highSourceFloor_of hv hnc hD hF)
  have scale {m n : Nat} (h : m ≤ n) : (4 * r.1.ΔAC * m : Time) ≤ 4 * r.1.ΔAC * n :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by linarith)
  have hgσ : g ≤ 4 * r.1.ΔAC * σ := hg.trans (scale (Nat.sub_le σ 1))
  -- the cast
  obtain ⟨(q : Tally (Fintype.card V)), hq, hem, hvh⟩ := emittedAt_iff.mp ha
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  obtain ⟨⟨-, -, e, he, -⟩, hct, hjlo, hjhi⟩ := head_cast_sends hv hq hem
  rw [has] at hjlo hjhi
  push_cast at hjlo hjhi
  rw [← hct] at hvh
  change r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) at hvh
  have honest_le (τ : Time) (hτ : τ ≤ evtTime r j) : r.2.point.HonestAt (r.2.key a.signer) τ :=
    fun hf => hvh (r.2.point.faultyAt_mono hτ hf)
  have hjz : evtTime r j ≤ z := by linarith
  have hcutj : r.2.cutTime j ≤ evtTime r j := cutTime_le hv (Nat.le_succ j) hjl
  -- the seed's voter holds `b` high, so the voter's finalized block stays below `b`
  obtain ⟨hx₀, hb₀⟩ := voter_holds_candidate hv hnc hbH hc₀ hc₀b
  have hc₀t := (emittedAt_time hv hc₀).2
  rw [hc₀s] at hc₀t
  have hHigh {y : V} {k : Nat} (h : b ∈ (Reads.atCut r y k).node.fg.tree) :=
    hHigh_of_drained_ext hv hnc hD hF hK hc₀ (hc₀t.trans (by linarith)) (hc₀s ▸ huσ) hbH hc₀b
      (huσ.trans hσb) h
  have hj₀l := emittedAt_lt_length hv hc₀
  have hslot : ∀ B ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree, B.slot ≤ σ + 1 :=
    has ▸ castCut_slot_le hv hq hem
  have hFj := finalized_anc_candidate_run_two hv hnc hD hA hj₀l hx₀ hb₀ (hHigh hb₀) hjl.le
    (honest_le _ hcutj) hlines fun B hB =>
      (hslot B (Family.fg_blocks_mono hv _ (Nat.le_succ j) hB)).trans (by omega)
  have ha1 : a.slot - 1 = σ := by omega
  obtain ⟨k, hkj, hbk, hkt⟩ := line_stored_before_cast_freeze hv hD.reset.net hvh hjz hq hem
    (by rw [ha1]; exact hgσ) (show σ < a.slot by omega) ⟨_, _, hj₀l, hx₀, hb₀, hc₀t⟩ hFj
  have hbj := Family.fg_blocks_mono hv (r.2.key a.signer) hkj hbk
  have hbj1 := Family.fg_blocks_mono hv (r.2.key a.signer) (Nat.le_succ j) hbj
  have hbF := finalized_anc_candidate_before_two hv hnc hD hA hj₀l hx₀ hb₀ (hHigh hb₀) hjl hvh
    hlines hbj1 fun B hB => (hslot B hB).trans (by omega)
  -- the cast's slot and the views' slot
  obtain ⟨-, hkind, hslotq, -⟩ := walkInput_of_head_cast r hv hq hem
  obtain ⟨-, -, -, -, W, hVT, -⟩ := Family.voter_event hv _ hq hkind
  obtain ⟨-, hqs, -⟩ := AC.voterTally_iff.mp hVT
  have hst : (Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time = σ + 1 :=
    hslotq.symm.trans has
  -- the honest view majority of the slot-`σ` views, above the candidate
  have hsubH := store_subset_honestBlocks hv hjl hvh
  obtain ⟨H, hHP, hcP, hcC, hHv⟩ := voterView_majority_above hv hnc hD hbH hσ1 hg (by linarith)
    hBase hjl hvh hq hkind (by omega) (Goldilocks.Anc.mono hsubH hbF)
  obtain ⟨st₀, hr₀, -, hf₀, hlo₀, hhi₀, hFF₀, hanc₀, -⟩ := Family.castStore_in_cut hq hem
  have hVotes : ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
      Extends q.frame ⟨b.root, i⟩ c.target ∧ ∀ c' ∈ q.heads.held, c'.signer = k → c' = c := by
    intro k hk
    obtain ⟨c, hc, hck, hcsup, huniq, ⟨X, hX, hXr⟩, jc, hcE, hch, hcs⟩ := hHv k hk
    refine ⟨c, hc, hck, hcsup, ?_, huniq⟩
    rw [hf₀] at hX ⊢
    obtain ⟨X₀, hX₀, rfl⟩ := hX
    exact runExtends_to_frame hv hnc hr₀ (hhi₀.trans hsubH)
      ⟨b, ⟨hlo₀ hbj, hanc₀ _ (Goldilocks.Store.cache_invariants _ _ _ st₀ hr₀).1 _ (hlo₀ hbj)
        (hFF₀.trans hbF)⟩, rfl⟩ ⟨X₀, hX₀, hXr⟩ (hBase c jc hcE hch hcs)
  have hFault : 2 * (q.heads.participants \ H).card < q.heads.participants.card := by
    have := Finset.card_sdiff_add_card_eq_card hHP
    omega
  -- the walk anchor, from the pre-cast locks
  obtain ⟨A, hOwn, -, -, -, -, -, -, hWI, -, -, -, -, -, -, -, -, -, -, hlocks, -⟩ :=
    walkInput_of_head_cast_locks_own hv hq hem hvh
  have hRun : ∀ l ∈ A.locks, σ ≤ l.slot → NodesComparable r ⟨b.root, i⟩ l.target :=
    castLocks_comparable_from hv hnc le_rfl hFs hjl hvh hq hem has (emitted_signer_key hv hq hem)
      (fun c jc hjc hc hch _ hlo => nodesComparable_iff.mpr (Or.inl (hBal c jc hjc hc hch hlo)))
      (fun q' hq' hk hlo => by
        have hq'l := scale (optimistic_slot_le_cast hv hq hem hq' hk)
        rw [hst] at hq'l
        push_cast at hq'l
        exact (committeeHonestHalf_iff.mp hFs) q'.slot hlo (by linarith)) hlocks hOwn
  have hAnchor := castAnchor_comparable_node hv hnc hjl hvh hq hem (P := ⟨b.root, i⟩) rfl hbj hbF
    hWI H hcC
    (fun k hk => by
      obtain ⟨c, hc, hck, hcsup, hext, -⟩ := hVotes k hk
      exact ⟨c, hcsup, hc, hck, hext⟩)
    fun l hl hls _ => hRun l hl (by rw [hst] at hls; exact hls)
  refine castBallot_above hv hjl hvh hq hem hbj hbF (by rw [hst]; omega) (fun h => ?_)
    (fun st A' hR => ?_) q.heads.participants H hHP hFault subset_rfl hVotes hAnchor
  · have := hi h
    rw [hst]
    omega
  · have hCR := castReady_of_early_cut hv hq hem (b := b) (i := i) (by omega)
      (fun h => by have := hi h; omega) hkj hbk hkt (ha1 ▸ hPayload) hR
    exact ⟨hWalk q st A' hR hst ⟨hjl, hvh⟩ (hHigh hbj1) hslot (hR.lower hbj)
      (hR.anchored (hR.lower hbj) hbF) hCR, hCR.deadline⟩

end Consensus.EpbsGoldilocks

end
