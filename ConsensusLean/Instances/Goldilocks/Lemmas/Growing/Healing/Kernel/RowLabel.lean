module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.RowSign
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.PrefixSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Base
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.OriginLabel
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.HeldRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Causal labels of historically honest rows at a vote

The signer is read on its signing prefix, the voter on its voting prefix.
Neither is required to survive to the other's observation.
-/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- The signer of an honest signing is the row's validator. -/
theorem signer_eq
    {ini} (rc : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {v : Fin sp.n} {d : Nat} {att : FG.Att sp.n}
    (hv : v ∈ H (tr.time d)) (hs : tr.SignAt v d att) : att.val = v := by
  obtain ⟨C, hc⟩ := hs
  exact (FG.Record.createAtt_some (rc.cutLaw v d _ hc hv).1).1

/-- A historically honest signing carried by a held row precedes that row's acceptance. -/
theorem sign_before_accept
    {ini}
    (rc : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {y v : Fin sp.n} {i d : Nat} {att : FG.Att sp.n}
    {W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (ha : att ∈ W.fgPayload) (hA : tr.AcceptAt y i W)
    (hv : v ∈ H (tr.time d)) (hs : tr.SignAt v d att) : d < i := by
  have hav := signer_eq rc hv hs
  by_contra h
  have hid : i ≤ d := by omega
  have hvi := rc.antitone (rc.time_mono hid) hv
  obtain ⟨d₀, hd₀, hs₀⟩ := rc.toLocalRun.att_unforgeable y i att hy
    (Or.inr ⟨W, ⟨true, hA⟩, ha⟩) (hav ▸ hvi)
  rw [hav] at hs₀
  have := sign_unique_at rc hv (hd₀.le.trans hid) hs₀ hs
  omega

/-- The source of a held honest row has a label strictly below the vote's slot. An update of that
label is too late; a same-slot optimistic write leaves the signing two public times. At the slot's
start the slot's committee is the signer alone, who would vote twice; a step later the row arrives
after the voter's own tick. -/
theorem row_origin_label_lt_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e) {W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hW : W ∈ (tr.state y k).fg.tree) {att : FG.Att sp.n} (ha : att ∈ W.fgPayload)
    {v : Fin sp.n} {d : Nat} (hv : v ∈ H (tr.time d)) (hs : tr.SignAt v d att)
    (hdk : d < k) {r l : Nat} (hrd : r < d) {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g v r l O) : l < e.msg.slot := by
  have rc := hp.run
  have hm := rc.time_mono
  have hΔ := sp.toParams.hΔ
  have hkt := (Compose.Growing.cast_time_at rc hp.noColl hy hc).2
  have hrk := hm (hrd.trans hdk).le
  obtain ⟨-, -, ⟨CV, -, D, -, hfl, -⟩, -⟩ := id ho
  by_contra! hle
  have hl := Compose.ts_le_ts (sp := sp) hle
  rcases hfl with ⟨ell', C, ⟨-, -, ht, -⟩, -⟩ | hopt
  · change tr.time r = sp.ts l + 6 * sp.Δ at ht
    linarith
  obtain rfl : l = e.msg.slot := by
    by_contra hne
    have := Compose.ts_le_ts (sp := sp) (show e.msg.slot + 1 ≤ l by omega)
    linarith [AC.ts_succ e.msg.slot (sp := sp), (Compose.Growing.optimistic_time_at rc hopt).1]
  obtain ⟨s, hes⟩ : ∃ s, e.msg.slot = s + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have hz := hp.cutZ_le_ts_of_highOrigin_at ho
    simp only [h, ACParams.ts, Nat.cast_zero, mul_zero] at hz
    linarith [ProtocolBlocks.lt_cutZ sp g, AC.gbar_nonneg g]
  -- the voter accepted the row before its vote, after the signing
  have hW' : W ∈ ((tr.upTo (tr.time k)).state y k).fg.tree := by
    rwa [RunTrace.upTo_state_of_le hm le_rfl]
  rcases Compose.tree_cases (rc.upTo (rc.time_nonneg k)).toLocalRun hy hW' with
    rfl | ⟨i, hik, hA⟩
  · cases ha
  have hdi := sign_before_accept rc (rc.antitone (hm hik.le) hy) ha
    ((RunTrace.upTo_acceptAt tr).mp hA).2 hv hs
  obtain rfl := signer_eq rc hv hs
  have hsd := (RunTrace.upTo_signAt tr).mpr ⟨le_rfl, hs⟩
  rcases Compose.held_row_sign_time (rc.upTo (rc.time_nonneg d)) hv hsd (rc.time_nonneg r)
    (hopt.choose_spec.choose_spec.2.1.trans hes) (hm hrd.le) (hes ▸ (hm hdk.le).trans hkt)
    with ⟨hT, -⟩ | hT
  · obtain ⟨hn, j, hj, e', hv', hes'⟩ := Healing.slot_start_optimistic (m := e.msg.slot)
      (rc.upTo (rc.time_nonneg d)) (hp.noColl.upTo _) hv hsd
      (hT.trans (by rw [hes, AC.ts_succ])) hrd
      (by rw [RunTrace.upTo_projAC]; exact (AC.upTo_optimisticLockAt hm).mpr ⟨hm hrd.le, hopt⟩)
      hp.committee_pos
    rw [RunTrace.upTo_projAC] at hv'
    obtain ⟨hjd, ℓv, hcv⟩ := AC.upTo_voteAt.mp hv'
    have hvj := rc.antitone hjd hv
    have member {x q ℓq eq} (hx : x ∈ H (tr.time q)) (hcq : AC.CastAt tr.projAC x q ℓq eq) :=
      (hp.committeeFacts.hGate _ (rc.time_nonneg q) x hx q (fun _ hq => hm hq.le) _).1
        (Compose.Growing.mayVote_of_castAt_at rc hp.noColl hx hcq)
    obtain rfl : att.val = y := (Set.ncard_le_one (Set.toFinite _)).1
      (by rw [hp.committeeFacts.hsize]; exact hn) _ (hes' ▸ member hvj hcv) _ (member hy hc)
    have := (Compose.Growing.one_vote_per_slot_at rc hp.noColl
      (Compose.Growing.hVoteAt_iff.2 ⟨hvj, ℓv, hcv⟩)
      (Compose.Growing.hVoteAt_iff.2 ⟨hy, ell, hc⟩) hes').1
    omega
  · exact Compose.held_row_late_absurd (rc.upTo (rc.time_nonneg k)) (hp.noColl.upTo _) hy
      (by rw [RunTrace.upTo_projAC]; exact AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hes hA hik hdi hT

end Consensus.Goldilocks.Healing.Growing.KernelProof

end
