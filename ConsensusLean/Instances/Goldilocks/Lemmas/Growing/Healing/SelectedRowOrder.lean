module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.SelectedLateDelivery
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.PrefixSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Causal order of selected held rows

Actual signing groups and the recipient's vote tick exclude current-slot
optimistic origins. No late-delivery contradiction is assumed by the endpoint.
-/

namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

private theorem slot_start_optimistic
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hacrun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {v : Fin sp.n} {d jt m r : Nat} (hv : v ∈ H (tr.time d))
    (hdt : tr.time d = sp.ts m) (hrd : r < d)
    (hnomsg : ∀ i, jt ≤ i → i ≤ d → ∀ ell, tr.projAC.CallAt v i ell →
      ∀ mm, ell.call ≠ .message mm)
    (hpre : ∀ i < jt, ∀ ell, tr.projAC.CallAt v i ell →
      tr.time i = sp.ts m → ell.call = .restart)
    {D : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hopt : AC.OptimisticLockAt tr.projAC v r m D CV) (hcs : 0 < sp.committeeSize) :
    sp.committeeSize ≤ 1 ∧ ∃ j' ≤ r, ∃ e', AC.VoteAt tr.projAC v j' e' ∧ e'.msg.slot = m := by
  have hfull := hacrun.upTo (hrun.time_nonneg d)
  have hr := hfull.localRun
  have hini := hacrun.vstart
  have hm := hrun.time_mono
  have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
  obtain ⟨ellv, A, hpt, hsl, hsel, _⟩ := hopt
  change sp.slot (tr.time r) = m at hsl
  have hpt' := (AC.upTo_optimisticPoint hm).mpr ⟨hm hrd.le, hpt⟩
  have hslm : sp.slot (sp.ts m) = m := AC.slot_of_mem sp m le_rfl
    ((AC.ts_lt_iff sp).2 (by push_cast; omega))
  have hrt : tr.time r = sp.ts m := by
    refine le_antisymm (hdt ▸ hm hrd.le) ?_
    exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg r) (m : Int)).2 (by rw [hsl])
  have hjr : jt ≤ r := by
    by_contra hn
    have hcl := hpre r (by omega) ellv hpt.1 hrt
    rcases hpt.2 with ⟨mm, hmm, _⟩ | ⟨B, hB, _⟩ | ⟨e, he, _⟩
    · rw [hcl] at hmm; cases hmm
    · rw [hcl] at hB; cases hB
    · have hce := (hr.exec r ellv hpt'.1.2 (hpt'.1.1 ▸ hv))
      rw [hpt'.1.1, hcl] at hce
      have hemit := congrArg Prod.snd hce
      dsimp only at hemit
      have hn : ellv.emits = [] := by
        rw [← hemit]
        exact ((AC.restart_state sp) _ v _ ellv.frame _
          (AC.frameIn_of_callAt hr hv hpt'.1).1 (hr.time_nonneg r)).1
      rw [hn] at he; cases he
  have hQ : ∀ c ≤ d, ∀ w ∈ ((tr.projAC.upTo (tr.time d)).state v c).pool m, w.val = v := by
    intro c hc w hw
    have hws := AC.state_pool_slot sp hr hini hv c m w hw
    have hle : ∀ k₁, k₁ < c → sp.slot (tr.time k₁) ≤ m := fun k₁ hk₁ => by
      rw [← hslm, ← hdt]
      exact AC.slot_mono sp (hrun.time_nonneg k₁) (hm (by omega))
    rcases AC.pool_origin hr hini hv c w (by rw [hws]; exact hw) with
      ⟨k₁, hk₁, hsend, _, hsl₁⟩ | ⟨k₁, hk₁, ell₁, hc₁, _, _, B, hB, hwB⟩
    · change w.slot ≤ sp.slot (tr.time k₁) at hsl₁
      have hsk : sp.slot (tr.time k₁) = m := le_antisymm (hle k₁ hk₁) (by omega)
      have htk : tr.time k₁ = sp.ts m := le_antisymm (hdt ▸ hm (by omega))
        ((AC.ts_le_iff_le_slot sp (hrun.time_nonneg k₁) _).2 (by rw [hsk]))
      obtain ⟨ell₁, hc₁, ⟨e₁, he₁, rfl⟩ | ⟨hnr, hn, hh⟩⟩ := hsend
      · exact (AC.castAt_spec hr hv ⟨hc₁, he₁⟩).1
      · have hjk : jt ≤ k₁ := by
          by_contra hn
          exact hnr (hpre k₁ (by omega) ell₁ ((Trace.upTo_callAt _).mp hc₁).2 htk)
        have he := hr.exec k₁ ell₁ hc₁.2 (hc₁.1 ▸ hv)
        rw [hc₁.1] at he
        change w ∈ ((tr.projAC.upTo (tr.time d)).post k₁).pool w.slot at hh
        have hpost : (tr.projAC.upTo (tr.time d)).post k₁ =
            ((AC.goldilocksAC sp (List (FG.Att sp.n))).step v
              ((tr.projAC.upTo (tr.time d)).state v k₁) ell₁.frame (tr.time k₁) ell₁.call).1 := by
          exact (congrArg Prod.fst he).symm
        rw [hpost] at hh
        rcases Healing.step_pool_new v _ ell₁.frame
          (show tr.time k₁ = sp.ts (sp.slot (tr.time k₁)) by rw [hsk]; exact htk)
          hΔ ell₁.call (hnomsg k₁ hjk (by omega) ell₁ ((Trace.upTo_callAt _).mp hc₁).2) hnr hh
          with h | h | ⟨B, hB, hwB⟩
        · exact absurd h hn
        · exact h
        · have hBt := (AC.accept_new sp hr hv ⟨ell₁, hc₁, hB⟩).1 ell₁ hc₁
          have h₁ := (AC.frame_validPayload sp hr hv hc₁ B hBt).1 w hwB
          have h₂ := AC.frame_slot_le sp hr hv hc₁ B hBt
          change B.slot ≤ sp.slot (tr.time k₁) at h₂
          omega
    · have h₁ := (AC.frame_validPayload sp hr hv hc₁ B hB).1 w hwB
      have h₂ := AC.frame_slot_le sp hr hv hc₁ B hB
      change B.slot ≤ sp.slot (tr.time k₁) at h₂
      have h₃ := hle k₁ hk₁
      omega
  have hP : ∀ w ∈ A.pool m, w.val = v := by
    intro w hw
    have hws := AC.optimisticPoint_pool_slot hr hini hv hpt' hw
    obtain ⟨hcv, hcase⟩ := hpt'
    rcases hcase with ⟨mm, hmm, _⟩ | ⟨B, hB, rfl⟩ | ⟨e, he, rfl⟩
    · exact absurd hmm (hnomsg r hjr hrd.le ellv ((Trace.upTo_callAt _).mp hcv).2 mm)
    · rcases Healing.receipt_pool_mem hw with hw | hwB
      · exact hQ r hrd.le w hw
      · have hBt := (AC.accept_new sp hr hv ⟨ellv, hcv, hB⟩).1 ellv hcv
        have h₁ := (AC.frame_validPayload sp hr hv hcv B hBt).1 w hwB
        have h₂ := AC.frame_slot_le sp hr hv hcv B hBt
        change B.slot ≤ sp.slot (tr.time r) at h₂
        omega
    · rcases Healing.admit_pool_mem hw with hw | rfl
      · exact hQ (r + 1) hrd w (AC.readPoint_pool hr hv ⟨hcv, he⟩ hw).1
      · exact (AC.castAt_spec hr hv ⟨hcv, he⟩).1
  have h34 : 3 * sp.committeeSize ≤ 4 * (AC.optimisticVoters sp A ellv.frame m D).ncard := by
    have := AC.optimisticSelect_pass hsel
    change 3 * sp.committeeSize ≤
      4 * (AC.optimisticVoters sp A ellv.frame (sp.slot (tr.time r)) D).ncard at this
    rwa [hsl] at this
  have hsub : AC.optimisticVoters sp A ellv.frame m D ⊆ {v} := by
    rintro i ⟨w, hw, rfl, _⟩
    exact hP w hw
  have hle1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_singleton] at hle1
  refine ⟨by omega, ?_⟩
  obtain ⟨i, w, hw, rfl, _⟩ :=
    Set.nonempty_of_ncard_ne_zero (s := AC.optimisticVoters sp A ellv.frame m D) (by omega)
  have hwv := hP w hw
  obtain ⟨hws, j', hj', e', hve', he'⟩ :=
    AC.optimisticPoint_pool_vote hfull hv hpt' hw (hwv ▸ hv)
  exact ⟨j', hj', e', ((AC.upTo_voteAt.mp (hwv ▸ hve')).2), by rw [he', hws]⟩

private theorem cast_committee
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    {y : Fin sp.n} {i : Nat} {ell : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ell e) : y ∈ K.committee e.msg.slot := by
  have hr := hac.upTo (hrun.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have hm := AC.mayVote_of_castAt hr.localRun hy hc'
  rw [Trace.upTo_state tr.projAC y (fun q hq => hrun.time_mono hq.le),
    selected_ac_state_at hrun (hrun.time_nonneg i)
      (fun q hq => hrun.time_mono hq.le) hy] at hm
  exact (hK.hGate (tr.time i) (hrun.time_nonneg i) y hy i
    (fun q hq => hrun.time_mono hq.le) _).mp hm

/-- A slot-start signing window excludes an earlier same-slot optimistic lock. -/
theorem selected_slot_start_row_exclusion
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    {v y : Fin sp.n} {d jt k r : Nat} (hv : v ∈ H (tr.time d))
    (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e) (hdk : d < k)
    (hdt : tr.time d = sp.ts e.msg.slot) (hrd : r < d)
    (hnomsg : ∀ i, jt ≤ i → i ≤ d → ∀ ell, tr.projAC.CallAt v i ell →
      ∀ mm, ell.call ≠ .message mm)
    (hpre : ∀ i < jt, ∀ ell, tr.projAC.CallAt v i ell →
      tr.time i = sp.ts e.msg.slot → ell.call = .restart)
    {D : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)} :
    ¬ AC.OptimisticLockAt tr.projAC v r e.msg.slot D CV := by
  intro hopt
  have hyK := cast_committee hrun hac hK hy hc
  have hpos : 0 < sp.committeeSize := hK.hsize _ ▸
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hyK⟩
  obtain ⟨hsize, j, hj, e', he', hes⟩ :=
    slot_start_optimistic hrun hac hv hdt hrd hnomsg hpre hopt hpos
  have hvj := hrun.antitone (hrun.time_mono (hj.trans hrd.le)) hv
  obtain ⟨ell', hcall, hemit⟩ := he'
  have hvK := cast_committee hrun hac hK hvj ⟨hcall, hemit⟩
  rw [hes] at hvK
  have hvy : v = y := (Set.ncard_le_one (Set.toFinite _)).mp
    ((hK.hsize _).le.trans hsize) v hvK y hyK
  subst v
  have hr := (hac.upTo (hrun.time_nonneg k)).localRun
  have hvote := AC.upTo_voteAt.mpr
    ⟨hrun.time_mono (hj.trans (hrd.le.trans hdk.le)), ⟨ell', hcall, hemit⟩⟩
  have hcast := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have heq := (AC.one_vote_per_slot sp _ _ _ _ hr y hy j k e' e
    hvote ⟨ell, hcast⟩ hes).1
  omega

end Consensus.Goldilocks.Generic
end
