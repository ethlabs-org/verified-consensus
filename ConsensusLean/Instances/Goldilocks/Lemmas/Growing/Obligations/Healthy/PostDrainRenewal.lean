module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.ReportCover
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.UnanimousNext
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.RenewalEscape
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionMembers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FastLockRenewal
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Post-drain per-slot fast-lock renewal

After the drain, a unanimous slot-`u` proposal `P` keeps being extended: every honest vote of
every later slot extends `P` (`votes_extend`), every node honest at the update of a slot `r ≥ u`
writes a fast lock of slot `r` on a block extending `P` (`fast_lock_renewal`), and every
`ac_to_fg` call after `t_{u+1} + 2Δ` has a candidate extending `P` (`toFG_candidate_post_at`),
unless a node honest at its report and at `c_z` has already reported a strictly higher descendant
of `P` (`HigherReportBy`). No honest proposer is needed in the slots after `u`.

The step from slot `m` to slot `m + 1` (`extend_next_votes_core_at`) generalizes
`unanimous_next_votes_extend_core_at`: its counted votes only need to extend `P`, not to name it,
and the viability of `P` at the slot-`(m+1)` casts is an input. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- A member written before the reader has a same-label supporter before that reader. -/
private theorem member_supporter_before {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {s k : Nat}
    (hcut : cutZ sp.toParams g ≤ sp.ts s) (hC : HealedMemberBefore tr H g a b C s k) :
    ∃ z q e, q < k ∧ z ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC z q e ∧
      e.msg.slot = s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg C := by
  obtain ⟨x, r, O, CV, hrk, hx, hrb, ho, hCO⟩ : ∃ x r O CV, r < k ∧ x ∈ H (tr.time r) ∧
      tr.time r ≤ b ∧
      (AC.ResultAt tr.projAC x r s O CV ∨ AC.OptimisticLockAt tr.projAC x r s O CV) ∧
      Anc (tr.HonestBlocksAt H) C O := by
    rcases healedMemberBefore_iff.1 hC with
      ⟨_, x, r, CV, hrk, hx, hrb, ho⟩ | ⟨_, x, r, hrk, hx, hrb, hl⟩ | ⟨x, r, hrk, hrb, ho⟩
    · exact ⟨x, r, C, CV, hrk, hx, hrb, ho, .refl⟩
    · obtain ⟨O, CV, ho⟩ := Compose.Growing.lock_below_origin_at hp.run hp.noColl hx hl
      exact ⟨x, r, O, CV, hrk, hx, hrb, ho⟩
    · obtain ⟨_, D, CV, _, hf, hCD⟩ := ProposalImpl.highOrigin_raw_head_at hp.run hp.noColl ho
      have hx := hp.run.antitone (le_max_right _ _) ho.1
      obtain ⟨O, OV, ho, hDO⟩ := Compose.Growing.lock_below_origin_at hp.run hp.noColl hx
        (Or.inl ⟨CV, hf⟩)
      exact ⟨x, r, O, OV, hrk, hx, hrb, ho, hCD.trans hDO⟩
  rcases ho with hres | hop
  · obtain ⟨z, hz, q, hqr, e, hv, _, hs, hVC⟩ :=
      ProposalImpl.result_supporter_at hp hx hres hCO hrb hcut
    exact ⟨z, q, e, hqr.trans hrk, hp.run.antitone (hp.run.time_mono hqr.le) hz, hv, hs, hVC⟩
  · obtain ⟨_, z, q, hz, hqr, e, hv, hs, B, hB, hBr, hOB⟩ :=
      hp.optimistic_supporter_at hx hrb (ProtocolBlocks.gbar_le_of_cutZ_le sp hcut) hop
    exact ⟨z, q, e, hqr.trans_lt hrk, hp.run.antitone (hp.run.time_mono hqr) hz, hv, hs,
      B, hB, hBr, hCO.trans hOB⟩

/-- The reset, and so the reset cut, is by the slot `u` when its drain ends by `t_{u+1}`. -/
private theorem reset_le_ts {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold) {u : Nat}
    (hR : drainTime sp a ≤ sp.ts (u + 1 : Nat)) : a ≤ sp.ts u := by
  have hz := hp.cutZ_lt_reset_at
  by_contra! h
  have := (AC.ts_le_iff_le_slot sp (by linarith [ProtocolBlocks.lt_cutZ sp g, AC.gbar_nonneg g,
    sp.toParams.hΔ]) _).1 h.le
  rw [drainTime_eq] at hR
  have := (AC.ts_le_iff sp).1 hR
  omega

/-! ### Under the reset premises, with no higher report by `T` -/

section Unanimous

variable {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {u : Nat}
  {P : AC.Blk sp.n (List (FG.Att sp.n))} {T : Time}
  (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold) (hP : P ∈ tr.HonestBlocksAt H)
  (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
    e.msg.slot = u → e.msg.head = P.root)
  (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u) (hR : drainTime sp a ≤ sp.ts (u + 1 : Nat))
  (hub : sp.ts u + sp.Δ ≤ b)
include hp hP hun hgu hR hub

/-- **The origins written before a cut are compatible with `P`** when the honest votes before it
of the slots from `u` on extend `P`: an origin of a slot before `u` is below `P`; one of a later
slot has an honest supporting vote of its slot, before the cut, which extends both. -/
private theorem origins_compatible {k n : Nat} (hkb : ∀ q < k, tr.time q ≤ b)
    (hext : ∀ z q e, q < k → z ∈ H (tr.time q) → AC.VoteAt tr.projAC z q e →
      u ≤ e.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) :
    ResetPremisesUpTo.CompatibleWithOrigins tr H g a b k n P := by
  have late {D s} (hD : HealedMemberBefore tr H g a b D s k) (hs : u ≤ s) :
      Compatible (tr.HonestBlocksAt H) P D := by
    obtain ⟨z, q, e, hqk, hz, hv, rfl, B, hB, hBr, hDB⟩ := member_supporter_before hp
      (hp.cutZ_lt_reset_at.le.trans ((reset_le_ts hp hR).trans (Compose.ts_le_ts hs))) hD
    exact (Compose.Growing.compatible_of_voteCompat
      (Compose.Growing.honest_blocks_coherent hp.run hp.noColl) hB hBr hDB
      (hext z q e hqk hz hv hs).voteCompat).symm
  refine ResetPremisesUpTo.compatibleWithOrigins_iff.2 ⟨fun v r l O hr ho => ?_,
    fun hc D s hD _ => ?_⟩
  · have hrb := hkb r hr
    by_cases ht : tr.time r < sp.ts (u + 1 : Nat)
    · exact Or.inr (high_origins_before_next_slot_below_at hp hP hun hgu hR hub ho ht hrb)
    refine late (healedMemberBefore_iff.2 (Or.inr (Or.inr ⟨v, r, hr, hrb, ho⟩))) ?_
    by_contra! hlu
    have := Compose.ts_le_ts (sp := sp) hlu
    have := AC.ts_succ (sp := sp) l
    have := AC.ts_succ (sp := sp) u
    obtain ⟨_, _, ⟨_, _, _, _, ⟨_, _, hupd, _⟩ | ⟨_, _, _, hsl, _⟩, _⟩, _⟩ := ho
    · have : tr.time r = sp.ts l + 6 * sp.Δ := hupd.2.2.1
      linarith [sp.toParams.hΔ]
    · change sp.slot (tr.time r) = l at hsl
      have := (AC.ts_le_iff_le_slot sp (hp.run.time_nonneg r) (u + 1 : Nat)).1 (not_lt.1 ht)
      omega
  · rcases le_total s u with hs | hs
    · exact Or.inr (healed_members_through_slot_below_at hp hc hP hun hgu hR hub D s
        hD.healedOrigin hs)
    · exact late hD hs

variable (hTb : T ≤ b) (hesc : ¬HigherReportBy tr H g P T)
include hTb hesc

/-- With no higher report by `T`, at a cut by `T` finality compatible with `P` is below `P`, and
`P` is a viable head of the store when held and compatible with the earlier origins. -/
private theorem below_and_viable {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    (hkT : tr.time k ≤ T) :
    (Compatible (tr.HonestBlocksAt H) (tr.state y k).fg.F P →
      Anc (tr.HonestBlocksAt H) (tr.state y k).fg.F P) ∧
    (P ∈ (Node.frame (tr.state y k)).tree →
      ResetPremisesUpTo.CompatibleWithOrigins tr H g a b k (sp.slot (tr.time k)) P →
      P ∈ (Node.frame (tr.state y k)).tree ∧
        (Node.frame (tr.state y k)).Anc (Node.frame (tr.state y k)).F P ∧
        P ∈ (Node.frame (tr.state y k)).viableHeads) := by
  obtain ⟨v, q, l, S, ho, hqb, -, hqt⟩ := hp.reset_seed_before_slot_at hR
  have hSP := high_origins_before_next_slot_below_at hp hP hun hgu hR hub ho hqt hqb
  have hkb := hkT.trans hTb
  refine ⟨fun h => (hp.finality_below_or_higher_report_at hy hkb ho hSP h).resolve_right ?_,
    fun hPt h => (held_target_viableHeads_or_higher_report_covered_at hp hy hkb hPt ho hqb hSP
      h).resolve_right ?_⟩ <;>
  exact fun ⟨x, r, e, C, hx, hrk, hto, hC⟩ => hesc (higherReportBy_iff.2
    ⟨x, r, e, C, hx, hto, (hp.run.time_mono hrk.le).trans hkT, hC⟩)

/-- **A slot-`(m+1)` cast has `P` above its finality and viable** when the honest votes before it
of the slots from `u` on extend `P`. -/
private theorem cast_viable (hslot : P.slot = u) (hu : 0 < u) {m : Nat} (hum : u ≤ m)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ell : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y j ell e)
    (hs : e.msg.slot = m + 1) (hjT : tr.time j ≤ T)
    (hext : ∀ z q e, q < j → z ∈ H (tr.time q) → AC.VoteAt tr.projAC z q e →
      u ≤ e.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) :
    Anc (tr.HonestBlocksAt H) ell.frame.F P ∧ AC.ViableAtVote ell e (m + 1) P := by
  have hrun := hp.run
  have hΔ := sp.toParams.hΔ
  have hd := hrun.time_nonneg j
  have hle : ∀ q < j, tr.time q ≤ tr.time j := fun _ hq => hrun.time_mono hq.le
  have hU := Compose.Growing.honest_blocks_coherent hrun hp.noColl
  have hum1 := Compose.ts_le_ts (sp := sp) (Nat.succ_le_succ hum)
  have hjb := hjT.trans hTb
  have hjlo := (Compose.Growing.cast_time_at hrun hp.noColl hy hc).1
  rw [hs] at hjlo
  have hcmp {n} : ResetPremisesUpTo.CompatibleWithOrigins tr H g a b j n P :=
    origins_compatible hp hP hun hgu hR hub (fun q hq => (hle q hq).trans hjb) hext
  obtain ⟨below, viable⟩ := below_and_viable hp hP hun hgu hR hub hTb hesc hy hjT
  have hfr := Outcome.frame_of_call hrun hy hc.1
  have hFP : Anc (tr.HonestBlocksAt H) ell.frame.F P := by
    refine hfr ▸ below ?_
    obtain ⟨hO', hC'⟩ := ResetPremisesUpTo.compatibleWithOrigins_iff.1 (hcmp (n := m + 1))
    rcases hp.reset_vote_finality_source_or_covered_at (hR.trans hum1) hy hc hs hjb with
      hg | ⟨v, r, l, O, ho, hrt, _, hO⟩ | ⟨hcover, C, s, hC, hsm, hFC⟩
    · exact Or.inl (ProposalImpl.genesis_root_anc_at hrun hp.noColl ⟨y, j, _, hd, hle, hy,
        (Store.cache_invariants _ _ _ _ (fg_reachable_at hrun hd hle hy)).1⟩ hg hP)
    · exact Compose.Growing.compatible_of_anc_left hU hO (hO' v r l O
        (hrun.time_mono.reflect_lt (hrt.trans_le hjlo)) ho).symm
    · exact Compose.Growing.compatible_of_anc_left hU hFC (hC' hcover C s hC hsm.le).symm
  have hts := AC.ts_succ (sp := sp) u
  obtain ⟨k', hk'j, ha', hk't⟩ := unanimous_head_accepted_core_at hrun hp.noColl hp.sync
    hp.catchUp hP hslot hu hun (by linarith [AC.le_gbar g]) hy hc.1 (by linarith) hjb
    (fun r hrj hrs => hp.noRestart y r (hrun.antitone (hrun.time_mono hrj) hy) hrs
      ((hrun.time_mono hrj).trans hjb)) (exists_honest_slot_vote_at hp hgu hR hub) hFP
  have hPv := accepted_voter_tree_of_accept_at hrun hp.noColl hy hc hs hk'j ha'
    (hk't.trans_le (by linarith [Compose.ts_le_ts (sp := sp) hum])) hFP
  obtain ⟨-, hroot, hhead⟩ := viable (hfr ▸ hPv.1) hcmp
  exact ⟨hFP, Or.inl ⟨hPv, hfr.symm ▸ hroot, P, hPv, hfr.symm ▸ hhead, .refl⟩⟩

/-- **Every honest vote by `T` of a slot from `u` on extends the unanimous post-drain proposal
`P`**: by induction on the slot, with no honest proposer needed after `u`. -/
private theorem votes_extend (hslot : P.slot = u) (hu : 0 < u) {y : Fin sp.n} {j : Nat}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time j))
    (hv : AC.VoteAt tr.projAC y j e) (hjT : tr.time j ≤ T) (hue : u ≤ e.msg.slot) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg P := by
  have hΔ := sp.toParams.hΔ
  have lo {y j e} (hy : y ∈ H (tr.time j)) (hv : AC.VoteAt tr.projAC y j e) :=
    (Compose.Growing.cast_time_at hp.run hp.noColl hy hv.choose_spec).1
  generalize hs : e.msg.slot = s at hue
  induction s using Nat.strong_induction_on generalizing y j e with
  | _ s ih =>
  obtain rfl | hus := hue.eq_or_lt
  · exact ⟨P, hP, (hun y j e hy hv (hjT.trans hTb) hs).symm, .refl⟩
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have hum : u ≤ m := by omega
  have hstep := AC.ts_succ (sp := sp)
  have hmT : sp.ts (m + 1 : Nat) ≤ T := (hs ▸ lo hy hv).trans hjT
  have hgm := hgu.trans (Compose.ts_le_ts hum)
  have hRm := hR.trans (Compose.ts_le_ts (Nat.succ_le_succ hum))
  have hS := hp.sync
  exact extend_next_votes_core_at hp.run hp.noColl (b := T)
    ⟨hS.deltaF, hS.message, hS.block, hS.relay, fun x i att hx hsg hxh y j hy hj hjT =>
      hS.signedRow x i att hx hsg hxh y j hy hj (hjT.trans hTb), hS.hold_le⟩
    hp.catchUp (fun y j e hy hv hjT hs => ih m (by omega) hy hv hjT hs hum)
    (by linarith) hp.committeeFacts.hP
    (hp.committeeFacts.committeeTAt hp.run hp.noColl) hp.committeeFacts.hsize
    (committee_voted_in_slot_at hp hgm hRm (by linarith [hstep m]))
    (fun i hi hiT => faultBoundK_after_slot_at hp hgm hRm i hi (hiT.trans hTb))
    (fun i hi hiT => hp.committee_cs2_at (by linarith [hstep m]) (hi.trans (hiT.trans hTb))
      (hp.run.time_nonneg i) (hiT.trans hTb))
    (fun y j ell e hy hc hs hjT hearlier => cast_viable hp hP hun hgu hR hub hTb hesc hslot hu
      hum hy hc hs hjT fun z q e' hq hz hv hue => by
        have hqj := hp.run.time_mono hq.le
        have hjhi := (Compose.Growing.cast_time_at hp.run hp.noColl hy hc).2
        rw [hs] at hjhi
        have := (AC.ts_lt_iff sp).1 (show sp.ts e'.msg.slot < sp.ts (m + 1 + 1 : Nat) by
          linarith [lo hz hv, hstep (m + 1)])
        by_cases he : e'.msg.slot = m + 1
        · exact hearlier z q e' hq hz hv he
        · exact ih _ (by omega) hz hv (hqj.trans hjT) rfl hue)
    y j e hy hv hjT hs

/-- **Finality is below `P` after the drain** at every cut from `t_u` through `T`. -/
private theorem finalized_below (hslot : P.slot = u) (hu : 0 < u) {y : Fin sp.n} {k : Nat}
    (hy : y ∈ H (tr.time k)) (hk : sp.ts u ≤ tr.time k) (hkT : tr.time k ≤ T) :
    Anc (tr.HonestBlocksAt H) (tr.state y k).fg.F P := by
  have hU := Compose.Growing.honest_blocks_coherent hp.run hp.noColl
  have hcmp {r n} (hr : ∀ q < r, tr.time q ≤ T) := ResetPremisesUpTo.compatibleWithOrigins_iff.1
    (origins_compatible (k := r) (n := n) hp hP hun hgu hR hub (fun q hq => (hr q hq).trans hTb)
      fun z q e hq hz hv => votes_extend hp hP hun hgu hR hub hTb hesc hslot hu hz hv (hr q hq))
  refine (below_and_viable hp hP hun hgu hR hub hTb hesc hy hkT).1 ?_
  rcases ProposalImpl.finalized_below_high_origin_or_covered_before_at hp hy
    ((reset_le_ts hp hR).trans hk) (hkT.trans hTb) with ⟨x, r, l, B, ho, hrk, -, hFB⟩ | hcov
  · exact Compose.Growing.compatible_of_anc_left hU hFB ((hcmp (r := r + 1) (n := 0) fun q hq =>
      (hp.run.time_mono (Nat.lt_succ_iff.1 hq)).trans (hrk.trans hkT)).1 x r l B r.lt_succ_self
        ho).symm
  · obtain ⟨hc, C, s, hC, hs, hFC⟩ := coveredBefore_iff.1 hcov
    exact Compose.Growing.compatible_of_anc_left hU hFC ((hcmp fun q hq =>
      (hp.run.time_mono hq.le).trans hkT).2 hc C s hC hs).symm

/-- **A fresh fast lock extending `P` at every slot `r ≥ u`** updated by `T`: every node honest at
the update `t_r + 6Δ` writes there, by the fast test, a fast lock of slot `r` on a block extending
`P`. The honest slot-`r` votes extend `P` and are resolved before `t_r + 2Δ` at the updater,
whatever the slot-`r` proposer; no live lock vetoes `P`. -/
private theorem fast_lock_renewal (hslot : P.slot = u) (hu : 0 < u) (hPg : P.root ≠ sp.genesisRoot)
    {r : Nat} (hur : u ≤ r) (hrT : sp.ts r + 6 * sp.Δ ≤ T) {y : Fin sp.n}
    (hy : y ∈ H (sp.ts r + 6 * sp.Δ)) :
    ∃ j D CV, AC.FastUpdateAt tr.projAC y j r D CV ∧ Anc (tr.HonestBlocksAt H) P D := by
  have hΔ := sp.toParams.hΔ
  have hstep := AC.ts_succ (sp := sp)
  have hur' := Compose.ts_le_ts (sp := sp) hur
  have hrb := hrT.trans hTb
  have hcut := hp.cutZ_lt_reset_at.trans_le ((reset_le_ts hp hR).trans hur')
  have hg := ProtocolBlocks.lt_cutZ sp g
  rw [ProtocolBlocks.cutZ_eq] at hcut hg
  have hgr := (AC.ts_lt_iff sp).1 hcut
  -- every honest vote of slots `r` and `r + 1` extends `P`
  have hext {s} (hrs : r ≤ s) (hsr : s ≤ r + 1) : ∀ x i e, x ∈ H (tr.time i) →
      AC.VoteAt tr.projAC x i e → e.msg.slot = s →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg P := by
    rintro x i e hx hv rfl
    have := (Compose.Growing.cast_time_at hp.run hp.noColl hx hv.choose_spec).2
    exact votes_extend hp hP hun hgu hR hub hTb hesc hslot hu hx hv
      (by linarith [Compose.ts_le_ts (sp := sp) hsr, hstep r]) (hur.trans hrs)
  obtain ⟨k, ell, hup⟩ := hp.update_call_of_awake hy
    (Compose.ts_le_ts (show sp.slot (AC.gbar g) + 1 ≤ r by omega)) hrb
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hk : tr.time k = sp.ts (s + 1 : Nat) + 6 * sp.Δ := hup.2.2.1
  have hnr : NoRestartUpTo tr H (AC.gbar g) b := noRestartUpTo_iff.mpr hp.noRestart
  exact ⟨k, fast_update_of_finalized_at hp.run hp.noColl hp.sync hp.awake hp.catchUp hnr
    (hgu.trans hur') le_rfl (fun _ => joined_voteTime_of_warm_frame_upTo_at hp.run hnr
      (s₀ := sp.slot (AC.gbar g) + 3) (by linarith) (by omega) (by linarith))
    (fun x q hx hlo hhi _ => finalized_below hp hP hun hgu hR hub hTb hesc hslot hu hx
      (hur'.trans hlo) hhi) hPg (hext le_rfl (Nat.le_succ _)) (hext (Nat.le_succ _) le_rfl)
    (hk ▸ hy) hup (hk ▸ hrT) (hk ▸ hrb) hp.committeeHalf⟩

end Unanimous

/-- **Every `ac_to_fg` call after `t_{u+1} + 2Δ` has a candidate extending `P`**, for a node
honest at it, through slot `N + 2`, unless a node honest at its report and at `c_z` reports a
strictly higher descendant of `P` by the call: the fast lock of slot `max u (slot(t) − 2)`
(`fast_lock_renewal`) is live and within the two-slot window of `toFGCandidates` at the
call, on a block of the full viable tree. -/
theorem toFG_candidate_post_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {u N : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))} (hP : P ∈ tr.HonestBlocksAt H)
    (hslot : P.slot = u) (hu : 0 < u) (hPg : P.root ≠ sp.genesisRoot)
    (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u) (hR : drainTime sp a ≤ sp.ts (u + 1 : Nat)) :
    ∀ y i ell, y ∈ H (tr.time i) → tr.projAC.CallAt y i ell → ell.call = .toFG →
      sp.ts (u + 1 : Nat) + 2 * sp.Δ < tr.time i → sp.slot (tr.time i) ≤ N + 2 →
      tr.time i ≤ b → HigherReportBy tr H g P (tr.time i) ∨
        ∃ B ∈ AC.toFGCandidates sp (tr.projAC.state y i) ell.frame (tr.time i),
          Anc (tr.HonestBlocksAt H) P B := by
  intro y i ell hy hc _ hlo hσN hib
  by_cases hesc : HigherReportBy tr H g P (tr.time i)
  · exact Or.inl hesc
  right
  have hΔ := sp.toParams.hΔ
  have hm := hp.run.time_mono
  have hi0 := hp.run.time_nonneg i
  have hstep := AC.ts_succ (sp := sp)
  have hub : sp.ts u + sp.Δ ≤ b := by linarith [hstep u]
  -- the lock of slot `r = max u (slot(t) − 2)`
  obtain ⟨r, hur, hrσ, hupd⟩ : ∃ r, u ≤ r ∧ sp.slot (tr.time i) ≤ r + 2 ∧
      sp.ts r + 6 * sp.Δ < tr.time i := by
    by_cases h : sp.slot (tr.time i) ≤ u + 2
    · exact ⟨u, le_rfl, h, by linarith [hstep u]⟩
    · obtain ⟨r, hr⟩ : ∃ r, sp.slot (tr.time i) = r + 2 := ⟨sp.slot (tr.time i) - 2, by omega⟩
      have := (AC.ts_le_iff_le_slot sp hi0 (r + 1 + 1 : Nat)).2 (by omega)
      exact ⟨r, by omega, by omega, by linarith [hstep r, hstep (r + 1)]⟩
  obtain ⟨j, D, CV, hfu, hPD⟩ := fast_lock_renewal hp hP hun hgu hR hub hib hesc hslot hu hPg hur
    hupd.le (hp.run.antitone hupd.le hy)
  obtain ⟨ellj, C, hu', hconf, hD, hCV⟩ := id hfu
  have hjt : tr.time j = sp.ts r + 6 * sp.Δ := hu'.2.2.1
  have hji : tr.time j < tr.time i := hjt ▸ hupd
  have hyj := hp.run.antitone hji.le hy
  have hDj := (AC.deepest_mem hD).1.1.1
  rw [Compose.Growing.frame_of_projAC_at hp.run hyj hu'.1] at hDj
  have hPyj := mem_of_honest_anc_at hp.run hp.noColl (hp.run.time_nonneg j)
    (fun q hq => hm hq.le) hyj hPD hDj.1
  have hur' := Compose.ts_le_ts (sp := sp) hur
  refine toFG_candidate_of_viable_head_at hp.run hp.noColl hp.committeeHalf
    (by linarith [hstep r]) hfu hPD hy hc (hm.reflect_lt hji)
    (fun x q e hx hv hs hq => votes_extend hp hP hun hgu hR hub hib hesc hslot hu hx hv hq
      (by omega)) (fun k hjk hki => ?_) hib hrσ
  have hyk := hp.run.antitone (hm hki) hy
  have hk0 := hp.run.time_nonneg k
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun _ hq => hm hq.le
  have hPk := Compose.Growing.tree_mono_at hp.run hk0 hyk hle hjk hPyj
  have hF := finalized_below hp hP hun hgu hR hub hib hesc hslot hu hyk
    (by linarith [hm hjk]) (hm hki)
  exact (below_and_viable hp hP hun hgu hR hub hib hesc hyk (hm hki)).2
    ⟨hPk, store_anc_of_honest_anc_at hp.run hp.noColl hk0 hle hyk hF hPk⟩
    (origins_compatible hp hP hun hgu hR hub (fun q hq => (hm (hq.le.trans hki)).trans hib)
      fun z q e hq hz hv => votes_extend hp hP hun hgu hR hub hib hesc hslot hu hz hv
        (hm (hq.le.trans hki)))

end Consensus.Goldilocks.Healing.Growing

end
