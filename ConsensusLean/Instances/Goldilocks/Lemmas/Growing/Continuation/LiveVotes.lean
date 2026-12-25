module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Continuation.LiveReader
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Held
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteAnchor
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.VoteSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Pivot
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.PivotAt
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.RowSources

public section

/-! # The honest votes of a slot after the split slot

The unanimity of slot `s ≥ σ + 1` after a hand-over, for a proposal at `t_s ∈ [t₁, b]` by a
proposer honest through `t_s + Δ`: every slot-`s` vote of a node honest at its vote is the proposal
(`seeded_votes_eq_proposal`), from the pivot over the old family (`pivot_of_with`, `SeededOld`) and
the suffix lemmas under the service from `ḡ` (`suffix_agree_from` and its siblings).

* `proposer_reader_old`, `seeded_voter_facts`: the reader facts (`seeded_reader_old`) of the
  proposer and of a voter of slot `s`, whose high rows are sourced below members of labels below
  `s`: a result written by the read has label at most `s − 2`, and an optimistic origin of label
  `s` is excluded;
* `seeded_start_old`: the walk's start is below a member of the old family: `F`, or a live lock
  block, below the proposer's lock write of a label in `[r, s)`;
* `seeded_vote_anchor`: a voter's anchor is below a block above the old family, or on `P`'s chain
  above it: `F` and the lock blocks of other slots are below members of the old family; a
  lock of slot `s` is below an optimistic selection with an honest earlier supporter, so below
  `P`. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}

variable {cm : Time → Finset (Fin sp.n)} {K : AC.CommitteeDict sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State} {g : Time}
  {T : Time} {r σ : Nat} {t₁ b : Time}

/-- A result or optimistic selection written by `t_s + Δ` has a label below `s`, or is an
optimistic selection of slot `s`. -/
private theorem origin_label_cases (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {x : Fin sp.n} {c l s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} {OV : Set (Vote sp.n)}
    (hO : AC.ResultAt tr.projAC x c l O OV ∨ AC.OptimisticLockAt tr.projAC x c l O OV)
    (hc : tr.time c ≤ sp.ts s + sp.Δ) :
    l + 1 ≤ s ∨ l = s ∧ AC.OptimisticLockAt tr.projAC x c l O OV := by
  rcases hO with ⟨_, hu, _⟩ | hOp
  · have ht : tr.time c = sp.ts l + 6 * sp.Δ := hu.2.2.1
    have := ts_add_two_le (ht ▸ hc)
    omega
  · have hl := (AC.ts_lt_iff sp).1 (show sp.ts l < sp.ts (s + 1 : Nat) by
      rw [AC.ts_succ]
      linarith [(optimistic_time_at hrun hOp).1, sp.toParams.hΔ])
    rcases (show l ≤ s by omega).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hOp⟩

/-- Fewer than half of the committee of a slot `s ≥ r` are faulty at a time in
`[t_s, t_s + Δ]`. -/
private theorem two_faulty_lt
    (hS : SeededRun tr H proposer dg g T r σ t₁ b K (cm := cm) (ini := ini))
    {s : Nat} {t : Time} (hrs : r ≤ s) (h0 : sp.ts s ≤ t) (h1 : t ≤ sp.ts s + sp.Δ) (hb : t ≤ b) :
    2 * (K.committee s ∩ (H t)ᶜ).ncard < sp.committeeSize := by
  rw [← hS.facts.hsize s]
  exact hS.committee.twoK s t hrs h0 hb (by linarith [sp.toParams.hΔ])

variable {p : Fin sp.n} {s i : Nat} {ℓp : ACLabel (goldilocksNode sp)}
  {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}

/-- Before the proposal of a slot `s ≥ r` at `t_s` there is no honest optimistic selection of slot
`s` (`proposal_no_optimistic_of`), and the proposer's stored locks have labels below `s`
(`proposal_locks_slot_of`). -/
private theorem proposal_labels_lt
    (hS : SeededRun tr H proposer dg g T r σ t₁ b K (cm := cm) (ini := ini))
    (hp : p ∈ H (tr.time i)) (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b) (hrs : r ≤ s) :
    (∀ z, ∀ c < i, ∀ O OV, z ∈ H (tr.time c) → ¬ AC.OptimisticLockAt tr.projAC z c s O OV) ∧
      ∀ l ∈ (tr.state p i).ac.locks, l.slot < s := by
  have hm := hS.run.time_mono
  have hr := hS.run.upTo (hS.run.time_nonneg i)
  have hf := two_faulty_lt hS hrs hti.ge (by linarith [sp.toParams.hΔ]) hb
  have hP : AC.CommitteeP K (tr.upTo (tr.time i)).projAC (H (tr.time i)) := by
    rw [RunTrace.upTo_projAC]
    exact AC.CommitteePAt.upTo hm hS.run.antitone hS.facts.hP _
  have hc' : (tr.upTo (tr.time i)).projAC.CallAt p i ℓp := by
    rw [RunTrace.upTo_projAC]
    exact (Trace.upTo_callAt_of_le _ le_rfl).mpr hc
  refine ⟨fun z c hci O OV hz hOp => ?_, ?_⟩
  · have hct := le_antisymm (hm hci.le) (hti.trans_le (optimistic_time_at hS.run hOp).1)
    refine Compose.proposal_no_optimistic_of hr (hS.noColl.upTo _) hP hf hp hc' hcall hti
      z (hct ▸ hz) c hci O OV ?_
    rw [RunTrace.upTo_projAC]
    exact (AC.upTo_optimisticLockAt hm).mpr ⟨hct.le, hOp⟩
  · have h := Compose.proposal_locks_slot_of hr (hS.noColl.upTo _) hp hc' hcall
      (by rw [RunTrace.upTo_projAC, projAC_upTo_state hS.run le_rfl]; exact hd) hti hP hf
    rwa [RunTrace.upTo_state_of_le hm le_rfl] at h

/-- **The proposer of a slot `s ≥ σ + 1` as a reader** (`seeded_reader_old`), at a proposal at
`t_s ∈ [t₁, b]`: its high rows are sourced below members of labels below `s`, as no honest
optimistic selection of slot `s` precedes the proposal. -/
private theorem proposer_reader_old
    (hS : SeededRun tr H proposer dg g T r σ t₁ b K (cm := cm) (ini := ini))
    (hs : σ + 1 ≤ s)
    (hp : p ∈ H (tr.time i)) (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (ht₁ : t₁ ≤ tr.time i) (hb : tr.time i ≤ b) :
    (∃ O, SeededOld tr H g r b s O ∧ Anc (tr.HonestBlocksAt H) (tr.state p i).fg.F O) ∧
      ∀ B ∈ (tr.state p i).fg.tree,
        (∀ O, SeededOld tr H g r b s O → Anc (tr.HonestBlocksAt H) O B) →
          (tr.state p i).fg.IsViable B := by
  have hts : tr.time i ≤ sp.ts s + sp.Δ := by linarith [sp.toParams.hΔ]
  have hdt := hS.drain.trans ht₁
  refine seeded_reader_old hS hs hdt (fun _ h => hS.run.time_mono h.le) hts hb hp
    (hS.called hp hdt le_rfl) ?_
  intro m hm _ _ _ _ k hkm _ _ c hck _ l O OV _ z hz hO
  have hci : c < i := by omega
  obtain h | ⟨rfl, hOp⟩ := origin_label_cases hS.run hO ((hS.run.time_mono hci.le).trans hts)
  · exact h
  · exact ((proposal_labels_lt hS hp hc hcall hd hti hb
      (by have := hS.seed.timing.2.1; omega)).1 z c hci O OV hz hOp).elim

/-- **The start of the proposal walk of slot `s ≥ σ + 1` is below a member of the old family**,
at a proposal at `t_s ∈ [t₁, b]`: `F` by `proposer_reader_old`; a live lock block is below the
proposer's lock write of the lock's slot, of a label in `[r, s)` (`SeededRun.live_label`,
`proposal_labels_lt`), so below a member of the old family (`old_cover`). -/
theorem seeded_start_old
    (hS : SeededRun tr H proposer dg g T r σ t₁ b K (cm := cm) (ini := ini))
    (hs : σ + 1 ≤ s)
    (hp : p ∈ H (tr.time i)) (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (ht₁ : t₁ ≤ tr.time i) (hb : tr.time i ≤ b) :
    ∃ O, SeededOld tr H g r b s O ∧ Anc (tr.HonestBlocksAt H) d.start O := by
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hS.run hS.noColl hp hc
  obtain ⟨A₁, hA₁, hst, -⟩ := acProposal_walk hd
  rw [hst]
  rcases anchor_mem ℓp.frame A₁ (tr.time i) with hL | hf
  · obtain ⟨l, hl, hlive, D, hD, hLD⟩ :=
      SleepyKernel.proposal_live_lock_below_with hS.run (goldilocks_ac_projection_from hS.run
        hS.noColl) (SleepyKernel.stock_geometry hS.run hS.noColl _) hp le_rfl hΦ hΦU hA₁ _ hL
    have hlr := hS.live_label hp (hS.drain.trans ht₁) hl hlive
    have hls := (proposal_labels_lt hS hp hc hcall hd hti hb
      (by have := hS.seed.timing.2.1; omega)).2 l hl
    obtain ⟨O, hO, hDO⟩ := old_cover hS.run hS.noColl (.of_lock hlr hD) hls
      (by linarith [sp.toParams.hΔ]) hb
    exact ⟨O, hO, hLD.trans hDO⟩
  · rw [Set.mem_singleton_iff.1 hf, frame_of_projAC_at hS.run hp hc]
    exact (proposer_reader_old hS hs hp hc hcall hd hti ht₁ hb).1

/-- **The voter facts** at a vote of slot `s ≥ σ + 1` at a time `≤ b`, when every member of the old
family is below `Q`: the frame root is below `Q`, and every held block above `Q` is viable
(`seeded_reader_old`: the voter's high rows are sourced below members of labels below `s`, by
`no_optimistic_before_signed_row_at`). -/
private theorem seeded_voter_facts
    (hS : SeededRun tr H proposer dg g T r σ t₁ b K (cm := cm) (ini := ini))
    (hs : σ + 1 ≤ s) {Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hpass : ∀ O, SeededOld tr H g r b s O → Anc (tr.HonestBlocksAt H) O Q)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ℓy : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hcy : AC.CastAt tr.projAC y j ℓy e)
    (hes : e.msg.slot = s) (ht₁ : t₁ ≤ sp.ts s) (hjb : tr.time j ≤ b) :
    Anc (tr.HonestBlocksAt H) ℓy.frame.F Q ∧
      ∀ B ∈ (tr.state y j).fg.tree, Anc (tr.HonestBlocksAt H) Q B →
        (tr.state y j).fg.IsViable B := by
  obtain ⟨hlo, hhi⟩ := cast_time_at hS.run hS.noColl hy hcy
  rw [hes] at hlo hhi
  have hdt := hS.drain.trans (ht₁.trans hlo)
  have hR := seeded_reader_old hS hs hdt (fun _ h => hS.run.time_mono h.le) hhi hjb hy
    (hS.called hy hdt le_rfl) (by
      intro m hmj X hX a _ k hkm hsg hav c hck _ l O OV _ z hz hO
      have hcj : tr.time c ≤ tr.time j := hS.run.time_mono (by omega)
      obtain h | ⟨rfl, hOp⟩ := origin_label_cases hS.run hO (hcj.trans hhi)
      · exact h
      have := hS.seed.timing.2.1
      obtain ⟨s', rfl⟩ : ∃ s', l = s' + 1 := ⟨l - 1, by omega⟩
      exact (no_optimistic_before_signed_row_at hS.run hS.noColl hS.facts hy hcy hes hX hmj hkm
        hsg hav hz hck hOp (two_faulty_lt hS (by omega) (optimistic_time_at hS.run hOp).1
          (hcj.trans hhi) (hcj.trans hjb))).elim)
  refine ⟨?_, fun B hB hQB => hR.2 B hB fun O hO => (hpass O hO).trans hQB⟩
  rw [frame_of_projAC_at hS.run hy hcy.1]
  obtain ⟨O, hO, hfO⟩ := hR.1
  exact hfO.trans (hpass O hO)

/-- **A voter's anchor is below a block above the old family, or on `P`'s chain above it**, at a
vote of slot `s ≥ σ + 1` at a time `≤ b` whose earlier slot-`s` votes by nodes honest at them are
`P`, a child of `Q` (`vote_anchor_cases_of`): `F` is below a member of the old family
(`seeded_voter_facts`), and a live lock of another slot is below the voter's own lock write of a
label in `[r, s)` (`vote_old_lock_source_before_atWith`), below a member of the old family. -/
theorem seeded_vote_anchor
    (hS : SeededRun tr H proposer dg g T r σ t₁ b K (cm := cm) (ini := ini))
    (hs : σ + 1 ≤ s)
    {P Q D : AC.Blk sp.n (List (FG.Att sp.n))} (hPU : P ∈ tr.HonestBlocksAt H)
    (hPQ : P.parent = some Q.root) (hQU : Q ∈ tr.HonestBlocksAt H)
    (hDQ : Anc (tr.HonestBlocksAt H) D Q)
    (hDold : ∀ O, SeededOld tr H g r b s O → Anc (tr.HonestBlocksAt H) O D)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ℓy : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hcy : AC.CastAt tr.projAC y j ℓy e)
    (hes : e.msg.slot = s) (ht₁ : t₁ ≤ sp.ts s) (hjb : tr.time j ≤ b)
    (hE : ∀ x j' e', j' < j → HVoteAt tr H x j' e' → e'.msg.slot = s → e'.msg.head = P.root) :
    Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) D ∨
      (Anc (tr.HonestBlocksAt H) D (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) ∧
        Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) P ∧
        P ∈ tr.HonestBlocksAt H) := by
  have hac := goldilocks_ac_projection_from hS.run hS.noColl
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hS.run hS.noColl hy hcy.1
  obtain ⟨hlo, hhi⟩ := cast_time_at hS.run hS.noColl hy hcy
  rw [hes] at hlo hhi
  have hf := two_faulty_lt hS (by have := hS.seed.timing.2.1; omega) hlo hhi hjb
  refine (Healing.Growing.Outcome.vote_anchor_cases_of hac hS.facts.hP (by omega) hPU hPQ hQU hDQ
    hy hcy hes hΦ hΦU (seeded_voter_facts hS hs hDold hy hcy hes ht₁ hjb).1 hf
    (fun x j' e' hx hj' hv => hE x j' e' hj' (hVoteAt_iff.2 ⟨hx, hv⟩)) ?_).imp_right
      fun h => ⟨h.1, h.2, hPU⟩
  intro l hl hls hlk B hB hBr
  obtain ⟨a, -, hr⟩ := hS.seed.reset
  have hdrain : Healing.drainTime sp a ≤ sp.ts s := by
    have h := hS.drain.trans ht₁
    rw [AC.ts_le_iff] at h
    rw [Healing.drainTime_eq, AC.ts_le_iff]
    rw [hr, Healing.cleanLabel_eq] at h
    push_cast at h ⊢
    omega
  obtain ⟨k, D', hkj, hlr, hls, hyk, hw, hBD⟩ :=
    Healing.Growing.ProposalImpl.vote_old_lock_source_before_atWith hac hy hcy hes hdrain hl hls
      hlk hB hBr
  obtain ⟨O, hO, hD'O⟩ := old_cover hS.run hS.noColl (g := g) (.of_lock (hr ▸ hlr)
    (lockWithin_iff.2 ⟨y, k, hyk, hS.run.time_mono hkj.le, hw⟩)) hls
    (hhi.trans_lt (by linarith [sp.toParams.hΔ])) hjb
  exact hBD.trans (hD'O.trans ((hDold O hO).trans hDQ))

/-- **The honest votes of a slot `s ≥ σ + 1` after a hand-over are the proposal**: for the
proposal `P` of slot `s` at `t_s ≥ t₁` by a proposer honest at `t_s + Δ ≤ b`, every slot-`s` vote
of a node honest at its vote is `P` (`honest_votes_eq_proposal_of`), with the pivot over the old
family (`pivot_of_with`), the viability from `seeded_reader_old`, and the suffix lemmas under the
service from `ḡ`. -/
theorem seeded_votes_eq_proposal
    (hS : SeededRun tr H proposer dg g T r σ t₁ b K (cm := cm) (ini := ini))
    (hs : σ + 1 ≤ s) {k : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hp : p ∈ H (sp.ts s + sp.Δ)) (hP : tr.ProposesAt p k P) (hPs : P.slot = s)
    (ht₁ : t₁ ≤ sp.ts s) (hsb : sp.ts s + sp.Δ ≤ b) :
    ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s → e.msg.head = P.root := by
  have hΔ := sp.toParams.hΔ
  have hrun := hS.run
  have hnc := hS.noColl
  have hkt : tr.time k = sp.ts s := by rw [hP.2.2, sp.slotTime_eq, hPs]; rfl
  have hpk : p ∈ H (tr.time k) := hrun.antitone (by rw [hkt]; linarith) hp
  obtain ⟨i, ℓp, d, pay, hc, hcall, hd, hti, hPQ, -⟩ := proposal_data_at hrun hpk hP hPs
  have hib : tr.time i ≤ b := by linarith
  have hpi : p ∈ H (tr.time i) := hrun.antitone (by linarith) hp
  have hti₁ : t₁ ≤ tr.time i := hti ▸ ht₁
  obtain ⟨-, hrs, hga, -⟩ := hS.slot_timing hs
  obtain ⟨hΦp, hΦpU⟩ := frameIn_at hrun hnc hpi hc
  obtain ⟨hstart, hsQ⟩ := acProposal_start_anc_head hΦp hd
  have hPU := proposal_honest_at hrun hnc hpk hP
  have hpass := fun O (hO : SeededOld tr H g r b s O) =>
    seeded_walk_passes hS hs hpi hc hcall hd hti hti₁ hib hO
  have hextV : ∀ X, SeededOld tr H g r b s X → ∀ y j e, HVoteAt tr H y j e → tr.time j ≤ b →
      e.msg.slot = s → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X := by
    intro X hX y j e hv hjb hes
    obtain ⟨l, hl, hXm⟩ := hX.member hrun (by linarith) hrs
    exact hS.inv.vote_extends X l hXm y j e hv hjb (by omega)
  obtain ⟨D, hsD, hDQ, hviab, hvot⟩ := SleepyKernel.pivot_of_with hrun
    (goldilocks_ac_projection_from hrun hnc) hp hc hd hti hPQ (Old := SeededOld tr H g r b s) hpass
    (fun X hX y j e hv hjb hes => by
      rcases hX with rfl | hO
      · obtain ⟨O, hO, hsO⟩ := seeded_start_old hS hs hpi hc hcall hd hti hti₁ hib
        exact voteExtends_of_anc (hextV O hO y j e hv hjb hes) hsO
      · exact hextV X hO y j e hv hjb hes)
    (fun D hDt _ hDold X hDX _ => by
      have hXt := mem_of_anc_left hDX hDt
      rw [frame_of_projAC_at hrun hpi hc] at hXt ⊢
      exact ⟨hXt.1, hXt.2, (proposer_reader_old hS hs hpi hc hcall hd hti hti₁ hib).2 X hXt.1
        fun O hO => (hDold O hO).trans (Anc.mono hΦpU hDX)⟩)
    (fun D _ hDQ hDold y j ℓy e hy hcy hjb hes hE =>
      seeded_vote_anchor hS hs hPU hPQ (hΦpU (mem_of_anc_left hsQ hstart)) (Anc.mono hΦpU hDQ)
        hDold hy hcy hes ht₁ hjb hE)
  have hfacts {y j ℓy e} (hy : y ∈ H (tr.time j)) (hcy : AC.CastAt tr.projAC y j ℓy e)
      (hes : e.msg.slot = s) (hjb : tr.time j ≤ b) :=
    seeded_voter_facts hS hs hpass hy hcy hes ht₁ hjb
  intro x j e hv hes
  have hjb : tr.time j ≤ b := by
    obtain ⟨hx, ℓx, hcx⟩ := hVoteAt_iff.1 hv
    exact (hes ▸ (cast_time_at hrun hnc hx hcx).2).trans hsb
  exact honest_votes_eq_proposal_of hrun hnc hp hP hPs hc hd hti hPQ hsD hvot
    (fun y j ℓy e hy hcy hes hjb hdl => suffix_agree_from hrun hnc hS.sync hp hP hPs hc hcall hd
      hti hPQ hsD hDQ hviab hy hcy hes hdl hib hjb hga (hfacts hy hcy hes hjb).1
      (hfacts hy hcy hes hjb).2)
    (fun y j ℓy e hy hcy hes hjb => proposal_at_voter_from hrun hnc hS.sync hp hP hPs hc hd hti
      hPQ hy hcy hes hjb hga (hfacts hy hcy hes hjb).1 (hfacts hy hcy hes hjb).2)
    (fun y j ℓy e hy hcy hes hjb hdl B => old_child_ineligible_from hrun hnc hS.sync hp hP hPs hc
      hcall hd hti hPQ hDQ hviab hy hcy hes hdl hib hjb hga (hfacts hy hcy hes hjb).1
      (hfacts hy hcy hes hjb).2 (B := B))
    x j e hv hes hjb

end Consensus.Goldilocks.Compose.Growing

end
