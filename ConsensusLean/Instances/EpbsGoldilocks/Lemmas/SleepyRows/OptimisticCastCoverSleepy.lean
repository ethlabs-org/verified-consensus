module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticCastCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ServiceStamps
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net

/-! # The optimistic writer cover at a later cast, in a Sleepy run

The Sleepy form of `optimistic_cast_cover`: the supporters of an honest optimistic read of slot
`k` selecting `x` reach an honest slot-`(k+1)` HEAD's cast views by the freeze `ts(k) + 3Δ`
under AC service before the horizon (`head_held_of_row`, `block_entry_of_service`,
`envelope_entry_of_service`): each is held, supported and above `y ⪯ x` there, or its seat holds
two ballots. They are a three-quarter quorum of the committee (`optimistic_quorum`); a seat of
the cover that equivocates in the views is compromised by the cast, hence among the fewer than
half compromised by `min (ts(k) + 6Δ) horizon` (`sleepy_committee_faults`). So the cover outnumbers
the participants outside it or equivocating. `optimistic_cast_cover_sleepy_of_event` takes the
confirmation as a logged event before `ts(k+1)` (necessarily optimistic) instead of a tally. -/

public section

namespace Consensus.EpbsGoldilocks

open Family FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- **An honest cast of slot `a.slot` reads the votes of the slot before it**, at or after
`ts(a.slot - 1) + 3Δ`. -/
private theorem cast_reader (hrun : CleanRun r) {g : Time} (hsvc : ACService r g r.2.horizon)
    {a : HeadVote (Fintype.card V)} {j : Nat} (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    (ha1 : 1 ≤ a.slot) (ha : EmittedAt r a j) :
    SlotReader r g (r.2.key a.signer) j (a.slot - 1) ∧
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ≤ evtTime r j := by
  have hv := hrun.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨Q, hQ, hQa, hhon⟩ := emittedAt_iff.mp ha
  obtain ⟨⟨-, -, cc, hcc, ℓ, hcut, -⟩, hjt, hlo, -⟩ := head_cast_sends hv hQ hQa
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hcc
  have hs : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
  have h3 : 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ≤ evtTime r j := by
    rw [hs]; linarith
  exact ⟨⟨hrun, hsvc, by linarith, hjt ▸ hhon, le_trans (by unfold cutoff; linarith) h3,
    head_cast_restarts hv hQ hQa, p, cc, ℓ, hp, hcut⟩, h3⟩

/-- A held ballot of the cast's views whose seat is honest at the cast was emitted. -/
private theorem views_held_emitted' (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} {A : State (Fintype.card V)}
    (hA : CastState r (r.2.key a.signer) j q a A) {c : HeadVote (Fintype.card V)}
    (hc : c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).held) (honest : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1))) :
    ∃ jc, EmittedAt r c jc := by
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  have once := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)
  obtain ⟨-, c₀, u, hu, hk₀, hs₀, hpair⟩ := views_held_pooled hA hc
  obtain ⟨j₀, -, he₀⟩ := pool_ballot_emitted hv (i := j + 1) hjl hu (by rw [hk₀]; exact honest)
  by_cases h : c₀ = c
  · exact ⟨j₀, h ▸ he₀⟩
  · obtain ⟨c₁, u₁, hu₁, h10, hk₁, hs₁⟩ := hpair h
    obtain ⟨j₁, -, he₁⟩ := pool_ballot_emitted hv (i := j + 1) hjl hu₁ (by rw [hk₁]; exact honest)
    exact absurd (once c₁ c₀ j₁ j₀ he₁ he₀ (hk₁.trans hk₀.symm) (hs₁.trans hs₀.symm)) h10

/-- A seat honest at the cast holds at most one ballot in the cast's views. -/
private theorem views_cast_unique (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} {A : State (Fintype.card V)}
    (hA : CastState r (r.2.key a.signer) j q a A) {c c' : HeadVote (Fintype.card V)}
    (hc : c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).held)
    (hc' : c' ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).held)
    (hk : c'.signer = c.signer)
    (hck : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1))) : c' = c := by
  obtain ⟨jc, hec⟩ := views_held_emitted' hv ha hA hc hck
  obtain ⟨jc', hec'⟩ := views_held_emitted' hv ha hA hc' (hk ▸ hck)
  obtain ⟨hs, -⟩ := views_held_pooled hA hc
  obtain ⟨hs', -⟩ := views_held_pooled hA hc'
  exact (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)) c' c jc' jc hec' hec hk
    (hs'.trans hs.symm)

/-- **The supporters of an honest optimistic read of the slot before a cast are in the cast's
views** (`SlotReader.supporter_in_time`): each is held, supported and above `b`, the block of the
node `y ⪯ x`, or its seat holds two ballots. -/
private theorem optSupporters_in_cast_views_sleepy (hclean : CleanRun r) {g : Time}
    (hsvc : ACService r g r.2.horizon) {a : HeadVote (Fintype.card V)} {j : Nat}
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) {b : Beacon (Fintype.card V)}
    (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) (ha1 : 1 ≤ a.slot)
    {v₀ : V} {j' : Nat} (hj'l : j' < r.2.events.length)
    (hv₀ : r.2.point.HonestAt v₀ (r.2.cutTime (j' + 1)))
    {q' : Tally (Fintype.card V)} (hq' : q' ∈ Reads.talliesAt r v₀ j')
    (hk' : q'.kind = .optimistic) (hqs : q'.slot = a.slot - 1)
    {y x : Node} (hPy : P.root = y.root) (hyx : RunExtends r y x)
    (hconf : Compat.Confirms (Family.params (Reads.atCut r v₀ j')) q' x) :
    let M := AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false
    ∀ c ∈ optimisticSupporters q' x, c.signer ∈ M.participants ∧
      ((c ∈ M.held ∧ c ∈ M.support ∧ Extends q.frame ⟨b.root, .pending⟩ c.target) ∨
        1 < (M.held.filter fun v : HeadVote (Fintype.card V) => v.signer = c.signer).card) := by
  intro M c hcm
  have ⟨hv, hnc⟩ := hclean
  obtain ⟨hcsup, hcx⟩ := (optimistic_quorum hk' hconf).2 c hcm
  obtain ⟨⟨hLH, -, -, -⟩, -, has, -⟩ := castState_iff.mp hA
  have hs0 : (params (Reads.atCut r (r.2.key a.signer) j)).slot q.time ≠ 0 := by
    rw [← has]; omega
  have hF : Goldilocks.AC.freeze (params (Reads.atCut r (r.2.key a.signer) j))
      ((params (Reads.atCut r (r.2.key a.signer) j)).slot q.time) =
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC := by
    rw [← has]
    unfold Goldilocks.AC.freeze
    rw [show ((a.slot : Nat) : Int) - 1 = ((a.slot - 1 : Nat) : Int) by omega]
    rfl
  have held_of_pooled : ∀ d : HeadVote (Fintype.card V), d.slot = a.slot - 1 →
      (∃ u, u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧
        (d, u) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.heads) → d ∈ M.held := by
    intro d hds ⟨u, hu, hm⟩
    exact views_held_of_frozen hs0 (by rw [hds, has]) ⟨u, hF ▸ hu, hLH hm⟩
  obtain ⟨R, h3⟩ := cast_reader hclean hsvc hg ha1 ha
  obtain ⟨-, -, -, -, -, -, -, -, hFP, -⟩ := castStore_facts hv hnc hq hqa hqh hP hb hbr
  have hyc := hyx.trans (runExtends_of_tally hv hj'l hv₀ hq' hcx)
  obtain ⟨hcs, ⟨c₁, c₂, h12, hk1, hk2, hs1, hs2, hp1, hp2⟩ | ⟨hp, T, hT, hTH, hTr, hTs,
    ⟨u, hu, hTb⟩, hfull⟩⟩ := R.supporter_in_time h3 hj'l hv₀ hq' hk' hqs hcsup
      fun T hT hTr => hFP.trans (honest_anc_of_runExtends hv hnc hyc hP hPy hT hTr)
  · have h1 := held_of_pooled c₁ hs1 hp1
    have h2 := held_of_pooled c₂ hs2 hp2
    exact ⟨Finset.mem_image.mpr ⟨c₁, h1, hk1⟩, Or.inr (Finset.one_lt_card.mpr
      ⟨c₁, Finset.mem_filter.mpr ⟨h1, hk1⟩, c₂, Finset.mem_filter.mpr ⟨h2, hk2⟩, h12⟩)⟩
  · obtain ⟨hh, hsu, hext⟩ := ballot_cover hv hnc ha hq hqa hqh hA hP hb hbr ha1 hcs hp hTH hTr
      (honest_anc_of_runExtends hv hnc hyc hP hPy hTH hTr) hTs ⟨⟨_, u, hTb, hTr, hu⟩, fun hf => by
        obtain ⟨E, hE, hEt⟩ := hfull hf
        exact ⟨_, E, u, hTb, hTr, hE, hEt⟩⟩
    exact ⟨Finset.mem_image.mpr ⟨c, hh, rfl⟩, Or.inl ⟨hh, hsu, hext⟩⟩

/-- **An optimistic confirmation covers its ancestors at a later cast**, in a Sleepy run. Let an
honest optimistic read `q'` of slot `a.slot - 1` (at event `j'`, its reader honest at the next
cut) select `x`, with `y ⪯ x`, `P` an honest block at `y`'s root and its erasure `b` in the cast
frame of an honest HEAD `a`. Then a cover of the cast's views outnumbers the participants outside
it or equivocating, each member equivocating or holding a supported ballot above `y`, and is at
least half the committee. -/
theorem optimistic_cast_cover_sleepy (hrun : SleepyFrom r s₀)
    (hsvc : ACService r s₀.gst r.2.horizon)
    {v₀ : V} {j' : Nat} {q' : Tally (Fintype.card V)} {x : Node}
    (hj'l : j' < r.2.events.length) (hv₀ : r.2.point.HonestAt v₀ (r.2.cutTime (j' + 1)))
    (hq' : q' ∈ Reads.talliesAt r v₀ j') (hkopt : q'.kind = .optimistic)
    (hconf : Compat.Confirms (Family.params (Reads.atCut r v₀ j')) q' x)
    {y : Node} (hyx : RunExtends r y x)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = y.root)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j) (hqs : q'.slot + 1 = a.slot)
    (hσ : s₀.slot + 1 ≤ a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    let Φ := q.frame
    let t := q.time
    ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
      (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
        (1 < ((AC.views sp A Φ t false).held.filter
            fun (v : HeadVote sp.n) => v.signer = k).card ∨
          ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
            c ∈ (AC.views sp A Φ t false).support ∧ Extends Φ y c.target)) ∧
      ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
        1 < ((AC.views sp A Φ t false).held.filter
          fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := by
  intro sp Φ t
  have hv := hrun.clean.1
  have hnc := hrun.clean.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hjl1 : j + 1 ≤ r.2.events.length := emittedAt_lt_length hv ha
  have hcutq : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hvh : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := hcutq ▸ hqh
  have hqs' : q'.slot = a.slot - 1 := by omega
  have ha1 : 1 ≤ a.slot := by omega
  obtain ⟨hquo, hsupp⟩ := optimistic_quorum hkopt hconf
  set S : Finset (Fin sp.n) := (optimisticSupporters q' x).image Ballot.signer with hSdef
  have hquo' : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card := hquo
  have cover : ∀ k : Fin sp.n, k ∈ S → k ∈ (AC.views sp A Φ t false).participants ∧
      (1 < ((AC.views sp A Φ t false).held.filter
          fun (v : HeadVote sp.n) => v.signer = k).card ∨
        ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
          c ∈ (AC.views sp A Φ t false).support ∧
          Extends Φ y c.target) := by
    intro k hk
    obtain ⟨c, hcm, hck⟩ := Finset.mem_image.mp hk
    obtain ⟨hp, hgood | heq⟩ := optSupporters_in_cast_views_sleepy hrun.clean hsvc
      (hrun.start.gst.trans (slotStart_le (by omega))) ha hq hqa hqh hA hP hb hbr ha1 hj'l hv₀ hq'
      hkopt hqs' hPr hyx hconf c hcm
    · obtain ⟨hh, hsu, hext⟩ := hgood
      have hyc : RunExtends r y c.target :=
        runExtends_trans hyx (runExtends_of_tally hv hj'l hv₀ hq' (hsupp c hcm).2)
      exact ⟨hck ▸ hp, Or.inr ⟨c, hh, hck, hsu,
        runExtends_in_cast hv hnc hq hqa hjl1 hvh hyc ⟨b, hb, hbr.trans hPr⟩
          (extends_tip_mem hext ⟨b, hb, rfl⟩)⟩⟩
    · exact ⟨hck ▸ hp, Or.inl (hck ▸ heq)⟩
  -- the counts
  have hSsel : S ⊆ r.2.sel (.c1 (a.slot - 1)) :=
    fun k hk => views_participants_seated hv hA (cover k hk).1
  have hcard := headSeats_card hv (a.slot - 1)
  -- fewer than half the committee is compromised by `min (ts(a.slot - 1) + 6Δ) horizon`
  have hlowj := (emittedAt_time hv ha).1
  have hjH := (evtTime_bounds hv (emittedAt_lt_length hv ha)).2
  have hs1 : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
  have hhi := (emittedAt_time hv ha).2
  have hjt : r.2.cutTime (j + 1) = evtTime r j := rfl
  have hhalf := sleepy_committee_faults hrun (r.2.key a.signer) (s := a.slot - 1) (by omega)
    (by rw [hs1]; linarith)
  have hcd : r.2.cutTime (j + 1) ≤ min (updateTime r (a.slot - 1)) r.2.horizon :=
    le_min (by unfold updateTime; rw [hs1]; linarith) (hjt ▸ hjH)
  obtain ⟨Fs, hFs, hFmem⟩ : ∃ Fs : Finset (Fin (Fintype.card V)),
      2 * Fs.card < min (Fintype.card V) ep.headSeats ∧
      ∀ k ∈ r.2.sel (.c1 (a.slot - 1)), ¬ r.2.point.HonestAt (r.2.key k) (r.2.cutTime (j + 1)) →
        k ∈ Fs := by
    classical
    exact ⟨_, hhalf, fun k hk hn =>
      Finset.mem_filter.mpr ⟨hk, fun hh => hn (honestAt_of_le hcd hh)⟩⟩
  have hbad : ∀ k ∈ ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
      1 < ((AC.views sp A Φ t false).held.filter
        fun (v : HeadVote sp.n) => v.signer = k).card),
      (k ∈ r.2.sel (.c1 (a.slot - 1)) ∧ k ∉ S) ∨ (k ∈ S ∧ k ∈ Fs) := by
    intro k hk
    obtain ⟨hkp, hko⟩ := Finset.mem_filter.mp hk
    have hks := views_participants_seated hv hA hkp
    by_cases hkS : k ∈ S
    · rcases hko with h | h
      · exact (h hkS).elim
      refine Or.inr ⟨hkS, hFmem k hks fun hkh => ?_⟩
      obtain ⟨c, hc, c', hc', hne⟩ := Finset.one_lt_card.mp h
      rw [Finset.mem_filter] at hc hc'
      obtain ⟨hcm, hck⟩ := hc
      obtain ⟨hcm', hck'⟩ := hc'
      exact hne (views_cast_unique hv ha hA hcm hcm' (hck'.trans hck.symm)
        (by rw [hck]; exact hkh)).symm
    · exact Or.inl ⟨hks, hkS⟩
  obtain ⟨hlt, hle⟩ := quorum_count _ _ _ _ hcard hSsel hquo' hFs hbad
  exact ⟨S, hle, cover, hlt⟩

/-- **The cover from a logged optimistic confirmation before the next slot.** As
`optimistic_cast_cover_sleepy`, with the confirmation given as an event of label `a.slot - 1`
before `ts(a.slot)`: a regular confirmation of that label is only at `ts(a.slot) + 2Δ`, so the
event is an optimistic selection, recorded as an optimistic tally (`optimistic_quorum_at_call`). -/
theorem optimistic_cast_cover_sleepy_of_event (hrun : SleepyFrom r s₀)
    (hsvc : ACService r s₀.gst r.2.horizon) {v₀ : V} {j' p : Nat} {x : Node}
    {a : HeadVote (Fintype.card V)} (hx : SlottedConfirmation r v₀ j' p (a.slot - 1) x)
    (hv₀ : r.2.point.HonestAt v₀ (evtTime r j')) (hj't : evtTime r j' < slotStart r a.slot)
    (hσ : s₀.slot + 1 ≤ a.slot) {y : Node} (hyx : RunExtends r y x)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = y.root)
    {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    let Φ := q.frame
    let t := q.time
    ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
      (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
        (1 < ((AC.views sp A Φ t false).held.filter
            fun (v : HeadVote sp.n) => v.signer = k).card ∨
          ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
            c ∈ (AC.views sp A Φ t false).support ∧ Extends Φ y c.target)) ∧
      ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
        1 < ((AC.views sp A Φ t false).held.filter
          fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := by
  obtain ⟨-, q', hq', hk', hqs, hconf⟩ := hx.optimistic hrun.clean.1 (by
    refine hj't.trans_eq ?_
    rw [show slotStart r a.slot = 4 * r.1.ΔAC * (a.slot : Int) from rfl,
      show (a.slot : Int) = (a.slot - 1 : Nat) + 1 by omega]
    ring)
  exact optimistic_cast_cover_sleepy hrun hsvc hx.event_lt_length hv₀ hq' hk' hconf hyx hP hPr ha
    (by omega) hσ hq hqa hqh hA hb hbr

end Consensus.EpbsGoldilocks

end
