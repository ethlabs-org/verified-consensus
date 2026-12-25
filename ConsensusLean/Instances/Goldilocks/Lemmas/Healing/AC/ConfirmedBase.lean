module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLock
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.ExpiryFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HonestPool

public section

/-! # Goldilocks Healing: the confirmed tip after an honest proposal

The honest votes held at a call with their early stamps (`honest_vote_early_pool_before`), with
their heads accepted (`late_vote_accepted_of_frame_before`), and the fast selection of a result that
passes the fast test, which is the result itself (`fastSelect_eq_result`). -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {g b : Time} {proposer : Nat → Fin sp.n}

/-- An actual honest vote emitted after GST is held with its strict early stamp.
The restart and deadline premises concern only cuts through the receiving call. -/
theorem honest_vote_early_pool_before {K : AC.CommitteeDict sp.n}
    (hS : HealthyBaseUpTo K tr H U proposer g b)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat}
    {ell : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt y j ell) {u : Nat}
    (hgu : gbar g ≤ sp.ts u) (ht : sp.ts u + 2 * sp.Δ ≤ tr.time j)
    (hjb : tr.time j ≤ b)
    (hdeadline : ∀ k ≤ j, ∀ t, gbar g ≤ t → tr.deadline y k t ≤ max t (sp.ts u) + sp.Δ)
    (hrestart : ∀ k ≤ j, tr.RestartAt y k → tr.time k < sp.ts u)
    {x : Fin sp.n} (hx : x ∈ H) {i : Nat} {e : Em sp FGP}
    (hv : VoteAt tr x i e) (hes : e.msg.slot = u) :
    ∀ c, (c = j ∨ c = j + 1) → e.msg ∈ (tr.state y c).pool u ∧
      (tr.state y c).voteStamp e.msg < ETime.of (sp.ts u + 2 * sp.Δ) := by
  have hr := hS.run.localRun
  have hΔ := sp.toParams.hΔ
  subst hes
  obtain ⟨ellx, hcx, hex⟩ := hv
  obtain ⟨hval, hslot, -, -⟩ := castAt_spec hr hx ⟨hcx, hex⟩
  have hti := vote_time_le hr hx ⟨ellx, hcx, hex⟩
  rw [← hslot] at hti
  have hti0 : sp.ts e.msg.slot ≤ tr.time i :=
    (ts_le_iff_le_slot sp (hr.time_nonneg i) _).2 (by rw [← hslot])
  have hdl : ∀ k ≤ j, tr.deadline y k (tr.time i) ≤ tr.time i + sp.Δ := fun k hk => by
    simpa only [max_eq_left hti0] using hdeadline k hk _ (hgu.trans hti0)
  obtain ⟨q, hqj, hiq, hproc, hqt⟩ := hS.sync.message x hx i e.msg
    ⟨ellx, hcx, Or.inl ⟨e, hex, rfl⟩⟩ (hgu.trans hti0) y hy j ell hc
    (by linarith only [ht, hjb, hti, hdl j le_rfl]) (by linarith only [ht, hti, hdl j le_rfl])
  have hqT : tr.time q < sp.ts e.msg.slot + 2 * sp.Δ := by linarith only [hti, hqt, hdl q hqj]
  have hqj' : q < j := hqj.lt_of_ne (by rintro rfl; linarith only [hqT, ht])
  have hqs : sp.slot (tr.time q) = e.msg.slot :=
    slot_of_mem sp _ (hti0.trans hiq) (by rw [ts_succ]; linarith only [hΔ, hqT])
  have hheld := (held_of_processAt hr hy hproc (by omega) hqs.ge).resolve_right
    (honest_pool_not_equivocator hr hS.run.vstart hS.run.honest hy (q + 1) _ (hval ▸ hx))
  exact fun c hcj => stamp_lt_of_held_of_run hr hS.run.vstart hy (by omega) hheld
    (fun k hk => (hr.time_mono (Nat.lt_succ_iff.1 hk)).trans_lt hqT) (by linarith only [hΔ])
    fun k hqk hkc hrs => by
      linarith only [hrestart k (by omega) hrs, hr.time_mono (show q ≤ k by omega), hti0, hiq]

/-- Finite message service retains an actual honest vote with its strict early stamp.
Only deadlines and restarts through the receiving call are used. -/
theorem late_vote_pool_before {K : AC.CommitteeDict sp.n}
    {b : Time} (hS : HealthyBaseUpTo K tr H U proposer g b)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat}
    {ell : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt y j ell) {s : Nat}
    (hs : gbar g + 4 * sp.Δ ≤ sp.ts s) (ht : sp.ts s + 2 * sp.Δ ≤ tr.time j)
    (hjb : tr.time j ≤ b)
    (hdeadline : ∀ k ≤ j, ∀ t, gbar g ≤ t → tr.deadline y k t ≤ max t (sp.ts s) + sp.Δ)
    (hrestart : ∀ k ≤ j, tr.RestartAt y k → tr.time k < sp.ts s)
    {x : Fin sp.n} (hx : x ∈ H) {i : Nat} {e : Em sp FGP}
    (hv : VoteAt tr x i e) (hes : e.msg.slot = s) :
    ∀ c, (c = j ∨ c = j + 1) → e.msg ∈ (tr.state y c).pool s ∧
      (tr.state y c).voteStamp e.msg < ETime.of (sp.ts s + 2 * sp.Δ) := by
  exact honest_vote_early_pool_before hS hy hc (by linarith only [hs, sp.toParams.hΔ]) ht hjb
    hdeadline hrestart hx hv hes

/-- Guarded finite acceptance service resolves the head of an actual honest vote before
the same strict deadline as its message, retaining the acceptance witness. -/
theorem late_vote_accepted_of_frame_before {K : AC.CommitteeDict sp.n}
    {b : Time} (hS : HealthyBaseUpTo K tr H U proposer g b)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat}
    {ell : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt y j ell) {s : Nat}
    (hs : gbar g + 4 * sp.Δ ≤ sp.ts s) (ht : sp.ts s + 2 * sp.Δ ≤ tr.time j)
    (hjb : tr.time j ≤ b)
    (hdeadline : ∀ k ≤ j, ∀ t, gbar g ≤ t → tr.deadline y k t ≤ max t (sp.ts s) + sp.Δ)
    (hrestart : ∀ k ≤ j, tr.RestartAt y k → tr.time k < sp.ts s)
    {x : Fin sp.n} (hx : x ∈ H) {i : Nat} {e : Em sp FGP}
    (hv : VoteAt tr x i e) (hes : e.msg.slot = s)
    (hF : ∀ B ∈ U, B.root = e.msg.head → Anc U ell.frame.F B) :
    ∃ B ∈ ell.frame.tree, B.root = e.msg.head ∧ B.slot ≤ s ∧
      e.msg ∈ (tr.state y j).pool s ∧
      (tr.state y j).voteStamp e.msg < ETime.of (sp.ts s + 2 * sp.Δ) ∧
      (tr.state y j).blockStamp e.msg.head < ETime.of (sp.ts s + 2 * sp.Δ) ∧
      AcceptedBefore tr y B (sp.ts s + 2 * sp.Δ) := by
  obtain ⟨hpool, hvst⟩ :=
    late_vote_pool_before hS hy hc hs ht hjb hdeadline hrestart hx hv hes j (Or.inl rfl)
  have hr := hS.run.localRun
  have hDelta := sp.toParams.hΔ
  obtain ⟨hPhi, hPhiU⟩ := frameIn_of_callAt hr hy hc
  obtain ⟨ellx, hcx, hex⟩ := hv
  have hti := vote_time_le hr hx ⟨ellx, hcx, hex⟩
  rw [← (castAt_spec hr hx ⟨hcx, hex⟩).2.1, hes] at hti
  have hPhixU := (frameIn_of_callAt hr hx hcx).2
  obtain ⟨B, hB, hBr, hBs⟩ := honest_head_frame hr hx ⟨hcx, hex⟩
  have hFB := hF B (hPhixU hB) hBr
  obtain ⟨hBy, hAB⟩ : B ∈ ell.frame.tree ∧ AcceptedBefore tr y B (sp.ts s + 2 * sp.Δ) := by
    rcases Compose.frame_anc_accepted hr hx i ellx hcx B hB B .refl with
      hg | ⟨q, hqi, hacc⟩
    · refine ⟨?_, Or.inl hg⟩
      obtain ⟨G, hGU, hGr, hGp⟩ := genesis_mem_of_call sp hr hy j ell hc
      obtain rfl : B = G := hr.coherent.1 (hPhixU hB) hGU (hg.trans hGr.symm)
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hFB with he | ⟨C, -, hpar⟩
      · exact he ▸ hPhi.rooted.1
      · exact absurd (hpar.2.2.symm.trans hGp) (Option.some_ne_none _)
    have hqtime := (hr.time_mono hqi).trans hti
    have hmax : max (tr.time q) (sp.ts s) ≤ sp.ts s + sp.Δ := max_le hqtime (by
        linarith only [hDelta])
    obtain ⟨r, hrj, har, hrt⟩ : ∃ r ≤ j, tr.AcceptAt y r B ∧ tr.time r < sp.ts s + 2 * sp.Δ := by
      by_cases hgq : gbar g ≤ tr.time q
      · have hdl := hdeadline j le_rfl (tr.time q) hgq
        obtain ⟨r, hrj, har, hrt⟩ := hS.sync.relay x hx q B hacc hgq y hy j ell hc
          (by linarith only [ht, hjb, hmax, hdl]) (by linarith only [ht, hmax, hdl]) hFB
        exact ⟨r, hrj, har, by
            have := hdeadline r hrj (tr.time q) hgq; linarith only [hmax, hrt, this]⟩
      · obtain ⟨r, hrj, har, hrt⟩ := hS.catchUp.relay x hx q B hacc (lt_of_not_ge hgq)
          y hy j ell hc (by linarith only [hs, ht, hDelta]) hjb hFB
        exact ⟨r, hrj, har, by linarith only [hs, hDelta, hrt]⟩
    exact ⟨mem_tree_of_acceptAt sp hr hy har hrj hc hFB, Or.inr ⟨r, har, hrt⟩⟩
  have hstamp := blockStamp_lt_of_acceptedBefore sp hr hS.run.vstart hy hc hBy hAB
    (fun k hk hrs => lt_trans (hrestart k (by omega) hrs) (by linarith only [hDelta])) (Or.inl ht)
  exact ⟨B, hBy, hBr, hes ▸ hBs, hpool, hvst, hBr ▸ hstamp, hAB⟩

/-- Guarded finite acceptance service resolves the head of an actual honest vote before
the same strict deadline as its message. The output is at the observing pre-state. -/
theorem late_vote_held_of_frame_before {K : AC.CommitteeDict sp.n}
    {b : Time} (hS : HealthyBaseUpTo K tr H U proposer g b)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat}
    {ell : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt y j ell) {s : Nat}
    (hs : gbar g + 4 * sp.Δ ≤ sp.ts s) (ht : sp.ts s + 2 * sp.Δ ≤ tr.time j)
    (hjb : tr.time j ≤ b)
    (hdeadline : ∀ k ≤ j, ∀ t, gbar g ≤ t → tr.deadline y k t ≤ max t (sp.ts s) + sp.Δ)
    (hrestart : ∀ k ≤ j, tr.RestartAt y k → tr.time k < sp.ts s)
    {x : Fin sp.n} (hx : x ∈ H) {i : Nat} {e : Em sp FGP}
    (hv : VoteAt tr x i e) (hes : e.msg.slot = s)
    (hF : ∀ B ∈ U, B.root = e.msg.head → Anc U ell.frame.F B) :
    ∃ B ∈ ell.frame.tree, B.root = e.msg.head ∧ B.slot ≤ s ∧
      e.msg ∈ (tr.state y j).pool s ∧
      (tr.state y j).voteStamp e.msg < ETime.of (sp.ts s + 2 * sp.Δ) ∧
      (tr.state y j).blockStamp e.msg.head < ETime.of (sp.ts s + 2 * sp.Δ) := by
  obtain ⟨B, hB, hr, hh, hp, hvs, hb, -⟩ := late_vote_accepted_of_frame_before hS hy hc
    hs ht hjb hdeadline hrestart hx hv hes hF
  exact ⟨B, hB, hr, hh, hp, hvs, hb⟩

/-- The resolution time of a vote whose head is a block of the frame of a slot at most the
vote's is the later of the two stamps. -/
theorem resolutionTime_lt_of {A : ACState sp.n} {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    {v : Vote sp.n} {Hd : Blk sp.n FGP} (hHd : Hd ∈ Φ.tree) (hr : Hd.root = v.head)
    (hsl : Hd.slot ≤ v.slot) {T : ETime} (h1 : A.voteStamp v < T)
    (h2 : A.blockStamp v.head < T) : resolutionTime A Φ v < T := by
  exact (resolutionTime_lt_iff hΦ).mpr ⟨⟨Hd, hHd, hr, hsl⟩, h1, h2⟩

/-- **A result passing the fast test is its own fast selection**: the path of `P` holds only
non-genesis ancestors of `P` (no strict descendant), `P` is in the selection set (not genesis,
passing the fast test), and every other member is a strict ancestor, so shallower. -/
theorem fastSelect_eq_result {A : ACState sp.n} {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {p : Nat}
    {P : Blk sp.n FGP} (hPt : P ∈ Φ.tree) (hPg : P.root ≠ sp.genesisRoot)
    (hf : FastTest sp A Φ p P) : fastSelect sp A Φ p P = some P := by
  have hS : {B | B ∈ confirmationPath sp Φ P ∧ FastTest sp A Φ p B} ⊆ Φ.tree :=
    fun B hB => hB.1.1
  have hPS : P ∈ {B | B ∈ confirmationPath sp Φ P ∧ FastTest sp A Φ p B} :=
    ⟨⟨hPt, Or.inl hPg, .refl⟩, hf⟩
  obtain ⟨D, hD⟩ := exists_deepest hΦ hS ⟨P, hPS⟩
  have hDP := (deepest_mem hD).1.1.2.2
  have hPD := anc_deepest hΦ hS (fun B hB C hC => anc_total hΦ.coherent hB.1.2.2 hC.1.2.2) hD P hPS
  unfold fastSelect
  rw [hD, Anc.antisymm hΦ.coherent hDP hPD]

end Consensus.Goldilocks.AC

end
