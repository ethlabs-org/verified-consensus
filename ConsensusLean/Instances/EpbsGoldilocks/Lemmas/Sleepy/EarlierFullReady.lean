module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.OlderHeadRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ServiceStamps

/-! # An earlier honest FULL ballot's payload is ready at a later honest cast

In a Sleepy run under pre-stop AC service through the horizon, let an honest caster `v` cast a
HEAD `a` and let an honestly emitted ballot `c` of an earlier slot extend `⟨B, FULL⟩` among the
honest blocks. Then `B`'s payload is ready in the cast's walk input, with a binding envelope and a
sample stamped strictly before freeze.

The voter of `c` sampled `B`'s payload by `ts(a.slot − 1) + Δ`
(`payloadSample_of_emittedFull_honestCut`). The sampled envelope reaches `v` before `ts(a.slot − 1)
+ 2Δ` (`ACService`'s message row at the cast; `v` restarted at most at `ts(a.slot − 1)`,
`head_cast_restarts`), and `v` is awake from `ts(a.slot − 1)` through the cast, so the receipt
deadline (`SampleDeadline`) samples the payload in time. No honesty at the horizon is assumed. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Family

omit [Fintype V] [DecidableEq V] in
private theorem awakeOnClosed_of_no_wake {env : Env V} {w : V} {a b : Int}
    (hb : env.awake w b = true) (hn : ∀ u : Int, a < u → u ≤ b → ¬ Wakes env w u) :
    ∀ u : Int, a ≤ u → u ≤ b → env.awake w u = true := by
  intro u hau hub
  suffices h : ∀ k : Nat, a ≤ b - k → env.awake w (b - k) = true by
    have he : b - ((b - u).toNat : Int) = u := by omega
    exact he ▸ h (b - u).toNat (he.symm ▸ hau)
  intro k
  induction k with
  | zero => simpa using fun _ : a ≤ b => hb
  | succ k ih =>
    rw [Nat.cast_succ]
    intro hk
    have he : b - ((k : Int) + 1) = b - k - 1 := by omega
    have hp : a < b - k := by omega
    have hs : env.awake w (b - k) = true := ih hp.le
    rw [he]
    cases hprev : env.awake w (b - k - 1)
    · have hbk : b - (k : Int) ≤ b := by omega
      exact (hn (b - k) hp hbk ⟨hs, hprev⟩).elim
    · rfl

/-- **A caster is awake from the previous slot's start through its cast.** The cast event is
not a restart (a restart appends no tally), so it is a tick or delivery of an awake node; a wake
after `ts(a.slot − 1)` would be a restart before the cast (`head_cast_restarts`). -/
theorem cast_awakeOnClosed {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V}
    {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hvHon : r.2.point.HonestAt v (evtTime r j)) :
    r.2.point.AwakeOnClosed v (4 * r.1.ΔAC * (a.slot - 1 : Nat)) (evtTime r j) := by
  have hev : r.2.ExecutionValid := hv
  have hsend := sends_of_talliesAt hv hq
  obtain ⟨t, he⟩ := sends_iff.mp hsend
  have hjl : j < r.2.events.length := by
    rcases he with he | ⟨o, he⟩ <;> exact (List.getElem?_eq_some_iff.mp he).1
  have hawake : r.1.awake v (evtTime r j) = true := by
    rcases he with he | ⟨o, he⟩ <;> rw [evtTime_of_getElem he]
    · exact hev.tick_awake _ _ (List.mem_of_getElem? he)
    · exact hev.deliver_awake _ _ _ (List.mem_of_getElem? he)
  apply awakeOnClosed_of_no_wake hawake
  intro u hau huj hw
  have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) :=
    mul_nonneg (by linarith [r.1.ΔAC_pos]) (Int.natCast_nonneg _)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (hev.wake_restart v u (h0.trans_lt hau)
    (huj.trans (evtTime_bounds hv hjl).2) (honestAt_of_le huj hvHon) hw)
  have hu : evtTime r k = u := evtTime_of_getElem hk
  rcases lt_trichotomy k j with h | rfl | h
  · exact absurd (hu.symm.trans_le
      (head_cast_restarts hv hq ha k h.le (atCut_succ_restart v hk).2.1)) (not_le.mpr hau)
  · exact hsend.not_restart u hk
  · -- at one time the restarts come first
    obtain ⟨hkl, hk⟩ := List.getElem?_eq_some_iff.mp hk
    have hsort := List.pairwise_iff_getElem.mp hev.sorted j k hjl hkl h
    rw [hk] at hsort
    rcases he with he | ⟨o, he⟩ <;>
      rw [(List.getElem?_eq_some_iff.mp he).2] at hsort <;>
      rw [evtTime_of_getElem he] at huj <;>
      rcases hsort with hs | ⟨-, hp⟩ <;>
      first | exact absurd huj (not_le.mpr hs) | exact absurd hp (Nat.not_succ_le_zero _)

open Classical in
/-- An earlier honest FULL emission supplies a binding envelope and a sample strictly before
the destination cast's freeze. The source needs to be honest at emission, not at the destination. -/
theorem earlier_full_receipts_before_freeze {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) (hSS : SampleSound r avail)
    {g stop : Time} (svc : ACService r g stop) {v : V} {j i : Nat} {q : Tally (Fintype.card V)}
    {a c : HeadVote (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    (ha : q.emittedHead = some a) (hvHon : r.2.point.HonestAt v (evtTime r j))
    (hjb : evtTime r j ≤ stop)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) (hc : EmittedAt r c i) (hcs : c.slot < a.slot)
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    (hBc : RunExtends r ⟨B.root, .full⟩ c.target) {A : State (Fintype.card V)}
    (hEnv : ∀ e ∈ (Reads.atCut r v j).node.ac.envelopes, e ∈ A.envelopes)
    (hObs : ∀ e ∈ (Reads.atCut r v j).node.ac.observations, e ∈ A.observations) :
    let sp := Family.params (Reads.atCut r v j)
    let f := Goldilocks.AC.freeze sp (sp.slot q.time)
    ∃ P : Envelope (Fintype.card V), P.Binds B id ∧
      (∃ u < f, (P, u) ∈ A.envelopes) ∧
      ∃ τ < f, (⟨P.slot, P.root, P.payload⟩, τ) ∈ A.observations := by
  obtain ⟨hv, hnc⟩ := clean
  have hev : r.2.ExecutionValid := hv
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨hsend, _, hlo, -⟩ := head_cast_sends hv hq ha
  have hjl : j < r.2.events.length := hsend.2.1
  set w : Time := 4 * r.1.ΔAC * (a.slot - 1 : Nat) with hwdef
  have hw0 : (0 : Time) ≤ w := mul_nonneg (by linarith) (Int.natCast_nonneg _)
  have hwa : w + 4 * r.1.ΔAC = 4 * r.1.ΔAC * a.slot := by
    rw [hwdef, Nat.cast_sub (show 1 ≤ a.slot by omega), Nat.cast_one, mul_sub, mul_one,
      sub_add_cancel]
  have hwc : 4 * r.1.ΔAC * c.slot ≤ w := mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show c.slot ≤ a.slot - 1 by omega)) (by linarith)
  have hjH := (evtTime_bounds hv hjl).2
  -- the voter of `c` sampled `B`'s payload by `w + Δ`
  have hcT := (emittedAt_time hv hc).2
  obtain ⟨Q, hQ, hQc, hHon⟩ := emittedAt_iff.mp hc
  have hxc : r.2.point.HonestAt (r.2.key c.signer) (evtTime r i) :=
    (head_cast_sends hv hQ hQc).2.1.symm ▸ hHon
  obtain ⟨P, x, i', t, hPB, hsnd, hxH, hi'T, hav, htT⟩ := payloadSample_iff.mp
    (payloadSample_of_emittedFull_honestCut hv hnc hSS hc hxc hB hBc
      (T₀ := w + r.1.ΔAC) (by linarith))
  -- the envelope reaches `v` before `w + 2Δ`
  have hdl : deadline r v j (max (evtTime r i') g) r.1.ΔAC ≤ w + r.1.ΔAC + r.1.ΔAC := by
    have h1 : max (max (evtTime r i') g) w ≤ w + r.1.ΔAC :=
      max_le (max_le hi'T (by linarith)) (by linarith)
    linarith [deadline_le (τ := max (evtTime r i') g) (δ := r.1.ΔAC) (head_cast_restarts hv hq ha)]
  obtain ⟨e₀, he₀, ℓ₀, hℓ₀, -⟩ := (mem_talliesAt hv hq ha).1
  obtain ⟨p₀, hp₀⟩ := List.mem_iff_getElem?.mp he₀
  obtain ⟨u, hu, hheld⟩ := envelope_held_before_of_service hv svc hxH hsnd hvHon
    ⟨p₀, e₀, ℓ₀, hp₀, hℓ₀⟩ hdl (by linarith [hjb]) (by linarith)
  let pool := (Reads.atCut r v r.2.events.length).node.ac.envelopes
  let hits := pool.toFinset.filter (fun p : Envelope (Fintype.card V) × Time => p.1 = P)
  have huf := envelope_mono r.2 hv v hjl.le le_rfl hheld
  obtain ⟨⟨P', u₀⟩, hp, hmin⟩ := hits.exists_min_image Prod.snd
    ⟨(P, u), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huf, rfl⟩⟩
  obtain ⟨hpool, heq⟩ := Finset.mem_filter.mp hp
  change P' = P at heq
  subst P'
  have hfirst : ∀ l, (P, l) ∈ pool → u₀ ≤ l := fun l hl =>
    hmin (P, l) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hl, rfl⟩)
  have hu₀ := (hfirst u huf).trans_lt hu
  have hmax : max (max t w) u₀ + r.1.ΔAC ≤ w + 3 * r.1.ΔAC := by
    linarith [max_le (max_le (by linarith) (by linarith) : max t w ≤ w + r.1.ΔAC + r.1.ΔAC) hu₀.le]
  have htime := hmax.trans (show _ ≤ evtTime r j by linarith)
  obtain ⟨k, hk, _, hkt, hPk, τ, hτt, hτ⟩ := sample_before_max hS hPB hav hw0
    (List.mem_toFinset.mp hpool) hfirst (htime.trans hjH)
    (fun hf => hvHon (r.2.point.faultyAt_mono htime hf))
    (fun t h₁ h₂ => cast_awakeOnClosed hv hq ha hvHon t h₁ (h₂.trans htime))
  have hkj : k ≤ j := by
    by_contra! h
    exact (hkt.trans_le htime).not_ge (cutTime_le hv h hk)
  have hf := (cast_times hv hq ha (by omega)).2.1
  have hid : (⟨P.slot, P.root, P.payload⟩ : PayloadId) = payloadId B := by
    obtain ⟨-, h1, h2, h3⟩ := hPB
    simp only [payloadId, h1, h2, ← h3, id]
  refine ⟨P, hPB, ⟨u₀, hf.symm ▸ (show u₀ < w + 3 * r.1.ΔAC by linarith),
    hEnv _ (envelope_mono r.2 hv v hkj hjl.le hPk)⟩,
    τ, hf.symm ▸ hτt.trans_lt (hkt.trans_le hmax), ?_⟩
  rw [hid]
  exact hObs _ (samples_mono r.2 v hkj hτ)

end Consensus.EpbsGoldilocks

end
