module
public import ConsensusLean.Milestones.SysOf
public import ConsensusLean.Spec.Correct
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.Retain
import ConsensusLean.Lemmas.Model.Truncate

public section

/-! # A run cut short, and a validator alone

For every protocol:

* `cutShort`: a run cut short is a run, with the same reads until then;
* `nonFraming_of`: if no honest validator is framed on the runs without a forged signature, then on
  every run only a forgery of a validator's own signature lets it be framed. Run the validator
  alone, with everybody else faulty: its own releases are the evidence. -/

namespace Consensus
open Model
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V}

/-! ### One validator alone -/

private theorem upTo_eq (rho : Run F E) (b : Time) : rho.upTo b = rho.truncate b :=
  (rho.truncate_eq b).symm

/-- The run up to `b` with everybody but `v` faulty from the start. The events of the others are
dropped later (`Run.retain`). -/
private def others (rho : Run F E) (v : V) (b : Time) : Run F E :=
  { rho.upTo b with faultyAt := fun _ => Finset.univ \ {v}, faultyAt_mono := monotone_const }

private theorem others_kept {rho : Run F E} {v u : V} (b d : Time) :
    u ∉ (others rho v b).faultyAt d ↔ u = v := by simp [others]

private theorem alone_kept {rho : Run F E} {v u : V} (b d : Time) :
    u ∉ ((others rho v b).retain 0).faultyAt d ↔ u = v := by
  rw [Model.Run.retain_eq]; exact others_kept (rho := rho) b 0

private theorem alone_horizon (rho : Run F E) (v : V) (b : Time) :
    ((others rho v b).retain 0).horizon = b := by rw [Model.Run.retain_eq]; rfl

private theorem alone_signerOf (rho : Run F E) (v : V) (b : Time)
    (o : (protoOf F E).Object) : ((others rho v b).retain 0).signerOf o = rho.signerOf o := by
  rw [Model.Run.retain_eq]; rfl

private theorem others_events (rho : Run F E) (v : V) (b : Time) :
    (others rho v b).events = (rho.truncate b).events := by rw [← upTo_eq]; rfl

private theorem others_releasesAt (rho : Run F E) (v : V) (b : Time) (i : Nat) :
    (others rho v b).releasesAt i = (rho.truncate b).releasesAt i := by rw [← upTo_eq]; rfl

private theorem others_sendsAt {rho : Run F E} {v : V} {b : Time}
    {ys : List (Event V (protoOf F E).Object)} (hsplit : rho.events = (rho.truncate b).events ++ ys)
    {i : Nat} (hi : i < (rho.truncate b).events.length) {t : Time} :
    (others rho v b).SendsAt v i t ↔ rho.SendsAt v i t := by
  unfold Model.Run.SendsAt
  rw [others_events, Model.Run.truncate_getElem? hsplit hi]

/-- Alone up to `b`, a validator whose signature nobody forged by `b` is on a valid run. -/
private theorem alone_valid {rho : Run F E} (hs : rho.StructuralValid) {v : V} {b : Time}
    (hb : 0 ≤ b) (hbh : b ≤ rho.horizon) (hv : v ∉ rho.faultyAt b) (hf : ¬ rho.Forged v b) :
    ((others rho v b).retain 0).ExecutionValid := by
  have hmem {e} : e ∈ ((others rho v b).retain 0).events ↔
      (e ∈ rho.events ∧ e.time ≤ b) ∧ e.node = v := by
    rw [Model.Run.mem_retain_events, others_kept, others_events]
    exact and_congr_left' Model.Run.mem_truncate_events
  have hvb : ∀ t, t ≤ b → v ∉ rho.faultyAt t := fun t ht hf => hv (rho.faultyAt_mono ht hf)
  obtain ⟨ys, hsplit, hys⟩ := rho.truncate_split hs.sorted b
  have hsub : ((others rho v b).retain 0).events.Sublist rho.events := by
    rw [Model.Run.retain_events, others_events, Model.Run.truncate_events]
    exact List.filter_sublist.trans List.filter_sublist
  refine Model.Run.StructuralValid.valid_of_unforgeable
    ⟨(alone_horizon rho v b).symm ▸ hb, hs.sorted.sublist hsub, hs.nodup.sublist hsub,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, by
      rw [Model.Run.retain_eq]; exact hs.selValid⟩ ?_
  · intro e he
    rw [alone_horizon]
    exact ⟨(hs.in_horizon e (hmem.1 he).1.1).1, (hmem.1 he).1.2⟩
  · intro e he
    exact (alone_kept b _).2 (hmem.1 he).2
  · intro u t h0 ht hu ha
    rw [alone_horizon] at ht
    obtain rfl := (alone_kept b _).1 hu
    exact hmem.2 ⟨⟨hs.tick_total u t h0 (ht.trans hbh) (hvb t ht) ha, ht⟩, rfl⟩
  · exact fun u t he => hs.tick_awake u t (hmem.1 he).1.1
  · exact fun u o t he => hs.deliver_awake u o t (hmem.1 he).1.1
  · exact fun u t he => hs.restart_at_wake u t (hmem.1 he).1.1
  · intro u t h0 ht hu hw
    rw [alone_horizon] at ht
    obtain rfl := (alone_kept b _).1 hu
    exact hmem.2 ⟨⟨hs.wake_restart u t h0 (ht.trans hbh) (hvb t ht) hw, ht⟩, rfl⟩
  · rw [Model.Run.unforgeable_iff]
    intro j w o t hj o' hco u hu hsg
    rw [alone_signerOf] at hu
    obtain rfl := (alone_kept b _).1 hsg
    obtain ⟨i, hi, rfl, hk⟩ := Model.Run.retain_getElem?_preimage hj
    obtain rfl := (others_kept (rho := rho) b 0).1 hk
    rw [others_events] at hi
    have hil : i < (rho.truncate b).events.length := (List.getElem?_eq_some_iff.1 hi).1
    have htb : t ≤ b := (Model.Run.mem_truncate_events.1 (List.mem_of_getElem? hi)).2
    rw [Model.Run.truncate_getElem? hsplit hil] at hi
    by_contra hno
    refine hf ⟨i, w, o, o', t, hi, htb, hco, hu, hvb t htb, ?_⟩
    rintro ⟨m, t', hm, hsend, hmo⟩
    have hml : m < (rho.truncate b).events.length := hm.trans hil
    have hsend' := (others_sendsAt (v := w) hsplit hml).2 hsend
    obtain ⟨e, he, hn, -⟩ := hsend'.exists_event
    refine hno ⟨_, t', Model.Run.retainIdx_lt_of_kept hm he ((others_kept b 0).2 hn),
      Model.Run.retain_sendsAt ((others_kept b 0).2 rfl) hsend', ?_⟩
    change o' ∈ ((others rho w b).retain 0).releasesAt ((others rho w b).retainIdx 0 m)
    rw [Model.Run.retain_releasesAt he ((others_kept b 0).2 hn), others_releasesAt,
      Model.Run.truncate_releasesAt hsplit hml]
    exact hmo

omit [DecidableEq V] in
/-- Cut `i` lies in the run up to its own time. -/
private theorem cut_le {rho : Run F E} (hs : rho.StructuralValid) {i : Nat} {b : Time}
    (hi : i ≤ rho.events.length) (hb : rho.cutTime i ≤ b) : i ≤ (rho.truncate b).events.length := by
  obtain ⟨ys, hsplit, hys⟩ := rho.truncate_split hs.sorted b
  cases i with
  | zero => exact Nat.zero_le _
  | succ k =>
    have he := List.getElem?_eq_getElem (show k < rho.events.length by omega)
    simp only [Model.Run.cutTime, he] at hb
    exact Model.Run.truncate_index_lt hsplit hys he hb

omit [DecidableEq V] in
private theorem cut_bounds {rho : Run F E} (hs : rho.StructuralValid) {i : Nat}
    (hi : i ≤ rho.events.length) :
    0 ≤ rho.cutTime i ∧ rho.cutTime i ≤ rho.horizon := by
  cases i with
  | zero => exact ⟨le_rfl, hs.horizon_nonneg⟩
  | succ k =>
    have he := List.getElem?_eq_getElem (show k < rho.events.length by omega)
    simp only [Model.Run.cutTime, he]
    exact hs.in_horizon _ (List.getElem_mem _)

/-! ### Non-framing names the validator -/

/-- `seen_safe` of Lemmas/Model/Protection for the signatures of the validators in `H` only. -/
private theorem seen_safe_of (rho : Run F E) (H : V → Prop) (i : Nat)
    (hf : ∀ k < i, ∀ w p t, rho.events[k]? = some (Event.deliver w p t) → ∀ o, Obj.Contains p o →
      ∀ u, rho.signerOf o = some u → H u →
        ∃ (j : Nat) (t' : Time), j < k ∧ rho.SendsAt u j t' ∧ o ∈ rho.releasesAt j) :
    ∀ v, ∀ o ∈ (rho.stateBefore i v).seen, rho.SafeBeforeOn H i o := by
  induction i with
  | zero => simp [Model.Run.stateBefore, Model.Run.initWorld]
  | succ k ih =>
    have ih := ih (fun j hj => hf j (by omega))
    cases he : rho.events[k]? with
    | none =>
      have hworld : rho.stateBefore (k + 1) = rho.stateBefore k := by
        simp [Model.Run.stateBefore, List.take_add_one, he]
      rw [hworld]
      exact fun v o ho => rho.safeBeforeOn_mono (Nat.le_succ k) (ih v o ho)
    | some e =>
      rw [rho.stateBefore_succ he]
      cases e with
      | tick v t =>
        have hsafe := rho.tick_safeOn he (ih v)
        intro w o ho
        by_cases hw : w = v
        · subst w; exact hsafe o (by simpa [Model.Run.step] using ho)
        · exact rho.safeBeforeOn_mono (Nat.le_succ k)
            (ih w o (by simpa [Model.Run.step, hw] using ho))
      | restart v t =>
        intro w o ho
        by_cases hw : w = v
        · subst w
          exact rho.safeBeforeOn_mono (Nat.le_succ k) (ih v o (by simpa [Model.Run.step] using ho))
        · exact rho.safeBeforeOn_mono (Nat.le_succ k)
            (ih w o (by simpa [Model.Run.step, hw] using ho))
      | deliver v p t =>
        have hp : rho.SafeBeforeOn H k p := (rho.safeBeforeOn_iff).mpr fun d hd u hs hu =>
          (hf k (by omega) v p t he d hd u hs hu).imp fun _ ⟨t', h₁, h₂, h₃⟩ => ⟨t', h₁, h₂, h₃⟩
        have hsafe := rho.deliver_safeOn he (ih v) hp
        intro w o ho
        by_cases hw : w = v
        · subst w; exact hsafe o (by simpa [Model.Run.step] using ho)
        · exact rho.safeBeforeOn_mono (Nat.le_succ k)
            (ih w o (by simpa [Model.Run.step, hw] using ho))

/-- What nodes saw by `d` with the signature of `v`, `v` released by `d`, if nobody forged its
signature by then. -/
private theorem released_by {rho : Run F E} (hs : rho.StructuralValid) {v : V} {d : Time}
    (hh : v ∉ rho.faultyAt d) (hf : ¬ rho.Forged v d) {o : (protoOf F E).Object}
    (ho : o ∈ evidenceBy rho d) (hsg : rho.signerOf o = some v) :
    ∃ j t, t ≤ d ∧ rho.SendsAt v j t ∧ o ∈ rho.releasesAt j := by
  obtain ⟨w, i, hi, hid, -, hw⟩ := ho
  obtain ⟨r, hr, hc⟩ := (mem_closure_iff _ _).mp hw
  have htime : ∀ k < i, ∀ e, rho.events[k]? = some e → e.time ≤ d := by
    intro k hk e he
    refine le_trans ?_ hid
    cases i with
    | zero => omega
    | succ m =>
      have hm := List.getElem?_eq_getElem (show m < rho.events.length by omega)
      simp only [Model.Run.cutTime, hm]
      rcases Nat.lt_or_ge k m with h | h
      · obtain ⟨hkl, rfl⟩ := List.getElem?_eq_some_iff.1 he
        rcases List.pairwise_iff_getElem.1 hs.sorted k m hkl (by omega) h with
          h | ⟨h, -⟩ <;> exact h.le
      · obtain rfl : k = m := by omega
        rw [hm] at he; exact (Option.some.inj he) ▸ le_rfl
  obtain ⟨j, t, hj, hse, hjo⟩ := (rho.safeBeforeOn_iff).mp (seen_safe_of rho (· = v) i (by
    rintro k hk w p t he o hpo u hu rfl
    by_contra hno
    have ht := htime k hk _ he
    exact hf ⟨k, w, p, o, t, he, ht, hpo, hu, fun h => hh (rho.faultyAt_mono ht h), hno⟩) w r hr)
      o hc v hsg rfl
  obtain ⟨e, he, -, ht⟩ := hse.exists_event
  exact ⟨j, t, ht ▸ htime j hj e he, hse, hjo⟩

/-- **`nonFraming` is lifted only by a forgery of that validator's own signature.** For every
protocol: run the validator alone, and take its own releases as the evidence. -/
theorem nonFraming_of (hnf : ∀ rho : Run F E, rho.ExecutionValid → ∀ v d, rho.point.HonestAt v d →
      ¬ rho.Slashable (evidenceBy rho d) v)
    {rho : Run F E} (hs : rho.StructuralValid)
    {v : V} {d : Time} (hh : rho.point.HonestAt v d) :
    ¬ rho.Slashable (evidenceBy rho d) v ∨ rho.Forged v d := by
  by_cases hf : rho.Forged v d
  · exact .inr hf
  refine .inl ?_
  rintro ⟨o, ho, o', ho', hsg, hsg', hcf⟩
  obtain ⟨j, t, ht, hse, hjo⟩ := released_by hs hh hf ho hsg
  obtain ⟨j', t', ht', hse', hjo'⟩ := released_by hs hh hf ho' hsg'
  have hin {j : Nat} {t : Time} (h : rho.SendsAt v j t) : 0 ≤ t ∧ t ≤ rho.horizon := by
    obtain ⟨e, he, -, rfl⟩ := h.exists_event
    exact hs.in_horizon e (List.mem_of_getElem? he)
  set b := min d rho.horizon
  have hb0 : 0 ≤ b := le_min ((hin hse).1.trans ht) hs.horizon_nonneg
  have hvb : v ∉ rho.faultyAt b := fun h => hh (rho.faultyAt_mono (min_le_left _ _) h)
  have hv := alone_valid hs hb0 (min_le_right _ _) hvb (fun ⟨i, w, p, q, u, h₁, h₂, h₃⟩ =>
    hf ⟨i, w, p, q, u, h₁, h₂.trans (min_le_left _ _), h₃⟩)
  obtain ⟨ys, hsplit, hys⟩ := rho.truncate_split hs.sorted b
  have hkept : v ∉ (others rho v b).faultyAt 0 := (others_kept b 0).2 rfl
  have key {j : Nat} {t : Time} {o : (protoOf F E).Object} (ht : t ≤ d) (hse : rho.SendsAt v j t)
      (hjo : o ∈ rho.releasesAt j) : o ∈ evidenceBy ((others rho v b).retain 0) b := by
    obtain ⟨e, he, hn, rfl⟩ := hse.exists_event
    have hjl := Model.Run.truncate_index_lt hsplit hys he (le_min ht (hin hse).2)
    have he' : (others rho v b).events[j]? = some e := by
      rw [others_events, Model.Run.truncate_getElem? hsplit hjl]; exact he
    refine ⟨v, _, le_rfl, (cut_bounds hv.toStructuralValid le_rfl).2.trans
      (alone_horizon rho v b).le, (alone_kept b _).2 rfl,
      ((others rho v b).retain 0).mem_viewIdx_iff.2 ⟨(others rho v b).retainIdx 0 j, o, ?_,
        .inl ⟨_, Model.Run.retain_sendsAt hkept ((others_sendsAt hsplit hjl).2 hse), ?_⟩, .refl _⟩⟩
    · rw [← Model.Run.retainIdx_length]
      refine Model.Run.retainIdx_lt_of_kept ?_ he' (hn ▸ hkept)
      rw [others_events]; exact hjl
    · rw [Model.Run.retain_releasesAt he' (hn ▸ hkept), others_releasesAt,
        Model.Run.truncate_releasesAt hsplit hjl]
      exact hjo
  exact hnf _ hv v b ((alone_kept b _).2 rfl)
    ⟨o, key ht hse hjo, o', key ht' hse' hjo', (alone_signerOf rho v b o).trans hsg,
      (alone_signerOf rho v b o').trans hsg', hcf⟩

/-- A run cut short follows the rules. -/
theorem upTo_structural {rho : Run F E} (hs : rho.StructuralValid) {b : Time}
    (hb : 0 ≤ b) (hbh : b ≤ rho.horizon) : (rho.upTo b).StructuralValid := by
  rw [upTo_eq]
  have hmem {e} : e ∈ (rho.truncate b).events ↔ e ∈ rho.events ∧ e.time ≤ b :=
    Model.Run.mem_truncate_events
  have hsub : (rho.truncate b).events.Sublist rho.events := by
    rw [Model.Run.truncate_events]; exact List.filter_sublist
  rw [← upTo_eq] at hmem hsub ⊢
  refine ⟨hb, hs.sorted.sublist hsub, hs.nodup.sublist hsub, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hs.selValid⟩
  · exact fun e he => ⟨(hs.in_horizon e (hmem.1 he).1).1, (hmem.1 he).2⟩
  · exact fun e he => hs.honest_only e (hmem.1 he).1
  · exact fun v t h0 ht hv ha => hmem.2 ⟨hs.tick_total v t h0 (ht.trans hbh) hv ha, ht⟩
  · exact fun v t he => hs.tick_awake v t (hmem.1 he).1
  · exact fun v o t he => hs.deliver_awake v o t (hmem.1 he).1
  · exact fun v t he => hs.restart_at_wake v t (hmem.1 he).1
  · exact fun v t h0 ht hv hw => hmem.2 ⟨hs.wake_restart v t h0 (ht.trans hbh) hv hw, ht⟩

/-- Until `b`, every node reads the same at the end of every time. -/
private theorem truncate_reads {rho : Run F E} (hs : rho.StructuralValid) {b : Time} (g : O.Id)
    (v : V)
    {t : Time} (ht : t ≤ b) : (reads (rho.truncate b)).readAt g v t = (reads rho).readAt g v t := by
  obtain ⟨ys, hsplit, hys⟩ := rho.truncate_split hs.sorted b
  have hlen : (rho.truncate b).events.length ≤ rho.events.length := by
    conv_rhs => rw [hsplit, List.length_append]
    exact Nat.le_add_right _ _
  have hcut : Nat.findGreatest (fun i => (rho.truncate b).cutTime i ≤ t)
      (rho.truncate b).events.length =
        Nat.findGreatest (fun i => rho.cutTime i ≤ t) rho.events.length := by
    set m := Nat.findGreatest (fun i => (rho.truncate b).cutTime i ≤ t)
      (rho.truncate b).events.length with hm
    have hle : m ≤ (rho.truncate b).events.length := Nat.findGreatest_le _
    symm
    rw [Nat.findGreatest_eq_iff]
    refine ⟨hle.trans hlen, fun h0 => ?_, fun n hn hnl hc => ?_⟩
    · rw [← Model.Run.truncate_cutTime hsplit hle]
      exact Nat.findGreatest_of_ne_zero hm.symm h0
    · have hn' := cut_le hs hnl (hc.trans ht)
      rw [← Model.Run.truncate_cutTime hsplit hn'] at hc
      exact absurd (Nat.le_findGreatest (P := fun i => (rho.truncate b).cutTime i ≤ t) hn' hc)
        (by omega)
  change (rho.truncate b).readIdx g v (Nat.findGreatest _ _) =
    rho.readIdx g v (Nat.findGreatest _ _)
  refine Eq.trans ?_ (congrArg (rho.readIdx g v) hcut)
  exact congrArg (fun n => (protoOf F E).out g n.st)
    (congrFun (Model.Run.truncate_stateBefore hsplit
      (Nat.findGreatest_le (P := fun i => (rho.truncate b).cutTime i ≤ t) _)) v)


/-- **A run cut short is a run**, with the same reads until then (`CutShort`). -/
theorem cutShort : CutShort := fun F V _ _ E rho hs b hb hbh =>
  ⟨upTo_structural hs hb hbh, fun g v _ ht => by rw [upTo_eq]; exact truncate_reads hs g v ht⟩

end Consensus

end
