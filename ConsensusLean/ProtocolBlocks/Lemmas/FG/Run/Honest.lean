module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.UpTo
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client

public section

/-! # Validators that turn faulty later

A run cut at a time `d`, seen by the validators still honest then, is a run with a fixed set of
faulty validators. -/

namespace Consensus.Goldilocks

namespace Trace

variable {N S L : Type} (tr : Trace N S L) {d : Time}

theorem upTo_label (i : Nat) :
    (tr.upTo d).label i = if tr.time i ≤ d then tr.label i else none := rfl

theorem upTo_time : (tr.upTo d).time = tr.time := rfl

theorem upTo_node : (tr.upTo d).node = tr.node := rfl

theorem upTo_post : (tr.upTo d).post = tr.post := rfl

theorem upTo_awake (y : N) (t : Time) : (tr.upTo d).awake y t ↔ tr.awake y t ∧ t ≤ d := Iff.rfl

/-- A call of the prefix is a call of the run at a time `≤ d`. -/
theorem upTo_callAt {y : N} {i : Nat} {ℓ : L} :
    (tr.upTo d).CallAt y i ℓ ↔ tr.time i ≤ d ∧ tr.CallAt y i ℓ := by
  unfold Trace.CallAt
  rw [upTo_label, upTo_node]
  by_cases h : tr.time i ≤ d <;> simp [h]

/-- At a cut at a time `≤ d`, the prefix has exactly the run's calls. -/
theorem upTo_callAt_of_le {y : N} {i : Nat} {ℓ : L} (h : tr.time i ≤ d) :
    (tr.upTo d).CallAt y i ℓ ↔ tr.CallAt y i ℓ := by
  rw [upTo_callAt]
  exact and_iff_right h

/-- Before a cut whose earlier cuts are all at times `≤ d`, the prefix holds the run's state. -/
theorem upTo_state (y : N) : ∀ {i : Nat}, (∀ k < i, tr.time k ≤ d) →
    (tr.upTo d).state y i = tr.state y i
  | 0, _ => rfl
  | i + 1, h => by
    have hl : (tr.upTo d).label i = tr.label i := by simp [upTo_label, h i (Nat.lt_succ_self i)]
    have ih := upTo_state y (i := i) fun k hk => h k (Nat.lt_succ_of_lt hk)
    simp only [Trace.state]
    rw [hl, ih]
    rfl

/-- Every state of the prefix is a state of the run before a cut whose earlier cuts are all at
times `≤ d` (in a run whose cuts are in time order). -/
theorem upTo_state_exists (hmono : Monotone tr.time) (y : N) :
    ∀ i, ∃ i₀ ≤ i, (∀ k < i₀, tr.time k ≤ d) ∧ (tr.upTo d).state y i = tr.state y i₀
  | 0 => ⟨0, le_rfl, fun _ hk => absurd hk (Nat.not_lt_zero _), rfl⟩
  | i + 1 => by
    obtain ⟨i₀, hi₀, hb, hs⟩ := upTo_state_exists hmono y i
    by_cases hi : tr.time i ≤ d
    · have hb' : ∀ k < i + 1, tr.time k ≤ d := fun k hk => (hmono (Nat.lt_succ_iff.mp hk)).trans hi
      exact ⟨i + 1, le_rfl, hb', upTo_state tr y hb'⟩
    · refine ⟨i₀, hi₀.trans (Nat.le_succ i), hb, ?_⟩
      have hl : (tr.upTo d).label i = none := by simp [upTo_label, hi]
      simp only [Trace.state]
      rw [hl, ← hs]
      simp

theorem upTo_label_eq_some {i : Nat} {ℓ : L} :
    (tr.upTo d).label i = some ℓ ↔ tr.time i ≤ d ∧ tr.label i = some ℓ := by
  rw [upTo_label]
  by_cases h : tr.time i ≤ d <;> simp [h]

end Trace

end Consensus.Goldilocks

namespace Consensus.Goldilocks

variable {P : Params}

namespace Growing

variable {ACP : Type} {acp₀ : ACP} {H : Time → Set (Fin P.n)} {U : Set (NodeBlock P ACP)}
  {tr : FGTrace P ACP}

/-- **Retention of the FG contract.** -/
theorem FGLocalRunWith.upTo {law : OnBlockLaw P ACP}
    (h : Growing.FGLocalRunWith law acp₀ H U tr) {d : Time} (hd : 0 ≤ d) :
    Consensus.Goldilocks.FGLocalRunWith law acp₀ (H d) U (tr.upTo d) := by
  have hm := h.time_mono
  have anti : ∀ {t}, t ≤ d → H d ⊆ H t := fun ht => h.antitone ht
  have hstate : ∀ {y i}, tr.time i ≤ d → (tr.upTo d).state y i = tr.state y i :=
    fun hi => Trace.upTo_state tr _ fun _ hk => (hm hk.le).trans hi
  refine
    { coherent := h.coherent
      init := fun y hy => h.init y (anti hd hy)
      exec := fun i ℓ hl hy => ?_
      tree_subset := fun y hy i => ?_
      time_nonneg := h.time_nonneg
      time_mono := hm
      attest_public := fun y hy i src signed hc => ?_
      own_first := fun y hy i B hc hp hs k hk ℓ hck => ?_
      attest_order := fun y hy j src signed hc i ℓ hij hci hti => ?_
      own_payload := fun y hy i B hc hp hs => ?_
      unforgeable := fun y hy i a ha hv => ?_ }
  · obtain ⟨hid, hl⟩ := (Trace.upTo_label_eq_some tr).mp hl
    rw [hstate hid]
    exact h.exec i ℓ hl (anti hid hy)
  · obtain ⟨i₀, -, hb, hs⟩ := Trace.upTo_state_exists tr hm y i
    change ((tr.upTo d).state y i).1.tree ⊆ U
    rw [hs]
    exact h.tree_subset y i₀ d hd hb hy
  · obtain ⟨hid, hc⟩ := (Trace.upTo_callAt tr).mp hc
    exact h.attest_public y i src signed (anti hid hy) hc
  · obtain ⟨hid, hc⟩ := (Trace.upTo_callAt tr).mp hc
    exact h.own_first y i B (anti hid hy) hc hp hs k hk ℓ ((Trace.upTo_callAt tr).mp hck).2
  · obtain ⟨hjd, hc⟩ := (Trace.upTo_callAt tr).mp hc
    exact h.attest_order y j src signed (anti hjd hy) hc i ℓ hij
      ((Trace.upTo_callAt tr).mp hci).2 hti
  · obtain ⟨hid, hc⟩ := (Trace.upTo_callAt tr).mp hc
    change ∀ a ∈ B.fgPayload, a ∈ ((tr.upTo d).state y i).1.atts
    rw [hstate hid]
    exact h.own_payload y i B (anti hid hy) hc hp hs
  · obtain ⟨ℓ, hc, haℓ⟩ := ha
    obtain ⟨hid, hc⟩ := (Trace.upTo_callAt tr).mp hc
    obtain ⟨j, hji, src, hj⟩ := h.unforgeable y i a (anti hid hy) ⟨ℓ, hc, haℓ⟩ (anti hid hv)
    exact ⟨j, hji, src, (Trace.upTo_callAt tr).mpr ⟨(hm hji.le).trans hid, hj⟩⟩

/-- Stock retention specializes the structural block law. -/
theorem FGLocalRun.upTo (h : Growing.FGLocalRun acp₀ H U tr) {d : Time} (hd : 0 ≤ d) :
    Consensus.Goldilocks.FGLocalRun acp₀ (H d) U (tr.upTo d) :=
  FGLocalRunWith.upTo h hd

end Growing

end Consensus.Goldilocks

/-! ## FG execution and signing provenance before compromise

Only node-local execution is retained here. In particular, no invariant requiring an honest
origin is reconstructed for the terminal honest set. -/

namespace Consensus.Goldilocks.Growing

variable {P : Params} {ACP : Type} {acp₀ : ACP} {H : Time → Set (Fin P.n)}
  {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}

/-- The validators still honest at `d` execute the static FG in the retained prefix. -/
theorem FGLocalRun.exec_upTo (hr : FGLocalRun acp₀ H U tr) {d : Time} (hd : 0 ≤ d) :
    Store.FGExec acp₀ (H d) (tr.upTo d) :=
  (hr.upTo hd).toExec

/-- All signatures before a cut bounded by `d`, by a validator honest at `d`, belong to
one serialized client run. No honesty after `d` is required. -/
theorem FGLocalRun.signed_run (hr : FGLocalRun acp₀ H U tr) {d : Time} (hd : 0 ≤ d)
    {v : Fin P.n} (hv : v ∈ H d) (i : Nat) (hi : ∀ k < i, tr.time k ≤ d) :
    ∃ inputs, FG.EntryInputs P.fg inputs ∧
      ∀ j < i, ∀ a, tr.SignAt v j a → a ∈ (FG.Record.run v FG.Record.empty inputs).2 := by
  obtain ⟨inputs, hin, hs⟩ := Store.signed_run_of_exec (hr.exec_upTo hd) hv i
  refine ⟨inputs, hin, fun j hj a ha => hs j hj a ?_⟩
  obtain ⟨src, hc⟩ := ha
  exact ⟨src, (Trace.upTo_callAt tr).mpr ⟨hi j hj, hc⟩⟩

/-- Two signatures made before compromise cannot constitute a slashable pair. -/
theorem FGLocalRun.non_framing (hr : FGLocalRun acp₀ H U tr) {v : Fin P.n}
    {i j : Nat} {a b : FG.Att P.n} (ha : tr.SignAt v i a) (hb : tr.SignAt v j b)
    (hv : v ∈ H (max (tr.time i) (tr.time j))) : ¬ FG.slashable a b := by
  obtain ⟨inputs, hin, hs⟩ := hr.signed_run
    ((hr.time_nonneg i).trans (le_max_left _ _)) hv (max i j + 1) (fun k hk => by
      have hki : k ≤ max i j := Nat.lt_succ_iff.mp hk
      rcases le_total i j with hij | hji
      · exact (hr.time_mono (hki.trans (max_le hij le_rfl))).trans (le_max_right _ _)
      · exact (hr.time_mono (hki.trans (max_le le_rfl hji))).trans (le_max_left _ _))
  exact FG.client_safety P.fg v inputs hin a
    (hs i (Nat.lt_succ_of_le (le_max_left _ _)) a ha) b
    (hs j (Nat.lt_succ_of_le (le_max_right _ _)) b hb)

end Consensus.Goldilocks.Growing

end
