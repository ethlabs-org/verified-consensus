module
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Trace.UpTo
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Premises
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.GenericRun
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees

public section

/-! # Prefix restriction of generic node traces -/

namespace Consensus.Goldilocks

variable {P : Params}

namespace RunTrace

variable {A : NodeAC P} (tr : RunTrace A) {d : Time}

theorem upTo_isCall {y : Fin P.n} {i : Nat} :
    (tr.upTo d).IsCall y i ↔ tr.time i ≤ d ∧ tr.IsCall y i := by
  simp only [IsCall, Trace.upTo_callAt, exists_and_left]

theorem upTo_restartAt {y : Fin P.n} {k : Nat} :
    (tr.upTo d).RestartAt y k ↔ tr.time k ≤ d ∧ tr.RestartAt y k := by
  simp only [RestartAt, Trace.upTo_callAt]
  exact ⟨fun ⟨ℓ, ⟨h, hc⟩, hl⟩ => ⟨h, ℓ, hc, hl⟩, fun ⟨h, ℓ, hc, hl⟩ => ⟨ℓ, ⟨h, hc⟩, hl⟩⟩

theorem upTo_blockCallAt {y : Fin P.n} {k : Nat} {B : A.Blk} :
    (tr.upTo d).BlockCallAt y k B ↔ tr.time k ≤ d ∧ tr.BlockCallAt y k B := by
  simp only [BlockCallAt, Trace.upTo_callAt, exists_and_left]

theorem upTo_ownBlockAt {y : Fin P.n} {k : Nat} {B : A.Blk} :
    (tr.upTo d).OwnBlockAt y k B ↔ tr.time k ≤ d ∧ tr.OwnBlockAt y k B := by
  simp only [OwnBlockAt, upTo_blockCallAt, and_assoc]
  rfl

theorem upTo_signAt {y : Fin P.n} {k : Nat} {a : FG.Att P.n} :
    (tr.upTo d).SignAt y k a ↔ tr.time k ≤ d ∧ tr.SignAt y k a := by
  simp only [SignAt, Trace.upTo_callAt, exists_and_left]

theorem upTo_attCallAt {y : Fin P.n} {k : Nat} {a : FG.Att P.n} :
    (tr.upTo d).AttCallAt y k a ↔ tr.time k ≤ d ∧ tr.AttCallAt y k a := by
  simp only [AttCallAt, Trace.upTo_callAt]

theorem upTo_acceptAt {y : Fin P.n} {k : Nat} {B : A.Blk} :
    (tr.upTo d).AcceptAt y k B ↔ tr.time k ≤ d ∧ tr.AcceptAt y k B := by
  simp only [AcceptAt, Trace.upTo_callAt]

theorem upTo_emitAt {y : Fin P.n} {k : Nat} {m : A.Msg} :
    (tr.upTo d).EmitAt y k m ↔ tr.time k ≤ d ∧ tr.EmitAt y k m := by
  simp only [EmitAt, Trace.upTo_callAt]
  exact ⟨fun ⟨ℓ, ⟨h, hc⟩, he⟩ => ⟨h, ℓ, hc, he⟩, fun ⟨h, ℓ, hc, he⟩ => ⟨ℓ, ⟨h, hc⟩, he⟩⟩

theorem upTo_msgCallAt {y : Fin P.n} {k : Nat} {m : A.Msg} :
    (tr.upTo d).MsgCallAt y k m ↔ tr.time k ≤ d ∧ tr.MsgCallAt y k m := by
  simp only [MsgCallAt, Trace.upTo_callAt]
  exact ⟨fun ⟨ℓ, ⟨h, hc⟩, he⟩ => ⟨h, ℓ, hc, he⟩, fun ⟨h, ℓ, hc, he⟩ => ⟨ℓ, ⟨h, hc⟩, he⟩⟩

theorem upTo_processAttAt {y : Fin P.n} {k : Nat} {a : FG.Att P.n} :
    (tr.upTo d).ProcessAttAt y k a ↔ tr.time k ≤ d ∧ tr.ProcessAttAt y k a := by
  simp only [ProcessAttAt, upTo_attCallAt, upTo_acceptAt]
  constructor
  · rintro (⟨h, hc⟩ | ⟨B, ⟨h, hc⟩, ha⟩)
    exacts [⟨h, Or.inl hc⟩, ⟨h, Or.inr ⟨B, hc, ha⟩⟩]
  · rintro ⟨h, hc | ⟨B, hc, ha⟩⟩
    exacts [Or.inl ⟨h, hc⟩, Or.inr ⟨B, ⟨h, hc⟩, ha⟩]

variable {tr}

/-- In a run whose cuts are in time order, the state before a cut at a time `≤ d` is the run's. -/
theorem upTo_state_of_le (hmono : Monotone tr.time) {y : Fin P.n} {i : Nat}
    (hi : tr.time i ≤ d) : (tr.upTo d).state y i = tr.state y i :=
  Trace.upTo_state tr y fun _ hk => (hmono hk.le).trans hi

theorem upTo_sendOrAdmitAt (hmono : Monotone tr.time) {x : Fin P.n} {i : Nat} {m : A.Msg} :
    (tr.upTo d).SendOrAdmitAt x i m ↔ tr.time i ≤ d ∧ tr.SendOrAdmitAt x i m := by
  simp only [SendOrAdmitAt, Trace.upTo_callAt]
  constructor
  · rintro ⟨ℓ, ⟨h, hc⟩, hm⟩
    rw [upTo_state_of_le hmono h] at hm
    exact ⟨h, ℓ, hc, hm⟩
  · rintro ⟨h, ℓ, hc, hm⟩
    rw [← upTo_state_of_le hmono h] at hm
    exact ⟨ℓ, ⟨h, hc⟩, hm⟩

/-- **A group of the prefix is a group of the run at a time `≤ d`**, and conversely. The two event
suppliers `labels'` and `labels` need to agree only on groups that start at a time `≤ d`. -/
theorem upTo_groupAtWith {labels labels' : EventLabels A}
    (hL : ∀ y j t e, tr.time j ≤ d → labels' y j t e = labels y j t e) {y : Fin P.n} {j : Nat}
    {t : Time} {e : Node.Event A} :
    (tr.upTo d).GroupAtWith labels' y j t e ↔ t ≤ d ∧ tr.GroupAtWith labels y j t e := by
  constructor
  · rintro ⟨hne, hcuts, hev⟩
    have h0 := hcuts 0 (List.length_pos_of_ne_nil hne)
    have ht : tr.time j = t := h0.2.1
    have hjd : tr.time j ≤ d := ((Trace.upTo_label_eq_some tr).mp h0.2.2.2.2).1
    rw [hL y j t e hjd] at hne hcuts hev
    refine ⟨ht ▸ hjd, hne, fun k hk => ?_, hev⟩
    obtain ⟨hn, ht, he, hp, hc⟩ := hcuts k hk
    exact ⟨hn, ht, he, hp, ((Trace.upTo_label_eq_some tr).mp hc).2⟩
  · rintro ⟨htd, hne, hcuts, hev⟩
    have ht : tr.time j = t := (hcuts 0 (List.length_pos_of_ne_nil hne)).2.1
    unfold GroupAtWith
    rw [hL y j t e (ht ▸ htd)]
    refine ⟨hne, fun k hk => ?_, hev⟩
    obtain ⟨hn, ht, he, hp, hc⟩ := hcuts k hk
    exact ⟨hn, ht, he, hp, (Trace.upTo_label_eq_some tr).mpr ⟨ht ▸ htd, hc⟩⟩

/-- A cut of the run at a time `≤ d` stays in its event group in the prefix. -/
theorem upTo_inGroupWith {labels labels' : EventLabels A}
    (hL : ∀ y j t e, tr.time j ≤ d → labels' y j t e = labels y j t e) {y : Fin P.n} {j i : Nat}
    {t : Time} {e : Node.Event A} (htd : t ≤ d) (h : tr.InGroupWith labels y j i t e) :
    (tr.upTo d).InGroupWith labels' y j i t e := by
  have ht : tr.time j = t := (h.1.2.1 0 (List.length_pos_of_ne_nil h.1.1)).2.1
  exact ⟨(upTo_groupAtWith hL).mpr ⟨htd, h.1⟩, by rw [hL y j t e (ht ▸ htd)]; exact h.2⟩

/-- A tick of the prefix is a tick of the run at a time `≤ d`, and conversely. -/
theorem upTo_tickAtWith {labels labels' : EventLabels A}
    (hL : ∀ y j t e, tr.time j ≤ d → labels' y j t e = labels y j t e) {y : Fin P.n} {j : Nat}
    {t : Time} : (tr.upTo d).TickAtWith labels' y j t ↔ t ≤ d ∧ tr.TickAtWith labels y j t := by
  simp only [TickAtWith, upTo_groupAtWith hL, exists_and_left]

/-- An own publication of the run at a time `≤ d` is one of the prefix. -/
theorem upTo_ownPublicationAtWith (hmono : Monotone tr.time) {labels labels' : EventLabels A}
    (hL : ∀ y j t e, tr.time j ≤ d → labels' y j t e = labels y j t e) {y : Fin P.n} {j : Nat}
    {t : Time} (htd : t ≤ d) (h : tr.OwnPublicationAtWith labels y j t) :
    (tr.upTo d).OwnPublicationAtWith labels' y j t := by
  obtain ⟨a, hg, hav, hn, j₀, x, f, hg₀, hle, hk⟩ := h
  have hj : tr.time j = t := (hg.2.1 0 (List.length_pos_of_ne_nil hg.1)).2.1
  have hj₀ : tr.time j₀ = t := (hg₀.2.1 0 (List.length_pos_of_ne_nil hg₀.1)).2.1
  rw [← upTo_state_of_le (y := y) hmono (d := d) (hj ▸ htd)] at hn
  rw [← hL y j₀ t _ (hj₀ ▸ htd)] at hle hk
  refine ⟨a, (upTo_groupAtWith hL).mpr ⟨htd, hg⟩, hav, hn, j₀, x, f,
    (upTo_groupAtWith hL).mpr ⟨htd, hg₀⟩, hle, fun k hk₁ hk₂ => ?_⟩
  obtain ⟨hnk, b, hb, hl⟩ := hk k hk₁ hk₂
  exact ⟨hnk, b, hb, (Trace.upTo_label_eq_some _).mpr
    ⟨(hmono hk₂.le).trans (hj ▸ htd), hl⟩⟩

/-- The stock event suppliers of the prefix and of the run agree on groups at times `≤ d`. -/
theorem upTo_stockLabels (hmono : Monotone tr.time) (proposer : Nat → Fin P.n)
    (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n) (j : Nat) (t : Time)
    (e : Node.Event A) (hj : tr.time j ≤ d) :
    (tr.upTo d).stockLabels proposer dg y j t e = tr.stockLabels proposer dg y j t e := by
  simp only [stockLabels, upTo_state_of_le hmono hj]

theorem upTo_groupAt (hmono : Monotone tr.time) {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {y : Fin P.n} {j : Nat} {t : Time}
    {e : Node.Event A} :
    (tr.upTo d).GroupAt proposer dg y j t e ↔ t ≤ d ∧ tr.GroupAt proposer dg y j t e :=
  upTo_groupAtWith (upTo_stockLabels hmono proposer dg)

theorem upTo_tickAt (hmono : Monotone tr.time) {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {y : Fin P.n} {j : Nat} {t : Time} :
    (tr.upTo d).TickAt proposer dg y j t ↔ t ≤ d ∧ tr.TickAt proposer dg y j t :=
  upTo_tickAtWith (upTo_stockLabels hmono proposer dg)

theorem upTo_inHorizon {t : Time} (htd : t ≤ d) (h : tr.InHorizon t) :
    (tr.upTo d).InHorizon t := by
  obtain ⟨i, _, hi⟩ := h
  exact ⟨i, Or.inr ⟨d, rfl, htd⟩, hi⟩

/-- The AC projection of the prefix is the prefix of the AC projection. -/
theorem upTo_projAC : (tr.upTo d).projAC = tr.projAC.upTo d := by
  simp only [projAC, RunTrace.upTo, Trace.upTo]
  congr 1
  funext i
  by_cases h : tr.time i ≤ d <;> simp [h]

/-- The FG projection of the prefix is the prefix of the FG projection. -/
theorem upTo_projFG : (tr.upTo d).projFG = tr.projFG.upTo d := by
  simp only [projFG, RunTrace.upTo, Trace.upTo]
  congr 1
  funext i
  by_cases h : tr.time i ≤ d <;> simp [h]

theorem upTo_occurs {B : A.Blk} (h : (tr.upTo d).Occurs B) : tr.Occurs B := by
  obtain ⟨y, k, hk⟩ := h
  exact ⟨y, k, ((upTo_blockCallAt tr).mp hk).2⟩

/-- The blocks that the prefix's nodes honest at `d` hold are held while honest in the run. -/
theorem honestBlocks_upTo_subset (hmono : Monotone tr.time) {H : Time → Set (Fin P.n)}
    (hd : 0 ≤ d) : (tr.upTo d).HonestBlocks (H d) ⊆ tr.HonestBlocksAt H := by
  rintro B ⟨y, hy, i, hB⟩
  obtain ⟨i₀, -, hb, hs⟩ := Trace.upTo_state_exists tr hmono y i
  exact ⟨y, i₀, d, hd, hb, hy, hs ▸ hB⟩

end RunTrace

/-- **Retention of `NoColl`.** The blocks occurring in the prefix occur in the run. -/
theorem Compose.NoCollRun.upTo {A : NodeAC P} {dg : Digest (List (FG.Att P.n)) A.Payload}
    {tr : RunTrace A} (h : Compose.NoCollRun dg tr) (d : Time) :
    Compose.NoCollRun dg (tr.upTo d) :=
  Compose.NoCollOn.mono h (Set.insert_subset_insert fun _ hB => RunTrace.upTo_occurs hB)

end Consensus.Goldilocks

end
