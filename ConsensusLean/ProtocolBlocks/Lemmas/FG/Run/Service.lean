module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.UpTo
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Trace
public import ConsensusLean.Instances.Goldilocks.Spec.Common.Params
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Growing
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Service
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Heights
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.SameState
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Honest

public section

/-! # Finality in good windows (G1.6–G1.8)

What one or two good windows give: an entry is justified, the pair before it is finalized, and a
height is left in bounded time. -/

/-! ## FG good-window service under growing faults (G1.6, G1.7, G1.8 (b))

Retain each window through its own proposal, without requiring its proposer to remain honest.
G1.6 and G1.7's first window are theorem A's core (`Store.window_justifies`); G1.7's second window
is the core again at the actual entry `X`, whose state is the same at every node that holds it
(`σ_eq_of_held`), so its `P_E` is `(h, T_h)`. G1.8 (b) is G1.7 with `T₁ ⪯ T_h`. -/

namespace Consensus.Goldilocks.Store.Growing

variable {P : Params} {ACP : Type} {acp₀ : ACP} {H : Time → Set (Fin P.n)}
  {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}

/-- Retention preserves a good window. When its deadline follows the proposal, pool provenance
supplies a signature already present before the proposal. -/
theorem GoodWindow.upTo (hr : Consensus.Goldilocks.Growing.FGLocalRun acp₀ H U tr)
    {cF a kF i : Nat} {p : Fin P.n} {T Bs Pr : NodeBlock P ACP} {R : Finset (FG.Att P.n)}
    (hw : GoodWindow P ACP H tr cF T a kF p i Bs Pr R) :
    Store.GoodWindow P ACP (H (tr.time i)) (tr.upTo (tr.time i)) cF T a kF p i Bs Pr R := by
  have hs := Trace.upTo_state tr p (i := i) (fun k hk => hr.time_mono hk.le)
  have hrun := hr.upTo (hr.time_nonneg i)
  refine ⟨?_, ?_, ?_, hw.window, ?_, ?_, ?_, ?_, hw.params⟩
  · obtain ⟨hp, hc, hprop, htime, hPr, hpar, hincl⟩ := hw.proposal
    refine ⟨hp, (Trace.upTo_callAt tr).mpr ⟨le_rfl, hc⟩, hprop, htime, ?_⟩
    simpa only [FGTrace.store, hs] using And.intro hPr (And.intro hpar hincl)
  · simpa only [FGTrace.store, hs] using hw.entry
  · simpa only [FGTrace.store, hs] using hw.extends_entry
  · simpa only [FGTrace.store, hs] using hw.quorum
  · simpa only [FGTrace.store, hs] using hw.fgAtts
  · intro r hrR
    by_cases hon : (tr.store p i).OnChain Pr r
    · exact Or.inl (by simpa only [FGTrace.store, hs] using hon)
    · right
      intro hv
      by_cases hdi : P.slotTime (T.slot + a) + 6 * P.Δ ≤ tr.time i
      · obtain ⟨j, ⟨src, hc⟩, hjT⟩ :=
          (hw.emitted r hrR).resolve_left hon (hr.antitone hdi hv)
        exact ⟨j, ⟨src, (Trace.upTo_callAt tr).mpr ⟨hjT.trans hdi, hc⟩⟩, hjT⟩
      · have hp' : r ∈ (FGTrace.store (tr.upTo (tr.time i)) p i).atts := by
          simpa only [FGTrace.store, hs] using (hw.pooled r hrR).resolve_left hon
        obtain ⟨k, hk, hproc⟩ := Store.pool_processed hrun hw.proposal.1 i r hp'
        obtain ⟨l, hl, hsign⟩ := hrun.unforgeable p hw.proposal.1 k r hproc hv
        exact ⟨l, hsign, (hr.time_mono (hl.trans hk).le).trans (le_of_not_ge hdi)⟩
  · simpa only [FGTrace.store, hs] using hw.pooled

/-- The single-window core, retained through the serving proposal. -/
theorem window_justifies (hr : Consensus.Goldilocks.Growing.FGLocalRun acp₀ H U tr)
    {cF a kF i : Nat} {p : Fin P.n} {T Bs Pr : NodeBlock P ACP} {R : Finset (FG.Att P.n)}
    (hw : GoodWindow P ACP H tr cF T a kF p i Bs Pr R) :
    ∃ X, JustifiesEntry P ACP (tr.store p (i + 1)) T ((tr.store p i).σ T.root).h X ∧
      (tr.store p (i + 1)).Anc X Bs ∧
      ((tr.store p (i + 1)).σ X.root).h = ((tr.store p i).σ T.root).h + 1 ∧
      ((tr.store p (i + 1)).σ X.root).Th = X.root ∧
      (((tr.store p i).σ T.root).h, T.root) ∈ ((tr.store p (i + 1)).σ X.root).pending ∧
      (((tr.store p i).σ T.root).previousHeightJustified →
        ((tr.store p (i + 1)).σ X.root).F = ((tr.store p i).σ T.root).J ∧
        ((tr.store p (i + 1)).σ X.root).hF = ((tr.store p i).σ T.root).hj) := by
  have hs : ∀ k, k ≤ i + 1 → (tr.upTo (tr.time i)).state p k = tr.state p k := by
    intro k hk
    exact Trace.upTo_state tr p fun l hl => hr.time_mono (by omega)
  have h := Store.window_justifies (hr.upTo (hr.time_nonneg i)) (hw.upTo hr)
  simpa only [FGTrace.store, hs i (by omega), hs (i + 1) le_rfl] using h

/-- G1.6 at the proposal's own honest cut. -/
theorem previousHeightJustified_entry (P : Params) (ACP : Type) :
    PreviousHeightJustifiedEntry P ACP := by
  intro acp₀ H U tr hr cF T a kF p i Bs Pr R hw hb
  obtain ⟨X, hJ, hXB, -, -, -, hfin⟩ := window_justifies hr hw
  exact ⟨X, hJ, hXB, (hfin hb).1, (hfin hb).2⟩

/-- G1.7 uses each serving node's own honest cut, even across compromise between windows. -/
theorem previousHeightNotJustified_entry (P : Params) (ACP : Type) :
    PreviousHeightNotJustifiedEntry P ACP := by
  intro acp₀ H U tr hr cF T a₀ kF p i Bs Pr R hw _
  obtain ⟨X, hJ, hXB, hh, hTh, hpend, -⟩ := window_justifies hr hw
  have hs := Trace.upTo_state tr p (i := i) (fun k hk => hr.time_mono hk.le)
  have hT : T ∈ (FGTrace.store (tr.upTo (tr.time i)) p i).tree := by
    simpa only [FGTrace.store, hs] using hw.entry.1
  have h1 := (Store.one_le_h (hr.upTo (hr.time_nonneg i)) hw.proposal.1 hT).1
  simp only [FGTrace.store, hs] at h1
  change 1 ≤ ((tr.store p i).σ T.root).h at h1
  have hb : ((tr.store p (i + 1)).σ X.root).previousHeightJustified :=
    ⟨by rw [hJ.2.2.1]; omega, by rw [hJ.2.2.1, hh]⟩
  refine ⟨X, hJ, hXB, hpend, hh, hTh, hb, ?_⟩
  intro a₁ p₁ i₁ Bs₁ Pr₁ R₁ hw₁
  obtain ⟨Z, hJZ, hZB, -, -, -, hfin⟩ := window_justifies hr hw₁
  rw [σ_eq_of_held hr (hr.time_nonneg i₁) (hr.time_nonneg i)
    hw₁.proposal.1 hw.proposal.1 (fun k hk => hr.time_mono hk.le)
    (fun k hk => hr.time_mono (by omega)) hw₁.entry.1 hJ.1] at hfin
  obtain ⟨hF, hhF⟩ := hfin hb
  exact ⟨Z, hJZ.1, hZB, hF.trans hJ.2.2.2.1, hhF.trans hJ.2.2.1⟩

/-- G1.8(b), transferring the finalized entry between independently honest windows. -/
theorem coverage (P : Params) (ACP : Type) : Coverage P ACP := by
  intro acp₀ H U tr hr cF T₁ T a₀ kF p i Bs Pr R hw hnb hT₁T X hJX hXB
    a₁ p₁ i₁ Bs₁ Pr₁ R₁ hw₁
  obtain ⟨X', hJ', hX'B, -, hh', -, -, hZ⟩ :=
    previousHeightNotJustified_entry P ACP acp₀ H U tr hr cF T a₀ kF p i Bs Pr R hw hnb
  have r₀ := hr.upTo (hr.time_nonneg i)
  have r₁ := hr.upTo (hr.time_nonneg i₁)
  have hs₀ : ∀ k, k ≤ i + 1 → (tr.upTo (tr.time i)).state p k = tr.state p k := by
    intro k hk
    exact Trace.upTo_state tr p fun l hl => hr.time_mono (by omega)
  have hs₁ : ∀ k, k ≤ i₁ + 1 → (tr.upTo (tr.time i₁)).state p₁ k = tr.state p₁ k := by
    intro k hk
    exact Trace.upTo_state tr p₁ fun l hl => hr.time_mono (by omega)
  have coh₀ : Coherent (tr.store p (i + 1)).tree := by
    have h := r₀.coherent.mono (r₀.tree_subset p hw.proposal.1 (i + 1))
    simpa only [FGTrace.store, hs₀ (i + 1) le_rfl] using h
  have coh₁ : Coherent (tr.store p₁ (i₁ + 1)).tree := by
    have h := r₁.coherent.mono (r₁.tree_subset p₁ hw₁.proposal.1 (i₁ + 1))
    simpa only [FGTrace.store, hs₁ (i₁ + 1) le_rfl] using h
  have hjlt : ∀ B ∈ (tr.store p (i + 1)).tree,
      ((tr.store p (i + 1)).σ B.root).hj < ((tr.store p (i + 1)).σ B.root).h := by
    intro B hB
    have hB' : B ∈ (FGTrace.store (tr.upTo (tr.time i)) p (i + 1)).tree := by
      simpa only [FGTrace.store, hs₀ (i + 1) le_rfl] using hB
    simpa only [FGTrace.store, hs₀ (i + 1) le_rfl] using
      (Store.one_le_h r₀ hw.proposal.1 hB').2
  have hXX : X = X' := by
    rcases Goldilocks.Anc.total coh₀ hXB hX'B with h | h
    · by_contra hne
      have := (hJ'.2.2.2.2 X hJX.1 hJX.2.1 h hne).1
      have := hjlt X hJX.1
      have := hJX.2.2.1
      omega
    · by_contra hne
      have := (hJX.2.2.2.2 X' hJ'.1 hJ'.2.1 h (Ne.symm hne)).1
      have := hjlt X' hJ'.1
      have := hJ'.2.2.1
      omega
  rw [← hXX] at hZ
  obtain ⟨Z, hZt, hZB, hF, -⟩ := hZ a₁ p₁ i₁ Bs₁ Pr₁ R₁ hw₁
  have hX₁ : X ∈ (tr.store p₁ (i₁ + 1)).tree := by
    have hw' := hw₁.upTo hr
    simpa only [FGTrace.store, hs₁ (i₁ + 1) le_rfl] using
      Store.store_tree_mono r₁ hw₁.proposal.1 (Nat.le_succ i₁) hw'.entry.1
  have transfer := fun {A B} (h : (tr.store p (i + 1)).Anc A B)
      (hB : B ∈ (tr.store p₁ (i₁ + 1)).tree) =>
    anc_transfer hr (hr.time_nonneg i) (hr.time_nonneg i₁) hw.proposal.1 hw₁.proposal.1
      (fun k hk => hr.time_mono (by omega)) (fun k hk => hr.time_mono (by omega)) h hB
  have hTX := transfer hJX.2.1 hX₁
  have hTt : T ∈ (tr.store p₁ (i₁ + 1)).tree := by
    by_cases hTe : T = X
    exacts [hTe ▸ hX₁, (Goldilocks.Anc.mem hTX hTe).1]
  have hT₁T' : (tr.store p (i + 1)).Anc T₁ T := by
    apply hT₁T.mono
    intro B hB
    have hB' : B ∈ (FGTrace.store (tr.upTo (tr.time i)) p i).tree := by
      simpa only [FGTrace.store, hs₀ i (by omega)] using hB
    simpa only [FGTrace.store, hs₀ (i + 1) le_rfl] using
      Store.store_tree_mono r₀ hw.proposal.1 (Nat.le_succ i) hB'
  refine ⟨Z, hZt, hZB, ?_, T, hTt, hF.symm, transfer hT₁T' hTt⟩
  have := (Goldilocks.Anc.slot_le coh₁ hZB).1
  have := (Goldilocks.Anc.slot_le coh₀ hXB).1
  have := (Goldilocks.Anc.slot_le coh₀ hT₁T').1
  have := hw.window.2
  have := hw₁.window.2
  omega

end Consensus.Goldilocks.Store.Growing

/-! ## FG crossing at independently honest proposal and observation cuts (G1.8 (a))

From slot `u + max(δ_t, r)` on, the honest proposal of each `g`-slot window includes a progress
quorum of current-entry attestations, with a mature entry, so the height is left there at the
latest. -/

namespace Consensus.Goldilocks.Store.Growing

/-- G1.8(a): the observing node and each proposal need honesty only at their own cuts. -/
theorem crossing (P : Params) (ACP : Type) : Crossing P ACP := by
  intro acp₀ H U tr hr y k C T g r hy hC hT hTC _ _ hCs hw
  let rt := tr.upTo (tr.time k)
  have rr := hr.upTo (hr.time_nonneg k)
  have hs : FGTrace.store rt y k = tr.store y k := by
    exact congrArg Prod.fst (Trace.upTo_state tr y (fun l hl => hr.time_mono hl.le))
  have coh : Coherent (tr.store y k).tree := by
    rw [← hs]
    exact rr.coherent.mono (rr.tree_subset y hy k)
  have step : ∀ {W : NodeBlock P ACP} {pr}, W ∈ (tr.store y k).tree → W.parent = some pr →
      P.fg.stateTransition ((tr.store y k).σ pr) W.fgView = some ((tr.store y k).σ W.root) := by
    intro W pr hW hp
    rw [← hs] at hW ⊢
    exact Store.step_σ rr hy hW hp
  have height : ∀ {A W : NodeBlock P ACP}, (tr.store y k).Anc A W →
      ((tr.store y k).σ A.root).h ≤ ((tr.store y k).σ W.root).h ∧
      (((tr.store y k).σ W.root).h = ((tr.store y k).σ A.root).h →
        ((tr.store y k).σ W.root).Th = ((tr.store y k).σ A.root).Th ∧
        ((tr.store y k).σ A.root).prog ⊆ ((tr.store y k).σ W.root).prog) := by
    intro A W h
    rw [← hs] at h ⊢
    exact Store.anc_h rr hy h
  have parent_height : ∀ {E E' : NodeBlock P ACP}, ((tr.store y k).σ E.root).Th = E.root →
      ParentIn (tr.store y k).tree E' E →
      ((tr.store y k).σ E'.root).h < ((tr.store y k).σ E.root).h := by
    intro E E' h hp
    rw [← hs] at h hp ⊢
    exact Store.entry_parent rr hy h hp
  have row : ∀ {W : NodeBlock P ACP} {x : FG.Att P.n}, W ∈ (tr.store y k).tree →
      x ∈ W.fgPayload → ∃ W', ParentIn (tr.store y k).tree W' W ∧
        x.h ≤ ((tr.store y k).σ W'.root).h := by
    intro W x hW hx
    rw [← hs] at hW ⊢
    exact Store.row_parent rr hy hW hx
  have hM := le_max_left P.δt r
  have hM' := le_max_right P.δt r
  obtain ⟨Y, Pr, p, j, hP, hYC, hwY, hYw, hq⟩ := hw (T.slot + max P.δt r) (by omega) (by omega)
  have hq' := hq (by omega)
  have hYt : Y ∈ (tr.store y k).tree := by
    by_cases hYC' : Y = C
    exacts [hYC' ▸ hC, (Goldilocks.Anc.mem hYC hYC').1]
  have hTY : (tr.store y k).Anc T Y := by
    rcases Goldilocks.Anc.total coh hTC hYC with h | h
    · exact h
    · have := (Goldilocks.Anc.slot_le coh h).1
      omega
  have hTne : Y ≠ T := by rintro rfl; omega
  obtain ⟨Pr', hTPr, hPrY⟩ := hTY.cases_tail.resolve_left hTne
  obtain ⟨hpH, -, -, -, hPrp, hYpar, hP5⟩ := hP
  have he : Pr' = Pr := hr.coherent.1
    (hr.tree_subset y k (tr.time k) (hr.time_nonneg k) (fun l hl => hr.time_mono hl.le) hy hPrY.1)
    (hr.tree_subset p j (tr.time j) (hr.time_nonneg j) (fun l hl => hr.time_mono hl.le) hpH hPrp)
    (Option.some.inj (hPrY.2.2.symm.trans hYpar))
  rw [he] at hTPr hPrY
  have hPrt := hPrY.1
  have hle := height hTPr
  by_cases hPh : ((tr.store y k).σ Pr.root).h = ((tr.store y k).σ T.root).h
  swap
  · have := (Goldilocks.Anc.slot_le coh (.single hPrY)).1
    exact ⟨Pr, hPrt, hTPr, (Relation.ReflTransGen.single hPrY).trans hYC, by omega, by omega⟩
  refine ⟨Y, hYt, hTY, hYC, ?_, by omega⟩
  have hPrTh : ((tr.store y k).σ Pr.root).Th = T.root := (hle.2 hPh).1.trans hT.2
  have es := Store.entry_slot rr hy (hs ▸ hPrt)
  rw [hs] at es
  obtain ⟨E, hE, hEr, hEs⟩ := es
  rw [coh.1 hE hT.1 (hEr.trans hPrTh)] at hEs
  have transfer : ∀ {A B : NodeBlock P ACP}, (tr.store p j).Anc A B →
      B ∈ (tr.store y k).tree → (tr.store y k).Anc A B := by
    intro A B h hB
    exact anc_transfer hr (hr.time_nonneg j) (hr.time_nonneg k) hpH hy
      (fun l hl => hr.time_mono hl.le) (fun l hl => hr.time_mono hl.le) h hB
  have hrows : ∀ x ∈ (tr.store p j).atts, x.h = ((tr.store y k).σ T.root).h → x.T = T.root →
      x.val ∈ ((tr.store y k).σ Pr.root).prog ∨ ∃ a ∈ Y.fgPayload, a.val = x.val ∧
        a.h = ((tr.store y k).σ Pr.root).h ∧ a.T = ((tr.store y k).σ Pr.root).Th := by
    intro x hx hxh hxT
    by_cases hon : (tr.store p j).OnChain Pr x
    · left
      obtain ⟨X, -, hXPr, hxX⟩ := hon
      have hXPr' := transfer hXPr hPrt
      have hXt : X ∈ (tr.store y k).tree := by
        by_cases hXe : X = Pr
        exacts [hXe ▸ hPrt, (Goldilocks.Anc.mem hXPr' hXe).1]
      obtain ⟨X', hX'X, hxX'⟩ := row hXt hxX
      rcases Goldilocks.Anc.total coh hXPr' hTPr with hXT | hTX
      · exfalso
        rcases (Relation.ReflTransGen.head hX'X hXT).cases_tail with rfl | ⟨T', hX'T', hT'T⟩
        · have := (Goldilocks.Anc.slot_le coh hXT).1
          have := coh.2 _ hX'X.1 _ hX'X.2.1 hX'X.2.2
          omega
        · have := (height hX'T').1
          have := parent_height hT.2 hT'T
          omega
      have hTX' : (tr.store y k).Anc T X' := by
        rcases hTX.cases_tail with rfl | ⟨Z, hTZ, hZX⟩
        · have := parent_height hT.2 hX'X
          omega
        · obtain rfl : Z = X' :=
            coh.1 hZX.1 hX'X.1 (Option.some.inj (hZX.2.2.symm.trans hX'X.2.2))
          exact hTZ
      have h1 := height hTX'
      have h2 := (height ((Relation.ReflTransGen.single hX'X).trans hXPr')).1
      have hX'h : ((tr.store y k).σ X'.root).h = ((tr.store y k).σ T.root).h := by omega
      have hX'T := (h1.2 hX'h).1
      have h3 := height hXPr'
      rcases Store.step_entry (step hX'X.2.1 hX'X.2.2) with ⟨hh, -, -, hp, -⟩ | ⟨hh, -, -⟩
      · exact (h3.2 (by omega)).2 (hp _ (Or.inr ⟨x, hxX, rfl, by omega,
          hxT.trans (hT.2.symm.trans hX'T.symm)⟩))
      · omega
    · right
      have hv : x.h = ((tr.store p j).σ Pr.root).h ∧ x.T = ((tr.store p j).σ Pr.root).Th := by
        rw [σ_eq_of_held hr (hr.time_nonneg j) (hr.time_nonneg k) hpH hy
          (fun l hl => hr.time_mono hl.le) (fun l hl => hr.time_mono hl.le) hPrp hPrt]
        exact ⟨by omega, hxT.trans hPrTh.symm⟩
      exact ⟨x, hP5 x hx hv.1 hv.2 hon, rfl, by omega, hxT.trans hPrTh.symm⟩
  rcases Store.step_entry (step hYt hYpar) with ⟨-, -, -, hp, hto⟩ | ⟨hh, -, -⟩
  · rw [σ_eq_of_held hr (hr.time_nonneg j) (hr.time_nonneg k) hpH hy
      (fun l hl => hr.time_mono hl.le) (fun l hl => hr.time_mono hl.le) hPrp hPrt] at hq'
    refine absurd ⟨P.fg.quorum.mono ?_ hq', ?_⟩ hto
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
      obtain ⟨hx, hx'⟩ := List.mem_filter.1 hx
      obtain ⟨hxh, hxT⟩ := of_decide_eq_true hx'
      exact hp _ (hrows x hx hxh hxT)
    · change ((tr.store y k).σ Pr.root).ThSlot + P.δt ≤ Y.slot
      omega
  · omega

end Consensus.Goldilocks.Store.Growing

end
