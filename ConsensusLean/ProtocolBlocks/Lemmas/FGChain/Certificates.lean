module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition

public section

/-! # The certificates on a chain, for any quorum rule -/

namespace Consensus.Goldilocks.FG

variable (gp : FGParams)

/-- The certificates that a chain state rests on, each made by a block of the chain, and the
attestations of its signers, which are on the chain up to that block. -/
structure FGParams.Certified (c : List (FGBlock gp.n)) (σ : ChainState gp.n) : Prop where
  chain_eq : σ.chain = c
  Th_mem : σ.Th ∈ gp.roots c
  leaves : ∀ j, 1 ≤ j → j < σ.h → ∃ d D x S, d ++ [D] <+: c ∧ gp.LeavesBy d D j x S ∧
    x ∈ gp.roots c ∧ ∀ v ∈ S, ∃ a ∈ gp.chainAtts (d ++ [D]), a.val = v ∧ a.h = j ∧ a.T = x
  final : 1 ≤ σ.hF → ∃ d D S, d ++ [D] <+: c ∧ gp.FinalizesBy d D σ.hF σ.F S ∧
    ∀ v ∈ S, ∃ a ∈ gp.chainAtts (d ++ [D]), a.val = v ∧ a.fin = some (σ.hF, σ.F)
  justified : 1 ≤ σ.hj → ∃ d D S, d ++ [D] <+: c ∧ gp.JustifiesBy d D σ.hj σ.J S ∧
    ∀ v ∈ S, ∃ a ∈ gp.chainAtts (d ++ [D]), a.val = v ∧ a.h = σ.hj ∧ a.T = σ.J ∧ a.timeout = false
  final_justified : 1 ≤ σ.hF → ∃ d D S, d ++ [D] <+: c ∧ gp.JustifiesBy d D σ.hF σ.F S ∧
    ∀ v ∈ S, ∃ a ∈ gp.chainAtts (d ++ [D]), a.val = v ∧ a.h = σ.hF ∧ a.T = σ.F ∧ a.timeout = false

/-- The attestations behind the bits that are still counted, and the justifications of the pending
pairs. -/
private structure Bits (c : List (FGBlock gp.n)) (σ : ChainState gp.n) : Prop where
  pending : ∀ p ∈ σ.pending, ∃ d D S, d ++ [D] <+: c ∧ gp.JustifiesBy d D p.1 p.2 S ∧
    ∀ v ∈ S, ∃ a ∈ gp.chainAtts (d ++ [D]), a.val = v ∧ a.h = p.1 ∧ a.T = p.2 ∧ a.timeout = false
  prog : ∀ v ∈ σ.prog, ∃ a ∈ gp.chainAtts c, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th
  target : ∀ v ∈ σ.target, ∃ a ∈ gp.chainAtts c,
    a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th ∧ a.timeout = false
  fin : ∀ p ∈ σ.pending, ∀ v ∈ σ.fin p.1, ∃ a ∈ gp.chainAtts c, a.val = v ∧ a.fin = some p

private theorem certified_step {c : List (FGBlock gp.n)} {σ σ' : ChainState gp.n}
    {B : FGBlock gp.n} (hc : gp.chainState c = some σ) (h : gp.Certified c σ) (hb : Bits gp c σ)
    (hB : gp.stateTransition σ B = some σ') :
    gp.Certified (c ++ [B]) σ' ∧ Bits gp (c ++ [B]) σ' := by
  have hI := chain_invariants gp c σ hc
  have hjh := hI.2.2.1
  have hpw := hI.2.2.2.2.2.2.1
  have hmem := hI.2.2.2.2.2.2.2.1
  obtain ⟨hch, hTh, hl, hf, hj, hfj⟩ := h
  have lift : ∀ {d : List (FGBlock gp.n)}, d <+: c → d <+: c ++ [B] :=
    fun h => h.trans (List.prefix_append _ _)
  have liftR : ∀ {x}, x ∈ gp.roots c → x ∈ gp.roots (c ++ [B]) := fun h => by
    simp only [FGParams.roots, List.map_append, List.mem_cons, List.mem_append] at h ⊢
    tauto
  have atts_append : gp.chainAtts (c ++ [B]) = gp.chainAtts c ++ B.atts := by
    simp [FGParams.chainAtts]
  have liftA : ∀ {a}, a ∈ gp.chainAtts c → a ∈ gp.chainAtts (c ++ [B]) := fun h => by
    rw [atts_append]; exact List.mem_append_left _ h
  have liftB : ∀ {a}, a ∈ B.atts → a ∈ gp.chainAtts (c ++ [B]) := fun h => by
    rw [atts_append]; exact List.mem_append_right _ h
  have hBr : B.root ∈ gp.roots (c ++ [B]) := by simp [FGParams.roots]
  obtain ⟨-, he⟩ := gp.stateTransition_eq_some.1 hB
  have hcount : B.atts.foldl ChainState.processAtt { σ with s := B.slot } = gp.counting σ B := rfl
  have hP := fun v => @ChainState.mem_foldl_processAtt_prog _ { σ with s := B.slot } B.atts v
  have hT := fun v => @ChainState.mem_foldl_processAtt_target _ { σ with s := B.slot } B.atts v
  have hFi := fun v j => @ChainState.mem_foldl_processAtt_fin _ { σ with s := B.slot } B.atts v j
  rw [hcount, hch] at he
  obtain ⟨f, p, t, hcf⟩ := ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [hcf] at hP hT hFi
  rw [hcount] at hcf
  rw [hcf] at he
  dsimp only at hP hT hFi
  have hprog : ∀ v ∈ p, ∃ a ∈ gp.chainAtts (c ++ [B]), a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th := by
    intro v hv
    rcases hP v hv with hv | ⟨a, ha, h'⟩
    · obtain ⟨a, ha, h'⟩ := hb.prog v hv; exact ⟨a, liftA ha, h'⟩
    · exact ⟨a, liftB ha, h'⟩
  have htarget : ∀ v ∈ t, ∃ a ∈ gp.chainAtts (c ++ [B]),
      a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th ∧ a.timeout = false := by
    intro v hv
    rcases hT v hv with hv | ⟨a, ha, h'⟩
    · obtain ⟨a, ha, h'⟩ := hb.target v hv; exact ⟨a, liftA ha, h'⟩
    · exact ⟨a, liftB ha, h'⟩
  have hfinB : ∀ r ∈ σ.pending, ∀ v ∈ f r.1, ∃ a ∈ gp.chainAtts (c ++ [B]),
      a.val = v ∧ a.fin = some r := by
    intro r hr v hv
    rcases hFi v r.1 hv with hv | ⟨a, ha, hav, r', hr', hfa, hre⟩
    · obtain ⟨a, ha, h'⟩ := hb.fin r hr v hv; exact ⟨a, liftA ha, h'⟩
    · exact ⟨a, liftB ha, hav, eq_of_pairwise_fst_lt hpw hr' hr hre ▸ hfa⟩
  obtain ⟨F, hF, σ₁, rfl, h₁, hcase⟩ := QuorumStep.heightEvents_cases (gp.quorum.On c) gp.δt
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t, chain := c ++ [B] }
  rw [he] at hcase
  have hfin : σ'.hF = hF ∧ σ'.F = F := by
    rcases hcase with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl⟩
  have final' : 1 ≤ σ'.hF → ∃ d D S, d ++ [D] <+: c ++ [B] ∧ gp.FinalizesBy d D σ'.hF σ'.F S ∧
      ∀ v ∈ S, ∃ a ∈ gp.chainAtts (d ++ [D]), a.val = v ∧ a.fin = some (σ'.hF, σ'.F) := by
    rw [hfin.1, hfin.2]
    intro h1
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨hm, hq⟩
    · obtain ⟨d, D, S, hd, hS, hv⟩ := hf h1
      exact ⟨d, D, S, lift hd, hS, hv⟩
    · exact ⟨c, B, f hF, List.prefix_rfl,
        ⟨σ, σ', hc, hB, hq, hm, by rw [hcf], hfin.1, hfin.2⟩, hfinB (hF, F) hm⟩
  have pend₀ : ∀ p ∈ σ.pending, ∃ d D S, d ++ [D] <+: c ++ [B] ∧ gp.JustifiesBy d D p.1 p.2 S ∧
      ∀ v ∈ S, ∃ a ∈ gp.chainAtts (d ++ [D]),
        a.val = v ∧ a.h = p.1 ∧ a.T = p.2 ∧ a.timeout = false := fun p hp =>
    let ⟨d, D, S, hd, hS⟩ := hb.pending p hp
    ⟨d, D, S, lift hd, hS⟩
  have fjust' : 1 ≤ σ'.hF → ∃ d D S, d ++ [D] <+: c ++ [B] ∧ gp.JustifiesBy d D σ'.hF σ'.F S ∧
      ∀ v ∈ S, ∃ a ∈ gp.chainAtts (d ++ [D]),
        a.val = v ∧ a.h = σ'.hF ∧ a.T = σ'.F ∧ a.timeout = false := by
    rw [hfin.1, hfin.2]
    intro h1
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨hm, -⟩
    · obtain ⟨d, D, S, hd, hS⟩ := hfj h1
      exact ⟨d, D, S, lift hd, hS⟩
    · exact pend₀ (hF, F) hm
  have leaves₀ : ∀ j, 1 ≤ j → j < σ.h → ∃ d D x S, d ++ [D] <+: c ++ [B] ∧
      gp.LeavesBy d D j x S ∧ x ∈ gp.roots (c ++ [B]) ∧
      ∀ v ∈ S, ∃ a ∈ gp.chainAtts (d ++ [D]), a.val = v ∧ a.h = j ∧ a.T = x := by
    intro j h1 h2
    obtain ⟨d, D, x, S, hd, hS, hx, hv⟩ := hl j h1 h2
    exact ⟨d, D, x, S, lift hd, hS, liftR hx, hv⟩
  have leaves' : ∀ S, gp.LeavesBy c B σ.h σ.Th S →
      (∀ v ∈ S, ∃ a ∈ gp.chainAtts (c ++ [B]), a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th) →
      ∀ j, 1 ≤ j → j < σ.h + 1 → ∃ d D x S, d ++ [D] <+: c ++ [B] ∧ gp.LeavesBy d D j x S ∧
        x ∈ gp.roots (c ++ [B]) ∧
        ∀ v ∈ S, ∃ a ∈ gp.chainAtts (d ++ [D]), a.val = v ∧ a.h = j ∧ a.T = x := by
    intro S hS hv j h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
    · exact leaves₀ j h1 h2
    · exact ⟨c, B, σ.Th, S, List.prefix_rfl, hS, liftR hTh, hv⟩
  have just₀ : 1 ≤ σ.hj → ∃ d D S, d ++ [D] <+: c ++ [B] ∧ gp.JustifiesBy d D σ.hj σ.J S ∧
      ∀ v ∈ S, ∃ a ∈ gp.chainAtts (d ++ [D]),
        a.val = v ∧ a.h = σ.hj ∧ a.T = σ.J ∧ a.timeout = false := fun h1 =>
    let ⟨d, D, S, hd, hS, hv⟩ := hj h1
    ⟨d, D, S, lift hd, hS, hv⟩
  rcases hcase with ⟨hq, e⟩ | ⟨-, ht, e⟩ | ⟨-, -, e⟩
  · have hJ : gp.JustifiesBy c B σ.h σ.Th t :=
      ⟨σ, σ', hc, hB, ((QuorumStep.justifies_iff _ _).1 hq).1, rfl, rfl, by rw [e]; rfl,
        by rw [hcf]⟩
    have h1 : σ'.h = σ.h + 1 ∧ σ'.hj = σ.h ∧ σ'.J = σ.Th := by rw [e]; exact ⟨rfl, rfl, rfl⟩
    refine ⟨⟨by rw [e]; rfl, by rw [e]; exact hBr, ?_, final', fun _ => ?_, fjust'⟩, ?_⟩
    · rw [h1.1]
      exact leaves' t (Or.inl hJ) fun v hv =>
        (htarget v hv).imp fun a h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · rw [h1.2.1, h1.2.2]
      exact ⟨c, B, t, List.prefix_rfl, hJ, htarget⟩
    · rw [e]
      refine ⟨fun r hr => ?_, by simp [ChainState.advance], by simp [ChainState.advance],
        fun r hr v hv => ?_⟩
      · rcases List.mem_append.1 (List.mem_of_mem_drop hr) with hr | hr
        · exact pend₀ r (List.mem_of_mem_filter hr)
        · simp only [List.mem_singleton] at hr
          subst hr
          exact ⟨c, B, t, List.prefix_rfl, hJ, htarget⟩
      rcases List.mem_append.1 (List.mem_of_mem_drop hr) with hr | hr
      · have hr' := List.mem_of_mem_filter hr
        have hne : r.1 ≠ σ.h := by have := hmem r hr'; omega
        simp only [ChainState.advance, Function.update_of_ne hne] at hv
        exact hfinB r hr' v hv
      · simp only [List.mem_singleton] at hr
        subst hr
        simp [ChainState.advance] at hv
  · have hh : σ'.h = σ.h + 1 ∧ σ'.hj = σ.hj ∧ σ'.J = σ.J := by rw [e]; exact ⟨rfl, rfl, rfl⟩
    refine ⟨⟨by rw [e]; rfl, by rw [e]; exact hBr, ?_, final', ?_, fjust'⟩, ?_⟩
    · rw [hh.1]
      exact leaves' p (Or.inr ⟨σ, σ', hc, hB, ((QuorumStep.timesOut_iff _ _ _).1 ht).1, rfl, rfl,
        hh.1, by omega, by rw [hcf]⟩) hprog
    · rw [hh.2.1, hh.2.2]; exact just₀
    · rw [e]
      exact ⟨fun r hr => pend₀ r (List.mem_of_mem_filter hr), by simp [ChainState.advance],
        by simp [ChainState.advance], fun r hr => hfinB r (List.mem_of_mem_filter hr)⟩
  · have hh : σ'.h = σ.h ∧ σ'.hj = σ.hj ∧ σ'.J = σ.J ∧ σ'.Th = σ.Th := by
      rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨⟨by rw [e], by rw [hh.2.2.2]; exact liftR hTh, by rw [hh.1]; exact leaves₀,
      final', by rw [hh.2.1, hh.2.2.1]; exact just₀, fjust'⟩, ?_⟩
    rw [e]
    exact ⟨fun r hr => pend₀ r (List.mem_of_mem_filter hr), hprog, htarget,
      fun r hr => hfinB r (List.mem_of_mem_filter hr)⟩

/-- Every state of a chain is certified on that chain. -/
theorem FGParams.certified {c : List (FGBlock gp.n)} {σ : ChainState gp.n}
    (h : gp.chainState c = some σ) : gp.Certified c σ := by
  refine (gp.chainState_induction (P := fun c σ => gp.Certified c σ ∧ Bits gp c σ) ?_
    (fun _ _ _ _ hc ih hB => certified_step gp hc ih.1 ih.2 hB) h).1
  exact ⟨⟨rfl, by simp [ChainState.init, FGParams.roots],
    fun j h1 h2 => by simp [ChainState.init] at h2; omega,
    fun h => by simp [ChainState.init] at h, fun h => by simp [ChainState.init] at h,
    fun h => by simp [ChainState.init] at h⟩,
    by simp [ChainState.init], by simp [ChainState.init], by simp [ChainState.init],
    by simp [ChainState.init]⟩

end Consensus.Goldilocks.FG

end
