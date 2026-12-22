module
public import ConsensusLean.Instances.Goldilocks.DynastyReplay.History

public section

/-! # Counted votes come from signed attestations -/

namespace Consensus.Goldilocks.Dynasty

/-- Progress includes target votes and every counted signer names the current entry. -/
theorem fold_progress_signers {n : Nat} (as : List (FG.Att n)) (s : FG.ChainState n)
    (hsub : s.target ⊆ s.prog) :
    (as.foldl FG.ChainState.processAtt s).target ⊆
      (as.foldl FG.ChainState.processAtt s).prog ∧
    ∀ v ∈ (as.foldl FG.ChainState.processAtt s).prog,
      v ∈ s.prog ∨ ∃ a ∈ as, a.val = v ∧ a.h = s.h ∧ a.T = s.Th := by
  induction as generalizing s with
  | nil => exact ⟨hsub, fun _ h => Or.inl h⟩
  | cons a as ih =>
    have step : (s.processAtt a).target ⊆ (s.processAtt a).prog ∧
        (s.processAtt a).h = s.h ∧ (s.processAtt a).Th = s.Th ∧
        ∀ v ∈ (s.processAtt a).prog,
          v ∈ s.prog ∨ a.val = v ∧ a.h = s.h ∧ a.T = s.Th := by
      unfold FG.ChainState.processAtt
      cases a.fin <;> simp only <;> split_ifs <;>
        simp_all only [Finset.mem_insert, Finset.subset_iff]
      all_goals aesop
    obtain ⟨ht, hp⟩ := ih (s.processAtt a) step.1
    refine ⟨ht, ?_⟩
    intro v hv
    rcases hp v hv with hv | ⟨b, hb, hv, hh, hr⟩
    · rcases step.2.2.2 v hv with hv | hv
      · exact Or.inl hv
      · exact Or.inr ⟨a, List.mem_cons_self, hv⟩
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hv,
        hh.trans step.2.1, hr.trans step.2.2.1⟩

theorem counting_progress_signers {n : Nat} {App : Type}
    (s : ChainState n App) (B : FGBlock n) (hsub : s.target ⊆ s.prog) :
    (countingState s B).target ⊆ (countingState s B).prog ∧
    ∀ v ∈ (countingState s B).prog,
      v ∈ s.prog ∨ ∃ a ∈ B.atts, a.val = v ∧ a.h = s.h ∧ a.T = s.Th := by
  exact fold_progress_signers B.atts { s.toChainState with s := B.slot } hsub

theorem replay_progress_signers (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    s.target ⊆ s.prog ∧ ∀ v ∈ s.prog,
      ∃ a ∈ c.flatMap (·.atts), a.val = v ∧ a.h = s.h ∧ a.T = s.Th := by
  apply replay_induction gp (P := fun c s => s.target ⊆ s.prog ∧ ∀ v ∈ s.prog,
    ∃ a ∈ c.flatMap (·.atts), a.val = v ∧ a.h = s.h ∧ a.T = s.Th) ?_ ?_ hc
  · exact ⟨Finset.Subset.refl _, by simp [initial, FG.ChainState.init]⟩
  · intro c s B t _ ih ht
    have hm := counting_progress_signers s B ih.1
    have own : ∀ v ∈ (countingState s B).prog,
        ∃ a ∈ (c ++ [B]).flatMap (·.atts), a.val = v ∧ a.h = s.h ∧ a.T = s.Th := by
      intro v hv
      rcases hm.2 v hv with hv | ⟨a, ha, he⟩
      · obtain ⟨a, ha, he⟩ := ih.2 v hv
        exact ⟨a, by simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]; exact List.mem_append_left _ ha, he⟩
      · exact ⟨a, by simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]; exact List.mem_append_right _ ha, he⟩
    obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
    obtain ⟨F, hF, hf, _⟩ := finalizedCountingState_eq s.cfg (countingState s B)
    rcases heightEvents_cases gp.toFGParams s.cfg (countingState s B) with
      ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩
    · simp only [he, FG.ChainState.advance, Finset.empty_subset, Finset.notMem_empty,
        false_implies, implies_true, and_self]
    · simp only [he, FG.ChainState.advance, Finset.empty_subset, Finset.notMem_empty,
        false_implies, implies_true, and_self]
    · simp only [he, hf]
      exact ⟨hm.1, fun v hv => by
        simpa only [(countingState_fields s B).1, (countingState_fields s B).2.1]
          using own v hv⟩

/-- The counting state retains precise height pairs, including for timeout votes. -/
theorem counting_named_progress (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s)
    (B : FGBlock gp.n) :
    ∀ v ∈ (countingState s B).prog,
      ∃ a ∈ (c ++ [B]).flatMap (·.atts), a.val = v ∧ a.h = s.h ∧ a.T = s.Th := by
  intro v hv
  have hs := replay_progress_signers gp hc
  rcases (counting_progress_signers s B hs.1).2 v hv with hv | ⟨a, ha, he⟩
  · obtain ⟨a, ha, he⟩ := hs.2 v hv
    exact ⟨a, by simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] using List.mem_append_left B.atts ha, he⟩
  · exact ⟨a, by simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] using List.mem_append_right (c.flatMap (·.atts)) ha, he⟩

theorem fold_finality_signers {n : Nat} (as : List (FG.Att n)) (s : FG.ChainState n)
    (hu : ∀ p ∈ s.pending, ∀ q ∈ s.pending, p.1 = q.1 → p = q) :
    ∀ p ∈ s.pending, ∀ v ∈ (as.foldl FG.ChainState.processAtt s).fin p.1,
      v ∈ s.fin p.1 ∨ ∃ a ∈ as, a.val = v ∧ a.fin = some p := by
  induction as generalizing s with
  | nil => exact fun _ _ _ hv => Or.inl hv
  | cons a as ih =>
    have step : (s.processAtt a).pending = s.pending ∧
        ∀ p ∈ s.pending, ∀ v ∈ (s.processAtt a).fin p.1,
          v ∈ s.fin p.1 ∨ a.val = v ∧ a.fin = some p := by
      unfold FG.ChainState.processAtt
      cases hf : a.fin with
      | none => dsimp only; split_ifs <;> simp
      | some q =>
        dsimp only
        by_cases hq : q ∈ s.pending
        · simp only [hq, ↓reduceIte]
          split_ifs <;> dsimp only
          all_goals
            refine ⟨rfl, ?_⟩
            intro p hp v hv
            by_cases hqp : p.1 = q.1
            · have hpq := hu p hp q hq hqp
              subst p
              simp only [Function.update_self, Finset.mem_insert] at hv
              exact hv.elim (fun h => Or.inr ⟨h.symm, rfl⟩) Or.inl
            · rw [Function.update_of_ne hqp] at hv
              exact Or.inl hv
        · simp only [hq, ↓reduceIte]
          split_ifs <;> exact ⟨rfl, fun _ _ _ hv => Or.inl hv⟩
    intro p hp v hv
    rcases ih (s.processAtt a) (step.1 ▸ hu) p (step.1 ▸ hp) v hv with
      hv | ⟨b, hb, he⟩
    · rcases step.2 p hp v hv with hv | he
      · exact Or.inl hv
      · exact Or.inr ⟨a, List.mem_cons_self, he⟩
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, he⟩

theorem replay_pending_signers (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    ∀ p ∈ s.pending, ∀ v ∈ s.fin p.1,
      ∃ a ∈ c.flatMap (·.atts), a.val = v ∧ a.fin = some p := by
  apply replay_induction gp (P := fun c s => ∀ p ∈ s.pending, ∀ v ∈ s.fin p.1,
    ∃ a ∈ c.flatMap (·.atts), a.val = v ∧ a.fin = some p) ?_ ?_ hc
  · simp [initial, FG.ChainState.init]
  · intro c s B t hc ih ht
    have own : ∀ p ∈ s.pending, ∀ v ∈ (countingState s B).fin p.1,
        ∃ a ∈ (c ++ [B]).flatMap (·.atts), a.val = v ∧ a.fin = some p := by
      intro p hp v hv
      rcases fold_finality_signers B.atts { s.toChainState with s := B.slot }
        (replay_ordered gp hc).unique p hp v hv with hv | ⟨a, ha, he⟩
      · obtain ⟨a, ha, he⟩ := ih p hp v hv
        exact ⟨a, by simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil] using List.mem_append_left B.atts ha, he⟩
      · exact ⟨a, by simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil] using List.mem_append_right (c.flatMap (·.atts)) ha, he⟩
    obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
    obtain ⟨F, hF, hf, _⟩ := finalizedCountingState_eq s.cfg (countingState s B)
    rcases heightEvents_cases gp.toFGParams s.cfg (countingState s B) with
      ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩
    · simp [he, FG.ChainState.advance]
    · simp only [he, FG.ChainState.advance, hf]
      intro p hp v hv
      exact own p ((countingState_fields s B).2.2.2.2 ▸ List.mem_of_mem_filter hp) v hv
    · simp only [he, hf]
      intro p hp v hv
      exact own p ((countingState_fields s B).2.2.2.2 ▸ List.mem_of_mem_filter hp) v hv

theorem counting_named_finality (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s)
    (B : FGBlock gp.n) {p : Nat × Nat} (hp : p ∈ s.pending) :
    ∀ v ∈ (countingState s B).fin p.1,
      ∃ a ∈ (c ++ [B]).flatMap (·.atts), a.val = v ∧ a.fin = some p := by
  intro v hv
  rcases fold_finality_signers B.atts { s.toChainState with s := B.slot }
    (replay_ordered gp hc).unique p hp v hv with hv | ⟨a, ha, he⟩
  · obtain ⟨a, ha, he⟩ := replay_pending_signers gp hc p hp v hv
    exact ⟨a, by simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] using List.mem_append_left B.atts ha, he⟩
  · exact ⟨a, by simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] using List.mem_append_right (c.flatMap (·.atts)) ha, he⟩

theorem stateTransition_crossing_certificate (gp : FGParams)
    {c : List (FGBlock gp.n)} {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (hc : replay gp c = some s) (ht : stateTransition gp s B = some t) (hh : s.h < t.h) :
    ∃ votes, CountedAt gp (c ++ [B]) s.h s.cfg votes (c ++ [B]) ∧
      ∀ v ∈ votes, ∃ a ∈ (c ++ [B]).flatMap (·.atts),
        a.val = v ∧ a.h = s.h ∧ a.T = s.Th := by
  let mid := countingState s B
  let post := finalizedCountingState s.cfg mid
  have hm := counting_progress_signers s B (replay_progress_signers gp hc).1
  have hn := counting_named_progress gp hc B
  have hheight : (heightEvents gp.toFGParams s.cfg mid).h = t.h :=
    congrArg (fun u : ChainState gp.n gp.registry.App => u.h)
      ((stateTransition_eq_some gp).mp ht).2
  obtain ⟨F, hF, hf, _⟩ := finalizedCountingState_eq s.cfg mid
  rcases heightEvents_cases gp.toFGParams s.cfg mid with ⟨hj, _⟩ | ⟨hj, hq, hd, _⟩ | ⟨_, _, he⟩
  · refine ⟨post.target, ⟨c, B, [], s, t, by simp, rfl, hc, ht, rfl, hj.1,
      Or.inr ⟨rfl, hh, Or.inl ⟨hj, rfl⟩⟩⟩, ?_⟩
    intro v hv
    have hv' : v ∈ mid.target := by simpa only [post, hf] using hv
    exact hn v (hm.1 hv')
  · refine ⟨post.prog, ⟨c, B, [], s, t, by simp, rfl, hc, ht, rfl, hq,
      Or.inr ⟨rfl, hh, Or.inr ⟨hj, hd, rfl⟩⟩⟩, ?_⟩
    intro v hv
    exact hn v (by simpa only [post, hf] using hv)
  · have heq : t.h = s.h := by
      rw [he] at hheight
      exact hheight.symm.trans ((finalizedCountingState_fields s.cfg mid).1.trans
        (countingState_fields s B).1)
    omega

end Consensus.Goldilocks.Dynasty

end
