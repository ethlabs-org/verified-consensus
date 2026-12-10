module
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Execution

public section

/-! # Actual rows retained by crossing replay steps -/

namespace Consensus.Goldilocks.Generic.ReplayRows

theorem selected_progress_rows {gp : FG.FGParams} {ι : Type} {K : QuorumFamily ι gp.n}
    {rule : FG.CountingRule gp.n} (E : FGExecution gp K rule) {c : List E.Block} {s : E.State}
    (hr : E.replay c = some s) :
    ∀ v ∈ (E.view s).prog, ∃ W ∈ c, ∃ a ∈ (E.block W).atts,
      a.val = v ∧ rule.Counts (E.view s).h (E.view s).Th a := by
  apply E.replay_induction (P := fun c s =>
    ∀ v ∈ (E.view s).prog, ∃ W ∈ c, ∃ a ∈ (E.block W).atts,
      a.val = v ∧ rule.Counts (E.view s).h (E.view s).Th a) ?_ ?_ hr
  · rw [E.initial_view]
    simp [FG.ChainState.init]
  intro c s B t hc ih ht v hv
  classical
  rw [(E.step_sound _ _ _ ht).2.2] at hv ⊢
  obtain ⟨f, p, q, he⟩ := rule.foldl_eq
    { E.view s with s := (E.block B).slot } (E.block B).atts
  rw [he] at hv ⊢
  dsimp only at hv ⊢
  obtain ⟨F, hF, σ, rfl, -, hcase⟩ := @FG.QuorumStep.heightEvents_cases gp.n
    (K.model (E.index s)).Q (Classical.decPred _) gp.δt
    { E.view s with s := (E.block B).slot, L := (E.block B).root, fin := f, prog := p, target := q }
  rcases hcase with ⟨_, he'⟩ | ⟨_, _, he'⟩ | ⟨_, _, he'⟩ <;> rw [he'] at hv ⊢
  · simp [FG.ChainState.advance] at hv
  · simp [FG.ChainState.advance] at hv
  have hvp : v ∈ ((E.block B).atts.foldl rule.process
      { E.view s with s := (E.block B).slot }).prog := by simpa [he] using hv
  rcases rule.mem_foldl_prog hvp with hv | ⟨a, ha, hav, hc⟩
  · obtain ⟨W, hW, a, ha, hav, hc⟩ := ih v hv
    exact ⟨W, List.mem_append_left _ hW, a, ha, hav, hc⟩
  · exact ⟨B, by simp, a, ha, hav, hc⟩

/-- The tested signer set is retained alongside its actual prefix rows.
Receipt adapters can identify the target/progress test, rather than replacing
it by an arbitrary quorum of the same installed configuration. -/
theorem selected_cross_rows {gp : FG.FGParams} {ι : Type} {K : QuorumFamily ι gp.n}
    {rule : FG.CountingRule gp.n} (E : FGExecution gp K rule) {c : List E.Block} {s t : E.State} {B : E.Block}
    (hr : E.replay c = some s) (ht : E.step s B = some t)
    (hh : (E.view s).h < (E.view t).h) :
    ∃ Q, @FG.QuorumStep.Tested gp.n (K.model (E.index s)).Q (Classical.decPred _)
        { (E.block B).atts.foldl rule.process
          { E.view s with s := (E.block B).slot } with L := (E.block B).root } Q ∧
      ∀ v ∈ Q, ∃ W ∈ c ++ [B], ∃ a ∈ (E.block W).atts,
        a.val = v ∧ rule.Counts (E.view s).h (E.view s).Th a := by
  classical
  have hsub := rule.foldl_target_subset
    { E.view s with s := (E.block B).slot } (E.block B).atts (E.invariant hr).target_subset
  have hstep := (E.step_sound _ _ _ ht).2.2
  obtain ⟨f, p, q, hfold⟩ := rule.foldl_eq
    { E.view s with s := (E.block B).slot } (E.block B).atts
  have hcross : (E.view t).h = (E.view s).h + 1 := by
    rcases E.step_ThSlot ht with ⟨he, _, _⟩ | ⟨he, _, _⟩
    · omega
    · exact he
  have hc := @FG.QuorumStep.crossing_test gp.n (K.model (E.index s)).Q
    (Classical.decPred _) gp.δt
    { (E.block B).atts.foldl rule.process
      { E.view s with s := (E.block B).slot } with L := (E.block B).root }
    hsub (by rw [← hstep, hfold]; exact hcross)
  obtain ⟨Q, hQ, hQsub⟩ := hc
  refine ⟨Q, hQ, ?_⟩
  intro v hv
  rcases rule.mem_foldl_prog (hQsub hv) with hv | ⟨a, ha, hav, hc⟩
  · obtain ⟨W, hW, a, ha, hav, hc⟩ := selected_progress_rows E hr v hv
    exact ⟨W, List.mem_append_left _ hW, a, ha, hav, hc⟩
  · exact ⟨B, by simp, a, ha, hav, hc⟩

/-- Crossing a replayed entry uses the actual row supplied for that crossing
step. Historical authentication is a row property, not later signer membership. -/
theorem row_of_left_replay {gp : FG.FGParams} {ι : Type} {K : QuorumFamily ι gp.n}
    {rule : FG.CountingRule gp.n} (E : FGExecution gp K rule) (GoodRow : FG.Att gp.n → Prop)
    {c d : List E.Block} {s entry : E.State}
    (hr : E.replay c = some s) (hd : d <+: c) (he : E.replay d = some entry)
    (crossing : ∀ p B pre post, p ++ [B] <+: c → E.replay p = some pre →
      E.step pre B = some post → (E.view pre).h < (E.view post).h →
      ∃ W ∈ p ++ [B], ∃ a ∈ (E.block W).atts,
        GoodRow a ∧ rule.Counts (E.view pre).h (E.view pre).Th a)
    (hlt : (E.view entry).h < (E.view s).h) :
    ∃ W ∈ c, ∃ a ∈ (E.block W).atts,
      GoodRow a ∧ rule.Counts (E.view entry).h (E.view entry).Th a := by
  suffices key : (E.view entry).h ≤ (E.view s).h ∧
      ((E.view entry).h = (E.view s).h → (E.view entry).Th = (E.view s).Th) ∧
      ((E.view entry).h < (E.view s).h → ∃ W ∈ c, ∃ a ∈ (E.block W).atts,
        GoodRow a ∧ rule.Counts (E.view entry).h (E.view entry).Th a) from key.2.2 hlt
  clear hlt
  induction c using List.reverseRecOn generalizing s with
  | nil =>
    have hd' := List.prefix_nil.mp hd
    subst d
    have hs : s = entry := Option.some.inj (hr.symm.trans he)
    subst s
    exact ⟨le_rfl, fun _ => rfl, fun h => (Nat.lt_irrefl _ h).elim⟩
  | append_singleton c B ih =>
    by_cases hdc : d.length ≤ c.length
    · have hdp : d <+: c := List.prefix_of_prefix_length_le hd (List.prefix_append c [B]) hdc
      rw [E.replay_append, Option.bind_eq_some_iff] at hr
      obtain ⟨pre, hp, ht⟩ := hr
      obtain ⟨hle, hTh, hrows⟩ := ih hp hdp
        (fun p X st post hpre hs ht hh =>
          crossing p X st post (hpre.trans (List.prefix_append c [B])) hs ht hh)
      rcases E.step_ThSlot ht with ⟨hh, _, hT⟩ | ⟨hh, _, _⟩
      · refine ⟨by omega, fun h => (hTh (by omega)).trans hT.symm, fun h => ?_⟩
        obtain ⟨W, hW, a, ha, hc⟩ := hrows (by omega)
        exact ⟨W, List.mem_append_left _ hW, a, ha, hc⟩
      · refine ⟨by omega, fun h => by omega, fun h => ?_⟩
        by_cases hbefore : (E.view entry).h < (E.view pre).h
        · obtain ⟨W, hW, a, ha, hc⟩ := hrows hbefore
          exact ⟨W, List.mem_append_left _ hW, a, ha, hc⟩
        · have heq : (E.view entry).h = (E.view pre).h := by omega
          obtain ⟨W, hW, a, ha, hc⟩ :=
            crossing c B pre s (List.prefix_refl _) hp ht (by omega)
          rw [← heq, ← hTh heq] at hc
          exact ⟨W, hW, a, ha, hc⟩
    · have hlen := hd.length_le
      have hdeq : d = c ++ [B] := hd.eq_of_length (by
        simp only [List.length_append, List.length_singleton] at hlen ⊢
        omega)
      subst d
      have hs : s = entry := Option.some.inj (hr.symm.trans he)
      subst s
      exact ⟨le_rfl, fun _ => rfl, fun h => (Nat.lt_irrefl _ h).elim⟩

end Consensus.Goldilocks.Generic.ReplayRows
end
