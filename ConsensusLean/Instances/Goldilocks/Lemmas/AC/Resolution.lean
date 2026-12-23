module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt

public section

/-! # Goldilocks AC: stable resolution and the merged view's opponents (A0.2, A0.3)

Stable resolution follows from stable stamps (A0.1) and root injectivity in `U`. The merged
view's opponents use the finite time stored with each vote and a reachable-state invariant (the
tree blocks have valid payloads) and on the merged
view counting a declared head vote only when it is held in its pool or its validator equivocates
there. -/

namespace Consensus.Goldilocks.AC

variable (sp : ACParams)

/-- A finite stamp is below `+∞`. -/
private theorem etime_lt_top (t : Time) : ETime.of t < ⊤ :=
  WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top t)

private theorem resolutionTime_congr {n : Nat} {FGP : Type} {A A' : ACState n}
    {Φ Φ' : Frm n FGP} {v : Vote n} (hl : lookup Φ v.head = lookup Φ' v.head)
    (hv : A.voteStamp v = A'.voteStamp v) (hb : A.blockStamp v.head = A'.blockStamp v.head) :
    resolutionTime A Φ v = resolutionTime A' Φ' v := by
  simp only [resolutionTime, hl, hv, hb]

/-- The frame of a reachable state is well formed and in `U`. -/
private theorem frameIn_of_reachable {FGP : Type} {self : Fin sp.n}
    {U : Set (Blk sp.n FGP)} {A : (goldilocksAC sp FGP).State}
    {Φ : (goldilocksAC sp FGP).Frm} {t₀ : Time}
    (h : (goldilocksAC sp FGP).ReachableAt self U A Φ t₀) : FrameOK Φ ∧ Φ.tree ⊆ U := by
  cases h with
  | init _ _ hf => exact hf
  | step _ _ _ hok => exact hok.1

/-- The blocks of the frame of a reachable state have valid payloads. -/
private theorem payload_of_reachable {FGP : Type} {self : Fin sp.n}
    {U : Set (Blk sp.n FGP)} {A : (goldilocksAC sp FGP).State}
    {Φ : (goldilocksAC sp FGP).Frm} {t₀ : Time}
    (h : (goldilocksAC sp FGP).ReachableAt self U A Φ t₀) : ∀ B ∈ Φ.tree, validPayload B := by
  induction h with
  | init Φ hi _ =>
    intro B hB
    rw [hi.1] at hB
    exact Set.mem_singleton_iff.1 hB ▸ validPayload_of_nil hi.2.2.2.2
  | step c _ _ hok ih =>
    intro B hB
    obtain ⟨-, hok⟩ := hok
    cases c with
    | block P =>
      rw [hok.1.tree_eq] at hB
      exact (Set.mem_insert_iff.1 hB.1).elim (fun h => h ▸ hok.2.1) (ih B)
    | message m => exact ih B (hok.1 ▸ hB)
    | _ => exact ih B (hok ▸ hB)

/-- **A0.2, resolution is stable.** -/
theorem resolution_stable : ResolutionStable sp := by
  intro FGP self U hU A Φ t₀ hr A' Φ' t' hpath v hv hin'
  have hlk : ∀ {Ψ : Frm sp.n FGP} {H : Blk sp.n FGP}, Ψ.tree ⊆ U → InTree Ψ v.head →
      H ∈ U → H.root = v.head → lookup Ψ v.head = some H := by
    intro Ψ H hΨ hin hH hHr
    cases hl : lookup Ψ v.head with
    | none => exact absurd hin (lookup_eq_none hl)
    | some H' =>
      obtain ⟨hH', hH'r⟩ := lookup_eq_some hl
      rw [hU.1 (hΨ hH') hH (hH'r.trans hHr.symm)]
  obtain ⟨⟨H, hH, hHr, -⟩, -⟩ := resolutionTime_elim (lt_top_iff_ne_top.mpr hv)
  have hHU := (frameIn_of_reachable sp hr).2 hH
  have hs := (resolutionTime_elim (lt_top_iff_ne_top.mpr hv)).2.2
  -- along the path: reachable, and the two stamps unchanged
  have key : ∀ q : ACState sp.n × Frm sp.n FGP × Time, Relation.ReflTransGen
      (fun p q => ∃ c, c ≠ ACInterface.Call.restart ∧
        (goldilocksAC sp FGP).CallStep self U p c q) (A, Φ, t₀) q →
      (goldilocksAC sp FGP).ReachableAt self U q.1 q.2.1 q.2.2 ∧
        q.1.voteStamp v = A.voteStamp v ∧ q.1.blockStamp v.head = A.blockStamp v.head := by
    intro q hq
    induction hq with
    | refl => exact ⟨hr, rfl, rfl⟩
    | @tail b q _ hbq ih =>
      obtain ⟨c, hc, ht, hok, hq⟩ := hbq
      obtain ⟨hb, hbv, hbb⟩ := ih
      have h := stamp_stable sp FGP self U hU b.1 b.2.1 b.2.2 hb c q.2.1 q.2.2 ht hok hc
      rw [hq]
      exact ⟨hb.step c ht hok, (h.1 v (hbv ▸ hs.1.ne)).trans hbv,
        (h.2 v.head (hbb ▸ hs.2.ne)).trans hbb⟩
  obtain ⟨hreach, hvs, hbs⟩ := key _ hpath
  dsimp only at hvs hbs
  exact resolutionTime_congr ((hlk (frameIn_of_reachable sp hreach).2 hin' hHU hHr).trans
    (hlk (frameIn_of_reachable sp hr).2 ⟨H, hH, hHr⟩ hHU hHr).symm) hvs hbs

/-- **A0.3, the merged view's opponents.** -/
theorem merged_opponents : MergedOpponents sp := by
  intro FGP self U hU A Φ t₀ hr σ B hσ
  have hle := tree_blockStamp_le sp hU hr
  have stamped (x : Vote sp.n) (hx : x ∈ A.pool σ) : A.voteStamp x ≠ ⊤ := by
    have hs := (pool_cap sp FGP self U hU (voteStart_initial _) A Φ t₀ hr σ).1 x hx
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hx
    unfold ACState.voteStamp
    rw [hs]
    cases hl : (A.entries σ).lookup x with
    | none => exact False.elim ((bne_iff_ne.mp (List.lookup_eq_none_iff.mp hl p hp)) he.symm)
    | some u => exact (etime_lt_top u).ne
  -- the full view holds every pool vote, and its support every resolved one
  have hfull : ∀ x ∈ A.pool σ, x ∈ (voteView A Φ σ ⊤).votes := fun x hx => by
    simpa [voteView, voteViewList, View.ofLists, hx] using
      lt_top_iff_ne_top.mpr (stamped x hx)
  have hfs : ∀ x ∈ A.pool σ, resolutionTime A Φ x < ⊤ →
      x ∈ (voteView A Φ σ ⊤).support := fun x hx hres => by
    simpa [voteView, voteViewList, View.ofLists, hx, hres] using
      lt_top_iff_ne_top.mpr (stamped x hx)
  have heq : equivocators {x | x ∈ A.pool σ} ⊆ equivocators (voteView A Φ σ ⊤).votes :=
    equivocators_mono fun x hx => hfull x hx
  -- a counted vote of the merged view is held, or its validator equivocates in the pool
  have hheld : ∀ u ∈ (mergedVoteView sp A Φ (σ + 1)).votes,
      u ∈ A.pool σ ∨ u.val ∈ equivocators {x | x ∈ A.pool σ} := by
    intro u hu
    rcases hu with hu' | ⟨P, ⟨hP, hPs, hP1⟩, hu', hc⟩
    · exact Or.inl (by simpa using (List.mem_filter.1 hu').1)
    · have hus : u.slot = σ := by have := (payload_of_reachable sp hr P hP).1 u hu'; omega
      exact merged_declared_backing hus (Or.inr ⟨P, ⟨hP, hPs, hP1⟩, hu', hc⟩)
  rintro i (⟨x, hx, y, hy, hxy, hxi, hyi⟩ | ⟨x, hx, hxi, hxs, H, hH, hHr, hc⟩)
  · rcases hheld x hx with hx' | hx'
    · rcases hheld y hy with hy' | hy'
      · exact Or.inl ⟨x, hfull x hx', y, hfull y hy', hxy, hxi, hyi⟩
      · exact Or.inl (heq (hyi ▸ hy'))
    · exact Or.inl (heq (hxi ▸ hx'))
  have hopp : x ∈ (voteView A Φ σ ⊤).support →
      i ∈ opponents sp Φ (voteView A Φ σ ⊤) σ B := fun hs =>
    Or.inr ⟨x, hs, hxi, hxs, H, hH, hHr, hc⟩
  simp only [mergedVoteView, voteView, voteViewList, View.ofLists, Set.mem_union,
    Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq] at hx
  rcases hx with ⟨⟨hx, -⟩, hres⟩ | ⟨P, hP, hxP, hxc, H', hH', hH'r, hH's⟩
  · exact hopp (hfs x (by simpa using hx) (hres.trans (etime_lt_top _)))
  obtain hx' | hx' := hheld x (Or.inr ⟨P, hP, hxc⟩)
  · refine hopp (hfs x hx' ?_)
    exact (resolutionTime_lt_iff (frameIn_of_reachable sp hr).1).mpr
      ⟨⟨H', hH', hH'r, by omega⟩, lt_top_iff_ne_top.mpr (stamped x hx'),
        hH'r ▸ (hle H' hH').trans_lt (etime_lt_top _)⟩
  · exact Or.inl (heq (hxi ▸ hx'))

end Consensus.Goldilocks.AC

end
