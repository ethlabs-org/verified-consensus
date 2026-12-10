module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.RowSource
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.ClientSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Store
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Attest
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Lift

public section

/-! # No honest timeout above `H_z` (lemma N), from a compatible source family

Under the witnessed timeout a node signs a timeout at a height only after a target there for
another block (or after an earlier timeout there). Above `H_z` the entries that a node's
signings name lie below the blocks of a pairwise compatible family `𝒮` (the high origins written
before the cut inside the deep quarantine, or the healed family under the high-source cover), and
two entries at one height below compatible blocks are one root. So the earlier target names the
current entry, and the node signs no timeout at a height above `H_z`
(`no_high_timeout_of_sources`). The source law (`hsrc`) and the comparison (`h𝒮`) are inputs:
inside the induction of the reset they come from the comparison of the origins written before the
cut, after it from the closed comparison. -/

namespace Consensus.Goldilocks.Healing.Growing.Outcome

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g : Time}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- One record step of a node honest at the step. -/
private theorem record_step_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i)) :
    (tr.state y (i + 1)).record = (tr.state y i).record ∨
      ∃ att, tr.SignAt y i att ∧
        (tr.state y (i + 1)).record = (tr.state y i).record.recordAtt att := by
  have hle1 : ∀ q < i + 1, tr.time q ≤ tr.time i := fun _ hq => hrun.time_mono (by omega)
  have hle0 : ∀ q < i, tr.time q ≤ tr.time i := fun _ hq => hrun.time_mono hq.le
  have h := Healing.record_step_of_run (hrun.upTo (hrun.time_nonneg i)) hy i
  rw [Trace.upTo_state tr y hle1, Trace.upTo_state tr y hle0] at h
  rcases h with h | ⟨att, hs, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨att, ((RunTrace.upTo_signAt _).mp hs).2, h⟩

/-- The entry that an honest signing names, in the signer's store at the signing: its root is the
signed target and it enters the signed height. -/
theorem signed_entry_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k)) {att : FG.Att sp.n}
    (hs : tr.SignAt y k att) :
    ∃ E ∈ (tr.state y k).fg.tree, E.root = att.T ∧
      ((tr.state y k).fg.σ E.root).h = att.h ∧ ((tr.state y k).fg.σ E.root).Th = E.root := by
  obtain ⟨C, hcall⟩ := hs
  obtain ⟨i, rfl, ell, hc, hto, htime, hret, hfg⟩ := Compose.Growing.attest_source hrun hy hcall
  have hrep : AC.ToFGAt tr.projAC y i ell C := by
    refine ⟨Compose.projAC_callAt.mpr hc, hto, ?_⟩
    rwa [Obligations.Growing.projAC_state_at hrun (htime ▸ hy)]
  have hC : C ∈ (tr.state y (i + 1)).fg.tree := by
    rw [hfg]
    exact toFG_mem_tree_at hrun (htime ▸ hy) hrep
  have hle : ∀ q < i + 1, tr.time q ≤ tr.time (i + 1) := fun _ hq => hrun.time_mono hq.le
  obtain ⟨E, hE, hEr, -, -, hET, hEh, hCh⟩ :=
    Healing.Store.entry_of_witnessedCreateAtt (fg_reachable_at hrun (hrun.time_nonneg _) hle hy) hC
      (hrun.cutLaw y (i + 1) _ hcall hy).1
  exact ⟨E, hE, hEr, hEh.trans hCh, hET⟩

/-- Two comparable entries at one height, held at independently honest observations, are one
root. -/
private theorem entry_root_eq_of_anc
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {Z₁ Z₂ : AC.Blk sp.n (List (FG.Att sp.n))} (h : Anc (tr.HonestBlocksAt H) Z₁ Z₂)
    {y₁ y₂ : Fin sp.n} {m₁ m₂ : Nat} {t₁ t₂ : Time}
    (ht₁ : 0 ≤ t₁) (hle₁ : ∀ q < m₁, tr.time q ≤ t₁) (hy₁ : y₁ ∈ H t₁)
    (ht₂ : 0 ≤ t₂) (hle₂ : ∀ q < m₂, tr.time q ≤ t₂) (hy₂ : y₂ ∈ H t₂)
    (hZ₁ : Z₁ ∈ (tr.state y₁ m₁).fg.tree) (hZ₂ : Z₂ ∈ (tr.state y₂ m₂).fg.tree)
    (hh : ((tr.state y₁ m₁).fg.σ Z₁.root).h = ((tr.state y₂ m₂).fg.σ Z₂.root).h)
    (hT₁ : ((tr.state y₁ m₁).fg.σ Z₁.root).Th = Z₁.root)
    (hT₂ : ((tr.state y₂ m₂).fg.σ Z₂.root).Th = Z₂.root) : Z₁.root = Z₂.root := by
  have he := σ_eq_honest_at hrun hnc ht₁ hle₁ hy₁ ht₂ hle₂ hy₂ hZ₁
    (mem_of_honest_anc_at hrun hnc ht₂ hle₂ hy₂ h hZ₂)
  have he' := Healing.Th_eq_of_anc (fg_reachable_at hrun ht₂ hle₂ hy₂)
    (store_anc_of_honest_anc_at hrun hnc ht₂ hle₂ hy₂ h hZ₂) (by rw [← he, hh])
  rw [← hT₁, he, ← hT₂, he']

/-- **Lemma N at one signing.** A signing at cut `d ≤ k` at a height above `H_z`, by a node honest
at it and at `c_z`, with no timeout recorded at that height, is a target vote, when the entries
named by the high signings at cuts `≤ k` of nodes honest at them and at `c_z` lie below blocks of a
pairwise compatible family `𝒮`. -/
theorem sign_target_of_sources
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {k : Nat} {𝒮 : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    (h𝒮 : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, Compatible (tr.HonestBlocksAt H) S S')
    (hsrc : ∀ v d att, d ≤ k → v ∈ H (max (cutZ sp.toParams g) (tr.time d)) →
      tr.SignAt v d att → HZ tr H g + 1 ≤ att.h →
      ∃ E ∈ tr.HonestBlocksAt H, E.root = att.T ∧ ∃ S ∈ 𝒮, Anc (tr.HonestBlocksAt H) E S)
    {v : Fin sp.n} {d : Nat} (hdk : d ≤ k) (hvz : v ∈ H (max (cutZ sp.toParams g) (tr.time d)))
    {att : FG.Att sp.n} (hs : tr.SignAt v d att) (hh : HZ tr H g + 1 ≤ att.h)
    (he : (tr.state v d).record.timeout att.h = ∅) : att.timeout = false := by
  have hU := Compose.Growing.honest_blocks_coherent hrun hnc
  have hv := hrun.antitone (le_max_right _ _) hvz
  have leC : ∀ k : Nat, ∀ q < k, tr.time q ≤ tr.time k := fun _ _ hq => hrun.time_mono hq.le
  have hsub : ∀ {x : Fin sp.n} {m : Nat}, x ∈ H (tr.time m) →
      (tr.state x m).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun {x m} hx _ h => ⟨x, m, tr.time m, hrun.time_nonneg m, leC m, hx, h⟩
  obtain ⟨src, hc⟩ := id hs
  have hcl := (hrun.cutLaw v d _ hc hv).1
  change (tr.state v d).record.witnessedCreateAtt v ((tr.state v d).fg.σ
    ((tr.state v d).fg.σ src.root).Th) = some (att, _) at hcl
  obtain ⟨_, hah, haT, _, _, hτ⟩ := Healing.witnessedCreateAtt_fields hcl
  rw [← Bool.not_eq_true]
  intro hto
  rw [← hah, ← haT] at hτ
  rcases hτ hto with h' | ⟨T', hT', hne⟩
  · exact h' he
  obtain ⟨k', hk', att', hs', hah', haT'⟩ :=
    (Consensus.Goldilocks.Growing.LocalRun.client_record_origin hrun.toLocalRun
      (hrun.time_nonneg d) (leC d) hv _ _).1 (Or.inl hT')
  have hk'd := hrun.time_mono hk'.le
  have hvz' := hrun.antitone (max_le_max le_rfl hk'd) hvz
  have hv' := hrun.antitone (le_max_right _ _) hvz'
  obtain ⟨A, hA, hAr, hAh, hAT⟩ := signed_entry_at hrun hv hs
  obtain ⟨A', hA', hA'r, hA'h, hA'T⟩ := signed_entry_at hrun hv' hs'
  obtain ⟨E, hE, hEr, S, hS, hES⟩ := hsrc v d att hdk hvz hs hh
  obtain ⟨E', hE', hE'r, S', hS', hE'S'⟩ := hsrc v k' att' (by omega) hvz' hs' (hah' ▸ hh)
  obtain rfl : E = A := hU.1 hE (hsub hv hA) (hEr.trans hAr.symm)
  obtain rfl : E' = A' := hU.1 hE' (hsub hv' hA') (hE'r.trans hA'r.symm)
  have hcmp : Anc (tr.HonestBlocksAt H) E E' ∨ Anc (tr.HonestBlocksAt H) E' E := by
    rcases h𝒮 S hS S' hS' with h | h
    · exact Anc.total hU (hES.trans h) hE'S'
    · exact Anc.total hU hES (hE'S'.trans h)
  have hheq : ((tr.state v d).fg.σ E.root).h = ((tr.state v k').fg.σ E'.root).h := by
    rw [hA'h, hAh, hah']
  have hroot : E'.root = E.root := by
    rcases hcmp with h | h
    · exact (entry_root_eq_of_anc hrun hnc h (hrun.time_nonneg d) (leC d) hv
        (hrun.time_nonneg k') (leC k') hv' hA hA' hheq hAT hA'T).symm
    · exact entry_root_eq_of_anc hrun hnc h (hrun.time_nonneg k') (leC k') hv'
        (hrun.time_nonneg d) (leC d) hv hA' hA hheq.symm hA'T hAT
  exact hne (by rw [← haT', ← hA'r, hroot, hAr])

/-- **No high timeout is recorded**, under the hypotheses of `sign_target_of_sources`: a node
honest at `t` and at `c_z`, read at a cut `i ≤ k + 1` after which every earlier cut is at a time
`≤ t`, has recorded no timeout at a height above `H_z`. -/
theorem timeout_empty_of_sources
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {k : Nat} {𝒮 : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    (h𝒮 : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, Compatible (tr.HonestBlocksAt H) S S')
    (hsrc : ∀ v d att, d ≤ k → v ∈ H (max (cutZ sp.toParams g) (tr.time d)) →
      tr.SignAt v d att → HZ tr H g + 1 ≤ att.h →
      ∃ E ∈ tr.HonestBlocksAt H, E.root = att.T ∧ ∃ S ∈ 𝒮, Anc (tr.HonestBlocksAt H) E S)
    {y : Fin sp.n} {t : Time} (ht0 : 0 ≤ t) (hyz : y ∈ H (max (cutZ sp.toParams g) t)) :
    ∀ i, i ≤ k + 1 → (∀ q < i, tr.time q ≤ t) → ∀ h, HZ tr H g + 1 ≤ h →
      (tr.state y i).record.timeout h = ∅
  | 0, _, _, h, _ => by
    rw [Trace.state, hrun.init y (hrun.antitone (ht0.trans (le_max_right _ _)) hyz)]; rfl
  | i + 1, hik, hle, h, hh => by
    have hle' : ∀ q < i, tr.time q ≤ t := fun q hq => hle q (by omega)
    have hit : tr.time i ≤ t := hle i (by omega)
    have hyiz := hrun.antitone (max_le_max le_rfl hit) hyz
    have hyi := hrun.antitone (le_max_right _ _) hyiz
    have ih := timeout_empty_of_sources hrun hnc h𝒮 hsrc ht0 hyz i (by omega) hle'
    rcases record_step_at hrun hyi with he | ⟨att, hs, he⟩ <;> rw [he]
    · exact ih h hh
    · simp only [FG.Record.recordAtt]
      split_ifs with hto
      · rw [Function.update_apply]
        split_ifs with hha
        · subst hha
          have := sign_target_of_sources hrun hnc h𝒮 hsrc (by omega) hyiz hs hh (ih _ hh)
          simp_all
        · exact ih h hh
      · exact ih h hh

/-- **Lemma N**: under the hypotheses of `sign_target_of_sources`, a node honest at a signing at
cut `d ≤ k` and at `c_z` signs no timeout at a height above `H_z`. -/
theorem no_high_timeout_of_sources
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {k : Nat} {𝒮 : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    (h𝒮 : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, Compatible (tr.HonestBlocksAt H) S S')
    (hsrc : ∀ v d att, d ≤ k → v ∈ H (max (cutZ sp.toParams g) (tr.time d)) →
      tr.SignAt v d att → HZ tr H g + 1 ≤ att.h →
      ∃ E ∈ tr.HonestBlocksAt H, E.root = att.T ∧ ∃ S ∈ 𝒮, Anc (tr.HonestBlocksAt H) E S)
    {v : Fin sp.n} {d : Nat} (hdk : d ≤ k) (hvz : v ∈ H (max (cutZ sp.toParams g) (tr.time d)))
    {att : FG.Att sp.n} (hs : tr.SignAt v d att) (hh : HZ tr H g + 1 ≤ att.h) :
    att.timeout = false :=
  sign_target_of_sources hrun hnc h𝒮 hsrc hdk hvz hs hh
    (timeout_empty_of_sources hrun hnc h𝒮 hsrc (hrun.time_nonneg d) hvz d (by omega)
      (fun _ hq => hrun.time_mono hq.le) _ hh)

/-- **Lemma N inside the deep quarantine**, from the comparison of the high origins written before
`k`: a node honest at a signing at cut `d < k`, at a time inside the deep quarantine, and at `c_z`
signs no timeout at a height above `H_z`. -/
theorem no_high_timeout_of_pair
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {k : Nat}
    (hpair : ∀ z d n O, d < k → HighOrigin tr H g z d n O →
      ∀ z' d' n' O', d' < k → HighOrigin tr H g z' d' n' O' →
      Compatible (tr.HonestBlocksAt H) O O')
    (hsnap : ∃ k, FirstCutAfter tr k (cutZ sp.toParams g))
    {v : Fin sp.n} {d : Nat} (hdk : d < k) (hvz : v ∈ H (max (cutZ sp.toParams g) (tr.time d)))
    (hq : ResetPremisesUpTo.InQuarantine sp g (tr.time d))
    {att : FG.Att sp.n} (hs : tr.SignAt v d att) (hh : HZ tr H g + 1 ≤ att.h) :
    att.timeout = false := by
  refine no_high_timeout_of_sources hrun hnc (k := d)
    (𝒮 := {O | ∃ z r n, r < k ∧ HighOrigin tr H g z r n O}) ?_ ?_ le_rfl hvz hs hh
  · rintro S ⟨z, r, n, hr, ho⟩ S' ⟨z', r', n', hr', ho'⟩
    exact hpair z r n S hr ho z' r' n' S' hr' ho'
  · intro v' d' att' hd' hvz' hs' hh'
    have hd't := hrun.time_mono hd'
    obtain ⟨r, hrd, l, O, ho, E, hE, hEO, hEr, -⟩ :=
      high_row_source_at hrun hnc hvz' hs' hh' hsnap (fun D hD => hd't.trans (hq D hD))
    have hvr := hrun.antitone (le_max_right _ _) ho.1
    exact ⟨E, ⟨v', r, tr.time r, hrun.time_nonneg r, fun _ hq => hrun.time_mono hq.le, hvr, hE⟩,
      hEr, O, ⟨v', r, l, by omega, ho⟩,
      honest_anc_of_store_anc_at (hrun.time_nonneg r) (fun _ hq => hrun.time_mono hq.le) hvr hEO⟩

end Consensus.Goldilocks.Healing.Growing.Outcome

end
