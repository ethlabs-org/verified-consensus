module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.FrameGeometry
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.EmbedKept

public section

/-! # Sources of honest FG rows over any AC

Source predicates read actual FG stores. Their geometry uses the node cut law and an FG
local run, independently of the AC implementation and of how the sources are supplied. -/

namespace Consensus.Goldilocks.Compose.FrameGeometry

variable {P : Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
  {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Set (Fin P.n)}
  {sg : A.Msg → Fin P.n} {tr : RunTrace A}

/-- A held source names its state's entry. -/
def IsHonestSource (tr : RunTrace A) (H : Set (Fin P.n)) (D : A.Blk) (T : Nat) : Prop :=
  ∃ x ∈ H, ∃ k, D ∈ (tr.state x k).fg.tree ∧ ((tr.state x k).fg.σ D.root).Th = T

theorem isHonestSource_iff {D : A.Blk} {T : Nat} : IsHonestSource tr H D T ↔
    ∃ x ∈ H, ∃ k, D ∈ (tr.state x k).fg.tree ∧ ((tr.state x k).fg.σ D.root).Th = T := by rfl

/-- Every honest row of the held tree has a source satisfying `G`. -/
def HonestRowsSourced (tr : RunTrace A) (H : Set (Fin P.n)) (G : A.Blk → Prop)
    (y : Fin P.n) (i : Nat) : Prop :=
  ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload, a.val ∈ H → ∃ D, G D ∧ IsHonestSource tr H D a.T

theorem honestRowsSourced_iff {G : A.Blk → Prop} {y : Fin P.n} {i : Nat} :
    HonestRowsSourced tr H G y i ↔ ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload,
      a.val ∈ H → ∃ D, G D ∧ IsHonestSource tr H D a.T := by rfl

/-- Only rows naming held entries at or above the specified height need sources. -/
def RowsAbove (tr : RunTrace A) (H : Set (Fin P.n)) (G : A.Blk → Prop)
    (y : Fin P.n) (i h₀ : Nat) : Prop :=
  ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload, a.val ∈ H →
    (∃ E ∈ (tr.state y i).fg.tree, E.root = a.T) →
    h₀ ≤ ((tr.state y i).fg.σ a.T).h → ∃ D, G D ∧ IsHonestSource tr H D a.T

theorem rowsAbove_iff {G : A.Blk → Prop} {y : Fin P.n} {i h₀ : Nat} :
    RowsAbove tr H G y i h₀ ↔ ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload, a.val ∈ H →
      (∃ E ∈ (tr.state y i).fg.tree, E.root = a.T) →
      h₀ ≤ ((tr.state y i).fg.σ a.T).h → ∃ D, G D ∧ IsHonestSource tr H D a.T := by rfl

theorem HonestRowsSourced.above {G : A.Blk → Prop} {y : Fin P.n} {i : Nat}
    (h : HonestRowsSourced tr H G y i) (h₀ : Nat) : RowsAbove tr H G y i h₀ := by
  rw [honestRowsSourced_iff] at h
  exact rowsAbove_iff.2 fun X hX a ha hav _ _ => h X hX a ha hav

/-- Only rows at heights at or above the specified one need sources. Under the witnessed rule an
honest row that counts for a crossing at height `j` may be a timeout naming a block the reader keeps
in `K` but does not hold, so the frame geometry keys its sources on the row's height `a.h`, not on
a held entry it names (`RowsAbove`). -/
def RowsFrom (tr : RunTrace A) (H : Set (Fin P.n)) (G : A.Blk → Prop)
    (y : Fin P.n) (i h₀ : Nat) : Prop :=
  ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload, a.val ∈ H → h₀ ≤ a.h →
    ∃ D, G D ∧ IsHonestSource tr H D a.T

theorem rowsFrom_iff {G : A.Blk → Prop} {y : Fin P.n} {i h₀ : Nat} :
    RowsFrom tr H G y i h₀ ↔ ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload, a.val ∈ H →
      h₀ ≤ a.h → ∃ D, G D ∧ IsHonestSource tr H D a.T := by rfl

theorem HonestRowsSourced.from {G : A.Blk → Prop} {y : Fin P.n} {i : Nat}
    (h : HonestRowsSourced tr H G y i) (h₀ : Nat) : RowsFrom tr H G y i h₀ :=
  fun X hX a ha hav _ => honestRowsSourced_iff.1 h X hX a ha hav

theorem RowsFrom.mono {G : A.Blk → Prop} {y : Fin P.n} {i h₀ h₁ : Nat}
    (h : RowsFrom tr H G y i h₀) (hle : h₀ ≤ h₁) : RowsFrom tr H G y i h₁ :=
  fun X hX a ha hav hh => h X hX a ha hav (hle.trans hh)

/-- A source's named entry lies on its held chain. -/
theorem honest_source_entry {ini} (hr : Node.LocalRun proposer dg H sg tr ini)
    (hf : FGLocalRun A.genesisPayload H (tr.HonestBlocks H) tr.projFG)
    {D : A.Blk} {T : Nat} (hD : IsHonestSource tr H D T)
    {E : A.Blk} (hE : E ∈ tr.HonestBlocks H) (hET : E.root = T) :
    ∃ x ∈ H, ∃ k, D ∈ (tr.state x k).fg.tree ∧ E ∈ (tr.state x k).fg.tree ∧
      (tr.state x k).fg.Anc E D ∧
      ((tr.state x k).fg.σ E.root).h = ((tr.state x k).fg.σ D.root).h ∧
      ((tr.state x k).fg.σ E.root).Th = E.root := by
  obtain ⟨x, hx, k, hDt, hDT⟩ := isHonestSource_iff.1 hD
  obtain ⟨⟨E', hE', hE'r, hE'D, hE'h, hE'T⟩, -⟩ :=
    Store.entry_state_of_source _ _ _ _ (fg_reachable hr hx k) D hDt
  obtain rfl : E' = E := hf.coherent.1 ⟨x, hx, k, hE'⟩ hE (hE'r.trans (hDT.trans hET.symm))
  exact ⟨x, hx, k, hDt, hE', hE'D, hE'h, hE'T.trans hE'r.symm⟩

section Store

variable {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- An accepted block retains the justification or justifies its parent's entry. -/
theorem step_J {gp : FG.FGParams} {σ σ' : FG.ChainState gp.n} {B : FG.FGBlock gp.n}
    (h : gp.stateTransition σ B = some σ') :
    (σ'.J = σ.J ∧ σ'.hj = σ.hj) ∨ (σ'.J = σ.Th ∧ σ'.hj = σ.h) := by
  obtain ⟨-, rfl⟩ := gp.stateTransition_eq_some.1 h
  obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_witnessedProcessAtt_eq { σ with s := B.slot } B.atts
  rw [he]
  obtain ⟨F, hF, σ₁, rfl, -, hcase⟩ := gp.heightEvents_cases
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t }
  rcases hcase with ⟨-, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he'] <;>
    simp [FG.ChainState.advance]

variable {H₀ : Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {ftr : FGTrace P ACP}

private theorem J_entry (hr : FGLocalRun acp₀ H₀ U ftr) {y : Fin P.n} (hy : y ∈ H₀) {m : Nat}
    {Z : NodeBlock P ACP} (hZ : Z ∈ (ftr.store y m).tree) :
    1 ≤ ((ftr.store y m).σ Z.root).hj → ∃ E ∈ (ftr.store y m).tree,
      E.root = ((ftr.store y m).σ Z.root).J ∧ (ftr.store y m).Anc E Z ∧
      ((ftr.store y m).σ E.root).h = ((ftr.store y m).σ Z.root).hj ∧
      ((ftr.store y m).σ E.root).Th = E.root := by
  have hR := Store.store_reachable hr hy m
  have hg := (Store.accepted_tree P ACP acp₀ _ hR).2.2.2 Z hZ
  clear hZ
  induction hg with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, Store.σ_genesis hr hy]
    intro h
    simp [FG.ChainState.init] at h
  | @tail W' W _ hpar ih =>
    obtain ⟨h1, h2, hp⟩ := hpar
    intro hj
    rcases step_J (Store.step_σ hr hy h2 hp) with ⟨hJ, hhj⟩ | ⟨hJ, hhj⟩
    · obtain ⟨E, hE, hEr, hEW, hEh, hET⟩ := ih (by omega)
      exact ⟨E, hE, hEr.trans hJ.symm, hEW.tail ⟨h1, h2, hp⟩, hEh.trans hhj.symm, hET⟩
    · obtain ⟨⟨E, hE, hEr, hEW', hEh, hET⟩, -⟩ :=
        Store.entry_state_of_source P ACP acp₀ _ hR W' h1
      exact ⟨E, hE, hEr.trans hJ.symm, hEW'.tail ⟨h1, h2, hp⟩, hEh.trans hhj.symm,
        hET.trans hEr.symm⟩

end Store

/-- A quorum has an honest member. -/
theorem honest_mem (hf : 2 * Hᶜ.ncard < P.n) {Q : Finset (Fin P.n)}
    (hQ : P.fg.q ≤ Q.card) : ∃ v ∈ Q, v ∈ H := by
  by_contra hno
  have hsub : (↑Q : Set (Fin P.n)) ⊆ Hᶜ := fun v hv hvH => hno ⟨v, hv, hvH⟩
  have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hc
  have hq : P.fg.q = (2 * P.n + 2) / 3 := rfl
  omega

/-- **The justification quorum has an honest target vote.** At `h_j ≥ 1`, `Σ.J` is an entry
block of height `h_j`, and an honest validator's target vote for it, at height `h_j`, lies on a
block of the tree (`KStore.kept_justification_quorum` on the store read with `K`). -/
theorem justified_honest_row {ini} (hr : Node.LocalRun proposer dg H sg tr ini)
    (hf : FGLocalRun A.genesisPayload H (tr.HonestBlocks H) tr.projFG)
    (hbound : 2 * Hᶜ.ncard < P.n) {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    (hj : 1 ≤ (tr.state y i).fg.hj) :
    ((tr.state y i).fg.σ (tr.state y i).fg.J.root).h = (tr.state y i).fg.hj ∧
      ((tr.state y i).fg.σ (tr.state y i).fg.J.root).Th = (tr.state y i).fg.J.root ∧
      ∃ Y ∈ (tr.state y i).fg.tree, ∃ a ∈ Y.fgPayload, a.val ∈ H ∧
        a.h = (tr.state y i).fg.hj ∧ a.T = (tr.state y i).fg.J.root := by
  have hR := fg_reachable hr hy i
  have hW := KStore.wReachable_ofKept hR
  obtain ⟨-, hJ, -, ⟨Z, hZ, hZJ, hZj⟩, -⟩ := Store.cache_invariants _ _ _ _ hR
  have hcoh := (Store.accepted_tree _ _ _ _ hR).2.1
  have hZ' := hZ
  rw [← store_eq hr hy i] at hZ'
  obtain ⟨E, hE, hEr, -, hEh, hET⟩ := J_entry hf hy hZ' (by rw [store_eq hr hy i]; omega)
  rw [store_eq hr hy i] at hE hEr hEh hET
  have hEJ : E = (tr.state y i).fg.J := hcoh.1 hE hJ (hEr.trans hZJ)
  subst hEJ
  have hσZ : (tr.state y i).fg.keptσ Z.root = (tr.state y i).fg.σ Z.root := hR.keptσ_eq hZ
  have hZK : Z ∈ (KStore.ofKept (tr.state y i).fg).keptSet := by
    rw [KStore.ofKept_keptSet]; exact hR.tree_subset_kept hZ
  obtain ⟨Q, hQ, hv⟩ := KStore.kept_justification_quorum hW hZK
    (by rw [KStore.ofKept_σ, hσZ, hZj]; exact hj)
  obtain ⟨v, hvQ, hvH⟩ := honest_mem hbound hQ
  obtain ⟨Y, -, hYZ, a, ha, rfl, hah, haT, -⟩ := hv v hvQ
  rw [KStore.ofKept_σ, hσZ] at hah haT
  obtain ⟨hYt, -⟩ := KStore.anc_tree_of_anc_kept hW hYZ (by rw [KStore.ofKept_tree]; exact hZ)
  rw [KStore.ofKept_tree] at hYt
  exact ⟨hEh.trans hZj, hET, Y, hYt, a, ha, hvH, hah.trans hZj, haT.trans hZJ⟩

/-- The justification entry has an honest source whenever its height is positive: an honest
target vote of the justification quorum names `Σ.J` at height `h_j`. -/
theorem justified_honest_source_of {ini} (hr : Node.LocalRun proposer dg H sg tr ini)
    (hf : FGLocalRun A.genesisPayload H (tr.HonestBlocks H) tr.projFG)
    (hbound : 2 * Hᶜ.ncard < P.n) {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {G : A.Blk → Prop} (hsrc : RowsAbove tr H G y i (tr.state y i).fg.hj)
    (hj : 1 ≤ (tr.state y i).fg.hj) :
    ((tr.state y i).fg.σ (tr.state y i).fg.J.root).h = (tr.state y i).fg.hj ∧
      ((tr.state y i).fg.σ (tr.state y i).fg.J.root).Th = (tr.state y i).fg.J.root ∧
      ∃ D, G D ∧ IsHonestSource tr H D (tr.state y i).fg.J.root := by
  obtain ⟨hJh, hJT, Y, hY, a, ha, hav, -, haT⟩ := justified_honest_row hr hf hbound hy hj
  have hJ := (Store.cache_invariants _ _ _ _ (fg_reachable hr hy i)).2.1
  obtain ⟨D, hD, hDs⟩ :=
    rowsAbove_iff.1 hsrc Y hY a ha hav ⟨_, hJ, haT.symm⟩ (by rw [haT, hJh])
  exact ⟨hJh, hJT, D, hD, haT ▸ hDs⟩

/-- `justified_honest_source_of` with the sources keyed on the row's height. -/
theorem justified_honest_source_from {ini} (hr : Node.LocalRun proposer dg H sg tr ini)
    (hf : FGLocalRun A.genesisPayload H (tr.HonestBlocks H) tr.projFG)
    (hbound : 2 * Hᶜ.ncard < P.n) {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {G : A.Blk → Prop} (hsrc : RowsFrom tr H G y i (tr.state y i).fg.hj)
    (hj : 1 ≤ (tr.state y i).fg.hj) :
    ((tr.state y i).fg.σ (tr.state y i).fg.J.root).h = (tr.state y i).fg.hj ∧
      ((tr.state y i).fg.σ (tr.state y i).fg.J.root).Th = (tr.state y i).fg.J.root ∧
      ∃ D, G D ∧ IsHonestSource tr H D (tr.state y i).fg.J.root := by
  obtain ⟨hJh, hJT, Y, hY, a, ha, hav, hah, haT⟩ := justified_honest_row hr hf hbound hy hj
  obtain ⟨D, hD, hDs⟩ := rowsFrom_iff.1 hsrc Y hY a ha hav hah.ge
  exact ⟨hJh, hJT, D, hD, haT ▸ hDs⟩

theorem justified_honest_source_before {ini} (hr : Node.LocalRun proposer dg H sg tr ini)
    (hf : FGLocalRun A.genesisPayload H (tr.HonestBlocks H) tr.projFG)
    (hbound : 2 * Hᶜ.ncard < P.n) {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {G : A.Blk → Prop} (hsrc : HonestRowsSourced tr H G y i) (hj : 1 ≤ (tr.state y i).fg.hj) :
    ((tr.state y i).fg.σ (tr.state y i).fg.J.root).h = (tr.state y i).fg.hj ∧
      ((tr.state y i).fg.σ (tr.state y i).fg.J.root).Th = (tr.state y i).fg.J.root ∧
      ∃ D, G D ∧ IsHonestSource tr H D (tr.state y i).fg.J.root :=
  justified_honest_source_of hr hf hbound hy (hsrc.above _) hj

end Consensus.Goldilocks.Compose.FrameGeometry

end
