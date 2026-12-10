module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.FrameSourceGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.EmbedKept
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run

public section

/-! # The named block of an honest crossing row, on a run over any AC

Under the witnessed timeout a timeout at a chain's current height counts for its progress whatever
block it names, so the honest row that lets a chain cross height `j` need not name the chain's
entry at `j` (`ConsensusLeanTest/Goldilocks/FG/WitnessedCrossing`). What replaces the entry is the
row's *named block* `N`: a block of the reader's `K` at height `j`, with a source above it.

* `witnessedRead_run`: the honest stores of a run, read with `K` (`KStore.ofKept`), are a
  witnessed read over `U = tr.HonestBlocks H`; the occurrence of kept blocks is `NoCollRun`.
* `row_signed_entry`: an honest row's signer held, before the reader's cut, the entry the row
  names at the row's height (unforgeability and `witnessedCreateAtt_eq`).
* `frame_named_source_of` (fact N): a block of an honest tree above height `j ≥ 1` has an honest
  crossing row at `j` naming a block `N` of the reader's `K` at height `j` (in the tree when it
  extends `Σ.F`), with a source satisfying `G` above `N`; `N` need not lie below the block.
* `frame_named_above`: below a held block `B` of the frame, lower than `j` and compatible with
  every source, `N` is held and above `B`.

Sources are keyed on the row's height (`RowsFrom`): the named block need not be held, so a premise
on rows that name held entries (`RowsAbove`) does not reach it. -/

namespace Consensus.Goldilocks.Compose.FrameGeometry

variable {P : Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
  {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Set (Fin P.n)}
  {sg : A.Msg → Fin P.n} {tr : RunTrace A}

/-- **Under `NoColl`, blocks of honest `K`s with one root are one block.** -/
private theorem kept_root_inj {ini} (hr : Node.LocalRun proposer dg H sg tr ini)
    (hnc : NoCollRun dg tr) {y y' : Fin P.n} (hy : y ∈ H) (hy' : y' ∈ H) {i i' : Nat}
    {X X' : A.Blk} (hX : X ∈ (tr.state y i).fg.keptSet) (hX' : X' ∈ (tr.state y' i').fg.keptSet)
    (he : X.root = X'.root) : X = X' := by
  rcases kept_cases hr hy hX with rfl | ⟨k, -, acc, hk, hnew, -⟩ <;>
    rcases kept_cases hr hy' hX' with rfl | ⟨k', -, acc', hk', hnew', -⟩
  · rfl
  · exact absurd he.symm (kept_facts hr hy' hk' hnew').2.2
  · exact absurd he (kept_facts hr hy hk hnew).2.2
  obtain ⟨hro, hpr, -⟩ := kept_facts hr hy hk hnew
  obtain ⟨hro', hpr', -⟩ := kept_facts hr hy' hk' hnew'
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hnc X (Or.inr ⟨y, k, acc, hk⟩) X' (Or.inr ⟨y', k', acc', hk'⟩)
    (by rw [← hro, ← hro', he])
  obtain ⟨r, pa, sl, pp, inp, fp, ap⟩ := X
  obtain ⟨r', pa', sl', pp', inp', fp', ap'⟩ := X'
  simp only at he h₁ h₂ h₃ h₄ h₅ hpr hpr'
  subst he h₁ h₂ h₃ h₄ h₅
  rw [hpr, hpr']

/-- **The honest stores of a run are a witnessed read.** Read with `K` (`KStore.ofKept`), the
stores of the honest nodes at every cut are reachable under the witnessed rules, their trees lie in
`U = tr.HonestBlocks H`, and no two distinct blocks of `U` and of the honest `K`s share a root
(`NoCollRun`: every honest `K` holds genesis and blocks that occur in the run). -/
theorem witnessedRead_run {ini} (hr : Node.LocalRun proposer dg H sg tr ini)
    (hnc : NoCollRun dg tr) (m : Nat) :
    KStore.WitnessedRead A.genesisPayload (fun x k => KStore.ofKept (tr.state x k).fg) H m
      (tr.HonestBlocks H) where
  reachable x hx k _ := KStore.wReachable_ofKept (fg_reachable hr hx k)
  tree_sub x hx k _ := fun _ hB => ⟨x, hx, k, by rwa [KStore.ofKept_tree] at hB⟩
  coherent := honest_blocks_coherent hr hnc
  rooted _ hB := (honest_genesis_anc hr hB).2
  occurrence B hB C hC he := by
    have key : ∀ {B}, B ∈ tr.HonestBlocks H ∪
        KStore.HonestKept (fun x k => KStore.ofKept (tr.state x k).fg) H m →
        ∃ x ∈ H, ∃ k, B ∈ (tr.state x k).fg.keptSet := by
      rintro B (⟨x, hx, k, hB⟩ | hB)
      · exact ⟨x, hx, k, (fg_reachable hr hx k).tree_subset_kept hB⟩
      · obtain ⟨x, hx, k, -, hB⟩ := KStore.mem_honestKept.1 hB
        exact ⟨x, hx, k, by rwa [KStore.ofKept_keptSet] at hB⟩
    obtain ⟨x, hx, k, hB'⟩ := key hB
    obtain ⟨x', hx', k', hC'⟩ := key hC
    exact kept_root_inj hr hnc hx hx' hB' hC' he

/-- An unheld root of a reachable store has the initial chain state. -/
private theorem σ_of_unheld {ACP : Type} {acp₀ : ACP} {st : Store P ACP} (h : st.Reachable acp₀)
    {r : Nat} (hn : st.blocks r = none) : st.σ r = FG.ChainState.init P.fg := by
  revert hn
  induction h with
  | refl => exact fun _ => rfl
  | @tail st _ _ hs ih =>
    rcases hs with ⟨B, hB⟩ | ⟨B, -, hB⟩ | ⟨a, rfl⟩
    · obtain ⟨pr, σ', -, -, -, -, -, rfl⟩ := Store.onBlock_eq_some hB
      obtain ⟨atts, he⟩ := Store.addAtts_eq (Store.updateFinality { st with
        blocks := Function.update st.blocks B.root (some B),
        σ := Function.update st.σ B.root σ',
        kept := Function.update st.kept B.root (some B),
        keptσ := Function.update st.keptσ B.root σ' } σ') B.fgPayload
      obtain ⟨hb, hσ, -⟩ := Store.updateFinality_spec { st with
        blocks := Function.update st.blocks B.root (some B),
        σ := Function.update st.σ B.root σ',
        kept := Function.update st.kept B.root (some B),
        keptσ := Function.update st.keptσ B.root σ' } σ'
      intro hn
      rw [he] at hn ⊢
      simp only [hb, hσ, Function.update_apply] at hn ⊢
      split_ifs at hn ⊢
      exact ih hn
    · obtain ⟨hb, -, -, -, -, -, hσ⟩ := Store.keep_fields hB
      rw [hb, hσ]
      exact ih
    · obtain ⟨atts, he⟩ := st.onAttestation_eq a
      rw [he]
      exact ih

/-- **The height pair that `fg_attest` signs is an entry of the signer's tree**: the block it
names is held, enters its state, and has the pair's height. -/
theorem entry_of_witnessedCreateAtt {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hR : st.Reachable acp₀)
    {Λ Λ' : FG.Record} {v : Fin P.n} {src : NodeBlock P ACP} {a : FG.Att P.n}
    (h : Λ.witnessedCreateAtt v (st.σ (st.σ src.root).Th) = some (a, Λ')) :
    ∃ E ∈ st.tree, E.root = a.T ∧ (st.σ E.root).h = a.h ∧ (st.σ E.root).Th = E.root := by
  obtain ⟨hh, hT⟩ := Healing.Store.witnessedCreateAtt_eq h
  rcases hs : st.blocks src.root with _ | X
  · have hg : (st.σ src.root).Th = P.genesisRoot := by
      rw [σ_of_unheld hR hs]; rfl
    rw [hg, hR.σ_genesis] at hh hT
    refine ⟨_, (Store.accepted_tree _ _ _ _ hR).2.2.1, by rw [hT]; rfl, ?_, ?_⟩
    · rw [hh]; exact congrArg FG.ChainState.h hR.σ_genesis
    · change (st.σ P.genesisRoot).Th = P.genesisRoot
      rw [hR.σ_genesis]; rfl
  · have hXr : X.root = src.root := Store.Reachable.blocks_root hR hs
    have hX : X ∈ st.tree := by change st.blocks X.root = some X; rw [hXr]; exact hs
    obtain ⟨⟨E, hE, hEr, -, hEh, hET⟩, -⟩ := Store.entry_state_of_source P ACP acp₀ st hR X hX
    rw [hXr] at hEr hEh hET
    refine ⟨E, hE, ?_, ?_, hET.trans hEr.symm⟩
    · rw [hT, ← hEr, hET]
      exact hEr
    · rw [hh, ← hEr]

/-- **The signing record of an honest row**: an honest row on a block of an honest tree before cut
`i` was signed at an earlier cut, at which its signer held the entry the row names, at the row's
height. -/
theorem row_signed_entry {ini} (hr : Node.LocalRun proposer dg H sg tr ini) {y : Fin P.n}
    (hy : y ∈ H) {i : Nat} {X : A.Blk} (hX : X ∈ (tr.state y i).fg.tree) {a : FG.Att P.n}
    (ha : a ∈ X.fgPayload) (hav : a.val ∈ H) :
    ∃ k < i, ∃ E ∈ (tr.state a.val k).fg.tree, E.root = a.T ∧
      ((tr.state a.val k).fg.σ E.root).h = a.h ∧
      ((tr.state a.val k).fg.σ E.root).Th = E.root := by
  rcases tree_cases hr hy hX with rfl | ⟨m, hm, hacc⟩
  · cases ha
  obtain ⟨k, hk, src, hc⟩ := hr.att_unforgeable y hy m a (Or.inr ⟨X, ⟨true, hacc⟩, ha⟩) hav
  have hcl := (hr.cutLaw a.val hav k _ hc).1
  rw [OnBlockLaw.stock_client, FG.ClientRule.witnessed_create] at hcl
  exact ⟨k, hk.trans hm, entry_of_witnessedCreateAtt (fg_reachable hr hav k) hcl⟩

/-- **Fact N on a run.** Below a block `W` of an honest tree above height `j ≥ 1` lies its entry
`E` at `j`; an honest crossing row at `j` names a block `N` of the reader's `K` (the witness of a
timeout, or `E`) at height `j` entering it, held when it extends `Σ.F` in `K`, an honest block,
with a source satisfying `G` above it. `N` need not lie below `W`. -/
theorem frame_named_source_of {ini} (hr : Node.LocalRun proposer dg H sg tr ini)
    (hnc : NoCollRun dg tr) (hbound : 2 * Hᶜ.ncard < P.n) {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {G : A.Blk → Prop} {h₀ : Nat} (hsrc : RowsFrom tr H G y i h₀)
    {W : A.Blk} (hW : W ∈ (tr.state y i).fg.tree) {j : Nat}
    (hj0 : h₀ ≤ j) (hj1 : 1 ≤ j) (hj2 : j < ((tr.state y i).fg.σ W.root).h) :
    ∃ E ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc E W ∧
      ((tr.state y i).fg.σ E.root).h = j ∧ ((tr.state y i).fg.σ E.root).Th = E.root ∧
      ∃ N ∈ (tr.state y i).fg.keptSet, ((tr.state y i).fg.keptσ N.root).h = j ∧
        ((tr.state y i).fg.keptσ N.root).Th = N.root ∧
        (Anc (tr.state y i).fg.keptSet (tr.state y i).fg.F N → N ∈ (tr.state y i).fg.tree) ∧
        N ∈ tr.HonestBlocks H ∧
        ∃ D, G D ∧ IsHonestSource tr H D N.root ∧ Anc (tr.HonestBlocks H) N D := by
  have hw := witnessedRead_run hr hnc i
  have hRs := fg_reachable hr hy i
  have hR := KStore.wReachable_ofKept hRs
  have hT : ∀ {B}, B ∈ (tr.state y i).fg.tree → B ∈ (KStore.ofKept (tr.state y i).fg).tree :=
    fun hB => by rwa [KStore.ofKept_tree]
  have hσ : ∀ {B}, B ∈ (tr.state y i).fg.tree →
      (tr.state y i).fg.keptσ B.root = (tr.state y i).fg.σ B.root := fun hB => hRs.keptσ_eq hB
  obtain ⟨E, hE, hEX, hEh, hET, Q, hQ, hv⟩ := KStore.kept_crossing_quorum hR
    (KStore.tree_sub_kept hR (hT hW)) hj1 (by rw [KStore.ofKept_σ, hσ hW]; exact hj2)
  obtain ⟨hEt, hEXt⟩ := KStore.anc_tree_of_anc_kept hR hEX (hT hW)
  simp only [Store.Anc, KStore.ofKept_tree] at hEt hEXt
  rw [KStore.ofKept_σ] at hEh hET
  obtain ⟨v, hvQ, hvH⟩ := honest_mem hbound hQ
  obtain ⟨Y, -, hYX, a, ha, rfl, hah, hcase⟩ := hv v hvQ
  obtain ⟨hYt, -⟩ := KStore.anc_tree_of_anc_kept hR hYX (hT hW)
  rw [KStore.ofKept_tree] at hYt
  obtain ⟨N, hN, hNr⟩ : ∃ N ∈ (KStore.ofKept (tr.state y i).fg).keptSet, N.root = a.T := by
    rcases hcase with he | ⟨-, N, hN, hNr⟩
    · exact ⟨E, hE, he.symm⟩
    · exact ⟨N, hN, hNr⟩
  obtain ⟨D, hD, hDs⟩ := rowsFrom_iff.1 hsrc Y hYt a ha hvH (hah ▸ hj0)
  -- the signer's entry is `N`, at the row's height
  obtain ⟨k, hk, E', hE', hE'r, hE'h, hE'T⟩ := row_signed_entry hr hy hYt ha hvH
  obtain rfl : E' = N := hw.occurrence E' (Or.inl ⟨a.val, hvH, k, hE'⟩) N
    (Or.inr (KStore.mem_honestKept.2 ⟨y, hy, i, le_rfl, hN⟩)) (hE'r.trans hNr.symm)
  have hagree := hw.σ_agree hy hvH le_rfl hk.le hN
    (KStore.tree_sub_kept (hw.reachable a.val hvH k hk.le) (by rwa [KStore.ofKept_tree]))
  rw [KStore.ofKept_σ, KStore.ofKept_σ, (fg_reachable hr hvH k).keptσ_eq hE'] at hagree
  -- the source lies above `N`
  obtain ⟨x, hx, k', hDt, hDT⟩ := isHonestSource_iff.1 hDs
  obtain ⟨⟨E'', hE'', hE''r, hE''D, -, -⟩, -⟩ :=
    Store.entry_state_of_source _ _ _ _ (fg_reachable hr hx k') D hDt
  obtain rfl : E'' = E' := (honest_blocks_coherent hr hnc).1 ⟨x, hx, k', hE''⟩ ⟨a.val, hvH, k, hE'⟩
    (hE''r.trans (hDT.trans hE'r.symm))
  rw [KStore.ofKept_keptSet] at hN
  refine ⟨E, hEt, hEXt, (hσ hEt) ▸ hEh, (hσ hEt) ▸ hET, E'', hN, by rw [hagree, hE'h, hah],
    by rw [hagree, hE'T], fun hF => ?_, ⟨a.val, hvH, k, hE'⟩, D, hD, by rw [hE'r]; exact hDs,
    hE''D.mono (fg_tree_subset_honest hx k')⟩
  have hF' : Anc (KStore.ofKept (tr.state y i).fg).keptSet (KStore.ofKept (tr.state y i).fg).F
      E'' := by rw [KStore.ofKept_keptSet, KStore.ofKept_F]; exact hF
  have h := KStore.kept_ext_F_sub_tree hR hF'
  rwa [KStore.ofKept_tree] at h

/-- **The named block above a held block.** Let `B` be a block of the frame of an honest node,
lower than `j`, and compatible with every source satisfying `G`. The named block `N` of the honest
crossing row at `j` below a block `W` above `j` is held, above `B`, at height `j` and entering it,
with a source satisfying `G` above it. -/
theorem frame_named_above {ini} (hr : Node.LocalRun proposer dg H sg tr ini)
    (hnc : NoCollRun dg tr) (hbound : 2 * Hᶜ.ncard < P.n) {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {G : A.Blk → Prop} {h₀ : Nat} (hsrc : RowsFrom tr H G y i h₀)
    {W : A.Blk} (hW : W ∈ (tr.state y i).fg.tree) {j : Nat}
    (hj0 : h₀ ≤ j) (hj1 : 1 ≤ j) (hj2 : j < ((tr.state y i).fg.σ W.root).h)
    {B : A.Blk} (hB : B ∈ (Node.frame (tr.state y i)).tree)
    (hBj : ((tr.state y i).fg.σ B.root).h < j)
    (hGB : ∀ D, G D → Compatible (tr.HonestBlocks H) D B) :
    ∃ N ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc B N ∧
      ((tr.state y i).fg.σ N.root).h = j ∧ ((tr.state y i).fg.σ N.root).Th = N.root ∧
      ∃ D, G D ∧ IsHonestSource tr H D N.root ∧ Anc (tr.HonestBlocks H) N D := by
  have hw := witnessedRead_run hr hnc i
  have hRs := fg_reachable hr hy i
  have hR := KStore.wReachable_ofKept hRs
  obtain ⟨hBt, hFB⟩ := hB
  have hT : ∀ {B}, B ∈ (tr.state y i).fg.tree → B ∈ (KStore.ofKept (tr.state y i).fg).tree :=
    fun hB => by rwa [KStore.ofKept_tree]
  have hBK : B ∈ (KStore.ofKept (tr.state y i).fg).keptSet := KStore.tree_sub_kept hR (hT hBt)
  obtain ⟨-, -, -, -, -, N, hN, hNh, hNT, hNt, -, D, hD, hDs, hND⟩ :=
    frame_named_source_of hr hnc hbound hy hsrc hW hj0 hj1 hj2
  have hNK : N ∈ (KStore.ofKept (tr.state y i).fg).keptSet := by
    rw [KStore.ofKept_keptSet]; exact hN
  have not_below : ¬ Anc (tr.HonestBlocks H) N B := fun hNB => by
    have := (KStore.kept_anc_height hR (hw.anc_kept hy le_rfl hNB hBK)).1
    rw [KStore.ofKept_σ, hRs.keptσ_eq hBt] at this
    omega
  have hBN : Anc (tr.HonestBlocks H) B N := by
    rcases hGB D hD with hDB | hBD
    · exact absurd (hND.trans hDB) not_below
    · exact (Anc.total hw.coherent hND hBD).resolve_left not_below
  have hBNK := hw.anc_kept hy le_rfl hBN hNK
  have hFBK : Anc (KStore.ofKept (tr.state y i).fg).keptSet (tr.state y i).fg.F B :=
    Anc.mono (fun _ h => KStore.tree_sub_kept hR (hT h)) hFB
  have hNT' : N ∈ (tr.state y i).fg.tree := hNt (by
    have h := hFBK.trans hBNK
    rwa [KStore.ofKept_keptSet] at h)
  have hσN := hRs.keptσ_eq hNT'
  exact ⟨N, hNT', (by
    have h := (KStore.anc_tree_of_anc_kept hR hBNK (hT hNT')).2
    simpa only [Store.Anc, KStore.ofKept_tree] using h), hσN ▸ hNh, hσN ▸ hNT, D, hD,
    hDs, hND⟩

end Consensus.Goldilocks.Compose.FrameGeometry

end
