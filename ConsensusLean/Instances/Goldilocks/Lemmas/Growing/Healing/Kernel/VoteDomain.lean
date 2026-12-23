module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteRoots
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.RowLabel
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Cache
import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.LeftEntry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.LowFinalized
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.High
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.SeededWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family

public section

/-! # Finite vote-domain assembly at independently honest cuts

The held-store geometry (`seeded_witness_of_geometry`) on the voter's frozen tree, closed by the
causal vote-row exclusion (`row_origin_label_lt_at`): the exact frozen endpoint without a
writer-survival premise.
-/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload)
open Consensus.Goldilocks.Store

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

set_option linter.unusedVariables false in
/-- Finite domain reduction with exactly the frozen earlier-comparison inputs, inside the deep
quarantine (`hpre`). -/
theorem held_target_vote_domain_before_of_quarantine_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y v : Fin sp.n} {r i q m : Nat} {B S : AC.Blk sp.n (List (FG.Att sp.n))}
    (hx : x ∈ H (tr.time r)) (hy : y ∈ H (tr.time i))
    (hBx : B ∈ (tr.state x r).fg.tree) (hrb : tr.time r ≤ b)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcast : AC.CastAt tr.projAC y i ell e) (hib : tr.time i ≤ b)
    (hheld : Anc (tr.HonestBlocksAt H) ell.frame.F B →
      B ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot)
    (hS : HighOrigin tr H g v q m S) (hqb : tr.time q ≤ b) (hm : m < e.msg.slot)
    (hBS : Compatible (tr.HonestBlocksAt H) B S)
    (hcompare : ∀ z d n O, d < i → HighOrigin tr H g z d n O →
      Compatible (tr.HonestBlocksAt H) B O)
    (hseedCompare : ∀ z d n O, d < i → HighOrigin tr H g z d n O →
      Compatible (tr.HonestBlocksAt H) S O)
    (hpair : ∀ z d n O, d < i → HighOrigin tr H g z d n O →
      ∀ z' d' n' O', d' < i → HighOrigin tr H g z' d' n' O' →
      Compatible (tr.HonestBlocksAt H) O O')
    (hpre : ResetPremisesUpTo.InQuarantine sp g b) :
    Anc (tr.HonestBlocksAt H) B ell.frame.F ∨
      B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot) := by
  have hU := Compose.Growing.honest_blocks_coherent hp.run hp.noColl
  have ht := hp.run.time_nonneg i
  have hle : ∀ c < i, tr.time c ≤ tr.time i := fun _ hc => hp.run.time_mono hc.le
  have hr := fg_reachable_at hp.run ht hle hy
  have hsub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H := fun _ h => ⟨y, i, _, ht, hle, hy, h⟩
  have hanc {X Y : AC.Blk sp.n (List (FG.Att sp.n))} :=
    store_anc_of_honest_anc_at hp.run hp.noColl ht hle hy (A := X) (C := Y)
  obtain ⟨-, hJ, hFJ, ⟨Bj, hBj, hBjJ, hBjhj⟩, -, hmax, -⟩ := cache_invariants _ _ _ _ hr
  have hFe : ell.frame.F = (tr.state y i).fg.F := by
    rw [Outcome.frame_of_call hp.run hy hcast.1]
    rfl
  have hdom : AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot ⊆ (tr.state y i).fg.tree :=
    fun _ hW => (frame_tree_subset_at hp.run hp.noColl hy hcast.1).2 hW.1
  have frozen {z d l O} (ho : HighOrigin tr H g z d l O) (hd : tr.time d ≤ b)
      (hl : l < e.msg.slot) (hFO : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F O) :=
    high_origin_frozen_head_at hp ho hd hy hcast hl (hFe ▸ hFO)
  -- the origins of the held rows are written before the vote and have earlier labels
  let Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop := fun O l =>
    ∃ z d, HighOrigin tr H g z d l O ∧ d < i ∧ l < e.msg.slot
  have left {E C} (hE : E ∈ (tr.state y i).fg.tree)
      (hET : ((tr.state y i).fg.σ E.root).Th = E.root)
      (hEh : HZ tr H g + 1 ≤ ((tr.state y i).fg.σ E.root).h) (hEC : (tr.state y i).fg.Anc E C)
      (hlt : ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ C.root).h) :
      ∃ O l, Q O l ∧ Anc (tr.HonestBlocksAt H) E O := by
    obtain ⟨W, hW, att, ha, z, d, hz, hd, hs, -, c, hc, l, O, ho, hEO⟩ :=
      hp.left_entry_origin_of_quarantine_at ht hle hy hib hE hET hEh hEC hlt hpre
    exact ⟨O, l, ⟨z, c, ho, hc.trans hd, row_origin_label_lt_at hp hy hcast hW ha hz hs hd hc ho⟩,
      hEO⟩
  have hQB {O l} : Q O l → Compatible (tr.HonestBlocksAt H) O B := fun ⟨z, d, ho, hd, _⟩ =>
    (hcompare z d l O hd ho).symm
  have key := Compose.Growing.seeded_witness_of_geometry (A := goldilocksNode sp) hU
    (tr.state y i).fg hsub (fun _ _ h => h_le_of_store_anc hr h) (fun _ _ h hW => hanc h hW)
    hJ hFJ (Healing.Store.hj_lt_hmax_of_reachable hr) hmax (h₀ := HZ tr H g) (B := B) (Q := Q)
    ?_ ?_ hdom (fun _ _ => hQB) ?_
    (fun _ _ _ _ ⟨_, _, ho, hd, hl⟩ hEO hFE _ _ =>
      let ⟨W, hW, hOW⟩ := frozen ho ((hle _ hd).trans hib) hl (hFE.trans hEO)
      ⟨W, hW, hEO.trans hOW⟩)
    fun hFB => ⟨B, hheld (hFe ▸ hFB), .refl⟩
  · rcases key with h | ⟨hFB, D, hD, hBD, hvD⟩
    · exact Or.inl (hFe ▸ h)
    · exact (vote_viable_of_root_at hp.run hp.noColl hy hcast (Or.inl (hFe ▸ hFB))
        (Or.inl ⟨D, hD, hBD, hvD⟩)).symm
  · -- the block that justified a high `J` left its height
    intro hhigh
    obtain ⟨E, hE, hEr, hEB, hcase⟩ := Consensus.Goldilocks.Store.J_entry_hj _ _ hr hBj
    obtain rfl := hU.1 (hsub hE) (hsub hJ) (hEr.trans hBjJ)
    obtain ⟨hJh, hJT⟩ := hcase.resolve_left fun h => by omega
    have := ProtocolBlocks.hj_lt_h hr hBj
    exact ⟨hJh.trans hBjhj, left hE hJT (by omega) hEB (by omega)⟩
  · -- a held chain leaves an entry above the height of `B` above `B`
    intro X hB hX j hj hj1 hBh hjX
    obtain ⟨E, hE, hEX, rfl, hET⟩ :=
      Consensus.Goldilocks.Store.entry_at_height _ _ hr hX hj1 hjX.le
    obtain ⟨O, l, hO, hEO⟩ := left hE hET hj hEX hjX
    refine ⟨E, hE, hEX, rfl, hanc ((Compose.Growing.compatible_of_anc_left hU hEO
      (hQB hO)).resolve_left fun h => ?_) hE, O, l, hO, hEO⟩
    exact hBh.not_ge (h_le_of_store_anc hr (hanc h hB))
  · -- the frozen tree holds a block above the seed that compares with `B`
    intro hlow
    have hFS := hp.low_finalized_below_origin_at ht hle hy hib hlow hS hqb
    obtain ⟨W, hW, hSW, hWB⟩ : ∃ W ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
        Anc (tr.HonestBlocksAt H) S W ∧ Compatible (tr.HonestBlocksAt H) W B := by
      rcases hBS with hBS | hSB
      · obtain ⟨W, hW, hSW⟩ := frozen hS hqb hm hFS
        exact ⟨W, hW, hSW, Or.inr (hBS.trans hSW)⟩
      · exact ⟨B, hheld (hFe ▸ hFS.trans hSB), hSB, Or.inl .refl⟩
    exact ⟨W, hW, Outcome.high_of_anc_at hp.run hp.noColl hS ht hle hy (hdom hW) hSW,
      hFS.trans hSW, hWB⟩

end Consensus.Goldilocks.Healing.Growing.KernelProof

end
