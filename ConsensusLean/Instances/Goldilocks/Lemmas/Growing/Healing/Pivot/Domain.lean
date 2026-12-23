module
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Cache
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.RootSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.HighFloor
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HeldRoots
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.LowFinalized
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameKey
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.Frames
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.High
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ProposalCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.SeededWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.LeftEntry
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Held-target proposal domain

A proposer's held target that compares with the earlier origins is below the finalized tip or
viable: the held-store geometry (`seeded_witness_of_geometry`), with the reset seed held at the
proposal and the sources of the entries left by the proposer's chains. -/

namespace Consensus.Goldilocks.Healing.Growing.ProposalImpl

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- The held-target proposal domain, with the high-source cover (`CompatibleWithOrigins`
for the target). -/
theorem held_target_proposal_domain_before_covered_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {p : Fin sp.n} {i u : Nat} (hpH : p ∈ H (tr.time i))
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    {ell : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hci : tr.projAC.CallAt p i ell) (hcall : ell.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ell.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts u) (hib : tr.time i ≤ b)
    (hheld : Anc (tr.HonestBlocksAt H) ell.frame.F B → B ∈ ell.frame.tree)
    (hseed : ∃ v q m S, HighOrigin tr H g v q m S ∧ tr.time q < sp.ts u ∧
      Compatible (tr.HonestBlocksAt H) B S)
    (hcompare : ResetPremisesUpTo.CompatibleWithOrigins tr H g a b i (sp.slot (tr.time i)) B) :
    Anc (tr.HonestBlocksAt H) B ell.frame.F ∨ B ∈ ell.frame.viableTree ell.frame.tree := by
  have hU := Compose.Growing.honest_blocks_coherent hp.run hp.noColl
  have ht := hp.run.time_nonneg i
  have hle : ∀ q < i, tr.time q ≤ tr.time i := fun _ hq => hp.run.time_mono hq.le
  have hreach := fg_reachable_at hp.run ht hle hpH
  have hsub : (tr.state p i).fg.tree ⊆ tr.HonestBlocksAt H := fun _ h => ⟨p, i, _, ht, hle, hpH, h⟩
  have hanc {X Y : AC.Blk sp.n (List (FG.Att sp.n))} :=
    store_anc_of_honest_anc_at hp.run hp.noColl ht hle hpH (A := X) (C := Y)
  obtain ⟨-, hJ, hFJ, -, -, hmax, -⟩ := Store.cache_invariants _ _ _ _ hreach
  have hfr := Outcome.frame_of_call hp.run hpH hci
  have hFe : ell.frame.F = (tr.state p i).fg.F := by rw [hfr]; rfl
  have hmem {X} : X ∈ ell.frame.tree ↔
      X ∈ (tr.state p i).fg.tree ∧ (tr.state p i).fg.Anc (tr.state p i).fg.F X := by rw [hfr]; rfl
  obtain ⟨hO, hC⟩ := ResetPremisesUpTo.compatibleWithOrigins_iff.1 hcompare
  have key := Compose.Growing.seeded_witness_of_geometry (A := goldilocksNode sp) hU
    (tr.state p i).fg hsub (fun _ _ h => h_le_of_store_anc hreach h) (fun _ _ h hW => hanc h hW)
    hJ hFJ (Healing.Store.hj_lt_hmax_of_reachable hreach) hmax (h₀ := HZ tr H g) (B := B)
    (Q := fun C _ => Compatible (tr.HonestBlocksAt H) C B) (domain := ell.frame.tree)
    ?_ ?_ (fun _ hW => (hmem.1 hW).1) (fun _ _ h => h) ?_
    (fun E _ _ X _ _ hFE hX hEX =>
      ⟨X, hmem.2 ⟨hX, hanc (hFE.trans (hEX.mono hsub)) hX⟩, hEX.mono hsub⟩)
    fun hFB => ⟨B, hheld (hFe ▸ hFB), .refl⟩
  · rcases key with h | ⟨hFB, W, hW, hBW, hWv⟩
    · exact Or.inl (hFe ▸ h)
    have hBt := hheld (hFe ▸ hFB)
    have hWt := hmem.1 hW
    refine Or.inr ?_
    rw [hfr] at hBt hW ⊢
    exact ⟨hBt, Anc.restrict .refl hBt.2, W, hW, ⟨hWt.1, hWt.2, hWv⟩,
      Anc.restrict hBt.2 (hanc hBW hWt.1)⟩
  · -- the justified block of a high height compares with `B`
    intro hhigh
    refine ⟨?_, _, 0, hp.high_J_root_J_compatible_covered_at ht hle hpH hib hhigh hcompare, .refl⟩
    rcases Goldilocks.Store.J_self_entry hreach with ⟨-, h0⟩ | ⟨h, -⟩
    · omega
    · exact h
  · -- an entry above the height of `B` is below an origin that compares with `B`
    intro X hB hX j hj hj1 hBj hjX
    obtain ⟨E, hE, hEX, rfl, hET⟩ := Goldilocks.Store.entry_at_height _ _ hreach hX hj1 hjX.le
    obtain ⟨C, hEC, hCB⟩ : ∃ C, Anc (tr.HonestBlocksAt H) E C ∧
        Compatible (tr.HonestBlocksAt H) C B := by
      obtain ⟨-, -, -, -, v, d, -, hdi, -, -, ⟨r, hrd, l, O, ho, hEO⟩ | hcov⟩ :=
        hp.left_entry_origin_or_covered_before_at ht hle hpH hib hE hET hj hEX hjX
      · exact ⟨O, hEO, (hO v r l O (hrd.trans hdi) ho).symm⟩
      · obtain ⟨hc, C, s, hm, hs, hEC⟩ := coveredBefore_iff.1 hcov
        exact ⟨C, hEC, (hC hc C s hm hs).symm⟩
    refine ⟨E, hE, hEX, rfl, ?_, C, 0, hCB, hEC⟩
    refine hanc ((Compose.Growing.compatible_of_anc_left hU hEC hCB).resolve_left fun h => ?_) hE
    exact hBj.not_ge (h_le_of_store_anc hreach (hanc h hB))
  · -- the proposer holds the high seed above a low finalized tip
    intro hlow
    obtain ⟨v, q, m, S, hS, hqt, hBS⟩ := hseed
    have hFS := hp.low_finalized_below_origin_at ht hle hpH hib hlow hS (hqt.le.trans (hti ▸ hib))
    have hSt : S ∈ ell.frame.tree := by
      rcases proposal_holds_old_at hp hpH hci hcall hd hti hib hS hqt with h | h
      · exact h
      · rw [(hFe ▸ h : Anc _ S (tr.state p i).fg.F).antisymm hU hFS]
        exact hmem.2 ⟨(Store.cache_invariants _ _ _ _ hreach).1, .refl⟩
    exact ⟨S, hSt, Outcome.high_of_anc_at hp.run hp.noColl hS ht hle hpH (hmem.1 hSt).1 .refl, hFS,
      hBS.symm⟩

end Consensus.Goldilocks.Healing.Growing.ProposalImpl

end
