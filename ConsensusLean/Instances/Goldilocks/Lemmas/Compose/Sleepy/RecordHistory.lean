module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordWrites
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance

public section

/-! # Goldilocks under `Sleepy`: the writer of a node's record -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Payload)

/-- Record provenance and conditional fast-lock retention depend only on AC
execution and candidate geometry at its actual calls, not on the FG handler. -/
theorem record_writer_of_ac {sp : ACParams} {FGP : Type}
    {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n FGP)} {tr : AC.GTrace sp FGP}
    {ini : Fin sp.n → AC.ACState sp.n}
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {y : Fin sp.n} (hy : y ∈ H) {O : AC.Blk sp.n FGP → Nat → Prop} (m : Nat)
    (hOO : ∀ k < m, ∀ C s CV, AC.OptimisticLockAt tr y k s C CV → O C s)
    (hvi : ∀ k < m, ∀ ell, tr.CallAt y k ell → ∀ C ∈ ell.frame.tree, ∀ s, O C s →
      C ∈ ell.frame.viableTree ell.frame.tree ∨ ell.frame.Anc C ell.frame.F) :
    (tr.state y m).latestConfirmed = sp.genesisRoot ∨
      ∃ k < m, ∃ ell, tr.CallAt y k ell ∧ ∃ C ∈ ell.frame.tree,
        C.root = (tr.state y m).latestConfirmed ∧
        ((∃ s CV, AC.ResultAt tr y k s C CV) ∨
          ((∃ CV, AC.OptimisticLockAt tr y k (sp.slot (tr.time k)) C CV) ∧
            ((∀ j, k < j → j < m → ∀ ell', tr.CallAt y j ell' →
                sp.slot (tr.time j) ≤ sp.slot (tr.time k) + 1 ∧ C ∈ ell'.frame.tree) →
              ∃ e, sp.slot (tr.time k) + 2 ≤ e ∧
                (⟨C.root, sp.slot (tr.time k), true, e⟩ : AC.Lock) ∈
                  (tr.state y m).locks))) := by
  induction m with
  | zero =>
    obtain ⟨_, h⟩ := AC.voteStart_iff.1 (hini y)
    left
    change (tr.init y).latestConfirmed = _
    rw [hr.init y hy, h]
    rfl
  | succ m ih =>
    have ih := ih (fun k hk => hOO k (by omega)) (fun k hk => hvi k (by omega))
    have hm := Nat.lt_succ_self m
    by_cases hcall : ∃ ell, tr.CallAt y m ell
    swap
    · rw [tr.state_succ_of_not fun ell h => hcall ⟨ell, h⟩]
      exact ih.imp_right fun ⟨k, hkm, ell, hc, C, hC, hCr, h⟩ =>
        ⟨k, hkm.trans hm, ell, hc, C, hC, hCr, h.imp_right fun ⟨hO, hL⟩ =>
          ⟨hO, fun hcond => hL fun j h₁ h₂ => hcond j h₁ (h₂.trans hm)⟩⟩
    obtain ⟨ell, hc⟩ := hcall
    rw [tr.state_succ_of_call hc]
    obtain ⟨hk, hrl⟩ := call_reclock hr hini hy hc
    rcases recLock_iff.1 hrl with hsame | ⟨C, hC, hCr, hres | ⟨⟨CV, hO⟩, hl⟩⟩
    · -- the call keeps the record, and its fast lock while the condition holds
      rw [hsame]
      refine ih.imp_right fun ⟨k, hkm, ellk, hck, C, hC, hCr, h⟩ => ⟨k, hkm.trans hm, ellk, hck,
        C, hC, hCr, h.imp_right fun ⟨⟨CV, hO⟩, hL⟩ => ⟨⟨CV, hO⟩, fun hcond => ?_⟩⟩
      obtain ⟨e, he, hl⟩ := hL fun j h₁ h₂ => hcond j h₁ (h₂.trans hm)
      obtain ⟨hs, hCm⟩ := hcond m hkm hm ell hc
      exact ⟨e, he, keepAll_iff.1 hk _ hl (keepOK_iff.2 ⟨hs, le_trans hs (show _ ≤ e by omega),
        C, hCm, rfl, hvi m hm ell hc C hCm _ (hOO k (hkm.trans hm) C _ CV hO)⟩)⟩
    · exact Or.inr ⟨m, hm, ell, hc, C, hC, hCr.symm, Or.inl hres⟩
    · rw [AC.viableAncestor_self (AC.frameIn_of_callAt hr hy hc).1 hC
        (hvi m hm ell hc C hC _ (hOO m hm C _ CV hO))] at hl
      exact Or.inr ⟨m, hm, ell, hc, C, hC, hCr.symm, Or.inr ⟨⟨CV, hO⟩, fun _ => hl⟩⟩

end Consensus.Goldilocks.Compose
end
