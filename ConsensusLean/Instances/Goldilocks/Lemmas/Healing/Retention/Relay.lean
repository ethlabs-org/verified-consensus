module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Attest
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ConfirmationScore
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.CarryServed

public section

/-! # Goldilocks Healing, HR.4: the writers of fast locks

What a writer of a fast lock did with its counted votes before `t_s + 2Δ` (`fastLock_writer`:
`Compose.optimistic_writer_votes` for an optimistic lock, and the argument of
`Compose.result_writer` for the fast test's selected block instead of the result), that a fast lock
counts a vote (`fastLock_counted_nonempty`), and the counted head that a writer of either kind
supplies above a target, accepted before the slot freeze (`raw_writer_relay_source`). The timing and
writer-carry steps are the shared ones of `Compose/Sleepy/Timing`. -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Vote Payload)
open Compose

/-! ### One honest node over an AC trace -/

section Node

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {T : AC.GTrace sp FGP}

/-- **What the writer of a fast lock did with its counted votes** (`result_writer` and
`optimistic_writer_votes`, for the selected block): each was admitted (or sent) by
the writer at a time in `[t_s, t_s + 2Δ)`, and its head extends the selected block and is genesis
or was accepted by the writer before `t_s + 2Δ`. -/
theorem fastLock_writer {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {x : Fin sp.n} (hx : x ∈ H) {i₀ s : Nat} {D : AC.Blk sp.n FGP} {CV : Set (Vote sp.n)}
    (hfl : AC.FastLockAt T x i₀ s D CV) :
    ∀ v ∈ CV, v.slot = s ∧
      (∃ k, T.SendOrAdmit x k v ∧ sp.ts s ≤ T.time k ∧ T.time k < sp.ts s + 2 * sp.Δ) ∧
      ∃ Hv ∈ U, Hv.root = v.head ∧ Anc U D Hv ∧
        (Hv.root = sp.genesisRoot ∨ ∃ k, T.AcceptAt x k Hv ∧ T.time k < sp.ts s + 2 * sp.Δ) := by
  rcases hfl with ⟨ℓX, C, ⟨hcX, htick, -, -⟩, -, -, rfl⟩ | hopt
  swap
  · exact optimistic_writer_votes hr hini hx hopt
  have hΦXU := (AC.frameIn_of_callAt hr hx hcX).2
  rintro v ⟨hvp, -, hvres, R, hR, hRr, hCR⟩
  obtain rfl := AC.state_pool_slot sp hr hini hx i₀ s v hvp
  obtain ⟨hvst, hbst⟩ := (AC.resolutionTime_elim hvres).2.2
  refine ⟨rfl, ?_, R, hΦXU hR, hRr, Anc.mono hΦXU hCR, ?_⟩
  · obtain ⟨k, -, hsend, hst, hsl⟩ := AC.pool_origin_sent hr hini hx i₀ v hvp
    rw [hst, AC.etime_of_lt_of] at hvst
    exact ⟨k, hsend, (AC.ts_le_iff_le_slot sp (hr.time_nonneg k) v.slot).2
      (by exact_mod_cast hsl), hvst⟩
  · refine (frame_anc_accepted hr hx i₀ ℓX hcX R hR R .refl).imp_right fun ⟨k, hk, hacc⟩ =>
      ⟨k, hacc, ?_⟩
    have hki : k < i₀ := by
      refine lt_of_le_of_ne hk ?_
      rintro rfl
      obtain ⟨ℓ', hc', hcall⟩ := hacc
      rw [Option.some.inj (hc'.2.symm.trans hcX.2), htick] at hcall
      cases hcall
    exact AC.etime_of_lt_of.1 ((blockStamp_ge_of_accept hr hx hacc
      (AC.accept_ne_genesis sp hr hx hacc) i₀ hki).trans_lt (hRr ▸ hbst))

/-- **A fast lock counts a vote**: the fast test passes with half of the committee (`n ≥ 1`), the
optimistic test with three quarters, and each counted validator has a counted vote. -/
theorem fastLock_counted_nonempty (hcommittee : 0 < sp.committeeSize)
    {x : Fin sp.n} {i₀ s : Nat} {D : AC.Blk sp.n FGP}
    {CV : Set (Vote sp.n)} (hfl : AC.FastLockAt T x i₀ s D CV) : CV.Nonempty := by
  rcases hfl with ⟨ℓX, C, -, -, hsel, rfl⟩ | ⟨ℓx, A, -, hsl, hsel, rfl⟩
  · obtain ⟨⟨-, -, hfast⟩, -⟩ := AC.deepest_mem hsel
    have hhalf := hfast.half_fastCounted
    obtain ⟨i, v, hv, -⟩ := Set.nonempty_of_ncard_ne_zero
      (s := {w | ∃ v ∈ AC.fastCounted sp (T.state x i₀) ℓX.frame s D, v.val = w})
      (by omega)
    exact ⟨v, hv⟩
  · have hq := AC.optimisticSelect_pass hsel
    generalize hS : AC.optimisticVoters _ _ _ _ _ = S at hq
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero (s := S) (by omega)
    rw [← hS] at hi
    obtain ⟨v, hv, -, hvD⟩ := hi
    exact ⟨v, hsl ▸ hv, hvD⟩

/-- A raw writer supplies a counted head above the target, accepted before the slot freeze. -/
theorem raw_writer_relay_source
    (hcommittee : 0 < sp.committeeSize) {ini}
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {x : Fin sp.n} (hx : x ∈ H) {i s : Nat}
    {B C : AC.Blk sp.n FGP} {CV : Set (Vote sp.n)}
    (hwriter : AC.ResultAt T x i s C CV ∨ AC.FastLockAt T x i s C CV)
    (hBC : Anc U B C) :
    ∃ v ∈ CV, ∃ D ∈ U, D.root = v.head ∧ Anc U B D ∧
      (D.root = sp.genesisRoot ∨
        ∃ q, T.AcceptAt x q D ∧ T.time q < sp.ts s + 2 * sp.Δ) := by
  have hne : CV.Nonempty := by
    rcases hwriter with hR | hF
    · have hm := AC.result_majority hR
      obtain ⟨w, v, hv, _⟩ := Set.nonempty_of_ncard_ne_zero
        (s := {w | ∃ v ∈ CV, v.val = w}) (by omega)
      exact ⟨v, hv⟩
    · exact fastLock_counted_nonempty hcommittee hF
  obtain ⟨v, hv⟩ := hne
  have hw := hwriter.elim (fun hR => result_writer hr hini hx hR v hv)
    (fun hF => fastLock_writer hr hini hx hF v hv)
  obtain ⟨D, hD, hDr, hCD, hacc⟩ := hw.2.2
  exact ⟨v, hv, D, hD, hDr, hBC.trans hCD, hacc⟩

end Node

end Consensus.Goldilocks.Healing

end
