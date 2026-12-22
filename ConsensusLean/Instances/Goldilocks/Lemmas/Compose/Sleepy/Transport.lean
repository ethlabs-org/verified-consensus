module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.CarryServed
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy`: what an origin carries to the next voters

Transport and the non-root case of S3 (`SleepyInvariantUpTo`): for an origin `C` of label `s` and an
honest slot-`(s+1)` vote whose `Σ.F` is at or below `C`, the counted votes and heads reach the voter
in time (`AC.CarryAt`), and, for a result, every slot-`s` vote of the voter's merged view reaches
the writer (A1.8 (d)). Under `Sync[0, ∞)`: each counted vote was admitted by the writer (so
forwarded) and each counted head accepted by it (so relayed) before `t_s + 2Δ`; the voter is joined
at its vote, so awake since `t_s` with its pool kept, and processes them before `t_s + 3Δ`; the
relay applies since the voter's `Σ.F` is below `C`, below each head. -/

namespace Consensus.Goldilocks.Compose

variable {wm : AC.WriteMode}

open AC (ACParams Vote Payload)

/-! ### One honest node over an AC trace -/

section Node

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {T : AC.GTrace sp FGP}

/-- **Frames are closed under acceptance**: every ancestor (inside `U`) of a block of an honest
node's frame at a call is genesis or was accepted by the node at that call or an earlier one. With
the unlock given. -/
theorem frame_anc_acceptedU
    {u : Nat → Set AC.Lock} {ini} (hr : AC.ACLocalRunU wm u H U T ini)
    {y : Fin sp.n} (hy : y ∈ H) :
    ∀ i (ℓ : ACLabel (AC.goldilocksAC sp FGP)), T.CallAt y i ℓ → ∀ B ∈ ℓ.frame.tree, ∀ X,
      Anc U X B → X.root = sp.genesisRoot ∨ ∃ k ≤ i, T.AcceptAt y k X := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro ℓ hc
    have step : ∀ Φ : AC.Frm sp.n FGP, Φ.tree ⊆ U →
        (AC.goldilocksAC sp FGP).CallOK U Φ (T.time i) ℓ.call ℓ.frame →
        (∀ B ∈ Φ.tree, ∀ X, Anc U X B → X.root = sp.genesisRoot ∨ ∃ k ≤ i, T.AcceptAt y k X) →
        ∀ B ∈ ℓ.frame.tree, ∀ X, Anc U X B →
          X.root = sp.genesisRoot ∨ ∃ k ≤ i, T.AcceptAt y k X := by
      intro Φ hΦU hok hv B hB X hX
      obtain ⟨-, hm⟩ := hok
      generalize hcall : ℓ.call = c at hm
      cases c with
      | block B₀ =>
        rw [hm.1.tree_eq] at hB
        rcases hB.1 with rfl | hB'
        · rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hX with rfl | ⟨Q, hXQ, hQ⟩
          · exact Or.inr ⟨i, le_rfl, ℓ, hc, hcall⟩
          · obtain ⟨P, hP, hPr⟩ := hm.1.parent_mem
            have hQP : Q = P :=
              hr.coherent.1 hQ.1 (hΦU hP) (Option.some.inj (hQ.2.2.symm.trans hPr))
            exact hv P hP X (hQP ▸ hXQ)
        · exact hv B hB' X hX
      | message m => exact hv B (hm.1 ▸ hB) X hX
      | tick => exact hv B (hm ▸ hB) X hX
      | proposal => exact hv B (hm ▸ hB) X hX
      | toFG => exact hv B (hm ▸ hB) X hX
      | restart => exact hv B (hm ▸ hB) X hX
    rcases hr.frameLaw y hy i ℓ hc with
      ⟨-, Φ₀, ⟨htree, hroot, -, hpar, -⟩, hin, hok⟩ | ⟨j, ℓ', hj, hc', -, hok⟩
    · refine step Φ₀ hin.2 hok fun B hB X hX => Or.inl ?_
      rw [htree, Set.mem_singleton_iff] at hB
      subst hB
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hX with rfl | ⟨Q, -, hQ⟩
      · exact hroot
      · exact absurd (hQ.2.2.symm.trans hpar) (Option.some_ne_none _)
    · have hin' : ℓ'.frame.tree ⊆ U := by
        rcases hr.frameLaw y hy j ℓ' hc' with ⟨-, Φ₀, -, -, h⟩ | ⟨j, ℓ', -, -, -, h⟩ <;>
          exact h.1.2
      exact step _ hin' hok fun B hB X hX =>
        (ih j hj ℓ' hc' B hB X hX).imp_right fun ⟨k, hk, h⟩ => ⟨k, hk.trans hj.le, h⟩

/-- **What a result's writer did with its counted votes**: each was admitted (or sent) by the
writer at a time in `[t_s, t_s + 2Δ)` (its stamp, below the resolution time), and its head extends
the result and is genesis or was accepted by the writer before `t_s + 2Δ` (the head's stamp). -/
theorem result_writer {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {X : Fin sp.n} (hX : X ∈ H) {i₀ s : Nat} {C : AC.Blk sp.n FGP} {CV : Set (Vote sp.n)}
    (hR : AC.ResultAt T X i₀ s C CV) :
    ∀ v ∈ CV, v.slot = s ∧
      (∃ k, T.SendOrAdmit X k v ∧ sp.ts s ≤ T.time k ∧ T.time k < sp.ts s + 2 * sp.Δ) ∧
      ∃ Hv ∈ U, Hv.root = v.head ∧ Anc U C Hv ∧
        (Hv.root = sp.genesisRoot ∨ ∃ k, T.AcceptAt X k Hv ∧ T.time k < sp.ts s + 2 * sp.Δ) := by
  obtain ⟨ℓX, ⟨hcX, htick, -, -⟩, -, rfl⟩ := hR
  have hΦXU := (AC.frameIn_of_callAt hr hX hcX).2
  rintro v ⟨hvp, -, hvres, R, hR, hRr, hCR⟩
  have hvs : v.slot = s := AC.state_pool_slotU sp hr.toU hini hX i₀ s v hvp
  -- the stamps of the vote and of its head are before `t_s + 2Δ`
  obtain ⟨hvst, hbst⟩ : (T.state X i₀).voteStamp v < AC.ETime.of (sp.ts s + 2 * sp.Δ) ∧
      (T.state X i₀).blockStamp v.head < AC.ETime.of (sp.ts s + 2 * sp.Δ) :=
    (AC.resolutionTime_elim hvres).2.2
  refine ⟨hvs, ?_, R, hΦXU hR, hRr, Anc.mono hΦXU hCR, ?_⟩
  · obtain ⟨k, -, hsend, hst, hsl⟩ := AC.pool_origin_sentU hr.toU hini hX i₀ v (hvs ▸ hvp)
    rw [hst, AC.etime_of_lt_of] at hvst
    exact ⟨k, hsend, (AC.ts_le_iff_le_slot sp (hr.time_nonneg k) s).2
      (by rw [← hvs]; exact_mod_cast hsl), hvst⟩
  · rcases frame_anc_acceptedU hr.toU hX i₀ ℓX hcX R hR R Relation.ReflTransGen.refl with
      hg | ⟨k, hk, hacc⟩
    · exact Or.inl hg
    · refine Or.inr ⟨k, hacc, not_le.1 fun hge => ?_⟩
      have hki : k < i₀ := by
        refine lt_of_le_of_ne hk ?_
        rintro rfl
        obtain ⟨ℓ', hc', hcall⟩ := hacc
        rw [Option.some.inj (hc'.2.symm.trans hcX.2), htick] at hcall
        cases hcall
      rw [← hRr] at hbst
      have h := (blockStamp_ge_of_accept hr hX hacc (AC.accept_ne_genesisU sp hr.toU hX hacc) i₀
        hki).trans_lt
        hbst
      rw [AC.etime_of_lt_of] at h
      linarith only [h, hge]

/-- **What an optimistic selection's writer did with its counted votes**: each was admitted (or
sent) by the writer at a time in `[t_s, t_s + 2Δ)` (at or before the selection), and its head
extends the selection and is genesis or was accepted by the writer before `t_s + 2Δ` (it is in
the writer's frame at the selection). -/
theorem optimistic_writer_votes {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {x : Fin sp.n} (hx : x ∈ H) {i₀ s : Nat} {C : AC.Blk sp.n FGP} {CV : Set (Vote sp.n)}
    (hO : AC.OptimisticLockAt T x i₀ s C CV) :
    ∀ v ∈ CV, v.slot = s ∧
      (∃ k, T.SendOrAdmit x k v ∧ sp.ts s ≤ T.time k ∧ T.time k < sp.ts s + 2 * sp.Δ) ∧
      ∃ Hv ∈ U, Hv.root = v.head ∧ Anc U C Hv ∧
        (Hv.root = sp.genesisRoot ∨ ∃ k, T.AcceptAt x k Hv ∧ T.time k < sp.ts s + 2 * sp.Δ) := by
  obtain ⟨ℓx, A, hp, hsl, hsel, rfl⟩ := hO
  have hc := hp.1
  have hti : T.time i₀ < sp.ts (sp.slot (T.time i₀)) + 2 * sp.Δ := by
    exact AC.optimisticSelect_time_lt hsel
  rw [hsl] at hti
  have hΦU := (AC.frameIn_of_callAt hr hx hc).2
  rintro v ⟨hvA, R, hR, hRr, hCR⟩
  have hv1 := AC.optimisticPoint_pool_postU hr.toU hx hp s hvA
  have hvs : v.slot = s := AC.state_pool_slotU sp hr.toU hini hx (i₀ + 1) s v hv1
  refine ⟨hvs, ?_, R, hΦU hR, hRr, Anc.mono hΦU hCR, ?_⟩
  · obtain ⟨k, hk, hsend, -, hsl'⟩ :=
      AC.pool_origin_sentU hr.toU hini hx (i₀ + 1) v (hvs ▸ hv1)
    exact ⟨k, hsend, (AC.ts_le_iff_le_slot sp (hr.time_nonneg k) s).2
      (by rw [← hvs]; exact_mod_cast hsl'), (hr.time_mono (Nat.le_of_lt_succ hk)).trans_lt hti⟩
  · rcases frame_anc_acceptedU hr.toU hx i₀ ℓx hc R hR R Relation.ReflTransGen.refl with
      hg | ⟨k, hk, hacc⟩
    · exact Or.inl hg
    · exact Or.inr ⟨k, hacc, lt_of_le_of_lt (hr.time_mono hk) hti⟩

end Node

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

variable {s₀ : Nat}

end Consensus.Goldilocks.Compose

end
