module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockVeto
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Events
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.CommitteeRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLock
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.AC

set_option backward.isDefEq.respectTransparency false in
/-- At an actual update, old locks use the preceding unlock, slow locks use
earlier confirmations, and fast locks use honest votes in the two possible
slots. A containing block universe permits reuse by a truncated trace. -/
theorem lock_roots_compatible_at_update
    {sp : ACParams} {FGP : Type} {proposer : Nat → Fin sp.n}
    {tr : GTrace sp FGP} {H : Set (Fin sp.n)} {U W : Set (Blk sp.n FGP)} {ini}
    (hr : ACRun proposer tr H U ini) (hW : Coherent W) (hsub : U ⊆ W)
    {y : Fin sp.n} {k u : Nat} (hy : y ∈ H)
    {ell : ACLabel (goldilocksAC sp FGP)} (hu : UpdateAt tr y k u ell)
    {P : Blk sp.n FGP} (hP : P ∈ W)
    (K : CommitteeDict sp.n) (hK : CommitteeP K tr H)
    (hf : ∀ s, u ≤ s → s ≤ u + 1 → 2 * (K.committee s ∩ Hᶜ).ncard < sp.committeeSize)
    (hselect : ∀ r ≤ k, ∀ lr, UpdateAt tr y r u lr →
      getConfirmation sp (tr.state y r) lr.frame u = some P)
    (hun : ∀ x ∈ H, ∀ j e, VoteAt tr x j e → e.msg.slot = u → e.msg.head = P.root)
    (hnext : ∀ x ∈ H, ∀ j e, VoteAt tr x j e → e.msg.slot = u + 1 → VoteExtends W e.msg P)
    (hold : ∀ l ∈ (tr.state y k).locks, l.slot < u →
      ∀ L ∈ W, L.root = l.block → Compatible W L P) :
    ∀ l ∈ (tr.state y k).locks,
      ∀ L ∈ W, L.root = l.block → Compatible W L P := by
  obtain ⟨-, -, hkt, -⟩ := hu
  have down {X Y} (hXY : Anc W X Y) (h : Compatible W Y P) : Compatible W X P :=
    h.elim (fun h => Or.inl (hXY.trans h)) (anc_total hW hXY)
  intro l hl L hL hLr
  by_cases hlt : l.slot < u
  · exact hold l hl hlt L hL hLr
  have hupd {r : Nat} (hrk : r < k) (hrt : tr.time r = sp.ts l.slot + 6 * sp.Δ) : l.slot = u := by
    have hm := hr.localRun.time_mono hrk.le
    have := (ts_le_iff sp).1 (show sp.ts l.slot ≤ sp.ts u by linarith)
    omega
  cases hfast : l.fast
  · obtain ⟨r, hrk, D, ⟨lr, C, hup, hC, hD⟩, L₁, hL₁, hL₁r, hLD⟩ :=
      slow_lock_provenance hr.localRun hr.vstart hy k l hl hfast
    obtain rfl : L = L₁ := hW.1 hL (hsub hL₁) (hLr.trans hL₁r.symm)
    have hls := hupd hrk hup.2.2.1
    rw [hls] at hup hC
    obtain rfl : C = P := Option.some.inj (hC.symm.trans (hselect r hrk.le lr hup))
    exact Or.inl ((hLD.mono hsub).trans ((deepest_mem hD).1.1.2.2.mono
      ((frameIn_of_callAt hr.localRun hy hup.1).2.trans hsub)))
  · obtain ⟨r, hrk, D, CV, hfl, L₁, hL₁, hL₁r, hLD⟩ :=
      fast_lock_provenance hr.localRun hr.vstart hy k l hl hfast
    obtain rfl : L = L₁ := hW.1 hL (hsub hL₁) (hLr.trans hL₁r.symm)
    have hls : l.slot = u ∨ l.slot = u + 1 := by
      rcases hfl with ⟨lr, _, hup, _⟩ | ⟨lr, A, _, hsl, _⟩
      · exact Or.inl (hupd hrk hup.2.2.1)
      · have hm := slot_mono sp (hr.localRun.time_nonneg r) (hr.localRun.time_mono hrk.le)
        rw [hsl, hkt, slot_of_mem sp (u + 1) (by rw [ts_succ]; linarith [sp.toParams.hΔ])
          (by rw [ts_succ, ts_succ]; linarith [sp.toParams.hΔ])] at hm
        omega
    obtain ⟨x, hx, q, e, hv, hes, Q, hQ, hQr, hDQ⟩ :=
      fastLock_honest_vote hr K hK hy hfl (hf l.slot (by omega) (by omega))
    refine down (hLD.mono hsub) ?_
    rcases hls with hls | hls
    · obtain rfl : Q = P := hW.1 (hsub hQ) hP (hQr.trans (hun x hx q e hv (hes.trans hls)))
      exact Or.inl (hDQ.mono hsub)
    · obtain ⟨Q', hQ', hQ'r, hPQ⟩ := hnext x hx q e hv (hes.trans hls)
      obtain rfl : Q = Q' := hW.1 (hsub hQ) hQ' (hQr.trans hQ'r.symm)
      exact anc_total hW (hDQ.mono hsub) hPQ

end Consensus.Goldilocks.AC

end
