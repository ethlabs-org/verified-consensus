module
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Growing
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Honest
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Steps
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # Entries without a quorum are never left (G1.10)

A chain stays at the height of an entry as long as those who voted for it, together with the
faulty validators, are no quorum. -/

/-! ## Goldilocks FG store: quorum-free entries (the core of G1.10)

Every attestation on the chain of `X` that counts for the entry `E` at height `h` (its height
pair is `(h, E)`) was processed by `y` before `T + Δ` (the own proposal is `y`'s first cut at
`T + Δ`, and its payload comes from the pool), so an honest one was signed before `T + Δ`, at a
public time, so at or before `T`, and (K1) at or before `T₀`: its signer is a namer of `E`. The
progress set of a state at height `h` with entry `E` holds only the signers of such attestations
on its chain, so it is no quorum there (nor the target set, inside it): no block from `A` to `X`
justifies or times out, and the height and entry stay. -/

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)}
  {tr : FGTrace P ACP}

/-! ## The store of an honest node along the trace -/

/-- A multiple of `Δ` below `t + Δ`, `t` a multiple of `Δ`, is at most `t`. -/
private theorem le_of_dvd_lt {Δ x t : Int} (hΔ : 0 < Δ) (hx : Δ ∣ x) (ht : Δ ∣ t)
    (h : x < t + Δ) : x ≤ t := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := ht
  have : m < s + 1 := Int.lt_of_mul_lt_mul_left (by rw [Int.mul_add, Int.mul_one]; exact h) hΔ.le
  exact Int.mul_le_mul_of_nonneg_left (by omega) hΔ.le

variable (P ACP)

/-- **G1.10, the core.** -/
theorem quorum_free_entries : QuorumFreeEntries P ACP := by
  classical
  intro acp₀ H U tr 𝓔 T₀ T y hr _ hT hy hK' i X hX htime E hE hK h A hA hAX hAh hATh
  set st := tr.store y (i + 1)
  have hreach := store_reachable hr hy (i + 1)
  -- The attestations on the chain of `X` that name `E` are signed by namers of `E`.
  have hN : ∀ W ∈ st.tree, st.Anc W X → ∀ a ∈ W.fgPayload, a.T = E.root →
      a.val ∈ namers P ACP H tr T₀ E := by
    intro W hW _ a ha haT
    by_cases hv : a.val ∈ H
    swap
    · exact Or.inl hv
    have hlt : ∀ k < i, ∀ ℓ, tr.CallAt y k ℓ → tr.time k < T + P.Δ := by
      intro k hk ℓ hℓ
      rcases htime with ht | ⟨ht, hpX, hsX⟩
      · exact lt_of_le_of_lt (hr.time_mono hk.le) ht
      · exact ht ▸ hr.own_first y hy i X hX hpX (hsX.trans ht.symm) k hk ℓ hℓ
    have hproc : ∃ k, tr.ProcessAt y k a ∧ tr.time k < T + P.Δ := by
      rcases tree_accepted hr hy hW with rfl | ⟨k, hk, hacc⟩
      · cases ha
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact ⟨k, ⟨_, hacc, ha⟩, hlt k hk _ hacc⟩
      obtain rfl : W = X := by simpa using hacc.2.symm.trans hX.2
      rcases htime with ht | ⟨ht, hpX, hsX⟩
      · exact ⟨_, ⟨_, hacc, ha⟩, ht⟩
      obtain ⟨k, hk, hp⟩ := pool_processed hr hy _ a
        (hr.own_payload y hy _ W hacc hpX (hsX.trans ht.symm) a ha)
      exact ⟨k, hp, hlt k hk _ hp.choose_spec.1⟩
    obtain ⟨k, hp, hk⟩ := hproc
    obtain ⟨j, hj, src, hsign⟩ := hr.unforgeable y hy k a hp hv
    have hjT : tr.time j ≤ T := le_of_dvd_lt P.hΔ
      (hr.attest_public a.val hv j src (some a) hsign) hT
      (lt_of_le_of_lt (hr.time_mono hj.le) hk)
    exact Or.inr ⟨j, a, ⟨src, hsign⟩,
      not_lt.1 fun h' => hK' a.val hv j a ⟨src, hsign⟩ h' hjT E hE haT, haT⟩
  have hfail : ∀ Y ∈ st.tree, st.Anc Y X → (st.σ Y.root).Th = E.root →
      ∀ p : Finset (Fin P.n), (∀ v ∈ p, v ∈ namers P ACP H tr T₀ E) →
      ∀ B, ¬ P.fg.quorum.On ((st.σ Y.root).chain ++ [B]) p := fun Y hY hYX hYT p hp B hQ =>
    hK Y hY hYX hYT B (P.fg.quorum.mono
      (fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ v, hp v hv⟩) hQ)
  -- The progress set of a state holds the signers of attestations on its chain on its entry.
  have hU : ∀ W, st.Anc (P.genesisBlock acp₀) W →
      (st.σ W.root).target ⊆ (st.σ W.root).prog ∧ ∀ v ∈ (st.σ W.root).prog,
        ∃ W' ∈ st.tree, st.Anc W' W ∧ ∃ a ∈ W'.fgPayload, a.val = v ∧ a.T = (st.σ W.root).Th := by
    intro W hW
    induction hW with
    | refl =>
      rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, σ_genesis hr hy]
      exact ⟨fun _ h => h, fun v hv => (Finset.notMem_empty v hv).elim⟩
    | tail _ hpar ih =>
      obtain ⟨-, h2, hp⟩ := id hpar
      obtain ⟨htp, p, hpv, hcase⟩ := step_prog (step_σ hr hy h2 hp) ih.1
      refine ⟨htp, ?_⟩
      rcases hcase with ⟨-, hTh, hpe⟩ | ⟨-, hpe⟩
      · rw [hpe, hTh]
        intro v hv
        rcases hpv v hv with hv | ⟨a, ha, hav, haT⟩
        · obtain ⟨W', hW't, hW', a, ha, h'⟩ := ih.2 v hv
          exact ⟨W', hW't, hW'.tail hpar, a, ha, h'⟩
        · exact ⟨_, h2, .refl, a, ha, hav, haT⟩
      · rw [hpe]
        exact fun v hv => (Finset.notMem_empty v hv).elim
  have hg := (accepted_tree P ACP acp₀ st hreach).2.2.2
  -- From `A` to `X`, no block leaves the height and entry.
  have hP : ∀ W, st.Anc A W → st.Anc W X →
      (st.σ W.root).h = h ∧ (st.σ W.root).Th = E.root := by
    intro W hAW
    induction hAW with
    | refl => exact fun _ => ⟨hAh, hATh⟩
    | tail hanc hpar ih =>
      intro hWX
      obtain ⟨h1, h2, hp⟩ := hpar
      have hW₁X := Relation.ReflTransGen.head ⟨h1, h2, hp⟩ hWX
      obtain ⟨ihh, ihT⟩ := ih hW₁X
      obtain ⟨-, p, hpv, hcase⟩ := step_prog (step_σ hr hy h2 hp) (hU _ (hg _ h1)).1
      have hpn : ∀ v ∈ p, v ∈ namers P ACP H tr T₀ E := by
        intro v hv
        rcases hpv v hv with hv | ⟨a, ha, hav, haT⟩
        · obtain ⟨W', hW't, hW', a, ha, hav, haT⟩ := (hU _ (hg _ h1)).2 v hv
          exact hav ▸ hN W' hW't (hW'.trans hW₁X) a ha (haT.trans ihT)
        · exact hav ▸ hN _ h2 hWX a ha (haT.trans ihT)
      rcases hcase with ⟨hh, hTh, -⟩ | ⟨hq, -⟩
      · exact ⟨hh.trans ihh, hTh.trans ihT⟩
      · exact absurd hq (hfail _ h1 hW₁X ihT p hpn _)
  have hXt : X ∈ st.tree := by
    rcases hAX.cases_tail with rfl | ⟨_, -, -, hXt, -⟩
    · exact hA
    · exact hXt
  obtain ⟨hh, hTh⟩ := hP X hAX .refl
  refine ⟨hh, hTh, hfail X hXt .refl hTh _ fun v hv => ?_⟩
  obtain ⟨W', hW't, hW', a, ha, hav, haT⟩ := (hU X (hg X hXt)).2 v hv
  exact hav ▸ hN W' hW't hW' a ha (haT.trans hTh)

end Consensus.Goldilocks.Store

/-! ## Quorum-free entries with faults charged at consumption

Retain only through the receiving cut. Every namer of that retained run is faulty there or a
genuine early-signing namer. -/

namespace Consensus.Goldilocks.Store.Growing

variable (P : Params) (ACP : Type)

/-- G1.10, with the namers charged at the acceptance. -/
theorem quorum_free_entries : QuorumFreeEntries P ACP := by
  classical
  intro acp₀ H U tr 𝓔 T₀ T y hr hT₀ hT hquiet i X hy hX ht E hE hK h
  have hs := Trace.upTo_state tr y (i := i + 1) fun l hl => hr.time_mono (Nat.lt_succ_iff.1 hl)
  have hnamers : ∀ {v}, v ∈ Store.namers P ACP (H (tr.time i)) (tr.upTo (tr.time i)) T₀ E →
      v ∈ namers P ACP H tr T₀ (tr.time i) E := Or.imp_right
    fun ⟨j, a, ⟨src, hc⟩, hj, ha⟩ => ⟨j, a, ⟨src, ((Trace.upTo_callAt tr).mp hc).2⟩, hj, ha⟩
  have hq := Store.quorum_free_entries P ACP acp₀ (H (tr.time i)) U
    (tr.upTo (tr.time i)) 𝓔 T₀ T y (hr.upTo (hr.time_nonneg i)) hT₀ hT hy
    (fun v hv j a ha hjT₀ hjT E hE => by
      obtain ⟨src, hc⟩ := ha
      obtain ⟨hji, hc⟩ := (Trace.upTo_callAt tr).mp hc
      exact hquiet v j a (hr.antitone hji hv) ⟨src, hc⟩ hjT₀ hjT E hE)
    i X ((Trace.upTo_callAt tr).mpr ⟨le_rfl, hX⟩) ht E hE
  simp only [FGTrace.store, hs] at hq
  exact hq (fun Y hY hYX hYT B hQ => hK Y hY hYX hYT B (P.fg.quorum.mono
    (Finset.monotone_filter_right _ fun _ _ => hnamers) hQ)) h

end Consensus.Goldilocks.Store.Growing

end
