module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Duties
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Steps
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition

public section

/-! # The height of a proposal on a viable parent

A block on a viable parent lies at height at least `h_max - 1`. If it carries the attestations
that the store has for it, it also lies above the justified height. -/

/-! ## The height of a proposal on a viable parent

A block on a viable parent lies at height at least `h_max - 1` (`hmax_pred_le_of_isViable`). If it
carries every attestation of the store's `proposal_attestations`, it also lies above the justified
height (`hj_lt_of_isViable`). The hard case is a parent at the justified height, above `J`: there
the proposal counts the quorum that justified `J` and, if the previous height is justified, the
quorum that finalized its justification (`proposal_crosses`). Both quorums lie on the chain of a
held block. -/

namespace Consensus.ProtocolBlocks

open Goldilocks Goldilocks.FG Goldilocks.Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- Every attestation carried by a held block is in the pool. -/
theorem payload_mem_atts (hr : st.Reachable acp₀) :
    ∀ B ∈ st.tree, ∀ a ∈ B.fgPayload, a ∈ st.atts := by
  induction hr with
  | refl =>
    intro B hB a ha
    have hB : (if B.root = P.genesisRoot then some (P.genesisBlock acp₀) else none) =
        some B := hB
    split_ifs at hB
    cases hB
    cases ha
  | tail _ hs ih =>
    rcases hs with ⟨B', hB'⟩ | ⟨b, rfl⟩
    · obtain ⟨-, -, -, -, -, -, hb, -⟩ := Goldilocks.Store.onBlock_fields hB'
      obtain ⟨pr, σ', -, -, -, -, -, rfl⟩ := Goldilocks.Store.onBlock_eq_some hB'
      intro B hB a ha
      replace hB := (congrFun hb B.root).symm.trans hB
      apply mem_addAtts
      rw [(Goldilocks.Store.updateFinality_spec _ σ').2.2.1]
      by_cases hroot : B.root = B'.root
      · rw [hroot, Function.update_self] at hB
        cases hB
        exact Or.inr ha
      · rw [Function.update_of_ne hroot] at hB
        exact Or.inl (ih B hB a ha)
    · intro B hB a ha
      replace hB := (congrFun (onAttestation_fields _ b).1 B.root).symm.trans hB
      exact mem_onAttestation (Or.inl (ih B hB a ha))

variable (hr : st.Reachable acp₀)

include hr

/-- **The proposal on a height-`h_j` block above `J` crosses.** In a reachable store,
a block `B` on a held `W` with `σ[W].h = h_j` and `J ⪯ W` that carries every row of the store's
`proposal_attestations` for `W` enters a height above `h_j`: it counts `J`'s justification
quorum and, at an entry whose previous height is justified, the predecessor's finality
quorum, both on the chain of a held justification of `J`. Both were counted on held blocks at `J`'s
entry; `hsame` moves them to `W`. -/
theorem proposal_crosses {W : NodeBlock P ACP} (hW : W ∈ st.tree)
    (hh : (st.σ W.root).h = st.hj) (hJW : st.Anc st.J W)
    (hsame : st.SameEntryAs W) {B : FGBlock P.n}
    (hB : ∀ a ∈ st.proposalAttestations W, a ∈ B.atts) {σ' : ChainState P.n}
    (hσ : P.fg.stateTransition (st.σ W.root) B = some σ') : st.hj < σ'.h := by
  classical
  have hcoh := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1
  have hroot : ∀ {X Y : NodeBlock P ACP}, X ∈ st.tree → Y ∈ st.tree → X.root = Y.root →
      X = Y := fun hX hY he => hcoh.1 hX hY he
  have hjh := hj_lt_h hr hW
  obtain ⟨-, hJm, -, ⟨X, hX, hXJ, hXj⟩, -⟩ := cache_invariants _ _ _ _ hr
  have hJ : (st.σ st.J.root).h = st.hj ∧ (st.σ st.J.root).Th = st.J.root := by
    rcases J_self_entry hr with ⟨-, h0⟩ | h
    · omega
    · exact h
  have hWT : (st.σ W.root).Th = st.J.root :=
    (Goldilocks.Healing.Th_eq_of_anc hr hJW (by omega)).trans hJ.2
  have hpool := payload_mem_atts hr
  have hrowsW := hr.rows_at hW
  have hcW := (held_certified hr hW).1
  obtain ⟨bf, bt, brow⟩ := Store.foldl_bits { st.σ W.root with s := B.slot } B.atts
  -- every pool attestation on `W`'s entry is counted by `B`
  have hcount : ∀ a, a ∈ st.atts → a.h = st.hj → a.T = st.J.root →
      (a.timeout = false →
        a.val ∈ (B.atts.foldl ChainState.processAtt { st.σ W.root with s := B.slot }).target) ∧
      ∀ pr, a.fin = some pr → pr ∈ (st.σ W.root).pending →
        a.val ∈ (B.atts.foldl ChainState.processAtt { st.σ W.root with s := B.slot }).fin pr.1 := by
    intro a ha hah haT
    by_cases hon : st.OnChain W a
    · obtain ⟨Z, -, hZW, haZ⟩ := hon
      obtain ⟨-, hc⟩ := hrowsW Z hZW a haZ
      rcases hc with hlt | ⟨-, -, ht, hf⟩
      · omega
      · exact ⟨fun h' => bt (ht h'), fun pr hpr hm => bf _ (hf pr hpr hm)⟩
    · have haB : a ∈ B.atts := by
        refine hB a ?_
        unfold Store.proposalAttestations
        refine List.mem_filter.2 ⟨ha, ?_⟩
        simp only [decide_eq_true_eq]
        exact ⟨Or.inl ⟨by omega, haT.trans hWT.symm⟩, hon⟩
      exact brow a haB (by simp only; omega) (by simp only; rw [hWT]; exact haT)
  -- the target quorum of `J`'s justification
  obtain ⟨d, D, Qt, hd, ⟨σA, -, hσA, -, hQt, hAh, hAT, -⟩, hvt⟩ :=
    (held_certified hr hX).2.justified (by omega)
  obtain ⟨A, hA, -, -, -, -, -, rfl⟩ := held_prefix hr hX hd
  obtain rfl := Option.some.inj ((held_certified hr hA).1.symm.trans hσA)
  have htq : P.fg.quorum.On ((st.σ W.root).chain ++ [B])
      (B.atts.foldl ChainState.processAtt { st.σ W.root with s := B.slot }).target := by
    refine P.fg.quorum.on_mono (fun v hv => ?_)
      (sameEntryAs_iff.1 hsame A hA (by omega) (by rw [hAT, hXJ, hWT]) _ _ _ hQt)
    obtain ⟨a, ha, rfl, hah, haT, hto⟩ := hvt v hv
    obtain ⟨Z, hZ, -, haZ⟩ := held_chainAtts hr hX
      ((hd.sublist.flatMap _).subset ha)
    exact (hcount a (hpool Z hZ a haZ) (hah.trans hXj) (haT.trans hXJ)).1 hto
  -- the finality quorum of the predecessor
  have hfq : (st.σ W.root).previousHeightJustified →
      ((st.σ W.root).hj, (st.σ W.root).J) ∈ (st.σ W.root).pending →
      P.fg.quorum.On ((st.σ W.root).chain ++ [B]) ((B.atts.foldl ChainState.processAtt
        { st.σ W.root with s := B.slot }).fin (st.σ W.root).hj) := by
    intro hb hpend
    obtain ⟨hb0, hb1⟩ := hb
    have hXh := hj_lt_h hr hX
    obtain ⟨Y, hY, hYX, hYh, hYT⟩ :=
      Goldilocks.Store.entry_at_height _ _ hr hX (h := st.hj + 1) (by omega) (by omega)
    -- `J ⪯ Yp`, the parent of `Y`, and `Yp` is at `J`'s height
    obtain ⟨E, hE, hEr, hEX, -⟩ := Goldilocks.Store.J_entry_hj _ _ hr hX
    obtain rfl : E = st.J := hroot hE hJm (hEr.trans hXJ)
    have hJY : st.Anc st.J Y := (Anc.total hcoh hEX hYX).resolve_right fun h => by
      have := Goldilocks.Healing.h_le_of_store_anc hr h
      omega
    obtain ⟨Yp, hJYp, hYp, -, hpr⟩ := (Relation.ReflTransGen.cases_tail hJY).resolve_left (by
      rintro rfl
      omega)
    obtain ⟨-, -, -, hstY⟩ := hr.step_σ hY hpr
    have hYph : (st.σ Yp.root).h = st.hj := by
      rcases (Store.step_fields hstY).1 with ⟨h1, h2⟩ | ⟨h', -⟩
      · exfalso
        obtain ⟨⟨E', hE', hE'r, hE'Yp, -⟩, -⟩ :=
          Goldilocks.Store.entry_state_of_source _ _ _ _ hr Yp hYp
        obtain rfl : E' = Y := hroot hE' hY (hE'r.trans (h2.symm.trans hYT))
        have := (hE'Yp.slot_le hcoh).1
        have := hcoh.2 Yp hYp E' hY hpr
        omega
      · omega
    have hYpT : (st.σ Yp.root).Th = st.J.root :=
      (Goldilocks.Healing.Th_eq_of_anc hr hJYp (by omega)).trans hJ.2
    obtain ⟨hYpJ, hYpj⟩ := J_hj_eq_of_anc hr hJYp (by omega)
    obtain ⟨hWJ, hWj⟩ := J_hj_eq_of_anc hr hJW (by omega)
    have hYj : (st.σ Y.root).hj = (st.σ Yp.root).h := by
      rcases J_hj_of_anc hr hYX with ⟨-, h1⟩ | h'
      · omega
      · omega
    have hbYp : (st.σ Yp.root).previousHeightJustified := ⟨by omega, by omega⟩
    obtain ⟨cYp, -, -, -, hcYp⟩ := Goldilocks.Store.chain_state_of_chain _ _ _ _ hr Yp hYp
    obtain ⟨hYF, hYhF⟩ := P.fg.previousHeightJustified_justify_finalizes_block hcYp hstY hbYp hYj
    obtain ⟨d, D, Qf, hd, ⟨σA, -, hσA, -, hQf, hAp, -⟩, hvf⟩ :=
      (held_certified hr hY).2.final (by omega)
    -- the finality quorum was counted on a held block at `J`'s entry
    obtain ⟨A, hA, hAYp, hAd⟩ : ∃ A ∈ st.tree, st.Anc A Yp ∧ (st.σ A.root).chain = d := by
      rcases List.prefix_concat_iff.1 (held_chain_step hr hYp hY hpr ▸ hd)
        with h | h
      · exact ⟨Yp, hYp, .refl, (List.append_inj' h rfl).1.symm⟩
      · obtain ⟨A, hA, C, hC, hCA, -, hCY, h⟩ := held_prefix hr hYp h
        exact ⟨A, hA, .head ⟨hA, hC, hCA⟩ hCY, h⟩
    subst hAd
    obtain rfl := Option.some.inj ((held_certified hr hA).1.symm.trans hσA)
    have hAlt := (chain_invariants P.fg _ _ hσA).2.2.2.2.2.2.2.1 _ hAp
    have hAle := Goldilocks.Healing.h_le_of_store_anc hr hAYp
    have hAj := hj_lt_h hr hA
    have hAT := Goldilocks.Healing.Th_eq_of_anc hr hAYp (by dsimp only at hAlt; omega)
    refine P.fg.quorum.on_mono (fun v hv => ?_)
      (sameEntryAs_iff.1 hsame A hA (by dsimp only at hAlt; omega) (by rw [← hAT, hYpT, hWT])
        _ _ _ hQf)
    obtain ⟨a, ha, rfl, hfa⟩ := hvf v hv
    rw [hYhF, hYF, hYpj, hYpJ, ← hWj, ← hWJ] at hfa
    obtain ⟨Z, hZ, hZY, haZ⟩ := held_chainAtts hr hY
      ((hd.sublist.flatMap _).subset ha)
    have hrow : a.WellFormed ∧ (a.h < (st.σ Yp.root).h ∨
        (a.h = (st.σ Yp.root).h ∧ a.T = (st.σ Yp.root).Th)) := by
      rcases anc_parent hYp hpr hZY with rfl | h'
      · have hv := (P.fg.stateTransition_eq_some.1 hstY).1.2 a haZ
        rcases hv.2 with hentry | ⟨_, -, -, -, hlt⟩
        · exact ⟨hv.1, Or.inr hentry⟩
        · exact ⟨hv.1, Or.inl hlt⟩
      · obtain ⟨hwf, hc⟩ := hr.rows_at hYp Z h' a haZ
        exact ⟨hwf, hc.imp_right fun h => ⟨h.1, h.2.1⟩⟩
    obtain ⟨⟨-, hwf⟩, hc⟩ := hrow
    have hlt : (st.σ W.root).hj < a.h := hwf ((st.σ W.root).hj, (st.σ W.root).J) (by simp [hfa])
    rcases hc with hc | ⟨hah, haT⟩
    · omega
    · exact (hcount a (hpool Z hZ a haZ) (by omega) (haT.trans hYpT)).2 _ hfa hpend
  obtain ⟨h1, -, -⟩ := FGParams.justify_of_target_chain P.fg hcW hσ htq hfq
  have hc' : P.fg.chainState ((st.σ W.root).chain ++ [B]) = some σ' := by
    have e := FGParams.chainState_append P.fg (st.σ W.root).chain B
    rw [hcW] at e
    exact e.trans hσ
  have := (chain_invariants P.fg _ _ hc').2.2.1
  omega

omit hr in
/-- An accepted block's state is the transition of its parent's state. -/
theorem onBlock_σ {st' : Store P ACP} {B : NodeBlock P ACP} (h : st.onBlock B = some st') :
    ∃ pr, B.parent = some pr ∧ P.fg.stateTransition (st.σ pr) B.fgView = some (st'.σ B.root) := by
  obtain ⟨pr, σ', -, -, hp, ht, -, hσ, -⟩ := Goldilocks.Store.onBlock_fields h
  refine ⟨pr, hp, ?_⟩
  simpa only [hσ, Function.update_self] using ht

omit hr in
/-- **The proposal floor at one store.** A block on a viable `D` lies at height at least
`hmax - 1`. -/
theorem hmax_pred_le_of_isViable {D : NodeBlock P ACP} (hv : st.IsViable D)
    {B : FGBlock P.n} {σ' : ChainState P.n}
    (hσ : P.fg.stateTransition (st.σ D.root) B = some σ') : st.hmax - 1 ≤ σ'.h := by
  have hmono : (st.σ D.root).h ≤ σ'.h := by
    rcases (Store.step_fields hσ).1 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  rcases (Store.isViable_iff st D).1 hv with h | ⟨h, -⟩ <;> omega

/-- A proposal on a viable parent crosses the store's justified height. -/
theorem hj_lt_of_isViable {D : NodeBlock P ACP} (hD : D ∈ st.tree) (hv : st.IsViable D)
    (hsame : st.SameEntryAs D) {B : FGBlock P.n}
    (hB : ∀ a ∈ st.proposalAttestations D, a ∈ B.atts) {σ' : ChainState P.n}
    (hσ : P.fg.stateTransition (st.σ D.root) B = some σ') : st.hj < σ'.h := by
  have hj := hj_lt_hmax_of_reachable hr
  have hmono : (st.σ D.root).h ≤ σ'.h := by
    rcases (Store.step_fields hσ).1 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  rcases (Store.isViable_iff st D).1 hv with h | ⟨h, hgap | hJD⟩
  · omega
  · omega
  · by_cases hlt : st.hj < (st.σ D.root).h
    · omega
    · exact proposal_crosses hr hD (by omega) hJD hsame hB hσ

end Consensus.ProtocolBlocks

end
