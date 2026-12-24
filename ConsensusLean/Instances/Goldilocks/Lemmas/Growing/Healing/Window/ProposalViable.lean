module
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.CutBase
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AgreeSetting
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ConsumeBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.WitnessFamily
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.FinPair
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.EarlyWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FullFrameWitness
public import ConsensusLean.Instances.Goldilocks.Spec.Run.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Model
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingEdges
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameKey
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.PreAdvance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.CallLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AnchorPrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FreshLock
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AcquireClient
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live

public section

/-! # Proposal heights and viability under P-U

## Store-level proposal height bounds

The store-level bounds here support proposal viability over the fixed-maximum P-U window.

The only P-U-new walk head is a block `W` of height `h_j = h_max - 1` above `J` when
`h_max = h_j + 1`. An honest
proposal on it includes, from the proposer's pool, every attestation of `J`'s justification
quorum that is not already on `W`'s chain (`proposal_attestations`), and at an entry whose
previous height is justified every attestation of the finality quorum of the predecessor: both
quorums lie on the chain of a held justification of `J` (`proposal_crosses`). So the proposal
justifies `J`'s height and enters height `h_j + 1 = h_max`. The paper
candidates assumed the proposal carries fewer than `q` attestations; the inclusion rule and the
held justification exclude that.
-/

namespace Consensus.Goldilocks.Shadow.PU.Witness

open FG

section Store

open Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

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

/-- Along ancestry the justification is kept, or it is at least the ancestor's height. -/
private theorem hj_anc {A W : NodeBlock P ACP} (h : st.Anc A W) :
    ((st.σ W.root).hj = (st.σ A.root).hj ∧ (st.σ W.root).J = (st.σ A.root).J) ∨
      (st.σ A.root).h ≤ (st.σ W.root).hj := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | @tail W' W hAW' hp ih =>
    obtain ⟨h1, h2, hpar⟩ := hp
    obtain ⟨-, -, -, hst⟩ := Store.Reachable.step_σ hr h2 hpar
    have hle := Healing.h_le_of_store_anc hr hAW'
    have hjh := ProtocolBlocks.hj_lt_h hr h1
    rcases (Store.step_fields hst).2 with ⟨e2, e1⟩ | ⟨-, e1⟩
    · rcases ih with ⟨f1, f2⟩ | f
      · exact Or.inl ⟨e1.trans f1, e2.trans f2⟩
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)

/-- **The proposal on a height-`h_j` block above `J` crosses.** In a shadow-reachable store,
a block `B` on a held `W` with `σ[W].h = h_j` and `J ⪯ W` that carries the store's
`proposal_attestations` for `W` enters a height above `h_j`: it counts `J`'s justification
quorum and, at an entry whose previous height is justified, the predecessor's finality
quorum, both on the chain of a held justification of `J`. Both were counted on held blocks at `J`'s
entry; `hsame` moves them to `W`. -/
theorem proposal_crosses {W : NodeBlock P ACP} (hW : W ∈ st.tree)
    (hh : (st.σ W.root).h = st.hj) (hJW : st.Anc st.J W)
    (hsame : st.SameEntryAs W) {B : FGBlock P.n}
    (hB : B.atts = st.proposalAttestations W) {σ' : ChainState P.n}
    (hσ : P.fg.stateTransition (st.σ W.root) B = some σ') : st.hj < σ'.h := by
  classical
  have hcoh := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1
  have hroot : ∀ {X Y : NodeBlock P ACP}, X ∈ st.tree → Y ∈ st.tree → X.root = Y.root →
      X = Y := fun hX hY he => hcoh.1 hX hY he
  have hjh := ProtocolBlocks.hj_lt_h hr hW
  obtain ⟨-, hJm, -, ⟨X, hX, hXJ, hXj⟩, -⟩ := cache_invariants _ _ _ _ hr
  have hJ : (st.σ st.J.root).h = st.hj ∧ (st.σ st.J.root).Th = st.J.root := by
    rcases ProtocolBlocks.J_self_entry hr with ⟨-, h0⟩ | h
    · omega
    · exact h
  have hWT : (st.σ W.root).Th = st.J.root :=
    (Healing.Th_eq_of_anc hr hJW (by omega)).trans hJ.2
  have hpool := payload_mem_atts hr
  have hrowsW := hr.rows_at hW
  have hcW := (ProtocolBlocks.held_certified hr hW).1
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
        rw [hB]
        unfold Store.proposalAttestations
        refine List.mem_filter.2 ⟨ha, ?_⟩
        simp only [decide_eq_true_eq]
        exact ⟨Or.inl ⟨by omega, haT.trans hWT.symm⟩, hon⟩
      exact brow a haB (by simp only; omega) (by simp only; rw [hWT]; exact haT)
  -- the target quorum of `J`'s justification
  obtain ⟨d, D, Qt, hd, ⟨σA, -, hσA, -, hQt, hAh, hAT, -⟩, hvt⟩ :=
    (ProtocolBlocks.held_certified hr hX).2.justified (by omega)
  obtain ⟨A, hA, -, -, -, -, -, rfl⟩ := ProtocolBlocks.held_prefix hr hX hd
  obtain rfl := Option.some.inj ((ProtocolBlocks.held_certified hr hA).1.symm.trans hσA)
  have htq : P.fg.quorum.On (st.σ W.root).chain
      (B.atts.foldl ChainState.processAtt { st.σ W.root with s := B.slot }).target := by
    refine P.fg.quorum.on_mono (fun v hv => ?_)
      (sameEntryAs_iff.1 hsame A hA (by omega) (by rw [hAT, hXJ, hWT]) _ hQt)
    obtain ⟨a, ha, rfl, hah, haT, hto⟩ := hvt v hv
    obtain ⟨Z, hZ, -, haZ⟩ := ProtocolBlocks.held_chainAtts hr hX
      ((hd.sublist.flatMap _).subset ha)
    exact (hcount a (hpool Z hZ a haZ) (hah.trans hXj) (haT.trans hXJ)).1 hto
  -- the finality quorum of the predecessor
  have hfq : (st.σ W.root).previousHeightJustified →
      ((st.σ W.root).hj, (st.σ W.root).J) ∈ (st.σ W.root).pending →
      P.fg.quorum.On (st.σ W.root).chain ((B.atts.foldl ChainState.processAtt
        { st.σ W.root with s := B.slot }).fin (st.σ W.root).hj) := by
    intro hb hpend
    obtain ⟨hb0, hb1⟩ := hb
    have hXh := ProtocolBlocks.hj_lt_h hr hX
    obtain ⟨Y, hY, hYX, hYh, hYT⟩ :=
      Goldilocks.Store.entry_at_height _ _ hr hX (h := st.hj + 1) (by omega) (by omega)
    -- `J ⪯ Yp`, the parent of `Y`, and `Yp` is at `J`'s height
    obtain ⟨E, hE, hEr, hEX, -⟩ := Goldilocks.Store.J_entry_hj _ _ hr hX
    obtain rfl : E = st.J := hroot hE hJm (hEr.trans hXJ)
    have hJY : st.Anc st.J Y := (Anc.total hcoh hEX hYX).resolve_right fun h => by
      have := Healing.h_le_of_store_anc hr h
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
      (Healing.Th_eq_of_anc hr hJYp (by omega)).trans hJ.2
    obtain ⟨hYpJ, hYpj⟩ := ProtocolBlocks.J_hj_eq_of_anc hr hJYp (by omega)
    obtain ⟨hWJ, hWj⟩ := ProtocolBlocks.J_hj_eq_of_anc hr hJW (by omega)
    have hYj : (st.σ Y.root).hj = (st.σ Yp.root).h := by
      rcases hj_anc hr hYX with ⟨h1, -⟩ | h'
      · omega
      · omega
    have hbYp : (st.σ Yp.root).previousHeightJustified := ⟨by omega, by omega⟩
    obtain ⟨cYp, -, -, -, hcYp⟩ := Goldilocks.Store.chain_state_of_chain _ _ _ _ hr Yp hYp
    obtain ⟨hYF, hYhF⟩ := P.fg.previousHeightJustified_justify_finalizes_block hcYp hstY hbYp hYj
    obtain ⟨d, D, Qf, hd, ⟨σA, -, hσA, -, hQf, hAp, -⟩, hvf⟩ :=
      (ProtocolBlocks.held_certified hr hY).2.final (by omega)
    -- the finality quorum was counted on a held block at `J`'s entry
    obtain ⟨A, hA, hAYp, hAd⟩ : ∃ A ∈ st.tree, st.Anc A Yp ∧ (st.σ A.root).chain = d := by
      rcases List.prefix_concat_iff.1 (ProtocolBlocks.held_chain_step hr hYp hY hpr ▸ hd)
        with h | h
      · exact ⟨Yp, hYp, .refl, (List.append_inj' h rfl).1.symm⟩
      · obtain ⟨A, hA, C, hC, hCA, -, hCY, h⟩ := ProtocolBlocks.held_prefix hr hYp h
        exact ⟨A, hA, .head ⟨hA, hC, hCA⟩ hCY, h⟩
    subst hAd
    obtain rfl := Option.some.inj ((ProtocolBlocks.held_certified hr hA).1.symm.trans hσA)
    have hAlt := (chain_invariants P.fg _ _ hσA).2.2.2.2.2.2.2.1 _ hAp
    have hAle := Healing.h_le_of_store_anc hr hAYp
    have hAj := ProtocolBlocks.hj_lt_h hr hA
    have hAT := Healing.Th_eq_of_anc hr hAYp (by dsimp only at hAlt; omega)
    refine P.fg.quorum.on_mono (fun v hv => ?_)
      (sameEntryAs_iff.1 hsame A hA (by dsimp only at hAlt; omega) (by rw [← hAT, hYpT, hWT]) _ hQf)
    obtain ⟨a, ha, rfl, hfa⟩ := hvf v hv
    rw [hYhF, hYF, hYpj, hYpJ, ← hWj, ← hWJ] at hfa
    obtain ⟨Z, hZ, hZY, haZ⟩ := ProtocolBlocks.held_chainAtts hr hY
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
/-- **The proposal floor at one store.** A block on a held P-U viable `D` lies at height at least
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
    (hB : B.atts = st.proposalAttestations D) {σ' : ChainState P.n}
    (hσ : P.fg.stateTransition (st.σ D.root) B = some σ') : st.hj < σ'.h := by
  have hj := ProtocolBlocks.hj_lt_hmax_of_reachable hr
  have hmono : (st.σ D.root).h ≤ σ'.h := by
    rcases (Store.step_fields hσ).1 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  rcases (Store.isViable_iff st D).1 hv with h | ⟨h, hgap | hJD⟩
  · omega
  · omega
  · by_cases hlt : st.hj < (st.σ D.root).h
    · omega
    · exact proposal_crosses hr hD (by omega) hJD hsame hB hσ

end Store

end Consensus.Goldilocks.Shadow.PU.Witness

/-! ## Proposal viability over the P-U frame window -/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {hold : Time}

/-- The viable proposal parent transfers its primed-window witness to its child. -/
theorem proposal_window_witness
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {lo hi : Time} {M u : Nat} {isTop : Prop}
    {J B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hwin : Generic.FrameWindow tr H lo hi M isTop J)
    {z : Fin sp.n} {kB : Nat} (hz : z ∈ H (sp.ts u)) (hdes : z = proposer u)
    (hB : tr.ProposesAt z kB B) (hBs : B.slot = u)
    (hlo : lo ≤ sp.ts u) (hhi : sp.ts u ≤ hi)
    {b : Time} (hf : CertsAgree tr H b) (hub : sp.ts u ≤ b) :
    M - 1 ≤ ((tr.state z (kB + 1)).fg.σ B.root).h ∧
      (isTop → ((tr.state z (kB + 1)).fg.σ B.root).h = M - 1 →
        Anc (tr.HonestBlocksAt H) J B) := by
  have htime : tr.time kB = sp.ts u := by
    simpa only [sp.slotTime_eq, hBs, ACParams.ts] using hB.2.2
  have hzk : z ∈ H (tr.time kB) := htime ▸ hz
  have ht := hrun.time_nonneg kB
  obtain ⟨_, ip, ell, d, pay, hc, hcall, hd, hti, hpar, _⟩ :=
    Healing.honestProposalRun_of_proposesAt (hrun.upTo ht) (hnc.upTo _) hzk hdes
      ⟨(RunTrace.upTo_ownBlockAt _).mpr ⟨le_rfl, hB.1⟩, hB.2⟩ hBs
  rw [← hdes] at hc hd
  rw [RunTrace.upTo_projAC] at hc hd
  have hip : tr.time ip = sp.ts u := hti
  replace hd : (AC.acProposal sp (tr.projAC.state z ip) ell.frame (tr.time ip)).2 =
      some (d, pay) := by
    rwa [Trace.upTo_state tr.projAC z fun q hq =>
      (hrun.time_mono hq.le).trans (hip.trans htime.symm).le] at hd
  replace hc := ((Trace.upTo_callAt tr.projAC).mp hc).2
  have hzi : z ∈ H (tr.time ip) := hip ▸ hz
  have hle : ∀ q < ip, tr.time q ≤ tr.time ip := fun _ hq => hrun.time_mono hq.le
  have hle' : ∀ q < kB + 1, tr.time q ≤ tr.time kB := fun q hq => hrun.time_mono (by omega)
  -- the parent carries the window's witness clause in the store of the proposal call
  have hv := Healing.Growing.proposal_parent_viable_full_frame_at hrun hnc hzi hf (hip ▸ hub) hc
    hcall (hip.trans (by rw [sp.slotTime_eq]; rfl)) hd
  obtain ⟨hD, hDJ⟩ := early_witness_viable hrun hwin hzi (hip ▸ hlo) (hip ▸ hhi) hc hv
  rw [Compose.Growing.frame_of_projAC_at hrun hzi hc, Node.frame_eq,
    Store.toFrame_viableHeads] at hv
  -- the child is above it in the store after the proposal's own block call
  have hBm := (Consensus.Goldilocks.Growing.LocalRun.accept_of_proposesAt hrun.toLocalRun hnc
    hrun.genesis_root_ok (fun y => Compose.requirements_from sp (hrun.vstart y)) hzk hB).2.1
  have hDB : Anc (tr.HonestBlocksAt H) d.head B :=
    .single ⟨⟨z, ip, _, hrun.time_nonneg ip, hle, hzi, hv.1⟩, ⟨z, kB + 1, _, ht, hle', hzk, hBm⟩,
      hpar⟩
  have hh := Healing.h_le_of_store_anc (fg_reachable_at hrun ht hle' hzk)
    (store_anc_of_honest_anc_at hrun hnc ht hle' hzk hDB hBm)
  rw [← σ_eq_honest_at hrun hnc (hrun.time_nonneg ip) hle hzi ht hle' hzk hv.1
    (mem_of_honest_anc_at hrun hnc ht hle' hzk hDB hBm)] at hh
  exact ⟨hD.trans hh, fun htop heq => (hDJ htop (by omega)).trans hDB⟩

/-- Relay or early membership preserves the primed proposal witness at an honest call. -/
theorem proposal_viable_at_call_with_early_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {g ΔF b hi : Time} {u M : Nat} {isTop : Prop}
    {J P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts u) hi M isTop J)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hf : CertsAgree tr H b)
    (hnr : NoRestartAfter tr H (gbar g)) (hgu : gbar g ≤ sp.ts u)
    (hphi : sp.ts u + sp.Δ ≤ hi) (hib : hi ≤ b)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts u + sp.Δ)) (hdes : z = proposer u)
    {kP : Nat} (hP : tr.ProposesAt z kP P) (hPs : P.slot = u)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hlo : sp.ts u ≤ tr.time i) (hhi : tr.time i ≤ hi)
    (hearly : tr.time i < sp.ts u + sp.Δ → P ∈ ell.frame.tree) :
    P ∈ ell.frame.tree ∧ ell.frame.Anc ell.frame.F P ∧ P ∈ ell.frame.viableHeads := by
  have hΔ := sp.toParams.hΔ
  have htime : tr.time kP = sp.ts u := by
    simpa only [sp.slotTime_eq, hPs, ACParams.ts] using hP.2.2
  have hzu : z ∈ H (sp.ts u) := hrun.antitone (by linarith) hz
  have hzk : z ∈ H (tr.time kP) := htime ▸ hzu
  -- the proposer accepts `P` at the AC call after the proposal, with the window's witness clause
  obtain ⟨hacc, hPm, -⟩ := Consensus.Goldilocks.Growing.LocalRun.accept_of_proposesAt
    hrun.toLocalRun hnc hrun.genesis_root_ok
    (fun y => Compose.requirements_from sp (hrun.vstart y)) hzk hP
  obtain ⟨ella, hca, hblock, hta⟩ :=
    Consensus.Goldilocks.Growing.LocalRun.accept_next hrun.toLocalRun hzk hacc
  rw [htime] at hta
  have hza : z ∈ H (tr.time (kP + 1)) := hta ▸ hzu
  have hw := proposal_window_witness hrun hnc hframe hzu hdes hP hPs le_rfl (by linarith) hf
    (by linarith)
  have hFP := hframe.finalized_below_descendant_at hrun hnc hy hza hza hf (hhi.trans hib)
    (by linarith) hlo hhi hPm hw hPm .refl
  have hfi := Compose.Growing.frame_of_projAC_at hrun hy hc
  have hFP' : Anc (tr.HonestBlocksAt H) ell.frame.F P := by rwa [hfi]
  have hPy : P ∈ ell.frame.tree := by
    by_cases ht : tr.time i < sp.ts u + sp.Δ
    · exact hearly ht
    obtain ⟨q, hqi, haq, _⟩ := accepted_relay_before_at hrun hsvc hnr hza
      ⟨ella, Compose.projAC_callAt.2 hca, hblock⟩ (hgu.trans hta.ge) hy hc
      (hta ▸ not_lt.mp ht) hFP'
    exact Compose.Growing.mem_tree_of_acceptAt_at hrun hnc hy haq hqi hc hFP'
  have hPyi : P ∈ (tr.state y i).fg.tree := (hfi ▸ hPy).1
  have hv := (windowWitness_of_frameWindow hrun hnc hframe hf hib hza hPm hw).held y i hy hlo hhi
    hPyi
  have hstore := store_anc_of_honest_anc_at hrun hnc (hrun.time_nonneg i)
    (fun q hq => hrun.time_mono hq.le) hy hFP hPyi
  refine ⟨hPy, ?_⟩
  rw [hfi]
  exact ⟨Anc.restrict .refl hstore, hPyi, hstore, hv.2⟩

/-- Late calls obtain proposal membership from relay. -/
theorem proposal_viable_at_call_primed_at'
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {g ΔF b hi : Time} {u M : Nat} {isTop : Prop}
    {J P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts u) hi M isTop J)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hf : CertsAgree tr H b)
    (hnr : NoRestartAfter tr H (gbar g)) (hgu : gbar g ≤ sp.ts u)
    (hphi : sp.ts u + sp.Δ ≤ hi) (hib : hi ≤ b)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts u + sp.Δ)) (hdes : z = proposer u)
    {kP : Nat} (hP : tr.ProposesAt z kP P) (hPs : P.slot = u)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hlo : sp.ts u + sp.Δ ≤ tr.time i) (hhi : tr.time i ≤ hi) :
    P ∈ ell.frame.tree ∧ ell.frame.Anc ell.frame.F P ∧ P ∈ ell.frame.viableHeads := by
  exact proposal_viable_at_call_with_early_at hframe hrun hnc hsvc hf hnr hgu hphi hib
    hz hdes hP hPs hy hc (by linarith [sp.toParams.hΔ]) hhi
    (fun h => absurd h (not_lt.mpr hlo))

/-- An honest cast retains the proposal in its voter-domain viable tree. -/
theorem proposal_viable_at_cast_primed_at'
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {g ΔF b : Time} {s₀ p M : Nat} {isTop : Prop}
    {J P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) (sp.ts p + sp.Δ) M isTop J)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hf : CertsAgree tr H b)
    (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g ≤ sp.ts s₀) (hsp : s₀ ≤ p) (hp0 : 0 < p)
    (hpb : sp.ts p + sp.Δ ≤ b)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts p + sp.Δ)) (hdes : z = proposer p)
    {kP : Nat} (hP : tr.ProposesAt z kP P) (hPs : P.slot = p)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = p) :
    P ∈ ell.frame.viableHeads ∧
      P ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame p) := by
  have hri := (Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo
    (hrun.time_nonneg i)
  have hci := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  obtain ⟨hpT, hhigh⟩ := Compose.Growing.cast_time_at hrun hnc hy hc
  rw [hes] at hpT hhigh
  have hts : sp.ts s₀ ≤ sp.ts p := (AC.ts_le_iff sp).2 (by exact_mod_cast hsp)
  obtain ⟨hPy, hroot, hv⟩ := proposal_viable_at_call_with_early_at
    (hframe.mono hts le_rfl) hrun hnc hsvc hf hnr (hm.trans hts) le_rfl hpb
    hz hdes hP hPs hy hc.1 hpT hhigh (fun hearly => by
      obtain ⟨Q, hQ, hQs, _⟩ :=
        AC.cast_proposal hri.localRun hy hci (by rw [hes]; exact hearly)
      rw [hes] at hQs
      exact proposal_frame_unique_at hrun hnc hz hdes hP hPs hp0 hy hc.1
        hhigh hQ hQs ▸ hQ)
  have hdom : P ∈ AC.voterBlockTree sp e.readPoint ell.frame p :=
    ⟨hPy, Or.inr ⟨P, hPy, hPs, .refl⟩⟩
  exact ⟨hv, Frame.mem_viableTree_iff.mpr ⟨hdom, hroot, P, hdom, hv, .refl⟩⟩

end Consensus.Goldilocks.Healing.Growing.KernelProof

end
