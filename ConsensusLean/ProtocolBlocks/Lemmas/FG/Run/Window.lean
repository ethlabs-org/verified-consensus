module
public import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Service
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition

public section

/-! # A good window justifies its entry

If an honest proposal finds a quorum of votes for the current entry, its chain justifies that
entry. -/

/-! ## Goldilocks FG store: a good window justifies its entry (theorem A's core)

Under `GW(E, a, k_F)` (`GoodWindow`), the chain of the serving block `B*` justifies the entry `E` at
`B*` or earlier, at a block `X` before which the height is not left; `X` enters the next height as
its own entry, with `(h, T_h)` not finalized yet; and at an entry whose previous height is justified
`X` has finalized `P_E` (`window_justifies`). The attestations of `GW` are on `B*`'s chain (on the
parent's, or pooled and so included by the honest proposal); while `h` is current they stay valid
and their target and finality bits persist; no block before `B*` is old enough to time out (`v* ≤ u
+ D ≤ u + δ_t`), and `B*` tests justification before the timeout. The state of a block is the same
at every honest node that holds it (`σ_eq_of_held`): it is the fold over the block's chain, which
the coherent `U` fixes. -/

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)}
  {tr : FGTrace P ACP}

/-- Processing one attestation preserves the pool and adds that attestation. -/
theorem mem_onAttestation {st : Store P ACP} {a b : FG.Att P.n}
    (h : a ∈ st.atts ∨ a = b) : a ∈ (st.onAttestation b).atts := by
  unfold onAttestation
  split_ifs with hb
  · rcases h with h | rfl
    exacts [h, hb]
  · simpa using h

/-- Processing a batch preserves the pool and adds every attestation in the batch. -/
theorem mem_addAtts {st : Store P ACP} {a : FG.Att P.n} {l : List (FG.Att P.n)}
    (h : a ∈ st.atts ∨ a ∈ l) : a ∈ (st.addAtts l).atts := by
  induction l generalizing st with
  | nil => exact h.resolve_right (by simp)
  | cons b l ih =>
    change a ∈ ((st.onAttestation b).addAtts l).atts
    rcases h with h | h
    · exact ih (Or.inl (mem_onAttestation (Or.inl h)))
    · rcases List.mem_cons.1 h with rfl | h
      · exact ih (Or.inl (mem_onAttestation (Or.inr rfl)))
      · exact ih (Or.inr h)

/-! ## One block at chain level -/

/-- Counting an attestation only adds bits; one on the entry sets its target bit (a target) and
its finality bit (for the pending pair). -/
private theorem processAtt_bits {n : Nat} (σ : FG.ChainState n) (a : FG.Att n) :
    σ.target ⊆ (σ.processAtt a).target ∧
      (a.h = σ.h → a.T = σ.Th → (a.timeout = false → a.val ∈ (σ.processAtt a).target) ∧
        ∀ pr, a.fin = some pr → pr ∈ σ.pending → a.val ∈ (σ.processAtt a).fin) := by
  unfold FG.ChainState.processAtt
  rcases hf : a.fin with _ | pr <;> dsimp only <;> split_ifs <;> simp_all

/-- Counting a list of attestations only adds bits; each one on the entry sets its target bit
(a target) and its finality bit (for the pending pair). -/
theorem foldl_bits {n : Nat} (σ : FG.ChainState n) (atts : List (FG.Att n)) :
    σ.fin ⊆ (atts.foldl FG.ChainState.processAtt σ).fin ∧
      σ.target ⊆ (atts.foldl FG.ChainState.processAtt σ).target ∧
      ∀ a ∈ atts, a.h = σ.h → a.T = σ.Th →
        (a.timeout = false → a.val ∈ (atts.foldl FG.ChainState.processAtt σ).target) ∧
        ∀ pr, a.fin = some pr → pr ∈ σ.pending →
          a.val ∈ (atts.foldl FG.ChainState.processAtt σ).fin := by
  refine ⟨FG.ChainState.fin_subset_foldl_processAtt σ atts, ?_⟩
  induction atts generalizing σ with
  | nil => exact ⟨subset_rfl, by simp⟩
  | cons b l ih =>
    obtain ⟨t1, r1⟩ := processAtt_bits σ b
    obtain ⟨hh, hT, hp⟩ := σ.processAtt_fields b
    obtain ⟨t2, r2⟩ := ih (σ.processAtt b)
    refine ⟨t1.trans t2, fun a ha hah haT => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · obtain ⟨h1, h2⟩ := r1 hah haT
      exact ⟨fun ht => t2 (h1 ht),
        fun pr hpr hm => FG.ChainState.fin_subset_foldl_processAtt _ l (h2 pr hpr hm)⟩
    · obtain ⟨h1, h2⟩ := r2 a ha (hah.trans hh.symm) (haT.trans hT.symm)
      exact ⟨h1, fun pr hpr hm => h2 pr hpr (hp ▸ hm)⟩

/-- An accepted block's attestations are not above its parent's height; the block keeps the height
and entry (its pending pair the parent's or none, its bits those of the counting), or enters the
next height as its own entry. -/
private theorem step_shape {gp : FG.FGParams} {σ σ' : FG.ChainState gp.n} {B : FG.FGBlock gp.n}
    (h : gp.stateTransition σ B = some σ') :
    (∀ a ∈ B.atts, a.WellFormed ∧ (a.h < σ.h ∨ (a.h = σ.h ∧ a.T = σ.Th))) ∧
      ((σ'.h = σ.h ∧ σ'.Th = σ.Th ∧ σ'.ThSlot = σ.ThSlot ∧ (∀ pr ∈ σ'.pending, pr ∈ σ.pending) ∧
        σ'.target = (B.atts.foldl FG.ChainState.processAtt { σ with s := B.slot }).target ∧
        σ'.fin = (B.atts.foldl FG.ChainState.processAtt { σ with s := B.slot }).fin) ∨
      (σ'.h = σ.h + 1 ∧ σ'.Th = B.root ∧ σ'.ThSlot = B.slot)) := by
  obtain ⟨⟨-, hv⟩, he⟩ := gp.stateTransition_eq_some.1 h
  refine ⟨fun a ha => ⟨(hv a ha).1, ?_⟩, ?_⟩
  · rcases (hv a ha).2 with hcur | ⟨pr, -, -, -, hlt⟩
    · exact Or.inr hcur
    · exact Or.inl hlt
  obtain ⟨f, p, t, hf⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [hf] at he ⊢
  subst he
  obtain ⟨F, hF, σ₁, rfl, hfin, hcase⟩ := FG.QuorumStep.heightEvents_cases
    (gp.quorum.On σ.chain) _ _
  rcases hcase with ⟨-, he⟩ | ⟨-, -, he⟩ | ⟨-, -, he⟩ <;> rw [he]
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · refine Or.inl ⟨rfl, rfl, rfl, fun pr hpr => ?_, rfl, rfl⟩
    rw [FG.ChainState.mem_pending] at hpr ⊢
    rcases hfin with ⟨rfl, rfl⟩ | ⟨-, rfl, -⟩
    · exact hpr
    · exact absurd hpr.1 (lt_irrefl _)

/-- One accepted block at the entry `(h₀, Tr)` of slot `u`, with `(h_j, J) = (j, Jr)`: before the
entry is `δ_t` old the state keeps all of this or justifies the entry (finalized `(j, Jr)` at a
height whose previous height is justified); with a target quorum and (at a height whose previous
height is justified, `(j, Jr)` not finalized) a finality quorum, it justifies. -/
theorem step_current {gp : FG.FGParams} {c : List (FG.FGBlock gp.n)}
    {σ σ' : FG.ChainState gp.n} {B : FG.FGBlock gp.n} (hc : gp.chainState c = some σ)
    (hB : gp.stateTransition σ B = some σ') {h₀ Tr u j Jr : Nat}
    (hh : σ.h = h₀) (hT : σ.Th = Tr) (hu : σ.ThSlot = u) (hj : σ.hj = j) (hJ : σ.J = Jr) :
    (B.slot < u + gp.δt →
      (σ'.h = h₀ ∧ σ'.Th = Tr ∧ σ'.ThSlot = u ∧ σ'.hj = j ∧ σ'.J = Jr) ∨
      (σ'.h = h₀ + 1 ∧ σ'.Th = B.root ∧ σ'.hj = h₀ ∧ σ'.J = Tr ∧ σ'.hF < h₀ ∧
        (0 < j ∧ j + 1 = h₀ → σ'.F = Jr ∧ σ'.hF = j))) ∧
    (gp.quorum.On σ.chain
        (B.atts.foldl FG.ChainState.processAtt { σ with s := B.slot }).target →
      (0 < j ∧ j + 1 = h₀ → σ.hF < σ.hj → gp.quorum.On σ.chain
        (B.atts.foldl FG.ChainState.processAtt { σ with s := B.slot }).fin) →
      σ'.h = h₀ + 1 ∧ σ'.Th = B.root ∧ σ'.hj = h₀ ∧ σ'.J = Tr ∧ σ'.hF < h₀ ∧
        (0 < j ∧ j + 1 = h₀ → σ'.F = Jr ∧ σ'.hF = j)) := by
  subst hh hT hu hj hJ
  obtain ⟨-, hFj, hjh, -⟩ := FG.chain_invariants gp c σ hc
  obtain ⟨-, -, hjh', -⟩ := FG.chain_invariants gp (c ++ [B]) σ' (by
    rw [gp.chainState_append, hc]; exact hB)
  have key : σ'.hj = σ.h → σ'.h = σ.h + 1 ∧ σ'.Th = B.root ∧ σ'.hj = σ.h ∧ σ'.J = σ.Th ∧
      σ'.hF < σ.h ∧ (0 < σ.hj ∧ σ.hj + 1 = σ.h → σ'.F = σ.J ∧ σ'.hF = σ.hj) := by
    intro hj
    rcases gp.stateTransition_ThSlot hB with ⟨h, -⟩ | ⟨hh, -, hT⟩
    · omega
    refine ⟨hh, hT, hj, ?_, ?_,
      fun hb => gp.previousHeightJustified_justify_finalizes_block hc hB hb hj⟩
    · rcases gp.step_stay_or_cross hB with ⟨h, -⟩ | ⟨-, h | h⟩
      · omega
      · exact h
      · omega
    · rcases (gp.step_fin hB).1 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  refine ⟨fun hs => ?_, fun htq hfq => key (gp.justify_of_target_chain hc hB htq hfq).1⟩
  rcases gp.step_stay_or_cross hB with ⟨h1, h2, h3, h4, h5⟩ | ⟨hh, -⟩
  · exact Or.inl ⟨h1, h2, h3, h5, h4⟩
  · exact Or.inr (key (gp.early_cross_justifies hB hh hs).1)

/-! ## Along the tree of an honest node -/

/-- Rows on a held block's chain are well formed and below or on its entry. The current
rows have set their target bits and their finality bits for a pair still pending. -/
theorem Reachable.rows_at {st : Store P ACP} (hr : st.Reachable acp₀)
    {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    ∀ X, st.Anc X W → ∀ r ∈ X.fgPayload, r.WellFormed ∧ (r.h < (st.σ W.root).h ∨
      (r.h = (st.σ W.root).h ∧ r.T = (st.σ W.root).Th ∧
        (r.timeout = false → r.val ∈ (st.σ W.root).target) ∧
        ∀ pr, r.fin = some pr → pr ∈ (st.σ W.root).pending → r.val ∈ (st.σ W.root).fin)) := by
  have hg := (accepted_tree P ACP acp₀ _ hr).2.2.2 W hW
  clear hW
  induction hg with
  | refl =>
    intro X hX r hrX
    rcases Relation.ReflTransGen.cases_tail hX with rfl | ⟨Z, -, -, -, hZ⟩
    · cases hrX
    · cases hZ
  | @tail W' W _ hpar ih =>
    obtain ⟨h1, h2, hp⟩ := hpar
    obtain ⟨-, -, -, ht⟩ := hr.step_σ h2 hp
    obtain ⟨hval, hcase⟩ := step_shape ht
    intro X hX r hrX
    obtain ⟨bf, bt, brow⟩ := foldl_bits { st.σ W'.root with s := W.slot } W.fgView.atts
    have hrow : r.WellFormed ∧ (r.h < (st.σ W'.root).h ∨
        (r.h = (st.σ W'.root).h ∧ r.T = (st.σ W'.root).Th ∧
          (r.timeout = false →
            r.val ∈ (W.fgView.atts.foldl FG.ChainState.processAtt
              { st.σ W'.root with s := W.slot }).target) ∧
          ∀ pr, r.fin = some pr → pr ∈ (st.σ W'.root).pending →
            r.val ∈ (W.fgView.atts.foldl FG.ChainState.processAtt
              { st.σ W'.root with s := W.slot }).fin)) := by
      rcases anc_parent h1 hp hX with rfl | hX'
      · obtain ⟨hwf, hlt | ⟨hh, hT⟩⟩ := hval r hrX
        · exact ⟨hwf, Or.inl hlt⟩
        · exact ⟨hwf, Or.inr ⟨hh, hT, brow r hrX hh hT⟩⟩
      · obtain ⟨hwf, hlt | ⟨hh, hT, ht, hf⟩⟩ := ih X hX' r hrX
        · exact ⟨hwf, Or.inl hlt⟩
        · exact ⟨hwf, Or.inr ⟨hh, hT, fun h => bt (ht h), fun pr h hm => bf (hf pr h hm)⟩⟩
    obtain ⟨hwf, hlt | ⟨hh, hT, ht, hf⟩⟩ := hrow
    · exact ⟨hwf, Or.inl (by rcases hcase with ⟨h, -⟩ | ⟨h, -⟩ <;> omega)⟩
    · rcases hcase with ⟨h, hT', -, hpend, htg, hfin⟩ | ⟨h, -, -⟩
      · rw [h, hT', htg, hfin]
        exact ⟨hwf, Or.inr ⟨hh, hT, ht, fun pr hpr hm => hf pr hpr (hpend pr hm)⟩⟩
      · exact ⟨hwf, Or.inl (by omega)⟩

/-- The attestations on the chain of a held block are not above its height, and those on its entry
have set their target bits (targets) and their finality bits (for a pair still pending). -/
theorem rows_counted (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H) (m : Nat)
    {W : NodeBlock P ACP} (hW : W ∈ (tr.store y m).tree) :
    ∀ X, (tr.store y m).Anc X W → ∀ r ∈ X.fgPayload, r.h ≤ ((tr.store y m).σ W.root).h ∧
      (r.h = ((tr.store y m).σ W.root).h → r.T = ((tr.store y m).σ W.root).Th →
        (r.timeout = false → r.val ∈ ((tr.store y m).σ W.root).target) ∧
        ∀ pr, r.fin = some pr → pr ∈ ((tr.store y m).σ W.root).pending →
          r.val ∈ ((tr.store y m).σ W.root).fin) := by
  intro X hX r hrX
  rcases ((store_reachable hr hy m).rows_at hW X hX r hrX).2 with hlt | ⟨hh, -, hbits⟩
  · exact ⟨hlt.le, fun h => (hlt.ne h).elim⟩
  · exact ⟨hh.le, fun _ _ => hbits⟩

/-- The state of an entry block entered its height at the block's slot; at a height whose previous
height is justified, its predecessor is not finalized there. -/
theorem Reachable.entry_facts {st : Store P ACP} (hr : st.Reachable acp₀) {T : NodeBlock P ACP}
    (hT : T ∈ st.tree) (hTe : (st.σ T.root).Th = T.root) : (st.σ T.root).ThSlot = T.slot ∧
      ((st.σ T.root).previousHeightJustified → (st.σ T.root).hF < (st.σ T.root).hj) := by
  obtain ⟨-, hcoh, -, hg⟩ := accepted_tree P ACP acp₀ _ hr
  rcases Relation.ReflTransGen.cases_tail (hg T hT) with rfl | ⟨Z, -, hZ, -, hp⟩
  · rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, hr.σ_genesis]
    exact ⟨rfl, fun h => absurd h.1 (lt_irrefl 0)⟩
  obtain ⟨-, -, -, hst⟩ := hr.step_σ hT hp
  obtain ⟨c, -, -, -, hc⟩ := chain_state_of_chain P ACP acp₀ _ hr Z hZ
  rcases (step_shape hst).2 with ⟨-, hTh, -⟩ | ⟨hh, -, hs⟩
  · obtain ⟨⟨E, hE, hEr, hEZ, -⟩, -⟩ := entry_state_of_source P ACP acp₀ _ hr Z hZ
    obtain rfl := hcoh.1 hE hT (hEr.trans (hTh.symm.trans hTe))
    exact absurd ((hEZ.slot_le hcoh).1.trans_lt (hcoh.2 Z hZ E hT hp)) (lt_irrefl _)
  · obtain ⟨-, -, -, -, h5⟩ := FG.height_step P.fg _ _ _ _ hc hst
    exact ⟨hs, (h5 hh).2.2⟩

/-- Two honest nodes that hold a block give it the same state. -/
theorem σ_eq_of_held (hr : FGLocalRun acp₀ H U tr) {y z : Fin P.n} (hy : y ∈ H) (hz : z ∈ H)
    {i j : Nat} {B : NodeBlock P ACP} (hBy : B ∈ (tr.store y i).tree)
    (hBz : B ∈ (tr.store z j).tree) : (tr.store y i).σ B.root = (tr.store z j).σ B.root :=
  ProtocolBlocks.σ_eq_of_mem (store_reachable hr hy i) (store_reachable hr hz j) hr.coherent.1
    (hr.tree_subset y hy i) (hr.tree_subset z hz j) hBy hBz

/-- **Theorem A's core.** A good window's serving block justifies the entry on its chain, at a
block `X ⪯ B*` before which the height is not left; `X` enters the next height as its own entry
with `(h, T_h)` not finalized yet; at an entry whose previous height is justified, `X` has
finalized `P_E`. -/
theorem window_justifies (hr : FGLocalRun acp₀ H U tr) {cF : Nat}
    {T : NodeBlock P ACP}
    {a kF : Nat} {p : Fin P.n} {i : Nat} {Bs Pr : NodeBlock P ACP} {R : Finset (FG.Att P.n)}
    (hw : GoodWindow P ACP H tr cF T a kF p i Bs Pr R) :
    ∃ X, JustifiesEntry P ACP (tr.store p (i + 1)) T ((tr.store p i).σ T.root).h X ∧
      (tr.store p (i + 1)).Anc X Bs ∧
      ((tr.store p (i + 1)).σ X.root).h = ((tr.store p i).σ T.root).h + 1 ∧
      ((tr.store p (i + 1)).σ X.root).Th = X.root ∧
      ((tr.store p (i + 1)).σ X.root).hF < ((tr.store p i).σ T.root).h ∧
      (((tr.store p i).σ T.root).previousHeightJustified →
        ((tr.store p (i + 1)).σ X.root).F = ((tr.store p i).σ T.root).J ∧
        ((tr.store p (i + 1)).σ X.root).hF = ((tr.store p i).σ T.root).hj) := by
  obtain ⟨⟨hp, hacc, -, -, hPr, hpar, hincl⟩, ⟨hT, hTe⟩, hTPr, ⟨-, hwin⟩, hq, hrows, -, hpool,
    hD⟩ := hw
  obtain ⟨-, -, -, -, -, -, hbl, -, -⟩ := onBlock_fields (accept_onBlock hr hp hacc)
  have hreach := store_reachable hr hp (i + 1)
  obtain ⟨-, hcoh, -, -⟩ := accepted_tree P ACP acp₀ _ hreach
  -- `p`'s store before (`st`) and after (`st'`) accepting `Bs`.
  set st := tr.store p i
  set st' := tr.store p (i + 1)
  have hsub : st.tree ⊆ st'.tree := fun X hX => (held_mono hr hp (Nat.le_succ i) hX).1
  have hσ : ∀ X ∈ st.tree, st'.σ X.root = st.σ X.root :=
    fun X hX => (held_mono hr hp (Nat.le_succ i) hX).2
  have hBs : Bs ∈ st'.tree := by
    change st'.blocks Bs.root = some Bs
    rw [hbl, Function.update_self]
  rw [← hσ T hT] at hrows hTe ⊢
  rw [← hσ Pr hPr] at hincl hq
  have hPrBs : ParentIn st'.tree Pr Bs := ⟨hsub hPr, hBs, hpar⟩
  have hTPr' : st'.Anc T Pr := hTPr.mono hsub
  have hslot : Pr.slot < Bs.slot := hcoh.2 Pr (hsub hPr) Bs hBs hpar
  have hTs := (hreach.entry_facts (hsub hT) hTe).1
  set ε := st'.σ T.root
  -- Along the chain from `T` to `Pr`: the entry stays current, or some block justified it.
  have walk : ∀ W, st'.Anc T W → st'.Anc W Pr →
      ((st'.σ W.root).h = ε.h ∧ (st'.σ W.root).Th = T.root ∧ (st'.σ W.root).ThSlot = T.slot ∧
        (st'.σ W.root).hj = ε.hj ∧ (st'.σ W.root).J = ε.J) ∧
        (∀ Y ∈ st'.tree, st'.Anc T Y → st'.Anc Y W →
          (st'.σ Y.root).h = ε.h ∧ (st'.σ Y.root).Th = T.root) ∨
      ∃ X, JustifiesEntry P ACP st' T ε.h X ∧ st'.Anc X Bs ∧ (st'.σ X.root).h = ε.h + 1 ∧
        (st'.σ X.root).Th = X.root ∧ (st'.σ X.root).hF < ε.h ∧
        (ε.previousHeightJustified → (st'.σ X.root).F = ε.J ∧ (st'.σ X.root).hF = ε.hj) := by
    intro W hTW
    induction hTW with
    | refl =>
      refine fun _ => Or.inl ⟨⟨rfl, hTe, hTs, rfl, rfl⟩, fun Y _ hTY hYT => ?_⟩
      obtain rfl := hTY.antisymm hcoh hYT
      exact ⟨rfl, hTe⟩
    | @tail W' W hTW' hpW ih =>
      intro hWPr
      obtain ⟨h1, h2, hp'⟩ := hpW
      rcases ih (Relation.ReflTransGen.head ⟨h1, h2, hp'⟩ hWPr) with
        ⟨⟨hh, hTh, hu, hj, hJ⟩, hkeep⟩ | hgoal
      swap
      · exact Or.inr hgoal
      obtain ⟨c, -, -, -, hc⟩ := chain_state_of_chain P ACP acp₀ _ hreach W' h1
      have hWs : W.slot < T.slot + P.fg.δt := by
        have := (hWPr.slot_le hcoh).1
        change W.slot < T.slot + P.δt
        omega
      have hkeep' : ∀ Y ∈ st'.tree, st'.Anc T Y → st'.Anc Y W → Y ≠ W →
          (st'.σ Y.root).h = ε.h ∧ (st'.σ Y.root).Th = T.root := by
        intro Y hY hTY hYW hne
        rcases anc_parent h1 hp' hYW with rfl | hYW'
        · exact absurd rfl hne
        · exact hkeep Y hY hTY hYW'
      rcases (step_current hc (step_σ hr hp h2 hp') hh hTh hu hj hJ).1 hWs with
        hcur | ⟨hh', hTh', hj', hJ', hlt, hfin⟩
      · refine Or.inl ⟨hcur, fun Y hY hTY hYW => ?_⟩
        by_cases hne : Y = W
        · subst hne
          exact ⟨hcur.1, hcur.2.1⟩
        · exact hkeep' Y hY hTY hYW hne
      · exact Or.inr ⟨W, ⟨h2, hTW'.tail ⟨h1, h2, hp'⟩, hj', hJ', hkeep'⟩, hWPr.tail hPrBs, hh',
          hTh', hlt, hfin⟩
  rcases walk Pr hTPr' .refl with ⟨⟨hh, hTh, hu, hj, hJ⟩, hkeep⟩ | hgoal
  swap
  · exact hgoal
  -- `Pr` still has the entry: `Bs` counts the attestations of `R` that `Pr`'s chain has not
  -- counted.
  obtain ⟨c, -, -, -, hc⟩ := chain_state_of_chain P ACP acp₀ _ hreach Pr (hsub hPr)
  obtain ⟨bf, bt, brow⟩ := foldl_bits { st'.σ Pr.root with s := Bs.slot } Bs.fgView.atts
  have hrc := rows_counted hr hp (i + 1) (hsub hPr)
  have hR : ∀ r ∈ R, r.val ∈
      (Bs.fgView.atts.foldl FG.ChainState.processAtt { st'.σ Pr.root with s := Bs.slot }).target ∧
      (ε.previousHeightJustified → (st'.σ Pr.root).hF < (st'.σ Pr.root).hj → r.val ∈
        (Bs.fgView.atts.foldl FG.ChainState.processAtt
          { st'.σ Pr.root with s := Bs.slot }).fin) := by
    intro r hrR
    obtain ⟨rh, rT, rto, rfin⟩ := hrows r hrR
    have rh' : r.h = (st'.σ Pr.root).h := rh.trans hh.symm
    have rT' : r.T = (st'.σ Pr.root).Th := rT.trans hTh.symm
    have hm (hlt : (st'.σ Pr.root).hF < (st'.σ Pr.root).hj) :
        (ε.hj, ε.J) ∈ (st'.σ Pr.root).pending :=
      FG.ChainState.mem_pending.2 ⟨hlt, by rw [hj, hJ]⟩
    by_cases hon : st.OnChain Pr r
    · obtain ⟨X, -, hXPr, hrX⟩ := hon
      obtain ⟨a1, a2⟩ := (hrc X (hXPr.mono hsub) r hrX).2 rh' rT'
      exact ⟨bt (a1 rto), fun hb hlt => bf (a2 _ (rfin hb) (hm hlt))⟩
    · have hin : r ∈ Bs.fgPayload :=
        hincl r ((hpool r hrR).resolve_left hon) rh' rT' hon
      obtain ⟨a1, a2⟩ := brow r hin rh' rT'
      exact ⟨a1 rto, fun hb hlt => a2 _ (rfin hb) (hm hlt)⟩
  have hcard : ∀ s : Finset (Fin P.n), (∀ r ∈ R, r.val ∈ s) →
      P.fg.quorum.On (st'.σ Pr.root).chain s := fun s hs =>
    P.fg.quorum.mono (Finset.image_subset_iff.2 hs) hq
  obtain ⟨hh', hTh', hj', hJ', hlt, hfin⟩ :=
    (step_current hc (step_σ hr hp hBs hpar) hh hTh hu hj hJ).2
      (hcard _ fun r hr => (hR r hr).1) (fun hb hlt => hcard _ fun r hr => (hR r hr).2 hb hlt)
  refine ⟨Bs, ⟨hBs, hTPr'.tail hPrBs, hj', hJ', fun Y hY hTY hYB hne => ?_⟩, .refl, hh', hTh',
    hlt, hfin⟩
  rcases anc_parent (hsub hPr) hpar hYB with rfl | hYPr
  · exact absurd rfl hne
  · exact hkeep Y hY hTY hYPr

end Consensus.Goldilocks.Store

end
