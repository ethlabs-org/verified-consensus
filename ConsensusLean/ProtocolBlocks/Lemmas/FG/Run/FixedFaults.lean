module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Certificates
public import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGSafety
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Trace
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Steps
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers

public section

/-! # A run with a fixed set of faulty validators

The store of an honest node is reachable at every step, and the honest votes in it were signed
earlier. The runs in which more validators turn faulty reduce to this case. -/

/-! ## Goldilocks FG store: what an FG trace gives at one honest node

Over an FG trace with its contract (`FGLocalRun`), at an honest node: the store before every
cut is reachable (`store_reachable`), so part 1 applies to it; a block of its tree other than
genesis was accepted by the node at an earlier cut (`tree_accepted`); and the attestations that
an honest validator signs before a cut are the output of one client run from the empty record
over entry states of chains (`signed_run`), so client safety (G0.5) applies to them. -/

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)}
  {tr : FGTrace P ACP}

/-- The part of the FG trace contract that one honest node's execution uses: each honest node
starts from the initial state and the empty record, and executes its calls (`FGLocalRun.init`,
`FGLocalRun.exec`, without the coherence of the blocks, which needs `NoColl` over a run). -/
structure FGExecWith (law : OnBlockLaw P ACP) (acp₀ : ACP) (H : Set (Fin P.n))
    (tr : FGTrace P ACP) : Prop where
  /-- Each honest node starts from the initial FG state and the empty record. -/
  init : ∀ y ∈ H, tr.init y = (Store.init acp₀, FG.Record.empty)
  /-- Each call of an honest node executes the FG on its pre-state. -/
  exec : ∀ i ℓ, tr.label i = some ℓ → tr.node i ∈ H →
    FGLabel.StepWith law (tr.node i) (tr.state (tr.node i) i) ℓ (tr.post i)

/-- Stock execution specializes the selected block law. -/
noncomputable abbrev FGExec (acp₀ : ACP) (H : Set (Fin P.n)) (tr : FGTrace P ACP) : Prop :=
  FGExecWith (OnBlockLaw.stock P ACP) acp₀ H tr

/-- An FG trace with its contract executes the FG at its honest nodes. -/
theorem _root_.Consensus.Goldilocks.FGLocalRun.toExec (hr : FGLocalRun acp₀ H U tr) :
    FGExec acp₀ H tr :=
  ⟨hr.init, hr.exec⟩

/-- A labelled cut of an honest node executes its call. -/
private theorem call_step {law : OnBlockLaw P ACP} (hr : FGExecWith law acp₀ H tr)
    {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    (hn : tr.node i = y ∧ tr.label i ≠ none) :
    ∃ ℓ, tr.label i = some ℓ ∧ FGLabel.StepWith law y (tr.state y i) ℓ (tr.post i) := by
  obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hn.2
  refine ⟨ℓ, hℓ, ?_⟩
  rw [← hn.1]
  exact hr.exec i ℓ hℓ (hn.1 ▸ hy)

/-- The store of an honest node before every cut is reachable (from its execution alone). -/
theorem store_reachable_of_execWith {law : OnBlockLaw P ACP} (hr : FGExecWith law acp₀ H tr)
    {y : Fin P.n} (hy : y ∈ H) (i : Nat) :
    law.reachable acp₀ (tr.store y i) := by
  induction i with
  | zero =>
    change law.reachable acp₀ (tr.init y).1
    rw [hr.init y hy]
    exact law.initial _
  | succ i ih =>
    rw [FGTrace.store, Trace.state]
    split_ifs with hnode
    · obtain ⟨ℓ, -, hs⟩ := call_step hr hy hnode
      cases ℓ with
      | block B acc =>
        rcases hs with ⟨-, h, -⟩ | ⟨-, -, he⟩
        exacts [law.accept_reachable _ _ B _ ih h, he ▸ ih]
      | attestation a =>
        rw [hs]
        exact law.attestation_reachable _ _ a ih
      | attest src signed =>
        rw [hs.1]
        exact ih
    · exact ih

/-- Stock execution specializes the selected-law store invariant. -/
theorem store_reachable_of_exec (hr : FGExec acp₀ H tr) {y : Fin P.n} (hy : y ∈ H) (i : Nat) :
    (tr.store y i).Reachable acp₀ :=
  store_reachable_of_execWith hr hy i

/-- The store of an honest node before every cut is reachable. -/
theorem store_reachable (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H) (i : Nat) :
    (tr.store y i).Reachable acp₀ :=
  store_reachable_of_exec hr.toExec hy i

/-- A block of an honest node's tree before cut `i` is genesis or was accepted by the node at
an earlier cut. -/
theorem tree_accepted {law : OnBlockLaw P ACP} (hr : FGLocalRunWith law acp₀ H U tr)
    {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {B : NodeBlock P ACP} (hB : B ∈ (tr.store y i).tree) :
    B = P.genesisBlock acp₀ ∨ ∃ k < i, tr.AcceptAt y k B := by
  induction i generalizing B with
  | zero =>
    left
    change (tr.init y).1.blocks B.root = some B at hB
    rw [hr.init y hy] at hB
    change (if B.root = P.genesisRoot then some (P.genesisBlock acp₀) else none) = some B at hB
    split_ifs at hB
    exact (Option.some.inj hB).symm
  | succ i ih =>
    have old (h : B ∈ (tr.store y i).tree) : B = P.genesisBlock acp₀ ∨ ∃ k < i + 1,
        tr.AcceptAt y k B :=
      (ih h).imp_right fun ⟨k, hk, h⟩ => ⟨k, hk.trans (Nat.lt_succ_self i), h⟩
    rw [FGTrace.store, Trace.state] at hB
    split_ifs at hB with hnode
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hnode.2
      have hs := hr.exec i ℓ hℓ (hnode.1 ▸ hy)
      rw [hnode.1] at hs
      cases ℓ with
      | block X acc =>
        rcases hs with ⟨rfl, h, -⟩ | ⟨-, -, he⟩
        · obtain ⟨pr, σ', -, hn, -, -, -, hout⟩ := law.accept_shape _ _ _ h
          obtain ⟨atts, he⟩ := addAtts_eq
            (updateFinality
              { (tr.store y i) with
                blocks := Function.update (tr.store y i).blocks X.root (some X),
                σ := Function.update (tr.store y i).σ X.root σ' } σ') X.fgPayload
          have hb := (updateFinality_spec
            { (tr.store y i) with
              blocks := Function.update (tr.store y i).blocks X.root (some X),
              σ := Function.update (tr.store y i).σ X.root σ' } σ').1
          have ht : (tr.post i).1.tree = insert X (tr.store y i).tree := by
            rw [hout, he]
            ext Z
            change (updateFinality _ σ').blocks Z.root = some Z ↔
              Z = X ∨ (tr.store y i).blocks Z.root = some Z
            rw [hb]
            dsimp only
            rw [Function.update_apply]
            split_ifs with hz
            · refine ⟨fun e => Or.inl (Option.some.inj e).symm, ?_⟩
              rintro (rfl | e)
              · rfl
              · rw [hz, hn] at e
                cases e
            · exact ⟨Or.inr, fun h => h.elim (fun e => (hz (congrArg Block.root e)).elim) id⟩
          rw [ht] at hB
          rcases hB with rfl | hB
          exacts [Or.inr ⟨i, Nat.lt_succ_self i, hnode.1, hℓ⟩, old hB]
        · rw [he] at hB
          exact old hB
      | attestation a =>
        rw [hs] at hB
        obtain ⟨atts, he⟩ := onAttestation_eq (tr.store y i) a
        rw [he] at hB
        exact old hB
      | attest src signed =>
        rw [hs.1] at hB
        exact old hB
    · exact old hB

/-- A client run over a list with one entry state appended: the run over the list, then one
`create_attestation` step. -/
theorem run_append {n : Nat} (v : Fin n) (Λ : FG.Record) (l : List (FG.ChainState n))
    (σe : FG.ChainState n) :
    FG.Record.run v Λ (l ++ [σe]) = match (FG.Record.run v Λ l).1.createAtt v σe with
      | none => FG.Record.run v Λ l
      | some (a, Λ') => (Λ', (FG.Record.run v Λ l).2 ++ [a]) := by
  induction l generalizing Λ with
  | nil =>
    rcases h : Λ.createAtt v σe with _ | ⟨a, Λ'⟩ <;> simp [FG.Record.run, h]
  | cons x l ih =>
    rcases h : Λ.createAtt v x with _ | ⟨a, Λ'⟩ <;>
      simp only [List.cons_append, FG.Record.run, h, ih]
    split <;> rfl

/-- An unheld root of a reachable store has the initial chain state. -/
private theorem σ_of_unheld {st : Store P ACP} (h : st.Reachable acp₀) {r : Nat}
    (hn : st.blocks r = none) : st.σ r = FG.ChainState.init P.fg := by
  revert hn
  induction h with
  | refl => exact fun _ => rfl
  | @tail st _ _ hs ih =>
    rcases hs with ⟨B, hB⟩ | ⟨a, rfl⟩
    · obtain ⟨pr, σ', -, -, -, -, -, rfl⟩ := onBlock_eq_some hB
      obtain ⟨atts, he⟩ := addAtts_eq (updateFinality { st with
        blocks := Function.update st.blocks B.root (some B),
        σ := Function.update st.σ B.root σ' } σ') B.fgPayload
      obtain ⟨hb, hσ, -⟩ := updateFinality_spec { st with
        blocks := Function.update st.blocks B.root (some B),
        σ := Function.update st.σ B.root σ' } σ'
      intro hn
      rw [he] at hn ⊢
      simp only [hb, hσ, Function.update_apply] at hn ⊢
      split_ifs at hn ⊢
      exact ih hn
    · obtain ⟨atts, he⟩ := st.onAttestation_eq a
      rw [he]
      exact ih

/-- The state of every root of a reachable store is a valid client input. -/
theorem entry_input {st : Store P ACP} (h : st.Reachable acp₀) (r : Nat) :
    1 ≤ (st.σ r).h ∧ (st.σ r).hj < (st.σ r).h ∧ ∀ p ∈ (st.σ r).pending, p.1 < (st.σ r).h := by
  obtain ⟨c, hc⟩ : ∃ c, P.fg.chainState c = some (st.σ r) := by
    rcases hb : st.blocks r with _ | X
    · exact ⟨[], by rw [σ_of_unheld h hb]; rfl⟩
    · have hX := h.blocks_root hb
      obtain ⟨c, -, -, -, hc⟩ := chain_state_of_chain P ACP acp₀ st h X (by
        change st.blocks X.root = some X
        rwa [hX])
      exact ⟨_, hX ▸ hc⟩
  obtain ⟨h1, -, h2, -, -, -, -, h3, -⟩ := FG.chain_invariants P.fg c _ hc
  exact ⟨h1, h2, fun p hp => (h3 p hp).2.trans_lt h2⟩

/-- `signed_run` with the record: the record of an honest validator before cut `i` is that of
the run. -/
theorem signed_run_recordWith {law : OnBlockLaw P ACP} (hr : FGExecWith law acp₀ H tr)
    (hinput : ∀ v ∈ H, ∀ j src a, tr.CallAt v j (.attest src (some a)) →
      let σ := (tr.store v j).σ ((tr.store v j).σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {v : Fin P.n} (hv : v ∈ H)
    (i : Nat) : ∃ inputs : List (FG.ChainState P.n), FG.EntryInputs P.fg inputs ∧
      (tr.state v i).2 = (FG.Record.run v FG.Record.empty inputs).1 ∧
      ∀ j < i, ∀ a, tr.SignAt v j a → a ∈ (FG.Record.run v FG.Record.empty inputs).2 := by
  induction i with
  | zero =>
    refine ⟨[], fun _ h => absurd h List.not_mem_nil, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    change (tr.init v).2 = _
    rw [hr.init v hv]
    rfl
  | succ i ih =>
    obtain ⟨inputs, hin, hrec, hsign⟩ := ih
    have sign_of (h₀ : ∀ a src, tr.node i = v → tr.label i ≠ some (.attest src (some a))) :
        ∀ j < i + 1, ∀ a, tr.SignAt v j a → a ∈ (FG.Record.run v FG.Record.empty inputs).2 :=
      fun j hj a h => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hsign j · a h) fun e => by
        obtain ⟨src, hn, h⟩ := h
        subst e
        exact absurd h (h₀ a src hn)
    rw [Trace.state]
    split_ifs with hnode
    · obtain ⟨ℓ, hℓ, hs⟩ := call_step hr hv hnode
      cases ℓ with
      | block B acc =>
        refine ⟨inputs, hin, ?_, sign_of fun a src _ h => by rw [hℓ] at h; cases h⟩
        rcases hs with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h, hrec]
      | attestation a =>
        exact ⟨inputs, hin, hs ▸ hrec, sign_of fun a src _ h => by rw [hℓ] at h; cases h⟩
      | attest src signed =>
        obtain ⟨-, hs⟩ := hs
        set σe := (tr.state v i).1.σ ((tr.state v i).1.σ src.root).Th
        rw [show (tr.state v i).1.attest (tr.state v i).2 v src =
          (tr.state v i).2.createAtt v σe from rfl] at hs
        rcases hc : (tr.state v i).2.createAtt v σe with _ | ⟨a, Λ'⟩ <;> rw [hc] at hs
        · exact ⟨inputs, hin, hs.2.trans hrec,
            sign_of fun a src' _ h => by simp [hℓ, hs.1] at h⟩
        refine ⟨inputs ++ [σe], fun σ hσ => ?_, ?_⟩
        · rcases List.mem_append.1 hσ with h | h
          · exact hin σ h
          · rw [List.mem_singleton.1 h]
            exact hinput v hv i src a ⟨hnode.1, by simpa [hs.1] using hℓ⟩
        rw [run_append, ← hrec]
        rw [hc]
        refine ⟨hs.2, fun j hj b h => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim
          (fun hj => List.mem_append_left _ (hsign j hj b h)) fun e => ?_⟩
        obtain ⟨src', -, h⟩ := h
        subst e
        obtain ⟨-, rfl⟩ : src = src' ∧ a = b := by simpa [hℓ, hs.1] using h
        exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact ⟨inputs, hin, hrec, sign_of fun a src hn h => hnode ⟨hn, by simp [h]⟩⟩

/-- The attestations that an honest validator signs before cut `i` are among the output of one
client run from the empty record over entry states of chains (from its execution alone). -/
theorem signed_run_of_execWith {law : OnBlockLaw P ACP} (hr : FGExecWith law acp₀ H tr)
    (hinput : ∀ v ∈ H, ∀ j src a, tr.CallAt v j (.attest src (some a)) →
      let σ := (tr.store v j).σ ((tr.store v j).σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {v : Fin P.n} (hv : v ∈ H) (i : Nat) :
    ∃ inputs, FG.EntryInputs P.fg inputs ∧
      ∀ j < i, ∀ a, tr.SignAt v j a → a ∈ (FG.Record.run v FG.Record.empty inputs).2 :=
  let ⟨inputs, h₁, _, h₂⟩ := signed_run_recordWith hr hinput hv i
  ⟨inputs, h₁, h₂⟩

/-- Stock execution supplies valid client inputs from stock store reachability. -/
theorem signed_run_of_exec (hr : FGExec acp₀ H tr) {v : Fin P.n} (hv : v ∈ H) (i : Nat) :
    ∃ inputs, FG.EntryInputs P.fg inputs ∧
      ∀ j < i, ∀ a, tr.SignAt v j a → a ∈ (FG.Record.run v FG.Record.empty inputs).2 :=
  signed_run_of_execWith hr (fun _ hv j _ _ _ =>
    entry_input (store_reachable_of_exec hr hv j) _) hv i

/-- The attestations that an honest validator signs before cut `i` are among the output of one
client run from the empty record over entry states of chains. -/
theorem signed_run (hr : FGLocalRun acp₀ H U tr) {v : Fin P.n} (hv : v ∈ H) (i : Nat) :
    ∃ inputs, FG.EntryInputs P.fg inputs ∧
      ∀ j < i, ∀ a, tr.SignAt v j a → a ∈ (FG.Record.run v FG.Record.empty inputs).2 :=
  signed_run_of_exec hr.toExec hv i

end Consensus.Goldilocks.Store

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)}
  {tr : FGTrace P ACP}

/-- An honest node starts from the initial store. -/
theorem store_zero {law : OnBlockLaw P ACP} (hr : FGLocalRunWith law acp₀ H U tr)
    {y : Fin P.n} (hy : y ∈ H) :
    tr.store y 0 = Store.init acp₀ := by
  simp [FGTrace.store, Trace.state, hr.init y hy]

/-- The stock acceptance supplier retains its handler equality. -/
theorem accept_onBlock (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H)
    {k : Nat} {B : NodeBlock P ACP} (h : tr.AcceptAt y k B) :
    (tr.store y k).onBlock B = some (tr.store y (k + 1)) := by
  obtain ⟨rfl, hl⟩ := h
  rcases hr.exec k _ hl hy with ⟨-, h1, -⟩ | ⟨h2, -⟩
  · simpa [FGTrace.store, Trace.state, hl] using h1
  · cases h2

/-- One cut of an honest node: its store stays, accepts a block, or processes an attestation. -/
theorem store_stepWith {law : OnBlockLaw P ACP} (hr : FGLocalRunWith law acp₀ H U tr)
    {y : Fin P.n} (hy : y ∈ H) (m : Nat) :
    tr.store y (m + 1) = tr.store y m ∨
      (∃ B, tr.AcceptAt y m B ∧ law.accept (tr.store y m) B (tr.store y (m + 1))) ∨
      ∃ a, tr.CallAt y m (.attestation a) ∧
        tr.store y (m + 1) = (tr.store y m).onAttestation a := by
  by_cases hc : tr.node m = y ∧ tr.label m ≠ none
  · obtain ⟨rfl, hl⟩ := hc
    obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hl
    have hpost : tr.store (tr.node m) (m + 1) = (tr.post m).1 := by
      simp [FGTrace.store, Trace.state, hℓ]
    have hs := hr.exec m ℓ hℓ hy
    rw [hpost]
    cases ℓ with
    | block B acc =>
      rcases hs with ⟨rfl, h1, -⟩ | ⟨-, -, he⟩
      · exact Or.inr (Or.inl ⟨B, ⟨rfl, hℓ⟩, h1⟩)
      · exact Or.inl (by rw [he])
    | attestation a => exact Or.inr (Or.inr ⟨a, ⟨rfl, hℓ⟩, by rw [hs]⟩)
    | attest src signed => exact Or.inl hs.1
  · left
    simp only [FGTrace.store, Trace.state, hc, ↓reduceIte]

/-- A held root stays held, with the same block and state. -/
theorem held_mono {law : OnBlockLaw P ACP} (hr : FGLocalRunWith law acp₀ H U tr)
    {y : Fin P.n} (hy : y ∈ H) {k m : Nat}
    (hkm : k ≤ m) {r : Nat} {Z : NodeBlock P ACP} (hZ : (tr.store y k).blocks r = some Z) :
    (tr.store y m).blocks r = some Z ∧ (tr.store y m).σ r = (tr.store y k).σ r := by
  induction m, hkm using Nat.le_induction with
  | base => exact ⟨hZ, rfl⟩
  | succ m _ ih =>
    rcases store_stepWith hr hy m with he | ⟨B, -, hB⟩ | ⟨a, -, he⟩
    · rwa [he]
    · obtain ⟨pr, σ', hn, -, -, -, hb, hσ, -⟩ := onBlock_fieldsWith hB
      have hne : r ≠ B.root := fun e => by rw [e, hn] at ih; cases ih.1
      rw [hb, hσ, Function.update_of_ne hne, Function.update_of_ne hne]
      exact ih
    · obtain ⟨h1, h2, -⟩ := onAttestation_fields (tr.store y m) a
      rw [he, h1, h2]
      exact ih

/-- An honest node's store tree only grows along its run. -/
theorem store_tree_mono {law : OnBlockLaw P ACP} (hr : FGLocalRunWith law acp₀ H U tr)
    {y : Fin P.n} (hy : y ∈ H) {k m : Nat}
    (hkm : k ≤ m) : (tr.store y k).tree ⊆ (tr.store y m).tree :=
  fun _ hB => (held_mono hr hy hkm hB).1

/-- An attestation in the pool of an honest node was processed by it at an earlier cut. -/
theorem pool_processed {law : OnBlockLaw P ACP} (hr : FGLocalRunWith law acp₀ H U tr)
    {y : Fin P.n} (hy : y ∈ H)
    (m : Nat) : ∀ a ∈ (tr.store y m).atts, ∃ k < m, tr.ProcessAt y k a := by
  induction m with
  | zero => simp [store_zero hr hy, Store.init]
  | succ m ih =>
    intro a ha
    have lift : ∀ a ∈ (tr.store y m).atts, ∃ k < m + 1, tr.ProcessAt y k a := fun a ha =>
      let ⟨k, hk, h⟩ := ih a ha; ⟨k, by omega, h⟩
    rcases store_stepWith hr hy m with he | ⟨B, hB, hB'⟩ | ⟨b, hb, he⟩
    · exact lift a (he ▸ ha)
    · obtain ⟨-, -, -, -, -, -, -, -, h⟩ := onBlock_fieldsWith hB'
      rcases h a ha with ha | ha
      · exact lift a ha
      · exact ⟨m, by omega, _, hB, ha⟩
    · rw [he] at ha
      rcases (onAttestation_fields _ b).2.2 a ha with ha | rfl
      · exact lift a ha
      · exact ⟨m, by omega, _, hb, List.mem_singleton_self _⟩

/-- In an honest node's store, the state of a block is the transition of its parent's. -/
theorem step_σ (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {W : NodeBlock P ACP} (hW : W ∈ (tr.store y i).tree) {pr : Nat} (hp : W.parent = some pr) :
    P.fg.stateTransition ((tr.store y i).σ pr) W.fgView = some ((tr.store y i).σ W.root) := by
  rcases tree_accepted hr hy hW with rfl | ⟨k, hk, hA⟩
  · cases hp
  obtain ⟨pr', σ', -, hs, hp', ht, hb, hσ, -⟩ := onBlock_fields (accept_onBlock hr hy hA)
  rw [hp] at hp'
  cases hp'
  obtain ⟨Z, hZ⟩ := Option.isSome_iff_exists.1 hs
  have hWk : (tr.store y (k + 1)).blocks W.root = some W := by rw [hb]; simp
  rw [(held_mono hr hy hk.le hZ).2, (held_mono hr hy hk hWk).2, hσ, Function.update_self]
  exact ht

/-- In an honest node's store, genesis has the initial state. -/
theorem σ_genesis (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H) (m : Nat) :
    (tr.store y m).σ P.genesisRoot = FG.ChainState.init P.fg := by
  have h0 : (tr.store y 0).blocks P.genesisRoot = some (P.genesisBlock acp₀) := by
    simp [store_zero hr hy, Store.init]
  rw [(held_mono hr hy (Nat.zero_le m) h0).2, store_zero hr hy]
  rfl

end Consensus.Goldilocks.Store

/-! ## Goldilocks FG store: held ancestry

At an honest node: the state height of a held block (`one_le_h`), its held parent
(`parent_held`) and ancestry inside the run's blocks below a held block (`anc_of_U`). -/

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type}

/-! ## One block of the state transition -/

variable {acp₀ : ACP} {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}

/-- The state of a held block has height at least `1`, above its justification. -/
theorem one_le_h (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {B : NodeBlock P ACP} (hB : B ∈ (tr.store y i).tree) :
    1 ≤ ((tr.store y i).σ B.root).h ∧
      ((tr.store y i).σ B.root).hj < ((tr.store y i).σ B.root).h := by
  obtain ⟨c, -, -, -, hc⟩ := chain_state_of_chain P ACP acp₀ _ (store_reachable hr hy i) B hB
  obtain ⟨h1, -, h2, -⟩ := FG.chain_invariants P.fg _ _ hc
  exact ⟨h1, h2⟩

/-- A held block that names a parent has its parent held. -/
theorem parent_held (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {B : NodeBlock P ACP} (hB : B ∈ (tr.store y i).tree) {r : Nat} (hp : B.parent = some r) :
    ∃ Y, ParentIn (tr.store y i).tree Y B := by
  rcases ((accepted_tree P ACP acp₀ _ (store_reachable hr hy i)).2.2.2 B hB).cases_tail with
    rfl | ⟨Y, -, hY⟩
  · exact absurd hp (by simp [Params.genesisBlock])
  · exact ⟨Y, hY⟩

/-- `U`-ancestry below a held block is ancestry in the tree. -/
theorem anc_of_U (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {A C : NodeBlock P ACP} (h : Goldilocks.Anc U A C) (hC : C ∈ (tr.store y i).tree) :
    (tr.store y i).Anc A C := by
  induction h with
  | refl => exact .refl
  | tail _ hYC ih =>
    obtain ⟨Z, hZ⟩ := parent_held hr hy hC hYC.2.2
    obtain rfl : Z = _ := hr.coherent.1 (hr.tree_subset y hy i hZ.1) hYC.1
      (Option.some.inj (hZ.2.2.symm.trans hYC.2.2))
    exact (ih hZ.1).tail hZ

end Consensus.Goldilocks.Store

/-! Crossing sets with a fault bound: G1.1 and G1.2 at two reachable stores from a premise
that held attestations with a signer in `V` are not slashable, and that premise over an FG trace
(`held_atts_safe`). The Goldilocks proofs use these declarations directly. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

section

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
  {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)}
  {tr : FGTrace P ACP}

/-- An attestation on a block held by an honest store, with an honest signer, was signed before
the cut. -/
private theorem held_att_signed {law : OnBlockLaw P ACP}
    (hr : FGLocalRunWith law acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H)
    {i : Nat} {a : FG.Att P.n} (ha : ∃ Y ∈ (tr.store y i).tree, a ∈ Y.fgPayload)
    (hav : a.val ∈ H) : ∃ k < i, tr.SignAt a.val k a := by
  obtain ⟨X, hX, haX⟩ := ha
  rcases Store.tree_accepted hr hy hX with rfl | ⟨k, hk, hacc⟩
  · cases haX
  · obtain ⟨k', hk', hs⟩ := hr.unforgeable y hy k a ⟨_, hacc, haX⟩ hav
    exact ⟨k', by omega, hs⟩

/-- Held-attestation safety uses the actual signing history, independently of the block law.
The serialized inputs must be certified by the concrete execution, not stock reachability. -/
theorem held_atts_safeWith {law : OnBlockLaw P ACP}
    (hr : FGLocalRunWith law acp₀ H U tr)
    (signed : ∀ v ∈ H, ∀ cut, ∃ inputs, FG.EntryInputs P.fg inputs ∧
      ∀ k < cut, ∀ a, tr.SignAt v k a → a ∈ (FG.Record.run v FG.Record.empty inputs).2)
    {y z : Fin P.n} (hy : y ∈ H) (hz : z ∈ H)
    (i j : Nat) (a b : FG.Att P.n) (ha : ∃ Y ∈ (tr.store y i).tree, a ∈ Y.fgPayload)
    (hb : ∃ Y ∈ (tr.store z j).tree, b ∈ Y.fgPayload) (hav : a.val ∈ H) :
    ¬ FG.slashable a b := fun hab => by
  obtain ⟨inputs, hin, hrun⟩ := signed a.val hav (i + j)
  obtain ⟨k, hk, hka⟩ := held_att_signed hr hy ha hav
  obtain ⟨l, hl, hlb⟩ := held_att_signed hr hz hb (hab.1 ▸ hav)
  rw [← hab.1] at hlb
  exact FG.client_safety P.fg a.val inputs hin a (hrun k (by omega) a hka) b
    (hrun l (by omega) b hlb) hab

/-- **Honest held attestations are not slashable.** The stock execution supplies its serialized
client history; the structural provenance argument is shared with other block laws. -/
theorem held_atts_safe (hr : FGLocalRun acp₀ H U tr) {y z : Fin P.n} (hy : y ∈ H) (hz : z ∈ H)
    (i j : Nat) (a b : FG.Att P.n) (ha : ∃ Y ∈ (tr.store y i).tree, a ∈ Y.fgPayload)
    (hb : ∃ Y ∈ (tr.store z j).tree, b ∈ Y.fgPayload) (hav : a.val ∈ H) :
    ¬ FG.slashable a b :=
  held_atts_safeWith hr (fun _ hv cut => Store.signed_run hr hv cut) hy hz i j a b ha hb hav

end

end

end Consensus.ProtocolBlocks

/-! G1.2 over an FG trace (`finalized_anc_of_lt_fg`), from held-attestation safety. The
Goldilocks proofs use this declaration directly. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
  {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)}
  {tr : FGTrace P ACP}

/-- Stock: the certificates of two honest stores of a run agree when fewer than `2q − n` validators
are faulty. -/
theorem certsAgreeWith_of_run [P.fg.StockRule] (hr : FGLocalRun acp₀ H U tr)
    (hH : Hᶜ.ncard < 2 * P.fg.q - P.n) {y z : Fin P.n} (hy : y ∈ H) (hz : z ∈ H) (k m : Nat) :
    (tr.store y k).CertsAgreeWith (tr.store z m) :=
  certsAgreeWith_of_safe (Goldilocks.Store.store_reachable hr hy k)
    (Goldilocks.Store.store_reachable hr hz m) hH (held_atts_safe hr hy hz k m)

/-- **G1.2 over an FG trace** (claims G1.2, G1.4). When the certificates of two honest stores
agree, a block `F` finalized by the state of a held `X` of one is an ancestor of every held `W` of
the other whose state height exceeds the finalized height. -/
theorem finalized_anc_of_lt_fg (hr : FGLocalRun acp₀ H U tr)
    {y z : Fin P.n} (hy : y ∈ H) (hz : z ∈ H) {k m : Nat}
    (hA : (tr.store y k).CertsAgreeWith (tr.store z m)) {X F W : NodeBlock P ACP}
    (hX : X ∈ (tr.store y k).tree) (hF : F ∈ (tr.store y k).tree)
    (hFr : F.root = ((tr.store y k).σ X.root).F) (hW : W ∈ (tr.store z m).tree)
    (hlt : ((tr.store y k).σ X.root).hF < ((tr.store z m).σ W.root).h) :
    Goldilocks.Anc U F W :=
  (finalized_anc_of_safe (Goldilocks.Store.store_reachable hr hy k)
    (Goldilocks.Store.store_reachable hr hz m) hr.coherent (hr.tree_subset y hy k)
    (hr.tree_subset z hz m) hA hX hF hFr hW hlt).mono
    (hr.tree_subset z hz m)

end

end Consensus.ProtocolBlocks

namespace Consensus.Goldilocks.Store

/-- **What one honest store gives** (`finalized_chain_of_reachable`), and every attestation of the
chain with an honest signer was signed before the cut. -/
theorem finalized_chain {P : Params} {ACP : Type} {acp₀ : ACP} {H : Set (Fin P.n)}
    {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP} (hr : FGLocalRun acp₀ H U tr)
    {y : Fin P.n} (hy : y ∈ H) (i : Nat) :
    ∃ c σ, P.fg.chainState c = some σ ∧ σ.F = (tr.store y i).F.root ∧
      (tr.store y i).F ∈ U ∧ (∀ X ∈ U, X.root ∈ P.fg.roots c → Compatible U X (tr.store y i).F) ∧
      (∀ a ∈ P.fg.chainAtts c, a.val ∈ H → ∃ k < i, tr.SignAt a.val k a) ∧
      ∃ B ∈ (tr.store y i).tree, ∀ a ∈ P.fg.chainAtts c,
        ∃ Y ∈ (tr.store y i).tree, (tr.store y i).Anc Y B ∧ a ∈ Y.fgPayload := by
  obtain ⟨c, σ, h₁, h₂, h₃, h₄, B, hB, h₅⟩ :=
    finalized_chain_of_reachable (store_reachable hr hy i) hr.coherent (hr.tree_subset y hy i)
  refine ⟨c, σ, h₁, h₂, h₃, h₄, fun a ha hav => ?_, B, hB, h₅⟩
  obtain ⟨X, hX, -, haX⟩ := h₅ a ha
  rcases tree_accepted hr hy hX with rfl | ⟨k, hk, hacc⟩
  · cases haX
  · obtain ⟨k', hk', hs⟩ := hr.unforgeable y hy k a ⟨_, hacc, haX⟩ hav
    exact ⟨k', by omega, hs⟩

end Consensus.Goldilocks.Store

end
