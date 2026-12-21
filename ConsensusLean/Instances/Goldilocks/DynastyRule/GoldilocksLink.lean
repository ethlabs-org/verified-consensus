module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Link
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Headline
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMapFields
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.FGProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Chains
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Transport
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore

public section

/-! # The node of Goldilocks, for dynasties

`compiled_link` connects a run of the compiled chain shape, over which the proofs run, to the calls
of its node. `of_compiled` carries what is proved there to `goldilocksFamily`, over which the
headline is stated. -/

namespace Consensus.Goldilocks.DynastyRule
open Model TableRule AsChainShape Shape Simulation

/-- The node of the compiled chain shape: the same fields as in `goldilocksHost`. -/
@[expose] noncomputable def compiledHost (S : Setup) (pub : Public) (hn : 1 ≤ pub.n) :
    Host (compiled (goldilocks S)) pub where
  P := (S.params pub hn).toParams
  A := goldilocksNode (S.params pub hn)
  node (st : PubState S pub × List Tx) := (st.1 hn).node
  now (st : PubState S pub × List Tx) := (st.1 hn).now

private theorem host_heq {F G : ProtocolFamily schema} (e : F = G)
    {P : ∀ pub : Public, 1 ≤ pub.n → Params} {A : ∀ pub hn, NodeAC (P pub hn)}
    {n₁ : ∀ pub hn, (F pub).State → NodeState (A pub hn)}
    {n₂ : ∀ pub hn, (G pub).State → NodeState (A pub hn)}
    {t₁ : ∀ pub : Public, 1 ≤ pub.n → (F pub).State → Time}
    {t₂ : ∀ pub : Public, 1 ≤ pub.n → (G pub).State → Time} (hn : HEq n₁ n₂) (ht : HEq t₁ t₂) :
    HEq (fun pub hn => (⟨P pub hn, A pub hn, n₁ pub hn, t₁ pub hn⟩ : Host F pub))
      (fun pub hn => (⟨P pub hn, A pub hn, n₂ pub hn, t₂ pub hn⟩ : Host G pub)) := by
  subst e; cases hn; cases ht; rfl

/-- What holds of the compiled shape and its node holds of `goldilocksFamily` and its node. -/
theorem of_compiled (S : Setup)
    {p : ∀ F : ProtocolFamily schema, (∀ pub : Public, 1 ≤ pub.n → Host F pub) → Prop}
    (h : p (compiled (goldilocks S)) (compiledHost S)) :
    p (goldilocksFamily S) (goldilocksHost S) := by
  have e := goldilocksFamily_eq S
  have hh : HEq (goldilocksHost S) (compiledHost S) :=
    host_heq e (P := fun pub hn => (S.params pub hn).toParams)
      (A := fun pub hn => goldilocksNode (S.params pub hn)) HEq.rfl HEq.rfl
  revert hh
  generalize goldilocksHost S = N
  revert N
  rw [e]
  intro N hh
  cases hh
  exact h

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- **The link for Goldilocks**, on every valid run without a hash collision. -/
theorem compiled_link (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) :
    TraceLink (compiledHost S (pubOf E) hn) rho rfl (simTraceAt S rho hn) (honestKeysAt S rho)
      ((simTraceAt S rho hn).HonestBlocksAt (honestKeysAt S rho)) (cutMap S rho hn) := by
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  exact {
    local_ := Compose.Growing.fg_projection _ _ _ _ _ _ _
      (fun y => Compose.requirements_from _ (hrun.vstart y)) hrun.genesis_root_ok hrun.toLocalRun
      (noCollRun_simTraceAt S rho hn hv hc)
    stores := Growing.LocalRun.storesFG hrun.toLocalRun
    honest := fun t ht v => by
      have e : ownOf rho rfl v = rho.ownKey v := ownOf_rfl rho v
      refine (iff_of_eq (congrArg (· ∈ honestKeysAt S rho t) e)).trans ?_
      rw [mem_honestKeysAt_iff, min_eq_left ht,
        show rho.key (rho.ownKey v) = v from rho.key.apply_symm_apply v]
    mono := cutMap_mono S rho hn
    before := fun i hi => cutMap_time_le S rho hn hv hi
    event := fun k hk => by
      have hi := eventOf_lt S rho hn k hk
      obtain ⟨h1, h2⟩ := eventOf_group S rho hn k hk
      obtain ⟨ev, hev⟩ : ∃ ev, rho.events[eventOf S rho hn k]? = some ev :=
        ⟨_, List.getElem?_eq_getElem hi⟩
      refine ⟨_, hi, h1, h2, (eventOf_time S rho hn k ev hk hev).trans ?_⟩
      simp only [Model.Run.cutTime, hev]
    state := fun i hi v => by
      have e : ownOf rho rfl v = rho.ownKey v := ownOf_rfl rho v
      refine (congrArg (fun y => ((simTraceAt S rho hn).state y (cutMap S rho hn i)).fg) e).trans ?_
      have h := simTraceAt_state_all S rho hn hv v i hi
      rw [stateAt_eq] at h
      exact congrArg NodeState.fg h.symm }

open Blocks in
/-- The headers up to a held block carry the inputs of its chain. -/
private theorem headers_txs {sp : AC.ACParams} {acp₀ : AC.Payload sp.n}
    {st : Store sp.toParams (AC.Payload sp.n)} (hr : st.Reachable acp₀) (fuel : Nat) :
    ∀ B ∈ st.tree, B.slot < fuel → (chainTo st.blocks fuel B).flatMap (decodeTxs ∘ Header.input) =
      txs (st.σ B.root).chain := by
  obtain ⟨-, coh, g, -⟩ := Store.accepted_tree _ _ _ _ hr
  induction fuel with
  | zero => intro B _ h; exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro B hB hs
    rw [chainTo_succ_eq]
    by_cases hg : B.root = sp.genesisRoot
    · obtain rfl : B = sp.toParams.genesisBlock acp₀ := coh.1 hB g hg
      rw [ite_eq_left hg]
      change [] = txs (st.σ sp.toParams.genesisRoot).chain
      rw [hr.σ_genesis]; rfl
    · obtain ⟨A, hA, hp, e⟩ := held_snoc hr hB fun h => hg (congrArg Block.root h)
      have hlt := coh.2 A hA B hB hp
      have hb : B.parent.bind st.blocks = some A := by rw [hp]; exact hA
      rw [ite_eq_right hg, hb, e]
      dsimp only
      rw [List.flatMap_append, ih A hA (by omega)]
      unfold txs
      rw [List.flatMap_append]
      rfl

/-- **A final read is exactly the finalized chain's transactions**, each once. -/
private theorem compiled_exactRead (rho : Model.Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ (pubOf E).n) {U} (hR : ∀ v i, HonestCut rho v i →
      (nodeAt (compiledHost S (pubOf E) hn) rho v i).fg.Reachable U) :
    ExactRead (compiledHost S (pubOf E) hn) rho Out.finalized := by
  intro v i hi
  have hr := hR v i hi
  have h := headers_txs hr _ _ (Store.cache_invariants _ _ _ _ hr).1 (Nat.lt_succ_self _)
  have e := read_eq_out S rho hn .finalized v i
  rw [stateAt_eq] at e
  exact (congrArg Blocks.ledgerOf e).trans (congrArg List.eraseDups h)

/-- **Goldilocks with dynasties: the facts about a node** that `faultsBelow_of_active` uses, on
every valid run without a hash collision. -/
theorem goldilocks_finalFacts (S : Setup) (E : Env V) (hn : 1 ≤ (pubOf E).n) {K : Advert}
    (hβ : K.params.β ≤ 1 / 3) (rho : Model.Run (goldilocksFamily (withDynasties S)) E)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) :
    FinalFacts K dynasty (goldilocksHost (withDynasties S) (pubOf E) hn) rho :=
  of_compiled (withDynasties S) (p := fun F N => ∀ rho : Model.Run F E, rho.ExecutionValid →
      ¬ rho.HashCollision → FinalFacts K dynasty (N (pubOf E) hn) rho)
    (fun rho hv hc => (compiled_link rho hn hv hc).finalFacts hv hβ (dynasty.quorum_rule _ _).symm)
    rho hv hc

/-- **Goldilocks with dynasties: accountability and the exact read**, the second part of
`GoldilocksDynastyCorrect`. -/
theorem goldilocks_shared_accountable (S : Setup) (E : Env V) (hn : 1 ≤ (pubOf E).n) {K : Advert}
    (hα : K.params.α ≤ 1 / 3) (rho : Model.Run (goldilocksFamily (withDynasties S)) E)
    (hv : rho.ExecutionValid) {g : schema.Id} (hg : schema.output .final = some g) :
    (SharedAccountable K dynasty (goldilocksHost (withDynasties S) (pubOf E) hn) rho g ∧
      ExactRead (goldilocksHost (withDynasties S) (pubOf E) hn) rho g) ∨ rho.HashCollision := by
  refine of_compiled (withDynasties S) (p := fun F N => ∀ rho : Model.Run F E, rho.ExecutionValid →
      (SharedAccountable K dynasty (N (pubOf E) hn) rho g ∧ ExactRead (N (pubOf E) hn) rho g) ∨
        rho.HashCollision) (fun rho hv => ?_) rho hv
  by_cases hc : rho.HashCollision
  · exact Or.inr hc
  left
  obtain rfl : Out.finalized = g := Option.some.inj hg
  have L := compiled_link rho hn hv hc
  have X := compiled_exactRead rho hn fun v i h => (L.holds hv h).1
  refine ⟨shared_accountable hα (dynasty.quorum_rule _ _).symm (L.heldRun hv ?_ ?_), X⟩
  · intro u i v j hu hw su sw hF anc
    have hr := (L.holds hv hu).1
    have p := (congrArg FG.ChainState.chain (ProtocolBlocks.σ_eq_of_mem hr (L.holds hv hw).1
      L.local_.coherent.1 su sw (Store.cache_invariants _ _ _ _ hr).1 hF)).symm ▸
        held_anc_prefix (L.holds hv hw).1 anc
    rw [X u i hu, X v j hw]
    obtain ⟨c, hc⟩ := p
    unfold finalChain chainOf
    rw [← hc]
    unfold txs
    rw [List.flatMap_append, List.eraseDups_append]
    exact List.prefix_append _ _
  · intro u i v j hu hw x y ⟨B, hB, hx⟩ ⟨C, hC, hy⟩ hxy
    have view : ∀ {v i}, HonestCut rho v i → ∀ {B a},
        B ∈ (nodeAt (compiledHost (withDynasties S) (pubOf E) hn) rho v i).fg.tree →
          a ∈ B.fgPayload → attObj a ∈ rho.ViewIdx v i := fun {v i} h {B a} hB ha => by
      refine held_att_in_view_at _ rho hn hv h.1 h.2 (B := B) ?_ ha
      rw [← simTraceAt_state_all _ rho hn hv v i h.1, stateAt_eq]
      exact hB
    exact attObj_convicts _ rho (Or.inl (view hu hB hx)) (Or.inr (view hw hC hy)) hxy

/-- An exact read contains every transaction of the finalized chain (`SetCorrect.read`). -/
theorem _root_.Consensus.Goldilocks.TableRule.ExactRead.mem {O : OutputSchema}
    {F : ProtocolFamily O} {N : Host F (pubOf E)} {rho : Model.Run F E} {g : O.Id}
    (h : ExactRead N rho g) {v : V} {i : Nat} (hi : HonestCut rho v i) {x : Tx} (hx : x ∈ txs (finalChain (nodeAt N rho v i))) :
    x ∈ rho.readIdx g v i := by
  rw [h v i hi]
  exact List.mem_eraseDups.2 hx

end Consensus.Goldilocks.DynastyRule
end
