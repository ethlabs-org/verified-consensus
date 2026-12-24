module
public import ConsensusLean.Lemmas.Shape.Roles
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Link
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Effective
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Requests
public import ConsensusLean.Instances.Goldilocks.TableRule.Host
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Defs
public import ConsensusLean.Lemmas.Model.Causal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Accountable
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMapFields
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.FGProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Chains
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.EngineSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Transport
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Shape.Payload
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Rules
import Mathlib.Tactic.Ring

public section

/-! # The node of Goldilocks, for every policy

`compiled_link` connects a run of the compiled chain shape, over which the proofs run, to the calls
of its node. `of_compiled` carries what is proved there to `goldilocksFamily`, over which the
headline is stated. `goldilocks_included` is the first field of `SetCorrect`. -/

namespace Consensus.Goldilocks.TableRule
open Model AsChainShape Shape Simulation

/-- The node of the compiled chain shape: the same fields as in `goldilocksHost`. -/
noncomputable abbrev compiledHost (S : Setup) (pub : Public) (hn : 1 ≤ pub.n) :
    Host (compiled (goldilocks S)) pub where
  P := (S.params pub hn).toParams
  A := goldilocksNode (S.params pub hn)
  node (st : PubState S pub × List Tx) := (st.1 hn).node
  now (st : PubState S pub × List Tx) := (st.1 hn).now

/-- With the rule of `M` in the setup, the node counts with `M`. -/
theorem host_counts {S : Setup} {M : Mechanism} (hS : S.quorum = M.quorum) {pub : Public}
    {hn : 1 ≤ pub.n} :
    (compiledHost S pub hn).P.fg.quorum = M.quorum (compiledHost S pub hn).P.fg :=
  (congrFun hS { n := pub.n, hn := hn, δt := S.δt, genesis := S.genesisRoot }).trans
    (M.quorum_rule _ _).symm

private theorem host_heq {F G : ProtocolFamily schema} (e : F = G)
    {P : ∀ pub : Public, 1 ≤ pub.n → Params} {A : ∀ pub hn, NodeAC (P pub hn)}
    {n₁ : ∀ pub hn, (F pub).State → NodeState (A pub hn)}
    {n₂ : ∀ pub hn, (G pub).State → NodeState (A pub hn)}
    {t₁ : ∀ pub : Public, 1 ≤ pub.n → (F pub).State → Time}
    {t₂ : ∀ pub : Public, 1 ≤ pub.n → (G pub).State → Time} (hn : HEq n₁ n₂) (ht : HEq t₁ t₂) :
    HEq (fun pub hn => (⟨P pub hn, A pub hn, n₁ pub hn, t₁ pub hn⟩ : Host F pub))
      (fun pub hn => (⟨P pub hn, A pub hn, n₂ pub hn, t₂ pub hn⟩ : Host G pub)) := by
  subst e; cases hn; cases ht; rfl

/-- What holds of the compiled shape, its leaders and its node holds of `goldilocksFamily`. -/
theorem of_compiled_led (S : Setup)
    {p : ∀ F : ProtocolFamily schema, Leaders F → (∀ pub : Public, 1 ≤ pub.n → Host F pub) → Prop}
    (h : p (compiled (goldilocks S)) (shapeLeaders S) (compiledHost S)) :
    p (goldilocksFamily S) (goldilocksLeaders S) (goldilocksHost S) := by
  have e := goldilocksFamily_eq S
  have hl := leaders_heq S
  have hh : HEq (goldilocksHost S) (compiledHost S) :=
    host_heq e (P := fun pub hn => (S.params pub hn).toParams)
      (A := fun pub hn => goldilocksNode (S.params pub hn)) HEq.rfl HEq.rfl
  revert hl hh
  generalize goldilocksHost S = N
  generalize goldilocksLeaders S = L
  revert L N
  rw [e]
  intro L N hl hh
  cases hl
  cases hh
  exact h

/-- What holds of the compiled shape and its node holds of `goldilocksFamily` and its node. -/
theorem of_compiled (S : Setup)
    {p : ∀ F : ProtocolFamily schema, (∀ pub : Public, 1 ≤ pub.n → Host F pub) → Prop}
    (h : p (compiled (goldilocks S)) (compiledHost S)) :
    p (goldilocksFamily S) (goldilocksHost S) :=
  of_compiled_led S (p := fun F _ N => p F N) h

variable {S : Setup} {M : Mechanism} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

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

/-- **Goldilocks: the facts about a node** that `faultsBelow_of_active` uses, on
every valid run without a hash collision. -/
theorem goldilocks_finalFacts (S : Setup) (hS : S.quorum = M.quorum) (hM : M.HandsOver) (E : Env V)
    (hn : 1 ≤ (pubOf E).n) {K : Advert}
    (hβ : K.params.β ≤ 1 / 3) (rho : Model.Run (goldilocksFamily S) E)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) :
    FinalFacts K M (goldilocksHost S (pubOf E) hn) rho :=
  of_compiled S (p := fun F N => ∀ rho : Model.Run F E, rho.ExecutionValid →
      ¬ rho.HashCollision → FinalFacts K M (N (pubOf E) hn) rho)
    (fun rho hv hc => (compiled_link rho hn hv hc).finalFacts hM hv hβ (host_counts hS))
    rho hv hc

/-- What honest nodes hold, on every run without a hash collision: reachable stores, in one tree. -/
private theorem compiled_held (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ (pubOf E).n)
    (hs : rho.StructuralValid) {v : V} {i : Nat} (h : HonestCut rho v i) :
    let st := (nodeAt (compiledHost S (pubOf E) hn) rho v i).fg
    rho.ownKey v ∈ honestKeys S rho ∧
      ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg = st ∧
      st.Reachable (goldilocksNode (S.params (pubOf E) hn)).genesisPayload ∧
      st.tree ⊆ Compose.NodeLaws.Held (simTraceAt S rho hn) (honestKeys S rho) := by
  have hy := honest_start S rho hs h.2
  have e := simTraceAt_state_all S rho hn hs v i h.1
  rw [stateAt_eq] at e
  have e := (congrArg NodeState.fg e).symm
  have hr := (simTraceAt_nodeLaws S rho hn hs hy).reachable (cutMap S rho hn i)
  rw [e] at hr
  exact ⟨hy, e, hr, fun B hB => Compose.NodeLaws.mem_held.2
    ⟨_, hy, cutMap S rho hn i, by rw [e]; exact hB⟩⟩

/-- **Goldilocks: accountability and the exact read**, the second part of
`GoldilocksDynastyCorrect`, on every run without a hash collision. -/
theorem goldilocks_shared_accountable (S : Setup) (hS : S.quorum = M.quorum)
    (hM : M.HandsOver) (E : Env V) (hn : 1 ≤ (pubOf E).n) {K : Advert}
    (hα : K.params.α ≤ 1 / 3) (rho : Model.Run (goldilocksFamily S) E)
    (hs : rho.StructuralValid) {g : schema.Id} (hg : schema.output .final = some g) :
    (SharedAccountable K M (goldilocksHost S (pubOf E) hn) rho g ∧
      ExactRead (goldilocksHost S (pubOf E) hn) rho g) ∨ rho.HashCollision := by
  refine of_compiled S (p := fun F N => ∀ rho : Model.Run F E, rho.StructuralValid →
      (SharedAccountable K M (N (pubOf E) hn) rho g ∧ ExactRead (N (pubOf E) hn) rho g) ∨
        rho.HashCollision) (fun rho hs => ?_) rho hs
  by_cases hc : rho.HashCollision
  · exact Or.inr hc
  left
  obtain rfl : Out.finalized = g := Option.some.inj hg
  have held := fun v i h => compiled_held rho hn hs (v := v) (i := i) h
  have coh := Compose.NodeLaws.coherent (H := honestKeys _ rho)
    (fun y hy => simTraceAt_nodeLaws _ rho hn hs hy) (noCollRun_simTraceAt _ rho hn hs hc)
  have X := compiled_exactRead rho hn fun v i h => (held v i h).2.2.1
  refine ⟨shared_accountable hM hα (host_counts hS) (heldRun_of (hn := rfl) coh.1
    (fun v i h => (held v i h).2.2) ?_ ?_), X⟩
  · intro u i v j hu hw hF anc
    obtain ⟨-, -, hr, su⟩ := held u i hu
    obtain ⟨-, -, hr', sw⟩ := held v j hw
    have p := (congrArg FG.ChainState.chain (ProtocolBlocks.σ_eq_of_mem hr hr' coh.1 su sw
      (Store.cache_invariants _ _ _ _ hr).1 hF)).symm ▸ held_anc_prefix hr' anc
    rw [X u i hu, X v j hw]
    obtain ⟨c, hc⟩ := p
    unfold finalChain chainOf
    rw [← hc]
    unfold txs
    rw [List.flatMap_append, List.eraseDups_append]
    exact List.prefix_append _ _
  · intro u i v j hu hw x y ⟨B, hB, hx⟩ ⟨C, hC, hy⟩ hxy
    have view : ∀ {v i}, HonestCut rho v i → ∀ {B a},
        B ∈ (nodeAt (compiledHost S (pubOf E) hn) rho v i).fg.tree →
          a ∈ B.fgPayload → attObj a ∈ rho.ViewIdx v i := fun {v i} h {B a} hB ha => by
      obtain ⟨hy, e, -⟩ := held v i h
      exact rules_att_in_view _ rho hn hs hy (B := B) (by rw [e]; exact hB) ha
    exact attObj_convicts _ rho (Or.inl (view hu hB hx)) (Or.inr (view hw hC hy)) hxy

/-- An exact read contains every transaction of the finalized chain (`RequestsKept.read`). -/
theorem ExactRead.mem {O : OutputSchema}
    {F : ProtocolFamily O} {N : Host F (pubOf E)} {rho : Model.Run F E} {g : O.Id}
    (h : ExactRead N rho g) {v : V} {i : Nat} (hi : HonestCut rho v i) {x : Tx}
    (hx : x ∈ txs (finalChain (nodeAt N rho v i))) :
    x ∈ rho.readIdx g v i := by
  rw [h v i hi]
  exact List.mem_eraseDups.2 hx

private theorem propose_time {n : Nat} (sk : Skeleton n) {t : Time} {st : Step sk.Kind} {s : Nat}
    {hs : 0 < s} (h : ShapeDuty.propose s hs ∈ sk.stepAt t st) : t = sk.grid.slotTime s := by
  cases st with
  | propose =>
    change _ ∈ sk.proposeAt t at h
    rcases Skeleton.proposeAt_cases sk t with ⟨e, -⟩ | ⟨s', h', e, ht⟩ <;> rw [e] at h
    · cases h
    · cases List.mem_singleton.1 h
      exact ht
  | kind k =>
    obtain ⟨a, -, ha⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
    cases ha
  | pollPropose =>
    change _ ∈ (if 0 ≤ t then [ShapeDuty.pollPropose t.toNat] else []) at h
    split at h
    · cases List.mem_singleton.1 h
    · cases h
  | poll =>
    change _ ∈ (if 0 ≤ t then [ShapeDuty.poll t.toNat] else []) at h
    split at h
    · cases List.mem_singleton.1 h
    · cases h

private theorem act_block {pub : Public} {st : (compiled (goldilocks S) pub).State}
    {d : (compiled (goldilocks S) pub).Duty} {h : Blocks.Header Info} {cs}
    (hm : (.item h, cs) ∈ (Shape.send (goldilocks S pub) st d).2) :
    ∃ hs, d = ShapeDuty.propose h.pos hs := by
  cases d with
  | propose s hs =>
    change _ ∈ (withMempool st.2 _ ((goldilocks S pub).propose st.1 s)).2 at hm
    unfold withMempool at hm
    obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hm)
    cases hx
    exact ⟨hs, rfl⟩
  | act s k =>
    have hm : (Msg.item h, cs) ∈
        (Option.map (fun (b, cs) => (.data b, cs)) ((goldilocks S pub).act st.1 s k).2).toList := hm
    obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hm)
    cases hx
  | pollPropose t =>
    have hm : _ ∈ (Option.map _ ((goldilocks S pub).pollPropose st.1 (t : Time)).2).toList := hm
    obtain ⟨x, h1, -⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hm)
    have h2 : ((goldilocks S pub).pollPropose st.1 (t : Time)).2 = none := by
      refine (congrArg Prod.snd (goldilocks_pollPropose_eq S pub st.1 (t : Time))).trans ?_
      split <;> rfl
    exact absurd (h2.symm.trans h1) nofun
  | poll t =>
    obtain ⟨x, -, hx⟩ := List.mem_map.1 hm
    cases hx

/-- A block is released only at the start of its slot, with its proposer's transactions. -/
private theorem released_block (rho : Model.Run (compiled (goldilocks S)) E)
    (hv : rho.ExecutionValid) {u : V} {t : Time} {k : Fin (Fintype.card V)} {r}
    {h : Blocks.Header Info} {cs} (hr : rho.releases u (Obj.mk (.signed k r) (.item h) cs) t) :
    t = (goldilocks S (pubOf E)).skel.grid.slotTime h.pos ∧
      h.input = Blocks.encodeTxs (mempool rho.inbox u t) := by
  refine ⟨?_, released_item_payload hv hr⟩
  rcases rho.releases_provenance hr with ⟨i, -, hd | hc⟩ | ⟨i, q, hi, hd | hc⟩
  · obtain ⟨d, hdt, st, -, hc⟩ := (rho.dutyCandidate_iff).mp hd
    obtain ⟨m, cs', hact, -, -, he⟩ := (rho.mem_signedCandidate_act).mp hc
    injection he with _ hm
    subst hm
    obtain ⟨hs, rfl⟩ := act_block hact
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 hdt
    exact propose_time _ ha
  · obtain ⟨mc, -, he⟩ := Model.mem_gossipCandidates.mp hc
    injection he with ha
    cases ha
  · obtain ⟨d, hdt, st, -, hc⟩ := (rho.deliverCandidate_iff).mp hd
    obtain ⟨m, cs', hact, -, -, he⟩ := (rho.mem_signedCandidate_act).mp hc
    injection he with _ hm
    subst hm
    obtain ⟨hs, rfl⟩ := act_block hact
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 hdt
    exact propose_time _ ha
  · obtain ⟨mc, -, he⟩ := Model.mem_gossipCandidates.mp hc
    injection he with ha
    cases ha

private theorem compiled_included (rho : Model.Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid) (v : V) (i : Nat) (hi : HonestCut rho v i)
    (B) (hB : (nodeAt (compiledHost S (pubOf E) hn) rho v i).fg.blocks B.root = some B)
    (hp : B.parent.isSome) (k : Fin (Fintype.card V)) (hk : k.val = B.proposer.val)
    (hh : rho.point.HonestAt (rho.key k) (rho.cutTime i)) :
    ∀ x ∈ Blocks.decodeTxs B.input, ∃ s, 0 ≤ s ∧
      s ≤ (compiledHost S (pubOf E) hn).P.slotTime B.slot ∧ x ∈ rho.inbox (rho.key k) s := by
  intro x hx
  obtain rfl : k = B.proposer := Fin.ext hk
  have hs := simTraceAt_state_all S rho hn hv v i hi.1
  rw [stateAt_eq] at hs
  have hB' : B ∈ ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg.tree := by
    rw [← hs]; exact hB
  have hr := (held_tree_at S rho hn hv hi.1 hi.2).1
  have hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot := fun h => by
    obtain ⟨-, coh, g, -⟩ := Store.accepted_tree _ _ _ _ hr
    obtain rfl := coh.1 hB' g h
    cases hp
  obtain ⟨j, -, t, hsend, ho⟩ := rho.signed_seen_released hv hi.1
    (held_in_view_at S rho hn hv hi.1 hi.2 hB' hg) hh rfl
  obtain ⟨ht, hin⟩ := released_block rho hv ⟨j, hsend, ho⟩
  change B.input = _ at hin
  rw [hin, Blocks.decode_encodeTxs] at hx
  unfold mempool at hx
  split at hx
  · cases hx
  · obtain ⟨s, hs, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨m, hm, rfl⟩ : ∃ m ∈ List.range (t.toNat + 1), s = (m : Time) := by simpa using hs
    refine ⟨m, Int.natCast_nonneg m, ?_, hx⟩
    have e : (compiledHost S (pubOf E) hn).P.slotTime B.slot = t := by
      rw [ht]
      change 4 * E.ΔAC * (B.slot : Int) = (B.slot : Int) * (4 * E.ΔAC)
      ring
    rw [e]
    have := List.mem_range.1 hm
    dsimp only [Time] at *
    omega

/-- The transactions of a held chain are in the inputs of held blocks. -/
private theorem chain_held {sp : AC.ACParams} {acp₀ : AC.Payload sp.n}
    {st : Store sp.toParams (AC.Payload sp.n)} (hr : st.Reachable acp₀) (fuel : Nat) :
    ∀ B ∈ st.tree, B.slot < fuel → ∀ x ∈ txs (st.σ B.root).chain,
      ∃ B' ∈ st.tree, B'.root ≠ sp.genesisRoot ∧ x ∈ Blocks.decodeTxs B'.input := by
  obtain ⟨-, coh, g, -⟩ := Store.accepted_tree _ _ _ _ hr
  induction fuel with
  | zero => intro B _ h; exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro B hB hs x hx
    by_cases hg : B.root = sp.genesisRoot
    · rw [hg, hr.σ_genesis] at hx
      cases hx
    · obtain ⟨A, hA, hp, e⟩ := held_snoc hr hB fun h => hg (congrArg Block.root h)
      have hlt := coh.2 A hA B hB hp
      rw [e] at hx
      unfold txs at hx
      rw [List.flatMap_append] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ih A hA (by omega) x hx
      · exact ⟨B, hB, hg, by simpa [Block.fgView] using hx⟩

/-- **An honest proposer makes up no transaction** (`RequestsKept.included`): a block of an honest
proposer carries only what the proposer's own inbox gave it by the start of the block's slot. -/
theorem goldilocks_included (S : Setup) (E : Env V) (hn : 1 ≤ (pubOf E).n)
    (rho : Model.Run (goldilocksFamily S) E) (hv : rho.ExecutionValid) :
    let N := goldilocksHost S (pubOf E) hn
    ∀ v i, HonestCut rho v i → ∀ B, (nodeAt N rho v i).fg.blocks B.root = some B →
      B.parent.isSome → ∀ k, k.val = B.proposer.val →
        rho.point.HonestAt (rho.key k) (rho.cutTime i) → ∀ x ∈ Blocks.decodeTxs B.input,
          ∃ s, 0 ≤ s ∧ s ≤ N.P.slotTime B.slot ∧ x ∈ rho.inbox (rho.key k) s :=
  of_compiled S (p := fun F N => ∀ rho : Model.Run F E, rho.ExecutionValid →
      ∀ v i, HonestCut rho v i → ∀ B, (nodeAt (N (pubOf E) hn) rho v i).fg.blocks B.root = some B →
        B.parent.isSome → ∀ k, k.val = B.proposer.val →
          rho.point.HonestAt (rho.key k) (rho.cutTime i) → ∀ x ∈ Blocks.decodeTxs B.input,
            ∃ s, 0 ≤ s ∧ s ≤ (N (pubOf E) hn).P.slotTime B.slot ∧ x ∈ rho.inbox (rho.key k) s)
    (fun rho hv => compiled_included rho hn hv) rho hv

/-- The head of a node is a block that it holds, above its finalized block. -/
theorem compiled_head (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {v : V} {j : Nat} (h : HonestCut rho v j) :
    let N := compiledHost S (pubOf E) hn
    ∃ B ∈ (nodeAt N rho v j).fg.tree,
      B.root = (N.A.head (nodeAt N rho v j).ac (nodeAt N rho v j).fg.toFrame
        (N.now (rho.stateBefore j v).st)).root ∧
      (nodeAt N rho v j).fg.Anc (nodeAt N rho v j).fg.F B := by
  let st := ((rho.stateBefore j v).st.1 hn).node
  have hr : st.fg.Reachable _ := ((compiled_link rho hn hv hc).holds hv h).1
  have hm : AC.acHead _ st.ac st.fg.toFrame ((rho.stateBefore j v).st.1 hn).now ∈
      st.fg.toFrame.tree :=
    AC.getHead_mem (Store.frame_realization _ _ _ _ hr) (T := st.fg.toFrame.viableTree
      st.fg.toFrame.tree) (fun _ hx => hx.1) _ _ _ _
  exact ⟨_, hm.1, rfl, hm.2⟩

/-- A node holds no block before the block's slot starts. -/
theorem compiled_starts (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) {v : V} {j : Nat} (h : HonestCut rho v j) :
    let N := compiledHost S (pubOf E) hn
    ∀ B ∈ (nodeAt N rho v j).fg.tree, N.P.slotTime B.slot ≤ rho.cutTime j := by
  intro N B hB
  have hs := simTraceAt_state_all _ rho hn hv v j h.1
  rw [stateAt_eq] at hs
  change B ∈ ((rho.stateBefore j v).st.1 hn).node.fg.tree at hB
  rw [hs] at hB
  obtain ⟨hrun, hy, he⟩ := prefix_reader_at _ rho hn hv h.1 h.2
  rw [← he] at hB
  rcases Compose.tree_cases hrun.toLocalRun hy hB with rfl | ⟨k, hk, hacc⟩
  · exact (Params.slotTime_zero _).trans_le (cutTime_bounds _ rho hv h.1).1
  · have hl := (hrun.cutLaw _ hy k _ hacc).1
    have ht := cutMap_time_le _ rho hn hv h.1 k hk
    refine ((Params.slotTime_strictMono _).monotone hl).trans (le_trans ?_ ht)
    exact Nat.findGreatest_spec (P := fun s => Params.slotTime _ s ≤ _) (Nat.zero_le _)
      ((Params.slotTime_zero _).trans_le
        ((simTraceAt_goldilocksRun _ rho hn hv).time_nonneg k))

/-- On a causal run with the eager relay, every transaction of an accepted chain was submitted by
then. -/
theorem compiled_submitted (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) (hc : rho.Causal)
    (hrel : rho.relay = eagerRelay E rho.faultyAt rho.submit) {v : V} {i : Nat}
    (hi : HonestCut rho v i) {c} (ha : Accepted (nodeAt (compiledHost S (pubOf E) hn) rho v i) c) :
    ∀ x ∈ txs c, ∃ w t, t ≤ rho.cutTime i ∧ x ∈ rho.submit w t := by
  obtain ⟨B, hB, -, rfl⟩ := ha
  intro x hx
  have hs := simTraceAt_state_all S rho hn hv v i hi.1
  rw [stateAt_eq] at hs
  have hr := (held_tree_at S rho hn hv hi.1 hi.2).1
  rw [← hs] at hr
  obtain ⟨B', hB', hg, hx⟩ := chain_held hr _ B hB (Nat.lt_succ_self _) x hx
  have hstart := compiled_starts rho hn hv hi B' hB'
  have hB' : B' ∈ ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg.tree := by
    rw [← hs]; exact hB'
  obtain ⟨j, t, hsend, ho⟩ := rho.released_of_causal hc ⟨v, i, hi.1, hi.2,
    held_in_view_at S rho hn hv hi.1 hi.2 hB' hg⟩ rfl
  obtain ⟨ht, hin⟩ := released_block rho hv ⟨j, hsend, ho⟩
  change B'.input = _ at hin
  rw [hin, Blocks.decode_encodeTxs] at hx
  obtain ⟨w, τ, hτ, hw⟩ := mempool_submitted_by rho hrel hx
  refine ⟨w, τ, hτ.trans (Eq.trans_le ?_ hstart), hw⟩
  rw [ht]
  change (B'.slot : Int) * (4 * E.ΔAC) = 4 * E.ΔAC * (B'.slot : Int)
  ring

theorem compiled_headFacts (hS : S.quorum = M.quorum) (rho : Model.Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) :
    HeadFacts M (compiledHost S (pubOf E) hn) rho :=
  (compiled_link rho hn hv hc).headFacts hv (host_counts hS)
    (fun _ _ h => compiled_head rho hn hv hc h) fun _ _ h => compiled_starts rho hn hv h

/-- **Goldilocks: heads extend the finalized block, and no block is held before its
slot**, on every valid run without a hash collision. -/
theorem goldilocks_headFacts (S : Setup) (hS : S.quorum = M.quorum) (E : Env V)
    (hn : 1 ≤ (pubOf E).n) (rho : Model.Run (goldilocksFamily S) E) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) : HeadFacts M (goldilocksHost S (pubOf E) hn) rho :=
  of_compiled S (p := fun F N => ∀ rho : Model.Run F E, rho.ExecutionValid →
      ¬ rho.HashCollision → HeadFacts M (N (pubOf E) hn) rho)
    (fun rho hv hc => compiled_headFacts hS rho hn hv hc) rho hv hc

/-- **`requested` for Goldilocks**, from the live row at the final output. -/
theorem goldilocks_requested (S : Setup) (hS : S.quorum = M.quorum) (hM : M.HandsOver) (E : Env V)
    (hn : 1 ≤ (pubOf E).n) {K : Advert}
    (hα : K.params.α ≤ 1 / 3) (rho : Model.Run (goldilocksFamily S) E)
    (hv : rho.ExecutionValid) {g : schema.Id} (hg : schema.output .final = some g) {i : K.Idx}
    {gst : Time} (row : (reads rho).TxLive (delays rho K.params.catchUp) g
      (healFrom K rho .final i gst) (delays rho (K.params.latency .final i)) ∨ rho.HashCollision) :
    Requested K (goldilocksHost S (pubOf E) hn) rho i gst ∨ rho.HashCollision :=
  (goldilocks_shared_accountable (K := K) S hS hM E hn hα rho hv.toStructuralValid hg).elim
    (fun h => row.imp_left (requested_of_live rfl h.2)) Or.inr

end Consensus.Goldilocks.TableRule
end
