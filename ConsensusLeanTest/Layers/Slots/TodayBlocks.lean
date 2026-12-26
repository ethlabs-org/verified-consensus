module
public import ConsensusLeanTest.Layers.Slots.TodayCasts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Forward.Accepted
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Forwarding
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationQueue
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Read
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees

public section

/-! # Blocks are handed on and taken, today

`today_hands` and `today_takes`, the clauses `Sends.hands` and `Sends.takes` for today's engine.

A block in the store of an honest node is genesis, which every node has from the start
(`tree_zero`), or the node accepted it at a cut of today's trace, and then it released its wrapper
around the block in the same event (`today_hands`).

A wrapper that an honest node released is its own, stamped with the time of the release, and the
node accepted the block at that time (`released_accepted`). So the sender has the block, and a
node that sends the wrapper has it too. A node that receives the wrapper accepts the block within
the delivery, if the block extends its root: the engine plays the chain of wrappers from the
bottom (`today_takes`). A block that an honest node has accepted stays in its store
(`accepted_tree`).

With the clauses of `TodayProof`, `TodayAdmits` and `TodayCasts` this is all of `Sends`
(`todaySends`). -/

namespace Consensus.Layers.Slots

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E) (c W η : Time) (hn : 1 ≤ Fintype.card V)

omit hn in
/-- No event is at a time before 0: the last cut of such a time is the start. -/
theorem endCut_neg (hs : rho.StructuralValid) {t : Time} (ht : t < 0) :
    (reads rho).endCut t = 0 := by
  refine Nat.findGreatest_eq_zero_iff.2 fun i _ _ h => ?_
  have h' : rho.cutTime i ≤ t := h
  exact absurd (h'.trans_lt ht) (not_lt.2 (cutTime_nonneg S rho hs i))

/-- **Every node starts with genesis and nothing else.** -/
theorem tree_zero (y : Fin (Fintype.card V)) (B : Blk (S.params (pubOf E) hn)) :
    B ∈ ((simTraceAt S rho hn).state y 0).fg.tree ↔
      B = (S.params (pubOf E) hn).toParams.genesisBlock
        (goldilocksNode (S.params (pubOf E) hn)).genesisPayload := by
  have hinit := simTrace_init_eq S rho hn y
  rw [← simTraceAt_eq] at hinit
  change ((simTraceAt S rho hn).init y).fg.blocks B.root = some B ↔ _
  rw [hinit]
  change (if B.root = _ then some _ else none) = some B ↔ _
  constructor
  · intro h
    split_ifs at h
    exact (Option.some.inj h).symm
  · rintro rfl
    split_ifs with h
    exacts [rfl, absurd rfl h]

/-- What a node holds at a cut of today's trace, it has at the end of every time from that cut
on at which it is honest. -/
theorem tree_today (hv : rho.ExecutionValid) {v : V} {t : Time} (ht : 0 ≤ t)
    (hvt : v ∉ rho.faultyAt t) {q : Nat} (hq : q ≤ cutMap S rho hn ((reads rho).endCut t))
    {B : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ ((simTraceAt S rho hn).state (rho.ownKey v) q).fg.tree) :
    B ∈ (Today.stateAt S rho v t hn).node.fg.tree := by
  have hs := hv.toStructuralValid
  have hI : (reads rho).endCut t ≤ rho.events.length := Nat.findGreatest_le _
  have htree := Compose.Growing.tree_mono_at (simTraceAt_goldilocksRun S rho hn hv) ht
    (mem_honest S rho hvt)
    (fun k hk => (time_le_of_lt_cutMap S rho hn hs hI hk).trans (cutTime_endCut_le S rho ht)) hq hB
  rwa [← simTraceAt_state_all S rho hn hs v _ hI, ← today_stateAt] at htree

/-- The blocks of the world are blocks of today's trace. -/
theorem blocks_subset (hv : rho.ExecutionValid) : Today.blocks S rho hn ⊆
    (simTraceAt S rho hn).HonestBlocksAt (honestKeysAt S rho) := by
  rintro B ⟨u, t, ht, hu, hB⟩
  have hs := hv.toStructuralValid
  have hI : (reads rho).endCut t ≤ rho.events.length := Nat.findGreatest_le _
  rw [today_stateAt, simTraceAt_state_all S rho hn hs u _ hI] at hB
  exact Compose.Growing.tree_subset_at ht (fun k hk =>
    (time_le_of_lt_cutMap S rho hn hs hI hk).trans (cutTime_endCut_le S rho ht))
    (mem_honest S rho hu) hB

/-- A cut of today's trace that calls a handler is before the last cut of every later time. -/
theorem lt_cutMap_endCut {q : Nat} (hl : (simTrace S rho hn).label q ≠ none) {t : Time}
    (hq : (simTraceAt S rho hn).time q ≤ t) : q < cutMap S rho hn ((reads rho).endCut t) := by
  obtain ⟨-, a, ev, -, hev, -, hhi, -, -, htime, -, -⟩ := simTrace_cut_origin S rho hn hl
  have haI := lt_endCut S rho hev (D := t) (by rwa [simTraceAt_eq, htime] at hq)
  exact hhi.trans_le (cutMap_mono S rho hn (Nat.succ_le_of_lt haI))

/-- **A block that an honest node has accepted stays in its store.** -/
theorem accepted_tree (hv : rho.ExecutionValid) {v : V} {t : Time} (hvt : v ∉ rho.faultyAt t)
    {q : Nat} {B : Blk (S.params (pubOf E) hn)}
    (ha : (simTraceAt S rho hn).AcceptAt (rho.ownKey v) q B)
    (hq : (simTraceAt S rho hn).time q ≤ t) :
    B ∈ ((simTraceAt S rho hn).state (rho.ownKey v) (q + 1)).fg.tree ∧
      B ∈ (Today.stateAt S rho v t hn).node.fg.tree := by
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have h0 := hrun.time_nonneg q
  have hy := mem_honest S rho fun h => hvt (rho.faultyAt_mono hq h)
  have hmem : B ∈ ((simTraceAt S rho hn).state (rho.ownKey v) (q + 1)).fg.tree := by
    have h := Healing.accept_mem_from (hrun.upTo h0).toLocalRun hy
      ((RunTrace.upTo_acceptAt _).mpr ⟨le_rfl, ha⟩)
    rwa [Trace.upTo_state _ _ fun k hk => hrun.time_mono (Nat.lt_succ_iff.mp hk)] at h
  refine ⟨hmem, tree_today S rho hn hv (h0.trans hq) hvt (Nat.succ_le_of_lt ?_) hmem⟩
  refine lt_cutMap_endCut S rho hn ?_ hq
  have := ha
  rw [simTraceAt_eq] at this
  rw [this.2]
  exact Option.some_ne_none _

/-- **The blocks of the world are the blocks of today's trace.** -/
theorem blocks_eq (hv : rho.ExecutionValid) : Today.blocks S rho hn =
    (simTraceAt S rho hn).HonestBlocksAt (honestKeysAt S rho) := by
  refine (blocks_subset S rho hn hv).antisymm ?_
  rintro B ⟨y, i, t, ht, hb, hy, hB⟩
  have hs := hv.toStructuralValid
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hy' : rho.key y ∉ rho.faultyAt (min t rho.horizon) := (mem_honestKeysAt_iff S rho t y).1 hy
  have hk : rho.ownKey (rho.key y) = y := rho.key.symm_apply_apply y
  rw [← Trace.upTo_state _ _ hb] at hB
  rcases Compose.tree_cases (hrun.upTo ht).toLocalRun hy hB with hg | ⟨k, -, ha⟩
  · have h0 := (tree_zero S rho hn y B).2 hg
    have hu : rho.key y ∉ rho.faultyAt 0 :=
      fun h => hy' (rho.faultyAt_mono (le_min ht hs.horizon_nonneg) h)
    exact ⟨rho.key y, 0, le_rfl, hu, tree_today S rho hn hv le_rfl hu (Nat.zero_le _)
      (by rw [hk]; exact h0)⟩
  · obtain ⟨hkt, ha⟩ := (RunTrace.upTo_acceptAt _).mp ha
    have hkh : (simTraceAt S rho hn).time k ≤ rho.horizon := by
      have hl := ha
      rw [simTraceAt_eq] at hl
      obtain ⟨-, a, ev, -, hev, -, -, -, -, htime, -, -⟩ := simTrace_cut_origin S rho hn
        (by rw [hl.2]; exact Option.some_ne_none _)
      rw [simTraceAt_eq, htime]
      exact (hs.in_horizon _ (List.mem_of_getElem? hev)).2
    have hu : rho.key y ∉ rho.faultyAt ((simTraceAt S rho hn).time k) :=
      fun h => hy' (rho.faultyAt_mono (le_min hkt hkh) h)
    exact ⟨rho.key y, _, hrun.time_nonneg k, hu,
      (accepted_tree S rho hn hv hu (hk.symm ▸ ha) le_rfl).2⟩

/-- **A wrapper that a node released is its own**, stamped with the time of the release, and the
node accepted the block at that time. -/
theorem released_accepted (hv : rho.ExecutionValid) {v : V} {t τ : Time}
    {m : Today.Message S E} (hrel : rho.releases v m t) {k : Fin (Fintype.card V)}
    {parent : Option (Wire (pubOf E).n (binding := S.vote))} {B : Blk (S.params (pubOf E) hn)}
    (hd : decodeForward (S.params (pubOf E) hn) (digests rho.hash m) m = some (k, τ, parent, B)) :
    k = rho.ownKey v ∧ τ = t ∧ ∃ q, (simTraceAt S rho hn).AcceptAt (rho.ownKey v) q B ∧
      (simTraceAt S rho hn).time q = t := by
  have hs := hv.toStructuralValid
  obtain ⟨j, hsj, hmj⟩ := hrel
  have hm := forwardObj_of_decodeForward _ _ _ _ _ _ hd
  obtain ⟨t', hs'⟩ := rho.signed_release_sender (x := k) hmj (by rw [hm]; rfl)
  obtain rfl := (sendsAt_node hs' hsj).1
  have hk : rho.ownKey (rho.key k) = k := rho.key.symm_apply_apply _
  rw [← hk] at hd
  obtain rfl := released_forward_stamp S rho hn hs hsj hmj hd
  refine ⟨hk.symm, rfl, ?_⟩
  rw [simTraceAt_eq]
  rcases hsj with hsj | ⟨receipt, hsj⟩
  · obtain ⟨q, -, ha, hq⟩ := tick_released_forward_acceptance S rho hn hs hsj hmj hd
    exact ⟨q, ha, hq⟩
  · obtain ⟨q, -, ha, hq⟩ := delivery_released_forward_acceptance S rho hn hs hsj hmj hd
    exact ⟨q, ha, hq⟩

omit hn in
/-- **`Sends.hands` today**: what an honest node has taken, it has sent on in a wrapper when it
took it, unless it is genesis, which every honest node has. -/
theorem today_hands (hv : rho.ExecutionValid) (v : V) (t : Time)
    (hvt : (today S rho c W η).point.HonestAt v t) (b : Nat)
    (hb : b ∈ (today S rho c W η).taken v t) :
    (∀ u t', (today S rho c W η).point.HonestAt u t' → b ∈ (today S rho c W η).taken u t') ∨
      ∃ m t₁, (today S rho c W η).brings m b ∧ t₁ ≤ t ∧ (today S rho c W η).log.sent v m t₁ := by
  obtain ⟨hn, B, hB, rfl⟩ := hb
  have hs := hv.toStructuralValid
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hI : (reads rho).endCut t ≤ rho.events.length := Nat.findGreatest_le _
  rw [today_stateAt, simTraceAt_state_all S rho hn hs v _ hI] at hB
  have genesis : B = (S.params (pubOf E) hn).toParams.genesisBlock
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload →
      ∀ u t', (today S rho c W η).point.HonestAt u t' →
        B.root ∈ (today S rho c W η).taken u t' := by
    intro hg u t' hu
    have h0 := (tree_zero S rho hn (rho.ownKey u) B).2 hg
    rcases lt_or_ge t' 0 with ht' | ht'
    · refine ⟨hn, B, ?_, rfl⟩
      rw [today_stateAt, endCut_neg S rho hs ht',
        simTraceAt_state_all S rho hn hs u 0 (Nat.zero_le _), cutMap_zero]
      exact h0
    · exact ⟨hn, B, tree_today S rho hn hv ht' hu (Nat.zero_le _) h0, rfl⟩
  rcases lt_or_ge t 0 with ht | ht
  · rw [endCut_neg S rho hs ht, cutMap_zero] at hB
    exact Or.inl (genesis ((tree_zero S rho hn _ B).1 hB))
  have hbe : ∀ k < cutMap S rho hn ((reads rho).endCut t), (simTraceAt S rho hn).time k ≤ t :=
    fun k hk => (time_le_of_lt_cutMap S rho hn hs hI hk).trans (cutTime_endCut_le S rho ht)
  rw [← Trace.upTo_state _ _ hbe] at hB
  rcases Compose.tree_cases (hrun.upTo ht).toLocalRun (mem_honest S rho hvt) hB with
    hg | ⟨k, -, ha⟩
  · exact Or.inl (genesis hg)
  obtain ⟨hkt, ha⟩ := (RunTrace.upTo_acceptAt _).mp ha
  obtain ⟨r, p, hact, hor, -, -, htime, hobj, hdec⟩ :=
    (forwardAtAcceptanceAt_iff S rho hn _ _ _).1
      (Obligations.Growing.forwardAtAcceptance_at S rho hn hv) _ k B
      (mem_honest S rho fun h => hvt (rho.faultyAt_mono hkt h)) ha
  have hsend := (publisherExecution S rho).actual_event r hact
  rw [hor, htime, show rho.key (rho.ownKey v) = v from rho.key.apply_symm_apply v] at hsend
  exact Or.inr ⟨r.object, _, ⟨hn, _, _, p, B, rfl, hdec⟩, hkt, r.event, hsend,
    (publisherExecution S rho).actual_release r hact⟩

omit hn in
/-- **`Sends.takes` today**: a wrapper that an honest node released brings its block into the
store of every node that sends or gets it, for as long as that node is honest, if the block
extends the node's root. -/
theorem today_takes (hv : rho.ExecutionValid) (hcoll : ¬ rho.HashCollision) (u : V) (t : Time)
    (m : Today.Message S E) (b : Nat) (v : V) (t₀ : Time)
    (hb : (today S rho c W η).brings m b) (hsent : (today S rho c W η).log.sent v m t₀)
    (hv0 : (today S rho c W η).point.HonestAt v t₀) (_ : t₀ ≤ t)
    (hsr : (today S rho c W η).log.sent u m t ∨ (today S rho c W η).log.recv u m t) (t' : Time)
    (ht' : t ≤ t') (hu : (today S rho c W η).point.HonestAt u t')
    (hr : b ∈ (today S rho c W η).rooted u t') : b ∈ (today S rho c W η).taken u t' := by
  obtain ⟨hn, k, τ, parent, B, rfl, hd⟩ := hb
  have hs := hv.toStructuralValid
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc := noCollRun_simTraceAt S rho hn hs hcoll
  rcases hsr with hsu | ⟨i, he⟩
  · obtain ⟨-, -, q, ha, hq⟩ := released_accepted S rho hn hv hsu hd
    exact ⟨hn, B, (accepted_tree S rho hn hv hu ha (hq.le.trans ht')).2, rfl⟩
  obtain ⟨rfl, rfl, q, ha, hq⟩ := released_accepted S rho hn hv hsent hd
  have hvq : v ∉ rho.faultyAt ((simTraceAt S rho hn).time q) := by rwa [hq]
  obtain ⟨hq1, hBv⟩ := accepted_tree S rho hn hv hv0 ha hq.le
  have ht0 : 0 ≤ t := (hs.in_horizon _ (List.mem_of_getElem? he)).1
  have ht'0 := ht0.trans ht'
  have hI : (reads rho).endCut t' ≤ rho.events.length := Nat.findGreatest_le _
  have hbe : ∀ k < cutMap S rho hn ((reads rho).endCut t'), (simTraceAt S rho hn).time k ≤ t' :=
    fun k hk => (time_le_of_lt_cutMap S rho hn hs hI hk).trans (cutTime_endCut_le S rho ht'0)
  have hBH : B ∈ (simTraceAt S rho hn).HonestBlocksAt (honestKeysAt S rho) :=
    ⟨rho.ownKey v, q + 1, _, hrun.time_nonneg q,
      fun k hk => hrun.time_mono (Nat.lt_succ_iff.mp hk), mem_honest S rho hvq, hq1⟩
  have hτ : 0 ≤ τ := hq ▸ hrun.time_nonneg q
  have hFB := hr hn B ⟨v, τ, hτ, hv0, hBv⟩ rfl
  rw [today_stateAt, simTraceAt_state_all S rho hn hs u _ hI] at hFB
  have hFB' := Anc.mono (blocks_subset S rho hn hv) hFB
  have hkv : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
  obtain ⟨k, -, ha', hk, -⟩ := received_forward_accepted_before_of_released_at S rho hn hv hnc he
    hbe hu rfl (by rwa [hkv]) (by rwa [hkv]) hd
    (cutMap_mono S rho hn (Nat.succ_le_of_lt (lt_endCut S rho he ht'))) hFB' (lt_add_one t)
  exact ⟨hn, B, (accepted_tree S rho hn hv hu ha' (hk.trans ht')).2, rfl⟩

/-- **Today's nodes send what the map asks** (`TodaySends`). -/
theorem todaySends : TodaySends := by
  intro V _ _ E S rho c W η hs hf hc hW h6
  have hv : rho.ExecutionValid := ⟨hs, hf⟩
  exact
    { casts := today_casts S rho c W η hv hc hW h6
      admits := fun s d _ hd v hva m x X t => today_admits S rho c W η hv hc s d hd v hva m x X t
      forwards := fun s d _ _ v _ x => today_forwards S rho c W η hv s v d x
      timely := fun s m x X v t hca hsent _ => today_timely S rho c W η hv hc s m x X v t hca hsent
      takes := today_takes S rho c W η hv hc
      hands := today_hands S rho c W η hv
      proposes := today_proposes S rho c W η
      fastVotes := today_fastVotes S rho c W η
      fastBlocks := today_fastBlocks S rho c W η
      fastProposals := today_fastProposals S rho c W η }

end Consensus.Layers.Slots
end
