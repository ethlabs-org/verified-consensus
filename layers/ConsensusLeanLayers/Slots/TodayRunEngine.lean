module
public import ConsensusLeanLayers.Slots.TodayRunAll
public import ConsensusLeanLayers.Slots.TodayRunHeads
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.MergedOpponents
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Attest
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SentForward
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.VoteForwardQueue
import ConsensusLean.Lemmas.Model.Retain
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.TodayRunCalls
import ConsensusLeanLayers.Slots.TodayRunMessages

public section

/-! # A run of today's engine is a run of nodes

`engineRuns`, the proof of `EngineRuns`. Each clause of `Run.Follows` is read off a state in which
both nodes agree (`readsAgree`, and `voting` for the state in which a node votes):

* `signed`: today's node signs for a block below one of its locks, or for its root. Its lock is a
  lock here too, on the same block or above it. The pair is that of the block with which the chain
  entered its height.
* `votes`: a voter sent its vote, so its node cast it (`cast_of_voter`). Then `voter_head` gives the
  vote. The voter was up since the slot before began, because it did not restart since then
  (`up_of_voted`).
* `proposes`: a leader took its own block at the start of the slot (`own_of_proposed`). The block
  has the votes that a node here has then, and its parent is the head (`proposer_head`).
* `votes_start`: in slot 0 there is only genesis to vote for.
* What is assumed of messages and sleep is `messages`.

The heads need that both sides have moved their locks for this vote (`Settled`): `voting` when a
node votes, and `locks_move` when it proposes. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Goldilocks.AC Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ## Who votes was up -/

section Up

variable {B : Type} [PartialOrder B] [OrderBot B] {P : TodayCalls.Parts V B}

omit [Fintype V] [DecidableEq V] [OrderBot B] in
private theorem early_since (m : TodayCalls.State P) (T : Nat) :
    (m.tryEarly T).since = m.since := by
  obtain ⟨l, e⟩ := TodayCalls.confirm_eq m T
  unfold TodayCalls.State.tryEarly
  rw [e]
  dsimp only
  split_ifs <;> rfl

omit [Fintype V] [DecidableEq V] in
private theorem take_since (m : TodayCalls.State P) (T : Nat) (d : TodayCalls.Call V B)
    (h : m.since ≤ T) : (m.take T d).since ≤ T ∧ m.since ≤ (m.take T d).since ∧
      (d = .restart → (m.take T d).since = T) := by
  unfold TodayCalls.State.take
  cases d with
  | restart => exact ⟨le_rfl, h, fun _ => rfl⟩
  | block b =>
    dsimp only
    split_ifs
    · exact ⟨h, le_rfl, nofun⟩
    · rw [early_since]
      exact ⟨h, le_rfl, nofun⟩
  | vote s x X =>
    dsimp only
    split_ifs
    · rw [early_since]
      exact ⟨h, le_rfl, nofun⟩
    · rw [early_since]
      exact ⟨h, le_rfl, nofun⟩

omit [Fintype V] [DecidableEq V] in
private theorem foldl_since (T : Nat) (l : List (TodayCalls.Call V B)) :
    ∀ m : TodayCalls.State P, m.since ≤ T → (l.foldl (TodayCalls.State.take T) m).since ≤ T ∧
      m.since ≤ (l.foldl (TodayCalls.State.take T) m).since ∧
      (.restart ∈ l → (l.foldl (TodayCalls.State.take T) m).since = T) := by
  induction l with
  | nil => exact fun m h => ⟨h, le_rfl, fun h => absurd h List.not_mem_nil⟩
  | cons d l ih =>
    intro m h
    obtain ⟨h1, h2, h3⟩ := take_since m T d h
    obtain ⟨g1, g2, g3⟩ := ih _ h1
    refine ⟨g1, h2.trans g2, fun hr => ?_⟩
    rcases List.mem_cons.1 hr with e | hr
    · exact le_antisymm g1 ((h3 e.symm).symm.le.trans g2)
    · exact g3 hr

variable {r : TodayCalls.Run P} {v : V}

omit [Fintype V] [DecidableEq V] in
private theorem state_since (t : Nat) : (r.state v t).since ≤ t ∧
    (r.state v t).since ≤ (r.state v (t + 1)).since ∧
      (.restart ∈ r.calls v (t + 1) → (r.state v (t + 1)).since = t + 1) := by
  classical
  have act : ∀ (m : TodayCalls.State P) T, (m.act T).since = m.since := by
    intro m T
    unfold TodayCalls.State.act
    split_ifs <;> rfl
  have step : ∀ t, (r.state v (t + 1)).since =
      ((r.step v t).foldl (TodayCalls.State.take (t + 1)) (r.state v t)).since := by
    intro t
    change (if r.up v (t + 1) then _ else _ : TodayCalls.State P).since = _
    split_ifs
    · exact act _ _
    · rfl
  have h : ∀ t, (r.state v t).since ≤ t := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [step]
      exact (foldl_since (t + 1) _ _ (ih.trans t.le_succ)).1
  obtain ⟨-, h2, h3⟩ := foldl_since (t + 1) (r.step v t) (r.state v t) ((h t).trans t.le_succ)
  rw [step]
  exact ⟨h t, h2, fun hr => h3 (List.mem_append_right _ hr)⟩

omit [Fintype V] [DecidableEq V] in
/-- **A node that did not restart was up**, if it is up later. -/
private theorem up_back {s d : Nat} (hs : ∀ t, ¬ r.up v t → r.calls v (t + 1) = [] ∧
      ¬ r.up v (t + 1) ∨ ∃ l, r.calls v (t + 1) = .restart :: l)
    (hu : r.up v (4 * s + d)) (h2 : (r.state v (4 * s + d)).since ≤ 4 * s) : v ∈ r.upTo s d := by
  have mono : ∀ d t, (r.state v t).since ≤ (r.state v (t + d)).since := by
    intro d t
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact ih.trans (state_since (t + d)).2.1
  have hr : ∀ t, 4 * s < t → t ≤ 4 * s + d → .restart ∉ r.calls v t := by
    intro t ht ht' h
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have h3 := (state_since t).2.2 h
    have h4 := mono (4 * s + d - (t + 1)) (t + 1)
    rw [Nat.add_sub_cancel' ht'] at h4
    omega
  have hup : ∀ i ≤ d, r.up v (4 * s + d - i) := by
    intro i hi
    induction i with
    | zero => exact hu
    | succ i ih =>
      have ih := ih (by omega)
      rw [show 4 * s + d - i = 4 * s + d - (i + 1) + 1 by omega] at ih
      by_contra h
      rcases hs _ h with ⟨-, h'⟩ | ⟨l, hl⟩
      · exact h' ih
      · exact hr _ (by omega) (by omega) (hl ▸ List.mem_cons_self)
  refine ⟨fun t h1 h2 => ?_, hr⟩
  have := hup (4 * s + d - t) (by omega)
  rwa [Nat.sub_sub_self h2] at this

omit [Fintype V] [DecidableEq V] in
/-- **A node that votes was up since the slot before began**, at least until it voted. -/
private theorem up_of_voted {s : Nat} (hs : ∀ t, ¬ r.up v t → r.calls v (t + 1) = [] ∧
      ¬ r.up v (t + 1) ∨ ∃ l, r.calls v (t + 1) = .restart :: l)
    (h1 : (r.voting v s).voted = s + 1) (h2 : (r.voting v s).since ≤ 4 * s) :
    v ∈ r.paper.up s 5 := by
  classical
  by_cases hex : ∃ i, (r.within v (4 * s + 4) i).voted = s + 1
  · exact .inr ⟨rfl, hex⟩
  have e : r.voting v s = r.state v (4 * s + 5) := dite_eq_right hex
  rw [e] at h1 h2
  refine .inl (up_back hs ?_ h2)
  by_contra hu
  refine hex ⟨(r.step v (4 * s + 4)).length, ?_⟩
  unfold TodayCalls.Run.within
  rw [List.take_length]
  have : r.state v (4 * s + 5) = _ := ite_eq_right hu
  rwa [this] at h1

end Up

section Clauses

variable [Ordered S rho hn] {c W η : Time} {v : V} {T k s : Nat}

/-- At a call, both nodes see the same blocks, if they know the same. -/
theorem sees_at (hc : Faithful S rho on) {y : Fin (Fintype.card V)}
    (hk : (simTraceAt S rho hn).IsCall y k) {K : Framed.Known (Name S rho hn)}
    (h : SameKnown ((simTraceAt S rho hn).state y k) K) :
    Sees S rho hn ((simTraceAt S rho hn).state y k).fg.toFrame K := by
  obtain ⟨_, hk⟩ := hk
  exact sees hc (simTraceAt_time_nonneg S rho hn hc.valid k)
    (fun j hj => simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hj))
    (simTraceAt_call_honest S rho hn hc.valid hk) h

/-! ## Votes for finality -/

/-- **The block for which a node signs** lies below one of its locks, or it is its root. -/
theorem source_held (hc : Faithful S rho on) {j i : Nat}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) j (.ac ℓ))
    (hj : (simTraceAt S rho hn).time j = time E T)
    (hK : SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) j)
      ((run S rho hn c W η on).within v T i).known)
    (hL : SameLocks c W η ((simTraceAt S rho hn).state (rho.ownKey v) j) (T + 1)
      ((run S rho hn c W η on).within v T i)) {C : _}
    (hsrc : ((goldilocksNode (params (E := E) S hn)).toFG
      ((simTraceAt S rho hn).state (rho.ownKey v) j).ac ℓ.frame
        ((simTraceAt S rho hn).time j)).2 = some C) :
    let m := (run S rho hn c W η on).within v T i
    (∃ L ∈ (protocol S rho hn c W η on).keeper.holds m.locks (T / 4), ⟨C.root⟩ ≤ L.block) ∨
      ⟨C.root⟩ = m.known.root := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid j
  have hs := sees_at hc ⟨_, hℓ⟩ hK
  rw [(ac_cut hc hℓ).1] at hsrc
  have hslot : (params (E := E) S hn).slot ((simTraceAt S rho hn).time j) = T / 4 := by
    have hw : Within E (T + 1) ((simTraceAt S rho hn).time j) :=
      ⟨(time_step T).le.trans hj.ge, hj.trans_lt (time_lt_succ T)⟩
    exact hw.slot (S := S) (hn := hn) h0
  obtain ⟨hCv, hsrc⟩ := toFG_source_below_lock_or_finalized hs.ok hsrc
  have hCt := hCv.1
  have hKC := ((hs.chains ⟨C.root⟩).2 ⟨C, hCt, rfl⟩).2
  -- a lock above the block, or the root
  rcases hsrc with ⟨X, ⟨hX, _, ⟨l, hl, B, hB, eB, he, rfl⟩, e⟩, hCX⟩ | ⟨-, D, -, hC⟩
  swap
  · right
    rw [hs.root]
    exact le_antisymm ((hs.le C hCt _ hs.ok.rooted.1).2 hC.2.1) (hs.root ▸ hKC)
  have hXB : ((simTraceAt S rho hn).state (rho.ownKey v) j).fg.toFrame.Anc X B := by
    have h1 := AC.anc_viableAncestor ((simTraceAt S rho hn).state (rho.ownKey v) j).fg.toFrame B
    rwa [hs.ok.coherent.1 (AC.mem_of_anc h1 hB) hX e] at h1
  have hCB : (⟨C.root⟩ : Name S rho hn) ≤ ⟨B.root⟩ :=
    (hs.le C hCt B hB).2 (hCX.trans hXB)
  have hx : (T + 1 - 1) / 4 ≤ l.expiry := hslot ▸ he
  have hroot := hKC.trans hCB
  obtain ⟨b, i, f, x⟩ := l
  obtain rfl : B.root = b := eB
  cases f with
  | true =>
    exact .inl ⟨⟨"fast", ⟨B.root⟩, x⟩, ⟨i, (hL.fast i ⟨"fast", ⟨B.root⟩, x⟩ hroot hx rfl).2 hl,
      hx⟩, hCB⟩
  | false =>
    by_cases hbot : (⟨B.root⟩ : Name S rho hn) = ⊥
    · exact .inr (le_antisymm (hCB.trans (hbot ▸ bot_le)) hKC)
    obtain ⟨L, hL', -, rfl, hBL⟩ := (hL.slow i x _ hbot hroot hx).2 ⟨_, le_rfl, hl⟩
    exact .inl ⟨L, ⟨i, hL', hx⟩, hCB.trans hBL⟩

/-- **What a node signs** is allowed: a block below one of its locks, or its root, gives the height
and the block with which the chain entered it. -/
theorem signed (hc : Faithful S rho on)
    {p : Nat × Name S rho hn} (hp : p ∈ signs S rho hn v T) :
    (run S rho hn c W η on).up v T ∧
      ∃ i, (run S rho hn c W η on).OwnFirst v T i ∧
        ((run S rho hn c W η on).within v T i).MaySign (T / 4) p.1 p.2 := by
  obtain ⟨k, a, ⟨C, hk⟩, ht, rfl⟩ := hp
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have hy := simTraceAt_call_honest S rho hn hc.valid hk
  have hup := call_up S rho hn ⟨hc.valid, hc.signed⟩ ⟨_, hk⟩
  rw [ht] at hup
  obtain ⟨hatt, -⟩ := simTraceAt_cutLaw S rho hn hc.valid _ _ _ hk
  obtain ⟨j, rfl, ℓ, hℓ, hto, htj, hsrc, hfg⟩ := Compose.Growing.attest_source hrun hy hk
  obtain ⟨i, hi, hK, hL⟩ := (readsAgree (startAgrees S rho hn) (callsAgree S rho hn)).signing
    c W η hc v T j ℓ hℓ hto (htj.trans ht)
  refine ⟨hup, i, hi, ?_⟩
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid j
  have hle := fun i (hi : i < j) => simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hi)
  have hyj := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hs := sees_at hc ⟨_, hℓ⟩ hK
  have hre := reachable hc h0 hle hyj
  have hsrc₀ := hsrc
  rw [(ac_cut hc hℓ).1] at hsrc
  rw [hfg] at hatt
  obtain ⟨hCv, -⟩ := toFG_source_below_lock_or_finalized hs.ok hsrc
  have hCt := hCv.1
  obtain ⟨E₀, hE, hEr, hEC, hTh, -, hEh, hCh⟩ :=
    Consensus.ProtocolBlocks.entry_of_createAtt hre hCt.1 hatt
  have hch : ∀ {A}, A ∈ ((simTraceAt S rho hn).state (rho.ownKey v) j).fg.tree →
      (text S rho hn).record.height ⟨A.root⟩ =
        (((simTraceAt S rho hn).state (rho.ownKey v) j).fg.σ A.root).h :=
    fun hA => congrArg FG.ChainState.h (chain_eq hc h0 hle hyj hA)
  refine ⟨⟨C.root⟩, ?_, (hch hCt.1).trans hCh, ⟨?_, ?_⟩, ?_⟩
  · exact source_held hc hℓ (htj.trans ht) hK hL hsrc₀
  · rw [← hEr]
    exact (below_iff hc h0 hle hyj hCt.1).2 ⟨E₀, hE, rfl, hEC⟩
  · rw [← hEr]
    exact (hch hE).trans (hEh.trans hCh)
  · rintro A ⟨hA, hAh⟩
    obtain ⟨A', hA', e, hAC⟩ := (below_iff hc h0 hle hyj hCt.1).1 hA
    obtain rfl : (⟨A'.root⟩ : Name S rho hn) = A := Name.ext e
    have h1 := Healing.Th_eq_of_anc hre hAC (hCh.trans (hAh.symm.trans (hch hA')))
    obtain ⟨⟨Z, hZ, hZr, hZA, -⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hre _ hA'
    exact (below_iff hc h0 hle hyj hA').2 ⟨Z, hZ, hZr.trans (h1.symm.trans (hTh.trans hEr)), hZA⟩

end Clauses

/-! ## The locks -/

section Locks

variable [Ordered S rho hn] {c W η : Time} {v : V} {k s : Nat}

/-- What is known of today's locks before a call up to one delay into slot `s + 1`. -/
private theorem locks_in (hc : Faithful S rho on)
    (hk : (simTraceAt S rho hn).time k ≤ time E (4 * s + 5)) :
    LocksIn rho on s ((simTraceAt S rho hn).state (rho.ownKey v) k).ac :=
  (kept hc (rho.ownKey v) k).locks s fun _ hi _ _ _ =>
    ((simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hi)).trans hk).trans_lt
      (time_lt_succ (4 * s + 5))

end Locks

/-! ## Votes -/

section Votes

variable [Ordered S rho hn] {c W η : Time} {v : V} {k s : Nat}

omit [Ordered S rho hn] in
/-- A voter cast its vote. -/
theorem cast_of_voter (hc : Faithful S rho on) (hW : 0 ≤ W) {x : V}
    (hx : x ∈ (today S rho c W η).voters s) : ∃ k ℓ e,
      (simTraceAt S rho hn).CallAt (rho.ownKey x) k (.ac ℓ) ∧ e ∈ ℓ.emits ∧
        e.msg = ⟨rho.ownKey x, s, Today.vote S rho s x⟩ := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  obtain ⟨-, hh, ⟨t, ht, m, hcar, hsent⟩, -⟩ := World.voter_spec hx
  have hxt : x ∉ rho.faultyAt t := World.view_honest hh (ht.trans
    (((today S rho c W η).time_mono s (by omega : 1 ≤ 2)).trans (le_add_of_nonneg_right hW)))
      (rho.releases_time hv hsent).2
  suffices ∃ k e, Compose.Growing.HVoteAt (simTraceAt S rho hn) (honestKeysAt S rho)
      (rho.ownKey x) k e ∧ e.msg = ⟨rho.ownKey x, s, Today.vote S rho s x⟩ by
    obtain ⟨k, e, hk, he⟩ := this
    obtain ⟨-, ℓ, hℓ, hem⟩ := Compose.Growing.hVoteAt_iff.1 hk
    exact ⟨k, ℓ, e, Compose.projAC_callAt.1 hℓ, hem, he⟩
  rcases hcar with rfl | ⟨k', τ, rfl⟩
  · obtain ⟨k, e, hk, he, -⟩ := released_vote_cast S rho hn hv hsent
    exact ⟨k, e, hk, he⟩
  · obtain ⟨i, hsi, hrel⟩ := hsent
    obtain ⟨u, hs'⟩ := rho.signed_release_sender hrel rfl
    obtain ⟨hkv, -⟩ := sendsAt_node hsi hs'
    have hk : k' = rho.ownKey x := by
      rw [hkv]
      exact (rho.key.symm_apply_apply k').symm
    subst hk
    have hpool := released_voteForward_pool S rho hn hc.valid hsi
      ⟨rho.ownKey x, s, Today.vote S rho s x⟩ hrel
    obtain ⟨ei, hei, rfl⟩ := sendsAt_event hsi
    have hct : rho.cutTime (i + 1) = ei.time := by simp only [Run.cutTime, hei]
    have hxi : x ∉ rho.faultyAt (rho.cutTime (i + 1)) := by rwa [hct]
    obtain ⟨k, e, hk, he, -⟩ := pool_vote_cast S rho hn hv
      (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp hei).1) hxi hxi hpool
    exact ⟨k, e, hk, he⟩

omit [Ordered S rho hn] in
/-- What a node votes for, and that it got the blocks no earlier than their parents. -/
private theorem cast_walk (hc : Faithful S rho on)
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ)) {e : _} (he : e ∈ ℓ.emits) :
    e.msg.head = (getHead (params (E := E) S hn) e.readPoint ℓ.frame
        ((simTraceAt S rho hn).time k) (ℓ.frame.viableTree (voteDomain (params (E := E) S hn)
          e.readPoint ℓ.frame e.msg.slot)) (mergedVoteView (params (E := E) S hn) e.readPoint
            ℓ.frame e.msg.slot) ((e.msg.slot : Int) - 1)).root ∧
      StampsGrow e.readPoint ℓ.frame := by
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have hnc := noCollRun_simTraceAt S rho hn hc.valid hc.digests
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hr := (Compose.Growing.acRun_upTo hrun hnc (hrun.time_nonneg k)).localRun
  have hcall : ((simTraceAt S rho hn).projAC.upTo ((simTraceAt S rho hn).time k)).CallAt
      (rho.ownKey v) k ℓ := (Trace.upTo_callAt _).2 ⟨le_rfl, Compose.projAC_callAt.2 hℓ⟩
  have hcast : CastAt ((simTraceAt S rho hn).projAC.upTo ((simTraceAt S rho hn).time k))
    (rho.ownKey v) k ℓ e := ⟨hcall, he⟩
  refine ⟨(castAt_spec hr hy hcast).2.2.2, ?_⟩
  have h1 := stamp_parent _ _ _ _ hr.coherent (hrun.vstart _) _ _ _
    (localRun_reachable hr _ hy k ℓ hcall)
  have h2 := post_of_castAt hr hy hcast
  rw [h2, optimisticConfirmation_state, admitVote_state] at h1
  exact h1

/-- **Votes**: a voter was up, and it may vote as it does. -/
private theorem votes (hc : Faithful S rho on) (hW : 0 ≤ W)
    (hv : v ∈ (run S rho hn c W η on).voters (s + 1)) :
    v ∈ (run S rho hn c W η on).paper.up s 5 ∧
      ((run S rho hn c W η on).voting v s).MayVote v s
        ((run S rho hn c W η on).vote (s + 1) v) := by
  obtain ⟨k, ℓ, e, hℓ, he, hem⟩ := cast_of_voter (hn := hn) hc hW hv
  have hes : e.msg.slot = s + 1 := congrArg Vote.slot hem
  obtain ⟨⟨-, A, hset⟩, -⟩ := voting (c := c) (W := W) (η := η) hc (startAgrees S rho hn)
    (callsAgree S rho hn) hℓ he hes
  obtain ⟨-, ⟨f1, f2⟩, -⟩ := cast_state hc hℓ e he
  obtain ⟨hslot, T, hT, hw⟩ := vote_time hc hℓ he hes
  obtain ⟨-, -, hj⟩ := emits_read hc hℓ e he
  have hrs : ℓ.call ≠ .restart := by
    intro hr
    have := congrArg Prod.snd (ac_cut hc hℓ).2.1
    rw [hr] at this
    change [] = ℓ.emits at this
    exact absurd (this ▸ he) List.not_mem_nil
  have hjr : joined (params (E := E) S hn) e.readPoint ((simTraceAt S rho hn).time k) := by
    unfold joined at hj ⊢
    rwa [f2]
  have hm : SameTimes c W η { (simTraceAt S rho hn).state (rho.ownKey v) k with ac := e.readPoint }
      ((run S rho hn c W η on).voting v s) := ⟨A.seen.votes, A.seen.came, A.seen.since⟩
  have hsince : ((run S rho hn c W η on).voting v s).since ≤ 4 * s := by
    have := ((joined_iff (T := 4 * s + 5) hm hslot (by omega)).2 hjr).2
    omega
  refine ⟨up_of_voted (fun t h => ((messages S rho hn).sleeps c W η hc v t h).2)
    ((A.seen.voted s).2 (f1.trans (by rw [hslot]))) hsince, ?_⟩
  have htick : (simTraceAt S rho hn).time k = time E (4 * s + 5) → ℓ.call = .tick := by
    intro h
    by_contra hne
    exact (cast_state hc hℓ e he).1.2.2
      ((voted_after_tick (q := s + 1) hc hℓ hrs hne h hj).trans (by rw [hslot]))
  have hh : Holds S rho hn
      { (simTraceAt S rho hn).state (rho.ownKey v) k with ac := e.readPoint } (4 * s + 5) := by
    refine holds_voting hc hℓ he ?_
    rcases hT with rfl | ⟨rfl, h⟩
    · exact .inl hw.2
    · exact .inr ⟨htick h, h⟩
  have hK : SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) k)
      ((run S rho hn c W η on).voting v s).known :=
    ⟨A.known.chains, A.known.root, A.known.justified, A.known.greatest⟩
  obtain ⟨hhead, hst⟩ := cast_walk hc hℓ he
  have hfr := (ac_cut hc hℓ).1
  rw [hfr] at hhead hst
  have h := (voter_head (n := { (simTraceAt S rho hn).state (rho.ownKey v) k with
      ac := e.readPoint }) hc (sees_at hc ⟨_, hℓ⟩ hK) hset A.locks
        (by omega) hslot (view_voting hc hh A.known hm hsince) (resolved_merged _ _ _)
    (fun B hB => ?_) (fun B hB => ?_) hst).2.1 v
  · convert h using 1
    refine Name.ext ?_
    change Today.vote S rho (s + 1) v = _
    rw [← show e.msg.head = Today.vote S rho (s + 1) v from congrArg Vote.head hem, hhead, hes,
      show (((s + 1 : Nat) : Int) - 1) = (s : Nat) by push_cast; ring]
  · rcases (hh.stamps B hB).2 with h | h
    · omega
    · have := time_lt (etime_lt.1 (h.trans_lt (hh.stamps B hB).1))
      omega
  · rw [domain_iff hc hh A.known hm hsince (((sees_at hc ⟨_, hℓ⟩ hK).chains _).2 ⟨B, hB, rfl⟩).2]
    constructor
    · rintro ⟨B', hB', e⟩
      exact (sees_at hc ⟨_, hℓ⟩ hK).ok.coherent.1 hB'.1 hB e ▸ hB'
    · exact fun h => ⟨B, h, rfl⟩

/-! ## Slot 0 -/

include hn in
omit [Ordered S rho hn] in
/-- **In slot 0 all vote for genesis**: a node has no other block then. -/
private theorem votes_start (hc : Faithful S rho on) (hW : 0 ≤ W)
    (hv : v ∈ (today S rho c W η).voters 0) : Today.vote S rho 0 v = S.genesisRoot := by
  obtain ⟨k, ℓ, e, hℓ, he, hem⟩ := cast_of_voter (hn := hn) hc hW hv
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have hnc := noCollRun_simTraceAt S rho hn hc.valid hc.digests
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hcall := Compose.projAC_callAt.2 hℓ
  obtain ⟨⟨B, hB, hr, -⟩, -⟩ := Compose.Growing.cast_head_fcRoot_at hrun hnc hy ⟨hcall, he⟩
  have hs := Compose.Growing.frame_slot_le_at hrun hnc hy hcall B hB
  rw [← (cast_state hc hℓ e he).1.1, hem] at hs
  rw [hem] at hr
  rw [(ac_cut hc hℓ).1] at hB
  obtain ⟨-, ht, -, hall⟩ := Store.accepted_tree _ _ _ _ (reachable hc
    (simTraceAt_time_nonneg S rho hn hc.valid k)
    (fun j hj => simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hj)) hy)
  have h := (hall B hB.1).slot_le ht
  refine hr.symm.trans ?_
  by_contra hne
  have := h.2 fun h => hne (h ▸ rfl)
  exact absurd (this.trans_le hs) (Nat.not_lt_zero _)

/-! ## Proposals -/

omit [Ordered S rho hn] in
/-- **A leader took the block that it proposed**, as its own, when the slot began. -/
private theorem own_of_proposed (hc : Faithful S rho on) {p : V} {m : Today.Message S E} {b : Nat}
    (hp : (p, m) ∈ (today S rho c W η).proposed (s + 1)) (hb : (today S rho c W η).brings m b) :
    ∃ k B, B.root = b ∧ B.slot = s + 1 ∧ (simTraceAt S rho hn).AcceptAt (rho.ownKey p) k B ∧
      (simTraceAt S rho hn).pos k ≠ 0 ∧ (simTraceAt S rho hn).time k = time E (4 * s + 4) := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  obtain ⟨hsel, hh, ⟨i, hsi, hrel⟩, _, τ, par, B, hBs, hdec⟩ := hp
  obtain ⟨_, k', τ', par', B', rfl, hdec'⟩ := hb
  obtain rfl : B = B' := by
    have := hdec.symm.trans hdec'
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact this.2.2.2
  have hkey : rho.key (rho.ownKey p) = p := rho.key.apply_symm_apply p
  obtain ⟨rfl, k, -, hB, ht⟩ := Obligations.sent_forward_accepted S rho hn hv
    (y := rho.ownKey p) (by rw [hkey]; exact hsi) hrel hdec
  rw [← simTraceAt_eq] at hB ht
  have ht : (simTraceAt S rho hn).time k = time E (4 * s + 4) := ht
  have hy := simTraceAt_call_honest S rho hn hc.valid hB
  by_cases hpos : (simTraceAt S rho hn).pos k = 0
  swap
  · exact ⟨k, B, rfl, hBs, hB, hpos, ht⟩
  -- a block that it got is its own too: nobody else makes a block of its slot
  have hprop : B.proposer = rho.ownKey p := by
    have hpref := (hrun.upTo (hrun.time_nonneg k)).toLocalRun
    rcases Compose.blockCall_cases hpref hy ((RunTrace.upTo_acceptAt _).2 ⟨le_rfl, hB⟩) with
      hg | ⟨j, x, f, -, -, -, d, q, -, hmk, -⟩
    · have hg := ((RunTrace.upTo_groupAt hrun.time_mono).1 hg).2
      rw [hrun.proposerCredential _ _ _ B hy hg, hBs]
      exact (Finset.mem_singleton.1 (selValid_proposer S rho hn hv.selValid (s + 1) ▸ hsel)).symm
    · rw [hmk]
      rfl
  obtain ⟨j, hj, ⟨acc, hB'⟩, hpos'⟩ := hrun.block_unforgeable _ k B hy ⟨true, hB⟩ (hprop ▸ hy)
  rw [hprop] at hB'
  have ha : (simTraceAt S rho hn).AcceptAt (rho.ownKey p) j B := by
    -- a node never refuses its own block
    have hyj := simTraceAt_call_honest S rho hn hc.valid hB'
    have hd0 := hrun.time_nonneg j
    have hpref := hrun.upTo hd0
    rcases Compose.blockCall_cases hpref.toLocalRun hyj ((Trace.upTo_callAt _).2 ⟨le_rfl, hB'⟩) with
      hg | ⟨j₀, x, f, rfl, hg, hP, d, q, hd, -⟩
    · exact absurd (hg.2.1 0 (List.length_pos_of_ne_nil hg.1)).2.2.2.1 hpos'
    have h := ((RunTrace.upTo_acceptAt _).1 (Healing.own_block_accepted hpref.toLocalRun
      (Compose.requirements_from _ (hpref.vstart _)) hpref.genesis_root_ok
      ((noCollRun_simTraceAt S rho hn hc.valid hc.digests).upTo _) hyj hg hP hd).1).2
    have e := Option.some.inj (hB'.2.symm.trans h.2)
    simp only [Cut.fg.injEq, FGLabel.block.injEq] at e
    rw [e.2] at hB'
    exact hB'
  have h1 := start_le hc ha
  rw [hBs] at h1
  exact ⟨j, B, rfl, hBs, ha, hpos', le_antisymm
    (ht ▸ simTraceAt_time_mono S rho hn hc.valid hj) h1⟩

/-- **What a leader proposes is a block** that it takes at the start of the slot. -/
theorem own_block (hc : Faithful S rho on) (hf : (run S rho hn c W η on).Follows) {s : Nat} {p : V}
    {Q : Chain.Proposal V (Name S rho hn)} (hQ : (p, Q) ∈ (run S rho hn c W η on).leaders (s + 1)) :
    ∃ B k, B ∈ held S rho hn ∧ Q = proposal S rho hn ⟨B.root⟩ ∧ Q.block = ⟨B.root⟩ ∧
      B.slot = s + 1 ∧ (simTraceAt S rho hn).AcceptAt (rho.ownKey p) k B ∧
        (simTraceAt S rho hn).pos k ≠ 0 ∧ (simTraceAt S rho hn).time k = time E (4 * s + 4) := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  obtain ⟨-, ⟨-, hs, -⟩, hown⟩ := hf.proposes s p Q hQ
  obtain ⟨m, b, -, -, rfl⟩ := hQ
  change own S rho hn p (4 * s + 4) = _ at hown
  unfold own at hown
  dsimp only at hown
  split_ifs at hown with hex
  obtain ⟨k, h1, h2, h3⟩ := hex.choose_spec
  generalize hex.choose = B at *
  have hb := (Option.some.inj hown).symm
  obtain rfl : b = B.root := by
    have : (proposal S rho hn ⟨b⟩).block = ⟨b⟩ := by
      unfold proposal
      split_ifs <;> rfl
    exact congrArg Name.root (this.symm.trans hb)
  have hBh : B ∈ held S rho hn := by
    have hh := (call_up S rho hn hv ⟨_, h1⟩).1
    unfold held
    rw [← blocks_eq S rho hn hv]
    exact ⟨p, _, simTraceAt_time_nonneg S rho hn hc.valid k, hh,
      (accepted_tree S rho hn hv hh h1 le_rfl).2⟩
  refine ⟨B, k, hBh, rfl, hb, ?_, h1, h2, h3⟩
  rw [hb] at hs
  exact (proposal_eq hc hBh).1.symm.trans hs

omit [Ordered S rho hn] in
/-- **How a leader makes its block**: it computes a proposal in the cut after its tick, and takes
the block of it in the next one. -/
theorem own_built (hc : Faithful S rho on) {p : V} {B : Blk (params (E := E) S hn)} {k : Nat}
    (hB : (simTraceAt S rho hn).AcceptAt (rho.ownKey p) k B)
    (hpos : (simTraceAt S rho hn).pos k ≠ 0)
    (ht : (simTraceAt S rho hn).time k = time E (4 * s + 4)) : ∃ j ℓp d pay x, k = j + 2 ∧
      (simTraceAt S rho hn).time (j + 1) = time E (4 * s + 4) ∧
      (simTraceAt S rho hn).CallAt (rho.ownKey p) (j + 1) (.ac ℓp) ∧ ℓp.call = .proposal ∧
      (acProposal (params (E := E) S hn) ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1)).ac
        ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1)).fg.toFrame (time E (4 * s + 4))).2 =
          some (d, pay) ∧
      B = Goldilocks.Node.mkBlock (digestOf S rho) (rho.ownKey p)
        ((simTraceAt S rho hn).state (rho.ownKey p) j).fg (time E (4 * s + 4)) x d.head pay ∧
      ((simTraceAt S rho hn).state (rho.ownKey p) (j + 2)).fg =
        ((simTraceAt S rho hn).state (rho.ownKey p) j).fg := by
  -- the cuts of the proposal
  have hrun := ((simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩).upTo
    (simTraceAt_time_nonneg S rho hn hc.valid k)).toLocalRun
  have hy := simTraceAt_call_honest S rho hn hc.valid hB
  obtain ⟨j, ℓt, ℓp, rfl, he, hℓt, htt, -, hℓp, hpp, -⟩ := own_cuts hc hB hpos
  have ht1 : (simTraceAt S rho hn).time (j + 1) = time E (4 * s + 4) :=
    le_antisymm (ht ▸ simTraceAt_time_mono S rho hn hc.valid (by omega))
      (ht ▸ he ▸ simTraceAt_time_mono S rho hn hc.valid (by omega))
  rcases Compose.blockCall_cases hrun hy ((Trace.upTo_callAt _).2 ⟨le_rfl, hB⟩) with
    hg | ⟨j', x, f, e, hg, -, d, pay, hd, hmk, -, -, -, hfg⟩
  · exact absurd (hg.2.1 0 (List.length_pos_of_ne_nil hg.1)).2.2.2.1 hpos
  obtain rfl : j = j' := by omega
  have hst : ((simTraceAt S rho hn).upTo ((simTraceAt S rho hn).time (j + 2))).state
      (rho.ownKey p) j = (simTraceAt S rho hn).state (rho.ownKey p) j :=
    Trace.upTo_state _ _ fun i hi => simTraceAt_time_mono S rho hn hc.valid (by omega)
  rw [hst, show ((simTraceAt S rho hn).upTo ((simTraceAt S rho hn).time (j + 2))).time =
    (simTraceAt S rho hn).time from rfl, ht] at hd hmk
  obtain ⟨hf, h2, h3⟩ := ac_cut hc hℓt
  rw [hf, htt, he, ht] at h2
  have hA : (Goldilocks.Node.tickStep (runProposer S rho hn) (digestOf S rho) (rho.ownKey p)
      ((simTraceAt S rho hn).state (rho.ownKey p) j) (time E (4 * s + 4)) x .acTick).1.ac =
        ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1)).ac := congrArg Prod.fst h2
  refine ⟨j, ℓp, d, pay, x, rfl, ht1, hℓp, hpp, ?_, hmk, ?_⟩
  swap
  · rwa [hst, Trace.upTo_state _ _ fun i hi =>
      simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hi)] at hfg
  rw [← hA, h3]
  exact hd

/-- **Proposals**: a leader was up, and its block is one that it may propose. -/
private theorem proposes (hc : Faithful S rho on) {p : V} {Q : Proposal V (Name S rho hn)}
    (hp : (p, Q) ∈ (run S rho hn c W η on).leaders (s + 1)) : p ∈ (run S rho hn c W η on).upTo s 4 ∧
      ((run S rho hn c W η on).state p (4 * s + 4)).MayPropose s Q ∧
        (run S rho hn c W η on).own p (4 * s + 4) = some Q.block := by
  obtain ⟨m, b, hm, hb, hQ⟩ := hp
  obtain ⟨k, B, rfl, hBs, hB, hpos, ht⟩ := own_of_proposed (hn := hn) hc hm hb
  have hy := simTraceAt_call_honest S rho hn hc.valid hB
  have hheld : B ∈ held S rho hn := by
    have hl := simTraceAt_cutLaw S rho hn hc.valid _ _ _ hB
    rw [← Trace.state_succ_of_call _ hB] at hl
    refine ⟨_, k + 1, _, simTraceAt_time_nonneg S rho hn hc.valid k,
      fun i hi => simTraceAt_time_mono S rho hn hc.valid (Nat.lt_succ_iff.1 hi), hy, ?_⟩
    rw [(Store.tree_grows _ _ _ _ (reachable hc (simTraceAt_time_nonneg S rho hn hc.valid k)
      (fun i hi => simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hi)) hy)).1 B _ hl.2.1]
    exact .inl rfl
  obtain ⟨q1, q2, q3⟩ := proposal_eq hc hheld
  have hQ : Q = proposal S rho hn ⟨B.root⟩ := hQ
  have hQb : Q.block = ⟨B.root⟩ := by rw [hQ, q2]
  obtain ⟨j, ℓp, d, pay, x, rfl, ht1, hℓp, hpp, hd, hmk, -⟩ := own_built hc hB hpos ht
  have hslot : (params (E := E) S hn).slot (time E (4 * s + 4)) = s + 1 := by
    rw [slot_time S hn]
    omega
  have hj : joined (params (E := E) S hn)
      ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1)).ac (time E (4 * s + 4)) :=
    acProposal_joined hd
  obtain ⟨hdd, rfl⟩ := acProposal_data hd
  rw [hslot, show (((s + 1 : Nat) : Int) - 1) = (s : Nat) by push_cast; ring] at hdd hmk
  have A := (readsAgree (startAgrees S rho hn) (callsAgree S rho hn)).proposing c W η hc p
    (4 * s + 4) (j + 1) ℓp hℓp hpp ht1
  have hh : Holds S rho hn ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1)) (4 * s + 4) :=
    holds_proposal (s := s + 1) hc hℓp hpp ht1 (ht1.symm ▸ hj)
  have htm : SameTimes c W η ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1))
      ((run S rho hn c W η on).state p (4 * s + 4)) := ⟨A.seen.votes, A.seen.came, A.seen.since⟩
  have hsince : ((run S rho hn c W η on).state p (4 * s + 4)).since ≤ 4 * s := by
    have := ((joined_iff (T := 4 * s + 4) htm hslot (by omega)).2 hj).2
    omega
  have hs := sees_at hc ⟨_, hℓp⟩ A.known
  have hsl : ∀ X ∈ ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1)).fg.toFrame.tree,
      X.slot ≤ s := by
    intro X hX
    rcases (hh.stamps X hX).2 with h | h
    · omega
    · have := time_lt (etime_lt.1 (h.trans_lt (hh.stamps X hX).1))
      omega
  have hv := view_proposal (s := s) hh A.known htm hsince (t := 4 * s + 4)
  have hr := resolved_voteView ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1)).ac
    ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1)).fg.toFrame s ⊤
  -- the votes of the block are those that the node has
  have hvotes : Q.votes = ((run S rho hn c W η on).state p (4 * s + 4)).had s 4 (4 * s + 4) := by
    have hex : ∃ A, Is S rho hn ⟨B.root⟩ A := ⟨B, hheld, rfl⟩
    have e : hex.choose = B := (coherent hc).1 hex.choose_spec.1 hheld hex.choose_spec.2
    have h2 : proposal S rho hn ⟨B.root⟩ = _ := dite_eq_left hex
    rw [hQ, h2]
    dsimp only
    rw [e]
    have ex1 : ∀ l : Chain.Look V (Name S rho hn), l = ⟨l.all, l.resolved, l.time⟩ := fun _ => rfl
    rw [ex1 (TodayCalls.State.had _ _ _ _)]
    congr 1
    · ext ⟨x', X⟩
      rw [hv.all x' X, mem_ballot (s := s) (fun y hy => ?_)]
      · rw [hmk]
        exact Iff.rfl
      · rw [hmk] at hy
        exact hv.slot.1 y hy
    · ext ⟨x', X⟩
      rw [hv.resolved x' X, mem_ballot (s := s) (fun y hy => ?_)]
      · rw [hBs]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := h.1
          rw [hmk] at this
          exact this
        · obtain ⟨H, hH, eH⟩ := hr _ h
          refine ⟨by rw [hmk]; exact h, X, H, ⟨hs.held hH, eH⟩, eH, ?_⟩
          exact Nat.lt_succ_of_le (hsl H hH)
      · have := hy.1
        rw [hmk] at this
        exact hv.slot.2 y this
    · rw [hBs]
      change 4 * (s + 1) = 4 * s + 4
      omega
  have hcomm : ∀ x X, (x, X) ∈ (((run S rho hn c W η on).state p (4 * s + 4)).had s 4
      (4 * s + 4)).all ∨ (x, X) ∈ (((run S rho hn c W η on).state p (4 * s + 4)).had s 4
        (4 * s + 4)).resolved → x ∈ (today S rho c W η).committee s := by
    intro x X hx
    have hx := (hx.elim id fun h => h.1 : (x, X) ∈ _)
    have := pool_committee c W η hc (simTraceAt_time_nonneg S rho hn hc.valid (j + 1))
      (simTraceAt_call_honest S rho hn hc.valid hℓp)
      (fun i hi => simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hi)) (s := s)
      (mem_voteViewList_fst.1 ((hv.all x X).1 hx)).1
    rwa [show rho.key (rho.ownKey x) = x from rho.key.apply_symm_apply x] at this
  have hlk := locks_move (m' := { (run S rho hn c W η on).state p (4 * s + 4) with
      locks := (protocol S rho hn c W η on).keeper.move
        ((run S rho hn c W η on).state p (4 * s + 4)).locks
        ((run S rho hn c W η on).state p (4 * s + 4)).limits s
        (((run S rho hn c W η on).state p (4 * s + 4)).had s 4 (4 * s + 4)) }) hs
    (A.later (T' := 4 * s + 5) (by omega) (by omega)).locks
    (locks_in hc (ht1.le.trans (time_le (by omega)))) hslot hv hr
    (committee_size c W η hc s) hcomm rfl rfl
  have hhead := proposer_head (n := { (simTraceAt S rho hn).state (rho.ownKey p) (j + 1) with
      ac := { ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1)).ac with
        locks := unlock (params (E := E) S hn)
          ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1)).ac.locks
          ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1)).fg.toFrame (time E (4 * s + 4)) s
            (View.ofLists (voteViewList ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1)).ac
              ((simTraceAt S rho hn).state (rho.ownKey p) (j + 1)).fg.toFrame s ⊤)) } })
    (m := { (run S rho hn c W η on).state p (4 * s + 4) with
      locks := (protocol S rho hn c W η on).keeper.move
        ((run S rho hn c W η on).state p (4 * s + 4)).locks
        ((run S rho hn c W η on).state p (4 * s + 4)).limits s
        (((run S rho hn c W η on).state p (4 * s + 4)).had s 4 (4 * s + 4)) })
    (T := 4 * s + 5) hs hlk.2.1 hlk.1 (by omega) hslot hv hr hsl
  have hQp : Q.parent = ⟨d.head.root⟩ := by
    rw [hQ, q3, hmk]
    rfl
  have hup := call_up S rho hn ⟨hc.valid, hc.signed⟩ ⟨_, hℓp⟩
  rw [ht1] at hup
  refine ⟨up_back (d := 4) (fun t h => ((messages S rho hn).sleeps c W η hc p t h).2) hup hsince,
    ⟨by rw [hQb]; exact hQ, by rw [hQb]; exact q1.trans hBs, ?_, hvotes, ?_⟩,
      (own_eq hc hB hpos ht).trans (by rw [hQb])⟩
  · have hval := textValid (hn := hn) hc
    rw [hQb, hQ]
    refine (hval.proposes _ fun h => ?_).2
    have h1 := hval.genesis.2
    have h1 : (text S rho hn).slot ⟨S.genesisRoot⟩ = 0 := h1
    rw [show (⟨S.genesisRoot⟩ : Name S rho hn) = ⟨B.root⟩ from h.symm, q1, hBs] at h1
    omega
  · rw [hvotes]
    refine (hhead Q.parent).2 (hQp.trans ?_)
    exact congrArg (fun d => (⟨d.head.root⟩ : Name S rho hn)) hdd

end Votes

/-! ## The run -/

/-- **A run of today's engine follows the rules of nodes**, whatever its quorum rule, if no
signature is forged and no two observed headers have one digest. -/
theorem engineFollows [Ordered S rho hn] (hc : Faithful S rho on) {c W η : Time}
    (hW : 4 * E.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * E.ΔAC ≤ η) : (run S rho hn c W η on).Follows :=
  have hM := messages S rho hn (on := on)
  have hW' : 0 ≤ W := by linarith [E.ΔAC_pos]
  { start := fun v h => Name.ext (votes_start (hn := hn) hc hW' h)
    votes := fun s v h => votes hc hW' h
    proposes := fun s p Q h => proposes hc h
    signed := fun u _ t p h => signed hc h
    sleeps := hM.sleeps c W η hc
    genuine := fun v t s x X _ => hM.genuine c W η hc hW hη v t s x X
    unforged := hM.unforged c W η hc }

/-- **A run of today's engine is a run of nodes**, in every run that follows the rules, without a
forged signature and without two observed headers of one digest. -/
theorem engineRuns : EngineRuns S rho hn on := fun c W η hc hW hη =>
  let ⟨ho, hv⟩ := blocksValid hc
  ⟨ho, hv, engineFollows hc hW hη, committee_size c W η hc.toFaithful⟩

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.engineRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineRuns
end
