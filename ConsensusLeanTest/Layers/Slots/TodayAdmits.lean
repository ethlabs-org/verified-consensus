module
public import ConsensusLeanTest.Layers.Slots.TodayProof
import ConsensusLeanTest.Layers.Slots.MapProof
import ConsensusLean.Lemmas.Model.Invented
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Core
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.VoteForwardQueue
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A vote that arrives is admitted, today

`today_admits`, the clause `Sends.admits` for today's engine. A node that sends or gets a vote
between the start of the vote's slot and the count processes it at a cut of today's trace
(`received_vote_processAt`, `released_vote_cast`), and then has it in its pool, or two votes of
that validator (`AC.held_of_processAt`). An awake node does not restart before the count
(`no_restart_awake`), so its pool keeps the vote until then (`prefix_pool_le`). -/

namespace Consensus.Layers.Slots

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E) (c W η : Time)

/-- An event at a time is before the last cut of every later time. -/
theorem lt_endCut {i : Nat} {e : Event V (Today.Message S E)} (he : rho.events[i]? = some e)
    {D : Time} (hD : e.time ≤ D) : i < (reads rho).endCut D :=
  Nat.le_findGreatest (P := fun j => rho.cutTime j ≤ D)
    (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp he).1)
    (by simp only [Run.cutTime, he]; exact hD)

/-- **A node that stays awake does not restart** after an event of its own in the slot that is not
a restart, up to a cut before it may fall asleep. -/
theorem no_restart_awake (hs : rho.StructuralValid) {s d : Nat} {v : V}
    (hva : v ∈ (today S rho c W η).up s d) {a I : Nat} (hI : I ≤ rho.events.length)
    (hcut : rho.cutTime I ≤ (today S rho c W η).time s d)
    {ev : Event V (Today.Message S E)} (hev : rho.events[a]? = some ev) (hph : ev.phase ≠ 0)
    (h0 : (today S rho c W η).time s 0 ≤ ev.time) :
    ∀ j, a ≤ j → j < I → ∀ t, rho.events[j]? ≠ some (.restart v t) := by
  intro j haj hjI t hej
  have hja : a < j := by
    rcases Nat.lt_or_eq_of_le haj with h | rfl
    · exact h
    · cases Option.some.inj (hev.symm.trans hej)
      exact absurd rfl hph
  have ht1 : ev.time < t := by
    rcases Simulation.keyLe_of_lt S rho hs hev hej hja with h | ⟨-, h⟩
    · exact h
    · exact absurd (Nat.le_zero.1 h) hph
  have htI : t ≤ (today S rho c W η).time s d := (Run.time_le_cutTime hs hI hjI hej).trans hcut
  have ht2 : ev.time ≤ t - 1 := Int.le_sub_one_of_lt ht1
  obtain ⟨-, -, hw⟩ := hs.restart_at_wake v t (List.mem_of_getElem? hej)
  have h : E.awake v (t - 1) = true := hva.2 (t - 1) (by linarith) (by linarith)
  rw [hw] at h
  cases h

variable (hn : 1 ≤ Fintype.card V)

/-- The state of the prefix of today's trace at an engine cut is the engine's state there. -/
theorem prefix_state (hv : rho.ExecutionValid) {v : V} {J I : Nat} (hJI : J ≤ I)
    (hI : I ≤ rho.events.length) (hvh : v ∉ rho.faultyAt (rho.cutTime I)) :
    ((simTraceAt S rho hn).projAC.upTo (rho.cutTime I)).state (rho.ownKey v)
      (cutMap S rho hn J) = (Simulation.stateAt S rho hn v J).node.ac := by
  have hpref := (simTraceAt_goldilocksRun S rho hn hv).upTo
    (cutTime_nonneg S rho hv.toStructuralValid I)
  rw [← RunTrace.upTo_projAC, Compose.projAC_state hpref.toLocalRun (mem_honest S rho hvh),
    upTo_state_cutMap S rho hn hv hJI hI,
    ← simTraceAt_state_all S rho hn hv.toStructuralValid v J (hJI.trans hI)]

/-- **A pool keeps its votes while the node does not restart**: the pool of the prefix of today's
trace at a cut is in the pool of the engine's state at a later cut. -/
theorem prefix_pool_le (hv : rho.ExecutionValid) {v : V} {I : Nat} (hI : I ≤ rho.events.length)
    (hvh : v ∉ rho.faultyAt (rho.cutTime I)) {a q : Nat} (haq : cutMap S rho hn a ≤ q)
    (hqI : q ≤ cutMap S rho hn I)
    (hnr : ∀ j, a ≤ j → j < I → ∀ t, rho.events[j]? ≠ some (.restart v t)) (σ : Nat) :
    (((simTraceAt S rho hn).projAC.upTo (rho.cutTime I)).state (rho.ownKey v) q).pool σ ⊆
      (Simulation.stateAt S rho hn v I).node.ac.pool σ := by
  have hpref := (simTraceAt_goldilocksRun S rho hn hv).upTo
    (cutTime_nonneg S rho hv.toStructuralValid I)
  have hkey : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
  have h := Compose.pool_mono hpref (mem_honest S rho hvh) hqI (fun r hqr hrI hr => by
    have hr' := ((RunTrace.upTo_restartAt _).mp hr).2
    rw [simTraceAt_eq] at hr'
    exact simTrace_noRestart_between S rho hn (a := a) (b := I)
      (fun j haj hjI t => by rw [hkey]; exact hnr j haj hjI t) (haq.trans hqr) hrI hr') σ
  rw [RunTrace.upTo_projAC, prefix_state S rho hn hv (le_refl I) hI hvh] at h
  exact h

/-- A pool of an honest node holds only votes of its slot. -/
theorem pool_slot_eq (hv : rho.ExecutionValid) (hcoll : ¬ rho.HashCollision) {v : V} {I : Nat}
    (hI : I ≤ rho.events.length) (hvh : v ∉ rho.faultyAt (rho.cutTime I)) (σ : Nat) :
    ∀ w ∈ (Simulation.stateAt S rho hn v I).node.ac.pool σ, w.slot = σ := by
  have hacr := Compose.Growing.acRun_upTo (simTraceAt_goldilocksRun S rho hn hv)
    (noCollRun_simTraceAt S rho hn hv.toStructuralValid hcoll)
    (cutTime_nonneg S rho hv.toStructuralValid I)
  have h := AC.state_pool_slot _ hacr.localRun hacr.vstart (mem_honest S rho hvh)
    (cutMap S rho hn I) σ
  rw [prefix_state S rho hn hv (le_refl I) hI hvh] at h
  exact h

/-- **A vote that a node processes in its window is in its pool as long as the node stays awake**,
up to the count, or two votes of its validator are. -/
theorem held_of_process (hv : rho.ExecutionValid) (hcoll : ¬ rho.HashCollision) {s d : Nat}
    (h6 : d ≤ 6) {v : V}
    (hva : v ∈ (today S rho c W η).up s d) {I : Nat} (hI : I ≤ rho.events.length)
    (hcut : rho.cutTime I ≤ (today S rho c W η).time s d - 1) {a k : Nat}
    {ev : Event V (Today.Message S E)} (hev : rho.events[a]? = some ev) (hph : ev.phase ≠ 0)
    (haI : a < I) (hlo : cutMap S rho hn a ≤ k) (hhi : k < cutMap S rho hn (a + 1))
    (htk : (simTraceAt S rho hn).time k = ev.time)
    (h0 : (today S rho c W η).time s 0 ≤ ev.time) {m : AC.Vote (Fintype.card V)}
    (hms : m.slot = s)
    (hp : (simTraceAt S rho hn).projAC.ProcessAt (rho.ownKey v) k m) :
    m ∈ (Simulation.stateAt S rho hn v I).node.ac.pool s ∨
      m.val ∈ AC.equivocators {w | w ∈ (Simulation.stateAt S rho hn v I).node.ac.pool s} := by
  have hs := hv.toStructuralValid
  have hvh : v ∉ rho.faultyAt (rho.cutTime I) :=
    fun h => hva.1 (rho.faultyAt_mono (by linarith) h)
  have hd := cutTime_nonneg S rho hs I
  have hacr := Compose.Growing.acRun_upTo (simTraceAt_goldilocksRun S rho hn hv)
    (noCollRun_simTraceAt S rho hn hs hcoll) hd
  have hy := mem_honest S rho hvh
  have hevI := Run.time_le_cutTime hs hI haI hev
  have hu0 : (0 : Time) ≤ ev.time := ((today S rho c W η).time_nonneg s 0).trans h0
  have htk' : ((simTraceAt S rho hn).projAC.upTo (rho.cutTime I)).time k = ev.time := htk
  have h₂ : m.slot ≤ (S.params (pubOf E) hn).slot
      (((simTraceAt S rho hn).projAC.upTo (rho.cutTime I)).time k) := by
    rw [htk', hms]
    have := (ProtocolBlocks.ts_le_iff_le_slot (S.params (pubOf E) hn) hu0 (s : Int)).1
      (by rw [ts_eq_time S rho c W η hn]; exact h0)
    exact_mod_cast this
  have h₁ : (((S.params (pubOf E) hn).slot
      (((simTraceAt S rho hn).projAC.upTo (rho.cutTime I)).time k) : Nat) : Int) - 1 ≤ m.slot := by
    rw [htk', hms]
    by_contra hlt
    have h2 : ((s + 2 : Nat) : Int) ≤ (S.params (pubOf E) hn).slot ev.time := by
      push_cast
      omega
    have h3 := (ProtocolBlocks.ts_le_iff_le_slot (S.params (pubOf E) hn) hu0 _).2 h2
    rw [ts_eq_time S rho c W η hn, (today S rho c W η).time_next, (today S rho c W η).time_next]
      at h3
    have := (today S rho c W η).time_mono s (show 6 ≤ 0 + 4 + 4 by omega)
    have := (today S rho c W η).time_mono s h6
    linarith
  have hsub := prefix_pool_le S rho hn hv hI hvh (hlo.trans (Nat.le_succ k))
    ((Nat.succ_le_of_lt hhi).trans (cutMap_mono S rho hn (Nat.succ_le_of_lt haI)))
    (no_restart_awake S rho c W η hs hva hI (by linarith) hev hph h0) m.slot
  rw [hms] at hsub
  have held := AC.held_of_processAt hacr.localRun hy
    (ACTrace.upTo_processAt.2 ⟨htk ▸ hevI, hp⟩) h₁ h₂
  rw [hms] at held
  exact held.imp (fun h => hsub h) fun h => AC.equivocators_mono (fun w hw => hsub hw) h

/-- A cut at which a node casts a vote is not a cut of a restart of the node. -/
theorem cast_not_restart (hv : rho.ExecutionValid) {v : V} {a k : Nat} {t : Time}
    (hev : rho.events[a]? = some (.restart v t)) (hlo : cutMap S rho hn a ≤ k)
    (hhi : k < cutMap S rho hn (a + 1)) {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att _))}
    (hvote : AC.VoteAt (simTraceAt S rho hn).projAC (rho.ownKey v) k e) : False := by
  obtain ⟨hg, hlen⟩ := (simTraceAt_simulates S rho hn hv).restart v a t hev
  have hcs : (Node.exec (runProposer S rho hn) (digestOf S rho) (rho.ownKey v)
      ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn a)) t .restart).2 =
      [(Node.acCall (rho.ownKey v) ((simTraceAt S rho hn).state (rho.ownKey v)
        (cutMap S rho hn a)) t .restart).2] := rfl
  rw [hcs] at hlen
  obtain rfl : k = cutMap S rho hn a := by
    simp only [List.length_singleton] at hlen
    omega
  obtain ⟨-, hk, -⟩ := hg
  have h0 := (hk 0 (by rw [hcs]; exact Nat.one_pos)).2.2.2.2
  obtain ⟨ℓ, hcall, hemit⟩ := hvote
  have hl := (Compose.projAC_callAt.1 hcall).2
  rw [Nat.add_zero] at h0
  rw [h0] at hl
  cases Option.some.inj hl
  exact List.not_mem_nil hemit

omit hn in
/-- **`Sends.admits` today**: a vote that a node sends or gets between the start of its slot and
the count is admitted, if the node stays awake, unless two votes of that validator are admitted. -/
theorem today_admits (hv : rho.ExecutionValid) (hcoll : ¬ rho.HashCollision) (s d : Nat)
    (h6 : d ≤ 6) (v : V) (hva : v ∈ (today S rho c W η).up s d) (m : Today.Message S E)
    (x : V) (X : Nat) (t : Time) (hc : (today S rho c W η).carries m s x X)
    (h0 : (today S rho c W η).time s 0 ≤ t) (ht : t ≤ (today S rho c W η).time s d - 1)
    (hsr : (today S rho c W η).log.sent v m t ∨ (today S rho c W η).log.recv v m t) :
    (x, X) ∈ (today S rho c W η).seen v s d ∨
      x ∈ Chain.votedTwice ((today S rho c W η).seen v s d) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have hs := hv.toStructuralValid
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc := noCollRun_simTraceAt S rho hn hs hcoll
  have hD0 : (0 : Time) ≤ (today S rho c W η).time s d - 1 :=
    (((today S rho c W η).time_nonneg s 0).trans h0).trans ht
  have hcutD := cutTime_endCut_le S rho hD0
  have h66 := (today S rho c W η).time_mono s h6
  have hI : (reads rho).endCut ((today S rho c W η).time s d - 1) ≤ rho.events.length :=
    Nat.findGreatest_le _
  have hvh : v ∉ rho.faultyAt
      (rho.cutTime ((reads rho).endCut ((today S rho c W η).time s d - 1))) :=
    fun h => hva.1 (rho.faultyAt_mono (by linarith) h)
  have key : (⟨rho.ownKey x, s, X⟩ : AC.Vote (Fintype.card V)) ∈
      (Simulation.stateAt S rho hn v
        ((reads rho).endCut ((today S rho c W η).time s d - 1))).node.ac.pool s ∨
      rho.ownKey x ∈ AC.equivocators {w | w ∈ (Simulation.stateAt S rho hn v
        ((reads rho).endCut ((today S rho c W η).time s d - 1))).node.ac.pool s} := by
    rcases hsr with hsent | ⟨i, he⟩
    · rcases hc with rfl | ⟨k, τ, rfl⟩
      · have hsig : rho.signerOf (Today.ballot S rho s x X) = some v :=
          signer_of_releases (k := rho.ownKey x) (r := S.vote.voteRole s) rfl hsent
        have hxv : x = v := by
          have e : rho.signerOf (Today.ballot S rho s x X) = some (rho.key (rho.ownKey x)) := rfl
          have e2 : rho.key (rho.ownKey x) = x := rho.key.apply_symm_apply x
          rw [e, e2] at hsig
          exact Option.some.inj hsig
        subst hxv
        obtain ⟨k, e, hk, he, hkt, a, ev, hev, hnode, hlo, hhi, htk⟩ :=
          released_vote_cast S rho hn hv hsent
        obtain ⟨hhon, ℓ, hcall, hemit⟩ := Compose.Growing.hVoteAt_iff.1 hk
        have hspec := (Compose.Growing.castAt_spec_at hrun hnc hhon ⟨hcall, hemit⟩).2.1
        rw [he] at hspec
        have hev0 : (today S rho c W η).time s 0 ≤ ev.time := by
          rw [← htk, ← ts_eq_time S rho c W η hn]
          exact (ProtocolBlocks.ts_le_iff_le_slot _ (hrun.time_nonneg k) (s : Int)).2
            (by exact_mod_cast hspec.le)
        have hph : ev.phase ≠ 0 := by
          intro h0
          cases ev with
          | tick w u => cases h0
          | deliver w o u => cases h0
          | restart w u =>
            obtain rfl : w = x := hnode
            exact cast_not_restart S rho hn hv hev hlo hhi ⟨ℓ, hcall, hemit⟩
        exact held_of_process S rho c W η hn hv hcoll h6 hva hI (by linarith) hev hph
          (lt_endCut S rho hev (by rw [← htk]; linarith)) hlo hhi htk hev0
          (m := ⟨rho.ownKey x, s, X⟩) rfl ⟨ℓ, hcall, Or.inr ⟨e, hemit, he⟩⟩
      · obtain ⟨i, hsi, hrel⟩ := hsent
        obtain ⟨u, hs'⟩ := rho.signed_release_sender hrel rfl
        obtain ⟨hkv, -⟩ := sendsAt_node hsi hs'
        have hk : k = rho.ownKey v := by
          rw [hkv]
          exact (rho.key.symm_apply_apply k).symm
        subst hk
        have hpool := released_voteForward_pool S rho hn hs hsi ⟨rho.ownKey x, s, X⟩ hrel
        obtain ⟨ei, hei, rfl⟩ := sendsAt_event hsi
        have hph : ei.phase ≠ 0 := by
          rcases hsi with h | ⟨o, h⟩ <;> rw [hei] at h <;> rw [Option.some.inj h] <;>
            exact Nat.succ_ne_zero _
        have hiI := lt_endCut S rho hei ht
        rw [← prefix_state S rho hn hv (Nat.succ_le_of_lt hiI) hI hvh] at hpool
        exact Or.inl (prefix_pool_le S rho hn hv hI hvh (cutMap_mono S rho hn (Nat.le_succ i))
          (cutMap_mono S rho hn (Nat.succ_le_of_lt hiI))
          (no_restart_awake S rho c W η hs hva hI (by linarith) hei hph h0) s hpool)
    · obtain ⟨k, hlo, hhi, hp, htk⟩ := received_vote_processAt S rho hn hv he
        (m := ⟨rho.ownKey x, s, X⟩) (by
          rcases hc with rfl | ⟨k, τ, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨k, τ, rfl⟩)
      exact held_of_process S rho c W η hn hv hcoll h6 hva hI (by linarith) he (Nat.succ_ne_zero 1)
        (lt_endCut S rho he ht) hlo hhi htk h0 rfl hp
  rcases key with h | ⟨a, ha, b, hb, hab, hav, hbv⟩
  · refine Or.inl ⟨hn, ?_⟩
    rw [today_stateAt]
    exact h
  · have hsa := pool_slot_eq S rho hn hv hcoll hI hvh s a ha
    have hsb := pool_slot_eq S rho hn hv hcoll hI hvh s b hb
    obtain ⟨av, as, ah⟩ := a
    obtain ⟨bv, bs, bh⟩ := b
    obtain rfl : av = rho.ownKey x := hav
    obtain rfl : bv = rho.ownKey x := hbv
    obtain rfl : as = s := hsa
    obtain rfl : bs = as := hsb
    refine Or.inr ⟨ah, bh, ⟨hn, ?_⟩, ⟨hn, ?_⟩, fun h => hab (by rw [h])⟩
    · rw [today_stateAt]
      exact ha
    · rw [today_stateAt]
      exact hb

end Consensus.Layers.Slots
end
