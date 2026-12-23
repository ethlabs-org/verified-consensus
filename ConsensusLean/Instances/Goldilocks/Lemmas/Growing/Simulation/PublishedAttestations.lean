module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.PublishedVotes

public section

/-! # Attestation publication through an honest tick -/

namespace Consensus.Goldilocks.Simulation

open AsChainShape Blocks Shape Node
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- A tick's signed attestation is released at that tick when the release schedule allows it. -/
private theorem attest_cut_released (hv : rho.ExecutionValid) {i : Nat} {v : V} {t : Time}
    (he : rho.events[i]? = some (.tick v t))
    (hp : (S.params (pubOf E) hn).toParams.IsPublic t)
    (hrel : S.release (pubOf E) (rho.ownKey v) t = true) {C} {a : FG.Att (Fintype.card V)}
    (hc : Cut.fg (.attest C (some a)) ∈ (exec (runProposer S rho hn) (digestOf S rho)
      (rho.ownKey v) (stateAt S rho hn v i).node t
      (.tick (encodeTxs (Model.mempool rho.inbox v t)) (S.sign (pubOf E) (rho.ownKey v) t))).2) :
    attObj a ∈ rho.releasesAt i := by
  rw [attObj_eq_pollObj_of_val S rho (attest_val_of_mem_exec _ _ _ _ _ _ hc)]
  refine tick_body_released S rho hn (v := v) hv (event_honest_zero S rho hv he) he hp
    (List.mem_append_right _ ?_)
    (pollRole_selected_of_not_vote S rho (poll_selected S rho hv v) fun _ h => by cases h)
  rw [ite_eq_left hrel, attBodies_eq]
  exact List.mem_flatMap.mpr ⟨_, hc, List.mem_singleton_self _⟩

/-- A trace signing is a signing cut in the group of a public engine tick of its node, at the
signing's time. -/
theorem signAt_tick_cut_at {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hs : (simTraceAt S rho hn).SignAt y k a) :
    ∃ j t, rho.events[j]? = some (.tick (rho.key y) t) ∧
      (S.params (pubOf E) hn).toParams.IsPublic t ∧ (simTraceAt S rho hn).time k = t ∧ ∃ C,
        Cut.fg (.attest C (some a)) ∈ (exec (runProposer S rho hn) (digestOf S rho) y
          (stateAt S rho hn (rho.key y) j).node t
          (.tick (encodeTxs (Model.mempool rho.inbox (rho.key y) t))
            (S.sign (pubOf E) y t))).2 := by
  rw [simTraceAt_eq] at hs ⊢
  obtain ⟨src, hnode, hlab⟩ := hs
  have hl : (simTrace S rho hn).label k ≠ none := by rw [hlab]; simp
  obtain ⟨r, i, ev, -, he, -, -, hidx, hn', ht, -, hlab'⟩ := simTrace_cut_origin S rho hn hl
  have hrl : r.label = .fg (.attest src (some a)) := Option.some.inj (hlab'.symm.trans hlab)
  have hmem := List.mem_of_getElem? hidx
  have hkey : ev.node = rho.key y := key_of_ownKey S rho (hn'.symm.trans hnode)
  cases ev with
  | tick v t =>
    obtain rfl : v = rho.key y := hkey
    have hp : (S.params (pubOf E) hn).toParams.IsPublic t := by
      by_contra hp
      rw [eventCuts_tick_other S rho hn i (rho.key y) t he hp] at hmem
      obtain ⟨-, b, hb⟩ := tickTail_label S rho hn hmem
      rw [hb] at hrl; cases hrl
    have hEC := eventCuts_tick_public S rho hn i _ t he hp
    rw [hEC] at hmem
    replace hmem := (List.mem_append.mp hmem).resolve_right fun h => by
      obtain ⟨-, b, hb⟩ := tickTail_label S rho hn h
      rw [hb] at hrl; cases hrl
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hmem
    obtain ⟨-, -, -, -, hl'⟩ := getElem_groupRecs _ _ _ _ _ _ _ m hm
    refine ⟨i, t, he, hp, ht, src, ?_⟩
    rw [← hrl, hl', ownKey_key] at *
    simpa only [ownKey_key] using List.getElem_mem _
  | deliver v o t =>
    exfalso
    rw [eventCuts_deliver S rho hn i v o t he] at hmem
    obtain ⟨o', e, st', _, hce, kk, hk, hlabk, -⟩ :=
      mem_deliverRecs_exec _ _ _ _ _ _ _ _ _ hmem
    have hcut := List.getElem_mem hk
    rw [← hlabk, hrl] at hcut
    obtain ⟨x, rfl⟩ := Compose.signed_only_in_ticks _ _ _ st' t e src a hcut
    exact canonEvent_ne_tick hce x true rfl
  | restart v t =>
    exfalso
    rw [eventCuts_restart S rho hn i v t he] at hmem
    obtain ⟨kk, hk, rfl⟩ := List.getElem_of_mem hmem
    obtain ⟨-, -, -, -, hlabk⟩ := getElem_groupRecs _ _ _ _ _ _ _ kk hk
    have hk' := lt_of_lt_of_eq hk (length_groupRecs _ _ _ _ _ _ _)
    have hcut := List.getElem_mem hk'
    rw [← hlabk, hrl] at hcut
    obtain ⟨x, hx⟩ := Compose.signed_only_in_ticks _ _ _ _ t .restart src a hcut
    cases hx

/-- A trace signing is released at its actual engine tick, under growing faults, when the release
schedule allows release at the signing time. -/
theorem simTraceAt_att_released (hv : rho.ExecutionValid) :
    ∀ y k a, y ∈ honestKeysAt S rho ((simTraceAt S rho hn).time k) →
      (simTraceAt S rho hn).SignAt y k a →
      S.release (pubOf E) y ((simTraceAt S rho hn).time k) = true →
      ReleasedFrom S rho (rho.key y) (attObj a) ((simTraceAt S rho hn).time k) := by
  intro y k a _ hs hR
  obtain ⟨j, t, he, hp, ht, C, hc⟩ := signAt_tick_cut_at S rho hn hs
  rw [ht] at hR ⊢
  erw [releasedFrom_iff]
  exact ⟨j, Or.inl he, attest_cut_released S rho hn hv he hp (C := C)
    (by simpa only [ownKey_key] using hR) (by simpa only [ownKey_key] using hc)⟩

end Consensus.Goldilocks.Simulation
