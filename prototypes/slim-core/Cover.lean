import Gold
/-! # Every run covered today is covered by the new core

`cover`: every valid run of today's Goldilocks is, exactly, a valid run of the new core, with the same
events, objects and tokens. `sleepy_from`, `healthy_from`, `outage_from`: if today's regime holds on it,
so does the new one. -/
namespace Slim.Bridge
variable {V : Type} [Fintype V] [DecidableEq V] {O : Consensus.OutputSchema} {W : Slim.World V}
  {F : Consensus.Model.ProtocolFamily O} {X : Time} {hX : 0 < X}
  {io : (pub : Slim.Public) → Fin pub.n → Slim.Membership pub.n (F (pub.at X hX)).Role
    (F (pub.at X hX)).Body → Consensus.Model.VoteIO (F (pub.at X hX)).Token (F (pub.at X hX)).Role
      (F (pub.at X hX)).VoteData pub.n}

/-- One of today's events, as one of the new core. -/
def unevent {A : Type} : Consensus.Model.Event V A → Slim.Event V A
  | .tick v t => .tick v t
  | .deliver v o t => .deliver v o t
  | .restart v t => .restart v t

variable (rho : Slim.Run (family F X hX io) W) (T : Tokens rho)
  (hF : ∀ pub : Slim.Public, Redundant (F (pub.at X hX)))
include hF

/-- Today's schedule conditions are the new ones. -/
theorem scheduled_from (hv : T.old.StructuralValid) : rho.Scheduled := by
  have mem : ∀ {e}, e ∈ rho.events → event e ∈ T.old.events := fun h => List.mem_map_of_mem h
  have back : ∀ {e}, event e ∈ T.old.events → e ∈ rho.events := by
    intro e h
    obtain ⟨e', h', he⟩ := List.mem_map.1 h
    have : e' = e := by cases e <;> cases e' <;> cases he <;> rfl
    exact this ▸ h'
  refine ⟨hv.horizon_nonneg, ?_, List.Nodup.of_map _ hv.nodup, ?_, ?_, ?_, ?_, ?_⟩
  · refine (List.pairwise_map.1 hv.sorted).imp ?_
    intro a b h; cases a <;> cases b <;> exact h
  · intro e he; have := hv.in_horizon _ (mem he); cases e <;> exact this
  · intro e he; have := hv.honest_only _ (mem he); cases e <;> exact this
  · intro e he
    cases e with
    | tick v t => exact hv.tick_awake v t (mem he)
    | deliver v o t => exact hv.deliver_awake v o t (mem he)
    | restart v t => exact (hv.restart_at_wake v t (mem he)).2.1
  · intro v t h0 h1 h2 h3; exact back (e := .tick v t) (hv.tick_total v t h0 h1 h2 h3)
  · intro v t h0 h1 h2
    exact ⟨fun h => hv.restart_at_wake v t (mem h),
      fun h => back (e := .restart v t) (hv.wake_restart v t h.1 h1 h2 h.2)⟩

/-- A valid execution of today's model is a valid run of the new core. -/
theorem valid_from (hv : T.old.ExecutionValid) : rho.Valid := by
  have hs := scheduled_from rho T hF (Consensus.Model.Run.executionValid_iff_structuralValid _ |>.1 hv).1
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro i w o t he o' ho' u hu hh
    have hi : T.old.events[i]? = some (.deliver w o t) := by rw [event_get rho T, he]; rfl
    obtain ⟨j, t', hj, hsend, hrel⟩ := hv.unforgeable i w o t hi o' ho' u hu hh
    rw [← sentAt_eq rho T hF hs] at hrel
    have get : ∀ e', T.old.events[j]? = some e' → ∃ e, rho.events[j]? = some e ∧ event e = e' := by
      intro e' h
      rw [event_get rho T] at h
      exact Option.map_eq_some_iff.1 h
    rcases hsend with h | ⟨p, h⟩
    · obtain ⟨e, h1, h2⟩ := get _ h
      refine ⟨j, e, hj, h1, ?_, hrel⟩; cases e <;> cases h2; rfl
    · obtain ⟨e, h1, h2⟩ := get _ h
      refine ⟨j, e, hj, h1, ?_, hrel⟩; cases e <;> cases h2; rfl
  · intro w o t he o' ho' hb k r ha
    obtain ⟨i, hi⟩ := (received_iff rho T w o t).1 he
    exact hv.credentials.2 i w o t hi o' ho' k r ha hb
  · intro r
    have key : ∀ q : Consensus.Model.SelSpec (Fintype.card V),
        q.Admits (rho.sel r) → (selSpec q).Admits (rho.sel r) := by
      intro q; cases q <;> exact id
    exact key _ (hv.selValid r)

variable (hs : rho.Scheduled) (LO : Consensus.Model.Leaders F) (K : Consensus.Advert)
include hs

theorem arrives_from {C : rho.Object → Prop} {D g cut : Time}
    (h : Slim.Checks.Owed T.old.point T.old.log C (fun a => max a g + D - 1) cut) :
    rho.Arrives C D g cut := by
  intro v m t hsent hv hC w a hta d hcut hhor hw haw
  exact (holds_iff rho T hF hs w m _).2
    (h v m t ((sent_iff rho T hF hs v m t).1 hsent) hv hC w a hta hcut hhor hw haw)

theorem sync_from {g : Time} (h : T.old.log.PSync T.old.point g) : rho.SyncAfter g W.horizon :=
  ⟨arrives_from rho T hF hs h.msgs, h.txs⟩

theorem sleepy_from [Nonempty V] (h : Consensus.Sleepy LO K T.old) :
    Slim.Sleepy (lead LO) (advert K) rho := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [Slim.Checks.sleepy_iff] at h2
  rw [Slim.Checks.committee_iff] at h3
  refine ⟨sync_from rho T hF hs h1, fun t h0 ht => ⟨?_, ?_⟩⟩
  · exact (majority_iff rho T _ _ _ _ (fun _ => Finset.univ) t).2 (h2 t h0 ht)
  · have := (majority_iff rho T _ _ _ _ (Consensus.committee LO T.old) t).2 (h3 t h0 ht)
    rw [← committee_eq rho T LO] at this
    exact this

theorem healthy_from (g : Time) (h : Consensus.Healthy LO K T.old g) :
    Slim.Healthy (lead LO) (advert K) rho g := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  refine ⟨sync_from rho T hF hs h1, ?_, h2, fun t h0 ht => ⟨fun v hv => h3 v t h0 ht hv, fun hne => ?_⟩⟩
  · exact arrives_from rho T hF hs
      (Slim.Checks.healthy_slow T.old.point T.old.log g (K.params.fgDelay : Nat) h4 h1.fgAtts)
  · rw [committee_eq rho T LO] at hne ⊢
    exact h5 t h0 ht hne

theorem outage_from [Nonempty V] (A b₀ b₁ : Time) (h : Consensus.Outage LO K T.old A b₀ b₁) :
    Slim.Outage (lead LO) (advert K) rho A b₀ b₁ := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  rw [Slim.Checks.population_iff] at h4
  have hm : ∀ a : Time, 0 ≤ a → max a 0 = a := fun a ha => max_eq_left ha
  refine ⟨h1, ⟨arrives_from rho T hF hs ?_, ?_⟩, sync_from rho T hF hs h3, fun t h0 ht => ⟨?_, ?_⟩⟩
  · intro v m t h6 h7 h8 w a h9
    have := h2.msgs v m t h6 h7 h8 w a h9
    simp only [hm a ((sent_nonneg rho T hF hs h6).trans h9)]; exact this
  · intro u x τ h0 h6 h7 h8 w a h9
    have := h2.txs u x τ h0 h6 h7 h8 w a h9
    simp only [hm a (h0.trans h9)]; exact this
  · exact (majority_iff rho T _ _ _ _ (fun _ => Finset.univ) t).2 (h4 t h0 ht)
  · intro δ h6 h7
    have h8 := h5 δ h6 h7
    rw [Slim.Checks.committee_iff] at h8
    have := (majority_iff rho T _ _ _ _ (fun t => Consensus.committee LO T.old (max 0 (t - δ))) t).2
      (h8 t h0 ht)
    rw [← committee_eq rho T LO] at this
    exact this
end Slim.Bridge

namespace Slim.Gold
open Consensus.Goldilocks Consensus.Goldilocks.AsChainShape Slim.Bridge

/-- The world of one of today's runs. -/
abbrev worldOf {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Consensus.Env V}
    (r : Consensus.Model.Run (goldilocksFamily (plain S)) E) : Slim.World V :=
  ⟨E.ΔAC, E.ΔAC_pos, E.awake, r.faultyAt, r.faultyAt_mono, r.horizon, r.submit⟩

/-- One of today's runs, on the new core. Its proof for a vote is today's token for that vote. -/
noncomputable abbrev runOf {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Consensus.Env V}
    (r : Consensus.Model.Run (goldilocksFamily (plain S)) E) :
    Slim.Run (family (goldilocksFamily (plain S)) E.ΔFG E.ΔFG_pos (io S _ _)) (worldOf r) where
  events := r.events.map unevent
  key := r.key
  sel := r.sel
  proof role k b := match b with
    | .vote d _ => r.issue (k, role, d)
    | _ => (0 : Nat)
  relay := r.relay
  hash := r.hash

/-- **Every valid run of today's Goldilocks is, exactly, a valid run of the new core.** -/
theorem cover {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Consensus.Env V}
    (r : Consensus.Model.Run (goldilocksFamily (plain S)) E) (hv : r.ExecutionValid) :
    (tokensOf S (runOf r)).old = r ∧ (runOf r).Valid := by
  have heq : (tokensOf S (runOf r)).old = r := by
    have hev : (r.events.map unevent).map event = r.events := by
      rw [List.map_map]
      exact (List.map_congr_left fun e _ => by cases e <;> rfl).trans (List.map_id _)
    have hver : (tokensOf S (runOf r)).verify = r.verify := by
      funext ⟨k, role, d⟩ z
      exact Bool.eq_iff_iff.2 (((tokensOf S (runOf r)).sound k role d z).trans
        (hv.credentials.1 k role d z).symm)
    obtain ⟨a, b, c, ev, k, s, su, re, h, i, ve⟩ := r
    change Consensus.Model.Run.mk a b c ((ev.map unevent).map event) k s su re h i _ = _
    congr 1
  exact ⟨heq, valid_from _ (tokensOf S (runOf r)) (redundant S _ _) (heq.symm ▸ hv)⟩
end Slim.Gold
#print axioms Slim.Gold.cover
#print axioms Slim.Bridge.sleepy_from
#print axioms Slim.Bridge.healthy_from
#print axioms Slim.Bridge.outage_from
