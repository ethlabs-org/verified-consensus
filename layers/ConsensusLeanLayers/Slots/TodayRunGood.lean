module
public import ConsensusLeanLayers.Slots.TodayRunSwitch
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.TodayRooted
import ConsensusLeanLayers.Slots.TodayRunCalls
import ConsensusLeanLayers.Slots.TodayRunSteps
import ConsensusLean.Lemmas.Model.Invented
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A good slot of the world is a good slot of the run

`goodRead`, the proof of `GoodRead`, and `goodReadWith` for what early confirmations add to it.

* **Who is up** (`upTo_eq`). A node that sleeps for a moment between two ticks restarts before the
  second, and the restart is a call. A node that stays awake does not restart.
* **What a node has when it acts** (`reads_world`). The world reads the engine's node at the end of
  the time before the tick. By `agree_pre` the node here has the same votes and blocks then, and
  acting changes neither. A root of a node lies below a block by name only if the block extends it
  (`rooted_of_below`).
* **What it passed on** (`vote_sent`, `block_sent`). All that a node has came in a call (`From`),
  and the engine's node sent it on in the event of that call. So `World.Good.sent` gives the relay
  of the chain, also from a node that voted early and may be asleep by now. Of a vote that the node
  refused it sent two others of the same sender. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ## The nodes that are up -/

/-- Only a restart is the call of a restart. -/
theorem restart_of_callsOf {v : V} {k : Nat}
    (hk : (simTraceAt S rho hn).node k = rho.ownKey v)
    (h : TodayCalls.Call.restart ∈ callsOf S rho hn k) :
    (simTraceAt S rho hn).RestartAt (rho.ownKey v) k := by
  unfold callsOf at h
  split at h
  · split_ifs at h
    · cases List.mem_singleton.1 h
    · cases h
  · rename_i ℓ hl
    rcases List.mem_append.1 h with h | h
    · split at h
      · rename_i hr
        exact ⟨ℓ, ⟨hk, hl⟩, hr⟩
      · cases List.mem_singleton.1 h
      · cases h
    · obtain ⟨e, -, he⟩ := List.mem_map.1 h
      cases he
  · cases h

/-- A node that is awake at the tick before and until `t` does not restart in between. -/
theorem no_restart (hc : Faithful S rho on) {v : V} {k : Nat} {t : Time}
    (hr : (simTraceAt S rho hn).RestartAt (rho.ownKey v) k) (h0 : 0 ≤ t)
    (ht : t < (simTraceAt S rho hn).time k)
    (ha : ∀ u, t ≤ u → u < (simTraceAt S rho hn).time k → E.awake v u = true) : False := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hkey : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
  obtain ⟨ℓ, hℓ, -⟩ := id hr
  obtain ⟨hh, -, hz⟩ := call_up S rho hn hv ⟨_, hℓ⟩
  obtain ⟨u, hu0, hu, hsl, hj⟩ := simTraceAt_sleep_of_restart S rho hn hc.valid _ k
    (honest_key S rho hh) hr
  have aw : ∀ {u}, t ≤ u → u < (simTraceAt S rho hn).time k →
      (simTraceAt S rho hn).awake (rho.ownKey v) u := fun h1 h2 =>
    (simTraceAt_awake_bounds S rho hn _ _).2 ⟨by rw [hkey]; exact ha _ h1 h2, h0.trans h1,
      h2.le.trans hz⟩
  rcases le_or_gt t u with h | h
  · exact hsl (aw h hu)
  obtain ⟨k', ⟨ℓ', hℓ', -⟩, h1, h2⟩ := simTraceAt_restart_at_wake S rho hn hc.valid _ u t
    (honest_key S rho fun hf => hh (rho.point.faultyAt_mono ht.le hf)) hu0 h hsl (aw le_rfl ht)
  refine absurd (hj k' ?_ ⟨_, hℓ'⟩) (not_lt.2 h1.le)
  by_contra hle
  exact absurd (simTraceAt_time_mono S rho hn hc.valid (not_lt.1 hle)) (not_le.2 (h2.trans_lt ht))

/-- **The same nodes are up.** -/
theorem upTo_eq [Ordered S rho hn] (c W η : Time) (hc : Faithful S rho on) {s d : Nat}
    (hz : (today S rho c W η).time s d ≤ rho.horizon) :
    (run S rho hn c W η on).upTo s d = (today S rho c W η).up s d := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  change time E (4 * s + d) ≤ rho.horizon at hz
  ext v
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(h1 (4 * s + d) (by omega) le_rfl).1, fun u hu0 hu1 => ?_⟩
    change time E (4 * s + 0) ≤ u at hu0
    change u ≤ time E (4 * s + d) at hu1
    by_contra hsl
    have hu : 0 ≤ u := (time_nonneg _).trans hu0
    obtain ⟨T, hT⟩ := exists_within (E := E) hu
    obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := by
      refine ⟨T - 1, (Nat.succ_pred_eq_of_ne_zero ?_).symm⟩
      rintro rfl
      have := hT.2
      unfold time at this
      simp at this
      exact absurd hu (not_le.2 this)
    have t1 : time E T ≤ u := time_step (E := E) T ▸ hT.1
    have t2 := time_lt (hu0.trans_lt hT.2)
    have t3 : T < 4 * s + d := by
      by_contra h
      rcases (not_lt.1 h).lt_or_eq with h | rfl
      · have := time_lt_succ (E := E) (4 * s + d)
        have := time_le (E := E) (Nat.succ_le_of_lt h)
        linarith
      · exact hsl (le_antisymm hu1 t1 ▸ (h1 _ (by omega) le_rfl).2.1)
    obtain ⟨hh, ha, hz'⟩ := h1 (T + 1) (by omega) (by omega)
    have hkey : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
    obtain ⟨k, hr, k1, k2⟩ := simTraceAt_restart_at_wake S rho hn hc.valid _ u (time E (T + 1))
      (honest_key S rho hh) hu hT.2 (fun h => hsl (by
        have := ((simTraceAt_awake_bounds S rho hn _ _).1 h).1
        rwa [hkey] at this))
      ((simTraceAt_awake_bounds S rho hn _ _).2 ⟨by rw [hkey]; exact ha, time_nonneg _, hz'⟩)
    obtain ⟨ℓ, hℓ, -⟩ := id hr
    obtain ⟨l, hl⟩ := callsOf_restart S rho hn hr
    refine h2 (T + 1) (by omega) (by omega) ((mem_calls S rho hn).2
      ⟨k, lt_cuts S rho hn (by rw [hℓ.2]; exact nofun), ⟨hℓ.1, ?_⟩, by rw [hl]; exact .head _⟩)
    rw [ite_eq_left hr, time_step]
    exact ⟨t1.trans_lt k1, k2⟩
  · rintro ⟨hh, ha⟩
    refine ⟨fun t h1 h2 => ⟨fun hf => hh (rho.point.faultyAt_mono (time_le h2) hf),
      ha _ (time_le (E := E) h1) (time_le (E := E) h2), (time_le h2).trans hz⟩, fun t h1 h2 h => ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨k, -, hin, hk⟩ := (mem_calls S rho hn).1 h
    have hr := restart_of_callsOf hin.1 hk
    have h3 := hin.2
    rw [ite_eq_left hr, time_step] at h3
    exact no_restart hc hr (time_nonneg t) h3.1 fun u hu1 hu2 =>
      ha u ((time_le (E := E) (by omega : 4 * s + 0 ≤ t)).trans hu1)
        (hu2.le.trans (h3.2.trans (time_le h2)))

/-! ## Where votes and blocks come from -/

section Source

variable [Ordered S rho hn] {c W η : Time} {v : V}

/-- **All that a state has came in a call** of one of the first `T` steps, and a vote came while its
slot was this one or the last. Only genesis was there from the start. -/
private structure From (r : TodayCalls.Run (protocol S rho hn c W η on)) (v : V) (T : Nat)
    (m : TodayCalls.State (protocol S rho hn c W η on)) : Prop where
  votes : ∀ s x X T', ((x, X), T') ∈ m.votes s → ∃ t < T, .vote s x X ∈ r.step v t ∧
    (s = t / 4 ∨ s + 1 = t / 4)
  bot : ⊥ ∈ m.known.chains
  chains : ∀ b ∈ m.known.chains, b = ⊥ ∨ ∃ t < T, .block b ∈ r.step v t

variable {r : TodayCalls.Run (protocol S rho hn c W η on)} {T : Nat}
  {m : TodayCalls.State (protocol S rho hn c W η on)}

private theorem From.early (h : From r v T m) (T' : Nat) : From r v T (m.tryEarly T') := by
  obtain ⟨u, l, e⟩ := tryEarly_eq m T'
  rw [e]
  exact ⟨h.votes, h.bot, h.chains⟩

private theorem From.later (h : From r v T m) {T' : Nat} (hT : T ≤ T') : From r v T' m :=
  ⟨fun s x X i hi => (h.votes s x X i hi).imp fun _ h => ⟨h.1.trans_le hT, h.2⟩, h.bot,
    fun b hb => (h.chains b hb).imp_right fun h => h.imp fun _ h => ⟨h.1.trans_le hT, h.2⟩⟩

private theorem From.take (h : From r v (T + 1) m) {d : TodayCalls.Call V (Name S rho hn)}
    (hd : d ∈ r.step v T) : From r v (T + 1) (m.take (T + 1) d) := by
  classical
  unfold TodayCalls.State.take
  cases d with
  | restart => exact ⟨fun _ _ _ _ h => absurd h (Set.notMem_empty _), h.bot, h.chains⟩
  | block b =>
    dsimp only
    split_ifs
    · exact h
    apply From.early
    refine ⟨h.votes, ?_, fun a ha => ?_⟩
    · exact (learn_grows _ m.known b).1 ▸ Set.mem_insert_of_mem _ h.bot
    · have ha : a ∈ insert b m.known.chains := (learn_grows _ m.known b).1 ▸ ha
      rcases ha with rfl | ha
      · exact .inr ⟨T, T.lt_succ_self, hd⟩
      · exact h.chains a ha
  | vote s x X =>
    dsimp only
    split_ifs with hs
    swap
    · exact h.early _
    apply From.early
    refine ⟨fun s' y Y i hi => ?_, h.bot, h.chains⟩
    dsimp only at hi
    by_cases e : s' = s
    · subst e
      rw [Function.update_self] at hi
      rcases hi with hi | hi
      · cases hi
        exact ⟨T, T.lt_succ_self, hd, hs.1⟩
      · exact h.votes _ y Y i hi
    · rw [Function.update_of_ne e] at hi
      exact h.votes _ y Y i hi

private theorem From.foldl (l : List (TodayCalls.Call V (Name S rho hn)))
    (hl : ∀ d ∈ l, d ∈ r.step v T) : ∀ {m}, From r v (T + 1) m →
      From r v (T + 1) (l.foldl (TodayCalls.State.take (T + 1)) m) := by
  induction l with
  | nil => exact fun h => h
  | cons d l ih => exact fun h => ih (fun d h => hl d (.tail _ h)) (h.take (hl d (.head _)))

private theorem from_state : ∀ T, From r v T (r.state v T)
  | 0 => ⟨fun _ _ _ _ h => absurd h (Set.notMem_empty _), rfl, fun _ h => .inl h⟩
  | T + 1 => by
    have h := From.foldl _ (fun _ h => h) ((from_state T).later T.le_succ)
    unfold TodayCalls.Run.state
    dsimp only
    split_ifs
    · obtain ⟨u, l, q, e⟩ := act_eq
        ((r.step v T).foldl (TodayCalls.State.take (T + 1)) (r.state v T)) (T + 1)
      rw [e]
      exact ⟨h.votes, h.bot, h.chains⟩
    · exact h

private theorem from_at (s d : Nat) : From r v (4 * s + d) (r.at v (4 * s + d)) := by
  unfold TodayCalls.Run.at
  split_ifs with h
  swap
  · exact from_state _
  obtain ⟨T, e⟩ : ∃ T, T = (4 * s + d) / 4 - 1 := ⟨_, rfl⟩
  have e' : 4 * s + d = 4 * T + 4 + 1 := by omega
  rw [← e, e']
  unfold TodayCalls.Run.voting
  split_ifs
  · exact ((from_state _).later (Nat.le_succ _)).foldl _ fun d h => List.mem_of_mem_take h
  · exact from_state _

/-- Node `v` sent the vote of `x` for `X` by time `t`, while it was honest. -/
private def Sent (S : Setup) (rho : Run (compiled (goldilocks S)) E) (c W η : Time) (v : V)
    (t : Time) (s : Nat) (x : V) (X : Nat) : Prop :=
  ∃ m, ∃ t₀ ≤ t, (today S rho c W η).carries m s x X ∧ (today S rho c W η).log.sent v m t₀ ∧
    rho.point.HonestAt v t₀

omit [Ordered S rho hn] in
/-- **A vote that a node processes** while its slot was this one or the last, the node has sent, or
two others of the same sender. -/
private theorem processed (hc : Faithful S rho on) {k s : Nat} {x : V} {X : Nat}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ)) (hr : ℓ.call ≠ .restart)
    (hm : ℓ.call = .message ⟨rho.ownKey x, s, X⟩ ∨ ∃ e ∈ ℓ.emits, e.msg = ⟨rho.ownKey x, s, X⟩)
    (hs : s = (params (E := E) S hn).slot ((simTraceAt S rho hn).time k) ∨
      s + 1 = (params (E := E) S hn).slot ((simTraceAt S rho hn).time k)) :
    Sent S rho c W η v ((simTraceAt S rho hn).time k) s x X ∨
      ∃ Y Z, Y ≠ Z ∧ Sent S rho c W η v ((simTraceAt S rho hn).time k) s x Y ∧
        Sent S rho c W η v ((simTraceAt S rho hn).time k) s x Z := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  obtain ⟨hh, -, -⟩ := call_up S rho hn hv ⟨_, hℓ⟩
  obtain ⟨-, a, ev, -, hev, hlo, hhi, -, -, htime, -, -⟩ := simTrace_cut_origin S rho hn (k := k)
    (by rw [← simTraceAt_eq, hℓ.2]; exact nofun)
  rw [← simTraceAt_eq] at htime
  have hI : a + 1 ≤ rho.events.length := (List.getElem?_eq_some_iff.1 hev).1
  have hcut : rho.cutTime (a + 1) = (simTraceAt S rho hn).time k := by
    simp only [Run.cutTime, hev]
    exact htime.symm
  have hh' : v ∉ rho.faultyAt (rho.cutTime (a + 1)) := by rw [hcut]; exact hh
  have hnr : ∀ j, a ≤ j → j < a + 1 → ∀ t, rho.events[j]? ≠ some (.restart v t) := by
    intro j h1 h2 t he
    obtain rfl : j = a := by omega
    obtain ⟨hg, hlen⟩ := simTraceAt_restart S rho hn hc.valid he
    change _ = _ + 1 at hlen
    obtain rfl : k = cutMap S rho hn j := by omega
    have h0 := (hg.2.1 0 Nat.one_pos).2.2.2.2
    exact hr (by cases Option.some.inj (hℓ.2.symm.trans h0); rfl)
  have hacr := Compose.Growing.acRun_upTo (simTraceAt_goldilocksRun S rho hn hv)
    (noCollRun_simTraceAt S rho hn hc.valid hc.digests)
    (cutTime_nonneg S rho hc.valid (a + 1))
  have held := AC.held_of_processAt hacr.localRun (mem_honest S rho hh')
    (ACTrace.upTo_processAt.2 ⟨hcut.ge, ℓ, Compose.projAC_callAt.2 hℓ, hm⟩)
    (by change ((((params (E := E) S hn).slot ((simTraceAt S rho hn).time k) : Nat) : Int) - 1
          ≤ (s : Int)); omega)
    (by change s ≤ (params (E := E) S hn).slot ((simTraceAt S rho hn).time k); omega)
  have hsub := prefix_pool_le S rho hn hv hI hh' (hlo.trans k.le_succ) (Nat.succ_le_of_lt hhi) hnr s
  have sent : ∀ Y, (⟨rho.ownKey x, s, Y⟩ : AC.Vote (Fintype.card V)) ∈
      (Simulation.stateAt S rho hn v (a + 1)).node.ac.pool s →
        Sent S rho c W η v ((simTraceAt S rho hn).time k) s x Y := by
    intro Y hY
    obtain ⟨j, hj, hold, hnew⟩ := pool_entered S rho hn v ⟨rho.ownKey x, s, Y⟩ _ hY
    obtain ⟨t, hs, hrel⟩ := pool_entry_released S rho hn hv hold hnew
    obtain ⟨e, he, rfl⟩ := sendsAt_event hs
    have hle := hcut ▸ Run.time_le_cutTime hc.valid hI hj he
    exact ⟨_, e.time, hle, .inr ⟨rho.ownKey v, e.time, rfl⟩, ⟨j, hs, hrel⟩,
      fun hf => hh (rho.point.faultyAt_mono hle hf)⟩
  rcases held with h | ⟨y, hy, z, hz, hne, hyx, hzx⟩
  · exact .inl (sent X (hsub h))
  · have h1 := pool_slot_eq S rho hn hv hc.digests hI hh' s y (hsub hy)
    have h2 := pool_slot_eq S rho hn hv hc.digests hI hh' s z (hsub hz)
    obtain ⟨y1, y2, Y⟩ := y
    obtain ⟨z1, z2, Z⟩ := z
    dsimp only at h1 h2 hyx hzx
    subst h1 h2 hyx hzx
    exact .inr ⟨Y, Z, fun h => hne (h ▸ rfl), sent Y (hsub hy), sent Z (hsub hz)⟩

/-- **A vote that a node has**, it has sent before, or two others of the same sender. -/
private theorem vote_sent (hc : Faithful S rho on) {s t : Nat} {x : V} {X : Name S rho hn}
    (h : .vote s x X ∈ (run S rho hn c W η on).step v t) (hs : s = t / 4 ∨ s + 1 = t / 4) :
    Sent S rho c W η v (time E (t + 1)) s x X.root ∨
      ∃ Y Z, Y ≠ Z ∧ Sent S rho c W η v (time E (t + 1)) s x Y ∧
        Sent S rho c W η v (time E (t + 1)) s x Z := by
  have h : .vote s x X ∈ calls S rho hn v (t + 1) := by
    refine (List.mem_append.1 h).resolve_left fun h => ?_
    obtain ⟨b, -, hb⟩ := List.mem_map.1 h
    cases hb
  obtain ⟨k, -, hin, hk⟩ := (mem_calls S rho hn).1 h
  have hmk : ∀ m : AC.Vote (Fintype.card V), voteCall S rho hn m = .vote s x X →
      m = ⟨rho.ownKey x, s, X.root⟩ := by
    rintro ⟨val, slot, head⟩ hm
    injection hm with h1 h2 h3
    subst h1 h3
    rw [← h2]
    exact congrArg (fun z => (⟨z, slot, head⟩ : AC.Vote _)) (rho.key.symm_apply_apply val).symm
  obtain ⟨ℓ, hl, hr, hm⟩ : ∃ ℓ, (simTraceAt S rho hn).label k = some (.ac ℓ) ∧
      ℓ.call ≠ .restart ∧ (ℓ.call = .message ⟨rho.ownKey x, s, X.root⟩ ∨
        ∃ e ∈ ℓ.emits, e.msg = ⟨rho.ownKey x, s, X.root⟩) := by
    unfold callsOf at hk
    split at hk
    · split_ifs at hk
      · cases List.mem_singleton.1 hk
      · cases hk
    · rename_i ℓ hl
      refine ⟨ℓ, hl, ?_⟩
      rcases List.mem_append.1 hk with h | h
      · split at h
        · cases List.mem_singleton.1 h
        · rename_i m hcm
          rw [hcm, hmk m (List.mem_singleton.1 h).symm]
          exact ⟨nofun, .inl rfl⟩
        · cases h
      · obtain ⟨e, he, hem⟩ := List.mem_map.1 h
        refine ⟨fun hr => ?_, .inr ⟨e, he, hmk _ hem⟩⟩
        have := congrArg Prod.snd (ac_cut hc ⟨hin.1, hl⟩).2.1
        rw [hr] at this
        change [] = ℓ.emits at this
        exact absurd (this ▸ he) List.not_mem_nil
    · cases hk
  have hw := hin.within fun ⟨ℓ', hℓ', hr'⟩ => by
    cases Option.some.inj (hl.symm.trans hℓ'.2)
    exact hr hr'
  have later : ∀ {Y}, Sent S rho c W η v ((simTraceAt S rho hn).time k) s x Y →
      Sent S rho c W η v (time E (t + 1)) s x Y :=
    fun ⟨m, t₀, h, h'⟩ => ⟨m, t₀, h.trans hw.2.le, h'⟩
  refine (processed hc ⟨hin.1, hl⟩ hr hm ?_).imp later fun ⟨Y, Z, h, h1, h2⟩ =>
    ⟨Y, Z, h, later h1, later h2⟩
  rwa [hw.slot (S := S) (hn := hn) (simTraceAt_time_nonneg S rho hn hc.valid k)]

/-- **A block that comes to a node** is one that the engine's node accepts in that step. -/
theorem block_accepted {t : Nat} {b : Name S rho hn}
    (h : .block b ∈ (run S rho hn c W η on).step v t) :
    ∃ B k, (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B ∧ B.root = b.root ∧
      (simTraceAt S rho hn).time k ≤ time E (t + 1) := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨b', h1, h2⟩ := List.mem_map.1 h
    cases h2
    have h1 : own S rho hn v t = some b := Option.mem_toList.1 h1
    unfold own at h1
    dsimp only at h1
    split_ifs at h1 with hex
    obtain ⟨k, h2, -, h3⟩ := hex.choose_spec
    exact ⟨_, k, h2, congrArg Name.root (Option.some.inj h1), h3.trans_le (time_le t.le_succ)⟩
  · obtain ⟨k, -, hin, hk⟩ := (mem_calls S rho hn).1 h
    unfold callsOf at hk
    split at hk
    · rename_i B hl
      split_ifs at hk
      · cases List.mem_singleton.1 hk
        exact ⟨B, k, ⟨hin.1, hl⟩, rfl, inStep_le S rho hn hin⟩
      · cases hk
    · rcases List.mem_append.1 hk with h | h
      · split at h
        · cases List.mem_singleton.1 h
        · cases List.mem_singleton.1 h
        · cases h
      · obtain ⟨e, -, he⟩ := List.mem_map.1 h
        cases he
    · cases hk

/-- **A block that a node has taken**, it has handed on before, or all have it from the start. -/
private theorem block_sent (hc : Faithful S rho on) {t : Nat} {b : Name S rho hn}
    (h : .block b ∈ (run S rho hn c W η on).step v t) :
    (∀ u t', rho.point.HonestAt u t' → b.root ∈ (today S rho c W η).taken u t') ∨
      ∃ m, ∃ t₀ ≤ time E (t + 1), (today S rho c W η).brings m b.root ∧
        (today S rho c W η).log.sent v m t₀ ∧ rho.point.HonestAt v t₀ := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  obtain ⟨B, k, hB, hb, hle⟩ := block_accepted h
  obtain ⟨hh, -, -⟩ := call_up S rho hn hv ⟨_, hB⟩
  refine (today_hands S rho c W η hv v _ hh b.root
    ⟨hn, B, (accepted_tree S rho hn hv hh hB le_rfl).2, hb⟩).imp_right ?_
  rintro ⟨m, t₀, h1, h2, h3⟩
  exact ⟨m, t₀, h2.trans hle, h1, h3, fun hf => hh (rho.point.faultyAt_mono h2 hf)⟩

/-! ## What a node that is up has -/

/-- **A node that is up reads what the world says of it.** -/
theorem reads_world (hc : Faithful S rho on) {s d : Nat} (h1 : 1 ≤ d) (h6 : d ≤ 6)
    (hz : (today S rho c W η).time s d ≤ rho.horizon) (hu : v ∈ (today S rho c W η).up s d) :
    let m := (run S rho hn c W η on).state v (4 * s + d)
    (∀ x X, (x, X) ∈ Layers.Node.by' (m.votes s) (4 * s + 6) ↔
      (x, X.root) ∈ (today S rho c W η).seen v s d) ∧
    (∀ a, a ∈ m.known.chains ↔
      a.root ∈ (today S rho c W η).taken v ((today S rho c W η).time s d - 1)) ∧
    ∀ a, m.known.root ≤ a →
      a.root ∈ (today S rho c W η).rooted v ((today S rho c W η).time s d - 1) := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hΔ : 1 ≤ E.ΔAC := E.ΔAC_pos
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  have hup := ((upTo_eq (hn := hn) c W η hc hz).ge hu).1 (4 * s + (D + 1)) (by omega) le_rfl
  change time E (4 * s + D + 1) ≤ rho.horizon at hz
  have e1 := time_succ (E := E) (4 * s + D)
  have e0 := time_nonneg (E := E) (4 * s + D)
  have ht : 0 ≤ time E (4 * s + D + 1) - 1 := by linarith
  have hh : v ∉ rho.faultyAt (time E (4 * s + D + 1) - 1) :=
    fun hf => hu.1 (rho.faultyAt_mono (Int.sub_le_self _ (by norm_num)) hf)
  have hI : (reads rho).endCut (time E (4 * s + D + 1) - 1) ≤ rho.events.length :=
    Nat.findGreatest_le _
  have hst : (Today.stateAt S rho v (time E (4 * s + D + 1) - 1) hn).node =
      (simTraceAt S rho hn).state (rho.ownKey v)
        (cutMap S rho hn ((reads rho).endCut (time E (4 * s + D + 1) - 1))) := by
    rw [today_stateAt, simTraceAt_state_all S rho hn hc.valid v _ hI]
  have hbe : ∀ k < cutMap S rho hn ((reads rho).endCut (time E (4 * s + D + 1) - 1)),
      (simTraceAt S rho hn).time k ≤ time E (4 * s + D + 1) - 1 := fun k hk =>
    (time_le_of_lt_cutMap S rho hn hc.valid hI hk).trans (cutTime_endCut_le S rho ht)
  have h := agree_pre (c := c) (W := W) (η := η) (v := v) hc (startAgrees S rho hn)
    (callsAgree S rho hn) (4 * s + D + 1) _
    (fun j hj _ => .inl (by have := hbe j hj; linarith)) (by
      rintro j hj ⟨l, hl⟩ (h | ⟨h, hr⟩)
      · exact absurd (lt_cutMap_endCut S rho hn
          (by rw [← simTraceAt_eq, hl.2]; exact nofun) (Int.le_sub_one_of_lt h)) (not_lt.2 hj)
      · refine no_restart hc hr e0 (by rw [h]; linarith) fun u hu0 hu1 => hu.2 u
          ((time_le (E := E) (by omega : 4 * s + 0 ≤ 4 * s + D)).trans hu0) ?_
        rw [h] at hu1
        exact hu1.le)
  obtain ⟨p, l, q, e⟩ := act_eq (beforeAct S rho hn c W η v (4 * s + D + 1)) (4 * s + D + 1)
  have hs : (run S rho hn c W η on).state v (4 * s + D + 1) =
      (beforeAct S rho hn c W η v (4 * s + D + 1)).act (4 * s + D + 1) := state_up hup
  intro m
  have hm : m = _ := hs.trans e
  clear_value m
  subst hm
  dsimp only
  have e6 : time E (4 * s + 6) - E.ΔAC = time E (4 * s + 5) := time_step _
  have h6 := time_le (E := E) (by omega : 4 * s + D + 1 ≤ 4 * s + 6)
  refine ⟨fun x X => ?_, fun a => ?_, fun a ha => ?_⟩
  · have hpool := SameVotes.pool (T := 4 * s + 6) h.seen.votes
      (pools hc _ (t := time E (4 * s + 6) - 1) fun k hk _ => (hbe k hk).trans (by linarith))
      ⟨by linarith, by linarith⟩ s x X
    refine hpool.trans ?_
    rw [← hst]
    exact ⟨fun h => ⟨hn, h⟩, fun ⟨_, h⟩ => h⟩
  · refine (h.known.chains a).trans ?_
    rw [← hst]
    exact ⟨fun ⟨A, h, e⟩ => ⟨hn, A, h, e⟩, fun ⟨_, A, h, e⟩ => ⟨A, h, e⟩⟩
  · rw [h.known.root, ← hst] at ha
    exact rooted_of_below S rho hn hv hc.digests ht hh ha

/-- **What a node had `d` delays into slot `s` has reached node `u`** a delay later: its votes of
the slot, or two others of the same sender, and its blocks, unless a root is against them. -/
private def Reached (r : TodayCalls.Run (protocol S rho hn c W η on)) (s d : Nat) (u : V)
    (m : TodayCalls.State (protocol S rho hn c W η on)) : Prop :=
  Chain.Backed {x | ∃ i, (x, i) ∈ m.votes s} (r.paper.seen u s (d + 1)) ∧
    ∀ b ∈ m.known.chains, r.paper.root u (4 * s + (d + 1)) ≤ b →
      b ∈ r.paper.has u (4 * s + (d + 1))

end Source

private theorem good_parts [Ordered S rho hn] (c W η : Time) (hc : Faithful S rho on) :
    let r := run S rho hn c W η on; let w := today S rho c W η
    ∀ s, w.time s 2 ≤ rho.horizon →
      ((∀ d ≤ 6, w.time s d ≤ rho.horizon → r.upTo s d = w.up s d) ∧
      (w.OnTime s → r.outcome.onTime s) ∧ (w.Good s → r.outcome.good s)) ∧
        (w.Good s → ∀ d, 2 ≤ d → d ≤ 5 → ∀ v m, From r v (4 * s + d) m → ∀ u ∈ r.paper.up s (d + 1),
          (d = 4 → u ∉ r.early (s + 1)) → Reached r s d u m) := by
  dsimp only
  intro s hz
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hup : ∀ d ≤ 6, (today S rho c W η).time s d ≤ rho.horizon →
      (run S rho hn c W η on).upTo s d = (today S rho c W η).up s d := fun d _ => upTo_eq c W η hc
  -- a node that is up at some time shows that the run reaches it
  have hzd : ∀ d v, v ∈ (run S rho hn c W η on).upTo s d →
      (today S rho c W η).time s d ≤ rho.horizon := fun d v hv =>
    (hv.1 (4 * s + d) (by omega) le_rfl).2.2
  -- the chain reads a node that did not vote early at the tick
  have hat : ∀ d, 2 ≤ d → d ≤ 6 → ∀ v, (d = 5 → v ∉ (run S rho hn c W η on).early (s + 1)) →
      (run S rho hn c W η on).at v (4 * s + d) = (run S rho hn c W η on).state v (4 * s + d) := by
    intro d h2 h6 v hne
    unfold TodayCalls.Run.at
    split_ifs with h
    · obtain rfl : d = 5 := by omega
      rw [show (4 * s + 5) / 4 - 1 = s by omega]
      unfold TodayCalls.Run.voting
      exact dite_eq_right (hne rfl)
    · rfl
  have reads : ∀ d, 2 ≤ d → d ≤ 6 → ∀ v ∈ (run S rho hn c W η on).paper.up s d,
      (d = 5 → v ∉ (run S rho hn c W η on).early (s + 1)) →
      (today S rho c W η).time s d ≤ rho.horizon ∧ v ∈ (today S rho c W η).up s d ∧
      (∀ x X, (x, X) ∈ (run S rho hn c W η on).paper.seen v s d ↔
        (x, X.root) ∈ (today S rho c W η).seen v s d) ∧
      (∀ a, a ∈ (run S rho hn c W η on).paper.has v (4 * s + d) ↔
        a.root ∈ (today S rho c W η).taken v ((today S rho c W η).time s d - 1)) ∧
      ∀ a, (run S rho hn c W η on).counting.root v (4 * s + d) ≤ a →
        a.root ∈ (today S rho c W η).rooted v ((today S rho c W η).time s d - 1) := by
    intro d h2 h6 v hvu hne
    have hvu := hvu.resolve_right fun h => hne h.1 h.2
    have hzd := hzd d v hvu
    have hvu : v ∈ (today S rho c W η).up s d := hup d h6 hzd ▸ hvu
    refine ⟨hzd, hvu, ?_⟩
    have h := reads_world hc (by omega) h6 hzd hvu
    dsimp only at h
    rw [← hat d h2 h6 v hne] at h
    exact h
  have onTime : (today S rho c W η).OnTime s → (run S rho hn c W η on).outcome.onTime s := by
    intro h
    refine ⟨fun x hx v hvu => ?_, fun x hx v hvu hr => ?_, ?_⟩
    · obtain ⟨-, h1, h2, -⟩ := reads 2 le_rfl (by omega) v hvu nofun
      exact (h2 _ _).2 (h.arrive x hx v h1)
    · obtain ⟨-, h1, -, h2, h3⟩ := reads 2 le_rfl (by omega) v hvu nofun
      exact (h2 _).2 (h.block x hx v h1 (h3 _ hr))
    · change Set.ncard _ < Set.ncard _
      change (↑((today S rho c W η).others s) : Set V).ncard <
        (↑((today S rho c W η).voters s) : Set V).ncard
      rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
      exact h.majority
  have relay (h : (today S rho c W η).Good s) : ∀ d, 2 ≤ d → d ≤ 5 → ∀ v m,
      From (run S rho hn c W η on) v (4 * s + d) m →
        ∀ u ∈ (run S rho hn c W η on).paper.up s (d + 1),
          (d = 4 → u ∉ (run S rho hn c W η on).early (s + 1)) →
            Reached (run S rho hn c W η on) s d u m := by
    intro d h2 h5 v m hfrom u hu hne
    obtain ⟨hz', u1, u2, u3, u4⟩ := reads (d + 1) (by omega) (by omega) u hu fun h => hne (by omega)
    have hle : ∀ t < 4 * s + d, time E (t + 1) ≤ (today S rho c W η).time s d :=
      fun t ht => time_le (E := E) (Nat.succ_le_of_lt ht)
    refine ⟨fun x X ⟨i, hx⟩ => ?_, fun b hb hr => ?_⟩
    · have twice : x ∈ Chain.votedTwice ((today S rho c W η).seen u s (d + 1)) →
          x ∈ Chain.votedTwice ((run S rho hn c W η on).paper.seen u s (d + 1)) :=
        fun ⟨Y, Z, h1, h2, h3⟩ => ⟨⟨Y⟩, ⟨Z⟩, (u2 _ _).2 h1, (u2 _ _).2 h2,
          fun h => h3 (congrArg Name.root h)⟩
      obtain ⟨t, ht, hs, hst⟩ := hfrom.votes _ _ _ _ hx
      have got : ∀ Y, Sent S rho c W η v (time E (t + 1)) s x Y →
          (x, Y) ∈ (today S rho c W η).seen u s (d + 1) ∨
            x ∈ Chain.votedTwice ((today S rho c W η).seen u s (d + 1)) :=
        fun Y ⟨m, t₀, h0, hm, hsent, hh⟩ =>
          (h.sent d h2 h5 hz' v m t₀ hsent hh (h0.trans (hle t ht)) u u1).1 x Y hm
      rcases vote_sent hc hs hst with h1 | ⟨Y, Z, hne, h1, h2⟩
      · exact (got _ h1).imp (u2 _ _).2 twice
      · right
        rcases got _ h1 with h1 | h1
        · rcases got _ h2 with h2 | h2
          · exact twice ⟨Y, Z, h1, h2, hne⟩
          · exact twice h2
        · exact twice h1
    · rcases hfrom.chains b hb with rfl | ⟨t, ht, hs⟩
      · exact (from_at (r := run S rho hn c W η on) (v := u) s (d + 1)).bot
      refine (u3 b).2 ?_
      rcases block_sent hc hs with h1 | ⟨m, t₀, h0, hm, hsent, hh⟩
      · exact h1 u _ fun hf => u1.1 (rho.point.faultyAt_mono (Int.sub_le_self _ (by norm_num)) hf)
      · exact (h.sent d h2 h5 hz' v m t₀ hsent hh (h0.trans (hle t ht)) u u1).2 _ hm (u4 b hr)
  refine ⟨⟨hup, onTime, fun h => ⟨onTime h.toOnTime, ?_, ?_, ?_⟩⟩, relay⟩
  · intro d h2 h5 v _ u hu hne
    obtain ⟨h1, h3⟩ := relay h d h2 h5 v _ (from_at (r := run S rho hn c W η on) (v := v) s d) u hu
      hne
    exact ⟨fun x X ⟨i, _, hx⟩ => h1 x X ⟨i, hx⟩, h3⟩
  · intro i hi x hx v hvu hr
    obtain ⟨hz', h1, -, h2, h3⟩ := reads 3 (by omega) (by omega) v hvu nofun
    exact (h2 _).2 (h.earlier hz' i hi x hx v h1 (h3 _ hr))
  · intro x hx v hvu hne hr
    obtain ⟨hz', h1, -, h2, h3⟩ := reads 5 (by omega) (by omega) v hvu fun _ => hne
    obtain ⟨m, b, hm, hb, hx⟩ := hx
    obtain ⟨B, hB, rfl, hslot⟩ : ∃ B ∈ held S rho hn, B.root = b ∧ B.slot = s + 1 := by
      obtain ⟨-, hh, hrel, _, τ, parent, B, hslot, hd⟩ := hm
      obtain ⟨_, k, τ', parent', B', hb', hd'⟩ := hb
      obtain ⟨-, -, -, rfl⟩ : k = _ ∧ τ' = _ ∧ parent' = _ ∧ B' = B := by
        simpa using hd'.symm.trans hd
      obtain ⟨-, -, q, ha, hq⟩ := released_accepted S rho hn hv hrel hd
      refine ⟨B', ?_, hb', hslot⟩
      unfold held
      rw [← blocks_eq S rho hn hv]
      exact ⟨x.1, _, time_nonneg (E := E) _, hh, (accepted_tree S rho hn hv hh ha hq.le).2⟩
    obtain ⟨p1, p2, -⟩ := proposal_eq hc hB
    rw [hx] at hr ⊢
    rw [p2] at hr
    have hvot : (run S rho hn c W η on).voting v s = (run S rho hn c W η on).at v (4 * s + 5) := by
      unfold TodayCalls.Run.at
      rw [ite_eq_left ⟨by omega, by omega⟩, show (4 * s + 5) / 4 - 1 = s by omega]
    refine ⟨⟨B.root⟩, ⟨?_, ?_, p1.trans hslot⟩, rfl⟩
    · rw [hvot]
      exact (h2 _).2 (h.proposal hz' _ hm v h1 _ hb (h3 _ hr))
    · rw [hvot]
      exact hr

/-- **A block that a node had by a time in a good slot, others have 1 delay later**, unless their
root is against it. The first node may be asleep or faulty by now. -/
theorem block_reaches [Ordered S rho hn] (c W η : Time) (hc : Faithful S rho on) {s d T : Nat}
    (hz : (today S rho c W η).time s 2 ≤ rho.horizon) (h : (today S rho c W η).Good s)
    (h2 : 2 ≤ d) (h5 : d ≤ 5) (hT : T ≤ 4 * s + d) {v u : V} {b : Name S rho hn}
    (hb : b ∈ (run S rho hn c W η on).paper.has v T)
    (hu : u ∈ (run S rho hn c W η on).paper.up s (d + 1))
    (hne : d = 4 → u ∉ (run S rho hn c W η on).early (s + 1))
    (hr : (run S rho hn c W η on).paper.root u (4 * s + (d + 1)) ≤ b) :
    b ∈ (run S rho hn c W η on).paper.has u (4 * s + (d + 1)) := by
  have hf := from_at (r := run S rho hn c W η on) (v := v) (T / 4) (T % 4)
  rw [Nat.div_add_mod] at hf
  exact ((good_parts c W η hc s hz).2 h d h2 h5 v _ (hf.later hT) u hu hne).2 b hb hr

/-- **A good slot of the world is a good slot of the run.** -/
theorem goodRead : GoodRead S rho hn on := by
  intro _ c W η hc
  dsimp only
  intro s hz
  exact (good_parts c W η hc s hz).1

/-- **The same with early confirmations**: what a node had when it confirmed a block early came to
it in the first two delays of the slot, so it has reached the others 3 delays into the slot. -/
theorem goodReadWith : GoodReadWith S rho hn on := by
  cases on with
  | false => exact goodRead
  | true =>
    intro o c W η hc
    dsimp only
    intro s hz
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := good_parts (hn := hn) c W η hc s hz
    refine ⟨h1, h2, fun h => ⟨h3 h, fun v w hw u hu => ?_⟩⟩
    -- the state of a write
    have key : ∀ t i, t ≤ 4 * s + 1 → (t + 1) / 4 = s →
        Optimistic.confirmed (run S rho hn c W η true) v t i = some w →
          Chain.Backed w.votes.all ((run S rho hn c W η true).paper.seen u s 3) ∧
            ∀ x ∈ w.votes.resolved, (run S rho hn c W η true).paper.root u (4 * s + 3) ≤ x.2 →
              x.2 ∈ (run S rho hn c W η true).paper.has u (4 * s + 3) := by
      intro t i ht hs hw
      have hf : From (run S rho hn c W η true) v (4 * s + 2)
          ((run S rho hn c W η true).within v t (i + 1)) :=
        (((from_state t).later t.le_succ).foldl _ fun d h => List.mem_of_mem_take h).later
          (by omega)
      obtain ⟨g1, g2⟩ := h4 h 2 le_rfl (by omega) v _ hf u hu (by omega)
      unfold Optimistic.confirmed at hw
      dsimp only at hw
      split_ifs at hw
      obtain ⟨C, -, rfl⟩ := Option.map_eq_some_iff.1 hw
      dsimp only
      rw [hs]
      exact ⟨fun x X ⟨i, _, hx⟩ => g1 x X ⟨i, hx⟩, fun x hx => g2 _ hx.2.1.1⟩
    unfold Chain.Quick.all Optimistic.writes at hw
    simp only [↓reduceIte, OfNat.ofNat_ne_one] at hw
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hw
      exact key (4 * s) i (by omega) (by omega) hi
    · rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hw
        exact key (4 * s) i (by omega) (by omega) hi
      · obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hw
        exact key (4 * s + 1) i le_rfl (by omega) hi

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.goodRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.goodRead

/-- info: 'Consensus.Layers.Slots.TodayRun.goodReadWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.goodReadWith
end
