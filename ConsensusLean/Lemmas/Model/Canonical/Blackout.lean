module
public import ConsensusLean.Lemmas.Model.Canonical.Inject
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A network that goes down

`rho.blackout b₀ b₁` is the run with the validators, selection, submissions and relay of `rho` on
which every message sent in `[b₀, b₁)` is held back until `b₁`; every other message arrives at the
next time. The adversary may also deliver objects of its own (`inj`, none by default). With
`b₀ = b₁` nothing is held back: this is the same run without the outage.

* `blackout_net`: the network is an outage network on `[b₀, b₁)` (`CommLog.OutageNet`).
* `blackout_view`: before `b₁`, whatever a node has seen that another validator signed was released
  by that validator before `b₀`, or it was injected: a seen message can come from the adversary.
* `blackout_origin`: at any time, whatever a node has seen that a validator signed was released by
  that validator, or it was injected. -/

namespace Consensus.Model.Run

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
  {E : Env V} (rho : Run F E) (b₀ b₁ : Time)

/-- Hold what is sent in `[b₀, b₁)` back until `b₁`. -/
def holdBack (e : Event V (protoOf F E).Object) : Time :=
  if b₀ ≤ e.time ∧ e.time < b₁ then b₁ - e.time else 0

/-- The run of `rho`'s data on which the messages sent in `[b₀, b₁)` arrive only from `b₁` on, and
`inj t v` is delivered to `v` at `t`. -/
noncomputable abbrev blackout (inj : Time → V → List (protoOf F E).Object := fun _ _ => []) :
    Run F E := rho.injectRun (holdBack b₀ b₁) inj

/-- Keys that are selected for their role, and faulty when it is delivered, signed all of `inj`. -/
structure Injects (inj : Time → V → List (protoOf F E).Object) : Prop where
  selected : ∀ t v o, o ∈ inj t v → ∀ d, Obj.Contains o d → ∀ k r, d.auth = .signed k r →
    k ∈ rho.sel r
  faulty : ∀ t v o, o ∈ inj t v → ∀ d, Obj.Contains o d → ∀ u, rho.signerOf d = some u →
    u ∈ rho.faultyAt t

variable {rho b₀ b₁} {inj : Time → V → List (protoOf F E).Object}

omit [DecidableEq V] in
theorem Injects.none : rho.Injects fun _ _ => [] :=
  ⟨fun _ _ _ h => absurd h List.not_mem_nil, fun _ _ _ h => absurd h List.not_mem_nil⟩

theorem blackout_point : (rho.blackout b₀ b₁ inj).point = rho.point := withEvents_point _ _

omit [DecidableEq V] in
theorem holdBack_eq_zero {e : Event V (protoOf F E).Object} (h : ¬ (b₀ ≤ e.time ∧ e.time < b₁)) :
    holdBack b₀ b₁ e = 0 := ite_eq_right h

omit [DecidableEq V] in
theorem holdBack_nonneg (e : Event V (protoOf F E).Object) : 0 ≤ holdBack b₀ b₁ e := by
  unfold holdBack
  split_ifs with h
  · linarith [h.2]
  · exact le_rfl

theorem blackout_valid (hin : rho.Injects inj) (h0 : 0 ≤ rho.horizon) (hsel : rho.SelValid) :
    (rho.blackout b₀ b₁ inj).ExecutionValid :=
  rho.injectEvents_valid _ _ h0 hsel holdBack_nonneg hin.faulty hin.selected

/-- What arrives was injected, or released earlier, and not in the outage unless the outage is
over. -/
theorem blackout_source (hin : rho.Injects inj) {i : Nat} {w : V} {o : (protoOf F E).Object}
    {t : Time} (hi : (rho.blackout b₀ b₁ inj).events[i]? = some (.deliver w o t)) : o ∈ inj t w ∨
    ∃ j < i, ∃ e, (rho.blackout b₀ b₁ inj).events[j]? = some e ∧ (t < b₁ → e.time < b₀) ∧
      o ∈ (rho.blackout b₀ b₁ inj).releasesAt j := by
  refine (rho.injectEvents_source _ _ hin.selected hi).imp_right fun ⟨j, hj, e, he, hd, ho⟩ =>
    ⟨j, hj, e, he, fun ht => ?_, ho⟩
  by_contra hb
  have h0 := holdBack_nonneg (b₀ := b₀) (b₁ := b₁) e
  unfold holdBack at hd h0
  split_ifs at hd h0 with h
  · linarith
  · exact h ⟨not_lt.1 hb, by linarith⟩

theorem blackout_causal : (rho.blackout b₀ b₁).Causal := by
  rw [causal_iff]
  intro i w o t hi
  obtain ⟨j, hj, e, he, -, ho⟩ := (blackout_source .none hi).resolve_left List.not_mem_nil
  cases e with
  | tick v s => exact ⟨j, v, s, hj, Or.inl he, ho⟩
  | deliver v p s => exact ⟨j, v, s, hj, Or.inr ⟨p, he⟩, ho⟩
  | restart v s => simp [releasesAt, he] at ho

private theorem blackout_arrives (hin : rho.Injects inj) (h0 : 0 ≤ rho.horizon)
    {dl : Time → Time} {cut : Time}
    (hle : ∀ a, a < dl a) (hdue : ∀ s a, b₀ ≤ s → s < b₁ → s ≤ a → dl a ≤ cut → b₁ ≤ dl a)
    (C : (protoOf F E).Object → Prop) :
    (rho.blackout b₀ b₁ inj).log.Arrives (rho.blackout b₀ b₁ inj).point C dl cut := by
  refine rho.injectEvents_arrives_by _ _ hin.selected h0
    (fun a => (hle a).le) (fun e a _ ha hc => ⟨?_, ha.trans_lt (hle a)⟩) C
  unfold holdBack
  split_ifs with h
  · linarith [hdue _ a h.1 h.2 ha hc]
  · linarith [hle a]

/-- **An outage network**: synchronous for deadlines up to `b₀`, partially synchronous from `b₁`. -/
theorem blackout_net (hin : rho.Injects inj) (h0 : 0 ≤ rho.horizon) (hΔ : 1 < E.ΔAC)
    (htx : (rho.blackout b₀ b₁ inj).EagerTxDelivery) :
    (rho.blackout b₀ b₁ inj).log.OutageNet (rho.blackout b₀ b₁ inj).point b₀ b₁ := by
  have hE : (rho.blackout b₀ b₁ inj).point.env.ΔAC = E.ΔAC := rfl
  have tx : ∀ {dl : Time → Time} {cut : Time}, (∀ a, a < dl a) → ∀ u x τ, 0 ≤ τ →
      (rho.blackout b₀ b₁ inj).point.HonestAt u τ →
      (rho.blackout b₀ b₁ inj).point.env.awake u τ = true →
      x ∈ (rho.blackout b₀ b₁ inj).point.submit u τ → ∀ w a, τ ≤ a → dl a ≤ cut →
      dl a ≤ (rho.blackout b₀ b₁ inj).point.horizon →
      (rho.blackout b₀ b₁ inj).point.HonestAt w (dl a) →
      (rho.blackout b₀ b₁ inj).point.AwakeOnClosed w a (dl a) →
      (rho.blackout b₀ b₁ inj).log.TxHeld w x (dl a) :=
    fun hle u x τ hτ hu hua hx w a hta _ _ hw ha =>
    ⟨_, hτ.trans (hta.trans (hle a).le), le_rfl, eagerTxDelivery_iff.1 htx u x τ hτ hu hua hx w _
      (hta.trans (hle a).le) hw (ha _ (hle a).le le_rfl)⟩
  refine ⟨⟨blackout_arrives hin h0 (fun a => ?_) (fun s a h1 _ h3 h4 => ?_) _, tx fun a => ?_⟩,
    ⟨blackout_arrives hin h0 (fun a => ?_) (fun s a _ _ _ _ => ?_) _, tx fun a => ?_⟩⟩
  all_goals (try rw [hE] at *); (try have := le_max_left a b₁); (try have := le_max_right a b₁)
  all_goals dsimp only [Time] at *; omega

/-- Without an outage the network is synchronous. -/
theorem blackout_psync (hin : rho.Injects inj) (h0 : 0 ≤ rho.horizon) (hΔ : 1 < E.ΔAC)
    {b : Time} (hb : b ≤ 0)
    (htx : (rho.blackout b b inj).EagerTxDelivery) :
    (rho.blackout b b inj).log.PSync (rho.blackout b b inj).point 0 := by
  have h := (blackout_net hin h0 hΔ htx).2
  refine h.reindex (f := fun a => max a 0) (fun a => le_max_left a 0) (fun a => ?_) le_rfl
  have : max (max a 0) b = max a 0 := max_eq_left (hb.trans (le_max_right a 0))
  rw [this]

/-- **Before `b₁` nothing signed in the outage reaches anybody else.** Whatever a node has seen by a
time before `b₁` under another validator's signature, that validator released before `b₀`, or it was
injected. -/
theorem blackout_view (hin : rho.Injects inj) (hv : (rho.blackout b₀ b₁ inj).ExecutionValid)
    {w : V} {i : Nat}
    (hi : i ≤ (rho.blackout b₀ b₁ inj).events.length) (ht : (rho.blackout b₀ b₁ inj).cutTime i < b₁)
    {o : (protoOf F E).Object} (ho : o ∈ (rho.blackout b₀ b₁ inj).ViewIdx w i) {u : V}
    (hs : (rho.blackout b₀ b₁ inj).signerOf o = some u) (hu : u ≠ w) :
    (∃ t < b₀, (rho.blackout b₀ b₁ inj).releases u o t) ∨
      ∃ t v, ∃ p ∈ inj t v, Obj.Contains p o := by
  let r := rho.blackout b₀ b₁ inj
  let G : Nat → Prop := fun k => ∃ e, r.events[k]? = some e ∧
    (e.time < b₀ ∨ e.node = w ∧ e.time < b₁)
  let P : Nat → (protoOf F E).Object → Prop := fun _ d => ∀ u, r.signerOf d = some u → u ≠ w →
    (∃ t < b₀, r.releases u d t) ∨ ∃ t v, ∃ p ∈ inj t v, Obj.Contains p d
  have hcl := r.closed_of_sources P G (fun _ h => h)
    (by
      rintro k j ei ej ⟨e, he, h⟩ hj hei hej hn
      obtain rfl := Option.some.inj (he.symm.trans hei)
      have hle : ej.time ≤ e.time := r.time_le_of_lt hv.sorted hj he hej
      exact ⟨ej, hej, h.imp hle.trans_lt fun h => ⟨hn.trans h.1, hle.trans_lt h.2⟩⟩)
    (by
      rintro k ⟨e, he, h⟩ o ho u hs hu
      have key : ∀ v t, e.node = v → e.time = t → r.SendsAt v k t →
          (r.signerOf o = none ∨ r.signerOf o = some v) → (∃ t < b₀, r.releases u o t) ∨
            ∃ t v, ∃ p ∈ inj t v, Obj.Contains p o := by
        rintro v t rfl rfl hse hs'
        rcases hs' with hs' | hs'
        · exact absurd (hs'.symm.trans hs) (by simp)
        · obtain rfl := Option.some.inj (hs'.symm.trans hs)
          exact Or.inl ⟨_, h.resolve_right fun h => hu h.1, k, hse, ho⟩
      cases e with
      | tick v t =>
        have ho' := ho
        simp only [releasesAt, he] at ho'
        exact key v t rfl rfl (Or.inl he) (r.tick_signerOf _ v t ho')
      | deliver v p t =>
        have ho' := ho
        simp only [releasesAt, he] at ho'
        exact key v t rfl rfl (Or.inr ⟨p, he⟩) (r.deliver_signerOf _ v p t ho')
      | restart v t => simp [releasesAt, he] at ho)
    (by
      rintro k x o t ⟨e, he, h⟩ hk
      obtain rfl := Option.some.inj (he.symm.trans hk)
      rcases blackout_source hin hk with h' | ⟨j, hj, e', he', hd, ho⟩
      · exact Or.inl fun d hd _ _ _ => Or.inr ⟨_, _, o, h', hd⟩
      have hle : e'.time ≤ t := r.time_le_of_lt hv.sorted hj hk he'
      refine Or.inr ⟨j, hj, ⟨e', he', Or.inl ?_⟩, ho⟩
      rcases h with h | h
      · exact hle.trans_lt h
      · exact hd h.2)
  obtain ⟨p, hp, hpo⟩ := (mem_closure_iff _ _).1 ho
  obtain ⟨k, hk, h⟩ := r.seen_source hp
  have hkt : ∀ e, r.events[k]? = some e → e.time < b₁ := fun e he => by
    refine lt_of_le_of_lt ?_ ht
    have := ((sysOf_laws O F V).trace ⟨E, r⟩ hv).cutTime_mono (k + 1) i hk hi
    change r.cutTime (k + 1) ≤ r.cutTime i at this
    simpa only [cutTime, he] using this
  rcases h with ⟨t, hse, hr⟩ | ⟨t, he⟩
  · obtain ⟨e, he, hn, -⟩ := hse.exists_event
    exact hcl k ⟨e, he, Or.inr ⟨hn, hkt e he⟩⟩ p hr o hpo u hs hu
  · rcases blackout_source hin he with h' | ⟨j, hj, e', he', hd, hr⟩
    · exact Or.inr ⟨_, _, p, h', hpo⟩
    exact hcl j ⟨e', he', Or.inl (hd (hkt _ he))⟩ p hr o hpo u hs hu

/-- **Where a seen message comes from**: the validator that signed it released it, or it was
injected. -/
theorem blackout_origin (hin : rho.Injects inj) {w : V} {i : Nat} {o : (protoOf F E).Object}
    (ho : o ∈ (rho.blackout b₀ b₁ inj).ViewIdx w i) {u : V}
    (hs : (rho.blackout b₀ b₁ inj).signerOf o = some u) :
    (∃ t, (rho.blackout b₀ b₁ inj).releases u o t) ∨ ∃ t v, ∃ p ∈ inj t v, Obj.Contains p o := by
  let r := rho.blackout b₀ b₁ inj
  have hcl := r.closed_of_sources (fun _ d => ∀ u, r.signerOf d = some u →
      (∃ t, r.releases u d t) ∨ ∃ t v, ∃ p ∈ inj t v, Obj.Contains p d) (fun _ => True)
    (fun _ h => h) (fun _ _ _ _ _ => trivial)
    (by
      rintro k - o ho u hs
      have key : ∀ v t, r.SendsAt v k t → (r.signerOf o = none ∨ r.signerOf o = some v) →
          ∃ t, r.releases u o t := by
        rintro v t hse (hs' | hs')
        · exact absurd (hs'.symm.trans hs) (by simp)
        · obtain rfl := Option.some.inj (hs'.symm.trans hs)
          exact ⟨t, k, hse, ho⟩
      cases he : r.events[k]? with
      | none => simp [releasesAt, he] at ho
      | some e =>
        have ho' := ho
        cases e with
        | tick v t =>
          simp only [releasesAt, he] at ho'
          exact Or.inl (key v t (Or.inl he) (r.tick_signerOf _ v t ho'))
        | deliver v p t =>
          simp only [releasesAt, he] at ho'
          exact Or.inl (key v t (Or.inr ⟨p, he⟩) (r.deliver_signerOf _ v p t ho'))
        | restart v t => simp [releasesAt, he] at ho)
    (by
      rintro k x o t - hk
      rcases blackout_source hin hk with h | ⟨j, hj, -, -, -, ho⟩
      · exact Or.inl fun d hd _ _ => Or.inr ⟨_, _, o, h, hd⟩
      · exact Or.inr ⟨j, hj, trivial, ho⟩)
  obtain ⟨k, p, -, h, hpo⟩ := r.mem_viewIdx_iff.1 ho
  rcases h with ⟨t, -, hr⟩ | ⟨t, he⟩
  · exact hcl k trivial p hr o hpo u hs
  · rcases blackout_source hin he with h | ⟨j, -, -, -, -, hr⟩
    · exact Or.inr ⟨_, _, p, h, hpo⟩
    · exact hcl j trivial p hr o hpo u hs

/-- What the network injects at a time is delivered then. -/
theorem blackout_injected (hin : rho.Injects inj) {v : V} {t : Time} (h0 : 0 ≤ t)
    (hh : t ≤ rho.horizon) (hv : v ∉ rho.faultyAt t) (ha : E.awake v t = true)
    {o : (protoOf F E).Object} (ho : o ∈ inj t v) :
    ∃ i : Nat, (rho.blackout b₀ b₁ inj).events[i]? = some (Event.deliver v o t) := by
  apply List.mem_iff_getElem?.1
  rw [rho.injectRun_events _ _ hin.selected]
  exact rho.injectEvents_layer _ _ t h0 hh
    ((rho.mem_injectLayer _ _ _ _ _).2 (Or.inr (Or.inr ⟨v, hv, ha, o, Or.inl ho, rfl⟩)))

end Consensus.Model.Run
end
