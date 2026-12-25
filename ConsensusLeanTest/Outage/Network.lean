module
public import ConsensusLean.Lemmas.Model.Canonical.Inject
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # A network that goes down

`rho.blackout b₀ b₁` is the run with the validators, selection, submissions and relay of `rho` on
which every message sent in `[b₀, b₁)` is held back until `b₁`; every other message arrives at the
next time. With `b₀ = b₁` nothing is held back: this is the same run without the outage.

* `blackout_net`: the network is an outage network on `[b₀, b₁)` (`CommLog.OutageNet`).
* `blackout_view`: before `b₁`, whatever a node has seen that another validator signed was released
  by that validator before `b₀`. -/

namespace Consensus.Model.Run

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
  {E : Env V} (rho : Run F E) (b₀ b₁ : Time)

/-- Hold what is sent in `[b₀, b₁)` back until `b₁`. -/
def holdBack (e : Event V (protoOf F E).Object) : Time :=
  if b₀ ≤ e.time ∧ e.time < b₁ then b₁ - e.time else 0

/-- The run of `rho`'s data on which the messages sent in `[b₀, b₁)` arrive only from `b₁` on. -/
noncomputable abbrev blackout : Run F E := rho.injectRun (holdBack b₀ b₁) fun _ _ => []

variable {rho b₀ b₁}

theorem blackout_point : (rho.blackout b₀ b₁).point = rho.point := withEvents_point _ _

omit [DecidableEq V] in
theorem holdBack_nonneg (e : Event V (protoOf F E).Object) : 0 ≤ holdBack b₀ b₁ e := by
  unfold holdBack
  split_ifs with h
  · linarith [h.2]
  · exact le_rfl

theorem blackout_valid (h0 : 0 ≤ rho.horizon) (hsel : rho.SelValid) :
    (rho.blackout b₀ b₁).ExecutionValid :=
  rho.injectEvents_valid _ _ h0 hsel holdBack_nonneg (fun _ _ _ h => absurd h List.not_mem_nil)
    (fun _ _ _ h => absurd h List.not_mem_nil)

/-- What arrives was released earlier, and not in the outage unless the outage is over. -/
theorem blackout_source {i : Nat} {w : V} {o : (protoOf F E).Object} {t : Time}
    (hi : (rho.blackout b₀ b₁).events[i]? = some (.deliver w o t)) :
    ∃ j < i, ∃ e, (rho.blackout b₀ b₁).events[j]? = some e ∧ (t < b₁ → e.time < b₀) ∧
      o ∈ (rho.blackout b₀ b₁).releasesAt j := by
  rcases rho.injectEvents_source _ _ (fun _ _ _ h => absurd h List.not_mem_nil) hi with
    h | ⟨j, hj, e, he, hd, ho⟩
  · exact absurd h List.not_mem_nil
  refine ⟨j, hj, e, he, fun ht => ?_, ho⟩
  by_contra hb
  have h0 := holdBack_nonneg (b₀ := b₀) (b₁ := b₁) e
  unfold holdBack at hd h0
  split_ifs at hd h0 with h
  · linarith
  · exact h ⟨not_lt.1 hb, by linarith⟩

theorem blackout_causal : (rho.blackout b₀ b₁).Causal := by
  rw [causal_iff]
  intro i w o t hi
  obtain ⟨j, hj, e, he, -, ho⟩ := blackout_source hi
  cases e with
  | tick v s => exact ⟨j, v, s, hj, Or.inl he, ho⟩
  | deliver v p s => exact ⟨j, v, s, hj, Or.inr ⟨p, he⟩, ho⟩
  | restart v s => simp [releasesAt, he] at ho

private theorem blackout_arrives (h0 : 0 ≤ rho.horizon) {dl : Time → Time} {cut : Time}
    (hle : ∀ a, a < dl a) (hdue : ∀ s a, b₀ ≤ s → s < b₁ → s ≤ a → dl a ≤ cut → b₁ ≤ dl a)
    (C : (protoOf F E).Object → Prop) :
    (rho.blackout b₀ b₁).log.Arrives (rho.blackout b₀ b₁).point C dl cut := by
  refine rho.injectEvents_arrives_by _ _ (fun _ _ _ h => absurd h List.not_mem_nil) h0
    (fun a => (hle a).le) (fun e a _ ha hc => ⟨?_, ha.trans_lt (hle a)⟩) C
  unfold holdBack
  split_ifs with h
  · linarith [hdue _ a h.1 h.2 ha hc]
  · linarith [hle a]

/-- **An outage network**: synchronous for deadlines up to `b₀`, partially synchronous from `b₁`. -/
theorem blackout_net (h0 : 0 ≤ rho.horizon) (hΔ : 1 < E.ΔAC)
    (htx : (rho.blackout b₀ b₁).EagerTxDelivery) :
    (rho.blackout b₀ b₁).log.OutageNet (rho.blackout b₀ b₁).point b₀ b₁ := by
  have hE : (rho.blackout b₀ b₁).point.env.ΔAC = E.ΔAC := rfl
  have tx : ∀ {dl : Time → Time} {cut : Time}, (∀ a, a < dl a) → ∀ u x τ, 0 ≤ τ →
      (rho.blackout b₀ b₁).point.HonestAt u τ → (rho.blackout b₀ b₁).point.env.awake u τ = true →
      x ∈ (rho.blackout b₀ b₁).point.submit u τ → ∀ w a, τ ≤ a → dl a ≤ cut →
      dl a ≤ (rho.blackout b₀ b₁).point.horizon → (rho.blackout b₀ b₁).point.HonestAt w (dl a) →
      (rho.blackout b₀ b₁).point.AwakeOnClosed w a (dl a) →
      (rho.blackout b₀ b₁).log.TxHeld w x (dl a) := fun hle u x τ hτ hu hua hx w a hta _ _ hw ha =>
    ⟨_, hτ.trans (hta.trans (hle a).le), le_rfl, eagerTxDelivery_iff.1 htx u x τ hτ hu hua hx w _
      (hta.trans (hle a).le) hw (ha _ (hle a).le le_rfl)⟩
  refine ⟨⟨blackout_arrives h0 (fun a => ?_) (fun s a h1 _ h3 h4 => ?_) _, tx fun a => ?_⟩,
    ⟨blackout_arrives h0 (fun a => ?_) (fun s a _ _ _ _ => ?_) _, tx fun a => ?_⟩⟩
  all_goals (try rw [hE] at *); (try have := le_max_left a b₁); (try have := le_max_right a b₁)
  all_goals dsimp only [Time] at *; omega

/-- Without an outage the network is synchronous. -/
theorem blackout_psync (h0 : 0 ≤ rho.horizon) (hΔ : 1 < E.ΔAC) {b : Time} (hb : b ≤ 0)
    (htx : (rho.blackout b b).EagerTxDelivery) :
    (rho.blackout b b).log.PSync (rho.blackout b b).point 0 := by
  have h := (blackout_net h0 hΔ htx).2
  refine h.reindex (f := fun a => max a 0) (fun a => le_max_left a 0) (fun a => ?_) le_rfl
  have : max (max a 0) b = max a 0 := max_eq_left (hb.trans (le_max_right a 0))
  rw [this]

/-- **Before `b₁` nothing signed in the outage reaches anybody else.** Whatever a node has seen by a
time before `b₁` under another validator's signature, that validator released before `b₀`. -/
theorem blackout_view (hv : (rho.blackout b₀ b₁).ExecutionValid) {w : V} {i : Nat}
    (hi : i ≤ (rho.blackout b₀ b₁).events.length) (ht : (rho.blackout b₀ b₁).cutTime i < b₁)
    {o : (protoOf F E).Object} (ho : o ∈ (rho.blackout b₀ b₁).ViewIdx w i) {u : V}
    (hs : (rho.blackout b₀ b₁).signerOf o = some u) (hu : u ≠ w) :
    ∃ t < b₀, (rho.blackout b₀ b₁).releases u o t := by
  let r := rho.blackout b₀ b₁
  let G : Nat → Prop := fun k => ∃ e, r.events[k]? = some e ∧
    (e.time < b₀ ∨ e.node = w ∧ e.time < b₁)
  let P : Nat → (protoOf F E).Object → Prop := fun _ d => ∀ u, r.signerOf d = some u → u ≠ w →
    ∃ t < b₀, r.releases u d t
  have hcl := r.closed_of_sources P G (fun _ h => h)
    (by
      rintro k j ei ej ⟨e, he, h⟩ hj hei hej hn
      obtain rfl := Option.some.inj (he.symm.trans hei)
      have hle : ej.time ≤ e.time := r.time_le_of_lt hv.sorted hj he hej
      exact ⟨ej, hej, h.imp hle.trans_lt fun h => ⟨hn.trans h.1, hle.trans_lt h.2⟩⟩)
    (by
      rintro k ⟨e, he, h⟩ o ho u hs hu
      have key : ∀ v t, e.node = v → e.time = t → r.SendsAt v k t →
          (r.signerOf o = none ∨ r.signerOf o = some v) → ∃ t < b₀, r.releases u o t := by
        rintro v t rfl rfl hse hs'
        rcases hs' with hs' | hs'
        · exact absurd (hs'.symm.trans hs) (by simp)
        · obtain rfl := Option.some.inj (hs'.symm.trans hs)
          exact ⟨_, h.resolve_right fun h => hu h.1, k, hse, ho⟩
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
      obtain ⟨j, hj, e', he', hd, ho⟩ := blackout_source hk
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
  · obtain ⟨j, hj, e', he', hd, hr⟩ := blackout_source he
    exact hcl j ⟨e', he', Or.inl (hd (hkt _ he))⟩ p hr o hpo u hs hu

end Consensus.Model.Run
end
