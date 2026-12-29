module
public import ConsensusLeanLayers.Slots.TodayRunCatchUp
public import ConsensusLeanLayers.Slots.TodayRunReadSafe
public import ConsensusLeanLayers.Slots.TodayRunShown
import ConsensusLeanLayers.Combined.TodayCallsRecoveryProof
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.TodayBlocks
import ConsensusLeanLayers.Slots.TodayProof
import ConsensusLeanLayers.Slots.TodayRunBacked
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunCalls
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunGood
import ConsensusLeanLayers.Slots.TodayRunOutput
import ConsensusLeanLayers.Slots.TodayRunRecoveryLiveProof
import ConsensusLeanLayers.Slots.TodayRunRecoveryProof
import ConsensusLeanLayers.Slots.TodayVoting
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.ReadPoint
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # What users see once today's engine has recovered: the proof

`TodayRunShownRead` says what a node shows in one state, and what a run has to give for the output
to be safe (`Sure`). Once the chain has recovered in slot `a`, a run gives this (`Healed.sure`).

An old record may still lie on a branch that the chain has left. So everybody votes for what a node
shows (`Followed`) only once all nodes have confirmed a block that is newer than slot `a`
(`Healed.voted`). A leader brings such a block by the heal point (`settles_off`).

The last slot need not be good: the run may end before its count. It is enough that its votes have
arrived (`worldGood`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V}

/-- **A slot on time in the world is on time in the run**, if the run reaches the time when the
votes have arrived. -/
theorem onTimeRead [Ordered S rho hn] {c W η : Time} (hc : Faithful S rho) {s : Nat}
    (hz : time E (4 * s + 2) ≤ rho.horizon) (h : (today S rho c W η).OnTime s) :
    (run S rho hn c W η).outcome.onTime s := by
  have reads : ∀ v ∈ (run S rho hn c W η).paper.up s 2, v ∈ (today S rho c W η).up s 2 ∧ _ :=
    fun v hv => by
      have hv := (upTo_eq c W η hc (s := s) (d := 2) hz).le
        (hv.resolve_right fun h => absurd h.1 (by decide))
      exact ⟨hv, reads_world hc (by omega) (by omega) hz hv⟩
  have hat : ∀ v, (run S rho hn c W η).at v (4 * s + 2) =
      (run S rho hn c W η).state v (4 * s + 2) := fun v => TodayCalls.at_id (by omega)
  refine ⟨fun x hx v hv => ?_, fun x hx v hv hr => ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := reads v hv
    change (x, _) ∈ Layers.Node.by' (((run S rho hn c W η).at v (4 * s + 2)).votes s) (4 * s + 6)
    rw [hat]
    exact (h2 _ _).2 (h.arrive x hx v h1)
  · obtain ⟨h1, -, h2, h3⟩ := reads v hv
    change ((run S rho hn c W η).at v (4 * s + 2)).known.root ≤ _ at hr
    change _ ∈ ((run S rho hn c W η).at v (4 * s + 2)).known.chains
    rw [hat] at hr ⊢
    exact (h2 _).2 (h.block x hx v h1 (h3 _ hr))
  · change (↑((today S rho c W η).others s) : Set V).ncard <
      (↑((today S rho c W η).voters s) : Set V).ncard
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact h.majority

/-! ## A healed run -/

/-- **What holds in a healthy run from slot `a` on**, in which it has recovered. The nodes were up
since slot `g`. -/
structure Healed (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (c W : Time) (g a : Nat) : Prop
    extends Based S rho hn c W 0 where
  start : g ≤ a
  safe : (run S rho hn c W 0).outcome.Safe 1 a
  live : (run S rho hn c W 0).outcome.Live 1 a
  good : ∀ s ≥ a, time E (4 * s + 2) ≤ rho.horizon → (run S rho hn c W 0).outcome.good s
  onTime : ∀ s ≥ a, time E (4 * s + 2) ≤ rho.horizon → (run S rho hn c W 0).outcome.onTime s
  counts : ∀ s, (run S rho hn c W 0).outcome.Settled 1 a s → ∀ C,
    (run S rho hn c W 0).outcome.AllVoteFor s C → ∀ v ∈ (run S rho hn c W 0).outcome.awake s,
      (run S rho hn c W 0).outcome.confirms v s C
  carries : ∀ s, (run S rho hn c W 0).outcome.Settled 1 a s → ∀ C,
    (run S rho hn c W 0).outcome.AllVoteFor s C → (run S rho hn c W 0).outcome.AllVoteFor (s + 1) C
  reads : ∀ s > a, (∀ i, a ≤ i → i < s → (run S rho hn c W 0).outcome.good i) →
    (run S rho hn c W 0).outcome.onTime s →
      (∀ v t i, t ≤ 4 * s + 5 →
        (run S rho hn c W 0).outcome.AllVoteFor s ((run S rho hn c W 0).within v t i).known.root) ∧
        ∀ v t i, TodayCalls.Reader (run S rho hn c W 0) v t i s →
          (∀ i, g ≤ i → i < s → i ≤ a → v ∈ (run S rho hn c W 0).upTo i 5) → ∀ C,
            (run S rho hn c W 0).outcome.AllVoteFor s C →
              TodayCalls.Fits (run S rho hn c W 0) v t i C
  /-- Nobody honest slept from slot `g` to slot `a`. -/
  awake : ∀ v t, time E (4 * g) ≤ t → t ≤ time E (4 * a + 5) → rho.point.HonestAt v t →
    E.awake v t = true

/-- **What users can rely on from slot `a` on**, with either setting of the switch. They can ask at
any time, and all nodes show the blocks of leaders. -/
structure Mended (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (c W : Time) (g a : Nat) (on : Bool) : Prop
    extends Served S rho hn c W 0 a on where
  valid : (text S rho hn).Valid (counts S rho hn)
  start : g ≤ a

/-- **Who is honest was ready since slot `g`**, at any time of the run. -/
@[expose] def AllReady (rho : Run (compiled (goldilocks S)) E) (g : Nat) : Prop :=
  ∀ v τ, time E (4 * g) ≤ τ → τ ≤ rho.horizon → rho.point.HonestAt v τ →
    rho.point.Ready (catchUp rho) v τ

/-- In a healthy run everybody who is honest is ready, once the run has been so for long enough. -/
theorem healthy_ready {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst W : Time}
    {s₀ : Nat} (h : ServiceRun S rho A X gst s₀ W rho.horizon) : AllReady rho s₀ := by
  intro v τ h3 h4 h5
  refine ⟨h5, fun u h6 h7 => h.service.awake v u ?_ (h7.trans h4) fun hf =>
    h5 (rho.point.faultyAt_mono h7 hf)⟩
  have hready := ready_le h.ready
  have := (le_max_right _ _).trans h6
  linarith

/-- **A healthy run is healed in time.** -/
private theorem healed {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx}
    {gst W till : Time} {s₀ : Nat} (hc : Faithful S rho)
    (hQ : Counted S rho hn till) (hW : 4 * E.ΔAC ≤ W)
    (h : ServiceRun S rho A X gst s₀ W till) :
    ∃ _ : Ordered S rho hn, ∃ a, InTime S rho A X gst s₀ a ∧
      Healed S rho hn (delays rho (healthyAdvert A).params.catchUp) W s₀ a := by
  have hΔ := E.ΔAC_pos
  have o := ordered (hn := hn) hc
  have hV := textValid (hn := hn) hc
  have hf := engineFollows (hn := hn) hc (c := delays rho (healthyAdvert A).params.catchUp) hW
    (.inl le_rfl)
  obtain ⟨H, a, hs, ha, hren⟩ := renews (hn := hn) hc hQ hW h
  have h1 := binds hc hQ
  have h2 := backed hc hQ.faulty (c := delays rho (healthyAdvert A).params.catchUp) (W := W)
    (η := 0)
  have hrec := TodayCalls.recovers_of (params (E := E) S hn).two_le_k
    (params (E := E) S hn).two_le_c hV hf h2 members_in h1 hren
  obtain ⟨r1, r3, r2⟩ := TodayCalls.recovers_reads (params (E := E) S hn).two_le_k
    (params (E := E) S hn).two_le_c hV hf h2 members_in h1 hren hrec.safe
  have hready : max gst 0 + catchUp rho + 1 ≤ time E (4 * s₀) := h.ready
  have c12 := catchUp_ge (rho := rho)
  refine ⟨o, a, ha, ⟨⟨hc, hV, hf, _, h2⟩, hs, hrec.safe, hrec.live, fun s hs' hz =>
    serviceGood hc hW h (hs.trans hs') hz, fun s hs' hz =>
      onTimeRead hc hz (worldGood hn hc hW h (hs.trans hs') hz).2, r1, r3, r2,
      fun v t h4 h5 => h.service.awake v t (by linarith)
        ((h5.trans (time_le (by omega))).trans (ha.2.trans h.reached))⟩⟩

namespace Healed

variable [Ordered S rho hn] {c W : Time} {g a : Nat}

variable (H : Healed S rho hn c W g a) {v : V} {τ : Time} {t j k i : Nat}
include H

variable (R : Asks S rho hn c W 0 v τ t j k i)
include R

private theorem settled_at {s : Nat} (hs : a ≤ s) (hj : s < j) :
    (run S rho hn c W 0).outcome.Settled 1 a s := by
  have := R.reader.slot
  exact ⟨fun i h1 h2 => H.good i h1 (((time_le (by omega)).trans R.low).trans R.reached), hs,
    .inr (by omega)⟩

/-- The node was up from slot `g` to slot `a`. -/
private theorem up_at {s d : Nat} (hs : g ≤ s) (hd : 4 * s + d ≤ t) (ha : 4 * s + d ≤ 4 * a + 5) :
    v ∈ (run S rho hn c W 0).upTo s d := by
  have := R.reader.slot
  obtain ⟨h1, -, h2⟩ := R.reader.up.1 t (by omega) (by omega)
  have h3 := time_le (E := E) hd
  have h4 : time E (4 * g) ≤ time E (4 * s + 0) := time_le (by omega)
  refine (upTo_eq c W 0 H.clean (s := s) (d := d) (h3.trans h2)).ge
    ⟨fun hf => h1 (rho.point.faultyAt_mono h3 hf), fun u h5 h6 => ?_⟩
  exact H.awake v u (h4.trans h5) (h6.trans (time_le ha))
    fun hf => h1 (rho.point.faultyAt_mono (h6.trans h3) hf)

omit R in
/-- **A healed run is sure** of what everybody votes for. -/
theorem sure : Sure S rho hn c W 0 a (a + 1) := by
  have hg := H.start
  have reads {v τ t j k i} (R : Asks S rho hn c W 0 v τ t j k i) (hj : a + 1 ≤ j) :=
    H.reads j hj (fun i h1 h2 => (H.settled_at R h1 h2).1 i h1 le_rfl) (H.onTime j (by omega)
      (((time_le R.reader.slot.1).trans R.low).trans R.reached))
  refine { H.toBased with
    near := ⟨by omega, le_rfl⟩
    onTime := fun j hj => H.onTime j (by omega)
    roots := fun R hj => (reads R hj).1 _ _ _ R.reader.slot.2
    fits := fun R hj => (reads R hj).2 _ _ _ R.reader fun i h1 h2 h3 =>
      H.up_at R h1 (by have := R.reader.slot; omega) (by omega)
    counts := fun {v τ t j k i} R s hs hj C hC => ?_
    votes := fun {v τ t j k i} R u s hs hj C hC => ?_
    live := fun {v τ t j k i} R n hn' hj p Q hQ => ?_ }
  · have all : ∀ m, s + m < j → (run S rho hn c W 0).outcome.AllVoteFor (s + m) C := by
      intro m
      induction m with
      | zero => exact fun _ => hC
      | succ m ih =>
        exact fun h =>
          H.carries (s + m) (H.settled_at R (by omega) (by omega)) C (ih (by omega))
    have h := all (j - 1 - s) (by omega)
    rw [show s + (j - 1 - s) = j - 1 by omega] at h
    exact H.counts (j - 1) (H.settled_at R (by omega) (by omega)) C h v (R.reader.last (by omega))
  · have := (H.safe s u C (H.settled_at R hs hj) hC).1 (j - 1) (by omega)
      (H.settled_at R (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at this
  · exact H.live n p Q (H.settled_at R hn' (by omega)) hQ trivial (j - 1) (by omega)
      (fun i h1 h2 => (H.settled_at R (s := i) (by omega) (by omega)).1 i (by omega) le_rfl) v
        (R.reader.last (by omega))

omit R in
/-- **Everybody votes for what a node shows** from the count of slot `p` on, if every node has then
confirmed a block that is newer than slot `a`: no record is older then. -/
theorem voted {p : Nat} (hp : a < p) {Q : Name S rho hn} (hQ : a < (text S rho hn).slot Q)
    (h : ∀ n ≥ p, time E (4 * n + 6) ≤ rho.horizon → ∀ v ∈ (run S rho hn c W 0).outcome.awake n,
      (run S rho hn c W 0).outcome.confirms v n Q) : Followed S rho hn c W 0 (p + 1) := by
  intro v τ t j k i R hj
  have hs := R.reader.slot
  have hc := h (j - 1) (by omega) (((time_le (by omega)).trans R.low).trans R.reached) v
    (R.reader.last (by omega))
  refine H.sure.followed R (by omega) fun s _ _ hin => ?_
  have hf := H.sure.fits R (by omega) Q (H.sure.votes R v (j - 1) (by omega) (by omega) Q hc)
  have hin := ((TodayCalls.fine (r := run S rho hn c W 0) v (4 * s + 6)).1.sane).below _ hin Q
    (R.kept H.toBased (by omega) hc hf.root)
  have := slot_le_of_has H.clean H.valid hin
  omega

end Healed

/-- What this gives users. -/
theorem Healed.mended [Ordered S rho hn] {c W : Time} {g a : Nat} (H : Healed S rho hn c W g a) :
    Mended S rho hn c W g a false :=
  { H.sure.served with valid := H.valid, start := H.start }

namespace Mended

variable [Ordered S rho hn] {c W : Time} {g a : Nat} {on : Bool} (H : Mended S rho hn c W g a on)
  {v : V} {τ : Time}
include H

/-- **A user can ask at any time**, and then gets what the node shows at the end of this time. -/
theorem asks (hr : AllReady rho g) {m : Nat} (hm : g ≤ m)
    (hτ : time E (4 * m + 2) ≤ τ) (hz : τ ≤ rho.horizon) (hh : rho.point.HonestAt v τ) :
    ∃ t j i, m ≤ j ∧ shown S rho hn v τ =
      tip S rho hn v (cutMap S rho hn ((Consensus.reads rho).endCut τ)) τ ∧
        Asks S rho hn c W 0 v τ t j (cutMap S rho hn ((Consensus.reads rho).endCut τ)) i on := by
  obtain ⟨T, hT⟩ := exists_within (E := E) ((time_nonneg _).trans hτ)
  have hm2 := time_lt (hτ.trans_lt hT.2)
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  obtain ⟨i, R⟩ := asks_end (hn := hn) H.clean c W 0 (by omega) (time_step (E := E) T ▸ hT.1) hT.2
    (hr v τ ((time_le (by omega)).trans hτ) hz hh)
    (by linarith [catchUp_ge (rho := rho), E.ΔAC_pos]) hz
  exact ⟨T, _, i, by omega, shown_eq H.clean v τ, R⟩

omit [Fintype V] [DecidableEq V] H in
private theorem time_later (t d : Nat) : time E (t + d) = time E t + (d : Time) * E.ΔAC := by
  unfold time
  push_cast
  ring

/-- **The output is safe** from the count of slot `p` on, if outputs are on one chain and only grow
from then on. -/
theorem shownSafe (hr : AllReady rho g) {p : Nat} (hp : a ≤ p)
    (F : Steady S rho hn c W 0 (p + 1) on) :
    ShownSafe S rho hn (time E (4 * p + 6)) on := by
  have hg := H.start
  have hΔ := E.ΔAC_pos
  constructor
  · intro u v τ τ' h1 h2 h3 h4 h5 h6
    obtain ⟨t, j, i, hj, e, R⟩ := H.asks hr (m := p + 1) (by omega) h1 h3 h5
    obtain ⟨t', j', i', hj', e', R'⟩ := H.asks hr (m := p + 1) (by omega) h2 h4 h6
    rw [e, e']
    exact F.compatible R hj R' hj'
  · intro v τ τ' h1 h2 h3 h4
    have hh : rho.point.HonestAt v τ := fun hf => h4 (rho.point.faultyAt_mono h2 hf)
    obtain ⟨t, j, i, hj, e, R⟩ := H.asks hr (m := p + 1) (by omega) h1 (h2.trans h3) hh
    obtain ⟨t', j', i', hj', e', R'⟩ := H.asks hr (m := p + 1) (by omega) (h1.trans h2) h3 h4
    rw [e, e']
    exact F.grows R hj (cutMap_mono S rho hn
      (show (Consensus.reads rho).endCut τ ≤ (Consensus.reads rho).endCut τ'
        from Nat.findGreatest_mono_left (fun _ h => le_trans h h2) _)) R'
  · intro u v τ τ' h1 h2 h3 h4 h5
    have h6 : τ ≤ τ' := by
      have : 0 ≤ ahead on * E.ΔAC := Int.mul_nonneg (by cases on <;> decide) hΔ.le
      linarith
    obtain ⟨t, j, i, hj, e, R⟩ := H.asks hr (m := p + 1) (by omega) h1 (h6.trans h3) h4
    obtain ⟨t', j', i', hj', e', R'⟩ := H.asks hr (m := p + 1) (by omega) (h1.trans h6) h3 h5
    have := R.reader.slot
    have := R'.reader.slot
    have h7 : ∀ d : Nat, (d : Time) = ahead on → t + d ≤ t' := fun d hd => by
      have htt : time E (t + d) < time E (t' + 1) := by
        have := time_later (E := E) t d
        have := R.low
        have := R'.high
        rw [hd] at *
        linarith
      have := time_lt htt
      omega
    rw [e, e']
    refine F.spreads R hj R' ?_
    cases on with
    | false =>
      have := h7 4 rfl
      change j < j'
      omega
    | true =>
      have := h7 10 rfl
      change t / 4 + 1 < j'
      omega

end Mended

/-! ## By the heal point -/

/-- Leaders bring all transactions in a healed run, as long as they come. -/
theorem brings_healed [Ordered S rho hn] {on : Bool} {A : HealthyAssumptions S}
    {X : (healthyAdvert A).Idx} {gst W till z : Time} {s₀ a : Nat}
    (h : ServiceRun S rho A X gst s₀ W till)
    (H : Mended S rho hn (delays rho (healthyAdvert A).params.catchUp) W s₀ a on)
    (hled : LedOn (shapeLeaders S) (healthyAdvert A) rho .available X
      (readyFrom (healthyAdvert A) rho gst) z) (hz : z ≤ rho.horizon) :
    Brings S rho hn (delays rho (healthyAdvert A).params.catchUp) W 0 a (X.1 : Nat) z
      on := by
  have h0 := h.ready.trans (time_le (E := E) (Nat.mul_le_mul_left 4 H.start))
  refine brings (X := X.1) H.clean H.valid h.service.sync ?_ hled h0 hz
  have h1 : max gst 0 + catchUp rho + 1 ≤ _ := h0
  have c12 := catchUp_ge (rho := rho)
  linarith [le_max_left gst 0, E.ΔAC_pos]

/-- **By the heal point outputs are on one chain and only grow**, from the count of some slot `p`
on. -/
theorem settles_off {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst W till : Time}
    {s₀ : Nat} (hc : Faithful S rho) (hQ : Counted S rho hn till) (hW : 4 * E.ΔAC ≤ W)
    (h : ServiceRun S rho A X gst s₀ W till) :
    ∃ _ : Ordered S rho hn, ∃ a p, InTime S rho A X gst s₀ a ∧
      p ≤ s₀ + Today.resetSlots S.k (X.1 : Nat) S.δt + (X.1 : Nat) ∧
        time E (4 * p + 7) ≤ healFrom (healthyAdvert A) rho .available X gst ∧ a < p ∧
          Mended S rho hn (delays rho (healthyAdvert A).params.catchUp) W s₀ a
            false ∧
            Steady S rho hn (delays rho (healthyAdvert A).params.catchUp) W 0
              (p + 1) false := by
  obtain ⟨o, a, ha, H⟩ := healed (hn := hn) hc hQ hW h
  -- the slots up to `a + X` are over by the heal point
  have h0 := ha.1
  rw [Today.resetSlots_eq] at h0
  have hk := S.two_le_k
  have hheal : time E (4 * (a + (X.1 : Nat)) + 7) ≤
      healFrom (healthyAdvert A) rho .available X gst :=
    (time_le (by omega)).trans (by_heal h le_rfl)
  obtain ⟨n, p, Q, h1, h2, h3, h4, -⟩ := (brings_healed h H.mended h.led
    (h.reached.trans h.service.within)).next le_rfl
    ((time_le (by omega)).trans hheal)
  refine ⟨o, a, n + 1, ha, by have := ha.1; omega, (time_le (by omega)).trans hheal, by omega,
    H.mended, H.sure.steady (H.voted (by omega) (Q := Q.block) (by omega) fun m hm hz v hv => ?_)
      (by omega)⟩
  have good : ∀ i ≥ a, i ≤ m → (healthyRun S rho hn A W).outcome.good i :=
    fun i h5 h6 => H.good i h5 ((time_le (by omega)).trans hz)
  exact H.live n p Q ⟨fun i h5 h6 => good i h5 (by omega), h1, .inr (by omega)⟩ h3 trivial m
    (by omega) (fun i h5 h6 => good i (by omega) h6) v hv

/-- **A healthy run is mended in time.** -/
theorem mended_off {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst W till : Time}
    {s₀ : Nat} (hc : Faithful S rho) (hQ : Counted S rho hn till) (hW : 4 * E.ΔAC ≤ W)
    (h : ServiceRun S rho A X gst s₀ W till) :
    ∃ _ : Ordered S rho hn, ∃ a, InTime S rho A X gst s₀ a ∧
      Mended S rho hn (delays rho (healthyAdvert A).params.catchUp) W s₀ a false :=
  let ⟨o, a, ha, H⟩ := healed hc hQ hW h
  ⟨o, a, ha, H.mended⟩

end Consensus.Layers.Slots.TodayRun
end
