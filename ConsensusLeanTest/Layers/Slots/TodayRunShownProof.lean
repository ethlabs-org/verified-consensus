module
public import ConsensusLeanTest.Layers.Slots.TodayRunReadSafe
public import ConsensusLeanTest.Layers.Slots.TodayRunShown
import ConsensusLeanTest.Layers.Combined.TodayCallsRecoveryProof
import ConsensusLeanTest.Layers.Slots.MapProof
import ConsensusLeanTest.Layers.Slots.TodayBlocks
import ConsensusLeanTest.Layers.Slots.TodayProof
import ConsensusLeanTest.Layers.Slots.TodayRunCalls
import ConsensusLeanTest.Layers.Slots.TodayRunEngine
import ConsensusLeanTest.Layers.Slots.TodayRunGood
import ConsensusLeanTest.Layers.Slots.TodayRunOutput
import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryLiveProof
import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryProof
import ConsensusLeanTest.Layers.Slots.TodayVoting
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
arrived (`healthyOnTime`). -/

/-! ## A slot whose votes have arrived -/

namespace Consensus.Layers.Slots.World

variable {V M B : Type} {w : World V M B} [Fintype V] [DecidableEq V]

/-- **In a healthy run a slot is on time as soon as its votes have arrived**, also if the run ends
before the slot is counted. The counting is that of `healthyGood`. -/
theorem healthyOnTime {β βK : ℚ} {g : Time} (hβ : βK ≤ 1 / 2) (hb : w.back ≤ 0) (ha : 0 ≤ w.ahead)
    (hc : 0 ≤ w.catchUp) (hS : w.Sends) (hU : w.Unforged) (hV : w.Voting)
    (hsync : w.log.PSync w.point g) (hH : w.point.HealthyOn β g w.point.horizon)
    (hcomm : w.point.CommitteeHealthyOn w.watched βK (max g 0) w.point.horizon) {s : Nat}
    (hs : max g 0 + w.catchUp + 1 ≤ w.time s 0) (h2h : w.time s 2 ≤ w.point.horizon)
    (hK : (w.committee s).Nonempty) : w.OnTime s := by
  have hg0 : max g 0 ≤ w.time s 0 := by linarith
  refine onTime_of_prompt hS hU hV ha (prompt_of_psync hsync)
    (((le_max_left g 0).trans hg0).trans (w.time_mono s (Nat.zero_le 1))) (by linarith) h2h ?_
  have h02 := w.time_mono s (show 0 ≤ 2 by omega)
  have hl : w.point.lookAhead w.ahead (w.time s 2) ≤ w.point.horizon := min_le_right _ _
  have ho : w.others s ⊆ w.committee s ∩ w.point.faultyAt w.point.horizon := by
    unfold others
    simp only [hb, ite_true]
    intro v hv
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hv
    exact Finset.mem_inter.2 ⟨h2, w.point.faultyAt_mono hl h1⟩
  have hv : w.committee s \ w.point.faultyAt w.point.horizon ⊆ w.voters s := by
    intro v hv
    obtain ⟨hK', hF'⟩ := Finset.mem_sdiff.1 hv
    refine ready_subset hS h2h (Finset.mem_inter.2 ⟨?_, hK'⟩)
    have hr : (w.view s).Ready w.catchUp v (w.time s 2) := by
      refine ⟨fun hn => hF' (w.point.faultyAt_mono hl hn), fun u hu hu' => ?_⟩
      refine hH.2 v u ?_ (hu'.trans h2h)
        fun hn => hF' (w.point.faultyAt_mono (hu'.trans h2h) hn)
      have := le_max_right 0 (w.time s 2 - w.catchUp - 1)
      linarith
    simpa [EnvPoint.readyAt] using hr
  have hF : (((w.committee s ∩ w.point.faultyAt w.point.horizon).card : Nat) : ℚ) <
      βK * ((w.committee s).card : ℚ) := by
    rw [Finset.inter_comm]
    exact hcomm (w.time s 2) (hg0.trans h02) h2h hK
  have h2 : 2 * (w.committee s ∩ w.point.faultyAt w.point.horizon).card < (w.committee s).card := by
    have := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℚ) (w.committee s).card)
    have h : (2 : ℚ) * (w.committee s ∩ w.point.faultyAt w.point.horizon).card <
        (w.committee s).card := by linarith
    exact_mod_cast h
  have := Finset.card_sdiff_add_card_inter (w.committee s) (w.point.faultyAt w.point.horizon)
  have := Finset.card_le_card ho
  have := Finset.card_le_card hv
  omega

end Consensus.Layers.Slots.World

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V}

/-- **A slot on time in the world is on time in the run**, if the run reaches the time when the
votes have arrived. -/
theorem onTimeRead [Ordered S rho hn] {c W η : Time} (hc : Clean S rho) {s : Nat}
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
  reads : ∀ s > a, (∀ i, a ≤ i → i < s → (run S rho hn c W 0).outcome.good i) →
    (run S rho hn c W 0).outcome.onTime s →
      (∀ v t i, t ≤ 4 * s + 5 →
        (run S rho hn c W 0).outcome.AllVoteFor s ((run S rho hn c W 0).within v t i).known.root) ∧
        ∀ v t i, TodayCalls.Reader (run S rho hn c W 0) v t i s →
          (∀ i, g ≤ i → i < s → v ∈ (run S rho hn c W 0).upTo i 5) → ∀ C,
            (run S rho hn c W 0).outcome.AllVoteFor s C →
              TodayCalls.Fits (run S rho hn c W 0) v t i C
  /-- Who is honest now was ready since slot `g`. -/
  ready : ∀ v τ, time E (4 * g) ≤ τ → τ ≤ rho.horizon → rho.point.HonestAt v τ →
    rho.point.Ready (19 * E.ΔAC) v τ

/-- **What users can rely on from slot `a` on**, with either setting of the switch. They can ask at
any time, and all nodes show the blocks of leaders. -/
structure Mended (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (c W : Time) (g a : Nat) (on : Bool) : Prop
    extends Served S rho hn c W 0 a on where
  valid : (text S rho hn).Valid
  start : g ≤ a
  /-- Who is honest now was ready since slot `g`. -/
  ready : ∀ v τ, time E (4 * g) ≤ τ → τ ≤ rho.horizon → rho.point.HonestAt v τ →
    rho.point.Ready (19 * E.ΔAC) v τ

/-- In a healthy run everybody who is honest is ready, once the run has been so for long enough. -/
theorem healthy_ready {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst : Time}
    {s₀ : Nat} (h : LedRun S rho A X gst s₀) (v : V) (τ : Time) (h3 : time E (4 * s₀) ≤ τ)
    (h4 : τ ≤ rho.horizon) (h5 : rho.point.HonestAt v τ) :
    rho.point.Ready (19 * E.ΔAC) v τ := by
  refine ⟨h5, fun u h6 h7 => h.healthy.2.1.2 v u ?_ (h7.trans h4) fun hf =>
    h5 (rho.point.faultyAt_mono h7 hf)⟩
  have hready : max gst 0 + ((19 : Nat) : Time) * E.ΔAC + 1 ≤ time E (4 * s₀) := h.ready
  have := (le_max_right _ _).trans h6
  push_cast at hready
  linarith

/-- **A healthy run is healed in time.** -/
private theorem healed {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst W : Time}
    {s₀ : Nat} (hc : Clean S rho) (hW : 4 * E.ΔAC ≤ W) (h : LedRun S rho A X gst s₀) :
    ∃ _ : Ordered S rho hn, ∃ a, InTime S rho A X gst s₀ a ∧
      Healed S rho hn (delays rho (goldilocksAdvert A).params.catchUp) W s₀ a := by
  have hΔ := E.ΔAC_pos
  obtain ⟨o, hV, hf, -⟩ := engineRuns (S := S) (rho := rho) (hn := hn)
    (delays rho (goldilocksAdvert A).params.catchUp) W 0 hc hW (.inl le_rfl)
  obtain ⟨H, a, hs, ha, hren⟩ := renews (hn := hn) hc hW h
  obtain ⟨h1, h2⟩ := fewOffend A gst W hc h.healthy
  have hrec := TodayCalls.recovers _ _ _ s₀ H a (params (E := E) S hn).two_le_k
    (params (E := E) S hn).two_le_c hV hf h2 members_in h1 hren
  obtain ⟨r1, r2⟩ := TodayCalls.recovers_reads (params (E := E) S hn).two_le_k
    (params (E := E) S hn).two_le_c hV hf h2 members_in h1 hren hrec.safe
  have hready : max gst 0 + ((19 : Nat) : Time) * E.ΔAC + 1 ≤ time E (4 * s₀) := h.ready
  have h19 : 0 ≤ ((19 : Nat) : Time) * E.ΔAC := Int.mul_nonneg (by norm_num) hΔ.le
  refine ⟨o, a, ha, ⟨⟨hc, hV, hf⟩, hs, hrec.safe, hrec.live, fun s hs' hz =>
    healthyGood A X gst W s₀ hc hW h s (hs.trans hs') hz, fun s hs' hz => ?_, r1, r2,
      healthy_ready h⟩⟩
  · refine onTimeRead hc hz (World.healthyOnTime (w := today S rho _ W 0)
      (β := (goldilocksAdvert A).params.β) (βK := (goldilocksAdvert A).params.βK) (g := gst)
      le_rfl le_rfl (by change 0 ≤ W; linarith) h19
      (todaySends V E S rho _ W 0 hc.valid hc.signed hc.digests (by linarith) (by
        push_cast
        linarith))
      (todayUnforged V E S rho _ W 0 hc.valid hc.signed hc.digests)
      (todayVoting V E S rho _ W 0 hc.valid hc.signed hc.digests) h.healthy.1 h.healthy.2.1 ?_
      (h.ready.trans (time_le (E := E) (by omega : 4 * s₀ ≤ 4 * s + 0))) hz ?_)
    · have := h.healthy.2.2.2
      rw [watched_eq] at this
      exact this
    · refine Finset.card_pos.1 ?_
      rw [← committee_size (hn := hn) _ _ _ hc s]
      exact committee_pos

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

/-- The node is up since slot `g`. -/
private theorem up_at {s d : Nat} (hs : g ≤ s) (hd : 4 * s + d ≤ t) :
    v ∈ (run S rho hn c W 0).upTo s d := by
  have := R.reader.slot
  obtain ⟨h1, -, h2⟩ := R.reader.up.1 t (by omega) (by omega)
  have h3 := time_le (E := E) hd
  have h4 : time E (4 * g) ≤ time E (4 * s + 0) := time_le (by omega)
  refine (upTo_eq c W 0 H.clean (s := s) (d := d) (h3.trans h2)).ge
    ⟨fun hf => h1 (rho.point.faultyAt_mono h3 hf), fun u h5 h6 => ?_⟩
  have h6 := h6.trans h3
  exact (H.ready v u (h4.trans h5) (h6.trans h2)
    fun hf => h1 (rho.point.faultyAt_mono h6 hf)).2 u (max_le ((time_nonneg _).trans h5) (by
      linarith [E.ΔAC_pos])) le_rfl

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
    fits := fun R hj => (reads R hj).2 _ _ _ R.reader fun i h1 h2 =>
      H.up_at R h1 (by have := R.reader.slot; omega)
    counts := fun {v τ t j k i} R s hs hj C hC => ?_
    votes := fun {v τ t j k i} R u s hs hj C hC => ?_
    live := fun {v τ t j k i} R n hn' hj p Q hQ => ?_ }
  · have h1 := H.counts s (H.settled_at R hs hj) C hC v
      (H.up_at R (by omega) (by have := R.reader.slot; omega))
    rcases (show s ≤ j - 1 by omega).lt_or_eq with h | rfl
    · exact (H.safe s v C (H.settled_at R hs hj) h1).2.1 _ h (H.settled_at R (by omega) (by omega))
        v (R.reader.last (by omega))
    · exact h1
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
  { H.sure.served with valid := H.valid, start := H.start, ready := H.ready }

namespace Mended

variable [Ordered S rho hn] {c W : Time} {g a : Nat} {on : Bool} (H : Mended S rho hn c W g a on)
  {v : V} {τ : Time}
include H

/-- **A user can ask at any time**, and then gets what the node shows at the end of this time. -/
theorem asks {m : Nat} (hm : g ≤ m) (hτ : time E (4 * m + 2) ≤ τ) (hz : τ ≤ rho.horizon)
    (hh : rho.point.HonestAt v τ) :
    ∃ t j i, m ≤ j ∧ shown S rho hn v τ =
      tip S rho hn v (cutMap S rho hn ((Consensus.reads rho).endCut τ)) τ ∧
        Asks S rho hn c W 0 v τ t j (cutMap S rho hn ((Consensus.reads rho).endCut τ)) i on := by
  obtain ⟨T, hT⟩ := exists_within (E := E) ((time_nonneg _).trans hτ)
  have hm2 := time_lt (hτ.trans_lt hT.2)
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  obtain ⟨i, R⟩ := asks_end (hn := hn) H.clean c W 0 (by omega) (time_step (E := E) T ▸ hT.1) hT.2
    (H.ready v τ ((time_le (by omega)).trans hτ) hz hh)
    (Int.mul_le_mul_of_nonneg_right (by norm_num) E.ΔAC_pos.le) hz
  exact ⟨T, _, i, by omega, shown_eq H.clean v τ, R⟩

omit [Fintype V] [DecidableEq V] H in
private theorem time_later (t d : Nat) : time E (t + d) = time E t + (d : Time) * E.ΔAC := by
  unfold time
  push_cast
  ring

/-- **The output is safe** from the count of slot `p` on, if outputs are on one chain and only grow
from then on. -/
theorem shownSafe {p : Nat} (hp : a ≤ p) (F : Steady S rho hn c W 0 (p + 1) on) :
    ShownSafe S rho hn (time E (4 * p + 6)) on := by
  have hg := H.start
  have hΔ := E.ΔAC_pos
  constructor
  · intro u v τ τ' h1 h2 h3 h4 h5 h6
    obtain ⟨t, j, i, hj, e, R⟩ := H.asks (m := p + 1) (by omega) h1 h3 h5
    obtain ⟨t', j', i', hj', e', R'⟩ := H.asks (m := p + 1) (by omega) h2 h4 h6
    rw [e, e']
    exact F.compatible R hj R' hj'
  · intro v τ τ' h1 h2 h3 h4
    have hh : rho.point.HonestAt v τ := fun hf => h4 (rho.point.faultyAt_mono h2 hf)
    obtain ⟨t, j, i, hj, e, R⟩ := H.asks (m := p + 1) (by omega) h1 (h2.trans h3) hh
    obtain ⟨t', j', i', hj', e', R'⟩ := H.asks (m := p + 1) (by omega) (h1.trans h2) h3 h4
    rw [e, e']
    exact F.grows R hj (cutMap_mono S rho hn
      (show (Consensus.reads rho).endCut τ ≤ (Consensus.reads rho).endCut τ'
        from Nat.findGreatest_mono_left (fun _ h => le_trans h h2) _)) R'
  · intro u v τ τ' h1 h2 h3 h4 h5
    have h6 : τ ≤ τ' := by
      have : 0 ≤ ahead on * E.ΔAC := Int.mul_nonneg (by cases on <;> decide) hΔ.le
      linarith
    obtain ⟨t, j, i, hj, e, R⟩ := H.asks (m := p + 1) (by omega) h1 (h6.trans h3) h4
    obtain ⟨t', j', i', hj', e', R'⟩ := H.asks (m := p + 1) (by omega) (h1.trans h6) h3 h5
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
theorem brings_healed [Ordered S rho hn] {on : Bool} {A : ContractAssumptions S}
    {X : (goldilocksAdvert A).Idx} {gst W z : Time} {s₀ a : Nat} (h : LedRun S rho A X gst s₀)
    (H : Mended S rho hn (delays rho (goldilocksAdvert A).params.catchUp) W s₀ a on)
    (hled : LedOn (shapeLeaders S) (goldilocksAdvert A) rho .available X
      (readyFrom (goldilocksAdvert A) rho gst) z) (hz : z ≤ rho.horizon) :
    Brings S rho hn (delays rho (goldilocksAdvert A).params.catchUp) W 0 a (X.1 : Nat) z
      on := by
  have h0 := h.ready.trans (time_le (E := E) (Nat.mul_le_mul_left 4 H.start))
  refine brings (X := X.1) H.clean H.valid h.healthy.1 ?_ hled h0 hz
  have h1 : max gst 0 + ((19 : Nat) : Time) * E.ΔAC + 1 ≤ _ := h0
  have := Int.mul_nonneg (Int.natCast_nonneg 19) E.ΔAC_pos.le
  linarith [le_max_left gst 0]

/-- **By the heal point outputs are on one chain and only grow**, from the count of some slot `p`
on. -/
theorem settles_off {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst : Time}
    {s₀ : Nat} (hc : Clean S rho) (h : LedRun S rho A X gst s₀) :
    ∃ _ : Ordered S rho hn, ∃ a p, InTime S rho A X gst s₀ a ∧
      4 * p ≤ 4 * s₀ + 32 * S.k + 44 * (X.1 : Nat) + 24 * S.δt + 5 * A.signGap + 50 ∧
        time E (4 * p + 7) ≤ healFrom (goldilocksAdvert A) rho .available X gst ∧ a < p ∧
          Mended S rho hn (delays rho (goldilocksAdvert A).params.catchUp) (4 * E.ΔAC) s₀ a
            false ∧
            Steady S rho hn (delays rho (goldilocksAdvert A).params.catchUp) (4 * E.ΔAC) 0
              (p + 1) false := by
  obtain ⟨o, a, ha, H⟩ := healed (hn := hn) hc (W := 4 * E.ΔAC) le_rfl h
  -- the slots up to `a + X` are over by the heal point
  have h0 : 4 * a ≤ _ + 50 := ha.1
  have hheal : time E (4 * (a + (X.1 : Nat)) + 7) ≤
      healFrom (goldilocksAdvert A) rho .available X gst :=
    (time_le (by omega)).trans (by_heal h le_rfl)
  obtain ⟨n, p, Q, h1, h2, h3, h4, -⟩ := brings_healed h H.mended h.led h.reached a le_rfl
    ((time_le (by omega)).trans hheal)
  refine ⟨o, a, n + 1, ha, by omega, (time_le (by omega)).trans hheal, by omega,
    H.mended, H.sure.steady (H.voted (by omega) (Q := Q.block) (by omega) fun m hm hz v hv => ?_)
      (by omega)⟩
  have good : ∀ i ≥ a, i ≤ m → (healthyRun S rho hn A (4 * E.ΔAC)).outcome.good i :=
    fun i h5 h6 => H.good i h5 ((time_le (by omega)).trans hz)
  exact H.live n p Q ⟨fun i h5 h6 => good i h5 (by omega), h1, .inr (by omega)⟩ h3 trivial m
    (by omega) (fun i h5 h6 => good i (by omega) h6) v hv

/-- **A healthy run is mended in time.** -/
theorem mended_off {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst W : Time}
    {s₀ : Nat} (hc : Clean S rho) (hW : 4 * E.ΔAC ≤ W) (h : LedRun S rho A X gst s₀) :
    ∃ _ : Ordered S rho hn, ∃ a, InTime S rho A X gst s₀ a ∧
      Mended S rho hn (delays rho (goldilocksAdvert A).params.catchUp) W s₀ a false :=
  let ⟨o, a, ha, H⟩ := healed hc hW h
  ⟨o, a, ha, H.mended⟩

end Consensus.Layers.Slots.TodayRun
end
