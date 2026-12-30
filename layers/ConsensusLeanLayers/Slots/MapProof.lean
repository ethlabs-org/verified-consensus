module
public import ConsensusLeanLayers.Slots.Map
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.Lemmas.Problem.SleepyIn
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Today's situations give good slots

The proofs of `Joined`, `Members`, `OnParent`, `SleepyGood`, `SleepyReaches` and `OutageMapped`,
and of `goodFrom`, by which a healthy run has good slots. A network that is prompt over
a slot (`Prompt`) gives the three parts of a good slot that are about messages (`onTime_of_prompt`,
`good_of_prompt`): it brings a message to a node, and the node admits the vote it carries, because
the message came within the slot's window (`admitted`), and the block it brings (`took`). Today's
network conditions are prompt: synchrony from `g` after `g`, and the network of an outage up to its
start and from its end. The clause for transactions gives `SleepyReaches`. The fourth part, that the
voters outnumber the others, is the committee condition of each situation. -/

namespace Consensus.Layers.Slots.World

open Consensus

variable {V M B : Type} (w : World V M B)

theorem time_nonneg (s d : Nat) : 0 ≤ w.time s d :=
  Int.mul_nonneg (Int.natCast_nonneg _) w.point.env.ΔAC_pos.le

theorem time_succ (s d : Nat) : w.time s (d + 1) = w.time s d + w.point.env.ΔAC := by
  unfold time
  push_cast
  ring

theorem time_next (s d : Nat) : w.time (s + 1) d = w.time s (d + 4) := by
  unfold time
  push_cast
  ring

theorem time_mono (s : Nat) {d d' : Nat} (h : d ≤ d') : w.time s d ≤ w.time s d' :=
  Int.mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left h _)
    w.point.env.ΔAC_pos.le

theorem time_le {s s' : Nat} (h : s ≤ s') (d : Nat) : w.time s d ≤ w.time s' d :=
  Int.mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4 * s + d ≤ 4 * s' + d))
    w.point.env.ΔAC_pos.le

variable {w}

theorem honest_mono {v : V} {t t' : Time} (h : t ≤ t') (hv : w.point.HonestAt v t') :
    w.point.HonestAt v t := fun hn => hv (w.point.faultyAt_mono h hn)

/-- **The network is prompt from `lo` to `hi`**: what an honest node sends at `t`, every honest
node has one delay after `a`, for `a` from `t` and from `lo` on and that delay up to `hi`, if it is
awake in between. -/
def Prompt (w : World V M B) (lo hi : Time) : Prop :=
  ∀ v u m t a, w.log.sent v m t → w.point.HonestAt v t → ¬ w.log.slow m → t ≤ a → lo ≤ a →
    a + w.point.env.ΔAC - 1 ≤ hi → w.point.HonestAt u (a + w.point.env.ΔAC - 1) →
    w.point.AwakeOnClosed u a (a + w.point.env.ΔAC - 1) →
    w.log.Held w.point u m (a + w.point.env.ΔAC - 1)

/-- Synchrony from `g` is prompt from `g` on. -/
theorem prompt_of_psync {g : Time} (hs : w.log.PSync w.point g) : w.Prompt g w.point.horizon := by
  intro v u m t a hsent hv hm hta ha hd hu haw
  have h := hs.msgs v m t hsent hv hm u a hta
  simp only [max_eq_left ha] at h
  exact h hd hd hu haw

/-- Synchrony until `b` is prompt up to `b`. -/
theorem prompt_of_syncUntil {b : Time} (hs : w.log.SyncUntil w.point b) :
    w.Prompt 0 (min b w.point.horizon) := fun v u m t a hsent hv hm hta _ hd hu haw =>
  hs.msgs v m t hsent hv hm u a hta (hd.trans (min_le_left _ _)) (hd.trans (min_le_right _ _)) hu
    haw

/-- A message that nodes pass on and that a node has, an honest node had sent by then: the node
itself, or the sender, since nobody receives its message before it is sent or it turns faulty. -/
theorem sent_before (hU : w.Unforged) {m : M} (hm : w.Passes m) {v u : V} {t t' : Time}
    (hsent : w.log.sent v m t) (hv : w.point.HonestAt v t)
    (hsr : w.log.sent u m t' ∨ w.log.recv u m t') (hu : w.point.HonestAt u t') :
    ∃ v' t₀, w.log.sent v' m t₀ ∧ w.point.HonestAt v' t₀ ∧ t₀ ≤ t' := by
  rcases hsr with h | h
  · exact ⟨u, t', h, hu, le_rfl⟩
  · by_cases hvt : w.point.HonestAt v t'
    · obtain ⟨t₀, h0, hs0⟩ := hU.received m v t u t' hm hsent hv h hu hvt
      exact ⟨v, t₀, hs0, honest_mono h0 hvt, h0⟩
    · exact ⟨v, t, hsent, hv, le_of_not_ge fun hle => hvt (honest_mono hle hv)⟩

/-- Who is awake for long was awake for less (`Chain.Run.Follows.before`). -/
theorem up_mono {s d d' : Nat} (h : d ≤ d') : w.up s d' ⊆ w.up s d := fun _ hv =>
  ⟨honest_mono (w.time_mono s h) hv.1, fun u hu hu' => hv.2 u hu (hu'.trans (w.time_mono s h))⟩

/-- A node that is up for `d + 1` delays is honest and awake for the delay after `d` delays. -/
theorem up_window {s d : Nat} {v : V} (hv : v ∈ w.up s (d + 1)) :
    w.time s d + w.point.env.ΔAC - 1 ≤ w.time s (d + 1) ∧
      w.point.HonestAt v (w.time s d + w.point.env.ΔAC - 1) ∧
      w.point.AwakeOnClosed v (w.time s d) (w.time s d + w.point.env.ΔAC - 1) := by
  have h1 : w.time s d + w.point.env.ΔAC - 1 ≤ w.time s (d + 1) := by
    rw [w.time_succ]
    linarith
  exact ⟨h1, honest_mono h1 hv.1, fun u hu hu' =>
    hv.2 u ((w.time_mono s (Nat.zero_le d)).trans hu) (hu'.trans h1)⟩

/-- **In a sleepy run transactions reach everybody.** -/
theorem sleepyReaches : w.SleepyReaches := by
  intro hsync s hh s₀ hs v x ⟨τ, h1, h2, hv, ha, hx⟩ u hu
  obtain ⟨b1, b2, b3⟩ := up_window (up_mono (show 0 + 1 ≤ 4 by omega) hu)
  have b0 : w.time s 0 + w.point.env.ΔAC - 1 ≤ w.point.horizon :=
    (b1.trans (w.time_mono s (by omega))).trans hh
  have hτ : τ ≤ w.time s 0 := h2.le.trans (w.time_le hs 0)
  have h := hsync.txs v x τ ((w.time_nonneg s₀ 0).trans h1) hv ha hx u (w.time s 0) hτ
  simp only [max_eq_left (w.time_nonneg s 0)] at h
  obtain ⟨τ', h0, hle, hin⟩ := h b0 b0 b2 b3
  refine ⟨τ', h0, hle.trans ?_, hin⟩
  have := w.time_mono s (show 1 ≤ 4 by omega)
  rw [w.time_succ] at this
  rw [w.time_next]
  linarith

/-- What a voter is. -/
theorem voter_spec {s : Nat} {x : V} (hx : x ∈ w.voters s) :
    x ∈ w.committee s ∧ (w.view s).HonestAt x (w.time s 2) ∧
      (∃ t ≤ w.time s 1, w.Votes s x t) ∧ (w.back ≤ 0 ∨
        w.point.AwakeOnClosed x (max 0 (w.time s 2 - w.catchUp - 1)) (w.time s 0)) :=
  w.mem_voters.1 hx

/-- Who is honest in the view of a slot is honest as far as the look-ahead reaches. -/
theorem view_honest {s : Nat} {x : V} (hx : (w.view s).HonestAt x (w.time s 2)) {t : Time}
    (ht : t ≤ w.time s 2 + w.ahead) (hh : t ≤ w.point.horizon) : w.point.HonestAt x t :=
  honest_mono (t' := w.point.lookAhead w.ahead (w.time s 2)) (le_min ht hh) hx

/-- A voter is honest 2 delays into its slot. -/
theorem voter_honest (ha : 0 ≤ w.ahead) {s : Nat} (hh : w.time s 2 ≤ w.point.horizon) {x : V}
    (hx : x ∈ w.voters s) : w.point.HonestAt x (w.time s 2) :=
  view_honest (voter_spec hx).2.1 (by linarith) hh

/-- A voter has sent its vote 1 delay into the slot, honest, with the block that it votes for. -/
theorem voter_cast (hV : w.Voting) (ha : 0 ≤ w.ahead) {s : Nat} (hh : w.time s 2 ≤ w.point.horizon)
    {x : V} (hx : x ∈ w.voters s) : ∃ t ≤ w.time s 1, w.Votes s x t ∧ w.point.HonestAt x t ∧
      w.vote s x ∈ w.taken x t ∧ ∀ i, s ≤ i + 1 → w.point.AwakeOnClosed x (w.time i 0) t := by
  obtain ⟨t, ht, hvt⟩ := (voter_spec hx).2.2.1
  have h12 := w.time_mono s (show 1 ≤ 2 by omega)
  have hxt := honest_mono (ht.trans h12) (voter_honest ha hh hx)
  obtain ⟨t', ht', hvt', h1, -, hb, haw⟩ := hV.cast s x t hvt hxt
  exact ⟨t', h1, hvt', honest_mono ht' hxt, hb, haw⟩

/-- **Who votes in a slot was awake from the start of the one before**, until it voted. -/
theorem joined : w.Joined := by
  intro ha hV s hh v hv
  obtain ⟨t, ht, hvt, hvh, -, haw⟩ := voter_cast hV ha hh hv
  refine ⟨t, ?_, hvt, hvh, haw s le_rfl⟩
  rw [show w.time s 5 = w.time (s + 1) 1 from (w.time_next s 1).symm]
  exact ht

variable [Fintype V] [DecidableEq V]

/-- **Every ready member is on duty.** -/
theorem ready_duty {s : Nat} : w.ready s ⊆ w.onDuty s := by
  intro x hx
  obtain ⟨hr, hK⟩ := Finset.mem_inter.1 hx
  have hr : (w.view s).Ready w.catchUp x (w.time s 2) := by
    simpa [EnvPoint.readyAt] using hr
  exact w.mem_onDuty.2 ⟨hK, hr.1, fun u hu hu' =>
    hr.2 u hu (hu'.trans (w.time_mono s (Nat.le_succ 1)))⟩

omit [Fintype V] [DecidableEq V] in
/-- **Every member on duty is a voter**, in a slot that the run reaches. -/
theorem duty_votes (hS : w.Sends) {s : Nat} (hh : w.time s 2 ≤ w.point.horizon) :
    w.onDuty s ⊆ w.voters s := by
  intro x hx
  obtain ⟨m, t, hc, ht, hsent, -⟩ := hS.casts s hh x hx
  obtain ⟨hK, hhon, haw⟩ := w.mem_onDuty.1 hx
  exact w.mem_voters.2 ⟨hK, hhon, ⟨t, ht, m, hc, hsent⟩,
    Or.inr fun u hu hu' => haw u hu (hu'.trans (w.time_mono s (Nat.zero_le 1)))⟩

/-- **Every ready member is a voter**, in a slot that the run reaches. -/
theorem ready_subset (hS : w.Sends) {s : Nat} (hh : w.time s 2 ≤ w.point.horizon) :
    w.ready s ⊆ w.voters s := ready_duty.trans (duty_votes hS hh)

omit [Fintype V] [DecidableEq V] in
/-- **A vote that arrives is admitted.** If a node that stays awake has a message that an honest
node sent and that carries a vote of the slot, it has admitted the vote, or two votes of that
validator. The node got the message within the slot: nobody receives it before the sender sent it
or turned faulty, and the sender sent it within the slot. -/
theorem admitted (hS : w.Sends) (hU : w.Unforged) {s d : Nat} (h2 : 2 ≤ d) (h6 : d ≤ 6) {v u x : V}
    {m : M} {X : B} {t : Time} (hc : w.carries m s x X) (hsent : w.log.sent v m t)
    (hv : w.point.HonestAt v t) (hu : u ∈ w.up s d)
    (hheld : w.log.Held w.point u m (w.time s d - 1)) :
    (x, X) ∈ w.seen u s d ∨ x ∈ Chain.votedTwice (w.seen u s d) := by
  obtain ⟨t', ht', hsr, -⟩ := hheld
  have hu' : w.point.HonestAt u t' := honest_mono (by linarith) hu.1
  obtain ⟨v', t₀, hs0, hv0, h0⟩ := sent_before hU (Or.inl ⟨s, x, X, hc⟩) hsent hv hsr hu'
  exact hS.admits s d h2 h6 u hu m x X t' hc ((hS.timely s m x X v' t₀ hc hs0 hv0).trans h0) ht'
    hsr

omit [Fintype V] [DecidableEq V] in
/-- **A block that arrives is taken.** If an honest node has a message that an honest node sent and
that brings a block, it has taken the block, unless its root is against it. -/
theorem took (hS : w.Sends) (hU : w.Unforged) {v u : V} {m : M} {b : B} {t D : Time}
    (hb : w.brings m b) (hsent : w.log.sent v m t) (hv : w.point.HonestAt v t)
    (hu : w.point.HonestAt u D) (hheld : w.log.Held w.point u m D) (hr : b ∈ w.rooted u D) :
    b ∈ w.taken u D := by
  obtain ⟨t', ht', hsr, -⟩ := hheld
  have hu' := honest_mono ht' hu
  obtain ⟨v', t₀, hs0, hv0, h0⟩ := sent_before hU (Or.inr ⟨b, hb⟩) hsent hv hsr hu'
  exact hS.takes u t' m b v' t₀ hb hs0 hv0 h0 hsr D ht' hu hr

omit [Fintype V] [DecidableEq V] in
/-- **A proposal comes with its block.** -/
theorem onParent : w.OnParent := by
  intro hS hU s v hv x ⟨hx, hheld, hr⟩ b hb
  obtain ⟨hq, hsent, -⟩ := hS.proposes s x hx
  exact took hS hU hb hsent hq hv hheld (hr b hb)

omit [Fintype V] [DecidableEq V] in
/-- **A block that one node has, all have a delay later.** If a node has taken a block and the
network is prompt, an honest node that is awake for the delay has taken it too, unless its root is
against it. -/
theorem passed (hS : w.Sends) (hU : w.Unforged) {lo hi : Time} (hp : w.Prompt lo hi) {v u : V}
    {b : B} {t a : Time} (hv : w.point.HonestAt v t) (hb : b ∈ w.taken v t) (hta : t ≤ a)
    (hlo : lo ≤ a)
    (hhi : a + w.point.env.ΔAC - 1 ≤ hi) (hu : w.point.HonestAt u (a + w.point.env.ΔAC - 1))
    (haw : w.point.AwakeOnClosed u a (a + w.point.env.ΔAC - 1))
    (hr : b ∈ w.rooted u (a + w.point.env.ΔAC - 1)) :
    b ∈ w.taken u (a + w.point.env.ΔAC - 1) := by
  rcases hS.hands v t hv b hb with h | ⟨m, t₁, hbr, ht, hsent⟩
  · exact h u _ hu
  · have hvt := honest_mono ht hv
    exact took hS hU hbr hsent hvt hu
      (hp v u m t₁ a hsent hvt (hS.fastBlocks m b hbr) (ht.trans hta) hlo hhi hu haw) hr

/-- **A slot is on time** if the network is prompt while its votes travel, and its voters outnumber
the others. -/
theorem onTime_of_prompt (hS : w.Sends) (hU : w.Unforged) (hV : w.Voting) (ha : 0 ≤ w.ahead)
    {lo hi : Time} (hp : w.Prompt lo hi) {s : Nat} (hlo : lo ≤ w.time s 1)
    (hhi : w.time s 2 - 1 ≤ hi) (hh : w.time s 2 ≤ w.point.horizon)
    (hm : (w.others s).card < (w.voters s).card) : w.OnTime s := by
  have e := w.time_succ s 1
  refine ⟨fun x hx v hv => ?_, fun x hx v hv hr => ?_, hm⟩
  · obtain ⟨-, h2, h3⟩ := up_window hv
    obtain ⟨t, ht, ⟨m, hc, hsent⟩, hx1, -, -⟩ := voter_cast hV ha hh hx
    have hx2 := voter_honest ha hh hx
    have hheld := hp x v m _ _ hsent hx1 (hS.fastVotes _ _ _ _ hc) ht hlo (by linarith) h2 h3
    rw [← e] at hheld
    rcases admitted hS hU le_rfl (by omega) hc hsent hx1 hv hheld with h | ⟨X, Y, hX, hY, hne⟩
    · exact h
    · exact absurd ((hU.genuine s x hx2 v hv X hX).trans (hU.genuine s x hx2 v hv Y hY).symm) hne
  · obtain ⟨-, h2, h3⟩ := up_window hv
    obtain ⟨t, ht, -, hxt, hb, -⟩ := voter_cast hV ha hh hx
    rw [e] at hr ⊢
    exact passed hS hU hp hxt hb ht hlo (by linarith) h2 h3 hr

/-- **A slot is good** if the network is prompt from its votes to its count, or until the run ends,
and its voters outnumber the others. -/
theorem good_of_prompt (hS : w.Sends) (hU : w.Unforged) (hV : w.Voting) (ha : 0 ≤ w.ahead)
    {lo hi : Time} (hp : w.Prompt lo hi) {s : Nat} (hlo : lo ≤ w.time s 1)
    (hhi : ∀ d ≤ 6, w.time s d ≤ w.point.horizon → w.time s d - 1 ≤ hi)
    (hh : w.time s 2 ≤ w.point.horizon)
    (hm : (w.others s).card < (w.voters s).card) :
    w.Good s := by
  have hlo' : ∀ d, 1 ≤ d → lo ≤ w.time s d := fun d hd => hlo.trans (w.time_mono s hd)
  have hhi' : ∀ d, d + 1 ≤ 6 → w.time s (d + 1) ≤ w.point.horizon →
      w.time s d + w.point.env.ΔAC - 1 ≤ hi := fun d hd hz => by
    have := hhi (d + 1) hd hz
    rw [w.time_succ] at this
    linarith
  refine ⟨onTime_of_prompt hS hU hV ha hp hlo (hhi 2 (by omega) hh) hh hm,
    fun d h2 h5 hz v hv u hu x X hx => ?_, fun d h2 h5 hz v hv u hu b hb hr => ?_,
    fun d h2 h5 hz v m t hsent hvt ht u hu => ⟨fun x X hc => ?_, fun b hb hr => ?_⟩,
    fun hz i hi x hx v hv hr => ?_, fun hz x hx v hv b hb hr => ?_⟩
  · obtain ⟨m, t, hc, ht, hsent⟩ := hS.forwards s d h2 h5 v hv (x, X) hx
    obtain ⟨-, h2', h3⟩ := up_window hu
    have hvt := honest_mono ht hv.1
    have hheld := hp v u m _ _ hsent hvt (hS.fastVotes _ _ _ _ hc) ht (hlo' d (by omega))
      (hhi' d (by omega) hz) h2' h3
    rw [← w.time_succ s d] at hheld
    exact admitted hS hU (by omega) (by omega) hc hsent hvt hu hheld
  · obtain ⟨-, h2', h3⟩ := up_window hu
    rw [w.time_succ s d] at hr ⊢
    have hvt : w.point.HonestAt v (w.time s d - 1) := honest_mono (by linarith) hv.1
    exact passed hS hU hp hvt hb (by linarith : w.time s d - 1 ≤ w.time s d)
      (hlo' d (by omega)) (hhi' d (by omega) hz) h2' h3 hr
  · obtain ⟨-, h2', h3⟩ := up_window hu
    have hheld := hp v u m _ _ hsent hvt (hS.fastVotes _ _ _ _ hc) ht (hlo' d (by omega))
      (hhi' d (by omega) hz) h2' h3
    rw [← w.time_succ s d] at hheld
    exact admitted hS hU (by omega) (by omega) hc hsent hvt hu hheld
  · obtain ⟨-, h2', h3⟩ := up_window hu
    rw [w.time_succ s d] at hr ⊢
    exact took hS hU hb hsent hvt h2' (hp v u m _ _ hsent hvt (hS.fastBlocks m b hb) ht
      (hlo' d (by omega)) (hhi' d (by omega) hz) h2' h3) hr
  · -- the voter had the block when it voted, and passed it on
    obtain ⟨-, h2, h3⟩ := up_window hv
    have his : w.time i 2 ≤ w.time s 2 := w.time_le hi.le 2
    obtain ⟨t, ht, -, hxt, hb, -⟩ := voter_cast hV ha (his.trans hh) hx
    rw [w.time_succ s 2] at hr ⊢
    exact passed hS hU hp hxt hb ((ht.trans (w.time_mono i (by omega))).trans his)
      (hlo' 2 (by omega)) (hhi' 2 (by omega) hz) h2 h3 hr
  · obtain ⟨hq, hsent, -⟩ := hS.proposes (s + 1) x hx
    obtain ⟨-, h2, h3⟩ := up_window hv
    have e : w.time (s + 1) 1 = w.time s 4 + w.point.env.ΔAC := by rw [w.time_next, w.time_succ]
    have e0 : w.time (s + 1) 0 = w.time s 4 := w.time_next s 0
    rw [e] at hr ⊢
    rw [e0] at hq hsent
    exact took hS hU hb hsent hq h2 (hp x.1 v x.2 _ _ hsent hq (hS.fastProposals _ x hx) le_rfl
      (hlo' 4 (by omega)) (hhi' 4 (by omega) hz) h2 h3) hr

omit [Fintype V] [DecidableEq V] in
/-- What the run reaches is within the horizon. -/
theorem reach_le {s : Nat} : ∀ d ≤ 6, w.time s d ≤ w.point.horizon →
    w.time s d - 1 ≤ w.point.horizon := fun _ _ h => by linarith

/-- **In a sleepy run the voters outnumber the others**, in every slot that the run reaches for 2
delays. -/
theorem sleepy_majority {θ : ℚ} (hθ : 1 / 2 ≤ θ) (hb : w.back ≤ 0)
    (hS : ∀ s, w.time s 2 ≤ w.point.horizon → w.ready s ⊆ w.voters s)
    {a : Time} (hcomm : w.point.SleepyIn w.watched θ 0 w.catchUp w.ahead a w.point.horizon)
    {s : Nat} (hs : a ≤ w.time s 2)
    (h2h : w.time s 2 ≤ w.point.horizon) (hK : (w.committee s).Nonempty) :
    (w.others s).card < (w.voters s).card := by
  have h := EnvPoint.sleepyIn_iff_committee.1 hcomm (w.time s 2) hs h2h hK
  simp only [le_refl, ite_true] at h
  unfold others
  simp only [hb, ite_true]
  refine lt_of_lt_of_le ?_ (Finset.card_le_card (hS s h2h))
  change ((w.view s).faultyAt (w.time s 2) ∩ w.committee s).card <
    ((w.view s).readyAt w.catchUp (w.time s 2) ∩ w.committee s).card
  have h' : θ * ((((w.view s).readyAt w.catchUp (w.time s 2) ∩ w.committee s).card : ℚ) +
      ((w.view s).faultyAt (w.time s 2) ∩ w.committee s).card) <
      ((w.view s).readyAt w.catchUp (w.time s 2) ∩ w.committee s).card := by
    exact_mod_cast h
  by_contra hn
  have hle : (((w.view s).readyAt w.catchUp (w.time s 2) ∩ w.committee s).card : ℚ) ≤
      ((w.view s).faultyAt (w.time s 2) ∩ w.committee s).card := by
    exact_mod_cast Nat.le_of_not_lt hn
  have h2 := mul_le_mul_of_nonneg_right hθ (add_nonneg
    (Nat.cast_nonneg (((w.view s).readyAt w.catchUp (w.time s 2) ∩ w.committee s).card))
    (Nat.cast_nonneg (α := ℚ) (((w.view s).faultyAt (w.time s 2) ∩ w.committee s).card)))
  linarith

/-- **A sleepy run has only good slots.** -/
theorem sleepyGood : w.SleepyGood := by
  intro θ hθ hb ha hS hU hV hsync hcomm s hh hK
  exact good_of_prompt hS hU hV ha (prompt_of_psync hsync) (w.time_nonneg s 1) reach_le hh
    (sleepy_majority hθ hb (fun _ => ready_subset hS) hcomm (w.time_nonneg _ _) hh hK)

/-- **In a sleepy run a slot is on time as soon as its votes have arrived**, also if the run ends
before the slot is counted. -/
theorem sleepyOnTime {θ : ℚ} (hθ : 1 / 2 ≤ θ) (hb : w.back ≤ 0) (ha : 0 ≤ w.ahead) (hS : w.Sends)
    (hU : w.Unforged) (hV : w.Voting) (hsync : w.log.PSync w.point 0)
    (hcomm : w.point.SleepyIn w.watched θ 0 w.catchUp w.ahead 0 w.point.horizon) {s : Nat}
    (h2h : w.time s 2 ≤ w.point.horizon) (hK : (w.committee s).Nonempty) : w.OnTime s :=
  onTime_of_prompt hS hU hV ha (prompt_of_psync hsync) (w.time_nonneg s 1) (by linarith) h2h
    (sleepy_majority hθ hb (fun _ => ready_subset hS) hcomm (w.time_nonneg _ _) h2h hK)

/-- **From some time on**, the network is prompt and the ready members of every committee outnumber
the faulty ones. Then the slots are good. -/
theorem goodFrom {g a : Time} (hb : w.back ≤ 0) (ha : 0 ≤ w.ahead) (hS : w.Sends)
    (hU : w.Unforged) (hV : w.Voting) (hsync : w.log.PSync w.point g)
    (hcomm : w.point.SleepyIn w.watched (1 / 2) 0 w.catchUp w.ahead a w.point.horizon) {s : Nat}
    (hg : g ≤ w.time s 1) (hs : a ≤ w.time s 2) (h2h : w.time s 2 ≤ w.point.horizon)
    (hK : (w.committee s).Nonempty) : w.Good s :=
  good_of_prompt hS hU hV ha (prompt_of_psync hsync) hg reach_le h2h
    (sleepy_majority le_rfl hb (fun _ => ready_subset hS) hcomm hs h2h hK)

/-- And they are on time as soon as their votes have arrived. -/
theorem onTimeFrom {g a : Time} (hb : w.back ≤ 0) (ha : 0 ≤ w.ahead) (hS : w.Sends)
    (hU : w.Unforged) (hV : w.Voting) (hsync : w.log.PSync w.point g)
    (hcomm : w.point.SleepyIn w.watched (1 / 2) 0 w.catchUp w.ahead a w.point.horizon) {s : Nat}
    (hg : g ≤ w.time s 1) (hs : a ≤ w.time s 2) (h2h : w.time s 2 ≤ w.point.horizon)
    (hK : (w.committee s).Nonempty) : w.OnTime s :=
  onTime_of_prompt hS hU hV ha (prompt_of_psync hsync) hg (by linarith) h2h
    (sleepy_majority le_rfl hb (fun _ => ready_subset hS) hcomm hs h2h hK)

omit [Fintype V] in
/-- If a set has more than half of a set that contains it, the rest is smaller than it, and
smaller than half of any set that contains both. -/
theorem outnumber {θ : ℚ} (hθ : 1 / 2 ≤ θ) {U R K : Finset V} (hR : R ⊆ U) (hK : U ⊆ K)
    (h : θ * (U.card : ℚ) < R.card) : (U \ R).card < R.card ∧ 2 * (U \ R).card < K.card := by
  have h1 := mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg (α := ℚ) U.card)
  have h2 : U.card < 2 * R.card := by
    have : (U.card : ℚ) < 2 * R.card := by linarith
    exact_mod_cast this
  have := Finset.card_sdiff_add_card_eq_card hR
  have := Finset.card_le_card hK
  omega

/-- The condition on committees at the world's own times counts them in time. -/
theorem counts_late {θ : ℚ} {a : Time}
    (h : w.point.SleepyIn w.watched θ w.back w.catchUp w.ahead a w.point.horizon) :
    w.Counts θ a :=
  ⟨0, le_rfl, w.point.env.ΔAC_pos.le, .inl rfl, by simpa only [sub_zero, add_zero] using h⟩

/-- The condition as it stands when a slot's votes are cast counts the committees in time. -/
theorem counts_early {θ : ℚ} {a : Time} (hb : w.point.env.ΔAC < w.back)
    (h : w.point.SleepyIn w.watched θ (w.back - w.point.env.ΔAC) (w.catchUp - w.point.env.ΔAC)
      (w.ahead + w.point.env.ΔAC) a w.point.horizon) : w.Counts θ a :=
  ⟨_, w.point.env.ΔAC_pos.le, le_rfl, .inr hb, h⟩

/-- With a look-back, today's committee condition says that the voters outnumber the others, and
that the others are fewer than half of the committee. -/
theorem outnumbered (hS : ∀ s, w.time s 2 ≤ w.point.horizon → w.onDuty s ⊆ w.voters s)
    {θ : ℚ} (hθ : 1 / 2 ≤ θ) (hb : 0 < w.back) (hcomm : w.Counts θ 0)
    (same : ∀ s t, w.time s 0 ≤ t → t ≤ w.time s 2 → w.watched t = w.committee s)
    {s : Nat} (hh : w.time s 2 ≤ w.point.horizon) (hK : (w.committee s).Nonempty) :
    (w.others s).card < (w.voters s).card ∧ 2 * (w.others s).card < (w.committee s).card := by
  obtain ⟨σ, h0, h1, h2, hcomm⟩ := hcomm
  have hσ : 0 < w.back - σ := by rcases h2 with rfl | h2 <;> linarith
  have e1 : w.time s 2 = w.time s 1 + w.point.env.ΔAC := w.time_succ s 1
  have e0 : w.time s 1 = w.time s 0 + w.point.env.ΔAC := w.time_succ s 0
  have hΔ := w.point.env.ΔAC_pos
  have ht := w.time_nonneg s 0
  have h := hcomm (w.time s 2 - σ) (by linarith) (by linarith)
  rw [same s _ (by linarith) (by linarith)] at h
  have h := h hK
  have hview : w.point.lookAhead (w.ahead + σ) (w.time s 2 - σ) =
      w.point.lookAhead w.ahead (w.time s 2) := by
    change min (w.time s 2 - σ + (w.ahead + σ)) _ = min (w.time s 2 + w.ahead) _
    congr 1
    ring
  dsimp only at h
  rw [hview] at h
  simp only [not_le.2 hσ, ↓reduceIte] at h
  change θ * (((((w.view s).readyAt (w.catchUp - σ) (w.time s 2 - σ) ∪
      (w.view s).awakeIn (max 0 (w.time s 2 - σ - (w.back - σ))) (w.time s 2 - σ) ∪
      (w.view s).faultyAt (w.time s 2 - σ)) ∩ w.committee s).card : Nat) : ℚ) <
    (((w.view s).readyAt (w.catchUp - σ) (w.time s 2 - σ) ∩ w.committee s).card : Nat) at h
  have key := outnumber hθ (Finset.inter_subset_inter_right
    (Finset.subset_union_left.trans Finset.subset_union_left)) Finset.inter_subset_right h
  -- who is ready at the count is on duty, and so votes
  have hsub : (w.view s).readyAt (w.catchUp - σ) (w.time s 2 - σ) ∩ w.committee s ⊆
      w.voters s := by
    intro x hx
    obtain ⟨hr, hKx⟩ := Finset.mem_inter.1 hx
    have hr : (w.view s).Ready (w.catchUp - σ) x (w.time s 2 - σ) := by
      simpa [EnvPoint.readyAt] using hr
    exact hS s hh (w.mem_onDuty.2 ⟨hKx, hr.1, fun u hu hu' =>
      hr.2 u ((max_le_max le_rfl (by linarith)).trans hu) (by linarith)⟩)
  -- and the others all count at that moment
  have hle : (w.others s).card ≤ ((((w.view s).readyAt (w.catchUp - σ) (w.time s 2 - σ) ∪
      (w.view s).awakeIn (max 0 (w.time s 2 - σ - (w.back - σ))) (w.time s 2 - σ) ∪
      (w.view s).faultyAt (w.time s 2 - σ)) ∩ w.committee s) \
      ((w.view s).readyAt (w.catchUp - σ) (w.time s 2 - σ) ∩ w.committee s)).card := by
    unfold others
    simp only [not_le.2 hb, ↓reduceIte]
    refine Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.inter_subset_inter_right
      (Finset.union_subset_union (Finset.union_subset_union (fun x hx => ?_) fun x hx => ?_)
        fun x hx => hx)) hsub)
    · have hr : (w.view s).Ready w.catchUp x (w.time s 2) := by
        simpa [EnvPoint.readyAt] using hx
      have hr' : (w.view s).Ready (w.catchUp - σ) x (w.time s 2 - σ) := ⟨hr.1, fun u hu hu' =>
        hr.2 u ((max_le_max le_rfl (by linarith)).trans hu) (by linarith)⟩
      simpa [EnvPoint.readyAt] using hr'
    · simp only [EnvPoint.awakeIn, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨u, u1, u2, u3, u4⟩ := hx
      exact ⟨u, (max_le_max le_rfl (by linarith)).trans u1, by linarith, u3, u4⟩
  have hge := Finset.card_le_card hsub
  exact ⟨lt_of_le_of_lt hle (lt_of_lt_of_le key.1 hge),
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) key.2⟩

omit [Fintype V] [DecidableEq V] in
/-- **Who votes during an outage, from slot `m + 2` on, was awake before it**: with a look-back a
voter has been awake for the whole catch-up. -/
theorem voter_stayed (ha : 0 ≤ w.ahead) (hb : 0 < w.back) {k life m s i : Nat}
    (hc : ((4 * (k + life) - 2 : Nat) : Time) * w.point.env.ΔAC ≤ w.catchUp + 1)
    (hh : w.time s 0 ≤ w.point.horizon) {v : V} (hv : v ∈ w.voters s) (hse : s ≤ m + life)
    (hik : m < i + k) (him : i ≤ m) (hms : m + 1 < s) : v ∈ w.awake i := by
  obtain ⟨-, hvh, -, hlong⟩ := voter_spec hv
  have hlong := hlong.resolve_left (not_le.2 hb)
  have h60 : w.time i 6 ≤ w.time s 0 := by
    unfold time
    exact Int.mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : 4 * i + 6 ≤ 4 * s + 0)) w.point.env.ΔAC_pos.le
  have h02 := w.time_mono s (show 0 ≤ 2 by omega)
  have hlen : w.time s 2 ≤
      w.time i 0 + ((4 * (k + life) - 2 : Nat) : Time) * w.point.env.ΔAC := by
    unfold time
    rw [← add_mul]
    refine Int.mul_le_mul_of_nonneg_right ?_ w.point.env.ΔAC_pos.le
    exact_mod_cast (by omega : 4 * s + 2 ≤ 4 * i + 0 + (4 * (k + life) - 2))
  refine ⟨view_honest hvh (by linarith) (h60.trans hh),
    fun u hu hu' => hlong u (max_le ((w.time_nonneg i 0).trans hu) ?_) (hu'.trans h60)⟩
  linarith

/-- **An outage of the network is an outage of the chain.** -/
theorem outageMapped (k life : Nat) : w.OutageMapped k life := by
  intro θ b₀ b₁ hθ hb ha hS hU hV hnet hcomm same hK hc m e hl hme hel hb₀ hb₁
  have maj := fun s (hs : w.time s 2 ≤ w.point.horizon) =>
    outnumbered (fun _ => duty_votes hS) hθ hb hcomm same hs (hK s hs)
  have next : ∀ i, w.time (i + 1) 2 = w.time i 6 := fun i => w.time_next i 2
  refine ⟨⟨fun i hi hh => ?_, fun hh => ?_, fun i hi hh => ?_, ⟨hme, hel⟩, hl,
    fun s hms hse hh v hv i hik him => ?_⟩, fun s hs => (maj s hs).2⟩
  · refine good_of_prompt hS hU hV ha (prompt_of_syncUntil hnet.1) (w.time_nonneg i 1)
      (fun d hd hz => le_min ?_ (reach_le d hd hz)) hh (maj i hh).1
    have := w.time_le (show i + 1 ≤ m from hi) 2
    rw [next] at this
    have := w.time_mono i hd
    linarith
  · exact onTime_of_prompt hS hU hV ha (prompt_of_syncUntil hnet.1) (w.time_nonneg m 1)
      (le_min (by linarith) (by linarith)) hh (maj m hh).1
  · exact good_of_prompt hS hU hV ha (prompt_of_psync hnet.2) (hb₁.trans (w.time_le hi 1))
      reach_le hh (maj i hh).1
  · exact voter_stayed ha hb hc ((w.time_mono s (Nat.zero_le 2)).trans hh) hv
      (hse.trans hel) hik him hms

/-! ## Few others, also when the run ends -/

/-- **Fewer than half of a committee vote without being voters**, as far as their votes count
before the run ends. `N` are some of the others, each with a vote that somebody had at a time `τ` of
the run. If the validator was still honest then, it was awake when it sent this vote. At the end of
the run the condition on committees is used at its last moment. -/
theorem few_of_cast (hW : 4 * w.point.env.ΔAC ≤ w.ahead)
    (hη : w.back ≤ 0 ∨ 2 * w.point.env.ΔAC ≤ w.back)
    {a : Time} (hcomm : w.Counts (1 / 2) a) {s : Nat} (hs : a ≤ w.time s 0)
    (same : ∀ t, w.time s 0 ≤ t → t ≤ w.time s 2 → w.watched t = w.committee s)
    (hK : 0 < (w.committee s).card) {N : Set V}
    (cast : ∀ x ∈ N, x ∈ w.committee s ∧ x ∈ w.others s ∧
      ∃ τ, w.time s 0 ≤ τ ∧ τ ≤ w.point.horizon ∧ τ ≤ w.time s 2 + 4 * w.point.env.ΔAC ∧
        (w.point.HonestAt x τ → ∃ u, w.time s 0 ≤ u ∧ u ≤ w.time s 1 ∧ u ≤ τ ∧ w.Votes s x u ∧
          w.point.env.awake x u = true)) :
    2 * N.ncard < (w.committee s).card := by
  classical
  obtain ⟨σ, hσ0, hσ1, hσ2, hcomm⟩ := hcomm
  have hbσ : w.back - σ ≤ 0 ↔ w.back ≤ 0 := by
    constructor <;> intro h <;> rcases hσ2 with rfl | h' <;> linarith
  have hΔ := w.point.env.ΔAC_pos
  have h01 : w.time s 1 = w.time s 0 + w.point.env.ΔAC := w.time_succ s 0
  have h02 : w.time s 2 = w.time s 0 + 2 * w.point.env.ΔAC := by
    rw [w.time_succ s 1, h01]
    ring
  have h00 := w.time_nonneg s 0
  rcases N.eq_empty_or_nonempty with he | ⟨y, hy⟩
  · rw [he, Set.ncard_empty]
    exact hK
  -- the moment at which the condition is used
  have hz : w.time s 0 ≤ w.point.horizon :=
    let ⟨_, _, _, h1, h2, _⟩ := cast y hy; h1.trans h2
  let h := min (w.time s 2 - σ) w.point.horizon
  have hh0 : w.time s 0 ≤ h := le_min (by linarith) hz
  have hhσ : h ≤ w.time s 2 - σ := min_le_left _ _
  have hh2 : h ≤ w.time s 2 := by linarith
  have hview : w.point.lookAhead w.ahead (w.time s 2) =
      w.point.lookAhead (w.ahead + σ) h := by
    change min (_ + w.ahead) w.point.horizon =
      min (min _ w.point.horizon + (w.ahead + σ)) w.point.horizon
    rcases le_total (w.time s 2 - σ) w.point.horizon with h' | h'
    · rw [min_eq_left h']
      congr 1
      ring
    · rw [min_eq_right h', min_eq_right (by linarith), min_eq_right (by linarith)]
  have hcond := hcomm h (hs.trans hh0) (min_le_right _ _)
  rw [same h hh0 hh2] at hcond
  have hcond := hcond (Finset.card_pos.1 hK)
  dsimp only at hcond
  generalize hq : w.point.retain (w.point.lookAhead (w.ahead + σ) h) = q at hcond
  have hvw : w.view s = q := by
    rw [← hq, ← hview]
    rfl
  -- who is ready then is a voter, and voters are none of the others
  have ready_voter : ∀ x ∈ N, x ∉ q.readyAt (w.catchUp - σ) h ∧
      (x ∈ q.faultyAt h ∨ 0 < w.back ∧ x ∈ q.awakeIn (max 0 (h - (w.back - σ))) h) := by
    intro x hx
    obtain ⟨hKx, ho, τ, t1, t2, t3, hcast⟩ := cast x hx
    have hnv : x ∉ w.voters s ∧ (w.back ≤ 0 → x ∈ q.faultyAt h) := by
      unfold World.others at ho
      split_ifs at ho with hb
      · rw [hvw] at ho
        have ho : x ∈ q.faultyAt h := by
          have := (Finset.mem_inter.1 ho).1
          rw [← hq] at this ⊢
          exact this
        refine ⟨fun hvo => ?_, fun _ => ho⟩
        have := (World.voter_spec hvo).2.1
        rw [hvw] at this
        rw [← hq] at this ho
        exact this ho
      · exact ⟨(Finset.mem_sdiff.1 ho).2, fun h => absurd h hb⟩
    by_cases hf : x ∈ q.faultyAt h
    · refine ⟨fun hr => ?_, .inl hf⟩
      have hr : q.Ready (w.catchUp - σ) x h := by simpa [EnvPoint.readyAt] using hr
      exact hr.1 hf
    have hb : 0 < w.back := not_le.1 fun hb => hf (hnv.2 hb)
    have hhon : w.point.HonestAt x τ := fun hf' => hf (by
      rw [← hq]
      refine w.point.faultyAt_mono (le_min ?_ t2) hf'
      rcases le_total (w.time s 2 - σ) w.point.horizon with h' | h'
      · rw [show h = _ from min_eq_left h']
        linarith
      · rw [show h = _ from min_eq_right h']
        linarith)
    obtain ⟨u, u1, u2, u3, u4, u5⟩ := hcast hhon
    have uh : u ≤ h := le_min (by linarith) (u3.trans t2)
    refine ⟨fun hr => hnv.1 ?_, .inr ⟨hb, ?_⟩⟩
    · have hr : q.Ready (w.catchUp - σ) x h := by simpa [EnvPoint.readyAt] using hr
      refine w.mem_voters.2 ⟨hKx, ?_, ⟨u, u2, u4⟩, .inr fun a a1 a2 => ?_⟩
      · rw [hvw]
        intro h'
        refine hf ?_
        rw [← hq] at h' ⊢
        exact h'
      · have := hr.2 a ((max_le_max le_rfl ?_).trans a1) (a2.trans hh0)
        · rw [← hq] at this
          exact this
        · change h - (w.catchUp - σ) - 1 ≤ w.time s 2 - w.catchUp - 1
          linarith
    · simp only [EnvPoint.awakeIn, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨u, max_le (h00.trans u1) ?_, uh, fun h' => hf ?_, ?_⟩
      · have := hη.resolve_left (not_le.2 hb)
        linarith
      · rw [← hq] at h' ⊢
        exact h'
      · rw [← hq]
        exact u5
  -- so they are part of the rest of the committee
  let U : Finset V := (q.readyAt (w.catchUp - σ) h ∪ (if w.back - σ ≤ 0 then ∅ else
    q.awakeIn (max 0 (h - (w.back - σ))) h) ∪ q.faultyAt h) ∩ w.committee s
  have hU : (1 / 2 : ℚ) * (U.card : ℚ) <
      ((q.readyAt (w.catchUp - σ) h ∩ w.committee s).card : ℚ) := hcond
  have hRU : q.readyAt (w.catchUp - σ) h ∩ w.committee s ⊆ U :=
    Finset.inter_subset_inter_right (Finset.subset_union_left.trans Finset.subset_union_left)
  have key := (World.outnumber le_rfl hRU Finset.inter_subset_right hU).2
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) key
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun x hx => ?_) (Set.toFinite _)
  obtain ⟨h1, h2⟩ := ready_voter x hx
  refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨?_, (cast x hx).1⟩,
    fun h => h1 (Finset.mem_inter.1 h).1⟩)
  rcases h2 with h2 | ⟨hb, h2⟩
  · exact Finset.mem_union_right _ h2
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
      rwa [ite_eq_right (hbσ.not.2 (not_le.2 hb))]))

/-- **The same in a healthy run**, from the slots on that begin after its start. The others are
members that are faulty in the end. -/
theorem few_of_healthy (hb : w.back ≤ 0) {a : Time}
    (hcomm : w.point.CommitteeHealthyOn w.watched (1 / 2) a w.point.horizon) {s : Nat}
    (ha : a ≤ w.time s 0)
    (same : ∀ t, w.time s 0 ≤ t → t ≤ w.time s 2 → w.watched t = w.committee s)
    (hK : 0 < (w.committee s).card) {N : Set V} (hN : N ⊆ ↑(w.others s))
    (hz : N.Nonempty → w.time s 0 ≤ w.point.horizon) : 2 * N.ncard < (w.committee s).card := by
  classical
  rcases N.eq_empty_or_nonempty with he | hne
  · rw [he, Set.ncard_empty]
    exact hK
  have h := hcomm _ ha (hz hne)
  rw [same _ le_rfl (w.time_mono s (Nat.zero_le 2))] at h
  have h := h (Finset.card_pos.1 hK)
  have h5 : 2 * (w.point.faultyAt w.point.horizon ∩ w.committee s).card < (w.committee s).card := by
    have : (2 : ℚ) * (w.point.faultyAt w.point.horizon ∩ w.committee s).card <
        (w.committee s).card := by linarith
    exact_mod_cast this
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) h5
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun x hx => ?_) (Set.toFinite _)
  have hx := Finset.mem_coe.1 (hN hx)
  unfold World.others at hx
  rw [ite_eq_left hb] at hx
  obtain ⟨h6, h7⟩ := Finset.mem_inter.1 hx
  exact Finset.mem_coe.2 (Finset.mem_inter.2 ⟨w.point.faultyAt_mono (min_le_right _ _) h6, h7⟩)

omit [DecidableEq V] in
/-- **Fewer than half are faulty at the end of a run**, if at that time the ready ones are more than
half of a set that has them and the faulty ones. -/
theorem few_faulty {p : EnvPoint V} {c W : Time} (hW : 0 ≤ W) {U : Finset V}
    (h1 : (p.retain (p.lookAhead W p.horizon)).readyAt c p.horizon ⊆ U)
    (h2 : (p.retain (p.lookAhead W p.horizon)).faultyAt p.horizon ⊆ U)
    (h : (1 / 2 : ℚ) * (U.card : ℚ) <
      ((p.retain (p.lookAhead W p.horizon)).readyAt c p.horizon).card) :
    2 * (p.faultyAt p.horizon).card < Fintype.card V := by
  classical
  have e : (p.retain (p.lookAhead W p.horizon)).faultyAt p.horizon =
      p.faultyAt p.horizon := by
    change p.faultyAt (min (p.horizon + W) p.horizon) = _
    rw [min_eq_right (by linarith)]
  rw [e] at h2
  generalize hR : (p.retain (p.lookAhead W p.horizon)).readyAt c p.horizon = R
    at h h1
  have hd : Disjoint R (p.faultyAt p.horizon) := by
    refine Finset.disjoint_left.2 fun v hv hf => ?_
    subst hR
    have : (p.retain (p.lookAhead W p.horizon)).Ready c v p.horizon := by
      simpa [EnvPoint.readyAt] using hv
    exact this.1 (e ▸ hf)
  have h3 := Finset.card_le_card (Finset.union_subset h1 h2)
  have h4 : U.card < 2 * R.card := by
    have : (U.card : ℚ) < 2 * R.card := by linarith
    exact_mod_cast this
  have := Finset.card_le_univ (R ∪ p.faultyAt p.horizon)
  rw [Finset.card_union_of_disjoint hd] at h3 this
  omega

/-- **Only members vote.** -/
theorem members : w.Members := by
  intro ha hb hS hV s hh d hd v hv x X hx
  have hK := hV.member s d hd v hv x X hx
  have h26 := w.time_mono s (show 2 ≤ 6 by omega)
  have hd6 := w.time_mono s hd
  have hΔ := w.point.env.ΔAC_pos
  have e6 : w.time s 6 = w.time s 2 + 4 * w.point.env.ΔAC := by
    unfold time
    push_cast
    ring
  have e0 : w.time s 2 = w.time s 0 + 2 * w.point.env.ΔAC := by
    unfold time
    push_cast
    ring
  have e1 : w.time s 2 = w.time s 1 + w.point.env.ΔAC := w.time_succ s 1
  by_cases hf : (w.view s).HonestAt x (w.time s 2)
  · -- an honest validator: it has sent its vote 1 delay into the slot
    have hxd : w.point.HonestAt x (w.time s d) := view_honest hf (by linarith) (hd6.trans hh)
    obtain ⟨-, t, ht, hvt⟩ := hV.own s d hd v hv x X hx hxd
    obtain ⟨t', -, ⟨m, hc, hsent⟩, h1, haw, -, -⟩ := hV.cast s x t hvt (honest_mono ht hxd)
    have hxt' : w.point.HonestAt x t' :=
      view_honest hf (by linarith) ((by linarith : t' ≤ w.time s 6).trans hh)
    by_cases hlong : w.back ≤ 0 ∨
        w.point.AwakeOnClosed x (max 0 (w.time s 2 - w.catchUp - 1)) (w.time s 0)
    · left
      exact w.mem_voters.2 ⟨hK, hf, ⟨t', h1, m, hc, hsent⟩, hlong⟩
    · right
      have hb0 : ¬ w.back ≤ 0 := fun h => hlong (Or.inl h)
      have hb2 := hb.resolve_left hb0
      have h0 := hS.timely s m x (w.vote s x) x t' hc hsent hxt'
      unfold others
      simp only [hb0, ↓reduceIte]
      refine Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨Finset.mem_union_left _
        (Finset.mem_union_right _ ?_), hK⟩, fun hvo => hlong (voter_spec hvo).2.2.2⟩
      simp only [EnvPoint.awakeIn, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨t', max_le ((w.time_nonneg s 0).trans h0) (by linarith), by linarith, hf, haw⟩
  · right
    have hx' : x ∈ (w.view s).faultyAt (w.time s 2) := not_not.1 hf
    unfold others
    split_ifs with hb0
    · exact Finset.mem_inter.2 ⟨hx', hK⟩
    · exact Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨Finset.mem_union_right _ hx', hK⟩,
        fun hvo => hf (voter_spec hvo).2.1⟩

end Consensus.Layers.Slots.World
end
