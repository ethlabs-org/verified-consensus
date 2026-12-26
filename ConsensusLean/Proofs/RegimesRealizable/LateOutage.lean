module
public import ConsensusLean.Lemmas.Model.Canonical.Blackout
public import ConsensusLean.Lemmas.Model.LeaderFacts
public import ConsensusLean.Lemmas.Model.OneRun
public import ConsensusLean.Lemmas.Model.Truncate
public import ConsensusLean.Proofs.RegimesRealizable.Basic
public import ConsensusLean.Spec.Occurs
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Model.Adequate
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Problem.Facts.Properties
import ConsensusLean.Lemmas.Problem.SleepyIn
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # An outage in which messages are late

These are the outage runs of `Occurs`. They show that the outage conditions allow a real outage.

**What the theorems say** (`LateOutage`), for Goldilocks and for ePBS, at every message delay above
1 and with the outage as late as wished:

* The outage lasts as long as the protocol allows. Until it is over, no node sees anything that
  another validator signed and sent during it (`silent`). One honest validator sleeps, and everybody
  else is awake throughout (`awake`).
* An honest validator sends a message that another honest validator, awake throughout, does not see
  before the outage ends, not even inside another message (`LateMessage`).
* Before the outage a node reads a transaction as stable (`ReadsSomething`). An honest validator got
  it one message delay and the latency before that read, and nobody got it at another time
  (`fresh`). The latency belongs to a leader window, and the theorems hold at every window: with a
  window of one slot it is 10 message delays.
* At `k ≥ 5` the outage is noticed (`Noticed`): on the same run without the outage, some ready
  node reads a transaction as available that it does not read here. The transaction is submitted
  when the outage starts. `k` is the lock window of the protocol, in slots: `Setup.k` for Goldilocks
  and `EpbsParams.k` for ePBS.

**What they do not say:**

* Transactions are not held back. Only messages between nodes are late; a transaction submitted
  during the outage still reaches every awake node at once.
* No message is lost for good. The outage conditions rule that out for ordinary messages: once the
  outage is over, the network owes them again.
* Nothing competes with the stable transaction, so the runs do not show that it survives an attack.
  `Rival/Run` has runs in which a faulty leader's block does.
  `Noticed` is about the transaction submitted when the outage starts, not about the protected
  read. The stable transaction may also be final by then.
* For `k < 5` nothing is said about a missed transaction. The outage lasts `4k − 5` delays, a
  transaction may take 11 to become available, and the proof needs the outage to last 12.

**What is true only of this construction**, and not stated by the theorems: the faulty validator
sends nothing, one honest validator leads every slot, and every message sent outside the outage
arrives by the next time.

The construction is shared. It uses three facts of a protocol: transactions get in on a sleepy
run that is steady, as this one is until the outage (`LiveOn`), a ready leader releases a message
of its own at the start of its slot (`LeadersSend`), and a node reads only transactions of leaders'
messages that it has seen (`ReadsLeaders`). -/

namespace Consensus.Outages

open Model Blocks Shape

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V}

/-- `LateMessage` for the recipient `w`. -/
def LateTo (rho : Model.Run F E) (b₀ b₁ : Time) (w : V) : Prop :=
  ∃ v o t, v ≠ w ∧ b₀ ≤ t ∧ t + E.ΔAC ≤ b₁ ∧ rho.log.sent v o t ∧ ¬ rho.log.slow o ∧
    (∀ u ∈ [v, w], rho.point.HonestAt u rho.horizon ∧ rho.point.AwakeOnClosed u 0 rho.horizon) ∧
    ∀ i ≤ rho.events.length, rho.cutTime i < b₁ → o ∉ rho.ViewIdx w i

theorem LateTo.lateMessage {rho : Model.Run F E} {b₀ b₁ : Time} {w : V} (h : LateTo rho b₀ b₁ w) :
    LateMessage rho b₀ b₁ := let ⟨v, o, t, h⟩ := h; ⟨v, w, o, t, h⟩

/-- The two runs have the same validators, faults, selection, transactions and hash function. Only
their schedules may differ: what arrives, and when. -/
abbrev SameData (rho rho' : Model.Run F E) : Prop :=
  rho.point = rho'.point ∧ rho.key = rho'.key ∧ rho.sel = rho'.sel ∧ rho.relay = rho'.relay ∧
    rho.hash = rho'.hash

/-- **The outage is noticed**: on a synchronous sleepy run with the same data, the honest node `w`
reads a transaction as available at a time in the outage; on `rho` it does not. The transaction is
new: it is submitted when the outage starts, and at no other time. -/
abbrev Noticed (K : Advert) (rho : Model.Run F E) (b₀ b₁ : Time) : Prop :=
  ∃ rho' : Model.Run F E, SameData rho rho' ∧ CleanAt E.ΔAC rho' ∧ Sleepy K rho' ∧
    ∃ w t y, b₀ ≤ t ∧ t < b₁ ∧ rho.point.Ready (delays rho K.params.catchUp) w t ∧
      (∃ v, y ∈ rho.submit v b₀) ∧ (∀ v s, y ∈ rho.submit v s → s = b₀) ∧
      ∃ g, O.output .available = some g ∧
        y ∈ (reads rho').readAt g w t ∧ y ∉ (reads rho).readAt g w t

/-- Sleepy liveness on steady runs with every leader pattern: what is submitted is read in time. If
no transactions `ys` are to be submitted beside `0`, it is needed on quiet runs only. -/
abbrev LiveOn (L : Leaders F) (K : Advert) (R : ∀ pub, (F pub).Role → Prop) (V : Type) [Fintype V]
    [DecidableEq V] (ys : List Tx) : Prop :=
  ∀ {E : Env V} (rho : Model.Run F E), rho.ExecutionValid → ¬ rho.HashCollision →
    (ys = [] → Quiet rho) → Steady R rho → Sleepy K rho →
      (∀ cap i, LedOn L K rho cap i 0 rho.horizon) →
        ∀ cap g, cap ≠ .final → O.output cap = some g → ∀ i,
        (reads rho).TxLive (delays rho K.params.catchUp) g 0 (delays rho (K.params.latency cap i))

/-- A protocol that is correct when sleepy is live on all runs. -/
theorem _root_.Consensus.SleepyCorrect.liveOn {L : Leaders F} {K : Advert}
    (h : SleepyCorrect L K) (R : ∀ pub, (F pub).Role → Prop) (V : Type) [Fintype V]
    [DecidableEq V] (ys : List Tx) : LiveOn L K R V ys :=
  fun rho hv hc _ _ hs led cap g hcap hg i => ((h V _ rho hv.toStructuralValid).resolve_right
    (not_or.2 ⟨hv.unforged, hc⟩)).sleepyLive cap g hcap hg i hs (led cap i)

/-! ## Participation -/

section Point
variable {p : EnvPoint V} {f s : V} (haw : ∀ v t, p.env.awake v t = !decide (v = s))
  (hf : ∀ t, p.faultyAt t ⊆ {f})
include hf

omit [Fintype V] [DecidableEq V] in
private theorem honest_of_ne {v : V} (h : v ≠ f) (t : Time) : p.HonestAt v t := fun hv =>
  h (Finset.mem_singleton.1 (hf t hv))

include haw

omit [Fintype V] in
private theorem ready_of_ne {v : V} (h : v ≠ f) (hs : v ≠ s) (c t : Time) : p.Ready c v t :=
  ⟨honest_of_ne hf h t, fun u _ _ => by simp [haw, hs]⟩

private theorem ready_card (c d t : Time) :
    Fintype.card V ≤ ((p.retain d).readyAt c t).card + 2 := by
  classical
  have h : (Finset.univ.erase f).erase s ⊆ (p.retain d).readyAt c t := fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, honest_of_ne hf (Finset.mem_erase.1 h2).1 d,
      fun u _ _ => (haw v u).trans (by simp [h1])⟩
  have h1 := Finset.card_le_card h
  have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset V)) (a := f)
  have h3 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset V).erase f) (a := s)
  rw [Finset.card_univ] at h2
  omega

variable {K : Advert} (ha : K.params.Admissible) (hroom : K.params.Room (Fintype.card V))
include ha hroom

private theorem point_sleepy (c W a b : Time) : p.SleepyOn K.params.θ c W a b := fun t _ _ =>
  readyAbove_of_card ha.θ_range.1 hroom.1 c t (ready_card haw hf c _ t)

private theorem point_eta (η c W a b : Time) : p.EtaSleepyOn K.params.θ η c W a b := fun t _ _ =>
  etaReadyAbove_of_card ha.θ_range.1 hroom.1 η c t (ready_card haw hf c _ t)

private theorem point_committee {C : Finset V} (hC : f ∉ C ∧ s ∉ C ∨
      Fintype.card V - 1 ≤ C.card ∧ (C.card < Fintype.card V → s ∉ C)) (η c W : Time)
    (hc : 0 ≤ c) : p.CommitteeSleepyOn (fun _ => C) K.params.θ η c W 0 p.horizon := by
  refine committee_of_constant_awake p C _ η c W ha.θ_range.1 hc
    (fun v t u => (haw v t).trans (haw v u).symm) fun d hne => ?_
  have h := outage_committee_margin ha.θ_range hroom.1 C f s hne hC
  have h1 : (C.erase f).erase s ⊆ (p.retain d).awakeAt 0 ∩ C := fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hv
    obtain ⟨h2, h3⟩ := Finset.mem_erase.1 h2
    exact Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
      honest_of_ne hf h2 d⟩, (haw v 0).trans (by simp [h1])⟩, h3⟩
  have h1' : (((C.erase f).erase s).card : ℚ) ≤ ((p.retain d).awakeAt 0 ∩ C).card := by
    exact_mod_cast Finset.card_le_card h1
  have h2' : ((p.faultyAt d ∩ C).card : ℚ) ≤ (({f} : Finset V) ∩ C).card := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter (hf d) (Finset.Subset.refl C))
  have h3 := mul_le_mul_of_nonneg_left h2' ha.θ_range.1
  have h4 := mul_nonneg (sub_nonneg.2 ha.θ_range.2.le) (sub_nonneg.2 h1')
  linarith only [h, h3, h4]

end Point

/-! ## The runs -/

/-- The data of the runs: `f` is the one validator that is ever faulty, `s` sleeps throughout and
everybody else is awake, `q` leads every slot outside `X`, all committees are `C`, and the seats of
the roles `R` fit `f` and `s`. The network also delivers `inj`. The schedule of `rho` is not
used. -/
structure Scene (L : Leaders F) (R : ∀ pub, (F pub).Role → Prop) (rho : Model.Run F E)
    (f s q : V) (C : Finset V) (X : Set Slot := ∅)
    (inj : Time → V → List (protoOf F E).Object := fun _ _ => []) : Prop where
  horizon : 0 ≤ rho.horizon
  delay : 1 < E.ΔAC
  sel : rho.SelValid
  relay : rho.relay = eagerRelay E rho.faultyAt rho.submit
  hash : Function.Injective rho.hash
  awake : ∀ v t, E.awake v t = !decide (v = s)
  faulty : ∀ t, rho.faultyAt t ⊆ {f}
  lead : ∀ n ∉ X, rho.sel (L.role (pubOf E) n) = {rho.key.symm q}
  committee : ∀ t, committee rho t = C
  fit : f ∉ C ∧ s ∉ C ∨ Fintype.card V - 1 ≤ C.card ∧ (C.card < Fintype.card V → s ∉ C)
  seats : ∀ r, R (pubOf E) r → Fits (rho.key.symm f) (rho.key.symm s) (rho.sel r)
  leader : q ≠ f ∧ q ≠ s
  injects : rho.Injects inj

private theorem cut (base : Model.Run F E) (b₀ b₁ b : Time)
    (inj : Time → V → List (protoOf F E).Object) :
    ((base.blackout b₀ b₁ inj).truncate b).key = base.key ∧
      ((base.blackout b₀ b₁ inj).truncate b).sel = base.sel ∧
      ((base.blackout b₀ b₁ inj).truncate b).point = { base.point with horizon := b } := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Run.truncate_key]; exact Run.withEvents_key _ _
  · rw [Run.truncate_eq]; exact Run.withEvents_sel _ _
  · rw [Run.truncate_eq, ← Run.blackout_point (rho := base) (b₀ := b₀) (b₁ := b₁)
      (inj := inj)]
    rfl

theorem sameData (base : Model.Run F E) (b₀ b₁ : Time) :
    SameData (base.blackout b₀ b₁) (base.blackout 0 0) := by
  -- each side is compared with `base`: a comparison of the two runs unfolds their schedules
  have relay (b₀ b₁ : Time) : (base.blackout b₀ b₁).relay = base.relay := by
    rw [Run.blackout, Run.injectRun, Run.withEvents_eq]
  have hash (b₀ b₁ : Time) : (base.blackout b₀ b₁).hash = base.hash := by
    rw [Run.blackout, Run.injectRun, Run.withEvents_eq]
  exact ⟨Run.blackout_point.trans Run.blackout_point.symm,
    (Run.withEvents_key _ _).trans (Run.withEvents_key _ _).symm,
    (Run.withEvents_sel _ _).trans (Run.withEvents_sel _ _).symm,
    (relay b₀ b₁).trans (relay 0 0).symm, (hash b₀ b₁).trans (hash 0 0).symm⟩

namespace Scene
variable {L : Leaders F} {K : Advert} {R : ∀ pub, (F pub).Role → Prop} {base : Model.Run F E}
  {f s q : V} {C : Finset V} {X : Set Slot} {inj : Time → V → List (protoOf F E).Object}
  (S : Scene L R base f s q C X inj)
  {b₀ b₁ : Time}
include S

theorem valid : (base.blackout b₀ b₁ inj).ExecutionValid :=
  Run.blackout_valid S.injects S.horizon S.sel

theorem clean : ¬ (base.blackout b₀ b₁ inj).HashCollision := by
  refine Run.not_hashCollision_of_injective (Run.injectiveHash_iff.2 ?_)
  rw [Run.blackout, Run.injectRun, Run.withEvents_eq]
  exact S.hash

theorem cleanAt : CleanAt E.ΔAC (base.blackout b₀ b₁ inj) :=
  ⟨rfl, S.valid.toStructuralValid, S.valid.unforged, S.clean⟩

theorem txs : (base.blackout b₀ b₁ inj).EagerTxDelivery :=
  eagerRelay_txs _ (by rw [Run.blackout, Run.injectRun, Run.withEvents_eq]; exact S.relay)

private theorem committee_eq : Consensus.committee (base.blackout b₀ b₁ inj) = fun _ => C := by
  funext t
  rw [← S.committee t, Run.blackout, Run.injectRun, Run.withEvents_eq]
  rfl

theorem ready {v : V} (h : v ≠ f) (hs : v ≠ s) (c t : Time) :
    (base.blackout b₀ b₁ inj).point.Ready c v t := by
  rw [Run.blackout_point]
  exact ready_of_ne S.awake S.faulty h hs c t

private theorem honest {v : V} (h : v ≠ f) (t : Time) :
    (base.blackout b₀ b₁ inj).point.HonestAt v t := by
  rw [Run.blackout_point]
  exact honest_of_ne S.faulty h t

/-- Every leader pattern recurs on the runs of these validators, faults and selection that end
before the slots of `X`. -/
private theorem led_of {rho : Model.Run F E} (hk : rho.key = base.key) (hs : rho.sel = base.sel)
    {b : Time} (hp : rho.point = { base.point with horizon := b })
    (hX : ∀ n ∈ X, b < (L.grid (pubOf E)).slotTime n) (cap : Capability) (i : K.Idx) (a z : Time) :
    LedOn L K rho cap i a z := by
  have all : PatternRecurrence rho.point rho.key (fun _ => {base.key.symm q}) (L.grid (pubOf E))
      (K.progress cap i) (delays rho K.params.catchUp) a z := by
    refine patternRecurrence_of_all fun n j _ => ?_
    unfold HonestReadyIn
    rw [hk, hp]
    refine ⟨Finset.singleton_nonempty _, fun k h => ?_⟩
    rw [Finset.mem_singleton.1 h, Equiv.apply_symm_apply]
    exact ⟨ready_of_ne (p := { base.point with horizon := b }) S.awake S.faulty S.leader.1
      S.leader.2 _ _, honest_of_ne (p := { base.point with horizon := b }) S.faulty S.leader.1 _⟩
  intro t ht hz hb
  obtain ⟨n, hn, hn', h⟩ := all t ht hz hb
  refine ⟨n, hn, hn', fun j hj => ?_⟩
  have hnX : n + j ∉ X := fun h => by
    have h1 := hX _ h
    have h2 : (j : Time) * (L.grid (pubOf E)).slotLen ≤
        ((K.progress cap i).pattern.span : Time) * (L.grid (pubOf E)).slotLen :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Pattern.le_span hj)
        (L.grid (pubOf E)).slotLen_pos.le
    rw [hp] at hb
    change _ ≤ b at hb
    rw [TimeGrid.slotTime_add] at h1
    unfold Recurrence.len at hb
    push_cast at hb
    linarith
  have h := h j hj
  unfold HonestReadyIn at h ⊢
  dsimp only
  rwa [hs, S.lead _ hnX]

/-- A run of these validators, faults and selection is steady through its horizon `b`, if it is
causal and serves its messages at once, and if `f` is faulty all the time or not yet. -/
private theorem steady_of {rho : Model.Run F E} (hk : rho.key = base.key) (hs : rho.sel = base.sel)
    {b : Time} (hp : rho.point = { base.point with horizon := b }) (hc : rho.Causal)
    (hf : f ∈ base.faultyAt 0 ∨ f ∉ base.faultyAt b)
    (served : ∀ {i e}, rho.events[i]? = some e → ∀ o ∈ rho.releasesAt i, ∀ t,
      (e.time < t ∨ ∃ v, e = .tick v t) → t ≤ rho.horizon → ∀ w, w ∉ rho.faultyAt t →
        E.awake w t = true → rho.receives w o t) : Steady R rho := by
  have hh : rho.horizon = b := congrArg EnvPoint.horizon hp
  have hfa : rho.faultyAt = base.faultyAt := congrArg EnvPoint.faultyAt hp
  have here : ∀ v, v ≠ f → v ≠ s → Present rho v := fun v h1 h2 =>
    ⟨fun h => h1 (Finset.mem_singleton.1 (S.faulty _ (by rw [← hfa]; exact h))), fun t =>
      (S.awake v t).trans (by simp [h2])⟩
  have hfs : ∀ v, v = s → ∀ t, E.awake v t = false := fun v h t =>
    (S.awake v t).trans (by simp [h])
  refine ⟨hc, fun v => ?_, fun he o ho t ht hth w hw => served he o ho t ht hth w
    (fun h => hw.1 (rho.faultyAt_mono hth h)) (hw.2 t), f, s, here, fun r hr => ?_⟩
  · by_cases h2 : v = s
    · exact .inr fun t _ _ _ => hfs v h2 t
    by_cases h1 : v = f
    · subst h1
      rcases hf with hf | hf
      · exact .inr fun t h0 _ h => h (by
          change v ∈ rho.faultyAt t
          rw [hfa]; exact base.faultyAt_mono h0 hf) |>.elim
      · exact .inl ⟨fun h => hf (by rw [← hh, ← hfa]; exact h), fun t =>
          (S.awake v t).trans (by simp [h2])⟩
    · exact .inl (here v h1 h2)
  · rw [hk, hs]; exact S.seats r hr

variable (ha : K.params.Admissible) (hroom : K.params.Room (Fintype.card V))
include ha hroom

/-- **The run is in the outage regime**, at all outage times. -/
theorem outage {T : Time} (hT : OutageTimes K.params E.ΔAC T b₀ b₁) :
    Outage K (base.blackout b₀ b₁ inj) T b₀ b₁ := by
  have hc : 0 ≤ max (delays (base.blackout b₀ b₁ inj) K.params.catchUp)
      (delays (base.blackout b₀ b₁ inj) K.params.η - 1) :=
    le_max_of_le_left (mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le)
  have hh : (base.blackout b₀ b₁ inj).horizon = base.point.horizon := Run.withEvents_horizon _ _
  refine ⟨hT, Run.blackout_net S.injects S.horizon S.delay S.txs, ?_, fun δ _ _ => ?_⟩
  · rw [Run.blackout_point]
    exact (point_eta S.awake S.faulty ha hroom _ _ _ _ _).sleepyIn
  · rw [S.committee_eq, Run.blackout_point, hh]
    exact EnvPoint.sleepyIn_iff_committee.2
      (point_committee S.awake S.faulty ha hroom S.fit _ _ _ hc)

/-- A synchronous run of these validators, faults and selection is sleepy. -/
private theorem sleepy_of {rho : Model.Run F E} (hk : rho.key = base.key) (hs : rho.sel = base.sel)
    {b : Time} (hp : rho.point = { base.point with horizon := b })
    (hnet : rho.log.PSync rho.point 0) : Sleepy K rho := by
  have hc : Consensus.committee rho = fun _ => C := by
    funext t
    rw [← S.committee t]
    unfold Consensus.committee
    rw [hk, hs]
  have hh : rho.horizon = b := congrArg EnvPoint.horizon hp
  refine ⟨hnet, ?_, ?_⟩
  · rw [hp]
    exact (point_sleepy (p := { base.point with horizon := b }) S.awake S.faulty ha hroom
      _ _ _ _).sleepyIn
  · rw [hc, hp, hh]
    exact EnvPoint.sleepyIn_iff_committee.2
      (point_committee (p := { base.point with horizon := b }) S.awake S.faulty ha hroom S.fit
        _ _ _ (mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le))

/-- **The run is sleepy until the outage starts.** -/
theorem sleepy_before {b : Time} (hb : b ≤ b₀) (hbh : b ≤ base.horizon) :
    Sleepy K ((base.blackout b₀ b₁ inj).truncate b) := by
  obtain ⟨hk, hs, hp⟩ := cut base b₀ b₁ b inj
  have hbh' : b ≤ (base.blackout b₀ b₁ inj).horizon :=
    hbh.trans (Run.withEvents_horizon _ _).ge
  refine S.sleepy_of ha hroom hk hs hp ?_
  have hag := ((base.blackout b₀ b₁ inj).truncate_prefix S.valid b).2.2.1
  have hs := (sysOf_delivers_iff (F := F) (base.blackout b₀ b₁ inj) _ _).2
    (Run.blackout_net (b₀ := b₀) (b₁ := b₁) S.injects S.horizon S.delay S.txs).1
  rw [show (base.blackout b₀ b₁ inj).truncate b = (base.blackout b₀ b₁ inj).upTo b from
    Run.truncate_eq _ b] at hag ⊢
  refine (sysOf_delivers_iff (F := F) _ _ _).1 (CommLog.Delivers.prefix
    (hs.reindex (f := fun a => max a 0) (fun a => le_max_left a 0) (fun _ => rfl) hb) hag hbh'
    fun a => ?_)
  have := le_max_left a 0
  have := E.ΔAC_pos
  change a ≤ max a 0 + E.ΔAC - 1
  dsimp only [Time] at *; omega

/-- **What is submitted in time is confirmed before the outage.** -/
theorem live {ys : List Tx} (correct : LiveOn L K R V ys)
    (hQ : ∀ b, ys = [] → Quiet ((base.blackout b₀ b₁ inj).truncate b)) {cap : Capability}
    (hcap : cap ≠ .final) {g : O.Id}
    (hg : O.output cap = some g) (i : K.Idx) {x : Tx} {t t' : Time}
    (hx : base.point.SubmittedToSome x t) (ht0 : 0 ≤ t)
    (ht : t + E.ΔAC + (K.params.latency cap i : Time) * E.ΔAC ≤ t') (hb : t' < b₀)
    (hh : t' ≤ base.horizon) (hf : f ∈ base.faultyAt 0 ∨ f ∉ base.faultyAt t')
    (hinj : ∀ t ≤ t', ∀ v, inj t v = [])
    (hX : ∀ n ∈ X, t' < (L.grid (pubOf E)).slotTime n) {v : V}
    (hv : base.point.Ready ((K.params.catchUp : Time) * E.ΔAC) v t') :
    x ∈ (reads (base.blackout b₀ b₁ inj)).readAt g v t' := by
  have ht' : 0 ≤ t' := by
    have := mul_nonneg (Int.natCast_nonneg (K.params.latency cap i)) E.ΔAC_pos.le
    linarith [E.ΔAC_pos]
  obtain ⟨hk, hsel, hp⟩ := cut base b₀ b₁ t' inj
  have hval : ((base.blackout b₀ b₁ inj).truncate t').ExecutionValid :=
    Run.truncate_valid S.valid ht' (hh.trans (Run.withEvents_horizon _ _).ge)
  obtain ⟨hP, -, -, hc⟩ := (base.blackout b₀ b₁ inj).truncate_prefix S.valid t'
  have steady : Steady R ((base.blackout b₀ b₁ inj).truncate t') := by
    refine S.steady_of hk hsel hp (Run.truncate_causal S.valid fun i w o t ht hi => ?_) hf
      fun {i e} he o ho t hte hth w hw haw => ?_
    · obtain ⟨j, hj, e, he, -, ho⟩ := (Run.blackout_source S.injects hi).resolve_left (by
        rw [hinj t ht w]; exact List.not_mem_nil)
      cases e with
      | tick v s => exact ⟨j, v, s, hj, Or.inl he, ho⟩
      | deliver v p s => exact ⟨j, v, s, hj, Or.inr ⟨p, he⟩, ho⟩
      | restart v s => simp [Run.releasesAt, he] at ho
    · obtain ⟨zs, hs, hys⟩ := (base.blackout b₀ b₁ inj).truncate_split S.valid.sorted t'
      have hil := (List.getElem?_eq_some_iff.1 he).1
      have het : e.time ≤ t' := (Run.mem_truncate_events.1 (List.mem_of_getElem? he)).2
      rw [Run.truncate_getElem? hs hil] at he
      rw [Run.truncate_releasesAt hs hil] at ho
      rw [Run.truncate_horizon] at hth
      rw [Run.truncate_faultyAt] at hw
      refine (Run.truncate_receives_iff hs hys hth).2 (Run.injectEvents_receives _ _ _
        S.injects.selected S.horizon he ho ?_ hte (hth.trans hh) (by
          rwa [show (base.blackout b₀ b₁ inj).faultyAt = base.faultyAt from
            congrArg EnvPoint.faultyAt Run.blackout_point] at hw) haw)
      have h0 : Run.holdBack b₀ b₁ e = 0 := Run.holdBack_eq_zero fun h => by linarith [h.1]
      rw [h0, add_zero]
      rcases hte with h | ⟨v, rfl⟩
      · exact h.le
      · exact le_rfl
  refine hP.txLive (correct _ hval (fun h => S.clean (hc h)) (hQ t') steady
    (S.sleepy_before ha hroom hb.le hh) (fun cap i => S.led_of hk hsel hp hX cap i _ _)
    cap g hcap hg i) x t t' ?_ ?_ le_rfl v
    (by rw [← Run.blackout_point (b₀ := b₀) (b₁ := b₁) (inj := inj)] at hv; exact hv)
  · change (base.blackout b₀ b₁ inj).point.SubmittedToSome x t
    rw [Run.blackout_point]; exact hx
  · rw [max_eq_left ht0]; exact ht

omit ha hroom in
/-- **The leader's message of a slot that starts with the outage is late.** -/
theorem late (send : LeadersSend L K V) {n : Slot} (hn : 0 < n) (hX : n ∉ X)
    (hb : b₀ = (L.grid (pubOf E)).slotTime n) (hb₁ : b₀ + E.ΔAC ≤ b₁) (hh : b₁ ≤ base.horizon)
    {w : V} (hw : w ≠ q ∧ w ≠ f ∧ w ≠ s) : LateTo (base.blackout b₀ b₁ inj) b₀ b₁ w := by
  let r := base.blackout b₀ b₁ inj
  have hΔ := E.ΔAC_pos
  have hkey : r.key = base.key := Run.withEvents_key _ _
  have hhor : r.horizon = base.horizon := Run.withEvents_horizon _ _
  have hq : r.key (base.key.symm q) = q := by rw [hkey]; exact Equiv.apply_symm_apply _ _
  have h0 : 0 ≤ b₀ := by
    rw [hb]; exact mul_nonneg (Int.natCast_nonneg _) (L.grid (pubOf E)).slotLen_pos.le
  obtain ⟨o, ho, hsig, hslow, honly⟩ := send r S.valid S.clean n (base.key.symm q) hn
    ((congrFun (Run.withEvents_sel _ _) _).trans (S.lead n hX)) (hb ▸ h0)
    (by rw [hhor, ← hb]; linarith) (by rw [hq]; exact S.ready S.leader.1 S.leader.2 _ _)
  rw [hq, ← hb] at ho
  rw [hq] at hsig honly
  refine ⟨q, o, b₀, hw.1.symm, le_rfl, hb₁, ho, hslow, fun u hu => ?_, ?_⟩
  · have h : u ≠ f ∧ u ≠ s := by
      rcases List.mem_cons.1 hu with rfl | hu
      · exact S.leader
      · obtain rfl := List.mem_singleton.1 hu
        exact hw.2
    refine ⟨(S.ready h.1 h.2 0 _).1, fun t _ _ => (S.awake u t).trans (by simp [h.2])⟩
  intro i hi ht hview
  rcases Run.blackout_view S.injects S.valid hi ht hview hsig hw.1.symm with
    ⟨u, hu, hr⟩ | ⟨u, x, p, hp, hpo⟩
  swap
  · refine S.leader.1 (Finset.mem_singleton.1 (S.faulty u (S.injects.faulty u x p hp o hpo q ?_)))
    rw [← hsig]
    unfold Run.signerOf
    rw [show r.key = base.key from hkey]
  have := honly u hr
  rw [← hb] at this
  exact absurd hu (this ▸ lt_irrefl _)

end Scene

/-! ### The runs in which one validator leads every slot -/

namespace Scene
variable {L : Leaders F} {K : Advert} {R : ∀ pub, (F pub).Role → Prop} {base : Model.Run F E}
  {f s q : V} {C : Finset V} (S : Scene L R base f s q C) {b₀ b₁ : Time}

include S in
/-- With no transaction but `0` submitted, the run is quiet. -/
theorem quiet (h : ∀ v t, ∀ x ∈ base.submit v t, x = 0) : Quiet (base.blackout b₀ b₁) := by
  refine ⟨?_, ⟨f, ?_⟩, Run.blackout_causal, ?_⟩ <;>
    simp only [Run.blackout, Run.injectRun, Run.withEvents_eq]
  exacts [h, S.faulty, S.relay]

include S in
/-- So is its beginning. -/
theorem quiet_truncate (h : ∀ v t, ∀ x ∈ base.submit v t, x = 0) (b : Time) :
    Quiet ((base.blackout b₀ b₁).truncate b) := by
  have q := S.quiet h (b₀ := b₀) (b₁ := b₁)
  refine ⟨?_, ?_, Run.truncate_causal S.valid fun i w o t _ => Run.causal_iff.1 Run.blackout_causal
    i w o t, ?_⟩ <;>
    simp only [Run.truncate_eq]
  exacts [q.submit, q.faulty, q.relay]

variable (ha : K.params.Admissible) (hroom : K.params.Room (Fintype.card V))
include S ha hroom

/-- Without an outage the run is sleepy throughout. -/
theorem sleepy : Sleepy K (base.blackout 0 0) :=
  S.sleepy_of ha hroom (Run.withEvents_key _ _) (Run.withEvents_sel _ _) Run.blackout_point
    (Run.blackout_psync S.injects S.horizon S.delay le_rfl S.txs)

/-- Without an outage, what is submitted in time is read. -/
theorem live_sync {ys : List Tx} (correct : LiveOn L K R V ys)
    (hQ : ys = [] → Quiet (base.blackout 0 0)) {cap : Capability} (hcap : cap ≠ .final) {g : O.Id}
    (hg : O.output cap = some g) (i : K.Idx) {x : Tx} {t t' : Time}
    (hx : base.point.SubmittedToSome x t) (ht0 : 0 ≤ t)
    (ht : t + E.ΔAC + (K.params.latency cap i : Time) * E.ΔAC ≤ t') (hh : t' ≤ base.horizon)
    (h0 : f ∈ base.faultyAt 0) {v : V} (hf : v ≠ f) (hs : v ≠ s) :
    x ∈ (reads (base.blackout 0 0)).readAt g v t' := by
  have hv := S.valid (b₀ := 0) (b₁ := 0)
  have steady : Steady R (base.blackout 0 0) := by
    refine S.steady_of (Run.withEvents_key _ _) (Run.withEvents_sel _ _) Run.blackout_point
      Run.blackout_causal (.inl h0) fun {i e} he o ho t hte hth w hw haw => ?_
    refine Run.injectEvents_receives _ _ _ S.injects.selected S.horizon he ho ?_ hte
      (hth.trans (Run.withEvents_horizon _ _).le) (by
        rwa [show (base.blackout 0 0).faultyAt = base.faultyAt from
          congrArg EnvPoint.faultyAt Run.blackout_point] at hw) haw
    have h0 : Run.holdBack 0 0 e = 0 := Run.holdBack_eq_zero fun h => by linarith [h.1, h.2]
    rw [h0, add_zero]
    rcases hte with h | ⟨v, rfl⟩
    · exact h.le
    · exact le_rfl
  refine correct _ hv S.clean hQ steady (S.sleepy ha hroom)
    (S.led_of (Run.withEvents_key _ _) (Run.withEvents_sel _ _) Run.blackout_point
      (fun _ h => absurd h (Set.notMem_empty _)) · · _ _) cap g hcap hg i
    x t t' ?_ ?_ ?_ v (S.ready hf hs _ _)
  · change (base.blackout 0 0).point.SubmittedToSome x t
    rw [Run.blackout_point]; exact hx
  · rw [max_eq_left ht0]; exact ht
  · exact hh.trans (Run.withEvents_horizon _ _).ge

omit ha hroom in
/-- A transaction first submitted when the outage starts is read by nobody but the leader before the
outage ends. -/
theorem not_read (source : ReadsLeaders L V) {y : Tx}
    (hy : ∀ u t, 0 ≤ t → y ∈ base.submit u t → b₀ ≤ t) {w : V} (hw : w ≠ q ∧ w ≠ f) {t : Time}
    (ht0 : 0 ≤ t) (ht : t < b₁) (g : O.Id) : y ∉ (reads (base.blackout b₀ b₁)).readAt g w t := by
  let r := base.blackout b₀ b₁
  intro h
  have hle : (reads r).endCut t ≤ r.events.length := Nat.findGreatest_le _
  have hct : r.cutTime ((reads r).endCut t) ≤ t :=
    Nat.findGreatest_spec (P := fun i => r.cutTime i ≤ t) (Nat.zero_le _) ht0
  obtain ⟨o, ho, n, k, hk, hsig, hin⟩ := source r S.valid Run.blackout_causal g w _ hle
    (S.honest hw.2 _) y h
  have hq : r.key k = q := by
    have hk' : k ∈ base.sel (L.role (pubOf E) n) := by
      rwa [show r.sel = base.sel from Run.withEvents_sel _ _] at hk
    rw [S.lead _ (Set.notMem_empty _), Finset.mem_singleton] at hk'
    rw [hk', show r.key = base.key from Run.withEvents_key _ _, Equiv.apply_symm_apply]
  rw [hq] at hsig hin
  obtain ⟨u, hu, hr⟩ :=
    (Run.blackout_view .none S.valid hle (hct.trans_lt ht) ho hsig hw.1.symm).resolve_right
      fun ⟨_, _, _, h, _⟩ => List.not_mem_nil h
  obtain ⟨v, z, hz0, hz, hv⟩ := hin u hr
  have hb : y ∈ base.submit v z ++ base.relay v z := by
    change y ∈ r.submit v z ++ r.relay v z at hv
    simpa only [r, Run.blackout, Run.injectRun, Run.withEvents_eq] using hv
  have : ∃ v' z', 0 ≤ z' ∧ z' ≤ z ∧ y ∈ base.submit v' z' := by
    rcases List.mem_append.1 hb with hb | hb
    · exact ⟨v, z, hz0, le_rfl, hb⟩
    rw [S.relay, eagerRelay_apply] at hb
    split at hb
    swap
    · cases hb
    obtain ⟨v', -, hv'⟩ := List.mem_flatMap.1 hb
    obtain ⟨z', h0, hz', hv'⟩ := mem_mempool hv'
    split at hv'
    · exact ⟨v', z', h0, hz', hv'⟩
    · cases hv'
  obtain ⟨v', z', h0, hz', hs⟩ := this
  linarith [hy v' z' h0 hs]

end Scene

/-! ## The theorems -/

/-- **An outage with late messages and a transaction at stake**: the ready node `u` reads it. The
leader window `i` says how early that transaction was submitted. -/
structure LateOutage (L : Leaders F) (K : Advert) (Δ : Time) (i : K.Idx) (rho : Model.Run F E)
    (T b₀ b₁ : Time) (u : V) : Prop where
  clean : CleanAt Δ rho
  outage : Outage K rho T b₀ b₁
  active : OutageActive (delays rho K.params.catchUp) (delays rho K.params.recovery) T b₀ b₁
    rho.point
  /-- The outage uses the whole budget. -/
  long : b₁ = b₀ + delays rho K.params.budget
  late : LateMessage rho b₀ b₁
  /-- Until the outage is over, a node sees nothing that another validator signed in it. -/
  silent : ∀ w i, i ≤ rho.events.length → rho.cutTime i < b₁ → ∀ o ∈ rho.ViewIdx w i, ∀ v,
    rho.signerOf o = some v → v ≠ w → ∃ t < b₀, rho.releases v o t
  /-- One validator sleeps throughout; nobody else ever does. -/
  awake : ∃ s, ∀ v t, E.awake v t = !decide (v = s)
  stake : ReadsSomething K rho T u
  /-- `u` reads a transaction `x` that was submitted to an honest awake validator at `a`, one
  message delay and the latency of the leader window `i` before `T`, and at no other time. -/
  fresh : ∃ g x v a, O.output .stable = some g ∧ x ∈ (reads rho).readAt g u T ∧
    T = a + E.ΔAC + delays rho (K.params.latency .stable i) ∧ rho.point.HonestAt v a ∧
    E.awake v a = true ∧ x ∈ rho.submit v a ∧ ∀ w t, x ∈ rho.submit w t → t = a

variable {L : Leaders F} {K : Advert} {R : ∀ pub, (F pub).Role → Prop} {Δ : Time}

omit [DecidableEq V] in
/-- With one committee at all times, two keys always fit it. No other role is asked to fit. -/
theorem canLead_of_committee {L : Leaders F} {E : Env V} (h3 : 3 ≤ Fintype.card V)
    (h : ∃ D : Finset (Fin (Fintype.card V)), ∀ q, ∃ sel, (protoOf F E).SelAdmits sel ∧
      (∀ n, sel (L.role (pubOf E) n) = {q}) ∧
      ∀ t, ((protoOf F E).participationRole t).elim Finset.univ sel = D) :
    CanLead L (fun _ _ => False) (pubOf E) := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨f, s, hfs, hfit⟩ := exists_outage_pair h3 D
  exact ⟨D, f, s, hfs, hfit, fun q =>
    let ⟨sel, h1, h2, h3⟩ := hD q; ⟨sel, h1, h2, h3, fun _ h => h.elim⟩⟩

/-- The scenes: `q` leads every slot outside `X` and `f` the slots of `X`. The network delivers
messages `inj` that `f` signs, once it is faulty, as the leader of a slot of `X`. -/
theorem exists_scene (h4 : 4 ≤ Fintype.card V) (hΔ : 1 < Δ)
    (lead : ∀ E : Env V, CanLead L R (pubOf E)) :
    ∃ (f s q w : V) (C : Finset V), (q ≠ f ∧ q ≠ s) ∧ f ≠ s ∧
      (w ≠ q ∧ w ≠ f ∧ w ≠ s) ∧ ∀ (faultyAt : Time → Finset V) (hm : Monotone faultyAt),
        (∀ t, faultyAt t ⊆ {f}) → ∀ (H : Time) (submit : V → Time → List Tx), 0 ≤ H →
        let E : Env V := ⟨Δ, zero_lt_one.trans hΔ, asleepAlways s⟩
        ∀ (X : Set Slot) (inj : Fin (Fintype.card V) → Time → V → List (protoOf F E).Object),
          (∀ m ∈ X, ∀ n, L.role (pubOf E) n = L.role (pubOf E) m → n ∈ X) →
          (∀ k t v o, o ∈ inj k t v → f ∈ faultyAt t ∧ ∃ m ∈ X, ∀ d, Obj.Contains o d →
            d.auth = .signed k (L.role (pubOf E) m)) →
          ∃ base : Model.Run F E, Scene L R base f s q C X (inj (base.key.symm f)) ∧
            base.point = ⟨E, faultyAt, hm, H, submit⟩ ∧
            ∀ m ∈ X, base.sel (L.role (pubOf E) m) = {base.key.symm f} := by
  classical
  let key : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  obtain ⟨D, f', s', hfs', hDf, hD⟩ := lead ⟨Δ, zero_lt_one.trans hΔ, allAwake⟩
  -- the keys `f'` and `s'` go to the two validators that are away
  obtain ⟨e, he0, he2⟩ := exists_perm_pair (N := Fintype.card V) (a := ⟨0, by omega⟩)
    (b := ⟨2, by omega⟩) (by simp) f' s' hfs'
  let key' : Fin (Fintype.card V) ≃ V := e.symm.trans key
  have hkf : key'.symm (key ⟨0, by omega⟩) = f' := by simp [key', he0]
  have hks : key'.symm (key ⟨2, by omega⟩) = s' := by simp [key', he2]
  have hmem : ∀ v, v ∈ D.map key'.toEmbedding ↔ key'.symm v ∈ D := fun v => by
    rw [Finset.mem_map_equiv]
  have hfit : key ⟨0, by omega⟩ ∉ D.map key'.toEmbedding ∧ key ⟨2, by omega⟩ ∉
        D.map key'.toEmbedding ∨ Fintype.card V - 1 ≤ (D.map key'.toEmbedding).card ∧
        ((D.map key'.toEmbedding).card < Fintype.card V → key ⟨2, by omega⟩ ∉
          D.map key'.toEmbedding) := by
    rw [hmem, hmem, hkf, hks, Finset.card_map]
    exact hDf
  have hne : ∀ i j : Fin (Fintype.card V), i ≠ j → key i ≠ key j := fun _ _ h => key.injective.ne h
  refine ⟨key ⟨0, by omega⟩, key ⟨2, by omega⟩, key ⟨1, by omega⟩, key ⟨3, by omega⟩,
    D.map key'.toEmbedding, ⟨hne _ _ (by simp), hne _ _ (by simp)⟩, hne _ _ (by simp),
    ⟨hne _ _ (by simp), hne _ _ (by simp), hne _ _ (by simp)⟩,
    fun faultyAt hm hf H submit hH X inj hX hin => ?_⟩
  obtain ⟨selq, hadm, hl, hc, hr⟩ := hD (key'.symm (key ⟨1, by omega⟩))
  obtain ⟨self, hadm', hl', hc', hr'⟩ := hD (key'.symm (key ⟨0, by omega⟩))
  let E : Env V := ⟨Δ, zero_lt_one.trans hΔ, asleepAlways (key ⟨2, by omega⟩)⟩
  let sel : (protoOf F E).Role → Finset (Fin (Fintype.card V)) := fun r =>
    if ∃ m ∈ X, r = L.role (pubOf E) m then self r else selq r
  have hself : ∀ m ∈ X, sel (L.role (pubOf E) m) = {key'.symm (key ⟨0, by omega⟩)} := fun m h =>
    (ite_eq_left ⟨m, h, rfl⟩).trans (hl' m)
  obtain ⟨hash, hinj⟩ := Countable.exists_injective_nat (protoOf F E).Item
  let base : Model.Run F E := Model.Run.mk (F := F) (E := E) faultyAt hm H [] key' sel submit
    (eagerRelay E faultyAt submit) hash
  refine ⟨base, ⟨hH, hΔ, fun r => ?_, rfl, hinj, fun v t => asleepAlways_apply _ v t, hf,
    fun n hn => ?_, fun t => ?_, ?_, fun r h => ?_, ⟨hne _ _ (by simp), hne _ _ (by simp)⟩,
    ⟨fun t v o ho d hd k r hk => ?_, fun t v o ho d hd u hu => ?_⟩⟩, rfl, hself⟩
  · change ((F (pubOf E)).selSpec r).Admits (sel r)
    unfold sel
    split_ifs
    exacts [hadm' r, hadm r]
  · refine (ite_eq_right ?_).trans (hl n)
    rintro ⟨m, hm, h⟩
    exact hn (hX m hm n h)
  · unfold committee
    cases hro : (protoOf F E).participationRole t with
    | none =>
      have h' : ((protoOf F E).participationRole t).elim Finset.univ selq = D := hc t
      rw [hro] at h'
      rw [← show Finset.univ = D from h']
      exact (Finset.map_univ_equiv key').symm
    | some r =>
      have h1 : ((protoOf F E).participationRole t).elim Finset.univ selq = D := hc t
      have h2 : ((protoOf F E).participationRole t).elim Finset.univ self = D := hc' t
      rw [hro] at h1 h2
      refine congrArg (Finset.map key'.toEmbedding) ?_
      change sel r = D
      unfold sel
      split_ifs
      exacts [h2, h1]
  · exact hfit
  · change Fits (key'.symm (key ⟨0, by omega⟩)) (key'.symm (key ⟨2, by omega⟩)) (sel r)
    rw [hkf, hks]
    unfold sel
    split_ifs
    exacts [hr' r h, hr r h]
  · obtain ⟨-, m, hmX, h⟩ := hin _ _ _ _ ho
    obtain ⟨rfl, rfl⟩ := Auth.signed.inj ((h d hd).symm.trans hk)
    change _ ∈ sel _
    rw [hself m hmX]
    exact Finset.mem_singleton_self _
  · obtain ⟨hft, m, -, h⟩ := hin _ _ _ _ ho
    have hu' : (some (key' (key'.symm (key ⟨0, by omega⟩))) : Option V) = some u := by
      rw [← hu]
      unfold Run.signerOf Obj.signer?
      rw [h d hd]
      rfl
    rw [Equiv.apply_symm_apply] at hu'
    exact Option.some.inj hu' ▸ hft

omit [Fintype V] in
/-- If nothing is submitted when the outage starts, only transaction `0` is ever submitted. -/
private theorem zero_of {submit : V → Time → List Tx} {ys : List Tx} {src q : V} {a b : Time}
    (h : submit = fun v t => if v = src ∧ t = a then [0] else if v = q ∧ t = b then ys else [])
    (hy : ys = []) : ∀ v t, ∀ x ∈ submit v t, x = 0 := by
  intro v t x hx
  rw [h, hy] at hx
  dsimp only at hx
  split_ifs at hx
  · exact List.mem_singleton.1 hx
  · cases hx
  · cases hx

/-- The shared part: transaction `0` is submitted at `a` to `src`, which is honest until the arming
time `T`, and is confirmed just by then; `ys` is submitted to the leader when the outage starts. -/
private theorem lateOutage_of {ys : List Tx} (ha : K.params.Admissible)
    (hroom : K.params.Room (Fintype.card V))
    (correct : LiveOn L K R V ys)
    (send : LeadersSend L K V) (source : ReadsLeaders L V) (hE : E.ΔAC = Δ)
    {base : Model.Run F E} {f s q w src : V} {C : Finset V}
    (S : Scene L R base f s q C) (hfs : f ≠ s) (hw : w ≠ q ∧ w ≠ f ∧ w ≠ s) (i : K.Idx)
    {a T b₀ : Time} {n : Slot} (h0 : 0 ≤ a) (hn : b₀ = (L.grid (pubOf E)).slotTime n)
    (hT : T = a + E.ΔAC + (K.params.latency .stable i : Time) * E.ΔAC)
    {gs ga : O.Id} (hgs : O.output .stable = some gs) (hga : O.output .available = some ga)
    (hz : 0 ∉ ys) (hb : T + (K.params.lag : Time) * E.ΔAC < b₀)
    (hH : base.horizon = b₀ + (K.params.budget : Time) * E.ΔAC +
      (K.params.recovery : Time) * E.ΔAC)
    (hfT : f ∈ base.faultyAt 0 ∨ f ∉ base.faultyAt T)
    (hsrc : ∀ t ≤ T, base.point.HonestAt src t) (hs : src ≠ s)
    (hsub : base.submit = fun v t => if v = src ∧ t = a then [0] else
      if v = q ∧ t = b₀ then ys else []) :
    LateOutage L K Δ i (base.blackout b₀ (b₀ + (K.params.budget : Time) * E.ΔAC)) T b₀
      (b₀ + (K.params.budget : Time) * E.ΔAC) src ∧
    (f ∈ base.faultyAt 0 → 1 ∈ ys → (∃ i, K.params.latency .available i + 2 ≤ K.params.budget) →
      Noticed K (base.blackout b₀ (b₀ + (K.params.budget : Time) * E.ΔAC)) b₀
        (b₀ + (K.params.budget : Time) * E.ΔAC)) := by
  subst hE
  have hΔ := E.ΔAC_pos
  have nn : ∀ m : Nat, 0 ≤ (m : Time) * E.ΔAC := fun m => mul_nonneg (Int.natCast_nonneg m) hΔ.le
  have h1 := nn (K.params.latency .stable i)
  have h2 := nn K.params.lag
  have h3 := nn K.params.recovery
  have h4 : E.ΔAC ≤ (K.params.budget : Time) * E.ΔAC :=
    le_mul_of_one_le_left hΔ.le (by exact_mod_cast ha.budget_pos)
  have hT0 : 0 ≤ T := by linarith
  have haw : ∀ v ≠ s, ∀ t, E.awake v t = true := fun v hv t => (S.awake v t).trans (by simp [hv])
  have hr : base.point.Ready ((K.params.catchUp : Time) * E.ΔAC) src T :=
    ⟨hsrc T le_rfl, fun t _ _ => haw src hs t⟩
  have hr' : (base.blackout b₀ (b₀ + (K.params.budget : Time) * E.ΔAC)).point.Ready
      ((K.params.catchUp : Time) * E.ΔAC) src T := by rw [Run.blackout_point]; exact hr
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have : b₀ = 0 := by rw [hn]; simp [TimeGrid.slotTime]
      linarith
    · exact h
  have hx : base.point.SubmittedToSome 0 a := ⟨src, a, h0, le_rfl, hsrc a (by linarith),
    haw src hs a, by
      change 0 ∈ base.submit src a
      rw [hsub]; simp⟩
  have h0' := zero_of hsub
  have hread := S.live (b₀ := b₀) (b₁ := b₀ + (K.params.budget : Time) * E.ΔAC) ha hroom correct
    (fun b hy => S.quiet_truncate (h0' hy) b) (by decide) hgs i hx h0 hT.ge (by linarith)
    (by linarith) hfT (fun _ _ _ => rfl) (fun _ h => absurd h (Set.notMem_empty _)) hr
  have hsub' : (base.blackout b₀ (b₀ + (K.params.budget : Time) * E.ΔAC)).submit = _ :=
    (congrArg EnvPoint.submit Run.blackout_point).trans hsub
  have hsome : (base.blackout b₀ (b₀ + (K.params.budget : Time) * E.ΔAC)).point.SubmittedToSome 0 T
      := by
    rw [Run.blackout_point]
    obtain ⟨v, t, h1, h2, h3⟩ := hx
    exact ⟨v, t, h1, h2.trans (by linarith), h3⟩
  refine ⟨⟨S.cleanAt, S.outage ha hroom ⟨hT0, hb.le, by linarith, le_rfl⟩,
    ⟨hT0, by linarith, by change b₀ + E.ΔAC ≤ _; linarith, ⟨src, hr'⟩,
      ⟨s, b₀, le_rfl, by linarith, S.honest hfs.symm _, (S.awake s b₀).trans (by simp)⟩,
      ⟨w, base.horizon, hH.ge, (Run.withEvents_horizon _ _).ge, S.ready hw.2.1 hw.2.2 _ _⟩⟩, rfl,
    (S.late send hn0 (Set.notMem_empty _) hn (by linarith) (by linarith) hw).lateMessage,
    fun w i hi ht o ho v hv hne => (Run.blackout_view .none S.valid hi ht ho hv hne).resolve_right
      fun ⟨_, _, _, h, _⟩ => List.not_mem_nil h, ⟨s, S.awake⟩,
    ⟨hr', fun g hg => by
        obtain rfl := Option.some.inj (hgs.symm.trans hg)
        exact ⟨0, hread, hsome⟩⟩,
    ⟨gs, 0, src, a, hgs, hread, hT, ?_, haw src hs a, ?_, fun v t h => ?_⟩⟩, ?_⟩
  · rw [Run.blackout_point]; exact hsrc a (by linarith)
  · rw [hsub']; simp
  · rw [hsub'] at h
    dsimp only at h
    split_ifs at h with h1 h2
    · exact h1.2
    · exact absurd h hz
    · cases h
  · rintro hf0 hy1 ⟨j, hj⟩
    have hj' : (K.params.latency .available j : Time) * E.ΔAC + 2 * E.ΔAC ≤
        (K.params.budget : Time) * E.ΔAC := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hΔ.le
    have h5 := nn (K.params.latency .available j)
    refine ⟨base.blackout 0 0, sameData _ _ _, S.cleanAt, S.sleepy ha hroom, w,
      b₀ + E.ΔAC + (K.params.latency .available j : Time) * E.ΔAC, 1, by linarith, by linarith,
      S.ready hw.2.1 hw.2.2 _ _, ⟨q, ?_⟩, fun v t h => ?_, ga, hga, ?_, ?_⟩
    · rw [hsub']
      have : b₀ ≠ a := by linarith
      simpa [this] using hy1
    · rw [hsub'] at h
      dsimp only at h
      split_ifs at h with h1 h2
      · simp at h
      · exact h2.2
      · cases h
    · refine S.live_sync ha hroom correct (fun hy => S.quiet (h0' hy)) (by decide) hga j (t := b₀)
        ⟨q, b₀, by linarith, le_rfl, honest_of_ne S.faulty S.leader.1 _, haw q S.leader.2 _, ?_⟩
        (by linarith) le_rfl (by linarith) hf0 hw.2.1 hw.2.2
      change 1 ∈ base.submit q b₀
      rw [hsub]
      have : b₀ ≠ a := by linarith
      simpa [this] using hy1
    · refine S.not_read source (fun u t _ h => ?_) ⟨hw.1, hw.2.1⟩ (by linarith) (by linarith) ga
      rw [hsub] at h
      dsimp only at h
      split_ifs at h with h1 h2
      · simp at h
      · exact h2.2.ge
      · cases h

theorem exists_slot (G : TimeGrid) {a : Time} (ha : 0 ≤ a) :
    ∃ n : Slot, a < G.slotTime n := by
  refine ⟨a.toNat + 1, ?_⟩
  have h1 : (1 : Time) ≤ G.slotLen := G.slotLen_pos
  have h2 : ((a.toNat + 1 : Nat) : Time) = a + 1 := by
    push_cast
    rw [Int.toNat_of_nonneg ha]
  unfold TimeGrid.slotTime
  rw [h2]
  nlinarith

variable (ha : K.params.Admissible) (hroom : K.params.Room (Fintype.card V))
  (h4 : 4 ≤ Fintype.card V) {ys : List Tx} (correct : LiveOn L K R V ys) (send : LeadersSend L K V)
  (source : ReadsLeaders L V) (lead : ∀ E : Env V, CanLead L R (pubOf E)) {gs ga : O.Id}
  (hgs : O.output .stable = some gs) (hga : O.output .available = some ga) (hz : 0 ∉ ys)
  (hΔ : 1 < Δ) (k : Nat) (i : K.Idx)
include ha hroom h4 correct send source lead hgs hga hz hΔ

/-- **The outage regime contains such a run** at every delay above 1 and armed as late as wished,
at every leader window `i`, with one validator faulty throughout. The transactions `ys` are
submitted when the outage starts: without any the run is quiet, and with transaction `1` the outage
is noticed. -/
theorem exists_lateOutage : ∃ (E : Env V) (rho : Model.Run F E) (T b₀ b₁ : Time) (u : V),
    StaticFaults rho.point ∧ (k : Time) * Δ ≤ T ∧ LateOutage L K Δ i rho T b₀ b₁ u ∧
      (ys = [] → Quiet rho) ∧
      (1 ∈ ys → (∃ i, K.params.latency .available i + 2 ≤ K.params.budget) →
        Noticed K rho b₀ b₁) := by
  have hΔ0 := zero_lt_one.trans hΔ
  obtain ⟨f, s, q, w, C, hq, hfs, hw, scene⟩ := exists_scene (F := F) (L := L) h4 hΔ lead
  have nn : ∀ m : Nat, 0 ≤ (m : Time) * Δ := fun m => mul_nonneg (Int.natCast_nonneg m) hΔ0.le
  let T : Time := (k : Time) * Δ + Δ + (K.params.latency .stable i : Time) * Δ
  have hT : 0 ≤ T + (K.params.lag : Time) * Δ := by
    have := nn k; have := nn (K.params.latency .stable i); have := nn K.params.lag
    dsimp only [T]; linarith
  obtain ⟨n, hn⟩ := exists_slot (L.grid ⟨Fintype.card V, Δ, hΔ0⟩) hT
  let b₀ := (L.grid ⟨Fintype.card V, Δ, hΔ0⟩).slotTime n
  obtain ⟨base, S, hp, -⟩ := scene (fun _ => {f}) monotone_const (fun _ => Finset.Subset.refl _)
    (b₀ + (K.params.budget : Time) * Δ + (K.params.recovery : Time) * Δ)
    (fun v t => if v = q ∧ t = (k : Time) * Δ then [0] else if v = q ∧ t = b₀ then ys else [])
    (by have := nn K.params.budget; have := nn K.params.recovery
        linarith [show T + (K.params.lag : Time) * Δ < b₀ from hn])
    ∅ (fun _ _ _ => []) (fun _ h => absurd h (Set.notMem_empty _))
    (fun _ _ _ _ h => absurd h List.not_mem_nil)
  have hf : base.faultyAt = fun _ => {f} := congrArg EnvPoint.faultyAt hp
  have hs : base.submit = _ := congrArg EnvPoint.submit hp
  obtain ⟨h, h'⟩ := lateOutage_of ha hroom correct send source rfl S hfs hw i (nn k) rfl rfl
    hgs hga hz hn (congrArg EnvPoint.horizon hp) (.inl (by rw [hf]; simp))
    (fun t _ => honest_of_ne S.faulty hq.1 t) hq.2 hs
  refine ⟨_, _, T, b₀, _, q, ⟨fun _ => ?_, ?_, ?_⟩, ?_, h, fun hy => S.quiet (zero_of hs hy),
    h' (by rw [hf]; simp)⟩
  · rw [Run.blackout_point, hp]
  · rw [Run.blackout_point, hp]; exact Finset.singleton_nonempty f
  · rw [Run.blackout_point, hp]
    exact ⟨q, Finset.mem_sdiff.2 ⟨Finset.mem_univ q, by simpa using hq.1⟩⟩
  · have := nn (K.params.latency .stable i)
    dsimp only [T]; linarith

/-- **The same with growing faults**: the node `u` whose read is protected is compromised at `κ`,
and another reader is ready after both that and the recovery point. -/
theorem exists_lateOutage_growth : ∃ (E : Env V) (rho : Model.Run F E) (T b₀ b₁ : Time) (u : V)
    (κ : Time), (k : Time) * Δ ≤ T ∧ LateOutage L K Δ i rho T b₀ b₁ u ∧ T < κ ∧
      u ∈ rho.point.faultyAt κ ∧ (ys = [] → Quiet rho) ∧
      ∃ w t, b₁ + delays rho K.params.recovery ≤ t ∧ κ ≤ t ∧
        t ≤ rho.horizon ∧ rho.point.Ready (delays rho K.params.catchUp) w t := by
  have hΔ0 := zero_lt_one.trans hΔ
  obtain ⟨f, s, q, w, C, hq, hfs, hw, scene⟩ := exists_scene (F := F) (L := L) h4 hΔ lead
  have nn : ∀ m : Nat, 0 ≤ (m : Time) * Δ := fun m => mul_nonneg (Int.natCast_nonneg m) hΔ0.le
  let T : Time := (k : Time) * Δ + Δ + (K.params.latency .stable i : Time) * Δ
  have hT : 0 ≤ T + (K.params.lag : Time) * Δ := by
    have := nn k; have := nn (K.params.latency .stable i); have := nn K.params.lag
    dsimp only [T]; linarith
  obtain ⟨n, hn⟩ := exists_slot (L.grid ⟨Fintype.card V, Δ, hΔ0⟩) hT
  let b₀ := (L.grid ⟨Fintype.card V, Δ, hΔ0⟩).slotTime n
  have hb : T + (K.params.lag : Time) * Δ < b₀ := hn
  have h1 := nn K.params.lag
  have h2 := nn K.params.budget
  have h3 := nn K.params.recovery
  obtain ⟨base, S, hp, -⟩ := scene (fun t => if T < t then {f} else ∅)
    (fun a b hab => by
      dsimp only
      split_ifs with h h'
      · exact Finset.Subset.refl _
      · exact absurd (h.trans_le hab) h'
      · exact Finset.empty_subset _
      · exact Finset.Subset.refl _)
    (fun t => by split_ifs; exacts [Finset.Subset.refl _, Finset.empty_subset _])
    (b₀ + (K.params.budget : Time) * Δ + (K.params.recovery : Time) * Δ)
    (fun v t => if v = f ∧ t = (k : Time) * Δ then [0] else if v = q ∧ t = b₀ then ys else [])
    (by linarith) ∅ (fun _ _ _ => []) (fun _ h => absurd h (Set.notMem_empty _))
    (fun _ _ _ _ h => absurd h List.not_mem_nil)
  have hh : base.horizon = _ := congrArg EnvPoint.horizon hp
  have hs : base.submit = _ := congrArg EnvPoint.submit hp
  have hsrc : ∀ t ≤ T, base.point.HonestAt f t := fun t ht => by
    rw [hp]
    change f ∉ (if T < t then {f} else ∅)
    rw [ite_eq_right (not_lt.2 ht)]
    exact Finset.notMem_empty _
  obtain ⟨h, -⟩ := lateOutage_of ha hroom correct send source rfl S hfs hw i (nn k) rfl rfl hgs
    hga hz hn hh (.inr (hsrc T le_rfl)) hsrc hfs hs
  refine ⟨_, _, T, b₀, _, f, T + 1, ?_, h, lt_add_one T, ?_, fun hy => S.quiet (zero_of hs hy), w,
    base.horizon, hh.ge, ?_, (Run.withEvents_horizon _ _).ge, S.ready hw.2.1 hw.2.2 _ _⟩
  · have := nn (K.params.latency .stable i)
    dsimp only [T]; linarith
  · rw [Run.blackout_point, hp]
    change f ∈ (if T < T + 1 then {f} else ∅)
    rw [ite_eq_left (lt_add_one T)]
    exact Finset.mem_singleton_self f
  · rw [hh]
    have : T + 1 ≤ b₀ := by
      have : T < b₀ := by linarith
      exact this
    linarith

omit correct hz hΔ in
/-- **The outage fields of `Occurs`**, for regimes `Q` that contain the quiet runs in the outage
regime of a fixed validator set, and for a protocol that is live on quiet runs. -/
theorem outagesOccur_of {Q : Regimes F}
    (live : LiveOn L K R V [])
    (out : ∀ {E : Env V} (rho : Model.Run F E) T b₀ b₁, rho.ExecutionValid → ¬ rho.HashCollision →
      Quiet rho → Outage K rho T b₀ b₁ → Q.outage rho T b₀ b₁) : OutagesOccur L K Q V := by
  obtain ⟨i⟩ := K.idx_nonempty
  refine ⟨fun Δ k hΔ => ?_, fun Δ k hΔ => ?_⟩
  · obtain ⟨E, rho, T, b₀, b₁, u, hs, hT, h, q, -⟩ :=
      exists_lateOutage ha hroom h4 live send source lead hgs hga List.not_mem_nil hΔ k i
    exact ⟨E, rho, T, b₀, b₁, u, h.clean, hs, out rho _ _ _ ⟨h.clean.2.1, h.clean.2.2.1⟩
      h.clean.2.2.2 (q rfl) h.outage, hT, h.active, h.late, h.stake⟩
  · obtain ⟨E, rho, T, b₀, b₁, u, κ, hT, h, hκ, huf, q, hw⟩ :=
      exists_lateOutage_growth ha hroom h4 live send source lead hgs hga List.not_mem_nil hΔ k i
    exact ⟨E, rho, T, b₀, b₁, u, κ, h.clean, out rho _ _ _ ⟨h.clean.2.1, h.clean.2.2.1⟩
      h.clean.2.2.2 (q rfl) h.outage, hT, h.active, h.late, h.stake, hκ, huf, hw⟩

end Consensus.Outages
end
