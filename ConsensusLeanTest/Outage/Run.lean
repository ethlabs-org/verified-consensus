module
public import ConsensusLeanTest.Outage.Network
public import ConsensusLean.Lemmas.Model.Truncate
public import ConsensusLean.Proofs.RegimesRealizable.Main
public import ConsensusLean.Spec.Occurs
import ConsensusLean.Lemmas.Model.Adequate
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Problem.Facts.Properties
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # An outage in which messages are late

The outage runs of `Occurs` deliver every message at the next time, so they do not show that the
outage conditions allow a real outage. The runs here do.

**What the theorems say** (`LateOutage`), for Goldilocks and for ePBS, at every message delay above
1 and with the outage as late as wished:

* The outage lasts as long as the protocol allows. Until it is over, no node sees anything that
  another validator signed and sent during it (`silent`). One honest validator sleeps, and everybody
  else is awake throughout (`awake`).
* An honest validator sends a message that another honest validator, awake throughout, does not see
  before the outage ends, not even inside another message (`LateMessage`).
* Before the outage a node reads a transaction as stable (`ReadsSomething`). It was submitted only
  the latency before that read (`fresh`).
* At `k ≥ 5` the outage is noticed (`Noticed`): on the same run without the outage, another node
  reads a new transaction as available that it does not read here. `k` is the lock window of the
  protocol, in slots: `Setup.k` for Goldilocks and `EpbsParams.k` for ePBS.

**What they do not say:**

* Transactions are not held back. Only messages between nodes are late; a transaction submitted
  during the outage still reaches every awake node at once.
* No message is lost for good. The outage conditions rule that out for ordinary messages: once the
  outage is over, the network owes them again.
* Nothing competes with the stable transaction, so the runs do not show that it survives an attack.
  `Noticed` is about a new transaction, submitted when the outage starts, and not about the
  protected read. The stable transaction may also be final by then.
* For `k < 5` nothing is said about a missed transaction. The outage lasts `4k − 5` delays, a new
  transaction may take 11 to become available, and the proof needs the outage to last 12.

**What is true only of this construction**, and not stated by the theorems: the faulty validator
sends nothing, one honest validator leads every slot, and every message sent outside the outage
arrives by the next time.

The construction is shared. It uses three facts of a protocol: its sleepy guarantees hold, a ready
leader releases a message of its own at the start of its slot (`LeadersSend`), and a node reads only
transactions of leaders' messages that it has seen (`ReadsLeaders`). -/

namespace Consensus.Outages

open Model Blocks Shape

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V}

/-- An honest validator sends an ordinary message in the outage, at least one message delay before
the outage ends. Another honest validator has not seen it, alone or inside another message, at any
time before the outage ends. Both are awake throughout. -/
def LateMessage (rho : Model.Run F E) (b₀ b₁ : Time) : Prop :=
  ∃ v w o t, v ≠ w ∧ b₀ ≤ t ∧ t + E.ΔAC ≤ b₁ ∧ rho.log.sent v o t ∧ ¬ rho.log.slow o ∧
    (∀ u ∈ [v, w], rho.point.HonestAt u rho.horizon ∧ rho.point.AwakeOnClosed u 0 rho.horizon) ∧
    ∀ i ≤ rho.events.length, rho.cutTime i < b₁ → o ∉ rho.ViewIdx w i

/-- `u` is ready at `T` and reads a transaction in the stable output. -/
def ReadsSomething (K : Advert) (rho : Model.Run F E) (T : Time) (u : V) : Prop :=
  rho.point.Ready (delays rho K.params.catchUp) u T ∧
    ∃ g, O.output .stable = some g ∧ (reads rho).readAt g u T ≠ []

/-- The two runs have the same validators, faults, selection, transactions and hash function. Only
their schedules may differ: what arrives, and when. -/
def SameData (rho rho' : Model.Run F E) : Prop :=
  rho.point = rho'.point ∧ rho.key = rho'.key ∧ rho.sel = rho'.sel ∧ rho.relay = rho'.relay ∧
    rho.hash = rho'.hash

/-- **The outage is noticed**: on a synchronous sleepy run with the same data, the honest node `w`
reads a transaction as available at a time in the outage; on `rho` it does not. -/
def Noticed (L : Leaders F) (K : Advert) (rho : Model.Run F E) (b₀ b₁ : Time) : Prop :=
  ∃ rho' : Model.Run F E, SameData rho rho' ∧ CleanAt E.ΔAC rho' ∧ Sleepy L K rho' ∧
    ∃ w t y, b₀ ≤ t ∧ t < b₁ ∧ rho.point.Ready (delays rho K.params.catchUp) w t ∧
      ∃ g, O.output .available = some g ∧
        y ∈ (reads rho').readAt g w t ∧ y ∉ (reads rho).readAt g w t

/-! ## What is used of a protocol -/

/-- A leader that is ready at the start of its slot releases an ordinary signed message of its own
then, and at no other time. -/
def LeadersSend (L : Leaders F) (K : Advert) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ {E : Env V} (rho : Model.Run F E), rho.ExecutionValid → ¬ rho.HashCollision →
    ∀ (n : Slot) (k : Fin (Fintype.card V)), 0 < n → rho.sel (L.role (pubOf E) n) = {k} →
      let t := (L.grid (pubOf E)).slotTime n
      0 ≤ t → t ≤ rho.horizon → rho.point.Ready (delays rho K.params.catchUp) (rho.key k) t →
        ∃ o, rho.releases (rho.key k) o t ∧ rho.signerOf o = some (rho.key k) ∧
          ¬ (protoOf F E).slow o ∧ ∀ s, rho.releases (rho.key k) o s → s = t

/-- Every transaction in an honest read comes from a leader's message that the reader has seen, and
some node had it when the leader released that message. -/
def ReadsLeaders (L : Leaders F) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ {E : Env V} (rho : Model.Run F E), rho.ExecutionValid → rho.Causal → ∀ g v i,
    i ≤ rho.events.length → rho.point.HonestAt v (rho.cutTime i) → ∀ x ∈ rho.readIdx g v i,
      ∃ o ∈ rho.ViewIdx v i, ∃ n, ∃ k ∈ rho.sel (L.role (pubOf E) n),
        rho.signerOf o = some (rho.key k) ∧ ∀ t, rho.releases (rho.key k) o t →
          ∃ u s, 0 ≤ s ∧ s ≤ t ∧ x ∈ rho.inbox u s

/-- Sleepy liveness: what is submitted while the run is sleepy is read in time. If no transactions
`ys` are to be submitted beside `0`, it is needed on quiet runs only. -/
def LiveOn (L : Leaders F) (K : Advert) (V : Type) [Fintype V] [DecidableEq V] (ys : List Tx) :
    Prop :=
  ∀ {E : Env V} (rho : Model.Run F E), rho.ExecutionValid → ¬ rho.HashCollision →
    (ys = [] → Quiet rho) → ∀ cap g, cap ≠ .final → O.output cap = some g → ∀ i,
      Sleepy L K rho → LedOn L K rho cap i 0 rho.horizon →
        (reads rho).TxLive (delays rho K.params.catchUp) g 0 (delays rho (K.params.latency cap i))

/-- A protocol that is correct when sleepy is live on all runs. -/
theorem _root_.Consensus.SleepyCorrect.liveOn {L : Leaders F} {K : Advert}
    (h : SleepyCorrect L K) (V : Type) [Fintype V] [DecidableEq V] (ys : List Tx) :
    LiveOn L K V ys := fun rho hv hc _ => ((h V _ rho hv.toStructuralValid).resolve_right
      (not_or.2 ⟨hv.unforged, hc⟩)).sleepyLive

/-- One committee at all times, and for every validator a selection in which it leads all slots. -/
def CanLead (L : Leaders F) (pub : Public) : Prop :=
  ∃ D : Finset (Fin pub.n), ∀ q, ∃ sel, (F pub).SelAdmits sel ∧
    (∀ n, sel (L.role pub n) = {q}) ∧ ∀ t, (L.committee pub t).elim Finset.univ sel = D

omit [Fintype V] [DecidableEq V] in
/-- What is in a mempool arrived in time. -/
theorem mem_mempool {inbox : V → Time → List Tx} {v : V} {t : Time} {x : Tx}
    (h : x ∈ mempool inbox v t) : ∃ s, 0 ≤ s ∧ s ≤ t ∧ x ∈ inbox v s := by
  unfold mempool at h
  split at h
  · cases h
  obtain ⟨s, hs, hx⟩ := List.mem_flatMap.1 h
  obtain ⟨m, hm, rfl⟩ : ∃ m ∈ List.range (t.toNat + 1), s = (m : Time) := by simpa using hs
  refine ⟨m, Int.natCast_nonneg m, ?_, hx⟩
  have := List.mem_range.1 hm
  dsimp only [Time] at *
  omega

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
everybody else is awake, `q` leads every slot, and all committees are `C`. The schedule of `rho` is
not used. -/
structure Scene (L : Leaders F) (rho : Model.Run F E) (f s q : V) (C : Finset V) : Prop where
  horizon : 0 ≤ rho.horizon
  delay : 1 < E.ΔAC
  sel : rho.SelValid
  relay : rho.relay = eagerRelay E rho.faultyAt rho.submit
  hash : Function.Injective rho.hash
  awake : ∀ v t, E.awake v t = !decide (v = s)
  faulty : ∀ t, rho.faultyAt t ⊆ {f}
  lead : ∀ n, rho.sel (L.role (pubOf E) n) = {rho.key.symm q}
  committee : ∀ t, committee L rho t = C
  fit : f ∉ C ∧ s ∉ C ∨ Fintype.card V - 1 ≤ C.card ∧ (C.card < Fintype.card V → s ∉ C)
  leader : q ≠ f ∧ q ≠ s

/-- The beginning of a causal run is causal. -/
private theorem causal_truncate {rho : Model.Run F E} (hv : rho.ExecutionValid) (hc : rho.Causal)
    (b : Time) : (rho.truncate b).Causal := by
  obtain ⟨ys, hs, -⟩ := rho.truncate_split hv.sorted b
  rw [Run.causal_iff] at hc ⊢
  intro i w o t hi
  have hl := (List.getElem?_eq_some_iff.1 hi).1
  rw [Run.truncate_getElem? hs hl] at hi
  obtain ⟨j, v, t', hj, hse, ho⟩ := hc i w o t hi
  exact ⟨j, v, t', hj, (Run.truncate_sendsAt_iff hs (hj.trans hl)).2 hse,
    by rwa [Run.truncate_releasesAt hs (hj.trans hl)]⟩

private theorem cut (base : Model.Run F E) (b₀ b₁ b : Time) :
    ((base.blackout b₀ b₁).truncate b).key = base.key ∧
      ((base.blackout b₀ b₁).truncate b).sel = base.sel ∧
      ((base.blackout b₀ b₁).truncate b).point = { base.point with horizon := b } := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Run.truncate_key]; exact Run.withEvents_key _ _
  · rw [Run.truncate_eq]; exact Run.withEvents_sel _ _
  · rw [Run.truncate_eq, ← Run.blackout_point (rho := base) (b₀ := b₀) (b₁ := b₁)]
    rfl

theorem sameData (base : Model.Run F E) (b₀ b₁ : Time) :
    SameData (base.blackout b₀ b₁) (base.blackout 0 0) := by
  simp only [Run.blackout, Run.injectRun, Run.withEvents_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

namespace Scene
variable {L : Leaders F} {K : Advert} {base : Model.Run F E} {f s q : V} {C : Finset V}
  (S : Scene L base f s q C) {b₀ b₁ : Time}
include S

theorem valid : (base.blackout b₀ b₁).ExecutionValid := Run.blackout_valid S.horizon S.sel

theorem clean : ¬ (base.blackout b₀ b₁).HashCollision := by
  refine Run.not_hashCollision_of_injective (Run.injectiveHash_iff.2 ?_)
  rw [Run.blackout, Run.injectRun, Run.withEvents_eq]
  exact S.hash

theorem cleanAt : CleanAt E.ΔAC (base.blackout b₀ b₁) :=
  ⟨rfl, S.valid.toStructuralValid, S.valid.unforged, S.clean⟩

theorem txs : (base.blackout b₀ b₁).EagerTxDelivery :=
  eagerRelay_txs _ (by rw [Run.blackout, Run.injectRun, Run.withEvents_eq]; exact S.relay)

private theorem committee_eq : Consensus.committee L (base.blackout b₀ b₁) = fun _ => C := by
  funext t
  rw [← S.committee t, Run.blackout, Run.injectRun, Run.withEvents_eq]
  rfl

theorem ready {v : V} (h : v ≠ f) (hs : v ≠ s) (c t : Time) :
    (base.blackout b₀ b₁).point.Ready c v t := by
  rw [Run.blackout_point]
  exact ready_of_ne S.awake S.faulty h hs c t

/-- With no transaction but `0` submitted, the run is quiet. -/
theorem quiet (h : ∀ v t, ∀ x ∈ base.submit v t, x = 0) : Quiet (base.blackout b₀ b₁) := by
  refine ⟨?_, ⟨f, ?_⟩, Run.blackout_causal, ?_⟩ <;>
    simp only [Run.blackout, Run.injectRun, Run.withEvents_eq]
  exacts [h, S.faulty, S.relay]

/-- So is its beginning. -/
theorem quiet_truncate (h : ∀ v t, ∀ x ∈ base.submit v t, x = 0) (b : Time) :
    Quiet ((base.blackout b₀ b₁).truncate b) := by
  have q := S.quiet h (b₀ := b₀) (b₁ := b₁)
  refine ⟨?_, ?_, causal_truncate S.valid Run.blackout_causal b, ?_⟩ <;>
    simp only [Run.truncate_eq]
  exacts [q.submit, q.faulty, q.relay]

private theorem honest {v : V} (h : v ≠ f) (t : Time) :
    (base.blackout b₀ b₁).point.HonestAt v t := by
  rw [Run.blackout_point]
  exact honest_of_ne S.faulty h t

/-- Every leader pattern recurs on the runs of these validators, faults and selection. -/
private theorem led_of {rho : Model.Run F E} (hk : rho.key = base.key) (hs : rho.sel = base.sel)
    {b : Time} (hp : rho.point = { base.point with horizon := b }) (cap : Capability) (i : K.Idx)
    (a z : Time) : LedOn L K rho cap i a z := by
  refine patternRecurrence_of_all fun n j _ => ?_
  unfold HonestReadyIn
  dsimp only
  rw [hk, hp, hs, S.lead]
  refine ⟨Finset.singleton_nonempty _, fun k h => ?_⟩
  rw [Finset.mem_singleton.1 h, Equiv.apply_symm_apply]
  exact ⟨ready_of_ne (p := { base.point with horizon := b }) S.awake S.faulty S.leader.1 S.leader.2
    _ _, honest_of_ne (p := { base.point with horizon := b }) S.faulty S.leader.1 _⟩

variable (ha : K.params.Admissible) (hroom : K.params.Room (Fintype.card V))
include ha hroom

/-- **The run is in the outage regime**, at all outage times. -/
theorem outage {T : Time} (hT : OutageTimes K.params E.ΔAC T b₀ b₁) :
    Outage L K (base.blackout b₀ b₁) T b₀ b₁ := by
  have hc : 0 ≤ max (delays (base.blackout b₀ b₁) K.params.catchUp)
      (delays (base.blackout b₀ b₁) K.params.η - 1) :=
    le_max_of_le_left (mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le)
  have hh : (base.blackout b₀ b₁).horizon = base.point.horizon := Run.withEvents_horizon _ _
  refine ⟨hT, Run.blackout_net S.horizon S.delay S.txs, ?_, fun δ _ _ => ?_⟩
  · rw [Run.blackout_point]
    exact point_eta S.awake S.faulty ha hroom _ _ _ _ _
  · rw [S.committee_eq, Run.blackout_point, hh]
    exact point_committee S.awake S.faulty ha hroom S.fit _ _ _ hc

/-- A synchronous run of these validators, faults and selection is sleepy. -/
private theorem sleepy_of {rho : Model.Run F E} (hk : rho.key = base.key) (hs : rho.sel = base.sel)
    {b : Time} (hp : rho.point = { base.point with horizon := b })
    (hnet : rho.log.PSync rho.point 0) : Sleepy L K rho := by
  have hc : Consensus.committee L rho = fun _ => C := by
    funext t
    rw [← S.committee t]
    unfold Consensus.committee
    rw [hk, hs]
  have hh : rho.horizon = b := congrArg EnvPoint.horizon hp
  refine ⟨hnet, ?_, ?_⟩
  · rw [hp]
    exact point_sleepy (p := { base.point with horizon := b }) S.awake S.faulty ha hroom _ _ _ _
  · rw [hc, hp, hh]
    exact point_committee (p := { base.point with horizon := b }) S.awake S.faulty ha hroom S.fit
      _ _ _ (mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le)

/-- **The run is sleepy until the outage starts.** -/
theorem sleepy_before {b : Time} (hb : b ≤ b₀) (hbh : b ≤ base.horizon) :
    Sleepy L K ((base.blackout b₀ b₁).truncate b) := by
  obtain ⟨hk, hs, hp⟩ := cut base b₀ b₁ b
  have hbh' : b ≤ (base.blackout b₀ b₁).horizon :=
    hbh.trans (Run.withEvents_horizon _ _).ge
  refine S.sleepy_of ha hroom hk hs hp ?_
  have hag := ((base.blackout b₀ b₁).truncate_prefix S.valid b).2.2.1
  have hs := (sysOf_delivers_iff (F := F) (base.blackout b₀ b₁) _ _).2
    (Run.blackout_net (b₀ := b₀) (b₁ := b₁) S.horizon S.delay S.txs).1
  rw [show (base.blackout b₀ b₁).truncate b = (base.blackout b₀ b₁).upTo b from
    Run.truncate_eq _ b] at hag ⊢
  refine (sysOf_delivers_iff (F := F) _ _ _).1 (CommLog.Delivers.prefix
    (hs.reindex (f := fun a => max a 0) (fun a => le_max_left a 0) (fun _ => rfl) hb) hag hbh'
    fun a => ?_)
  have := le_max_left a 0
  have := E.ΔAC_pos
  change a ≤ max a 0 + E.ΔAC - 1
  dsimp only [Time] at *; omega

/-- Without an outage the run is sleepy throughout. -/
theorem sleepy : Sleepy L K (base.blackout 0 0) :=
  S.sleepy_of ha hroom (Run.withEvents_key _ _) (Run.withEvents_sel _ _) Run.blackout_point
    (Run.blackout_psync S.horizon S.delay le_rfl S.txs)

/-- **What is submitted in time is confirmed before the outage.** -/
theorem live {ys : List Tx} (correct : LiveOn L K V ys)
    (hQ : ∀ b, ys = [] → Quiet ((base.blackout b₀ b₁).truncate b)) {cap : Capability}
    (hcap : cap ≠ .final) {g : O.Id}
    (hg : O.output cap = some g) (i : K.Idx) {x : Tx} {t t' : Time}
    (hx : base.point.SubmittedToSome x t) (ht0 : 0 ≤ t)
    (ht : t + E.ΔAC + (K.params.latency cap i : Time) * E.ΔAC ≤ t') (hb : t' ≤ b₀)
    (hh : t' ≤ base.horizon) {v : V}
    (hv : base.point.Ready ((K.params.catchUp : Time) * E.ΔAC) v t') :
    x ∈ (reads (base.blackout b₀ b₁)).readAt g v t' := by
  have ht' : 0 ≤ t' := by
    have := mul_nonneg (Int.natCast_nonneg (K.params.latency cap i)) E.ΔAC_pos.le
    linarith [E.ΔAC_pos]
  obtain ⟨hk, hsel, hp⟩ := cut base b₀ b₁ t'
  have hval : ((base.blackout b₀ b₁).truncate t').ExecutionValid :=
    Run.truncate_valid S.valid ht' (hh.trans (Run.withEvents_horizon _ _).ge)
  obtain ⟨hP, -, -, hc⟩ := (base.blackout b₀ b₁).truncate_prefix S.valid t'
  refine hP.txLive (correct _ hval (fun h => S.clean (hc h)) (hQ t') cap g hcap hg i
    (S.sleepy_before ha hroom hb hh) (S.led_of hk hsel hp cap i _ _))
    x t t' ?_ ?_ le_rfl v (by rw [← Run.blackout_point (b₀ := b₀) (b₁ := b₁)] at hv; exact hv)
  · change (base.blackout b₀ b₁).point.SubmittedToSome x t
    rw [Run.blackout_point]; exact hx
  · rw [max_eq_left ht0]; exact ht

omit ha hroom in
/-- **The leader's message of a slot that starts with the outage is late.** -/
theorem late (send : LeadersSend L K V) {n : Slot} (hn : 0 < n)
    (hb : b₀ = (L.grid (pubOf E)).slotTime n) (hb₁ : b₀ + E.ΔAC ≤ b₁) (hh : b₁ ≤ base.horizon)
    {w : V} (hw : w ≠ q ∧ w ≠ f ∧ w ≠ s) : LateMessage (base.blackout b₀ b₁) b₀ b₁ := by
  let r := base.blackout b₀ b₁
  have hΔ := E.ΔAC_pos
  have hkey : r.key = base.key := Run.withEvents_key _ _
  have hhor : r.horizon = base.horizon := Run.withEvents_horizon _ _
  have hq : r.key (base.key.symm q) = q := by rw [hkey]; exact Equiv.apply_symm_apply _ _
  have h0 : 0 ≤ b₀ := by
    rw [hb]; exact mul_nonneg (Int.natCast_nonneg _) (L.grid (pubOf E)).slotLen_pos.le
  obtain ⟨o, ho, hsig, hslow, honly⟩ := send r S.valid S.clean n (base.key.symm q) hn
    ((congrFun (Run.withEvents_sel _ _) _).trans (S.lead n)) (hb ▸ h0)
    (by rw [hhor, ← hb]; linarith) (by rw [hq]; exact S.ready S.leader.1 S.leader.2 _ _)
  rw [hq, ← hb] at ho
  rw [hq] at hsig honly
  refine ⟨q, w, o, b₀, hw.1.symm, le_rfl, hb₁, ho, hslow, fun u hu => ?_, ?_⟩
  · have h : u ≠ f ∧ u ≠ s := by
      rcases List.mem_cons.1 hu with rfl | hu
      · exact S.leader
      · obtain rfl := List.mem_singleton.1 hu
        exact hw.2
    refine ⟨(S.ready h.1 h.2 0 _).1, fun t _ _ => (S.awake u t).trans (by simp [h.2])⟩
  intro i hi ht hview
  obtain ⟨u, hu, hr⟩ := Run.blackout_view S.valid hi ht hview hsig hw.1.symm
  have := honly u hr
  rw [← hb] at this
  exact absurd hu (this ▸ lt_irrefl _)

/-- Without an outage, what is submitted in time is read. -/
theorem live_sync {ys : List Tx} (correct : LiveOn L K V ys)
    (hQ : ys = [] → Quiet (base.blackout 0 0)) {cap : Capability} (hcap : cap ≠ .final) {g : O.Id}
    (hg : O.output cap = some g) (i : K.Idx) {x : Tx} {t t' : Time}
    (hx : base.point.SubmittedToSome x t) (ht0 : 0 ≤ t)
    (ht : t + E.ΔAC + (K.params.latency cap i : Time) * E.ΔAC ≤ t') (hh : t' ≤ base.horizon)
    {v : V} (hf : v ≠ f) (hs : v ≠ s) : x ∈ (reads (base.blackout 0 0)).readAt g v t' := by
  have hv := S.valid (b₀ := 0) (b₁ := 0)
  refine correct _ hv S.clean hQ cap g hcap hg i (S.sleepy ha hroom)
    (S.led_of (Run.withEvents_key _ _) (Run.withEvents_sel _ _) Run.blackout_point cap i _ _)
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
    rw [S.lead, Finset.mem_singleton] at hk'
    rw [hk', show r.key = base.key from Run.withEvents_key _ _, Equiv.apply_symm_apply]
  rw [hq] at hsig hin
  obtain ⟨u, hu, hr⟩ := Run.blackout_view S.valid hle (hct.trans_lt ht) ho hsig hw.1.symm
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

/-- **An outage with late messages and a transaction at stake**: the ready node `u` reads it. -/
structure LateOutage (L : Leaders F) (K : Advert) (Δ : Time) (rho : Model.Run F E) (T b₀ b₁ : Time)
    (u : V) : Prop where
  clean : CleanAt Δ rho
  outage : Outage L K rho T b₀ b₁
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
  /-- What `u` reads was submitted only the latency before. -/
  fresh : ∃ i g x, O.output .stable = some g ∧ x ∈ (reads rho).readAt g u T ∧
    ∀ v t, x ∈ rho.submit v t → T = t + E.ΔAC + delays rho (K.params.latency .stable i)

variable {L : Leaders F} {K : Advert} {Δ : Time}

private theorem exists_scene (h4 : 4 ≤ Fintype.card V) (hΔ : 1 < Δ)
    (lead : ∀ E : Env V, CanLead L (pubOf E)) :
    ∃ (f s q w : V) (C : Finset V), (q ≠ f ∧ q ≠ s) ∧ f ≠ s ∧
      (w ≠ q ∧ w ≠ f ∧ w ≠ s) ∧ ∀ (faultyAt : Time → Finset V) (hm : Monotone faultyAt),
        (∀ t, faultyAt t ⊆ {f}) → ∀ (H : Time) (submit : V → Time → List Tx), 0 ≤ H →
          ∃ base : Model.Run F (⟨Δ, zero_lt_one.trans hΔ, asleepAlways s⟩ : Env V),
            Scene L base f s q C ∧ base.point =
              ⟨⟨Δ, zero_lt_one.trans hΔ, asleepAlways s⟩, faultyAt, hm, H, submit⟩ := by
  classical
  let key : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  obtain ⟨D, hD⟩ := lead ⟨Δ, zero_lt_one.trans hΔ, allAwake⟩
  obtain ⟨key', hfit⟩ := exists_outage_key key (by omega) D
  have hne : ∀ i j : Fin (Fintype.card V), i ≠ j → key i ≠ key j := fun _ _ h => key.injective.ne h
  refine ⟨key ⟨0, by omega⟩, key ⟨2, by omega⟩, key ⟨1, by omega⟩, key ⟨3, by omega⟩,
    D.map key'.toEmbedding, ⟨hne _ _ (by simp), hne _ _ (by simp)⟩, hne _ _ (by simp),
    ⟨hne _ _ (by simp), hne _ _ (by simp), hne _ _ (by simp)⟩,
    fun faultyAt hm hf H submit hH => ?_⟩
  obtain ⟨sel, hadm, hl, hc⟩ := hD (key'.symm (key ⟨1, by omega⟩))
  let E : Env V := ⟨Δ, zero_lt_one.trans hΔ, asleepAlways (key ⟨2, by omega⟩)⟩
  obtain ⟨hash, hinj⟩ := Countable.exists_injective_nat (protoOf F E).Item
  let base : Model.Run F E := Model.Run.mk (F := F) (E := E) faultyAt hm H [] key' sel submit
    (eagerRelay E faultyAt submit) hash
  refine ⟨base, ⟨hH, hΔ, hadm, rfl, hinj, fun v t => asleepAlways_apply _ v t, hf, hl, fun t => ?_,
    ?_, hne _ _ (by simp), hne _ _ (by simp)⟩, rfl⟩
  · have h := hc t
    unfold committee
    cases hr : L.committee (pubOf E) t with
    | none =>
      have h' : (L.committee (pubOf E) t).elim Finset.univ sel = D := h
      rw [hr] at h'
      rw [← show Finset.univ = D from h']
      exact (Finset.map_univ_equiv key').symm
    | some r =>
      have h' : (L.committee (pubOf E) t).elim Finset.univ sel = D := h
      rw [hr] at h'
      exact congrArg (Finset.map key'.toEmbedding) h'
  · exact hfit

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
    (correct : LiveOn L K V ys)
    (send : LeadersSend L K V) (source : ReadsLeaders L V) (hE : E.ΔAC = Δ)
    {base : Model.Run F E} {f s q w src : V} {C : Finset V}
    (S : Scene L base f s q C) (hfs : f ≠ s) (hw : w ≠ q ∧ w ≠ f ∧ w ≠ s) (i : K.Idx)
    {a T b₀ : Time} {n : Slot} (h0 : 0 ≤ a) (hn : b₀ = (L.grid (pubOf E)).slotTime n)
    (hT : T = a + E.ΔAC + (K.params.latency .stable i : Time) * E.ΔAC)
    {gs ga : O.Id} (hgs : O.output .stable = some gs) (hga : O.output .available = some ga)
    (hz : 0 ∉ ys) (hb : T + (K.params.lag : Time) * E.ΔAC < b₀)
    (hH : base.horizon = b₀ + (K.params.budget : Time) * E.ΔAC +
      (K.params.recovery : Time) * E.ΔAC)
    (hsrc : ∀ t ≤ T, base.point.HonestAt src t) (hs : src ≠ s)
    (hsub : base.submit = fun v t => if v = src ∧ t = a then [0] else
      if v = q ∧ t = b₀ then ys else []) :
    LateOutage L K Δ (base.blackout b₀ (b₀ + (K.params.budget : Time) * E.ΔAC)) T b₀
      (b₀ + (K.params.budget : Time) * E.ΔAC) src ∧
    (1 ∈ ys → (∃ i, K.params.latency .available i + 2 ≤ K.params.budget) →
      Noticed L K (base.blackout b₀ (b₀ + (K.params.budget : Time) * E.ΔAC)) b₀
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
    (by linarith) hr
  refine ⟨⟨S.cleanAt, S.outage ha hroom ⟨hT0, hb.le, by linarith, le_rfl⟩,
    ⟨hT0, by linarith, by change b₀ + E.ΔAC ≤ _; linarith, ⟨src, hr'⟩,
      ⟨s, b₀, le_rfl, by linarith, S.honest hfs.symm _, (S.awake s b₀).trans (by simp)⟩,
      ⟨w, base.horizon, hH.ge, (Run.withEvents_horizon _ _).ge, S.ready hw.2.1 hw.2.2 _ _⟩⟩, rfl,
    S.late send hn0 hn (by linarith) (by linarith) hw,
    fun w i hi ht o ho v hv hne => Run.blackout_view S.valid hi ht ho hv hne, ⟨s, S.awake⟩,
    ⟨hr', gs, hgs, List.ne_nil_of_mem hread⟩, ⟨i, gs, 0, hgs, hread, fun v t h => ?_⟩⟩, ?_⟩
  · have h : 0 ∈ base.submit v t := by
      rwa [show (base.blackout b₀ (b₀ + (K.params.budget : Time) * E.ΔAC)).submit = base.submit from
        congrArg EnvPoint.submit Run.blackout_point] at h
    rw [hsub] at h
    dsimp only at h
    split_ifs at h with h1 h2
    · rw [h1.2]; exact hT
    · exact absurd h hz
    · cases h
  · rintro hy1 ⟨j, hj⟩
    have hj' : (K.params.latency .available j : Time) * E.ΔAC + 2 * E.ΔAC ≤
        (K.params.budget : Time) * E.ΔAC := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hΔ.le
    have h5 := nn (K.params.latency .available j)
    refine ⟨base.blackout 0 0, sameData _ _ _, S.cleanAt, S.sleepy ha hroom, w,
      b₀ + E.ΔAC + (K.params.latency .available j : Time) * E.ΔAC, 1, by linarith, by linarith,
      S.ready hw.2.1 hw.2.2 _ _, ga, hga, ?_, ?_⟩
    · refine S.live_sync ha hroom correct (fun hy => S.quiet (h0' hy)) (by decide) hga j (t := b₀)
        ⟨q, b₀, by linarith, le_rfl, honest_of_ne S.faulty S.leader.1 _, haw q S.leader.2 _, ?_⟩
        (by linarith) le_rfl (by linarith) hw.2.1 hw.2.2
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

private theorem exists_slot (G : TimeGrid) {a : Time} (ha : 0 ≤ a) :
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
  (h4 : 4 ≤ Fintype.card V) {ys : List Tx} (correct : LiveOn L K V ys) (send : LeadersSend L K V)
  (source : ReadsLeaders L V) (lead : ∀ E : Env V, CanLead L (pubOf E)) {gs ga : O.Id}
  (hgs : O.output .stable = some gs) (hga : O.output .available = some ga) (hz : 0 ∉ ys)
  (hΔ : 1 < Δ) (k : Nat)
include ha hroom h4 correct send source lead hgs hga hz hΔ

/-- **The outage regime contains such a run** at every delay above 1 and armed as late as wished,
with one validator faulty throughout. The transactions `ys` are submitted when the outage starts:
without any the run is quiet, and with transaction `1` the outage is noticed. -/
theorem exists_lateOutage : ∃ (E : Env V) (rho : Model.Run F E) (T b₀ b₁ : Time) (u : V),
    StaticFaults rho.point ∧ (k : Time) * Δ ≤ T ∧ LateOutage L K Δ rho T b₀ b₁ u ∧
      (ys = [] → Quiet rho) ∧
      (1 ∈ ys → (∃ i, K.params.latency .available i + 2 ≤ K.params.budget) →
        Noticed L K rho b₀ b₁) := by
  have hΔ0 := zero_lt_one.trans hΔ
  obtain ⟨i⟩ := K.idx_nonempty
  obtain ⟨f, s, q, w, C, hq, hfs, hw, scene⟩ := exists_scene (F := F) (L := L) h4 hΔ lead
  have nn : ∀ m : Nat, 0 ≤ (m : Time) * Δ := fun m => mul_nonneg (Int.natCast_nonneg m) hΔ0.le
  let T : Time := (k : Time) * Δ + Δ + (K.params.latency .stable i : Time) * Δ
  have hT : 0 ≤ T + (K.params.lag : Time) * Δ := by
    have := nn k; have := nn (K.params.latency .stable i); have := nn K.params.lag
    dsimp only [T]; linarith
  obtain ⟨n, hn⟩ := exists_slot (L.grid ⟨Fintype.card V, Δ, hΔ0⟩) hT
  let b₀ := (L.grid ⟨Fintype.card V, Δ, hΔ0⟩).slotTime n
  obtain ⟨base, S, hp⟩ := scene (fun _ => {f}) monotone_const (fun _ => Finset.Subset.refl _)
    (b₀ + (K.params.budget : Time) * Δ + (K.params.recovery : Time) * Δ)
    (fun v t => if v = q ∧ t = (k : Time) * Δ then [0] else if v = q ∧ t = b₀ then ys else [])
    (by have := nn K.params.budget; have := nn K.params.recovery
        linarith [show T + (K.params.lag : Time) * Δ < b₀ from hn])
  have hf : base.faultyAt = fun _ => {f} := congrArg EnvPoint.faultyAt hp
  have hs : base.submit = _ := congrArg EnvPoint.submit hp
  obtain ⟨h, h'⟩ := lateOutage_of ha hroom correct send source rfl S hfs hw i (nn k) rfl rfl
    hgs hga hz hn (congrArg EnvPoint.horizon hp) (fun t _ => honest_of_ne S.faulty hq.1 t) hq.2 hs
  refine ⟨_, _, T, b₀, _, q, ⟨fun _ => ?_, ?_, ?_⟩, ?_, h, fun hy => S.quiet (zero_of hs hy), h'⟩
  · rw [Run.blackout_point, hp]
  · rw [Run.blackout_point, hp]; exact Finset.singleton_nonempty f
  · rw [Run.blackout_point, hp]
    exact ⟨q, Finset.mem_sdiff.2 ⟨Finset.mem_univ q, by simpa using hq.1⟩⟩
  · have := nn (K.params.latency .stable i)
    dsimp only [T]; linarith

/-- **The same with growing faults**: the node `u` whose read is protected is compromised at `κ`,
and another reader is ready after both that and the recovery point. -/
theorem exists_lateOutage_growth : ∃ (E : Env V) (rho : Model.Run F E) (T b₀ b₁ : Time) (u : V)
    (κ : Time), (k : Time) * Δ ≤ T ∧ LateOutage L K Δ rho T b₀ b₁ u ∧ T < κ ∧
      u ∈ rho.point.faultyAt κ ∧ (ys = [] → Quiet rho) ∧
      ∃ w t, b₁ + delays rho K.params.recovery ≤ t ∧ κ ≤ t ∧
        t ≤ rho.horizon ∧ rho.point.Ready (delays rho K.params.catchUp) w t := by
  have hΔ0 := zero_lt_one.trans hΔ
  obtain ⟨i⟩ := K.idx_nonempty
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
  obtain ⟨base, S, hp⟩ := scene (fun t => if T < t then {f} else ∅)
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
    (by linarith)
  have hh : base.horizon = _ := congrArg EnvPoint.horizon hp
  have hs : base.submit = _ := congrArg EnvPoint.submit hp
  have hsrc : ∀ t ≤ T, base.point.HonestAt f t := fun t ht => by
    rw [hp]
    change f ∉ (if T < t then {f} else ∅)
    rw [ite_eq_right (not_lt.2 ht)]
    exact Finset.notMem_empty _
  obtain ⟨h, -⟩ := lateOutage_of ha hroom correct send source rfl S hfs hw i (nn k) rfl rfl hgs
    hga hz hn hh hsrc hfs hs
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

end Consensus.Outages
end
