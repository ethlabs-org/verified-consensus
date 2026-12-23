module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Regular

/-! # The reader's regular update confirms above every node that the slot's honest votes extend

Under Sleepy, the slot's committee members ready at `t_m + Δ` and honest through the update
outnumber those compromised by then (`committee_bound`, the committee clause of `Sleepy` with
`θ = ½`). `ReadyUpdate` is the update of slot `m` by a reader ready shortly after. Its restarts are
at or before `t_m`, so what an honest node sends or accepts by `t_m + Δ` reaches it before the
cutoff `t_m + 2Δ` (`message_in_time`, `block_in_time`). So each ready member's HEAD counts, every
other participant is compromised, and the honest participants outnumber the rest
(`confirms_above`). Stock counterpart: `update_confirms_extended_from`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {st : Start}

open Classical in
/-- **The committee clause of Sleepy at the HEAD duty of slot `m`.** The members ready then
and honest through the update outnumber the members compromised by the update. -/
theorem committee_bound (hrun : SleepyFrom r st) (y : V) (m : Nat) (hσ : st.slot ≤ m)
    (hd : updateTime r m ≤ r.2.horizon) :
    let K := (r.2.sel (.c1 m)).map r.2.key.toEmbedding
    (K.filter fun v => v ∈ r.2.point.faultyAt (updateTime r m)).card <
      (K.filter fun v => r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) v
        (4 * r.1.ΔAC * m + r.1.ΔAC) ∧ r.2.point.HonestAt v (updateTime r m)).card := by
  classical
  intro K
  have hΔ := r.1.ΔAC_pos
  let t : Time := 4 * r.1.ΔAC * m + r.1.ΔAC
  have ht0 : 4 * r.1.ΔAC * st.slot ≤ t := (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hσ) (by linarith)).trans (le_add_of_nonneg_right hΔ.le)
  have hth : t ≤ r.2.horizon := by unfold updateTime at hd; linarith
  have hmod : t % (4 * r.1.ΔAC) = r.1.ΔAC := by
    change (4 * r.1.ΔAC * m + r.1.ΔAC) % (4 * r.1.ΔAC) = r.1.ΔAC
    rw [Int.add_comm, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt hΔ.le (by linarith)
  have hslot : (t / (4 * r.1.ΔAC)).toNat = m := by
    change ((4 * r.1.ΔAC * m + r.1.ΔAC) / (4 * r.1.ΔAC)).toNat = m
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ (by positivity : (4 * r.1.ΔAC) ≠ 0),
      Int.ediv_eq_zero_of_lt hΔ.le (by linarith), zero_add]
    simp
  have hrole : (Model.protoOf (epbsFamily ep) r.1).participationRole t = some (.c1 m) := by
    change some (Role.c1 (t / (4 * r.1.ΔAC)).toNat) = _
    rw [hslot]
    rfl
  have hK : (epbsProgress ep V).selected ((epbsSystem ep V).pt r).env ((epbsProgress ep V).ext r) t
      = K := by
    dsimp only [epbsProgress, Model.sysExternal]
    rw [show (Model.protoOf (epbsFamily ep) ((epbsSystem ep V).pt r).env).participationRole t =
      some (.c1 m) from hrole]
  have hne : K.Nonempty := by
    have hcard := hrun.clean.1.selValid (Role.c1 m)
    change (r.2.sel (.c1 m)).card = min ep.headSeats (Fintype.card V) at hcard
    rw [Finset.map_nonempty, ← Finset.card_pos, hcard]
    exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩)
  have hc := hrun.committee t ht0 hth (hK.symm ▸ hne)
  simp only [le_refl, ↓reduceIte] at hc
  rw [hK] at hc
  have hla : ((epbsSystem ep V).pt r).lookAhead ((epbsSystem ep V).committeeAheadDur
      (epbsContract ep) r) t = updateTime r m := by
    change min (t + ((5 : Nat) : Time) * r.1.ΔAC) r.2.horizon = _
    rw [min_eq_left]
    · unfold updateTime; push_cast; linarith
    · unfold updateTime at hd; push_cast; linarith
  rw [hla] at hc
  have hR : (((epbsSystem ep V).pt r).retain (updateTime r m)).readyAt
      ((epbsSystem ep V).cDur (epbsContract ep) r) t ∩ K =
      K.filter fun v => r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) v t ∧
        r.2.point.HonestAt v (updateTime r m) := by
    ext v
    have hmem : ∀ (q : EnvPoint V) c t, v ∈ q.readyAt c t ↔ q.Ready c v t := by
      intro q c t
      unfold EnvPoint.readyAt
      simp
    rw [Finset.mem_inter, hmem, Finset.mem_filter]
    simp only [EnvPoint.Ready, EnvPoint.HonestAt, EnvPoint.retain]
    constructor
    · rintro ⟨⟨hh, haw⟩, hk⟩
      refine ⟨hk, ⟨fun hf => hh (r.2.faultyAt_mono ?_ hf), haw⟩, hh⟩
      unfold updateTime; linarith
    · rintro ⟨hk, ⟨-, haw⟩, hh⟩
      exact ⟨⟨hh, haw⟩, hk⟩
  have hF : (((epbsSystem ep V).pt r).retain (updateTime r m)).faultyAt t ∩ K =
      K.filter fun v => v ∈ r.2.point.faultyAt (updateTime r m) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, EnvPoint.retain]
    exact and_comm
  rw [hR, hF] at hc
  have hθ : (epbsContract ep).params.θ = 1 / 2 := rfl
  rw [hθ] at hc
  push_cast at hc
  have : ((K.filter fun v => v ∈ r.2.point.faultyAt (updateTime r m)).card : ℚ) <
      (K.filter fun v => r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) v t ∧
        r.2.point.HonestAt v (updateTime r m)).card := by linarith
  exact_mod_cast this

/-- `a` is the exact HEAD an honest node emitted in a logged AC call. -/
def HonestLogHead (r : (epbsSystem ep V).Run) (a : HeadVote (Fintype.card V)) : Prop :=
  ∃ (w : V) (j q : Nat) (e : LogEntry (Family.params (Reads.atCut r w j)))
    (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w j)))),
    r.2.point.HonestAt w (evtTime r j) ∧ (eventLog r w j)[q]? = some e ∧ e.cut = .ac ℓ ∧
      ∃ em ∈ ℓ.emits, em.msg = .head a

theorem honestLogHead_iff {a : HeadVote (Fintype.card V)} : HonestLogHead r a ↔
    ∃ (w : V) (j q : Nat) (e : LogEntry (Family.params (Reads.atCut r w j)))
      (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w j)))),
      r.2.point.HonestAt w (evtTime r j) ∧ (eventLog r w j)[q]? = some e ∧ e.cut = .ac ℓ ∧
        ∃ em ∈ ℓ.emits, em.msg = .head a := Iff.rfl

/-- **A HEAD emitted by an honest tally is an honest log emission.** -/
theorem honestLogHead_of_emitted (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (h : EmittedAt r a j) : HonestLogHead r a := by
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp h
  obtain ⟨⟨e, he, ℓ, hℓ, em, hem, hm⟩, -⟩ := Family.mem_talliesAt hv hq hqa
  obtain ⟨e0, hev, het⟩ := cast_event r hv hq hqa
  obtain ⟨qi, hqi⟩ := List.mem_iff_getElem?.mp he
  refine honestLogHead_iff.mpr ⟨r.2.key a.signer, j, qi, e, ℓ, ?_, hqi, hℓ, em, hem, hm⟩
  rw [evtTime_of_getElem hev, het]
  exact hhon

/-- A vote resolved before a finite cut has its target rooted in the frame. -/
theorem rooted_of_support {n : Nat} {A : State n} {Φ : Frame n} {s : Nat} {c : Time}
    {a : HeadVote n} (ha : a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of c)).support) :
    ∃ B ∈ Φ.tree, B.root = a.target.root := by
  classical
  unfold State.headView Pool.read at ha
  have h := (Finset.mem_filter.mp ha).2
  unfold State.headStamp at h
  split at h
  · rename_i hB
    obtain ⟨B, hB, hr, -⟩ := hB
    exact ⟨B, hB, hr⟩
  · exact absurd h (not_lt.mpr le_top)

/-- **A store block of a node above its finalized root in the run is in its frame.** -/
theorem target_frame (hclean : CleanRun r) {y : V} {k : Nat} (hcut : HonestCut r y k)
    {x : Node} {T : Beacon (Fintype.card V)} (hTk : T ∈ (Reads.atCut r y k).node.fg.tree)
    (hTr : T.root = x.root)
    (hFx : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ x) :
    T ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree := by
  have hz : ∃ Z ∈ (storeFrame r y k).tree, Z.root = x.root := by
    refine ⟨eraseBlock T, ?_, hTr⟩
    rw [storeFrame_tree]
    exact ⟨T, hTk, rfl⟩
  obtain ⟨hext, -⟩ := extends_store_of_run hclean hcut hz hFx
  obtain ⟨-, -, hFm, -, -⟩ := Family.frame_wellFormed_atCut r y k
  obtain ⟨-, Z, hZ, hZr⟩ := extends_frame_of_store hclean hcut ⟨_, hFm, rfl⟩ hext
  obtain ⟨Q, ⟨hQ, hFQ⟩, rfl⟩ := hZ
  obtain ⟨hr, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1
  have hQT : Q = T := hinj hQ hTk (show Q.root = T.root from hZr.trans hTr.symm)
  subst hQT
  exact ⟨hTk, hFQ⟩

/-- **An honest HEAD's target block is of its slot or earlier, and PENDING in its own slot**:
the walk keeps a block of the current slot PENDING (`chooseStatus`), and an honest frame holds
no block of a later slot. -/
theorem emitted_target_slot (r : (epbsSystem ep V).Run) (hclean : CleanRun r)
    {a : HeadVote (Fintype.card V)}
    {j : Nat} (hE : EmittedAt r a j) {T : Beacon (Fintype.card V)} (hTH : T ∈ HonestBlocks r)
    (hTr : T.root = a.target.root) :
    T.slot ≤ a.slot ∧ (T.slot = a.slot → a.target.status = .pending) := by
  have hv := hclean.1
  obtain ⟨T', hT', hT'r, hsl⟩ := emitted_target_slot_le hv hE
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  obtain ⟨-, hjt, -, -⟩ := head_cast_sends hv hq hqa
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  have hxj : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := hjt ▸ hhon
  have hxcut : HonestCut r (r.2.key a.signer) (j + 1) := ⟨hjl, hxj⟩
  obtain rfl : T' = T := honestBlocks_root_inj hclean (honestBlocks_of_cut hv hxcut hT') hTH
    (hT'r.trans hTr.symm)
  exact ⟨hsl, emitted_target_pending hv hE hT' hT'r⟩

/-- **Some committee member that is ready at the HEAD duty of slot `m` and honest through the
update casts a HEAD** (`committee_bound`). -/
theorem honest_vote_exists (hrun : SleepyFrom r st) (y : V) {m : Nat} (hσ : st.slot ≤ m)
    (hd : updateTime r m ≤ r.2.horizon) : ∃ a j, EmittedAt r a j ∧ a.slot = m ∧
      r.2.point.HonestAt (r.2.key a.signer) (updateTime r m) := by
  classical
  obtain ⟨v, hv'⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt (committee_bound hrun y m hσ hd))
  obtain ⟨hK, hrd, hhd⟩ := Finset.mem_filter.mp hv'
  obtain ⟨v, hs, rfl⟩ := Finset.mem_map.mp hK
  obtain ⟨a, j, hE, rfl, ham⟩ := ready_seat_casts r hrun.clean.1 hs hrd
    (le_trans (by unfold updateTime; linarith [r.1.ΔAC_pos]) hd)
  exact ⟨a, j, hE, ham, hhd⟩

/-- The confirmation of slot `m` by `y` at event `k`, by a reader ready at `u`, in a run that is
sleepy from `st` on, a start at or before `m`. -/
structure ReadyUpdate (r : (epbsSystem ep V).Run) (st : Start) (y : V) (k m : Nat) (u : Time) :
    Prop where
  run : SleepyFrom r st
  service : ACService r st.gst r.2.horizon
  start_le : st.slot ≤ m
  tick : r.2.events[k]? = some (.tick y (updateTime r m))
  ready : ReadyRead ep r y u
  le : updateTime r m ≤ u
  upper : u ≤ updateTime r m + 4 * r.1.ΔAC
  joined : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
    (updateTime r m)

/-- The cutoff `t_m + 2Δ` of a confirmation of slot `m`. -/
abbrev cutoff (r : (epbsSystem ep V).Run) (m : Nat) : Time := 4 * r.1.ΔAC * m + 2 * r.1.ΔAC

namespace ReadyUpdate

variable {y : V} {k m : Nat} {u : Time} (U : ReadyUpdate r st y k m u)
include U

theorem time_eq : evtTime r k = updateTime r m := by
  simp only [evtTime, Model.Run.cutTime, U.tick]; rfl

theorem cutoff_le : cutoff r m ≤ evtTime r k := by
  rw [U.time_eq]; unfold updateTime; linarith [r.1.ΔAC_pos]

theorem honest : r.2.point.HonestAt y (evtTime r k) := by
  rw [U.time_eq]; exact fun hf => U.ready.2.2.1 (r.2.faultyAt_mono U.le hf)

theorem lt_length : k < r.2.events.length := (List.getElem?_eq_some_iff.mp U.tick).1

theorem cut_le : r.2.cutTime k ≤ updateTime r m := by
  rw [← U.time_eq]
  exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r U.run.clean.1).cutTime_mono k
    (k + 1) (Nat.le_succ k) U.lt_length

theorem cut : HonestCut r y k :=
  ⟨U.lt_length.le, fun hf => U.honest (r.2.faultyAt_mono (U.time_eq ▸ U.cut_le) hf)⟩

theorem le_horizon : evtTime r k ≤ r.2.horizon :=
  U.time_eq.le.trans (U.le.trans U.ready.2.1)

/-- The reader's restarts are before its awake window, hence at or before `t_m`: what is sent by
`t_m + Δ` is due by the cutoff. -/
theorem deadline_le {τ : Time} (hτ : τ ≤ 4 * r.1.ΔAC * m + r.1.ΔAC) {i : Nat} (hi : i ≤ k) :
    deadline r y i τ r.1.ΔAC ≤ cutoff r m := by
  have hΔ := r.1.ΔAC_pos
  have h := Family.deadline_le (y := y) (k := i) (S := 4 * r.1.ΔAC * m) (τ := τ) (δ := r.1.ΔAC)
    fun i' hi' hR => (ready_restart_le U.run.clean.1 U.ready hR
      ((evtTime_mono U.run.clean.1 (hi'.trans hi) U.lt_length).trans
        (U.time_eq.le.trans U.le))).trans
      (max_le (by positivity) (by have := U.upper; unfold updateTime at this; linarith))
  have := max_le hτ (show 4 * r.1.ΔAC * m ≤ 4 * r.1.ΔAC * m + r.1.ΔAC by linarith)
  unfold cutoff; linarith

/-- **A message sent by `t_m + Δ` that the confirmation reads is held with a stamp before the
cutoff**: a ballot of the slot, or an envelope for a block of the frame. -/
theorem message_in_time {x : V} {i : Nat} {M : Message (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i M)
    (hi : evtTime r i ≤ 4 * r.1.ΔAC * m + r.1.ΔAC)
    (hM : (∃ a, M = .head a ∧ a.slot = m) ∨ ∃ P, M = .envelope P ∧
      ∃ B ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, P.Binds B id) :
    RetainedBefore (Reads.atCut r y k).node.ac M (cutoff r m) := by
  obtain ⟨e, he, h1, h2, h3, h4⟩ := tick_consumes r U.run.clean.1 U.tick U.joined
  have hc : Consumes e (evtTime r k) M := by
    rcases hM with ⟨a, rfl, ha⟩ | ⟨P, rfl, hP⟩
    exacts [h3 a ha, h4 P hP]
  obtain ⟨ℓ, hℓ, -⟩ := id hc
  have hi := max_le hi (U.run.gst_le_deadline U.start_le)
  have hdk := U.deadline_le hi le_rfl
  obtain ⟨_, he', k', p, _, hearl, -, -, -, hKeep⟩ := U.service.message x i M hx hs
    y k 0 e ℓ U.honest he hℓ
    (hdk.trans (U.cutoff_le.trans U.le_horizon)) (hdk.trans U.cutoff_le)
  obtain rfl := Option.some.inj (he.symm.trans he')
  have hd := U.deadline_le hi (show k' ≤ k by rcases hearl with h | ⟨h, -⟩ <;> omega)
  have hg := hKeep hc
  rcases hM with ⟨a, rfl, -⟩ | ⟨P, rfl, -⟩
  · change Pool.counts (e.acPre.heads.filter fun b => decide (b.2 < _)) a at hg
    rw [h1] at hg
    have mono : ∀ b ∈ ((Reads.atCut r y k).node.ac.heads.filter fun b => decide
        (b.2 < deadline r y k' (max (evtTime r i) st.gst) r.1.ΔAC)).map Prod.fst,
        b ∈ ((Reads.atCut r y k).node.ac.heads.filter fun b => decide (b.2 < cutoff r m)).map
          Prod.fst := by
      intro b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      obtain ⟨hp, hlt⟩ := List.mem_filter.mp hp
      exact List.mem_map_of_mem (List.mem_filter.mpr
        ⟨hp, decide_eq_true ((of_decide_eq_true hlt).trans_le hd)⟩)
    exact hg.imp (mono a) fun ⟨b, hb, c, hc, h⟩ => ⟨b, mono b hb, c, mono c hc, h⟩
  · obtain ⟨t, ht, hP⟩ := hg
    exact ⟨t, ht.trans_le hd, h2 ▸ hP⟩

/-- **The block of a node above the reader's finalized block, held by an honest node by `t_m + Δ`,
is in the reader's frame with a stamp before the cutoff.** -/
theorem block_in_time {x : V} {j : Nat} {T : Beacon (Fintype.card V)} {z : Node}
    (hx : r.2.point.HonestAt x (evtTime r j)) (hj : j < r.2.events.length)
    (ht : evtTime r j ≤ 4 * r.1.ΔAC * m + r.1.ΔAC) (hT : T ∈ (Reads.atCut r x (j + 1)).node.fg.tree)
    (hz : T.root = z.root) (hF : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ z) :
    T ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)).tree ∧
      ∃ t < cutoff r m, (T, t) ∈ (eraseState (Reads.atCut r y k).node.ac).blocks := by
  classical
  have hv := U.run.clean.1
  have hΔ := r.1.ΔAC_pos
  have hTH : T ∈ HonestBlocks r := honestBlocks_of_cut hv ⟨hj, hx⟩ hT
  -- it is in the reader's store, with a stamp
  have key : T ∈ (Reads.atCut r y k).node.fg.tree ∧ ∃ t < cutoff r m,
      (eraseBlock T, t) ∈ (Reads.atCut r y k).node.ac.blocks := by
    rcases Family.tree_first x hT with h0 | ⟨i, hi, hn, h1⟩
    · have h0' : T ∈ (Reads.atCut r y 0).node.fg.tree := h0
      obtain ⟨t, ht⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).1 T h0'
      obtain rfl : t = 0 := by
        change (eraseBlock T, t) ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
          (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at ht
        exact (Prod.mk.inj (List.mem_singleton.mp ht)).2
      exact ⟨store_tree_mono_le (Nat.zero_le k) U.lt_length.le h0', 0, by unfold cutoff; positivity,
        Family.blocks_persist hv y (Nat.zero_le k) ht⟩
    obtain ⟨hacc, -⟩ := Family.new_block hv x hn h1
    have hij : evtTime r i ≤ evtTime r j := evtTime_mono hv (by omega) hj
    have hAnc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F T := by
      obtain ⟨hr, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)
      obtain ⟨C, -, hext⟩ := hF
      obtain ⟨T', hT', hT'r, hanc⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, C, ∅⟩)
        (honestBlocks_root_inj U.run.clean)
        (honestBlocks_of_cut hv U.cut (Goldilocks.Store.cache_invariants _ _ _ _ hr).1) hext
      exact honestBlocks_root_inj U.run.clean hT' hTH (hT'r.trans hz.symm) ▸ hanc
    obtain ⟨e, he, -⟩ := tick_consumes r hv U.tick U.joined
    have hi := max_le (hij.trans ht) (U.run.gst_le_deadline U.start_le)
    have hdk := U.deadline_le hi le_rfl
    obtain ⟨k', p, e', hearl, he', hc', hlt⟩ := U.service.relay x i T
      (fun hf => hx (r.2.faultyAt_mono hij hf)) hacc y k 0 U.honest
      (List.getElem?_eq_some_iff.mp he).1 (hdk.trans (U.cutoff_le.trans U.le_horizon))
      (hdk.trans U.cutoff_le) hAnc
    have hk'k : k' < k := by rcases hearl with h | ⟨-, h⟩ <;> omega
    have hA : AcceptAt r y k' T :=
      ⟨by have := U.lt_length; omega, e', List.mem_of_getElem? he', hc'⟩
    obtain ⟨t, ht, htle⟩ := Family.stored_block_entry hv y hA.1 hk'k (Family.accept_tree hv hA)
    exact ⟨store_tree_mono_le hk'k U.lt_length.le (Family.accept_tree hv hA), t,
      htle.trans_lt (hlt.trans_le (U.deadline_le hi hk'k.le)), ht⟩
  obtain ⟨hTk, t, ht, hb⟩ := key
  have hTe : eraseBlock T = T := (store_honest_erased hv U.cut hTk).2
  refine ⟨hTe ▸ ⟨T, target_frame U.run.clean U.cut hTk hz hF, rfl⟩, t, ht, ?_⟩
  have := List.mem_map_of_mem (f := Prod.map eraseBlock id) hb
  change (eraseBlock (eraseBlock T), t) ∈ _ at this
  rwa [hTe, hTe] at this

/-! ### The reading -/

/-- The frame that the confirmation reads. -/
noncomputable abbrev frame (_ : ReadyUpdate r st y k m u) :=
  eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)

/-- The votes that the confirmation of slot `m` reads. -/
noncomputable abbrev votes : Declaration (Fintype.card V) Node :=
  AC.regularView (eraseState (Reads.atCut r y k).node.ac) U.frame m

/-- An early vote's target is rooted in the frame. -/
theorem rooted {a : HeadVote (Fintype.card V)} (ha : a ∈ U.votes.support) :
    ∃ B ∈ U.frame.tree, B.root = a.target.root := by
  rw [votes, AC.regularView_eq] at ha; exact rooted_of_support ha

/-- **Every honest vote above the reader's finalized block arrives in time.** The caster held the
target block and, for a FULL target, an envelope that binds it. -/
theorem vote_arrives {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j)
    (ham : a.slot = m) (hhd : r.2.point.HonestAt (r.2.key a.signer) (updateTime r m))
    (hF : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ a.target) :
    a ∈ U.votes.support := by
  classical
  have hv := U.run.clean.1
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  obtain ⟨hsend, hjt, -, hhi⟩ := head_cast_sends hv hq hqa
  rw [ham] at hhi
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  have hx : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := hjt ▸ hhon
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
  have hTH := honestBlocks_of_cut hv ⟨hjl, hx⟩ hT
  obtain ⟨hTΦ, t, ht, hTb⟩ := U.block_in_time hx hjl hhi hT hTr hF
  obtain ⟨hsl, hpend⟩ := emitted_target_slot r U.run.clean hE hTH hTr
  -- the ballot: a second ballot of the same honest signer and slot would be the same emission
  have own : ∀ b ∈ ((Reads.atCut r y k).node.ac.heads.filter fun b => decide
      (b.2 < cutoff r m)).map Prod.fst, b.signer = a.signer → b.slot = a.slot → b = a := by
    intro b hb hs hsl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    obtain ⟨j', -, hj'⟩ := pool_ballot_emitted hv U.lt_length.le (List.mem_filter.mp hp).1
      fun hf => hhd (hs ▸ r.2.faultyAt_mono U.cut_le hf)
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) _ _ j' j hj' hE hs hsl
  obtain ⟨tb, htb, hab⟩ : ∃ t < cutoff r m, (a, t) ∈ (Reads.atCut r y k).node.ac.heads := by
    have hheld : a ∈ ((Reads.atCut r y k).node.ac.heads.filter fun b => decide
        (b.2 < cutoff r m)).map Prod.fst := by
      rcases U.message_in_time hx hsend hhi (Or.inl ⟨a, rfl, ham⟩) with
        h | ⟨b, hb, -, -, -, h, -, h', -⟩
      · exact h
      · exact own b hb h' h ▸ hb
    obtain ⟨⟨_, t⟩, hp, rfl⟩ := List.mem_map.mp hheld
    exact ⟨t, of_decide_eq_true (List.mem_filter.mp hp).2, (List.mem_filter.mp hp).1⟩
  rw [votes, AC.regularView_eq]
  refine honest_votes_in_early_view (A := eraseState (Reads.atCut r y k).node.ac) ham
    ⟨tb, htb, hab⟩ ⟨T, hTΦ, hTr, hsl, hpend⟩ ⟨T, t, hTb, hTr, ht⟩ fun hfull => ?_
  -- the envelope that the caster held
  obtain ⟨-, -, hfr, -⟩ := Family.mem_talliesAt hv hq hqa
  obtain ⟨B', hB', hB'r, P, hP, hPb⟩ :=
    AC.fullReady_iff.mp hfr (cast_frame_F_mem r hv hq hqa) hfull
  obtain ⟨D, hD, rfl⟩ := (tally_frame_retained r.2 hv _ j hjl q hq).2 hB'
  have hDT : eraseBlock D = T := honestBlocks_root_inj U.run.clean
    (store_honest_erased hv ⟨hjl, hx⟩ hD).1 hTH (hB'r.trans hTr.symm)
  obtain ⟨i, hi, hs⟩ := Family.envelope_admitted hv _ hP
  have hij : evtTime r i ≤ evtTime r j := evtTime_mono hv (by omega) hjl
  obtain ⟨X, hX, hXT⟩ := hTΦ
  obtain ⟨p, hp, hPt⟩ := U.message_in_time (fun hf => hx (r.2.faultyAt_mono hij hf)) hs
    (hij.trans hhi) (Or.inr ⟨P, rfl, X, hX, by
      change P.Binds (eraseBlock X) id; exact hXT.trans hDT.symm ▸ hPb⟩)
  exact ⟨P, p, T, t, hPt, hp, hTb, hTr, hDT ▸ hPb⟩

/-- **The confirmation is at or above every candidate that all honest votes of the slot extend**,
when these votes are above the reader's finalized block. -/
theorem confirms_above (hF : ∀ a j, EmittedAt r a j → a.slot = m →
      RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ a.target) {b : Node}
    (hb : Confirmation.Candidate U.frame m b)
    (hext : ∀ a j, EmittedAt r a j → a.slot = m → a ∈ U.votes.support →
      Extends U.frame b a.target) :
    ∃ c, Confirmation.getConfirmation U.frame m U.votes = some c ∧ Extends U.frame b c := by
  classical
  have hv := U.run.clean.1
  obtain ⟨hT, hR, -, -, -⟩ := Family.frame_wellFormed_atCut r y k
  have pool : ∀ a ∈ U.votes.held, a.slot = m ∧ ∃ t, (a, t) ∈ (Reads.atCut r y k).node.ac.heads :=
    fun a ha => AC.pool_of_held (A := eraseState (Reads.atCut r y k).node.ac) (Φ := U.frame) ha
  let hon := fun v => r.2.point.HonestAt (r.2.key v) (updateTime r m)
  -- an honest vote arrives, is the only held vote of its signer, and extends `b`
  have vote : ∀ a j, EmittedAt r a j → a.slot = m → hon a.signer → a ∈ U.votes.support ∧
      Extends U.frame b a.target ∧ ∀ a' ∈ U.votes.held, a'.signer = a.signer → a' = a := by
    intro a j hE ham hh
    have he := U.vote_arrives hE ham hh (hF a j hE ham)
    refine ⟨he, hext a j hE ham he, fun a' ha' hs => ?_⟩
    obtain ⟨hs', t, hp⟩ := pool a' ha'
    obtain ⟨j', -, hE'⟩ := pool_ballot_emitted hv U.lt_length.le hp
      fun hf => hh (hs ▸ r.2.faultyAt_mono U.cut_le hf)
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a' a j' j hE' hE hs
      (hs'.trans ham.symm)
  let H := U.votes.participants.filter hon
  refine regular_above hT hR hb H (fun v hv' => ?_) ?_
  · obtain ⟨hp, hh⟩ := Finset.mem_filter.mp hv'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hs, t, hp⟩ := pool a ha
    obtain ⟨j, -, hE⟩ := pool_ballot_emitted hv U.lt_length.le hp
      fun hf => hh (r.2.faultyAt_mono U.cut_le hf)
    obtain ⟨he, h⟩ := vote a j hE hs hh
    exact ⟨a, ha, he, rfl, h⟩
  -- ready committee members that stay honest vote, and they outnumber the faulty ones
  have hbound := committee_bound U.run y m U.start_le (U.le.trans U.ready.2.1)
  dsimp only at hbound
  refine lt_of_le_of_lt ((Finset.card_map r.2.key.toEmbedding).symm.le.trans
    (Finset.card_le_card fun w hw => ?_)) (hbound.trans_le
      ((Finset.card_le_card fun w hw => ?_).trans
        (Finset.card_map r.2.key.toEmbedding (s := H)).le))
  · obtain ⟨v, hv', rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨hp, hnH⟩ := Finset.mem_sdiff.mp hv'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hs, t, hpt⟩ := pool a ha
    have := (Compat.seated_iff.mp (Compat.seated_atCut hv y k)).2 (a, t) hpt
    rw [hs] at this
    exact Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ this,
      not_not.1 fun h => hnH (Finset.mem_filter.mpr ⟨hp, h⟩)⟩
  · obtain ⟨hK, hrd, hhd⟩ := Finset.mem_filter.mp hw
    obtain ⟨v, hs, rfl⟩ := Finset.mem_map.mp hK
    obtain ⟨a, j, hE, rfl, ham⟩ := ready_seat_casts r hv hs hrd
      (le_trans (by unfold updateTime; linarith [r.1.ΔAC_pos]) (U.le.trans U.ready.2.1))
    exact Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨a, AC.early_sub_held (vote a j hE ham hhd).1, rfl⟩, hhd⟩)

end ReadyUpdate

end Consensus.EpbsGoldilocks

end
