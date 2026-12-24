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
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Regular
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.EarlierFullReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ServiceStamps
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # The reader's regular update confirms above every node that the slot's honest votes extend

Under Sleepy, the slot's committee members ready at `t_m + Δ` and honest through the update
outnumber those compromised by then (`honest_participants_majority`, the committee clause of
`Sleepy` with `θ = ½`). `ReadyUpdate` is the update of slot `m` by a reader ready shortly after. Its
restarts are at or before `t_m`, so what an honest node sends or accepts by `t_m + Δ` reaches it
before the cutoff `t_m + 2Δ` (`SlotReader`). So each ready member's HEAD counts, every other
participant is compromised, and the honest participants outnumber the rest (`confirms_above`). Stock
counterpart: `update_confirms_extended_from`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {st : Start}

/-- **An honest signer has one ballot per slot in a pool**: both are its emissions. -/
theorem pool_ballot_unique (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    (hi : i ≤ r.2.events.length) {a b : HeadVote (Fintype.card V)} {t u : Time}
    (ha : (a, t) ∈ (Reads.atCut r y i).node.ac.heads)
    (hb : (b, u) ∈ (Reads.atCut r y i).node.ac.heads) (hs : a.signer = b.signer)
    (hsl : a.slot = b.slot) (hon : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime i)) :
    a = b := by
  obtain ⟨j, -, hj⟩ := pool_ballot_emitted hv hi ha hon
  obtain ⟨j', -, hj'⟩ := pool_ballot_emitted hv hi hb (hs ▸ hon)
  exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a b j j' hj hj' hs hsl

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

/-- A resolved vote is held. -/
theorem held_of_support {n : Nat} {A : State n} {Φ : Frame n} {s : Nat} {c : Goldilocks.AC.ETime}
    {a : HeadVote n} (ha : a ∈ (A.headView Φ s c).support) : a ∈ (A.headView Φ s c).held := by
  classical
  unfold State.headView Pool.read at ha ⊢
  exact (Finset.mem_filter.mp ha).1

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

/-- The cutoff `t_m + 2Δ` of a confirmation of slot `m`. -/
abbrev cutoff (r : (epbsSystem ep V).Run) (m : Nat) : Time := 4 * r.1.ΔAC * m + 2 * r.1.ΔAC

/-- **A confirmation of slot `s` before `ts(s + 1)` is an optimistic read of the slot**: a regular
one is at `ts(s + 1) + 2Δ`. An optimistic read's slot is positive. -/
theorem SlottedConfirmation.optimistic (hv : (epbsSystem ep V).Valid r) {y : V} {j p s : Nat}
    {x : Node} (hx : SlottedConfirmation r y j p s x)
    (hj : evtTime r j < 4 * r.1.ΔAC * (s : Int) + 4 * r.1.ΔAC) :
    0 < s ∧ ∃ q ∈ Reads.talliesAt r y j, q.kind = .optimistic ∧ q.slot = s ∧
      Compat.Confirms (Family.params (Reads.atCut r y j)) q x := by
  obtain ⟨hjl, q, hq, rfl, hc⟩ := hx.read hv
  rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, _, _, hsel⟩
  · obtain ⟨-, -, -, -, A, hreg, -⟩ := Family.regular_event hv y hq hk
    have ht : evtTime r j = 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC :=
      (tally_frame_retained r.2 hv y j hjl q hq).1.symm.trans (AC.regTally_iff.mp hreg).1
    push_cast at ht
    linarith [r.1.ΔAC_pos]
  · refine ⟨?_, q, hq, hk, rfl, hc⟩
    simp only [Confirmation.optimisticSelect] at hsel
    split at hsel
    · rename_i hgate
      exact (AC.optTally_iff.mp (Family.optimistic_event hv y hq hk)).1 ▸ hgate.2.1
    · contradiction

/-- **An honest block at a confirmed node is of the confirmation's slot or older**: the confirmation
is below an honest HEAD of its slot, whose target names no later block. -/
theorem SlottedConfirmation.block_slot_le (hrun : SleepyFrom r st)
    (hsvc : ACService r st.gst r.2.horizon) {y : V} {j p s : Nat} {x : Node} (hσ : st.slot ≤ s)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hx : SlottedConfirmation r y j p s x)
    {D : Beacon (Fintype.card V)} (hD : D ∈ HonestBlocks r) (hDr : D.root = x.root) :
    D.slot ≤ s := by
  have hv := hrun.clean.1
  obtain ⟨_, k, _, a, _, he, _, has, hxa⟩ := hx.sleepy_supporter hrun hsvc hσ hy
    (evtTime_bounds hv hx.event_lt_length).2
  obtain ⟨A, hA, hAr, hAs⟩ := emitted_target_slot_le hv he
  obtain ⟨Q, hQ, hQa, hhon⟩ := emittedAt_iff.mp he
  have hAH := honestBlocks_of_cut hv ⟨emittedAt_lt_length hv he,
    honestAt_of_le (head_cast_sends hv hQ hQa).2.1.le hhon⟩ hA
  obtain ⟨G, _, hext⟩ := runExtends_iff.mp hxa
  have hinj := honestBlocks_root_inj hrun.clean
  obtain ⟨E, hE, hEr, hle⟩ := slot_le_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hinj hext hD hDr
  obtain rfl := hinj hE hAH (hEr.trans hAr.symm)
  exact hle.trans (has ▸ hAs)

/-- **Service brings an accepted block to a receiving call** whose finalized block is below it: the
receiver accepts it in an earlier event, before the relay deadline. -/
theorem relayed_accept (hv : (epbsSystem ep V).Valid r) {g : Time} (svc : ACService r g r.2.horizon)
    {x y : V} {i j c : Nat} {X : Beacon (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (ha : AcceptAt r x i X) (hy : r.2.point.HonestAt y (evtTime r j))
    (hc : c < (eventLog r y j).length)
    (hd : deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j)
    (hF : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y j c).F X) :
    ∃ l < j, AcceptAt r y l X ∧ evtTime r l < deadline r y j (max (evtTime r i) g) r.1.ΔAC := by
  have hjl := (isCall_of_log_index hc).1
  obtain ⟨l, _, e, hl, he, hcut, ht⟩ :=
    svc.relay x i X hx ha y j c hy hc (hd.trans (evtTime_bounds hv hjl).2) hd hF
  rcases hl with hl | ⟨rfl, -⟩
  · exact ⟨l, hl, ⟨hl.trans hjl, e, List.mem_of_getElem? he, hcut⟩,
      ht.trans_le (Family.deadline_mono hv hl.le _ _)⟩
  · exact (hd.not_gt ht).elim

/-- **Service brings an accepted block into the store of a receiving call** (`relayed_accept`). -/
theorem relayed_mem (hv : (epbsSystem ep V).Valid r) {g : Time} (svc : ACService r g r.2.horizon)
    {x y : V} {i j c : Nat} {X : Beacon (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (ha : AcceptAt r x i X) (hy : r.2.point.HonestAt y (evtTime r j))
    (hc : c < (eventLog r y j).length)
    (hd : deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j)
    (hF : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y j c).F X) :
    X ∈ (fgBeforeCall r y j c).tree := by
  obtain ⟨l, hl, ha', -⟩ := relayed_accept hv svc hx ha hy hc hd hF
  exact (fgBeforeCall_tree_bounds y j c).1 (held_atCut_mono y hl (accepted_mem_post ha'))

/-- **A reader of the votes of slot `m`**: an honest AC call of `y` in event `k`, not before the
cutoff of slot `m`, of a node that last restarted by `t_m`. What honest nodes send or accept by
`t_m + Δ` reaches it before the cutoff. -/
structure SlotReader (r : (epbsSystem ep V).Run) (g : Time) (y : V) (k m : Nat) : Prop where
  clean : CleanRun r
  service : ACService r g r.2.horizon
  gst_le : g ≤ 4 * r.1.ΔAC * m + r.1.ΔAC
  honest : r.2.point.HonestAt y (evtTime r k)
  cutoff_le : cutoff r m ≤ evtTime r k
  restarts : ∀ i ≤ k, RestartAt r y i → evtTime r i ≤ 4 * r.1.ΔAC * m
  call : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y k)))
    (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y k)))),
    (eventLog r y k)[q]? = some e ∧ e.cut = .ac ℓ

namespace SlotReader

variable {g : Time} {y : V} {k m : Nat} (R : SlotReader r g y k m)
include R

theorem lt_length : k < r.2.events.length :=
  let ⟨_, _, _, he, _⟩ := R.call
  (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1

theorem cut : HonestCut r y k :=
  ⟨R.lt_length.le, honestAt_of_le (cutTime_le R.clean.1 (Nat.le_succ k) R.lt_length) R.honest⟩

/-- What is sent by `t_m + Δ` is due by the cutoff. -/
theorem due {τ : Time} (hτ : τ ≤ 4 * r.1.ΔAC * m + r.1.ΔAC) :
    deadline r y k (max τ g) r.1.ΔAC ≤ cutoff r m := by
  have h := Family.deadline_le (τ := max τ g) (δ := r.1.ΔAC) R.restarts
  have := max_le (max_le hτ R.gst_le)
    (show 4 * r.1.ΔAC * m ≤ 4 * r.1.ΔAC * m + r.1.ΔAC by linarith [r.1.ΔAC_pos])
  unfold cutoff; linarith

/-- **An honest vote of the slot is pooled before the cutoff**: the relay could only deliver two
other ballots of its signer and slot instead, and an honest signer has one. -/
theorem head_in_time {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j)
    (ham : a.slot = m) (hon : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime k)) :
    ∃ t < cutoff r m, (a, t) ∈ (Reads.atCut r y k).node.ac.heads := by
  have hv := R.clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  obtain ⟨hsend, hjt, hlo, hhi⟩ := head_cast_sends hv hq hqa
  subst ham
  rcases head_held_of_row hv (headRelayRow_of_service hv R.service) (hjt ▸ hhon) hsend
      (le_trans (by positivity) hlo) (T := cutoff r a.slot)
      (by have := max_le (max_le hhi R.gst_le) (show 4 * r.1.ΔAC * a.slot ≤
            4 * r.1.ΔAC * a.slot + r.1.ΔAC by linarith)
          unfold cutoff; linarith) (by unfold cutoff; linarith) R.honest R.call
      (R.cutoff_le.trans (evtTime_bounds hv R.lt_length).2) R.cutoff_le R.restarts with
    h | ⟨b, c, hne, -, -, hb, hc, hbs, hcs, ⟨_, -, hbm⟩, _, -, hcm⟩
  · exact h
  · exact (hne (pool_ballot_unique hv R.lt_length.le hbm hcm (hb.trans hc.symm)
      (hbs.trans hcs.symm) (hb ▸ hon))).elim

/-- **The block of a node above the reader's finalized block, held by an honest node by `t_m + Δ`,
is stored by the reader with a stamp before the cutoff.** -/
theorem block_in_time {x : V} {j : Nat} {T : Beacon (Fintype.card V)} {z : Node}
    (hx : r.2.point.HonestAt x (evtTime r j)) (hj : j < r.2.events.length)
    (ht : evtTime r j ≤ 4 * r.1.ΔAC * m + r.1.ΔAC) (hT : T ∈ (Reads.atCut r x (j + 1)).node.fg.tree)
    (hz : T.root = z.root) (hF : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ z) :
    T ∈ (Reads.atCut r y k).node.fg.tree ∧
      ∃ t < cutoff r m, (eraseBlock T, t) ∈ (Reads.atCut r y k).node.ac.blocks := by
  have hv := R.clean.1
  rcases Family.tree_first x hT with h0 | ⟨i, hi, hn, h1⟩
  · -- genesis: every node holds it from the start, stamped at time zero
    have h0' : T ∈ (Reads.atCut r y 0).node.fg.tree := h0
    obtain ⟨t, ht⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).1 T h0'
    obtain rfl : t = 0 := by
      change (eraseBlock T, t) ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
        (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at ht
      exact (Prod.mk.inj (List.mem_singleton.mp ht)).2
    have := r.1.ΔAC_pos
    exact ⟨held_atCut_mono y (Nat.zero_le k) h0', 0, by unfold cutoff; positivity,
      Family.blocks_persist hv y (Nat.zero_le k) ht⟩
  have hij : evtTime r i ≤ evtTime r j := evtTime_mono hv (by omega) hj
  have hFm := (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1).1
  have hAnc := honest_anc_of_runExtends hv R.clean.2 hF (honestBlocks_of_cut hv R.cut hFm) rfl
    (honestBlocks_of_cut hv ⟨hj, hx⟩ hT) hz
  obtain ⟨_, _, _, he, -⟩ := R.call
  have hdue := R.due (hij.trans ht)
  obtain ⟨l, hl, hA, hlt⟩ := relayed_accept hv R.service (honestAt_of_le hij hx)
    (Family.new_block hv x hn h1).1 R.honest
    (Nat.zero_lt_of_lt (List.getElem?_eq_some_iff.mp he).1) (hdue.trans R.cutoff_le) hAnc
  obtain ⟨t, ht, htle⟩ := Family.stored_block_entry hv y hA.1 hl (Family.accept_tree hv hA)
  exact ⟨held_atCut_mono y hl (Family.accept_tree hv hA), t,
    htle.trans_lt (hlt.trans_le hdue), ht⟩

/-- **The envelope of an honest FULL vote of the slot is held before the cutoff**: the caster held
an envelope that binds the target block, and had admitted it. -/
theorem envelope_in_time {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j)
    (ham : a.slot = m) (hfull : a.target.status = .full) {T : Beacon (Fintype.card V)}
    (hTH : T ∈ HonestBlocks r) (hTr : T.root = a.target.root) :
    ∃ P p, (P, p) ∈ (Reads.atCut r y k).node.ac.envelopes ∧ p < cutoff r m ∧ P.Binds T id := by
  have hv := R.clean.1
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  obtain ⟨⟨-, hjl, -⟩, hjt, -, hhi⟩ := head_cast_sends hv hq hqa
  have hx : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := hjt ▸ hhon
  obtain ⟨-, -, hfr, -⟩ := Family.mem_talliesAt hv hq hqa
  obtain ⟨B, hB, hBr, P, hP, hPb⟩ :=
    AC.fullReady_iff.mp hfr (cast_frame_F_mem r hv hq hqa) hfull
  obtain rfl : B = T := honestBlocks_root_inj R.clean (cast_frame_honest hv hq hqa hhon hB) hTH
    (hBr.trans hTr.symm)
  obtain ⟨i, hi, hs⟩ := Family.envelope_admitted hv _ hP
  have hij : evtTime r i ≤ evtTime r j := evtTime_mono hv (by omega) hjl
  obtain ⟨p, hp, hPp⟩ := envelope_held_before_of_service hv R.service (honestAt_of_le hij hx) hs
    R.honest R.call (R.due (hij.trans (ham ▸ hhi)))
    (R.cutoff_le.trans (evtTime_bounds hv R.lt_length).2) R.cutoff_le
  exact ⟨P, p, hPp, hp, hPb⟩

/-- **An honest vote of the slot above the reader's finalized block is supported in every view that
keeps the reader's records**, frozen no earlier than the cutoff, and its target block is in the
view's frame. -/
theorem vote_supported {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j)
    (ham : a.slot = m) (hon : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime k))
    (hF : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ a.target)
    {A : State (Fintype.card V)} {Φ : Frame (Fintype.card V)}
    (hheads : ∀ x ∈ (Reads.atCut r y k).node.ac.heads, x.1 = a → x ∈ A.heads)
    (hblocks : ∀ x ∈ (Reads.atCut r y k).node.ac.blocks, eraseBlock x.1 = x.1 → x ∈ A.blocks)
    (henv : ∀ x ∈ (Reads.atCut r y k).node.ac.envelopes, x ∈ A.envelopes)
    (hframe : ∀ T ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, eraseBlock T = T →
      T.root = a.target.root → T ∈ Φ.tree) :
    a ∈ (A.headView Φ m (Goldilocks.AC.ETime.of (cutoff r m))).support ∧
      ∃ T ∈ Φ.tree, T.root = a.target.root := by
  have hv := R.clean.1
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  obtain ⟨⟨-, hjl, -⟩, hjt, -, hhi⟩ := head_cast_sends hv hq hqa
  have hx : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := hjt ▸ hhon
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
  have hTH := honestBlocks_of_cut hv ⟨hjl, hx⟩ hT
  obtain ⟨hTk, t, ht, hTb⟩ := R.block_in_time hx hjl (ham ▸ hhi) hT hTr hF
  have hTe := (store_honest_erased hv R.cut hTk).2
  rw [hTe] at hTb
  have hTA := hblocks _ hTb hTe
  have hTΦ := hframe T (target_frame R.clean R.cut hTk hTr hF) hTe hTr
  obtain ⟨u, hu, hau⟩ := R.head_in_time hE ham hon
  refine ⟨honest_votes_in_early_view ham ⟨u, hu, hheads _ hau rfl⟩
    ⟨T, hTΦ, hTr, emitted_target_slot r R.clean hE hTH hTr⟩ ⟨T, t, hTA, hTr, ht⟩ fun hf => ?_,
    T, hTΦ, hTr⟩
  obtain ⟨P, p, hP, hp, hPb⟩ := R.envelope_in_time hE ham hf hTH hTr
  exact ⟨P, p, T, t, henv _ hP, hp, hTA, hTr, hPb⟩

/-- **A supporter of an honest optimistic read of the slot reaches the reader by `t_m + 3Δ`**: the
read is before `t_m + 2Δ`, so its pooled ballot, the ballot's target block and, for a FULL target,
an envelope that binds the block are held before `t_m + 3Δ`; or two other ballots of the seat and
slot are. -/
theorem supporter_in_time (hk : 4 * r.1.ΔAC * m + 3 * r.1.ΔAC ≤ evtTime r k) {v : V} {j : Nat}
    (hj : j < r.2.events.length) (hv₀ : r.2.point.HonestAt v (evtTime r j))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j) (hopt : q.kind = .optimistic)
    (hqs : q.slot = m) {c : HeadVote (Fintype.card V)} (hc : c ∈ q.heads.support)
    (hF : ∀ T ∈ HonestBlocks r, T.root = c.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F T) :
    let L := (Reads.atCut r y k).node
    let t := 4 * r.1.ΔAC * m + 3 * r.1.ΔAC
    c.slot = m ∧ ((∃ c₁ c₂ : HeadVote (Fintype.card V), c₁ ≠ c₂ ∧ c₁.signer = c.signer ∧
        c₂.signer = c.signer ∧ c₁.slot = m ∧ c₂.slot = m ∧ (∃ u < t, (c₁, u) ∈ L.ac.heads) ∧
          ∃ u < t, (c₂, u) ∈ L.ac.heads) ∨
      (∃ u < t, (c, u) ∈ L.ac.heads) ∧ ∃ T ∈ L.fg.tree, T ∈ HonestBlocks r ∧
        T.root = c.target.root ∧
        (T.slot ≤ c.slot ∧ (T.slot = c.slot → c.target.status = .pending)) ∧
        (∃ u < t, (eraseBlock T, u) ∈ L.ac.blocks) ∧
        (c.target.status = .full → ∃ E, E.Binds (eraseBlock T) id ∧
          ∃ u < t, (E, u) ∈ L.ac.envelopes)) := by
  intro L t
  have hv := R.clean.1
  have hΔ := r.1.ΔAC_pos
  have hkH := (evtTime_bounds hv R.lt_length).2
  obtain ⟨-, htime, hsup⟩ := AC.optTally_iff.mp (Family.optimistic_event hv v hq hopt)
  obtain ⟨u, hu, hcs⟩ := hsup c hc
  have hcs' : c.slot = m := hcs.trans hqs
  have hτ : r.2.cutTime (j + 1) < 4 * r.1.ΔAC * m + 2 * r.1.ΔAC := by
    rw [← (tally_frame_retained r.2 hv v j hj q hq).1, ← hqs]
    exact htime
  obtain ⟨e, he, hsend, -⟩ := pool_head_admitted hv hu
  have hej := evtTime_mono hv (show e ≤ j by omega) hj
  have hrelay := head_held_of_row hv (headRelayRow_of_service hv R.service)
    (honestAt_of_le hej hv₀) hsend (evtTime_nonneg hv e)
    (T := 4 * r.1.ΔAC * m + 3 * r.1.ΔAC)
    (by have := max_le (max_le (hej.trans (show evtTime r j ≤ _ from hτ.le))
          (R.gst_le.trans (by linarith)))
          (show 4 * r.1.ΔAC * m ≤ 4 * r.1.ΔAC * m + 2 * r.1.ΔAC by linarith)
        rw [hcs']; linarith) (by rw [hcs']; linarith) R.honest R.call (hk.trans hkH) hk
    (by rw [hcs']; exact R.restarts)
  refine ⟨hcs', ?_⟩
  rcases hrelay with hp | ⟨c₁, c₂, h12, -, -, h1, h2, hs1, hs2, hp1, hp2⟩
  swap
  · exact .inl ⟨c₁, c₂, h12, h1, h2, hs1.trans hcs', hs2.trans hcs', hp1, hp2⟩
  -- the reader held the target block, and an envelope that binds it
  have hcut : HonestCut r v (j + 1) := ⟨hj, hv₀⟩
  obtain ⟨⟨B, hB, hBr, hBs⟩, -, hfull⟩ :=
    (optReceipts_iff _ _ _).mp (optimistic_tally_receipts r hv hq) hopt c hc
  obtain ⟨T, hT, rfl⟩ := (tally_frame_retained r.2 hv v j hj q hq).2 hB
  have hTH := honestBlocks_of_cut hv hcut hT
  have hTr : T.root = c.target.root := hBr
  have hD : max (r.2.cutTime (j + 1)) (4 * r.1.ΔAC * m + r.1.ΔAC) + r.1.ΔAC < t := by
    have := max_lt hτ (show 4 * r.1.ΔAC * m + r.1.ΔAC < 4 * r.1.ΔAC * m + 2 * r.1.ΔAC by linarith)
    change _ < 4 * r.1.ΔAC * m + 3 * r.1.ΔAC
    linarith
  have hrs (i) (hi : i ≤ k) (hR : RestartAt r y i) : evtTime r i ≤ 4 * r.1.ΔAC * m + r.1.ΔAC :=
    (R.restarts i hi hR).trans (by linarith)
  have hg := R.gst_le.trans (le_max_right (r.2.cutTime (j + 1)) _)
  obtain ⟨p, ev, _, hev, -⟩ := R.call
  obtain ⟨hTk, w, hw, hTb⟩ := block_entry_of_service hv R.service hcut.1 hcut.2 hT R.honest
    (Nat.zero_lt_of_lt (List.getElem?_eq_some_iff.mp hev).1) hrs hg (hD.le.trans (hk.trans hkH))
    (hD.le.trans hk) (hF T hTH hTr)
  refine .inr ⟨hp, T, hTk, hTH, hTr, hBs, ⟨w, hw.trans hD, hTb⟩, fun hf => ?_⟩
  obtain ⟨E, w, hE, B, w', hB, hBr, hBind⟩ := hfull hf
  obtain ⟨w₁, hw₁, hE₁⟩ := envelope_entry_of_service hv R.service hcut.1 hcut.2 ⟨w, hE⟩ R.honest
    R.call hrs hg (hD.le.trans (hk.trans hkH)) (hD.le.trans hk)
  refine ⟨E, ?_, w₁, hw₁.trans hD, hE₁⟩
  -- the block that the envelope binds is `T`
  have hbc := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v (j + 1))).2.1
  obtain ⟨D, hD', hDe⟩ : ∃ D ∈ (Reads.atCut r v (j + 1)).node.fg.tree,
      eraseBlock D = eraseBlock B := by
    rcases hB with hB | hB
    · obtain ⟨D, hD, heq⟩ := hbc _ _ hB
      exact ⟨D, hD, heq.trans (Family.blocks_erased hv v (j + 1) _ hB).symm⟩
    · exact hbc _ _ hB
  obtain rfl : D = T := honestBlocks_root_inj R.clean (honestBlocks_of_cut hv hcut hD') hTH
    ((congrArg Goldilocks.Block.root hDe).trans (hBr.trans hTr.symm))
  have h : E.Binds (eraseBlock B) id := hBind
  exact hDe ▸ h

end SlotReader

/-- **Some committee member that is ready at the HEAD duty of slot `m` and honest through the
update casts a HEAD** (`sleepy_counted_casts`). -/
theorem honest_vote_exists (hrun : SleepyFrom r st) (y : V) {m : Nat} (hσ : st.slot ≤ m)
    (hd : updateTime r m ≤ r.2.horizon) : ∃ a j, EmittedAt r a j ∧ a.slot = m ∧
      r.2.point.HonestAt (r.2.key a.signer) (updateTime r m) := by
  classical
  obtain ⟨S, -, hcard, hS⟩ := sleepy_counted_casts hrun y hσ
    (le_trans (by unfold updateTime; linarith [r.1.ΔAC_pos]) hd)
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  obtain ⟨hh, a, j, hE, rfl, ham⟩ := hS k hk
  exact ⟨a, j, hE, ham, min_eq_left hd ▸ hh⟩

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

/-- The reader's restarts are before its awake window, hence at or before `t_m`. -/
theorem reader : SlotReader r st.gst y k m where
  clean := U.run.clean
  service := U.service
  gst_le := U.run.gst_le_deadline U.start_le
  honest := U.honest
  cutoff_le := U.cutoff_le
  restarts i hi hR := (ready_restart_le U.run.clean.1 U.ready hR
    ((evtTime_mono U.run.clean.1 hi U.lt_length).trans (U.time_eq.le.trans U.le))).trans
    (max_le (by have := r.1.ΔAC_pos; positivity)
      (by have := U.upper; unfold updateTime at this; linarith [r.1.ΔAC_pos]))
  call := by
    obtain ⟨e, he, -, -, h, -⟩ := tick_consumes r U.run.clean.1 U.tick U.joined
    obtain ⟨ℓ, hℓ, -⟩ := h ⟨r.2.key.symm y, m, ⟨0, .pending⟩⟩ rfl
    exact ⟨0, e, ℓ, he, hℓ⟩

theorem cut : HonestCut r y k := U.reader.cut

theorem cut_le : r.2.cutTime k ≤ updateTime r m :=
  (cutTime_le U.run.clean.1 (Nat.le_succ k) U.lt_length).trans U.time_eq.le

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

/-- **Every honest vote above the reader's finalized block arrives in time**
(`SlotReader.vote_supported`). -/
theorem vote_arrives {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j)
    (ham : a.slot = m) (hhd : r.2.point.HonestAt (r.2.key a.signer) (updateTime r m))
    (hF : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ a.target) :
    a ∈ U.votes.support := by
  rw [votes, AC.regularView_eq]
  exact (U.reader.vote_supported (A := eraseState (Reads.atCut r y k).node.ac) (Φ := U.frame)
    hE ham (honestAt_of_le U.cut_le hhd) hF (fun _ h _ => h)
    (fun x hx he => List.mem_map.mpr ⟨x, hx, Prod.ext he rfl⟩) (fun _ h => h)
    fun T hT he _ => ⟨T, hT, he⟩).1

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
  have hH := U.le.trans U.ready.2.1
  have hmaj := honest_participants_majority U.run y U.start_le (P := U.votes.participants)
    (le_trans (by unfold updateTime; linarith [r.1.ΔAC_pos]) hH) (fun v hv' => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv'
      obtain ⟨hs, t, hp⟩ := pool a ha
      exact hs ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv y k)).2 (a, t) hp)
    fun a j hE ham hh => Finset.mem_image.mpr ⟨a, AC.early_sub_held
      (U.vote_arrives hE ham (min_eq_left hH ▸ hh) (hF a j hE ham)), rfl⟩
  refine regular_above hT hR hb _ (fun v hv' => ?_) hmaj
  -- an honest participant's vote arrives, is its only held vote, and extends `b`
  obtain ⟨hp, hh⟩ := Finset.mem_filter.mp hv'
  rw [min_eq_left hH] at hh
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hs, t, hp⟩ := pool a ha
  have hcut := honestAt_of_le U.cut_le hh
  obtain ⟨j, -, hE⟩ := pool_ballot_emitted hv U.lt_length.le hp hcut
  have he := U.vote_arrives hE hs hh (hF a j hE hs)
  refine ⟨a, ha, he, rfl, hext a j hE hs he, fun a' ha' hsg => ?_⟩
  obtain ⟨hs', t', hp'⟩ := pool a' ha'
  exact (pool_ballot_unique hv U.lt_length.le hp hp' hsg.symm (hs.trans hs'.symm) hcut).symm

end ReadyUpdate

/-- **The proposer of a held proposal reads the votes of the slot before it.** -/
theorem SleepyProposal.reader {i s : Nat} {C : Beacon (Fintype.card V)}
    (h : SleepyProposal r st i C) (hs : C.slot = s + 1) :
    SlotReader r st.gst (r.2.key C.proposer) i s := by
  have hv := h.run.clean.1
  have hΔ := r.1.ΔAC_pos
  have hit : evtTime r i = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    rw [proposed_time h.proposed, hs]; push_cast; ring
  obtain ⟨q, e, he, hac, -⟩ := proposal_call_logged h.proposed (by omega)
  refine ⟨h.run.clean, h.service, h.run.gst_le_deadline (by have := h.after; omega),
    h.ready.2.2.1, by unfold cutoff; linarith, fun k hk hR => ?_, q, e, _, he, hac⟩
  refine (ready_restart_le hv h.ready hR (evtTime_mono hv hk
    (List.getElem?_eq_some_iff.mp h.proposed.1).1)).trans (max_le (by positivity) ?_)
  linarith

end Consensus.EpbsGoldilocks

end
