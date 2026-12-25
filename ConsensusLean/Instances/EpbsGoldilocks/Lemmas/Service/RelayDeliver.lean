module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NetDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnCarriedRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WrapRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnBlock
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Delivery
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

/-! # The block row for any delivery deadline

An honest acceptance of `B` is in an honest reader's tree by `a + Δ`, for any start `a` after the
acceptance, when `B` is above the reader's finalized block (`served_ancestor_from`). The network
enters by two facts about the reader `y`, which hold under any `Delivers` deadline: `y` holds every
honest non-attestation release of `[0, a]` at `a + Δ − 1` with no wake after the receipt, and every
honest send or admission of an envelope by `a` reaches a message call of `y` by `a + Δ − 1`.
Induction on the ancestors of `B` in the acceptor's tree, by slot: each ancestor's acceptor releases
its signed wrapper (`acceptance_publication`), and the reader receives it; the item is then tracked,
and seen at the first event at or after `a + Δ` once its parent is stored and its payload ready; the
event that first saw it logged a block call, which accepts by the reader's finalized ancestry
(`tree_of_logged_call`). So the row serves Healthy, Sleepy and both sides of an outage. -/

namespace Consensus.EpbsGoldilocks

open Family Wire Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- A property false at `0` and true at `m` first becomes true at some step before `m`. -/
private theorem exists_first_step {P : Nat → Prop} (h0 : ¬ P 0) {m : Nat} (hm : P m) :
    ∃ l < m, ¬ P l ∧ P (l + 1) := by
  induction m with
  | zero => exact absurd hm h0
  | succ m ih =>
    by_cases h : P m
    · obtain ⟨l, hl, h1, h2⟩ := ih h
      exact ⟨l, by omega, h1, h2⟩
    · exact ⟨m, by omega, h, hm⟩

section Relay

variable {r : (epbsSystem ep V).Run}

/-- A block a reachable store returns for a root is in its tree and has that root. -/
private theorem mem_tree_of_blocks {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP} (hr : st.Reachable acp₀) {ρ : Nat} {X : NodeBlock P ACP}
    (hX : st.blocks ρ = some X) : X ∈ st.tree ∧ X.root = ρ := by
  have h := hr.blocks_root hX
  exact ⟨by change st.blocks X.root = some X; rw [h]; exact hX, h⟩

/-- **Every ancestor of an honest acceptance by `a` is in the reader's tree at an event at or
after `a + Δ` that follows every event before `a + Δ`.** Strong induction on the slot of an
ancestor `C` of `B` in the acceptor's tree; a restart between the receipt and `m` would be a wake
before `a + Δ`, after the receipt. -/
theorem served_ancestor_from (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {y : V} {a : Time}
    (hheld : ∀ x' (O : (Model.protoOf (epbsFamily ep) r.1).Object) τ', r.2.releases x' O τ' →
      r.2.point.HonestAt x' τ' → ¬ (Model.protoOf (epbsFamily ep) r.1).slow O → 0 ≤ τ' →
      τ' ≤ a → CommLog.Held r.2.point r.2.log y O (a + r.1.ΔAC - 1))
    (henv : ∀ x' i' P, r.2.point.HonestAt x' (evtTime r i') →
      SendOrAdmitAt r x' i' (.envelope P) → evtTime r i' ≤ a →
      ∃ k', MsgCallAt r y k' (.envelope P) ∧ evtTime r k' ≤ a + r.1.ΔAC - 1)
    (hawake : r.2.point.AwakeOnClosed y a (a + r.1.ΔAC))
    {x : V} {i : Nat} (hx : r.2.point.HonestAt x (evtTime r i)) (hil : i < r.2.events.length)
    (hia : evtTime r i ≤ a) {B : Beacon (Fintype.card V)}
    {j : Nat} (hy : r.2.point.HonestAt y (evtTime r j)) (hjl : j < r.2.events.length)
    (hd : a + r.1.ΔAC ≤ evtTime r j)
    (hFB : Anc (FGProjection.RunCuts.HeldBlocks r) (Reads.atCut r y j).node.fg.F B)
    {m : Nat} (hmj : m ≤ j) (hm : a + r.1.ΔAC ≤ evtTime r m)
    (hfirst : ∀ k < m, evtTime r k < a + r.1.ΔAC) :
    ∀ s (C : Beacon (Fintype.card V)), C.slot = s → C ∈ (Reads.atCut r x (i + 1)).node.fg.tree →
      Anc (FGProjection.RunCuts.HeldBlocks r) C B → C ∈ (Reads.atCut r y m).node.fg.tree := by
  classical
  have hU := FGProjection.RunCuts.held_coherent r hv hnc
    (S := FGProjection.RunCuts.HeldBlocks r) (fun _ h => h)
  have held : ∀ {w k} {X : Beacon (Fintype.card V)}, X ∈ (Reads.atCut r w k).node.fg.tree →
      X ∈ FGProjection.RunCuts.HeldBlocks r :=
    fun h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, h⟩
  have hml : m < r.2.events.length := by omega
  have hjh : evtTime r j ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (j+1) hjl
  have hyD : r.2.point.HonestAt y (a + r.1.ΔAC) := honestAt_of_le hd hy
  have hΔ := r.1.ΔAC_pos
  -- an event before `a + Δ` is before `m`
  have before_m : ∀ {k}, k < r.2.events.length → evtTime r k < a + r.1.ΔAC → k < m := by
    intro k hk hlt
    by_contra hkm
    have := evtTime_mono hv (Nat.le_of_not_lt hkm) hk
    linarith
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro C hCs hCx hCB
  -- genesis is in every tree
  rcases tree_first x hCx with hC0 | ⟨iC, hiC, hn1, hn2⟩
  · have hb0 : (Reads.atCut r y 0).node.fg.blocks C.root = some C := hC0
    exact fg_blocks_mono hv y (Nat.zero_le m) hb0
  obtain ⟨hAC, -⟩ := new_block hv x hn1 hn2
  have hiCl : iC < r.2.events.length := hAC.1
  have hτC : evtTime r iC ≤ evtTime r i := evtTime_mono hv (by omega) hil
  have hxC : r.2.point.HonestAt x (evtTime r iC) := honestAt_of_le hτC hx
  have hτC0 := evtTime_nonneg hv iC
  have hCt : C ∈ (Reads.atCut r x (iC + 1)).node.fg.tree := accept_tree hv hAC
  -- publication of the acceptor's wrapper
  obtain ⟨O, hO, hs, hnf, hsig, o, ho, hio⟩ := acceptance_publication hv hxC hAC
  obtain ⟨it, key, sl, env, hmsgo, hauth, hchk, hbeacon, Q, hQ, hbind⟩ :=
    (CallLog.itemOf_iff _ _ _ _).mp hio
  -- the parent, consistent with `C`
  obtain ⟨P, hPb, hcons⟩ := (treeConsistent_iff _).mp (treeConsistent_atCut r x (iC + 1))
    C.root C hCt _ (show C.parent = some (parentRoot ep.genesisRoot it.parent) by
      rw [← hbeacon]; rfl)
  obtain rfl : P = Q := Option.some.inj (hPb.symm.trans hQ)
  obtain ⟨hPt, hPr⟩ := mem_tree_of_blocks (reachable_atCut x (iC + 1)) hPb
  have hpar : C.parent = some P.root := by rw [hPr, ← hbeacon]; rfl
  have hPC : P.slot < C.slot := hU.2 P (held hPt) C (held hCt) hpar
  have hPB : Anc (FGProjection.RunCuts.HeldBlocks r) P B :=
    Relation.ReflTransGen.head ⟨held hPt, held hCt, hpar⟩ hCB
  have hPy : P ∈ (Reads.atCut r y m).node.fg.tree :=
    ih P.slot (hCs ▸ hPC) P rfl (held_atCut_mono x (by omega) hPt) hPB
  -- the reader holds the wrapper by `a + Δ − 1`, with no wake after the receipt
  obtain ⟨t', ht', hsr, hwake⟩ :=
    hheld x O _ ⟨iC, hs, hO⟩ hxC hnf hτC0 (hτC.trans hia)
  rcases hsr with ⟨k, hsk, hOk⟩ | ⟨k0, hek⟩
  · -- the reader released it itself: it is the acceptor
    have hyx : y = x := by
      rcases release_signer hsk hOk with h | h <;> rw [hsig] at h
      · cases h
      · exact (r.2.key.symm.injective (Option.some.inj h)).symm
    subst hyx
    have hiCm : iC < m := before_m hiCl (by linarith)
    exact held_atCut_mono y (by omega) hCt
  have hk0t : evtTime r k0 = t' := evtTime_of_getElem hek
  have hk0l : k0 < r.2.events.length := (List.getElem?_eq_some_iff.mp hek).1
  have hk0m : k0 < m := before_m hk0l (by rw [hk0t]; linarith)
  -- the item is tracked from the receipt to `m`
  have hnfut := not_futureSlot_of_released hv hxC hs hO hsig (Or.inl ho) hek
  have hslot : it.slot ≤ (params (Reads.atCut r y k0)).slot t' := by
    by_contra hlt
    exact hnfut (Or.inr (Or.inr ⟨it, hmsgo, Nat.lt_of_not_le hlt⟩))
  have hT0 := tracked_of_deliver hv hek hmsgo
    (Model.Obj.Contains.step ho (Model.Obj.Contains.refl o)) hslot
  have hnr : ∀ l, k0 + 1 ≤ l → l < m → ∀ t, r.2.events[l]? ≠ some (.restart y t) := by
    intro l h1 h2 t hl
    have hll : l < r.2.events.length := (List.getElem?_eq_some_iff.mp hl).1
    have hkey := List.pairwise_iff_getElem.mp hv.sorted k0 l hk0l hll (by omega)
    rw [(List.getElem?_eq_some_iff.mp hek).2, (List.getElem?_eq_some_iff.mp hl).2] at hkey
    have htt : t' < t := by
      rcases hkey with h | ⟨-, h⟩
      · exact h
      · simp [Model.Event.phase] at h
    have hmem : Model.Event.restart y t ∈ r.2.events := List.mem_of_getElem? hl
    have hwk := (hv.restart_at_wake y t hmem).2
    have htl : evtTime r l = t := evtTime_of_getElem hl
    have := hfirst l h2
    refine hwake t htt ?_ hwk
    rw [← htl]; unfold Time at *; omega
  have hTm := tracked_persist hv y hmsgo (by omega) hT0 hnr
  -- the parent is stored at the reader at `m`, with its payload ready if bound FULL
  have hPm : (Reads.atCut r y m).node.fg.blocks (parentRoot ep.genesisRoot it.parent) = some P :=
    hPr ▸ hPy
  have hpp : C.acPayload.parentPayload = it.header.parentPayload := by rw [← hbeacon]; rfl
  have hready : it.header.parentPayload = some P.acPayload.bid.digest →
      ReadyPayload P (Reads.atCut r y m).node.ac.holds (Reads.atCut r y m).node.ac.sampled
        id := by
    intro hf
    obtain ⟨Q, hb, i', hi'l, hlt, ⟨u, hu⟩, receipt, -, hsm⟩ :=
      reader_sample_before_from hv henv hawake hyD (hd.trans hjh) hxC hAC
        (hτC.trans hia) hpar (hPr ▸ hPb) (hpp.trans hf)
    have hi'm : i' ≤ m := by
      by_contra hn
      have : evtTime r m ≤ r.2.cutTime i' := cutTime_le hv (by omega) hi'l
      linarith
    refine ⟨Q, ⟨u, envelope_mono r.2 hv y hi'm hml.le hu⟩, hb, receipt, ?_⟩
    have := samples_mono r.2 y hi'm hsm
    rw [payloadId_of_binds hb, envelopePayload_eq] at this
    exact this
  have hseen := seen_of_tracked_ready hv y m hmsgo hTm hPm
    (by rw [← hbeacon] at hPC; exact hPC) hready
  -- the event that first saw the item logged a block call on `C`, or found it stored
  obtain ⟨l, hlm, hl0, hl1⟩ := exists_first_step (P := fun k => o ∈ (Reads.atCut r y k).seen)
    List.not_mem_nil hseen
  have hparent : ∀ P', (Reads.atCut r y (l + 1)).node.fg.blocks
      (parentRoot ep.genesisRoot it.parent) = some P' →
      (it.header.parentPayload = none ∨
        it.header.parentPayload = some P'.acPayload.bid.digest) ∧ ∀ e ∈ env, e.Binds P' id := by
    intro P' hP'
    obtain ⟨hP't, hP'r⟩ := mem_tree_of_blocks (reachable_atCut y (l + 1)) hP'
    obtain rfl : P' = P := hU.1 (held hP't) (held hPt) (hP'r.trans hPr.symm)
    refine ⟨?_, hbind⟩
    rw [← hpp]
    exact (consistentWith_iff (p := Model.pubOf r.1) C P').mp hcons
  have hlog := ((CallLog.itemLogged_iff _ _ _ _).mp (eventLog_itemLogged r y l)).2 o hl1 hl0
    it key sl hmsgo hauth env hchk hparent
  rw [hbeacon] at hlog
  have hCl : C ∈ (Reads.atCut r y (l + 1)).node.fg.tree := by
    rcases hlog with ⟨X, hX⟩ | ⟨e, he, acc, hce⟩
    · obtain ⟨hXt, hXr⟩ := mem_tree_of_blocks (reachable_atCut y (l + 1)) hX
      obtain rfl : X = C := hU.1 (held hXt) (held hCt) hXr
      exact hXt
    · obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
      obtain ⟨-, e₀, he₀, hc₀⟩ := hAC
      obtain ⟨p₀, hp₀⟩ := List.mem_iff_getElem?.mp he₀
      exact tree_of_logged_call hv hnc hp₀ hc₀ hp hce (by omega) hCB hFB
  exact held_atCut_mono y (by omega) hCl

/-- **A restart at or before a cut bounds the cut's deadline from below.** -/
private theorem restart_le_deadline (hv : (epbsSystem ep V).Valid r) {y : V} {k j : Nat}
    (hR : RestartAt r y k) (hkj : k ≤ j) (τ δ : Time) :
    evtTime r k + δ ≤ deadline r y j τ δ := by
  obtain ⟨w, hw, hkw⟩ := le_lastRestart hv hkj hR
  unfold deadline
  rw [hw]
  simp only [Option.elim_some]
  linarith [le_max_right τ w]

/-- **A call cut whose deadline has passed is a tick or delivery of the node**: a restart event's
deadline is after the restart. -/
theorem reader_event_of_deadline (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat} {τ : Time}
    (hne : eventLog r y k ≠ []) (hd : deadline r y k τ r.1.ΔAC ≤ evtTime r k) :
    ∃ t, r.2.events[k]? = some (.tick y t) ∨ ∃ o, r.2.events[k]? = some (.deliver y o t) := by
  cases hev : r.2.events[k]? with
  | none => simp [eventLog, hev] at hne
  | some ev =>
    obtain rfl : y = ev.node := by
      by_contra h
      cases ev <;> exact hne (by simp only [eventLog, hev]; exact ite_eq_right h)
    cases ev with
    | tick v t => exact ⟨t, Or.inl rfl⟩
    | deliver v o t => exact ⟨t, Or.inr ⟨o, rfl⟩⟩
    | restart v t =>
      have := restart_le_deadline hv (atCut_succ_restart v hev).2.1 le_rfl τ r.1.ΔAC
      change deadline r v k τ r.1.ΔAC ≤ _ at hd
      linarith [r.1.ΔAC_pos]

/-- **An honest acceptance is in the reader's tree by its deadline.** At a call cut `k` of `y`
whose deadline `D = max eff w + Δ` (`w` the last restart) has passed, `B` above the reader's
finalized block is in the tree at an event `m ≤ k` after every event before `D`. The reader has
been awake since `max eff w` (`awake_since_lastRestart`), so the delivery facts of
`served_ancestor_from` hold at the start `max eff w`. -/
theorem tree_by_deadline (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g cut : Time}
    {dl : Time → Time} (hdel : r.2.log.Delivers r.2.point dl cut)
    (hdl : ∀ a, g ≤ a → dl a = a + r.1.ΔAC - 1)
    {x : V} {i : Nat} {B : Beacon (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hA : AcceptAt r x i B) {eff : Time} (hie : evtTime r i ≤ eff) (hge : g ≤ eff)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hne : eventLog r y k ≠ [])
    (hdk : deadline r y k eff r.1.ΔAC ≤ evtTime r k)
    (hcut : deadline r y k eff r.1.ΔAC - 1 ≤ cut)
    (hFB : Anc (FGProjection.RunCuts.HeldBlocks r) (Reads.atCut r y k).node.fg.F B) :
    ∃ m ≤ k, B ∈ (Reads.atCut r y m).node.fg.tree ∧
      ∀ k' < m, evtTime r k' < deadline r y k eff r.1.ΔAC := by
  classical
  obtain ⟨t, hev⟩ := reader_event_of_deadline hv hne hdk
  have hev : r.2.SendsAt y k t := hev
  obtain ⟨hkt, hkl⟩ := sendsAt_time hev
  have hτ0 := evtTime_nonneg hv i
  have hkh := (evtTime_bounds hv hkl).2
  have hΔ := r.1.ΔAC_pos
  have hD := deadline_eq_restartFloor (r := r) (y := y) (j := k) (δ := r.1.ΔAC) (hτ0.trans hie)
  set a := max eff (restartFloor (r := r) y k)
  have hea : eff ≤ a := le_max_left _ _
  have hda := hdl a (hge.trans hea)
  rw [hD] at hdk hcut ⊢
  have hawake : r.2.point.AwakeOnClosed y a (a + r.1.ΔAC) := fun v h1 h2 =>
    awake_since_lastRestart hv hev v ((le_max_right _ _).trans h1) (h2.trans (hkt ▸ hdk))
  have hyd : r.2.point.HonestAt y (dl a) := honestAt_of_le (by linarith) hy
  have hawd : r.2.point.AwakeOnClosed y a (dl a) := fun v h1 h2 => hawake v h1 (by linarith)
  have hcd : dl a ≤ cut := hda ▸ hcut
  have hhd : dl a ≤ r.2.horizon := by linarith
  have hex : ∃ k', a + r.1.ΔAC ≤ evtTime r k' := ⟨k, hdk⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hdk, ?_, fun k' hk' => not_le.mp (Nat.find_min hex hk')⟩
  exact served_ancestor_from hv hnc
    (fun x' O τ' hs hx' hnf _ hτ' => hda ▸ hdel.msgs x' O τ' hs hx' hnf y a hτ' hcd hhd hyd hawd)
    (fun x' i' P hx' hs hia => hda ▸ msgCall_of_delivers hv hdel hx' hs hia
      (by have : (1 : Time) ≤ r.1.ΔAC := hΔ; linarith) hcd hhd hyd hawd)
    hawake hx hA.1 (hie.trans hea) hy hkl hdk hFB (Nat.find_min' hex hdk) (Nat.find_spec hex)
    (fun k' hk' => not_le.mp (Nat.find_min hex hk')) B.slot B rfl (accept_tree hv hA) .refl

/-- **Relay row from a `Delivers` deadline `a + Δ − 1` for starts `a ≥ g`.** An honest
acceptance of `B` at `τ`, a start `eff ≥ max τ g`, and a reader call `(j, q)` at or after its
deadline with `B` above the call's finalized block: `B` was accepted at an earlier entry before
that entry's deadline. The first acceptance `k₀` is before `j` (`tree_by_deadline` at `j`); were
it at or after its own deadline, `tree_by_deadline` at `k₀` would put `B` in the tree before
`k₀`. -/
theorem acceptedBy_of_delivers (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g cut : Time}
    {dl : Time → Time} (hdel : r.2.log.Delivers r.2.point dl cut)
    (hdl : ∀ a, g ≤ a → dl a = a + r.1.ΔAC - 1)
    {x : V} {i : Nat} {B : Beacon (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hA : AcceptAt r x i B) {eff : Time} (hie : evtTime r i ≤ eff) (hge : g ≤ eff)
    {y : V} {j q : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    (hq : q < (eventLog r y j).length)
    (hdj : deadline r y j eff r.1.ΔAC ≤ evtTime r j)
    (hcut : deadline r y j eff r.1.ΔAC - 1 ≤ cut)
    (hanc : Anc (HonestBlocks r) (fgBeforeCall r y j q).F B) :
    AcceptedBy r y j q eff B := by
  classical
  have held (w k) : (Reads.atCut r w k).node.fg.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, k, h⟩
  have hne : eventLog r y j ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hjl : j < r.2.events.length := lt_length_of_mem_eventLog (List.getElem_mem hq)
  -- the reader's pre-event finalized block is below the call's
  have hFBj : Anc (FGProjection.RunCuts.HeldBlocks r) (Reads.atCut r y j).node.fg.F B := by
    have h := (fgBeforeCall_mono (r := r) y j (Nat.zero_le q)).2
    simp only [fgBeforeCall, List.take_zero, List.foldl_nil] at h
    exact (h.mono ((fgBeforeCall_tree_bounds (r := r) y j q).2.trans (held y _))).trans
      (hanc.mono honestBlocks_subset_held)
  obtain ⟨m, hmj, hBm, -⟩ := tree_by_deadline hv hnc hdel hdl hx hA hie hge hy hne
    hdj hcut hFBj
  rcases tree_first y hBm with hB0 | ⟨k₀, hk₀m, h1, h2⟩
  · have hb0 : (Reads.atCut r x 0).node.fg.blocks B.root = some B := hB0
    exact (acceptAt_root_new hA B (fg_blocks_mono hv x (Nat.zero_le i) hb0)).elim
  obtain ⟨-, e, he, hce⟩ := (new_block hv y h1 h2).1
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  have hk₀j : k₀ < j := by omega
  refine ⟨k₀, p, e, Or.inl hk₀j, hp, hce, ?_⟩
  by_contra hlate
  obtain ⟨m', hm'k, hBm', -⟩ := tree_by_deadline hv hnc hdel hdl hx hA hie hge
    (honestAt_of_le (evtTime_mono hv hk₀j.le hjl) hy) (List.ne_nil_of_mem he)
    (not_lt.mp hlate) ((sub_le_sub_right (deadline_mono hv hk₀j.le _ _) 1).trans hcut)
    (((F_anc_le hv y hk₀j.le).mono (held y j)).trans hFBj)
  exact h1 (held_atCut_mono y hm'k hBm')

/-- **The block row of a Healthy run**: an honest acceptance of `B` at `τ` is in the tree of an
honest reader at each of its calls at or after `max τ g + Δ`, when `B` is above the reader's
finalized block. -/
theorem mem_tree_of_healthy (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g : Time} (hh : HealthyFor r g) {x : V} {i : Nat} {B : Beacon (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hA : AcceptAt r x i B) {y : V} {j : Nat}
    (hy : r.2.point.HonestAt y (evtTime r j)) (hc : IsCall r y j)
    (hd : max (evtTime r i) g + r.1.ΔAC ≤ evtTime r j)
    (hF : Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B) :
    B ∈ (Reads.atCut r y j).node.fg.tree := by
  have hdeq := deadline_eq_of_healthy hv hh y j (max_le (le_max_right (evtTime r i) g)
    ((evtTime_nonneg hv i).trans (le_max_left _ _))) r.1.ΔAC
  have hdl (a : Time) (ha : g ≤ a) : max a g + r.1.ΔAC - 1 = a + r.1.ΔAC - 1 := by
    rw [max_eq_left ha]
  obtain ⟨m, hmj, hm, -⟩ := tree_by_deadline hv hnc (psync_of_healthy hh) hdl hx hA
    (le_max_left _ _) (le_max_right _ _) hy hc.2 (hdeq ▸ hd)
    (hdeq ▸ (sub_le_self _ zero_le_one).trans (hd.trans (evtTime_bounds hv hc.1).2))
    (hF.mono honestBlocks_subset_held)
  exact held_atCut_mono y hmj hm

end Relay

end Consensus.EpbsGoldilocks

end
