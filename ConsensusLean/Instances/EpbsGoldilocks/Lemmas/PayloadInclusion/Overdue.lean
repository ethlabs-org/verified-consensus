module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Confirmed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Submitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Release
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Trace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Invented
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Model.Mempool
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.NodeInduction
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Experiment: under the rule "overdue", a waiting transaction gets in

Let an honest proposer have held a transaction for three slots. Either its block carries its own
bid, and then its payload lists the transaction; or the chain that the block extends lists it
already, and every reader of the block has that chain. -/

namespace Consensus.EpbsGoldilocks

open Model Family Wire

variable {ep : EpbsParams}

/-! ### When a node first held a transaction -/

section Local

variable {p : Model.Public}

private theorem arrivals_inv (A : List (Tx × Time)) :
    DutyInv (ep := ep) (p := p) AnyObj fun L => L.arrivals = A where
  pending _ _ _ := trivial
  step s h := by cases s <;> exact h
  own s h := by cases s <;> exact h

private theorem act_arrivals (L : Local ep p) (d : Duty) :
    (Family.act L d).1.arrivals = L.arrivals :=
  (arrivals_inv L.arrivals).act_state (fun _ h => h) rfl d fun _ _ => ⟨rfl, fun _ _ _ _ => trivial⟩

private theorem recordOwn_arrivals (L : Local ep p) (o : Object p.n) (ds) :
    (Family.recordOwn L o ds).arrivals = L.arrivals :=
  (arrivals_inv L.arrivals).toLocalInv.recordAny (o := o) (ds := ds) rfl

private theorem mem_noteArrivals_of_mem (t : Time) (tx : List Tx) :
    ∀ (A : List (Tx × Time)) {e}, e ∈ A → e ∈ noteArrivals A t tx := by
  unfold noteArrivals
  induction tx with
  | nil => exact fun _ _ h => h
  | cons x tx ih =>
    intro A e h
    refine ih _ ?_
    dsimp only
    split
    · exact h
    · exact List.mem_cons_of_mem _ h

private theorem of_mem_noteArrivals (t : Time) (tx : List Tx) :
    ∀ (A : List (Tx × Time)) {e}, e ∈ noteArrivals A t tx → e ∈ A ∨ e.2 = t := by
  unfold noteArrivals
  induction tx with
  | nil => exact fun _ _ h => .inl h
  | cons x tx ih =>
    intro A e h
    rcases ih _ h with h | h
    · dsimp only at h
      split at h
      · exact .inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr rfl
        · exact .inl h
    · exact .inr h

private theorem noteArrivals_noted (t : Time) (tx : List Tx) :
    ∀ (A : List (Tx × Time)) {x}, x ∈ tx → ∃ e ∈ noteArrivals A t tx, e.1 = x := by
  induction tx with
  | nil => intro _ _ h; cases h
  | cons y tx ih =>
    intro A x h
    rcases List.mem_cons.mp h with rfl | h
    · by_cases hA : ∃ e ∈ A, e.1 = x
      · obtain ⟨e, he, hx⟩ := hA
        exact ⟨e, mem_noteArrivals_of_mem t (x :: tx) A he, hx⟩
      · refine ⟨(x, t), ?_, rfl⟩
        change (x, t) ∈ noteArrivals (if ∃ e ∈ A, e.1 = x then A else (x, t) :: A) t tx
        rw [ite_eq_right hA]
        exact mem_noteArrivals_of_mem t tx _ List.mem_cons_self
    · exact ih _ h

end Local

section Path

variable {n : Nat}

/-- Every entry of a path is at most as late as the block of its tip, and no entry is PENDING if the
tip is not. -/
private theorem collect_spec {xs : List (Beacon n)}
    (ux : ∀ B ∈ xs, ∀ C ∈ xs, B.root = C.root → B = C) : ∀ (k : Nat) (a : Node),
    ∀ q ∈ refinedPath.collect xs k a, (a.status ≠ .pending → q.2 ≠ .pending) ∧
      ∀ A ∈ xs, A.root = a.root → q.1.slot ≤ A.slot := by
  intro k
  induction k with
  | zero => intro a q hq; simp [refinedPath.collect] at hq
  | succ k ih =>
    intro a q hq
    simp only [refinedPath.collect] at hq
    split at hq
    · cases hq
    rename_i B hB
    have hBr : B.root = a.root := by simpa using List.find?_some hB
    have hBm := List.mem_of_find?_eq_some hB
    rcases List.mem_append.mp hq with hq | hq
    · split at hq
      · cases hq
      rename_i C hC
      obtain ⟨p, hp, hC⟩ := Option.bind_eq_some_iff.mp hC
      have ht := List.find?_some hC
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
      obtain ⟨h1, h2⟩ := ih _ q hq
      refine ⟨fun _ => h1 (by dsimp only; split <;> simp), fun A hA hAr => ?_⟩
      obtain rfl := ux A hA B hBm (hAr.trans hBr.symm)
      exact (h2 C (List.mem_of_find?_eq_some hC) rfl).trans ht.2.le
    · obtain rfl := List.mem_singleton.mp hq
      exact ⟨id, fun A hA hAr => (ux A hA B hBm (hAr.trans hBr.symm)) ▸ le_rfl⟩

end Path

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A chain below a confirmed read is part of the reader's confirmed chain**, entry by entry. -/
private theorem path_sub_chain (hclean : CleanRun r) {v w : V} {i k : Nat}
    (hi : HonestCut r v i) (hk : HonestCut r w k) {a : Node} {A : Beacon (Fintype.card V)}
    (hA : A ∈ (Reads.atCut r v i).node.fg.tree) (hAr : A.root = a.root) (ha : a.status ≠ .pending)
    (h : RunExtends r a (confirmedReadAtCut r w k)) {q}
    (hq : q ∈ refinedPath ((Reads.atCut r v i).node.ac.blocks.map Prod.fst) a) :
    q ∈ Family.chain (Reads.atCut r w k) .confirmed ∧ q.1.slot ≤ A.slot := by
  have hv := hclean.1
  have hinj := honestBlocks_root_inj hclean
  obtain ⟨Y, hY, hYr⟩ := confirmed_root (r := r) w k
  obtain ⟨he, X, hX, hXr⟩ := extends_store_of_run hclean hk
    ⟨eraseBlock Y, storeFrame_tree (r := r) w k ▸ ⟨Y, hY.1, rfl⟩, hYr⟩ h
  obtain ⟨Q, hQ, rfl⟩ := storeFrame_tree (r := r) w k ▸ hX
  obtain rfl : eraseBlock Q = A := hinj (store_honest_erased hv hk hQ).1
    (honestBlocks_of_cut hv hi hA) (hXr.trans hAr.symm)
  have hxv := (Family.store_header_retained r v i _).mp hA
  have hxw := eraseBlock_mem_retained r w k hQ
  have common : ∀ B ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst,
      B ∈ (Reads.atCut r w k).node.ac.blocks.map Prod.fst → ∀ p, B.parent = some p →
      ∃ C ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst,
        C ∈ (Reads.atCut r w k).node.ac.blocks.map Prod.fst ∧ C.root = p ∧ C.slot < B.slot := by
    intro B hBv hBw p hp
    obtain ⟨P, hP, hPr, hPlt⟩ := retained_parent r v i hBv hp
    obtain ⟨R, hR, hRr, -⟩ := retained_parent r w k hBw hp
    have hP' := store_honest_erased hv hi hP
    have hR' := store_honest_erased hv hk hR
    have hPR : P = R := by
      have := hinj hP'.1 hR'.1
        (show (eraseBlock P).root = (eraseBlock R).root from hPr.trans hRr.symm)
      rwa [hP'.2, hR'.2] at this
    subst hPR
    exact ⟨eraseBlock P, eraseBlock_mem_retained r v i hP, eraseBlock_mem_retained r w k hR,
      (show (eraseBlock P).root = p from hPr), (show (eraseBlock P).slot < B.slot from hPlt)⟩
  have hpre := compare_retained_paths r v w i k hxv hxw hXr common
    (storeFrame_eq (r := r) w k ▸ he)
    (fun q : Beacon (Fintype.card V) × Status => if q.2 = .pending then [] else [q])
    (fun B s => by simp)
  obtain ⟨h1, h2⟩ := collect_spec (Family.retained_headers r v i).2 _ a q hq
  refine ⟨?_, h2 _ hxv hAr⟩
  have hm := hpre.subset (List.mem_flatMap.mpr ⟨q, hq, by
    rw [ite_eq_right (h1 ha)]; exact List.mem_singleton_self _⟩)
  obtain ⟨q', hq', hqq⟩ := List.mem_flatMap.mp hm
  split at hqq
  · cases hqq
  · exact List.mem_singleton.mp hqq ▸ hq'

/-! ### The state that the proposal reads -/

private theorem erase_blocks {p : Model.Public} {L : Local ep p} (h : Headers L) :
    (eraseState L.node.ac).blocks = L.node.ac.blocks := by
  refine (List.map_congr_left fun e he => ?_).trans (List.map_id _)
  obtain ⟨-, -, D, -, hD⟩ := (headers_iff L).mp h e he
  exact Prod.ext (show eraseBlock e.1 = e.1 by rw [← hD]; exact eraseBlock_idem D) rfl

/-- The tick duty at a slot start leaves the blocks, the store and the key alone. -/
private theorem tick_start_fields (hv : (epbsSystem ep V).Valid r) (k : Nat) (y : V) (s : Nat) :
    let nd := r.2.stateBefore k y
    let L := (r.2.dutyStep y ⟨(protoOf (epbsFamily ep) r.1).clock nd.st (4 * r.1.ΔAC * s)
      (mempool r.2.inbox y (4 * r.1.ΔAC * s)), nd.seen⟩ (.tick (4 * r.1.ΔAC * s))).1.st
    L.node.ac.blocks = nd.st.node.ac.blocks ∧ L.node.fg = nd.st.node.fg ∧ L.key = nd.st.key := by
  classical
  intro nd
  let t : Time := 4 * r.1.ΔAC * s
  let P := (protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox y t)
  let Q := fun U : Local ep (pubOf r.1) => U.node.ac.blocks = nd.st.node.ac.blocks ∧
    U.node.fg = nd.st.node.fg ∧ U.key = nd.st.key ∧ U.atTick = true
  suffices H : Q (r.2.dutyStep y ⟨P, nd.seen⟩ (.tick t)).1.st from ⟨H.1, H.2.1, H.2.2.1⟩
  have hem := AC.tick_slotStart (sp := params P) (eraseState P.node.ac)
    (eraseFrame (Goldilocks.Node.frame P.node)) (t := t) P.key
    (by rw [show (params P).slot t = s from slot_at_start r P s]; rfl)
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  split
  swap
  · exact ⟨rfl, rfl, rfl, rfl⟩
  refine releaseAll_invariant (P := protoOf (epbsFamily ep) r.1) Q _ _ _ _ ?_ ?_
  · intro L o ds ho hL
    obtain ⟨m, parts, hc, -, -, rfl⟩ := r.2.mem_signedCandidate_msgs.mp
      (releaseAll_subset (P := protoOf (epbsFamily ep) r.1) _ _ _ _ _ ho)
    rcases List.mem_append.mp hc with hc | hc
    · change (m, parts) ∈ P.outbox ++ _ at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact absurd hc (by
          rw [show P.outbox = [] from outbox_nil_atCut r hv y k]
          intro h; cases h)
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
        change (m, parts) ∈ List.map _ (AC.tick (params P) (eraseState P.node.ac)
          (eraseFrame (Goldilocks.Node.frame P.node)) t P.key).2 at hc
        rw [hem] at hc; cases hc
    obtain ⟨f, -, hf⟩ := List.mem_map.mp hc
    obtain ⟨tm, hf'⟩ := forwardCandidate_msg f
    have hfw : ∀ a, Forwarding (Obj.mk a m parts) := fun _ =>
      ⟨tm, hf'.imp ((congrArg Prod.fst hf).symm.trans) fun ⟨a, ha⟩ =>
        ⟨a, (congrArg Prod.fst hf).symm.trans ha⟩⟩
    have hat : L.atTick = true := hL.2.2.2
    change Q (Family.recordOwn L _ ds)
    rw (config := {transparency := .default}) [Family.recordOwn_of_atTick hat]
    unfold Family.ingest
    rw (config := {transparency := .default}) [ite_eq_left (hfw _)]
    unfold Family.release
    dsimp only
    split <;> exact hL
  · change Q (Family.act P (.tick t)).1
    simp only [Family.act, publish, transition, Goldilocks.Node.acCall]
    have heq : ((epbsAC (params P)).step P.key P.node.ac (Goldilocks.Node.frame P.node) t
        .tick).1 = eraseState P.node.ac := congrArg Prod.fst hem
    rw (config := {transparency := .default}) [heq]
    exact ⟨erase_blocks (L := nd.st) (headers_atCut r y k), rfl, rfl, rfl⟩

/-- **A node awake when it holds a transaction has noted it by then.** -/
private theorem noted (hv : (epbsSystem ep V).Valid r) (v : V) (j : Nat) :
    (∀ e ∈ (Reads.atCut r v j).arrivals, ∃ k < j, r.2.events[k]? = some (.tick v e.2)) ∧
      ∀ k τ x, k < j → r.2.events[k]? = some (.tick v τ) → x ∈ mempool r.2.inbox v τ →
        ∃ e ∈ (Reads.atCut r v j).arrivals, e.1 = x ∧ e.2 ≤ τ := by
  have time {k : Nat} {e} (he : r.2.events[k]? = some e) : evtTime r k = e.time := by
    simp only [evtTime, Model.Run.cutTime, he]
  refine r.2.node_induction v (Q := fun j nd =>
    (∀ e ∈ nd.st.arrivals, ∃ k < j, r.2.events[k]? = some (.tick v e.2)) ∧
      ∀ k τ x, k < j → r.2.events[k]? = some (.tick v τ) → x ∈ mempool r.2.inbox v τ →
        ∃ e ∈ nd.st.arrivals, e.1 = x ∧ e.2 ≤ τ)
    ?_ (fun i nd hne h => ?_)
    (fun i t he h => ?_) (fun i o t he h => ?_) (fun i t he h => ?_) j
  · exact ⟨fun _ he => absurd he List.not_mem_nil, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · refine ⟨fun e he => ?_, fun k τ x hk hev hx => ?_⟩
    · obtain ⟨k, hk, hev⟩ := h.1 e he
      exact ⟨k, hk.trans (Nat.lt_succ_self _), hev⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact h.2 k τ x hk hev hx
      · exact absurd rfl (hne _ hev)
  · have ha : (r.2.tick (r.2.stateBefore i v) v t).1.st.arrivals =
        noteArrivals (r.2.stateBefore i v).st.arrivals t (mempool r.2.inbox v t) :=
      r.2.tick_invariant (fun U : Local ep (pubOf r.1) => U.arrivals =
        noteArrivals (r.2.stateBefore i v).st.arrivals t (mempool r.2.inbox v t)) _ _ _
        (fun U d _ hU => (act_arrivals U d).trans hU)
        (fun U o hs _ hU => (recordOwn_arrivals U o hs).trans hU) rfl
    rw [ha]
    refine ⟨fun e hm => ?_, fun k τ x hk hev hx => ?_⟩
    · rcases of_mem_noteArrivals t _ _ hm with hm | hm
      · obtain ⟨k, hk, hev⟩ := h.1 e hm
        exact ⟨k, hk.trans (Nat.lt_succ_self _), hev⟩
      · exact ⟨i, Nat.lt_succ_self _, hm ▸ he⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · obtain ⟨e, hm, h1, h2⟩ := h.2 k τ x hk hev hx
        exact ⟨e, mem_noteArrivals_of_mem t _ _ hm, h1, h2⟩
      · obtain rfl : t = τ := by have := he.symm.trans hev; cases this; rfl
        obtain ⟨e, hm, h1⟩ := noteArrivals_noted t _ (r.2.stateBefore k v).st.arrivals hx
        refine ⟨e, hm, h1, ?_⟩
        rcases of_mem_noteArrivals t _ _ hm with hm | hm
        · obtain ⟨k', hk', hev'⟩ := h.1 e hm
          have := evtTime_mono hv hk'.le (List.getElem?_eq_some_iff.mp he).1
          rwa [time hev', time he] at this
        · exact hm.le
  · have ha : (r.2.deliver (r.2.stateBefore i v) v o t).1.st.arrivals =
        (r.2.stateBefore i v).st.arrivals :=
      r.2.deliver_invariant (fun U : Local ep (pubOf r.1) => U.arrivals =
        (r.2.stateBefore i v).st.arrivals) _ _ _ _
        (fun U d _ hU => (act_arrivals U d).trans hU)
        (fun U o hs _ hU => (recordOwn_arrivals U o hs).trans hU) rfl
    rw [ha]
    refine ⟨fun e hm => ?_, fun k τ x hk hev hx => ?_⟩
    · obtain ⟨k, hk, hev⟩ := h.1 e hm
      exact ⟨k, hk.trans (Nat.lt_succ_self _), hev⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact h.2 k τ x hk hev hx
      · cases he.symm.trans hev
  · refine ⟨fun e hm => ?_, fun k τ x hk hev hx => ?_⟩
    · obtain ⟨k, hk, hev⟩ := h.1 e hm
      exact ⟨k, hk.trans (Nat.lt_succ_self _), hev⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact h.2 k τ x hk hev hx
      · cases he.symm.trans hev

/-! ### The two cases -/

/-- The entry `q` of a chain lists `x`, by its input or by its payload. -/
def EntryLists {n : Nat} (q : Beacon n × Status) (x : Tx) : Prop :=
  q.1.slot ≠ 0 ∧ (x ∈ Blocks.decodeTxs q.1.input ∨
    q.2 = .full ∧ x ∈ Blocks.decodeTxs q.1.acPayload.bid.digest)

/-- **An honest proposer that has held `x` for three slots builds its own payload, or extends a
chain that lists `x`.** -/
private theorem own_or_listed (hclean : CleanRun r) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hpos : 0 < B.slot) (hh : 4 * r.1.ΔAC * B.slot ≤ r.2.horizon)
    {x : Tx} {τ : Time} (h0 : 0 ≤ τ) (hτ : τ + 12 * r.1.ΔAC ≤ 4 * r.1.ΔAC * B.slot)
    (haw : r.1.awake (r.2.key B.proposer) τ = true)
    (hx : x ∈ mempool r.2.inbox (r.2.key B.proposer) τ) :
    let v := r.2.key B.proposer
    B.acPayload.bid.builder = B.proposer ∨
      ∃ a A, HonestCut r v i ∧ A ∈ (Reads.atCut r v i).node.fg.tree ∧ A.root = a.root ∧
        a.status ≠ .pending ∧ A.slot < B.slot ∧ RunExtends r a ⟨B.root, .pending⟩ ∧
        ∃ q ∈ refinedPath ((Reads.atCut r v i).node.ac.blocks.map Prod.fst) a, EntryLists q x := by
  classical
  intro v
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hinj := honestBlocks_root_inj hclean
  obtain ⟨htick, o, ho, it, hm, ha, hBi⟩ := hB.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp htick).1
  have hti : evtTime r i = 4 * r.1.ΔAC * B.slot := by
    simp only [evtTime, Model.Run.cutTime, htick]; rfl
  have hcut1 : HonestCut r v (i + 1) := ⟨hil, fun hf => hB.2
    (r.2.faultyAt_mono (by
      change evtTime r i ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC; rw [hti]; linarith) hf)⟩
  have hcut : HonestCut r v i := honestCut_of_le hv (Nat.le_succ i) hcut1
  -- the tick at `τ` comes before the proposal
  obtain ⟨k, hk, hkt⟩ : ∃ k < i, r.2.events[k]? = some (.tick v τ) := by
    have hle : τ ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC := by linarith
    obtain ⟨k, hk, he⟩ := List.getElem_of_mem (hv.tick_total v τ h0 (by linarith)
      (fun hf => hB.2 (r.2.faultyAt_mono hle hf)) haw)
    have he' := (List.getElem?_eq_getElem hk).trans (congrArg some he)
    refine ⟨k, not_le.mp fun hik => ?_, he'⟩
    have := evtTime_mono hv hik hk
    rw [hti, show evtTime r k = τ by simp only [evtTime, Model.Run.cutTime, he']; rfl] at this
    linarith
  obtain ⟨htime, ⟨args, hmem, -⟩, -, -, reach⟩ :=
    released_item_propose_read (r := r) hpos htick ho hm
  have harr := reach (fun U => ∃ e ∈ U.arrivals, e.1 = x ∧ e.2 ≤ τ)
    (fun U d ⟨e, he, h⟩ => ⟨e, act_arrivals U d ▸ he, h⟩)
    (fun U o ds ⟨e, he, h⟩ => ⟨e, recordOwn_arrivals U o ds ▸ he, h⟩)
    (fun U u tx ⟨e, he, h⟩ => ⟨e, mem_noteArrivals_of_mem u tx _ he, h⟩)
    ((noted hv v i).2 k τ x hk hkt hx)
  have hfld := tick_start_fields hv i v B.slot
  dsimp only at hfld
  generalize hL : (r.2.dutyStep v ⟨(protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st
    (4 * r.1.ΔAC * B.slot) (mempool r.2.inbox v (4 * r.1.ΔAC * B.slot)),
    (r.2.stateBefore i v).seen⟩ (.tick (4 * r.1.ΔAC * B.slot))).1.st = L at htime hmem harr hfld
  obtain ⟨hbl, hfg, hkey⟩ := hfld
  obtain ⟨e, he, rfl, heτ⟩ := harr
  have hkB : L.key = B.proposer := hkey.trans
    ((atCut_key r v i).trans (r.2.key.symm_apply_apply _))
  simp only [Family.act] at hmem
  split at hmem
  · cases hmem
  rename_i d h hp
  obtain rfl := Model.Msg.item.inj (Prod.mk.inj (List.mem_singleton.mp hmem)).1
  have hpar : B.parent = some d.head.root := (congrArg Goldilocks.Block.parent hBi).trans (by
    change some (parentRoot ep.genesisRoot (parentRef ep.genesisRoot d.head.root)) = _
    rw [FGProjection.Calls.parentRoot_parentRef])
  have hpp : B.acPayload.parentPayload = h.parentPayload :=
    congrArg (fun C : Beacon (Fintype.card V) => C.acPayload.parentPayload) hBi
  have hbid : B.acPayload.bid = chosenBid L B.slot d.head.root h :=
    congrArg (fun C : Beacon (Fintype.card V) => C.acPayload.bid) hBi
  by_cases hO : Overdue L ⟨d.head.root, if h.parentPayload.isSome then .full else .empty⟩
  · left
    have hc : chosenBid L B.slot d.head.root h = ⟨B.slot, L.key, L.node.ac.input, 0⟩ := by
      unfold Family.chosenBid; exact ite_eq_left hO
    rw [hbid, hc]
    exact hkB
  right
  -- the parent block is in the proposer's store
  have hFt : (Reads.atCut r v i).node.fg.F ∈ (Reads.atCut r v i).node.fg.tree :=
    (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1).1
  have hfg' : L.node.fg = (Reads.atCut r v i).node.fg := hfg
  have hstore {Q : Beacon (Fintype.card V)} (hQ : Q ∈ L.node.fg.tree) :
      eraseBlock Q ∈ HonestBlocks r ∧ eraseBlock Q = Q :=
    store_honest_erased hv hcut (hfg' ▸ hQ)
  obtain ⟨-, -, hmemh, hreadyh⟩ := AC.proposal_parent_ready (params L) (eraseState L.node.ac)
    (eraseFrame (Goldilocks.Node.frame L.node)) L.time (by
      rintro _ ⟨Q, hQ, rfl⟩ _ ⟨R, hR, rfl⟩ hr
      exact hinj (hstore hQ.1).1 (hstore hR.1).1 hr) (Prod.ext rfl hp)
  have hA : d.head ∈ (Reads.atCut r v i).node.fg.tree := by
    rcases hmemh with ⟨Q, hQ, hQe⟩ | hF
    · rw [show d.head = Q from hQe.symm.trans (hstore hQ.1).2, ← hfg']; exact hQ.1
    · have hF' : L.node.fg.F ∈ L.node.fg.tree := by rw [hfg']; exact hFt
      rw [show d.head = L.node.fg.F from hF.trans (hstore hF').2, hfg']; exact hFt
  have hAH := honestBlocks_of_cut hv hcut hA
  have hBt := proposal_held_after hv hclean.2 hB hpos
  have hBH := honestBlocks_of_cut hv hcut1 hBt
  have hslot : d.head.slot < B.slot := by
    obtain ⟨C, hC, hCr, hlt⟩ := retained_parent r v (i + 1)
      ((Family.store_header_retained r v (i + 1) B).mp hBt) hpar
    rwa [hinj (honestBlocks_of_cut hv hcut1 hC) hAH hCr] at hlt
  refine ⟨⟨d.head.root, if h.parentPayload.isSome then .full else .empty⟩, d.head, hcut, hA, rfl,
    by dsimp only; split <;> simp, hslot, ?_, ?_⟩
  · refine ⟨B, hBH, .single ⟨d.head, hAH, rfl, .inr ⟨rfl, B, hBH, rfl, hpar, hslot, ?_⟩⟩⟩
    cases hq : h.parentPayload with
    | none => exact hpp.trans hq
    | some q => exact (hpp.trans hq).trans (congrArg some (hreadyh q hq).2.2)
  · by_contra hn
    refine hO ⟨e, he, by
      rw [htime]
      exact (show e.2 + 12 * r.1.ΔAC ≤ 4 * r.1.ΔAC * B.slot by linarith), fun q hq hq0 => ?_⟩
    rw [hbl] at hq
    exact ⟨fun hi => hn ⟨q, hq, hq0, .inl hi⟩, fun hf hd => hn ⟨q, hq, hq0, .inr ⟨hf, hd⟩⟩⟩

omit [Fintype V] [DecidableEq V] in
private theorem mempool_mono {inbox : V → Time → List Tx} {v : V} {τ t : Time} (h0 : 0 ≤ τ)
    (h : τ ≤ t) {x : Tx} (hx : x ∈ mempool inbox v τ) : x ∈ mempool inbox v t := by
  unfold mempool at hx ⊢
  rw [ite_eq_right (not_lt.mpr h0)] at hx
  rw [ite_eq_right (not_lt.mpr (h0.trans h))]
  obtain ⟨k, hk, hm⟩ := List.mem_flatMap.mp hx
  have hle : τ.toNat ≤ t.toNat := Int.toNat_le_toNat h
  obtain ⟨m, hm', rfl⟩ : ∃ m ∈ List.range (τ.toNat + 1), k = (m : Time) := by simpa using hk
  have := List.mem_range.mp hm'
  exact List.mem_flatMap.mpr ⟨m, by simp; omega, hm⟩

/-- **Under the rule "overdue", every ready proposer gets a waiting transaction in.** Let the
proposer of `B` be ready at the slot start and honest one delay later, and have held `x` for three
slots, since a time `τ` at which it was awake. Then one of these holds.

* `B` carries its proposer's own bid. With a good payload committee, every ready confirmed ledger
  from ten delays after the slot start on lists `x` in a payload.
* Every ready confirmed ledger from six delays after the slot start on has an entry earlier than `B`
  that lists `x`. This needs no payload committee. -/
theorem overdue_included (hr : SleepyReadInputs ep V) {st : Start} (sleepy : SleepyFrom r st)
    (svc : ACService r st.gst r.2.horizon) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) (hs : st.slot < B.slot)
    (hready : ReadyRead ep r (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot + r.1.ΔAC))
    {x : Tx} {τ : Time} (h0 : 0 ≤ τ) (hτ : τ + 12 * r.1.ΔAC ≤ 4 * r.1.ΔAC * B.slot)
    (haw : r.1.awake (r.2.key B.proposer) τ = true)
    (hx : x ∈ mempool r.2.inbox (r.2.key B.proposer) τ) :
    (B.acPayload.bid.builder = B.proposer ∧ (PayloadCommittee r B.slot →
      ∀ y u, 4 * r.1.ΔAC * B.slot + 10 * r.1.ΔAC ≤ u → ReadyRead ep r y u →
        PayloadLists r .confirmed y u x)) ∨
    ∀ y u, 4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC ≤ u → ReadyRead ep r y u →
      ∃ q : Beacon (Fintype.card V) × Status, OnChain ep r .confirmed y u q.1 q.2 ∧
        q.1.slot < B.slot ∧ EntryLists q x := by
  have hclean := sleepy.clean
  have hΔ := r.1.ΔAC_pos
  have hpos := proposed_slot_pos hB
  rcases own_or_listed hclean ⟨hB, hhold⟩ hpos hready.2.1 h0 hτ haw hx with
    hown | ⟨a, A, hcut, hA, hAr, ha, hlt, hext, q, hq, hql⟩
  · refine .inl ⟨hown, fun hc y u hu hy => ?_⟩
    obtain ⟨-, P, hP, -⟩ := ownEnvelope_sent hclean.1 hclean.2 ⟨hB, hhold⟩ hpos hown
    refine payload_lists_confirmed hclean hB hy
      (payload_confirmed_from hr sleepy svc hB hs hready hhold hown hc hu hy) hP ?_
    rw [show P.payload = _ from hP.2.2.2.trans (own_digest hB hown), Blocks.decode_encodeTxs]
    exact mempool_mono h0 (by linarith) hx
  · refine .inr fun y u hu hy => ?_
    have hte := proposed_time hB
    have hconf := heldProposalCoverage hr sleepy svc hB hs (by rw [hte]; exact hready)
      (by rw [hte]; exact hhold) (by rw [hte]; exact hu) hy
    obtain ⟨h1, h2⟩ := path_sub_chain hclean hcut (honestCut_endCut hclean.1 hy.1 hy.2.2.1) hA hAr
      ha (hext.trans hconf) hq
    exact ⟨q, h1, h2.trans_lt hlt, hql⟩

/-- **A ready proposer has held in time what was submitted three slots and one delay before**: it is
awake for nineteen delays before its slot start. -/
theorem held_three_slots {g s t : Time} {x : Tx} {v : V}
    (hsync : ((epbsSystem ep V).log r).PSync r.2.point g) (hx : r.2.point.SubmittedToSome x s)
    (hg : g ≤ s) (hs : s + 13 * r.1.ΔAC < t) (hready : ReadyRead ep r v t) :
    0 ≤ t - 12 * r.1.ΔAC ∧ r.1.awake v (t - 12 * r.1.ΔAC) = true ∧
      x ∈ mempool r.2.inbox v (t - 12 * r.1.ΔAC) := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨u, τ, hτ0, hτ, hu, hwu, hm⟩ := hx
  have hs0 : 0 ≤ s := hτ0.trans hτ
  let a := max s (max 0 (t - (epbsSystem ep V).cDur (epbsContract ep) r - 1))
  have hd : a + r.1.ΔAC - 1 < t - 12 * r.1.ΔAC := by
    change max s (max 0 (t - 19 * r.1.ΔAC - 1)) + r.1.ΔAC - 1 < _
    rcases max_choice s (max 0 (t - 19 * r.1.ΔAC - 1)) with h | h <;> rw [h]
    · linarith
    · rcases max_choice 0 (t - 19 * r.1.ΔAC - 1) with h | h <;> rw [h] <;> linarith
  have hdt : a + r.1.ΔAC - 1 ≤ t := by linarith
  have hnet := hsync.txs u x τ hτ0 hu hwu hm v a (hτ.trans (le_max_left _ _))
  change max a g + r.1.ΔAC - 1 ≤ r.2.horizon → _ at hnet
  have hga : g ≤ a := hg.trans (le_max_left _ _)
  simp only [max_eq_left hga] at hnet
  refine ⟨by linarith, hready.2.2.2 _ (max_le (by linarith) ?_) (by linarith),
    r.2.txHeld_mem_mempool (hnet (hdt.trans hready.2.1) (hdt.trans hready.2.1)
      (fun hf => hready.2.2.1 (r.2.point.faultyAt_mono hdt hf))
      (fun w hw hwd => hready.2.2.2 w ((le_max_right _ _).trans hw) (hwd.trans hdt))) hd⟩
  change t - 19 * r.1.ΔAC - 1 ≤ _
  linarith

end Run

end Consensus.EpbsGoldilocks

end
