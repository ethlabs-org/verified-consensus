module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainInput
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The earlier read in the reader's walk domain

Let `x` be a node above the start that is compatible with every node confirmed from the start on.
Its beacon `X`, if an honest store holds it above the finalized block, has a viable head above it
(`SleepyFrom.viable_from`). If `x` is resolved, then `X` is itself viable or has a viable child of
`x`'s status (`SleepyFrom.resolved_viable_from`): each left entry above the start's height has a row
signed by an honest validator (`CertRows.left_row`), whose block is below `x` or above such a child,
so the cast-domain witness (`castWalkDomain`) applies. That gives the walk domain of an earlier read
at a later cut and at every call since its record was confirmed. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- Viability survives erasure. -/
theorem viableTree_erase' {n : Nat} {Φ : Frame n} {B : Beacon n}
    (h : B ∈ Φ.viableTree Φ.tree) :
    eraseBlock B ∈ (eraseFrame Φ).viableTree (eraseFrame Φ).tree := by
  obtain ⟨hB, hFB, W, hW, hWv, hBW⟩ := h
  exact ⟨⟨B, hB, rfl⟩, anc_erase hFB, eraseBlock W, ⟨W, hW, rfl⟩, ⟨W, hWv, rfl⟩, anc_erase hBW⟩

/-- **A resolved node compatible with every confirmation has a viable beacon or a viable child of
its status** in every honest store that holds its beacon above the finalized block. -/
theorem SleepyFrom.resolved_viable_from (sleepy : SleepyFrom r s₀) {v : V} {i j N : Nat}
    (hcut : HonestCut r v j)
    {st : Goldilocks.Store (Family.params (Reads.atCut r v i)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v i))).genesisPayload)
    (hsub : st.tree ⊆ (Reads.atCut r v j).node.fg.tree) (rows : st.CertRows (HonestRow r N))
    {X : Beacon (Fintype.card V)} (hX : X ∈ st.tree) (hFX : st.Anc st.F X) {x : Node}
    (hXr : X.root = x.root) (hres : x.status ≠ .pending)
    (hP : ∀ c, EventFrom r s₀ N c → CompatibleNodes r c x) (hbx : RunExtends r s₀.node x) :
    X ∈ st.toFrame.viableHeads ∨
      ∃ C ∈ st.toFrame.viableTree st.toFrame.tree, ChildBinds X C x.status := by
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1
  have hinj := (Store.accepted_tree _ _ _ _ hR).2.1.1
  -- a block above `x` in the run is above a child of `x`'s status in the store
  have child {E : Beacon (Fintype.card V)} (hE : E ∈ st.tree)
      (h : RunExtends r x ⟨E.root, .pending⟩) :
      ∃ C ∈ st.tree, ChildBinds X C x.status ∧ st.Anc C E := by
    have he := extends_store_of_run_valid sleepy.clean.1 sleepy.clean.2 hcut h ⟨E, hsub hE, rfl⟩
    rcases Relation.ReflTransGen.cases_head he with heq | ⟨w, edge, hrest⟩
    · exact absurd (congrArg Node.status heq) hres
    obtain ⟨B', hB', hB'r, e1 | ⟨hw, C, hC, hCr, hbind⟩⟩ := edge
    · exact absurd e1.1 hres
    obtain rfl : B' = X := hinj hB' (hsub hX) (hB'r.trans hXr.symm)
    obtain ⟨wr, ws⟩ := w
    simp only at hw hCr
    subst hw
    rw [← hCr] at hrest
    obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends hinj hC hrest
    obtain rfl : D = E := hinj hD (hsub hE) hDr
    have hCE := Store.anc_of_sub hr hR hsub hE hCD
    exact ⟨C, anc_mem_left hCE hE, hbind, hCE⟩
  obtain ⟨W, hW, -, hg, -, W', ⟨hW', -, hv⟩, hWe⟩ := castWalkDomain hr (S := Set.univ) hX hFX
    trivial (H := s₀.height)
    (sleepy.start.height_lt sleepy.clean hcut hr hsub hX hXr hbx)
    (good := fun W => W = X ∨ ∃ C ∈ st.tree, ChildBinds X C x.status ∧ st.Anc C W) (Or.inl rfl)
    (fun E hE C' hC' hET hEh hEC hlt => by
      obtain ⟨Y, hY, -, a, ha, ⟨hah, haT⟩, haG⟩ := rows.left_row hr hE hC' hEC hlt
      obtain ⟨k, hk, hsign, hon⟩ := honestRow_iff.1 haG
      obtain ⟨t, o, hs, ho, hom⟩ := signAt_released hsign
      rcases nodesComparable_iff.mp (released_row_comparable sleepy.clean sleepy.start hP hs ho hom
        (by omega) hk hon (haT.trans hET).symm) with h | h
      · rw [show x = ⟨X.root, x.status⟩ by rw [hXr]] at h
        exact Or.inl (store_anc_of_run sleepy.clean hcut hr hsub hE hX h)
      · obtain ⟨C, hC, hb, hCE⟩ := child hE h
        exact Or.inr ⟨E, hE, trivial, Or.inr ⟨C, hC, hb, hCE⟩,
          (Relation.ReflTransGen.single ⟨hX, hC, hb.1⟩).trans hCE, .refl⟩)
  obtain rfl : W' = W := (Store.accepted_tree _ _ _ _ hr).2.1.1 hW' hW (root_of_erase hWe)
  rcases hg with rfl | ⟨C, hC, hb, hCW⟩
  · exact Or.inl ⟨hX, hFX, hv⟩
  · have hFC : st.Anc st.F C := hFX.tail ⟨hX, hC, hb.1⟩
    exact Or.inr ⟨C, ⟨⟨hC, hFC⟩, Goldilocks.Anc.restrict .refl hFC, W', ⟨hW', hFC.trans hCW⟩,
      ⟨hW', hFC.trans hCW, hv⟩, Goldilocks.Anc.restrict hFC hCW⟩, hb⟩

/-- **`ReadDomainAt` in a sleepy run.** The earlier read `x` is above the start and at or below a
node confirmed from it on, so it is compatible with all of these; at the later cut `k` the finalized
block is at or below one of them, so it is at or below `x` unless it covers `x`. The store at `k`
still holds `x`'s beacon. A FULL read's payload was ready at `i`: the read is at or below the output
head, whose walk checks its own FULL tip and follows FULL edges only to children it holds. -/
theorem readDomainAt_of_sleepy (sleepy : SleepyFrom r s₀) (svc : ACService r s₀.gst r.2.horizon) :
    ReadDomainAt r s₀ := by
  have hv := sleepy.clean.1
  have hnc := sleepy.clean.2
  refine readDomainAt_iff.mpr ?_
  intro y i k hik hiR hkR x L Φ hnf
  have hi := hiR.honest
  have hk : HonestCut r y k := ⟨hkR.1, hkR.2.1⟩
  obtain ⟨-, hinjΦ, hFi, -⟩ := rawFrame_wellFormed r y i
  have hRk := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hFF := finalized_pending_runExtends hv hnc hik hk
  change ¬ RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ at hnf
  obtain ⟨c, hc, hxc⟩ := hiR.below sleepy
  have hP : ∀ z, EventFrom r s₀ k z → CompatibleNodes r z x :=
    fun z hz => sleepy.compatible_of_le svc hk hc hxc hz
  -- the beacon of `x`, above the finalized block at `k`
  obtain ⟨hFx, hxH⟩ := confirmed_spec (r := r) y i
  obtain ⟨X, hXi, hXr⟩ := root_of_extends ⟨_, hFi, rfl⟩ hFx
  have hXk := store_tree_mono_le hik hk.1 hXi.1
  obtain ⟨a, ha, hFa⟩ := sleepy.finalized_atCut hk
  have hFx := (CompatibleNodes.below sleepy.clean (hP a ha).symm hFa).resolve_left hnf
  have hFX := store_anc_of_run sleepy.clean hk hRk (fun _ h => h)
    (Store.cache_invariants _ _ _ _ hRk).1 hXk (b := x.status) (by rw [hXr]; exact hFx)
  refine ⟨X, sleepy.viable_atCut hk ⟨hXk, hFX⟩ hXr hP hiR.above, hXr, ?_⟩
  by_cases hpend : x.status = .pending
  · exact Or.inl hpend
  refine Or.inr ⟨fun hfull => ?_, sleepy.resolved_viable_from hk hRk (fun _ h => h)
    (certRows_atCut sleepy.1 sleepy.fail hk) hXk hFX hXr hpend hP hiR.above⟩
  -- FULL: ready at `i`, kept to `k`
  have hready : ReadyPayload X (Reads.atCut r y i).node.ac.holds
      (Reads.atCut r y i).node.ac.sampled id := by
    rcases hxH with hxF | hxH
    · exact absurd (by change RunExtends r (confirmedReadAtCut r y i) _; rw [hxF]; exact hFF) hnf
    by_cases hxH' : x = headReadAtCut r y i
    · have hH : x = AC.outputHead (Family.params (Reads.atCut r y i))
          (Reads.atCut r y i).node.ac (Goldilocks.Node.frame (Reads.atCut r y i).node)
          (Reads.atCut r y i).time := hxH'
      obtain ⟨B, hBv, hBr, hcase⟩ := outputHead_full_in_domain _ _ _ _ (hH ▸ hfull)
      obtain rfl : B = X := hinjΦ hBv.1 hXi (hBr.trans ((congrArg Node.root hH).symm.trans
        hXr.symm))
      rcases hcase with hp | ⟨hr, -⟩
      · exact absurd (hH ▸ hp) hpend
      · exact hr (hH ▸ hfull)
    · rcases Relation.ReflTransGen.cases_head hxH with heq | ⟨w, edge, -⟩
      · exact absurd heq hxH'
      obtain ⟨B', hB', hB'r, e1 | ⟨hw, C, hC, hCr, hbind⟩⟩ := edge
      · exact absurd e1.1 hpend
      obtain rfl : B' = X := hinjΦ hB' hXi (hB'r.trans hXr.symm)
      exact regular_full_line_ready hv hi.1 C B' hB' (Relation.ReflTransGen.single
        ⟨B', hB', rfl, Or.inr ⟨rfl, C, hC, rfl, hfull ▸ hbind⟩⟩)
  exact readyPayload_mono hready (fun e he => envelope_mono r.2 hv y hik hk.1 he)
    (fun o ho => samples_mono r.2 y hik ho)

/-- The AC call store is root-keyed and parent-closed. -/
private theorem callStore_ok (y : V) (j p : Nat) : Compat.StoreOk (fgBeforeCall r y j p) := by
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hr
  refine Compat.storeOk_iff.mpr ⟨fun ρ X hX => Goldilocks.Store.Reachable.blocks_root hr hX,
    fun C hC pr hp => ?_⟩
  rcases (hacc.2.2.2 C hC).cases_tail with hg | ⟨P, _, hP⟩
  · subst hg
    simp [Goldilocks.Params.genesisBlock] at hp
  · exact ⟨P, hP.1, Option.some.inj (hP.2.2.symm.trans hp)⟩

/-- A slotted confirmation's output is named by a block of its call store above the store's
finalized tip (the confirmation's candidate lies in the call's erased frame). -/
theorem slotted_root_in_store (hv : (epbsSystem ep V).Valid r) {y : V} {j p s : Nat}
    {c : Node} (h : SlottedConfirmation r y j p s c) :
    ∃ X ∈ (fgBeforeCall r y j p).tree, (fgBeforeCall r y j p).Anc (fgBeforeCall r y j p).F X ∧
      X.root = c.root := by
  classical
  obtain ⟨e, he, ℓ, hℓ, h⟩ := slottedConfirmation_iff.mp h
  have hframe := acCall_frame_eq_replay he hℓ
  have cand : ∃ s', Confirmation.Candidate (eraseFrame ℓ.frame) s' c := by
    rcases h with ⟨q, hq, hk, -, hsel⟩ | ⟨-, U, -, hsel⟩
    · obtain ⟨self, hr⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hℓ
      have hnr : ℓ.call ≠ .restart := by
        intro hcall
        rw [hcall] at hr
        have ht : e.acPost.tallies = e.acPre.tallies := (congrArg (fun z => z.1.tallies) hr).symm
        rw [ht, Nat.sub_self, List.take_zero] at hq
        cases hq
      obtain ⟨qs, hqs, hreg⟩ := AC.regular_step_with_frame e.acPre ℓ.frame (evtTime r j) self
        ℓ.call hnr
      have hqs' : e.acPost.tallies = qs ++ e.acPre.tallies :=
        (congrArg (fun z => z.1.tallies) hr).symm.trans hqs
      rw [hqs', List.length_append, Nat.add_sub_cancel, List.take_left] at hq
      obtain ⟨-, -, -, hqf⟩ := hreg q hq hk
      exact ⟨q.slot, hqf ▸ (Confirmation.deepest_spec hsel).1.1⟩
    · simp only [Confirmation.optimisticSelect] at hsel
      split at hsel
      · exact ⟨_, (Confirmation.deepest_spec hsel).1.1⟩
      · contradiction
  obtain ⟨s', B, hB, -, hBr, -⟩ := cand
  rw [hframe] at hB
  obtain ⟨X, ⟨hX, hFX⟩, rfl⟩ := hB
  exact ⟨X, hX, hFX, (eraseBlock_root X).symm.trans hBr⟩

/-- **The read stays in the walk domain, for reads below their record, given readiness of a FULL
record at the call.** At each AC call `(j, p)` from the selection `(j₀, q)` of the record `c` to
`k`, the call store holds `c`'s beacon (the selection's candidate, kept by the store), hence `x`'s;
its finalized block is at or below a node confirmed from the start on, and not above `x`; `x`'s
beacon and status are viable (`resolved_viable_from`); FULL payloads strictly below `c` are ready in
the call's pre-state (`armed_call_ready_below`), and a FULL read equal to the record is ready by the
premise `hready` (its sample can arrive after the selection). The domain is stated for any state
`A'` whose payload pools contain the call's pre-state's, such as the call's state after receiving
its message. The read must lie below the record (`hxc`; a read at the finalized floor above an older
record can be absent from earlier stores). -/
theorem readDomainAlong_of_sleepy_ready (sleepy : SleepyFrom r s₀)
    (svc : ACService r s₀.gst r.2.horizon) :
    ∀ y i k, i ≤ k → ReadFrom r s₀ y i → ReadyCut r y k →
      ∀ j₀ q s, j₀ < i →
        SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
      let x := confirmedReadAtCut r y i
      let c := (Reads.atCut r y i).node.ac.latestConfirmed
      RunExtends r x c →
      ∀ j, j₀ ≤ j → j < k →
        ¬ RunExtends r x ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩ →
        ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
          (eventLog r y j)[p]? = some e → (j = j₀ → q ≤ p) →
        ∀ ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j))), e.cut = .ac ℓ →
        ∀ A' : State (Fintype.card V), AC.GrowsPayload (eraseState e.acPre) A' →
          (x = c → x.status = .full → ∀ B ∈ (eraseFrame ℓ.frame).tree, B.root = x.root →
            ReadyPayload B A'.holds A'.sampled id) →
          let Φ := eraseFrame ℓ.frame
          Extends Φ ⟨Φ.F.root, .pending⟩ x ∧
            AC.domain (Family.params (Reads.atCut r y j)) A' Φ Φ.tree x := by
  have hv := sleepy.clean.1
  have hnc := sleepy.clean.2
  intro y i k hik hiR hkR j₀ q s hj₀ hsel x c hxc j hj₀j hjk hnf p e he hqp ℓ hℓ A' hA' hready Φ
  have hi := hiR.honest
  have hk : HonestCut r y k := ⟨hkR.1, hkR.2.1⟩
  have hj1 : HonestCut r y (j + 1) := honestCut_of_le hv (by omega) hk
  -- the record is confirmed from the start on, before the call's event ends
  have hcE : EventFrom r s₀ (j + 1) c := eventFrom_iff.mpr (.inr ⟨y, j₀, q, s, by omega,
    (honestCut_of_le hv (Nat.succ_le_of_lt hj₀) hi).2, hiR.record j₀ q s hj₀ hsel hxc, hsel⟩)
  have hP : ∀ {n z}, EventFrom r s₀ n z → CompatibleNodes r z x :=
    fun hz => sleepy.compatible_of_le svc hj1 hcE hxc hz
  -- the call store
  set st := fgBeforeCall r y j p with hst
  have hframe : ℓ.frame = st.toFrame := acCall_frame_eq_replay he hℓ
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hsub1 := (fgBeforeCall_tree_bounds (r := r) y j p).2
  have hsub : st.tree ⊆ HonestBlocks r := fun _ h => honestBlocks_of_cut hv hj1 (hsub1 h)
  have hFst := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  -- the record's beacon is in the call store, hence `x`'s
  obtain ⟨Xc, hXc, hXcr⟩ : ∃ Xc ∈ st.tree, Xc.root = c.root := by
    obtain ⟨X₀, hX₀, -, hX₀r⟩ := slotted_root_in_store hv hsel
    refine ⟨X₀, ?_, hX₀r⟩
    rcases Nat.lt_or_ge j₀ j with hlt | hge
    · have h1 := (fgBeforeCall_F_anc (r := r) y q hlt).1 hX₀
      exact (fgBeforeCall_tree_bounds y j p).1 h1
    · obtain rfl : j₀ = j := by omega
      exact (fgBeforeCall_mono (r := r) y j₀ (hqp rfl)).1 hX₀
  obtain ⟨X, hX, hXr⟩ := root_of_extends_left ⟨Xc, hXc, hXcr⟩
    (extends_of_run_in_store (y := y) (k := j) hv hnc (callStore_ok y j p) hsub hxc
      ⟨Xc, hXc, hXcr⟩)
  have hx : x = ⟨X.root, x.status⟩ := by rw [hXr]
  -- the call store's finalized block is below `x`
  have hFxR : RunExtends r ⟨st.F.root, .pending⟩ x := by
    obtain ⟨a, ha, hFa⟩ := sleepy.finalized_atCut hj1
    exact (runExtends_pending_of_anc (honestChildBinds hv hnc) (hsub hFst)
      ((fgBeforeCall_F_anc (r := r) y p (Nat.lt_succ_self j)).2.mono
        fun _ h => honestBlocks_of_cut hv hj1 h) .pending).trans
      ((CompatibleNodes.below sleepy.clean (hP ha).symm hFa).resolve_left hnf)
  have hFX : st.Anc st.F X := store_anc_of_run sleepy.clean hj1 hr hsub1 hFst hX (b := x.status)
    (by rw [hXr]; exact hFxR)
  have hFXc : st.Anc st.F Xc := store_anc_of_run sleepy.clean hj1 hr hsub1 hFst hXc (b := c.status)
    (by rw [hXcr]; exact hFxR.trans hxc)
  -- the erased call frame
  have hΦ : Φ = eraseFrame st.toFrame := congrArg eraseFrame hframe
  have hinjH : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    honestBlocks_root_inj sleepy.clean
  have memΦ {B : Beacon (Fintype.card V)} (hB : B ∈ st.tree) (hFB : st.Anc st.F B) :
      eraseBlock B ∈ (eraseFrame st.toFrame).tree := ⟨B, ⟨hB, hFB⟩, rfl⟩
  have rows := certRows_beforeCall sleepy.1 sleepy.fail hj1 p
  refine ⟨?_, ?_⟩
  · rw [hΦ]
    exact frame_extends_of_runExtends hinjH hr hsub
      ⟨eraseBlock st.F, memΦ hFst .refl, eraseBlock_root st.F⟩
      ⟨eraseBlock X, memΦ hX hFX, (eraseBlock_root X).trans hXr⟩ hFxR
  rw [hΦ]
  refine ⟨eraseBlock X, viableTree_erase' (sleepy.viable_from hj1 hr hsub1 rows hX hFX hXr
    (fun _ => hP) hiR.above), (eraseBlock_root X).trans hXr, ?_⟩
  by_cases hpend : x.status = .pending
  · exact Or.inl hpend
  refine Or.inr ⟨fun hfull => ?_, ?_⟩
  · -- FULL: the record itself by `hready`; strictly below it, ready in the call's pre-state
    by_cases hne : x = c
    · exact hready hne hfull (eraseBlock X) (by rw [hframe]; exact memΦ hX hFX)
        ((eraseBlock_root X).trans hXr)
    have hxcΦ : Extends (eraseFrame st.toFrame) x c :=
      frame_extends_of_runExtends hinjH hr hsub ⟨eraseBlock X, memΦ hX hFX,
        (eraseBlock_root X).trans hXr⟩ ⟨eraseBlock Xc, memΦ hXc hFXc,
        (eraseBlock_root Xc).trans hXcr⟩ hxc
    refine readyPayload_mono (armed_call_ready_below hv he hℓ (by rw [hframe]; exact hxcΦ) hne
      (eraseBlock X) (by rw [hframe]; exact memΦ hX hFX) ?_)
      (AC.growsPayload_iff.mp hA').1 (AC.growsPayload_iff.mp hA').2
    change Extends _ ⟨X.root, .full⟩ x
    rw [hXr, ← hfull]
  · exact (sleepy.resolved_viable_from hj1 hr hsub1 rows hX hFX hXr hpend (fun _ => hP)
      hiR.above).imp (fun h => ⟨X, h, rfl⟩)
      fun ⟨C, hC, hb⟩ => ⟨eraseBlock C, viableTree_erase' hC, hb⟩

/-- **`ReadDomainAlong` in a sleepy run, for reads below their record that are not a FULL
record.** At each AC call `(j, p)` from the selection `(j₀, q)` of the record `c` to `k`, the call
store holds `c`'s beacon (the selection's candidate, kept by the store), hence `x`'s; its finalized
tip is below `x` (the post-event tip is anchored and not above `x`); honest rows name blocks
comparable with `c`, so blocks on `c`'s line are viable; and FULL payloads strictly below `c` are
ready in the call's pre-state (`armed_call_ready_below`). The read must lie below the record
(`hxc`; a read at the finalized floor above an older record can be absent from earlier stores),
and must not be a FULL record (its sample can arrive after the selection). -/
theorem readDomainAlong_of_sleepy_le (sleepy : SleepyFrom r s₀)
    (svc : ACService r s₀.gst r.2.horizon) :
    ∀ y i k, i ≤ k → ReadFrom r s₀ y i → ReadyCut r y k →
      ∀ j₀ q s, j₀ < i →
        SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
      let x := confirmedReadAtCut r y i
      let c := (Reads.atCut r y i).node.ac.latestConfirmed
      RunExtends r x c → (x ≠ c ∨ x.status ≠ .full) →
      ∀ j, j₀ ≤ j → j < k →
        ¬ RunExtends r x ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩ →
        ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
          (eventLog r y j)[p]? = some e → (j = j₀ → q ≤ p) →
        ∀ ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j))), e.cut = .ac ℓ →
          let Φ := eraseFrame ℓ.frame
          Extends Φ ⟨Φ.F.root, .pending⟩ x ∧
            AC.domain (Family.params (Reads.atCut r y j)) (eraseState e.acPre) Φ Φ.tree x := by
  intro y i k hik hiR hkR j₀ q s hj₀ hsel x c hxc hres j hj₀j hjk hnf p e he hqp ℓ hℓ
  exact readDomainAlong_of_sleepy_ready sleepy svc y i k hik hiR hkR j₀ q s hj₀ hsel hxc j
    hj₀j hjk hnf p e he hqp ℓ hℓ _ (AC.GrowsPayload.refl _) fun hxc' hfull => by
      rcases hres with h | h
      · exact absurd hxc' h
      · exact absurd hfull h

/-- `readDomainAlong_of_sleepy_le` for calls strictly after the selection entry. -/
theorem readDomainAlong_of_sleepy (sleepy : SleepyFrom r s₀)
    (svc : ACService r s₀.gst r.2.horizon) :
    ∀ y i k, i ≤ k → ReadFrom r s₀ y i → ReadyCut r y k →
      ∀ j₀ q s, j₀ < i →
        SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
      let x := confirmedReadAtCut r y i
      let c := (Reads.atCut r y i).node.ac.latestConfirmed
      RunExtends r x c → (x ≠ c ∨ x.status ≠ .full) →
      ∀ j, j₀ ≤ j → j < k →
        ¬ RunExtends r x ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩ →
        ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
          (eventLog r y j)[p]? = some e → (j = j₀ → q < p) →
        ∀ ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j))), e.cut = .ac ℓ →
          let Φ := eraseFrame ℓ.frame
          Extends Φ ⟨Φ.F.root, .pending⟩ x ∧
            AC.domain (Family.params (Reads.atCut r y j)) (eraseState e.acPre) Φ Φ.tree x := by
  intro y i k hik hiR hkR j₀ q s hj₀ hsel x c hxc hres j hj₀j hjk hnf p e he hqp
  exact readDomainAlong_of_sleepy_le sleepy svc y i k hik hiR hkR j₀ q s hj₀ hsel hxc hres j
    hj₀j hjk hnf p e he fun h => (hqp h).le

end Consensus.EpbsGoldilocks

end
