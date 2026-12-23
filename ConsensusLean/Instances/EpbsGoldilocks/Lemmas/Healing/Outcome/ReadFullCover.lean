module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadFullAnchor
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Model.Laws
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ReadLaterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # An optimistic writer's three-quarter set covers a later read of its own slot

An honest node `y` that optimistically selected `w` at event `e` (slot `m`) counted three quarters
of the committee as actual signers above `w` (`optimistic_quorum_at_call`). At a later cut `k` of
`y` with no restart in between, each such signer's ballot is still in `y`'s pool, and its target
block, receipts and envelope are still held, so it is held and supported in `y`'s full slot-`m`
view over the cut's frame, above `⟨X, FULL⟩` for any `X` of that frame with `⟨X, FULL⟩ ⪯ w`.
Equivocators among them are not horizon-honest, fewer than half of the committee, so the set is a
carried cover of the committee (`optimistic_cover_at_read`), the input of
`outputHead_full_of_cover` when the read's latest view is the slot-`m` batch. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- **The optimistic writer's three-quarter set is a carried cover at a later read of its
own node.** -/
theorem optimistic_cover_at_read (clean : CleanRun r) {y : V} {e p k : Nat} (hek : e < k)
    (hk : HonestCut r y k) (hye : r.2.point.HonestAt y (r.2.cutTime (e + 1)))
    (hno : ∀ j', e < j' → j' < k → ∀ w, r.2.events[j']? ≠ some (.restart y w))
    {en : LogEntry (params (Reads.atCut r y e))}
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y e)))} {U : State (Fintype.card V)}
    (he : (eventLog r y e)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hU : OptimisticInput en ℓ (evtTime r e) U) {w : Node}
    (hsel : let sp := params (Reads.atCut r y e)
      let t := evtTime r e
      Confirmation.optimisticSelect sp (eraseFrame ℓ.frame) t (AC.joined sp U t)
        (AC.veto sp U (eraseFrame ℓ.frame) t) (U.headView (eraseFrame ℓ.frame) (sp.slot t) ⊤)
        = some w)
    {X : Beacon (Fintype.card V)} (hxw : RunExtends r ⟨X.root, .full⟩ w)
    (hX : X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree)
    (hhalf : 2 * ((r.2.sel (.c1 ((params (Reads.atCut r y e)).slot (evtTime r e)))).filter
      fun i => ¬ r.2.point.HonestAt (r.2.key i) r.2.horizon).card <
        min (Fintype.card V) ep.headSeats) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let m := (params (Reads.atCut r y e)).slot (evtTime r e)
    let W := L.node.ac.headView Φ m ⊤
    ∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ W.participants ⊆ K ∧
      (∀ i ∈ S, 1 < (W.held.filter fun v => v.signer = i).card ∨
        ∃ v ∈ W.held, v.signer = i ∧ v ∈ W.support ∧ Extends Φ ⟨X.root, .full⟩ v.target) ∧
      K.card + (S.filter fun i => 1 < (W.held.filter fun v => v.signer = i).card).card <
        2 * S.card := by
  intro L Φ m W
  have hv := clean.1
  have hel : e < r.2.events.length :=
    (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  obtain ⟨q', hq', -, hk', -, -, hqs, -, -, hquo⟩ := optimistic_quorum_at_call hv he hc hU hsel
  set S := Confirmation.actual q'.frame {q'.heads with held := q'.heads.support} w
  let K := r.2.sel (.c1 m)
  have hopt := AC.optTally_iff.mp (optimistic_event hv y hq' hk')
  have hrec := (optReceipts_iff _ _ _).mp (optimistic_tally_receipts r hv hq') hk'
  have hno' : ∀ j', e + 1 ≤ j' → j' < k → ∀ w, r.2.events[j']? ≠ some (.restart y w) :=
    fun j' h1 h2 => hno j' (by omega) h2
  have hhor : r.2.cutTime k ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon k hk.1
  have hsubk := store_subset_honestBlocks hv hk.1 hk.2
  -- a block entry of the writer's pool, erased or not, is in the reader's
  have persist {B : Beacon (Fintype.card V)} {u : Time}
      (h : (B, u) ∈ (Reads.atCut r y (e + 1)).node.ac.blocks ∨
        (eraseBlock B, u) ∈ (Reads.atCut r y (e + 1)).node.ac.blocks) :
      ∃ B', (B', u) ∈ L.node.ac.blocks ∧ B'.root = B.root ∧
        ∀ E : Envelope (Fintype.card V), E.Binds B id → E.Binds B' id :=
    h.elim (fun h => ⟨B, Family.blocks_persist hv y (Nat.succ_le_of_lt hek) h, rfl, fun _ h => h⟩)
      fun h => ⟨_, Family.blocks_persist hv y (Nat.succ_le_of_lt hek) h, rfl, fun _ h => h⟩
  have hsube := store_subset_honestBlocks hv (Nat.succ_le_of_lt hel) hye
  -- each actual signer's ballot is held and supported at the read, above `⟨X, FULL⟩`
  have good : ∀ i ∈ S, ∃ v ∈ W.held, v.signer = i ∧ v ∈ W.support ∧
      Extends Φ ⟨X.root, .full⟩ v.target ∧ ∃ u, (v, u) ∈ (Reads.atCut r y (e + 1)).node.ac.heads ∧
        v.slot = m := by
    intro i hi
    obtain ⟨b, hb, rfl, hwb, -⟩ := Compat.mem_actual hi
    change b ∈ q'.heads.support at hb
    obtain ⟨u, hu, hbs⟩ := hopt.2.2 b hb
    have hbm : b.slot = m := hbs.trans hqs
    have hbk := Family.heads_persist hv y (Nat.succ_le_of_lt hek) hno' _ hu
    obtain ⟨⟨B₁, hB₁, hB₁r, hB₁s, hB₁p⟩, ⟨B₂, u₂, hB₂, hB₂r⟩, hfull⟩ := hrec b hb
    obtain ⟨T, hT, rfl⟩ := (tally_frame_retained r.2 hv y e hel q' hq').2 hB₁
    have hTk := store_tree_mono_le (Nat.succ_le_of_lt hek) hk.1 hT
    have hxb : RunExtends r ⟨X.root, .full⟩ b.target :=
      runExtends_trans hxw (runExtends_of_tally hv hel hye hq' hwb)
    -- `T` is above `X`, so in the read's frame
    have hXT := store_anc_of_held_anc (heldBlocks_coherent hv clean.2)
      ((honest_anc_of_runExtends hv clean.2 hxb (hsubk hX.1) rfl (hsube hT) hB₁r).mono
        honestBlocks_subset_held) hTk
    have hTΦ : T ∈ Φ.tree := ⟨hTk, hX.2.trans hXT⟩
    have h2 := runExtends_to_frame hv clean.2 (L := L) (reachable_atCut y k) hsubk
      ⟨X, hX, rfl⟩ ⟨T, hTΦ, hB₁r⟩ hxb
    have hsup : b ∈ W.support := by
      refine mem_headView_top_support.mpr ⟨⟨u, hbk, hbm⟩, AC.headStamp_lt_iff.mpr
        ⟨⟨T, hTΦ, hB₁r, hB₁s, hB₁p⟩, ?_, fun hf => ?_⟩⟩
      · obtain ⟨B', hB', hr, -⟩ := persist hB₂
        exact ⟨B', u₂, hB', hr.trans hB₂r, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩
      · obtain ⟨E, uE, hE, B₃, w₃, hB₃, hB₃r, hbind⟩ := hfull hf
        obtain ⟨B', hB', hr, hb'⟩ := persist hB₃
        exact ⟨E, uE, envelopes_persist hv y (Nat.succ_le_of_lt hek) hk.1 _ hE,
          WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _), B', w₃, hB', hr.trans hB₃r, hb' E hbind⟩
    exact ⟨b, (Finset.mem_filter.mp hsup).1, rfl, hsup, extends_of_eraseFrame h2, u, hu, hbm⟩
  -- seats
  have seatedK (v : HeadVote (Fintype.card V)) (u : Time) (j' : Nat)
      (hm : (v, u) ∈ (Reads.atCut r y j').node.ac.heads) (hs : v.slot = m) : v.signer ∈ K := by
    have h := (Compat.seated_iff.mp (Compat.seated_atCut hv y j')).2 _ hm
    rwa [hs] at h
  have hSK : S ⊆ K := by
    intro i hi
    obtain ⟨v, -, rfl, -, -, u, hu, hvm⟩ := good i hi
    exact seatedK v u (e + 1) hu hvm
  have hVK : W.participants ⊆ K := by
    intro i hi
    obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨u, hu, hvm⟩ := AC.mem_headView_held hv'
    exact seatedK v u k hu hvm
  have hquo' : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card := hquo
  have hhalf' : 2 * (K.filter fun i => ¬ r.2.point.HonestAt (r.2.key i) r.2.horizon).card <
    min (Fintype.card V) ep.headSeats := hhalf
  have hcard : K.card = _ := Compat.headCommittee_card hv m
  refine ⟨S, K, hSK, hVK, fun i hi => ?_, lt_of_le_of_lt (Nat.add_le_add_left
    (Finset.card_le_card (t := K.filter fun i => ¬ r.2.point.HonestAt (r.2.key i) r.2.horizon)
      fun i hi => ?_) _) (show K.card + _ < 2 * S.card by omega)⟩
  · obtain ⟨v, hv', hvi, hsup, hext, -⟩ := good i hi
    exact Or.inr ⟨v, hv', hvi, hsup, hext⟩
  -- equivocators are faulty seats
  obtain ⟨hiS, h2⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hSK hiS, fun hh => ?_⟩
  have emitted {c : HeadVote (Fintype.card V)} (hc : c ∈ W.held.filter fun v => v.signer = i) :
      ∃ j, EmittedAt r c j ∧ c.signer = i ∧ c.slot = m := by
    obtain ⟨hheld, rfl⟩ := Finset.mem_filter.mp hc
    obtain ⟨u, hu, hs⟩ := AC.mem_headView_held hheld
    obtain ⟨j, -, he⟩ := pool_ballot_emitted hv hk.1 hu
      fun hf => hh (r.2.point.faultyAt_mono hhor hf)
    exact ⟨j, he, rfl, hs⟩
  obtain ⟨c₁, hc₁, c₂, hc₂, h12⟩ := Finset.one_lt_card.mp h2
  obtain ⟨j₁, he₁, hk₁, hs₁⟩ := emitted hc₁
  obtain ⟨j₂, he₂, hk₂, hs₂⟩ := emitted hc₂
  exact h12 (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c₁ c₂ j₁ j₂ he₁ he₂
    (hk₁.trans hk₂.symm) (hs₁.trans hs₂.symm))

open Classical in
/-- **A later ready read crosses an older or next-slot split FULL** (`read_full_of_pending_anchor`).
After an honest optimistic selection `q` by `y` at event `e` (slot `m`) above `⟨X, FULL⟩`, at a
later ready read `k` of `y` in slot `s` with `X.slot < s ≤ m + 1`, no restart of `y` in between,
the anchor at `⟨X, PENDING⟩` or above `⟨X, FULL⟩`, and `⟨X, FULL⟩` in the walk domain, the raw
read head is above `⟨X, FULL⟩`, except at a read of slot `m` before `ts(m) + 2Δ` (`hearly`, where
the stored optimistic lock is the anchor). The latest view is the slot-`m` batch (covered by the
writer's three-quarter set, `optimistic_cover_at_read`) or, from `ts(m + 1) + 2Δ`, the slot-`m + 1`
batch (`read_cover_later_batch`), and `outputHead_full_of_cover` elects FULL at `X`. -/
theorem read_full_of_pending_anchor (clean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (drained : DrainedFrom r g rh aR B.slot z)
    {y : V} {e p j k : Nat} (hjk : j ≤ k) (hej : e < j)
    (hd : slotStart r B.slot + 6 * r.1.ΔAC < r.2.cutTime j) (hkz : r.2.cutTime k ≤ z)
    (hj : ReadyCut r y j) (hk : ReadyCut r y k) (hes : slotStart r B.slot ≤ evtTime r e)
    {q : Node} {en : LogEntry (params (Reads.atCut r y e))}
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y e)))}
    {U : State (Fintype.card V)}
    (he : (eventLog r y e)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hU : OptimisticInput en ℓ (evtTime r e) U)
    (hsel : let sp := params (Reads.atCut r y e); let t := evtTime r e
      Confirmation.optimisticSelect sp (eraseFrame ℓ.frame) t (AC.joined sp U t)
        (AC.veto sp U (eraseFrame ℓ.frame) t) (U.headView (eraseFrame ℓ.frame) (sp.slot t) ⊤)
        = some q)
    {X : Beacon (Fintype.card V)} (hxq : RunExtends r ⟨X.root, .full⟩ q)
    (hno : ∀ j', e < j' → j' < k → ∀ w, r.2.events[j']? ≠ some (.restart y w)) :
    let L := Reads.atCut r y k
    let sp := params L
    let Φ := Goldilocks.Node.frame L.node
    let s := sp.slot L.time
    let m := (params (Reads.atCut r y e)).slot (evtTime r e)
    X ∈ Φ.tree → AC.domain sp L.node.ac Φ Φ.tree ⟨X.root, .full⟩ →
    (AC.anchor sp L.node.ac Φ L.time = ⟨X.root, .pending⟩ ∨
      Extends Φ ⟨X.root, .full⟩ (AC.anchor sp L.node.ac Φ L.time)) →
    X.slot < s → m ≤ s → s ≤ m + 1 → (s = m → sp.ts s + 2 * sp.Δ ≤ L.time) →
    Extends Φ ⟨X.root, .full⟩ (headReadAtCut r y k) := by
  intro L sp Φ s m hX hdom hanc hXs hms hsm hearly
  have : Nonempty V := ⟨y⟩
  have hv := clean.1
  obtain ⟨-, hRoot, hF, -⟩ := rawFrame_wellFormed r y k
  have hheld : FullHeld L.node.ac.holds id X := by
    obtain ⟨X', hX', hX'r, hst⟩ := hdom
    obtain rfl : X' = X := hRoot hX'.1 hX hX'r
    rcases hst with h | ⟨h, -⟩
    · cases h
    · obtain ⟨P, hP, hb, -⟩ := h rfl
      exact ⟨P, hP, hb⟩
  have hye := (honestCut_of_le hv (Nat.succ_le_of_lt hej) ⟨hj.1, hj.2.1⟩).2
  have hhonk : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  -- the committee bound for slot `m`
  have hhalf : 2 * ((r.2.sel (.c1 m)).filter
      fun i => ¬ r.2.point.HonestAt (r.2.key i) r.2.horizon).card <
      min (Fintype.card V) ep.headSeats := by
    have hel : e < r.2.events.length :=
      (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
    have h0 := evtTime_nonneg hv e
    have hBm : (B.slot : Int) ≤ m :=
      (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y e)) h0 (B.slot : Int)).mp hes
    have hmt := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y e)) h0 (m : Int)).mpr
      le_rfl
    exact committeeHonestHalf_iff.mp (committeeHonestHalf_of_drained hv drained) m
      (by omega) (hmt.trans (evtTime_bounds hv hel).2)
  -- the latest view's cover
  obtain ⟨S, K, hSK, hcov⟩ : ∃ S K : Finset (Fin sp.n), S ⊆ K ∧
      let W := if sp.ts s + 2 * sp.Δ ≤ L.time then L.node.ac.headView Φ s ⊤
        else AC.views sp L.node.ac Φ L.time true
      W.participants ⊆ K ∧
      (∀ i ∈ S, 1 < (W.held.filter fun v => v.signer = i).card ∨
        ∃ v ∈ W.held, v.signer = i ∧ v ∈ W.support ∧ Extends Φ ⟨X.root, .full⟩ v.target) ∧
      K.card + (S.filter fun i => 1 < (W.held.filter fun v => v.signer = i).card).card <
        2 * S.card := by
    by_cases hlater : m < s ∧ sp.ts s + 2 * sp.Δ ≤ L.time
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlater.2)]
      exact read_cover_later_batch clean hB drained hjk hej hd hkz hk hes he hc hU hsel
        hxq hX (le_antisymm hsm hlater.1) hlater.2
    -- otherwise the latest view is the slot-`m` batch
    have hview : (if sp.ts s + 2 * sp.Δ ≤ L.time then L.node.ac.headView Φ s ⊤
        else AC.views sp L.node.ac Φ L.time true) = L.node.ac.headView Φ m ⊤ := by
      split
      · rename_i hcut
        rw [show s = m from le_antisymm (le_of_not_gt fun h => hlater ⟨h, hcut⟩) hms]
      · rename_i hcut
        have hsm' : s = m + 1 :=
          le_antisymm hsm (hms.lt_of_ne fun h => hcut (hearly h.symm))
        have h0 : ¬ sp.slot L.time = 0 := by omega
        unfold AC.views
        simp only [h0, ↓reduceDIte, ↓reduceIte]
        rw [show sp.slot L.time - 1 = m by omega]
    rw [hview]
    exact optimistic_cover_at_read clean (by omega) hhonk hye hno he hc hU hsel hxq hX hhalf
  exact outputHead_full_of_cover hRoot hF hX hXs hanc hdom hheld S K hSK hcov

end Consensus.EpbsGoldilocks

end
