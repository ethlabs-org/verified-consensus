module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StateTrace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticBase
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # An optimistic selection is carried to later events of the slot

Let the reader select `c` optimistically at entry `q` of its event `j₀`, with `x` below `c`. Up to
a later inbound call of the same slot before its support cutoff, with no restart in between, the
reader keeps the HEAD pool and receipts of the selection's input and holds every lock comparable
with `x`; so a later selection meets the selection's three-quarter support in a good signer and
extends `x`, and when the call's frame holds `x`'s beacon one exists (`reselect_of_select`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The carried facts before an entry `q` of `y`'s event `j`: the pool and receipts of `U₀`, its
restart time, and, while the store's frame holds `x`'s beacon, every lock on `x`'s line. -/
def CarryInv (r : (epbsSystem ep V).Run) (y : V) (j q : Nat)
    (U₀ : State (Fintype.card V)) (x : Node)
    (A : State (Family.params (Reads.atCut r y j)).n) : Prop :=
  AC.Covers U₀ A ∧ A.restartTime = U₀.restartTime ∧
    ((∃ X ∈ (eraseFrame (fgBeforeCall r y j q).toFrame).tree, X.root = x.root) →
      AC.LocksOn (sp := Family.params (Reads.atCut r y j))
        (eraseFrame (fgBeforeCall r y j q).toFrame) A x)

theorem carryInv_iff {y : V} {j q : Nat} {U₀ : State (Fintype.card V)} {x : Node}
    {A : State (Family.params (Reads.atCut r y j)).n} : CarryInv r y j q U₀ x A ↔
      AC.Covers U₀ A ∧ A.restartTime = U₀.restartTime ∧
      ((∃ X ∈ (eraseFrame (fgBeforeCall r y j q).toFrame).tree, X.root = x.root) →
        AC.LocksOn (sp := Family.params (Reads.atCut r y j))
          (eraseFrame (fgBeforeCall r y j q).toFrame) A x) := Iff.rfl

/-- Every later selection of `y`'s event `j` from entry `p₀` on, read with the locks on `x`'s
line, the pool of `U₀` and only end-of-event ballots, extends `x`. -/
def SelectsAbove (r : (epbsSystem ep V).Run) (y : V) (j p₀ : Nat)
    (U₀ : State (Fintype.card V)) (x : Node) : Prop :=
  ∀ q, p₀ ≤ q → ∀ W : State (Family.params (Reads.atCut r y j)).n, AC.Covers U₀ W →
    (∀ z ∈ W.heads, z ∈ (Reads.atCut r y (j + 1)).node.ac.heads) →
    AC.LocksOn (sp := Family.params (Reads.atCut r y j))
      (eraseFrame (fgBeforeCall r y j q).toFrame) W x →
    (∃ X ∈ (eraseFrame (fgBeforeCall r y j q).toFrame).tree, X.root = x.root) →
    ∀ y', Confirmation.optimisticSelect (Family.params (Reads.atCut r y j))
      (eraseFrame (fgBeforeCall r y j q).toFrame) (evtTime r j)
      (AC.joined (Family.params (Reads.atCut r y j)) W (evtTime r j))
      (AC.veto (Family.params (Reads.atCut r y j)) W
        (eraseFrame (fgBeforeCall r y j q).toFrame) (evtTime r j))
      (W.headView (eraseFrame (fgBeforeCall r y j q).toFrame)
        ((Family.params (Reads.atCut r y j)).slot (evtTime r j)) ⊤) = some y' →
      Extends (eraseFrame (fgBeforeCall r y j q).toFrame) x y'

theorem selectsAbove_iff {y : V} {j p₀ : Nat} {U₀ : State (Fintype.card V)} {x : Node} :
    SelectsAbove r y j p₀ U₀ x ↔
    ∀ q, p₀ ≤ q → ∀ W : State (Family.params (Reads.atCut r y j)).n, AC.Covers U₀ W →
      (∀ z ∈ W.heads, z ∈ (Reads.atCut r y (j + 1)).node.ac.heads) →
      AC.LocksOn (sp := Family.params (Reads.atCut r y j))
        (eraseFrame (fgBeforeCall r y j q).toFrame) W x →
      (∃ X ∈ (eraseFrame (fgBeforeCall r y j q).toFrame).tree, X.root = x.root) →
      ∀ y', Confirmation.optimisticSelect (Family.params (Reads.atCut r y j))
        (eraseFrame (fgBeforeCall r y j q).toFrame) (evtTime r j)
        (AC.joined (Family.params (Reads.atCut r y j)) W (evtTime r j))
        (AC.veto (Family.params (Reads.atCut r y j)) W
          (eraseFrame (fgBeforeCall r y j q).toFrame) (evtTime r j))
        (W.headView (eraseFrame (fgBeforeCall r y j q).toFrame)
          ((Family.params (Reads.atCut r y j)).slot (evtTime r j)) ⊤) = some y' →
        Extends (eraseFrame (fgBeforeCall r y j q).toFrame) x y' := Iff.rfl

/-- **One AC entry keeps the locks on `x`'s line** when its selections extend `x`; so does every
emission's received state. -/
theorem entry_step_locks (hv : (epbsSystem ep V).Valid r) {y : V} {j p₀ q : Nat}
    {U₀ : State (Fintype.card V)} {x : Node} (hpq : p₀ ≤ q)
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[q]? = some e) (hc : e.cut = .ac ℓ) (hnr : ℓ.call ≠ .restart)
    (ht : evtTime r j < (Family.params (Reads.atCut r y j)).ts
      ((Family.params (Reads.atCut r y j)).slot (evtTime r j)) +
        2 * (Family.params (Reads.atCut r y j)).Δ)
    (hcore : SelectsAbove r y j p₀ U₀ x) (hcov : AC.Covers U₀ e.acPre)
    (hG : ∃ X ∈ (eraseFrame (fgBeforeCall r y j q).toFrame).tree, X.root = x.root)
    (hL : AC.LocksOn (sp := Family.params (Reads.atCut r y j))
      (eraseFrame (fgBeforeCall r y j q).toFrame) e.acPre x) :
    AC.LocksOn (sp := Family.params (Reads.atCut r y j))
        (eraseFrame (fgBeforeCall r y j q).toFrame) e.acPost x ∧
      ∀ h ∈ ℓ.emits, AC.LocksOn (sp := Family.params (Reads.atCut r y j))
        (eraseFrame (fgBeforeCall r y j q).toFrame)
        (AC.receive (Family.params (Reads.atCut r y j)) h.readPoint (evtTime r j) h.msg) x := by
  obtain ⟨self, hst⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
  rw [acCall_frame_eq_replay he hc] at hst
  have sc := AC.step_covers (A := e.acPre) (Ψ := (fgBeforeCall r y j q).toFrame) self ht
    ℓ.call hnr
  rw [hst] at sc
  have hcut := entry_heads_cut hv y (List.mem_of_getElem? he)
  obtain ⟨-, hb, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))
  have hbq : BoundTree (fgBeforeCall r y j q).tree :=
    boundTree_iff.mpr fun C hC P hP hp => boundTree_iff.mp hb C
      ((fgBeforeCall_tree_bounds y j q).2 hC) P ((fgBeforeCall_tree_bounds y j q).2 hP) hp
  have key := AC.locksOn_step (Ψ := (fgBeforeCall r y j q).toFrame)
    (AC.erase_injOn (reachable_fgBeforeCall y j q)) self ht ℓ.call (AC.erase_anchored hbq x hG)
    hL (fun U' hU' hL' y' hy => by
      have hc2 := sc.2.1 U' (AC.inboundInput_iff.mpr hU')
      exact hcore q hpq U' (hcov.trans hc2.1) (fun z hz => hcut z ((AC.covers_iff.mp hc2.2).1 z hz))
        hL' hG y' hy)
    (fun h hh b hb hL' y' hy => by
      rw [hst] at hh
      have hc2 := sc.2.2 h hh
      exact hcore q hpq _ (hcov.trans hc2.2.2.2.1)
        (fun z hz => hcut z ((AC.covers_iff.mp hc2.2.2.2.2).1 z hz)) hL' hG y' hy)
  rw [hst] at key
  exact key

/-- **The carried facts through one event.** From a start at entry `p₀` (the event's start when
`p₀ = 0`, else the previous entry's result), the carried facts hold before every later entry and
at the end of the event, when the event has no restart call, its time is before the support
cutoff, its selections from `p₀` on extend `x`, and `x`'s beacon is held from `p₀` on. -/
theorem event_carry (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {y : V} {j p₀ : Nat}
    {U₀ : State (Fintype.card V)} {x : Node} (hhon : r.2.point.HonestAt y (evtTime r j))
    (ht : evtTime r j < (Family.params (Reads.atCut r y j)).ts
      ((Family.params (Reads.atCut r y j)).slot (evtTime r j)) +
        2 * (Family.params (Reads.atCut r y j)).Δ)
    (hnr : ∀ e ∈ eventLog r y j, ∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .restart)
    (hX : ∃ X₀ ∈ (fgBeforeCall r y j p₀).tree, X₀.root = x.root)
    (hcore : SelectsAbove r y j p₀ U₀ x)
    (h0 : p₀ = 0 → CarryInv r y j 0 U₀ x (Reads.atCut r y j).node.ac)
    (hstart : ∀ e, 0 < p₀ → (eventLog r y j)[p₀ - 1]? = some e →
      CarryInv r y j p₀ U₀ x e.acPost) :
    (∀ q e, p₀ ≤ q → (eventLog r y j)[q]? = some e → CarryInv r y j q U₀ x e.acPre) ∧
      (p₀ ≤ (eventLog r y j).length →
        CarryInv r y j (eventLog r y j).length U₀ x (Reads.atCut r y (j + 1)).node.ac) := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  -- the frame of a later store holds `x`'s beacon only if the earlier one does
  have hGback : ∀ {q : Nat}, p₀ ≤ q →
      (∃ X ∈ (eraseFrame (fgBeforeCall r y j (q + 1)).toFrame).tree, X.root = x.root) →
      ∃ X ∈ (eraseFrame (fgBeforeCall r y j q).toFrame).tree, X.root = x.root := by
    intro q hpq ⟨X', hX', hX'r⟩
    obtain ⟨X₀, hX₀, hX₀r⟩ := hX
    obtain ⟨hs, hF⟩ := fgBeforeCall_mono (r := r) y j (Nat.le_succ q)
    exact ⟨X', erase_frame_back (reachable_fgBeforeCall y j q)
      (reachable_fgBeforeCall y j (q + 1)) hs hF
      ⟨X₀, (fgBeforeCall_mono (r := r) y j hpq).1 hX₀, hX₀r⟩ hX' hX'r, hX'r⟩
  have transport : ∀ {q : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))},
      (eventLog r y j)[q]? = some e →
      AC.LocksOn (sp := Family.params (Reads.atCut r y j))
        (eraseFrame (fgBeforeCall r y j q).toFrame) e.acPost x →
      (∃ X ∈ (eraseFrame (fgBeforeCall r y j (q + 1)).toFrame).tree, X.root = x.root) →
      AC.LocksOn (sp := Family.params (Reads.atCut r y j))
        (eraseFrame (fgBeforeCall r y j (q + 1)).toFrame) e.acPost x := by
    intro q e he' hL hG'
    have hal := lt_length_of_mem_eventLog (List.mem_of_getElem? he')
    obtain ⟨hs, hF⟩ := fgBeforeCall_mono (r := r) y j (Nat.le_succ q)
    exact locksOn_later hinj (reachable_fgBeforeCall y j q) (reachable_fgBeforeCall y j (q + 1))
      hs hF (fgBeforeCall_honestBlocks hv hal hhon) (entry_post_held hv y j he') hG' hL
  have hfold := eventLog_ac_forward (r := r) (y := y) (j := j)
    (P := fun q A => p₀ ≤ q → CarryInv r y j q U₀ x A) ?_ (fun h => h0 (Nat.le_zero.mp h)) ?_
  · exact ⟨fun q e hq he' => hfold.2 q e he' hq, fun h => hfold.1 h⟩
  · intro q A B hl _ hb hh hen hrt h hq
    obtain ⟨hc1, hc2, hc3⟩ := h hq
    refine ⟨AC.covers_iff.mpr ⟨fun z hz => hh ▸ (AC.covers_iff.mp hc1).1 z hz, fun z hz => ?_⟩,
      hrt ▸ hc2, fun hG => (hc3 hG).of_locks hl.symm⟩
    exact (targetStamp_congr hb hen z).symm.trans_lt ((AC.covers_iff.mp hc1).2 z hz)
  · intro q e he' hpre hle
    by_cases hq : p₀ ≤ q
    · obtain ⟨hcov, hrt, hL⟩ := hpre hq
      have hem := List.mem_of_getElem? he'
      cases hc' : e.cut with
      | fg f =>
        obtain ⟨hl, hh, hb', hen, hrt'⟩ := eventLog_fg_fields hem hc'
        refine ⟨AC.covers_iff.mpr ⟨fun z hz => hh ▸ (AC.covers_iff.mp hcov).1 z hz,
          fun z hz => ?_⟩, hrt'.trans hrt, fun hG' => transport he'
            ((hL (hGback hq hG')).of_locks hl) hG'⟩
        exact (targetStamp_congr hb' hen z).trans_lt ((AC.covers_iff.mp hcov).2 z hz)
      | ac ℓ' =>
        have hnr' := hnr e hem ℓ' hc'
        obtain ⟨self, hst⟩ := eventLog_ac_step r hv hem hc'
        rw [acCall_frame_eq_replay he' hc'] at hst
        have sc := AC.step_covers (A := e.acPre) (Ψ := (fgBeforeCall r y j q).toFrame) self ht
          ℓ'.call hnr'
        rw [hst] at sc
        have hrs := AC.step_restartTime self e.acPre (fgBeforeCall r y j q).toFrame (evtTime r j)
          ℓ'.call hnr'
        rw [hst] at hrs
        refine ⟨hcov.trans sc.1, hrs.trans hrt, fun hG' => transport he' ?_ hG'⟩
        exact (entry_step_locks hv hq he' hc' hnr' ht hcore hcov (hGback hq hG')
          (hL (hGback hq hG'))).1
    · have hq' : q + 1 = p₀ := by omega
      subst hq'
      exact hstart e (Nat.succ_pos q) (by simpa using he')

/-- The carried facts at the end of an event are those at the start of the next. -/
theorem carryInv_next {y : V} {j : Nat} {U₀ : State (Fintype.card V)} {x : Node}
    {A : State (Family.params (Reads.atCut r y j)).n}
    (h : CarryInv r y j (eventLog r y j).length U₀ x A) : CarryInv r y (j + 1) 0 U₀ x A := by
  have he : fgBeforeCall r y (j + 1) 0 = fgBeforeCall r y j (eventLog r y j).length :=
    (CallReplayFull y j).symm
  rw [carryInv_iff, he]
  exact h

/-- An event of `y` that is not a restart logs no restart call. -/
theorem eventLog_nores_of {y : V} {j : Nat}
    (hno : ∀ t, r.2.events[j]? ≠ some (.restart y t)) (hv : (epbsSystem ep V).Valid r) :
    ∀ e ∈ eventLog r y j, ∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .restart := by
  intro e hem
  have other : (∀ ev, r.2.events[j]? = some ev → ev.node ≠ y) → False := fun h => by
    obtain ⟨-, h2⟩ := Family.atCut_succ_other (r := r) y (i := j) h
    rw [h2] at hem
    cases hem
  cases hev : r.2.events[j]? with
  | none => exact (other fun ev h => by simp [hev] at h).elim
  | some ev =>
    have hal : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have ht0 : 0 ≤ ev.time := by
      have := (hv.in_horizon _ (List.getElem_mem hal)).1
      rwa [(List.getElem?_eq_some_iff.mp hev).2] at this
    by_cases hn : ev.node = y
    · cases ev with
      | tick w t =>
        have hn' : w = y := hn
        subst hn'
        exact (Family.HeadFrame.event w ht0 (Or.inl hev)).nores e hem
      | deliver w o t =>
        have hn' : w = y := hn
        subst hn'
        exact (Family.HeadFrame.event w ht0 (Or.inr ⟨o, hev⟩)).nores e hem
      | restart w t =>
        have hn' : w = y := hn
        subst hn'
        exact (hno t hev).elim
    · exact (other fun ev' h => by rw [hev] at h; cases h; exact hn).elim

/-- A node's store only grows across cuts. -/
theorem atCut_tree_mono (y : V) {j j' : Nat} (h : j ≤ j') :
    (Reads.atCut r y j).node.fg.tree ⊆ (Reads.atCut r y j').node.fg.tree := by
  induction j', h using Nat.le_induction with
  | base => exact fun _ h => h
  | succ j' _ ih => exact ih.trans (store_grows_atCut_succ y)

private theorem inboundInput_restartTime {sp : Goldilocks.AC.ACParams} {A U : State sp.n}
    {t : Time} {c : (epbsAC sp).Call} (h : AC.InboundInput A t c U) :
    U.restartTime = A.restartTime := by
  rcases AC.inboundInput_iff.mp h with ⟨m, -, rfl⟩ | ⟨B, -, rfl⟩
  · exact AC.receive_restartTime ..
  · split <;> rfl

open Classical in
/-- **A later inbound call of the slot selects again above `x`.** Let `y`'s entry `q` of event
`j₀` select `c` optimistically from its input `U₀`, with `x` below `c` in the frame. At an AC
entry `p` of a later event `j` (or a later entry of `j₀`) of the same slot, before the slot's
support cutoff, with no restart of `y` in between, whose frame holds `x`'s beacon, every
optimistic input selects only above `x`, and selects, when `y` is honest at `j` and fewer than half
of the slot's seats are faulty at a time `d` after `j`. -/
theorem reselect_of_select (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {j₀ q : Nat}
    {e₀ : LogEntry (Family.params (Reads.atCut r y j₀))}
    {ℓ₀ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j₀)))} {c x : Node}
    {U₀ : State (Family.params (Reads.atCut r y j₀)).n}
    (he₀ : (eventLog r y j₀)[q]? = some e₀) (hc₀ : e₀.cut = .ac ℓ₀)
    (hU₀ : OptimisticInput e₀ ℓ₀ (evtTime r j₀) U₀)
    (hsel₀ : Confirmation.optimisticSelect (Family.params (Reads.atCut r y j₀))
      (eraseFrame ℓ₀.frame) (evtTime r j₀)
      (AC.joined (Family.params (Reads.atCut r y j₀)) U₀ (evtTime r j₀))
      (AC.veto (Family.params (Reads.atCut r y j₀)) U₀ (eraseFrame ℓ₀.frame) (evtTime r j₀))
      (U₀.headView (eraseFrame ℓ₀.frame)
        ((Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀)) ⊤) = some c)
    (hxc : Extends (eraseFrame ℓ₀.frame) x c)
    {j p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (hj : j₀ ≤ j) (hqp : j = j₀ → q < p)
    (he : (eventLog r y j)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hy : r.2.point.HonestAt y (evtTime r j))
    (hslot : (Family.params (Reads.atCut r y j)).slot (evtTime r j) =
      (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀))
    (htime : evtTime r j < (Family.params (Reads.atCut r y j)).ts
      ((Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀)) +
        2 * (Family.params (Reads.atCut r y j)).Δ)
    (hnores : ∀ j', j₀ < j' → j' ≤ j → ∀ t, r.2.events[j']? ≠ some (.restart y t))
    (hG : ∃ X ∈ (eraseFrame ℓ.frame).tree, X.root = x.root)
    {d : Time} (hd : evtTime r j ≤ d)
    (hHalf : 2 * ((r.2.sel (.c1 ((Family.params (Reads.atCut r y j₀)).slot
      (evtTime r j₀)))).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) d).card <
        min (Fintype.card V) ep.headSeats) :
    ∀ W, OptimisticInput e ℓ (evtTime r j) W →
      (∀ y', Confirmation.optimisticSelect (Family.params (Reads.atCut r y j))
        (eraseFrame ℓ.frame) (evtTime r j)
        (AC.joined (Family.params (Reads.atCut r y j)) W (evtTime r j))
        (AC.veto (Family.params (Reads.atCut r y j)) W (eraseFrame ℓ.frame) (evtTime r j))
        (W.headView (eraseFrame ℓ.frame)
          ((Family.params (Reads.atCut r y j)).slot (evtTime r j)) ⊤) = some y' →
        Extends (eraseFrame ℓ.frame) x y') ∧
      ∃ y', Confirmation.optimisticSelect (Family.params (Reads.atCut r y j))
        (eraseFrame ℓ.frame) (evtTime r j)
        (AC.joined (Family.params (Reads.atCut r y j)) W (evtTime r j))
        (AC.veto (Family.params (Reads.atCut r y j)) W (eraseFrame ℓ.frame) (evtTime r j))
        (W.headView (eraseFrame ℓ.frame)
          ((Family.params (Reads.atCut r y j)).slot (evtTime r j)) ⊤) = some y' ∧
        Extends (eraseFrame ℓ.frame) x y' := by
  exfalso
  unfold Confirmation.optimisticSelect at hsel₀
  dsimp only at hsel₀
  split at hsel₀
  · rename_i g; exact g.1.2.elim
  · cases hsel₀

end Consensus.EpbsGoldilocks

end
