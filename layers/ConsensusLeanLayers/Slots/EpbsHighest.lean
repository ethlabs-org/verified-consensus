module
public import ConsensusLeanLayers.Slots.EpbsFinality
public import ConsensusLeanLayers.Slots.EpbsQuorum
public import ConsensusLeanLayers.Slots.EpbsRunRecovery
import ConsensusLeanLayers.Check.EpbsWalk
import ConsensusLeanLayers.Check.TodayFinalityProof
import ConsensusLeanLayers.Slots.EpbsAdds
import ConsensusLeanLayers.Slots.EpbsBlocks
import ConsensusLeanLayers.Slots.EpbsCatchUp
import ConsensusLeanLayers.Slots.EpbsCounts
import ConsensusLeanLayers.Slots.EpbsLockSign
import ConsensusLeanLayers.Slots.EpbsPlaces
import ConsensusLeanLayers.Slots.EpbsProposals
import ConsensusLeanLayers.Slots.EpbsResults
import ConsensusLeanLayers.Slots.EpbsSignRules
import ConsensusLeanLayers.Slots.EpbsSound
import ConsensusLeanLayers.Slots.EpbsTickBlocks
import ConsensusLeanLayers.Slots.EpbsViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LiveStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import Mathlib.Tactic.Ring

public section

/-! # An ePBS node signs for the block of its last fast lock

`highest`: a node that has counted a slot, and stays awake, signs for the block of the fast lock
that it wrote then, or for a higher one. The lock may move until the node signs, but not below a
block that fits what the node knows and that few oppose. A node looks only at fast locks of the last
two slots. So the proof also keeps the slot of the lock (`later_slots`): no older fast lock ends in
the same slot. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed Finality TodayEpbs EpbsRules

/-! ## The slot of a lock -/

section
variable {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- A fast lock that ends in slot `E` is of slot `j` or later. -/
private def Since (j E : Nat) (ls : List EpbsGoldilocks.Lock) : Prop := ∀ L ∈ ls, L.fast = true → L.expiry = E → j ≤ L.slot

/-- Calls after slot `j` keep this. -/
private theorem since_step {j E : Nat} (ht : j + 1 ≤ sp.slot t) (hA : Since j E A.locks) (k : Fin sp.n) (c : (epbsAC sp).Call) : Since j E ((epbsAC sp).step k A Φ t c).1.locks := by
  have live : ∀ {U : State sp.n}, Since j E U.locks → Since j E (AC.live sp U (eraseFrame Φ) t) := fun hU L hL hf hE => by
    obtain ⟨L₀, h0, -, -, h1, h2, h3, -⟩ := AC.mem_live hL
    exact h1 ▸ hU L₀ h0 (h2 ▸ hf) (h3 ▸ hE)
  refine AC.step_locks_ind (Q := Since j E) (fun U W b hU L hL hf hE => ?_) (fun U hU => ?_) (fun U hU L hL hf hE => ?_) hA k c
  · obtain ⟨L₀, h0, h1, h2, h3, -⟩ := AC.unlock_locks hL
    exact h1 ▸ live hU L₀ h0 (h2 ▸ hf) (h3 ▸ hE)
  · rw [AC.optimistic_locks_eq]
    split
    · exact hU
    · exact List.forall_mem_cons.2 ⟨fun _ _ => (Nat.le_succ j).trans ht, live hU⟩
  · rcases AC.regular_locks_sources hL with h | h | ⟨h, -⟩
    · exact hU L h hf hE
    · exact live hU L h hf hE
    · rw [h]; omega

/-- **An older fast lock ends before a new one**. -/
private theorem older_ends {j : Nat} (hA : ∀ L ∈ A.locks, L.expiry ≤ L.slot + sp.k) : ∀ L ∈ AC.live sp A Φ t, L.fast = true → L.slot < j → L.expiry < AC.fastExpiry sp A Φ t j := by
  intro L hL hf hj
  have h1 : L.expiry ≤ L.slot + sp.k := by
    obtain ⟨L₀, h0, -, -, e1, -, e2, -⟩ := AC.mem_live hL
    rw [e1, e2]; exact hA L₀ h0
  have := sp.two_le_c
  unfold AC.fastExpiry
  dsimp only
  refine lt_min (by omega) ?_
  have hm : L.expiry ∈ ((AC.live sp A Φ t).filter fun l => l.fast && l.slot < j).map EpbsGoldilocks.Lock.expiry := List.mem_map.2 ⟨L, List.mem_filter.2 ⟨hL, by simp [hf, hj]⟩, rfl⟩
  rcases h : (((AC.live sp A Φ t).filter fun l => l.fast && l.slot < j).map EpbsGoldilocks.Lock.expiry).max? with _ | e
  · rw [List.max?_eq_none_iff] at h
    rw [h] at hm; cases hm
  · rw [h]
    have := (List.max?_eq_some_iff.1 h).2 _ hm
    change _ < e + sp.c
    omega
end

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} [Nonempty V]

/-- **From the count of slot `j` on**, no older fast lock ends in slot `E`. -/
private theorem later_slots (hc : Faithful r) {u : V} {j E k₀ : Nat} (h0 : cut r (4 * (j + 1)) ≤ k₀) (h : Since j E (Reads.atCut r u k₀).node.ac.locks) :
    ∀ k, k₀ ≤ k → Since j E (Reads.atCut r u k).node.ac.locks ∧ ∀ (i : Nat) e, (eventLog r u k)[i]? = some e → Since j E (e.acPre : State (Fintype.card V)).locks := by
  have hv := hc.exec
  have one : ∀ k, k₀ ≤ k → Since j E (Reads.atCut r u k).node.ac.locks → Since j E (Reads.atCut r u (k + 1)).node.ac.locks ∧ ∀ (i : Nat) e, (eventLog r u k)[i]? = some e → Since j E (e.acPre : State (Fintype.card V)).locks := by
    intro k hk hI
    refine (event_thread hv u k).through (fun _ z => Since j E z.1) hI fun i e he hfg hI => ?_
    rcases hcut : e.cut with a | ℓ
    · rw [hfg fun a h => by rw [hcut] at h; cases h]; exact hI
    obtain ⟨ev, hev, hy, hte, -, hh⟩ := call_event hv he
    change Since j E (e.acPost : State (Fintype.card V)).locks
    rw [(good_call hc he hcut hh).2.2.1]
    by_cases hr : ℓ.call = .restart
    · rw [hr]; exact hI
    obtain ⟨-, hnr, -⟩ := call_node hv he hcut hr
    have hp : ev.phase ≠ 0 := by
      cases ev with
      | restart w t => obtain rfl : w = u := hy; exact (hnr t hev).elim
      | _ => nofun
    refine since_step (sp := params r) ?_ hI _ _
    have h3 := (event_between (T' := 0) hv hev hp).1 (h0.trans hk)
    refine Int.ofNat_le.1 ((ProtocolBlocks.ts_le_iff_le_slot (params r) (Family.cutTime_succ_mem hv (List.getElem?_eq_some_iff.1 hev).1).1 (j + 1 : Nat)).1 (le_of_eq_of_le ?_ h3))
    change 4 * r.1.ΔAC * ((j + 1 : Nat) : Int) = ((4 * (j + 1) : Nat) : Int) * r.1.ΔAC
    push_cast; ring
  intro k hk
  have key : Since j E (Reads.atCut r u k).node.ac.locks := by
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ k hk ih => exact (one k hk ih).1
  exact ⟨key, (one k hk key).2⟩

/-! ## The lock that the count writes -/

variable [Ordered r] {c W η : Time}

/-- **A new fast lock of the level is a lock of the node** right after the count, and no older one ends with it. -/
private theorem count_writes (hc : Faithful r) {u : V} {j i : Nat} (hi : r.2.events[i]? = some (Model.Event.tick u (time r (4 * j + 6)))) (haw : ∀ w, time r (4 * j) ≤ w → w ≤ time r (4 * j + 6) → r.1.awake u w = true)
    {M : Chain.Lock (Spot r)} (hM : M ∈ newly (params r) (limits r u (4 * j + 6)) (committee r c W η) j (fun i _ => (run r c W η).notes u i) (full r c W η u j)) (hf : M.kind = "fast") (hr : (limits r u (4 * j + 6)).root ≤ M.block)
    (hres : ∃ X, (run r c W η).result u j = some X) :
    ∃ T : List EpbsGoldilocks.Lock, (Reads.atCut r u (i + 1)).node.ac.locks = T ∧ (∀ (n : Nat) e, (eventLog r u i)[n + 1]? = some e → (e.acPre : State (Fintype.card V)).locks = T) ∧
      Since j M.last T ∧ j + 2 ≤ M.last ∧ ∃ L ∈ T, L.slot = j ∧ L.fast = true ∧ node Slots.Name.root M.block = L.target ∧ M.last = L.expiry := by
  classical
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  have hil := (List.getElem?_eq_some_iff.1 hi).1
  have hti : evtTime r i = time r (4 * j + 6) := evtTime_of_getElem hi
  obtain ⟨hs, e6⟩ := slot_count (r := r) j
  have hh : r.2.point.HonestAt u (time r (4 * j + 6)) := (show r.2.ExecutionValid from hv).honest_only _ (List.mem_of_getElem? hi)
  have hhor : time r (4 * j + 6) ≤ r.2.horizon := hti ▸ (Family.cutTime_succ_mem hv hil).2
  have hu : u ∈ (run r c W η).awake j := .inl ⟨⟨hh, haw⟩, hhor⟩
  obtain ⟨x₀, c1, c2⟩ := count_call hc hi
  refine ⟨_, c1, c2, ?_⟩
  have hj : AC.joined (params r) (Reads.atCut r u i).node.ac (time r (4 * j + 6)) := by
    unfold AC.joined
    rcases restartTime_atCut (r := r) u i with h | ⟨l, hli, w, hlu, h⟩ <;> rw [h]
    · exact bot_le
    refine WithBot.coe_le_coe.2 ?_
    have h3 : l < cut r (4 * j) := not_le.1 fun h3 => no_restart hv haw h3 ((evtTime_mono hv hli.le hil).trans_eq hti) w hlu
    have h5 : w ≤ time r (4 * j) := ((lt_cut hv hlu).1 h3).elim le_of_lt fun h => h.1.le
    refine h5.trans_eq ?_
    rw [hs]
    change ((4 * j : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * (((j + 1 : Nat) : Int) - 1)
    push_cast; ring
  rw [atTick_eq hv hi] at hj ⊢
  set m := atTick r u (4 * j + 6) with hm
  have tl := (tick_locks (sp := params r) { m.ac with input := x₀ } m.fg.toFrame (r.2.ownKey u) hΔ e6 (by rw [hs]; omega)).1 hj
  rw [hs, Nat.add_sub_cancel] at tl
  have hroot : m.root ≤ M.block := by
    have e : (limits r u (4 * j + 6)).root = m.root := congrArg Moment.root (at_eq (r := r) (v := u) (T := 4 * j + 6) (by omega))
    exact e ▸ hr
  obtain ⟨X, hX⟩ := hres
  obtain ⟨L, hL, h1, h2, h3, h4, h5⟩ := (count_state hc c W η hu x₀).2 X hX M hM hf hroot
  have tl' : (AC.tick (params r) (withInput (Reads.atCut r u (cut r (4 * j + 6))).node x₀).ac (Reads.atCut r u (cut r (4 * j + 6))).node.fg.toFrame (time r (4 * j + 6)) (r.2.ownKey u)).1.locks = (AC.regular (params r) { m.ac with input := x₀ } m.fg.toFrame (time r (4 * j + 6)) j).locks := tl
  rw [tl']
  refine ⟨fun K hK hKf hKe => ?_, ?_, L, hL, h1, h2, h3, h4⟩
  · -- an older one ends before
    have hex : ∀ K ∈ ({ m.ac with input := x₀ } : State (Fintype.card V)).locks, K.expiry ≤ K.slot + (params r).k := Family.lockExpiry_atCut r u (cut r (4 * j + 6))
    have bound := older_ends (sp := params r) (Φ := m.fg.toFrame) (t := time r (4 * j + 6)) (j := j) hex
    rcases hx : Confirmation.getConfirmation m.fg.toFrame j (EpbsRules.counts (params r) { m.ac with input := x₀ } m.fg.toFrame j) with _ | x
    · exact absurd (hX.symm.trans ((result_awake c W η hv hu).trans (congrArg (Option.map (spot r)) hx))) (Option.some_ne_none X)
    rw [regular_new (sp := params r) hx] at hK
    rcases List.mem_append.1 hK with hK | hK
    · rcases List.mem_append.1 hK with hK | hK
      · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hK); exact le_rfl
      · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hK); exact le_rfl
    · by_contra hlt
      exact absurd (hKe.trans (h4.trans h5)) (bound K hK hKf (not_le.1 hlt)).ne
  · rw [h4, h5]; exact fast_lasts hs

/-! ## How the lock moves until the node signs -/

/-- A fast lock that ends in slot `E` holds `C`. -/
private def HeldTo (E : Nat) (C : Spot r) (S : Stock (Spot r)) : Prop := ∃ M ∈ S.older, M.kind = "fast" ∧ M.last = E ∧ C ≤ M.block

private theorem stay (hc : Faithful r) {l : Framed.Limits (Spot r)} {C : Spot r} {M M' : Chain.Lock (Spot r)} (hC : C ∈ l.cross) (h : C ≤ M.block) (h' : C ≤ M'.block) : (l.pull M M').kind = M'.kind ∧ C ≤ (l.pull M M').block :=
  ⟨pull_fast (hC.1.trans h), Today.le_highestUpTo (tree (Reading.tree (sound hc))) (finite_below hc _) h (.inl ⟨hC, h'⟩)⟩

private theorem held_writing (hc : Faithful r) {s E : Nat} {C : Spot r} (ws : List (Write V (Spot r))) : ∀ S : Stock (Spot r), HeldTo E C S → (∀ w ∈ ws, C ∈ w.limits.cross) → HeldTo E C (writing r s S ws) := by
  induction ws with
  | nil => exact fun _ h _ => h
  | cons w ws ih =>
    rintro S ⟨M, hM, h1, h2, h3⟩ hw
    obtain ⟨h4, h5⟩ := stay hc (hw w List.mem_cons_self) h3 h3
    exact ih _ ⟨w.limits.pull M M, ⟨M, hM, rfl⟩, h4.trans h1, h2, h5⟩ fun w' h => hw w' (List.mem_cons_of_mem _ h)

private theorem held_voting (hc : Faithful r) {u : V} {s E : Nat} {C : Spot r} {S : Stock (Spot r)} (hu : u ∈ (run r c W η).up s 5) (hC : C ∈ (limits r u (4 * s + 5)).cross) (ht : Tolerated (fun _ A => A.ncard) (committee r c W η) s ((run r c W η).view (uses r c W η) u s) C) (h : HeldTo E C S) :
    HeldTo E C (voting r c W η u s S) := by
  have e : voting r c W η u s S = given (limits r u (4 * s + 5)) (committee r c W η) s ((run r c W η).view (uses r c W η) u s) S := by
    unfold voting
    rw [used_eq hu]
    rfl
  obtain ⟨M, hM, h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := stay hc (M' := givingUp (fun _ A => A.ncard) (committee r c W η) s ((run r c W η).view (uses r c W η) u s) M) hC h3 (Today.le_highestUpTo (tree (Reading.tree (sound hc))) (finite_below hc _) h3 ht)
  rw [e]
  exact ⟨_, ⟨M, hM, rfl⟩, h4.trans h1, h2, h5⟩

/-- Who knows more places of the same blocks crosses more. -/
private theorem cross_wider {K K' : Known (Spot r)} (h1 : K.chains ⊆ K'.chains) (h2 : K'.root = K.root) (h3 : K'.justified = K.justified) (h4 : ∀ a ∈ K'.chains, ∃ b ∈ K.chains, (record r).height a = (record r).height b) {C : Spot r} (hC : C ∈ (K.limits (record r)).cross) : C ∈ (K'.limits (record r)).cross := by
  obtain ⟨hr, X, ⟨hX, hrX, hh⟩, hCX⟩ := hC
  refine ⟨h2.le.trans hr, X, ⟨h1 hX, h2.le.trans hrX, hh.imp (fun hh a ha => ?_) fun ⟨hh, hJ⟩ => ⟨fun a ha => ?_, fun J hJ' => hJ J (h3 ▸ hJ')⟩⟩, hCX⟩
  all_goals
    obtain ⟨b, hb, e⟩ := h4 a ha
    rw [e]
    exact hh b hb

omit [Ordered r] in
/-- A node that has voted during an event did so in one of its calls. -/
private theorem voted_in (hc : Faithful r) {u : V} {k n i : Nat} {e} (he : (eventLog r u k)[i]? = some e) (h0 : (Reads.atCut r u k).node.ac.voted ≠ (n : Int)) (h1 : e.acPre.voted = (n : Int)) :
    ∃ i' < i, ∃ e' ℓ', (eventLog r u k)[i']? = some e' ∧ e'.cut = .ac ℓ' ∧ ℓ'.call ≠ .restart ∧ e'.acPre.voted ≠ (n : Int) ∧ e'.acPost.voted = (n : Int) := by
  have hv := hc.exec
  refine ((event_thread hv u k).through (fun i z => z.2 = (n : Int) → ∃ i' < i, ∃ e' ℓ', (eventLog r u k)[i']? = some e' ∧ e'.cut = .ac ℓ' ∧ ℓ'.call ≠ .restart ∧ e'.acPre.voted ≠ (n : Int) ∧ e'.acPost.voted = (n : Int)) (fun h => (h0 h).elim) fun i e he hfg hI h => ?_).2 i e he h1
  by_cases hp : e.acPre.voted = (n : Int)
  · obtain ⟨i', hi, h⟩ := hI hp
    exact ⟨i', hi.trans (Nat.lt_succ_self i), h⟩
  rcases hcut : e.cut with a | ℓ
  · exact (hp ((congrArg Prod.snd (hfg fun a h => by rw [hcut] at h; cases h)).symm.trans h)).elim
  refine ⟨i, Nat.lt_succ_self i, e, ℓ, he, hcut, fun hr => ?_, hp, h⟩
  obtain ⟨-, -, -, -, -, hh⟩ := call_event hv he
  have h' : e.acPost.voted = (n : Int) := h
  rw [(good_call hc he hcut hh).2.2.1, hr] at h'
  exact hp h'

/-- **A block that a node may cross when it signs, it could cross at its vote**, if it voted in the same tick. -/
private theorem vote_cross (hc : Faithful r) (c W η : Time) {u : V} {t k i : Nat} {e ℓ} (L : LooksAt r u t k i e ℓ) {s : Nat} (ht : t = 4 * (s + 1)) (hvt : e.acPre.voted = ((s + 1 : Nat) : Int)) {C : Spot r} (hC : C ∈ ((knowing r u t).limits (record r)).cross) :
    C ∈ (limits r u (4 * s + 5)).cross := by
  have hv := hc.exec
  have h0 : (Reads.atCut r u k).node.ac.voted ≠ ((s + 1 : Nat) : Int) := by
    rw [atTick_eq hv L.event, ht]
    exact (voted_before hv u (s + 1) _ le_rfl).ne
  obtain ⟨i', hi, e', ℓ', he', hl', hr', h1, h2⟩ := voted_in hc L.entry h0 hvt
  obtain ⟨-, hlim, -, ⟨x, hat⟩, hs, -⟩ := vote_call hc c W η he' hl' hr' h1 h2
  obtain ⟨e1, e2, e3, e4⟩ := vote_same hc L he' hl' hr' hs ht h1 h2 hi.le
  have hat' : EpbsRun.at r u (t + 1) = _ := (congrArg (EpbsRun.at r u) (by omega : t + 1 = 4 * s + 5)).trans hat
  rw [hlim]
  rw [knowing_eq hc L, hat'] at hC
  refine cross_wider ?_ ?_ ?_ ?_ hC
  · exact fun X hX => hX.2
  · exact congrArg (fun F => (⟨⟨Goldilocks.Block.root F⟩, .open⟩ : Spot r)) e2.symm
  · refine congrArg (Option.map onSpot) ?_
    unfold Reading.pairOf
    dsimp only
    rw [show (before r u k i').fg.hj = _ from e3.symm, show (before r u k i').fg.J = _ from e4.symm]
  · rintro X ⟨A, hA, eA, -⟩
    exact ⟨⟨X.block, .open⟩, ⟨⟨A, e1.symm ▸ hA, eA, nofun⟩, ⟨A, hA, eA, nofun⟩⟩, rfl⟩

/-- What `quick` lists contains all that is confirmed early up to a call. -/
private theorem listed_early {u : V} {k i s d : Nat} {e} (he : (eventLog r u k)[i]? = some e) (hs : (params r).slot (evtTime r k) = s) (hk : k < r.2.events.length) (hd : d = 1 ∨ d = 2) {w : Write V (Spot r)}
    (hw : w ∈ done r u s d k ++ ((List.range i).flatMap (atCall r u k)).filterMap (gives r s d (evtTime r k))) : w ∈ (quick r).all u s := by
  have key : w ∈ quick r u s d := by
    refine mem_done.2 ?_
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨l, h1, h2⟩ := mem_done.1 hw
      exact ⟨l, h1.trans hk, h2⟩
    · obtain ⟨m, hm, h⟩ := List.mem_filterMap.1 hw
      obtain ⟨i', hi, hm⟩ := List.mem_flatMap.1 hm
      refine ⟨k, hk, hs, m, ?_, h⟩
      rw [checks_eq]
      exact List.mem_flatMap.2 ⟨i', List.mem_range.2 ((List.mem_range.1 hi).trans (List.getElem?_eq_some_iff.1 he).1), hm⟩
  rcases hd with rfl | rfl
  · exact List.mem_append_left _ key
  · exact List.mem_append_right _ key

/-- The new fast locks of the level, as `count_state` has them. -/
private theorem newLocks_eq {u : V} {j : Nat} {M : Chain.Lock (Spot r)} (hM : M ∈ Optimistic.newLocks ep.k ep.c (committee r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (uses r c W η) (quick r) (run r c W η) u j) :
    M ∈ newly (params r) (limits r u (4 * j + 6)) (committee r c W η) j (fun i _ => (run r c W η).notes u i) (full r c W η u j) ∧ M.kind = "fast" ∧ ∃ X, (run r c W η).result u j = some X := by
  obtain ⟨⟨N, hN, rfl⟩, hb⟩ := hM
  obtain ⟨X, hX, -⟩ := hN.2.2.2.1.1.1
  exact ⟨⟨⟨N, .inr hN, rfl⟩, hb⟩, hN.1, X, hX⟩

/-- **The lock of the last count is still there when a node signs.** -/
private theorem lock_there (hc : Faithful r) (c W η : Time) {u : V} {t k n j : Nat} {e ℓ} (L : LooksAt r u t k n e ℓ) (h3 : 4 * j + 6 ≤ t) (h4 : t ≤ 4 * j + 9) (haw : ∀ w, time r (4 * j) ≤ w → w ≤ time r t → r.1.awake u w = true) {C : Spot r}
    (hw : ∃ M ∈ Optimistic.newLocks ep.k ep.c (committee r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (uses r c W η) (quick r) (run r c W η) u j, C ≤ M.block)
    (hcr : ∀ t', 4 * j + 6 ≤ t' → t' ≤ t → C ∈ (limits r u t').cross) (hcr' : C ∈ ((knowing r u t).limits (record r)).cross)
    (hq : 4 * j + 8 ≤ t → (∀ w ∈ (quick r).all u (j + 2), C ∈ w.limits.cross) ∧ Tolerated (fun _ A => A.ncard) (committee r c W η) (j + 1) ((run r c W η).view (uses r c W η) u (j + 1)) C) :
    ∃ K ∈ (e.acPre : State (Fintype.card V)).locks, K.slot = j ∧ K.fast = true ∧ j + 2 ≤ K.expiry ∧ ∃ X : Spot r, node Slots.Name.root X = K.target ∧ C ≤ X := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.1 L.event
  have hkt : evtTime r k = time r t := evtTime_of_getElem L.event
  obtain ⟨M, hM, hCM⟩ := hw
  obtain ⟨hM, hf, hres⟩ := newLocks_eq hM
  have h6 := hcr _ le_rfl h3
  -- the tick that counts
  obtain ⟨-, -, -, -, -, hh⟩ := call_event hv L.entry
  have hhor : time r t ≤ r.2.horizon := hkt ▸ (Family.cutTime_succ_mem hv hk).2
  have h6t : time r (4 * j + 6) ≤ time r t := time_mono h3
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ((show r.2.ExecutionValid from hv).tick_total u (time r (4 * j + 6)) (mul_nonneg (Int.natCast_nonneg _) hΔ.le) (h6t.trans hhor)
    (fun hf => (hkt ▸ hh : r.2.point.HonestAt u (time r t)) (r.2.faultyAt_mono h6t hf)) (haw _ (time_mono (by omega)) h6t))
  have hil := (List.getElem?_eq_some_iff.1 hi).1
  have hti : evtTime r i = time r (4 * j + 6) := evtTime_of_getElem hi
  obtain ⟨T, c1, c2, since, hlast, K, hK, k1, k2, k3, k4⟩ := count_writes hc hi (fun w a b => haw w a (b.trans h6t)) hM hf (h6.1.trans hCM) hres
  have hci : cut r (4 * j + 6) ≤ i := not_lt.1 fun h => ((lt_cut hv hi).1 h).elim (lt_irrefl _) fun h => absurd h.2 Nat.one_ne_zero
  have one : ∀ l : Nat, r.2.events[l]? = some (Model.Event.tick u (time r (4 * j + 6))) → l = i := fun l h =>
    (List.Nodup.getElem_inj_iff (show r.2.ExecutionValid from hv).toStructuralValid.nodup (hi := (List.getElem?_eq_some_iff.1 h).1) (hj := hil)).1 (by rw [(List.getElem?_eq_some_iff.1 hi).2, (List.getElem?_eq_some_iff.1 h).2])
  have hik : i ≤ k := by
    by_contra h
    have h1 := evtTime_mono hv (not_le.1 h).le hil
    rw [hti, hkt] at h1
    have h2 := one k (by rw [← le_antisymm h1 h6t]; exact L.event)
    omega
  have fin : K ∈ (e.acPre : State (Fintype.card V)).locks → ∃ K ∈ (e.acPre : State (Fintype.card V)).locks, K.slot = j ∧ K.fast = true ∧ j + 2 ≤ K.expiry ∧ ∃ X : Spot r, node Slots.Name.root X = K.target ∧ C ≤ X :=
    fun h => ⟨K, h, k1, k2, k4 ▸ hlast, M.block, k3, hCM⟩
  rcases hik.eq_or_lt with rfl | hik
  · rcases n with _ | n
    · obtain ⟨y, ℓ', e0, -⟩ := event_path hv u hi rfl
      have he := L.entry
      rw [e0] at he
      obtain rfl := Option.some.inj he
      have hl := L.call
      obtain rfl := Goldilocks.Cut.ac.inj hl
      cases L.kind
    · exact fin (by rw [c2 n e L.entry]; exact hK)
  have only : ∀ l : Nat, i + 1 ≤ l → r.2.events[l]? ≠ some (Model.Event.tick u (time r (4 * j + 6))) := fun l hl h => by have := one l h; omega
  rcases lt_or_ge t (4 * j + 8) with h8 | h8
  · -- in the same slot no lock moves
    have hk8 : k < cut r (4 * (j + 1 + 1)) := (lt_cut hv L.event).2 (.inl (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : t < 4 * (j + 1 + 1))) hΔ))
    refine fin ?_
    rw [(locks_late hc u (hci.trans hik.le) hk8 (only k hik)).2 n e L.entry, locks_until hc u (hci.trans (Nat.le_succ i)) only k hik hk8.le, c1]
    exact hK
  -- in the next slot the level moves it, and the node does the same
  obtain ⟨hq1, hq2⟩ := hq h8
  have hslot : (params r).slot (evtTime r k) = j + 1 + 1 := by
    rw [hkt]
    exact slot_at (time_mono (by omega)) (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : t < 4 * (j + 1 + 1 + 1))) hΔ)
  have hlt : evtTime r k < time r (4 * (j + 1) + 6) := by
    rw [hkt]; exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : t < 4 * (j + 1) + 6)) hΔ
  have hk1 : cut r (4 * (j + 1 + 1)) ≤ k := not_lt.1 fun h => by
    have := (event_between (T := 0) hv L.event Nat.one_ne_zero).2 h
    rw [hkt] at this
    exact absurd this (not_lt.2 (time_mono (by omega)))
  have hk2 : k < cut r (4 * (j + 1) + 6) := (lt_cut hv L.event).2 (.inl (hkt ▸ hlt))
  have P := (((begins hc c W η u (j + 1)).cuts hc hk1 hk2.le).event hc fun _ _ _ _ => ⟨hslot, hlt⟩).2 n e L.entry
  have h0 : HeldTo M.last C (first r c W η u (j + 1)) := by
    obtain ⟨X, hX⟩ := hres
    refine ⟨M, ⟨?_, hlast⟩, hf, rfl, hCM⟩
    change M ∈ (after r c W η u j).older
    rw [after_some hX]
    exact .inr hM
  obtain ⟨S, hS, KS⟩ : ∃ S, HeldTo M.last C S ∧ Tracks { before r u k n with ac := e.acPre } (j + 1) S := by
    have w1 := held_writing hc (s := j + 1) _ _ h0 fun w hw => hq1 w (listed_early L.entry hslot hk (.inl rfl) hw)
    rcases P.2 with ⟨-, -, KS⟩ | ⟨hvt, hu, -, KS⟩
    · exact ⟨_, w1, KS⟩
    · have h9 : C ∈ (limits r u (4 * (j + 1) + 5)).cross := by
        rcases h8.eq_or_lt with h8 | h8
        · exact vote_cross hc c W η L (s := j + 1) (by omega) hvt hcr'
        · exact hcr _ (by omega) (by omega)
      exact ⟨_, held_writing hc (s := j + 1) _ _ (held_voting hc hu h9 hq2 w1) fun w hw => hq1 w (listed_early L.entry hslot hk (.inr rfl) hw), KS⟩
  obtain ⟨M', hM', f1, f2, f3⟩ := hS
  have hroot : (before r u k n).root ≤ C := by rw [knowing_eq hc L] at hcr'; exact hcr'.1
  obtain ⟨K', hK', X, g1, g2, g3, g4, g5⟩ := KS.1.there .lt M' hM' (hroot.trans f3)
  have g6 := (g5 f1).1
  have hle : cut r (4 * (j + 1)) ≤ i + 1 := (cut_le (time_mono (by omega))).trans (hci.trans (Nat.le_succ i))
  have g7 := (later_slots hc hle (by rw [c1]; exact since) k hik).2 n e L.entry K' hK' g6 (g4.symm.trans f2)
  have g8 := Nat.compare_eq_lt.1 g1
  exact ⟨K', hK', by omega, g6, by rw [← g4, f2]; exact hlast, X, g2, f3.trans g3⟩

/-! ## What the node signs for -/

/-- **A node signs for the block of its last fast lock, or for a higher one**, in a healthy run. -/
theorem highest (hc : Faithful r) (ho : (honest r).Nonempty) (c W η : Time) {X : ℕ+} {gst till : Time} {s₀ : Nat} (h : ServiceRun r X gst s₀ till) {z : Nat} (hz : time r z ≤ till) :
    let locks := TodayEpbsQuick.signerLocks slot Slots.Name.root ep.k ep.c (committee r c W η) (record r) (knows r) (quick r) (run r c W η) (mail r)
    ∀ t, 4 * s₀ ≤ t → t ≤ z → ∀ u ∈ honestBy r t, (votes r).turn u t → ∀ j, 4 * j + 6 ≤ t → t ≤ 4 * j + 9 →
      ∀ C, locks.writes u j C → (∀ t', 4 * j + 6 ≤ t' → t' ≤ t → C ∈ ((knows r u t').limits (record r)).cross) → C ∈ (((votes r).knows u t).limits (record r)).cross →
        (4 * j + 8 ≤ t → (∀ l ∈ locks.early u (j + 2), C ∈ l.cross) ∧ Tolerated (fun _ A => A.ncard) (committee r c W η) (j + 1) ((run r c W η).view locks.ballot u (j + 1)) C) →
          ∃ X, (votes r).source u t = some X ∧ C ≤ X := by
  classical
  intro locks t h1 h2 u hu ⟨k, n, e, ℓ, L⟩ j h3 h4 C hw hcr hcr' hq
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  have hcr' : C ∈ ((knowing r u t).limits (record r)).cross := hcr'
  have hkt : evtTime r k = time r t := evtTime_of_getElem L.event
  have hhor : time r t ≤ till := (time_mono h2).trans hz
  have haw : ∀ w, time r (4 * j) ≤ w → w ≤ time r t → r.1.awake u w = true := fun w a b => by
    refine h.service.awake u w ?_ (b.trans hhor) fun hf => hu (r.2.point.faultyAt_mono b hf)
    have r1 : max gst 0 + catchUp r + 1 ≤ time r (4 * s₀) := h.ready
    have c12 := catchUp_ge (r := r)
    have r2 : time r (4 * s₀) ≤ time r (4 * j + 9) := time_mono (by omega)
    have r3 : time r (4 * j + 9) = time r (4 * j) + 9 * r.1.ΔAC := by unfold time; push_cast; ring
    linarith [catchUp_ge (r := r)]
  obtain ⟨K, hK, k1, k2, k3, X, eX, hCX⟩ := lock_there hc c W η L h3 h4 haw hw hcr hcr' fun h8 => ⟨fun w hw => (hq h8).1 _ ⟨w, hw, rfl⟩, (hq h8).2⟩
  obtain ⟨m, g, hfg, hhas, hkn, hf, hac, her⟩ := good_look hc L
  have S := g.sees hc
  set Φ := m.fg.toFrame with hΦ
  have hΦe : eraseFrame ℓ.frame = Φ := by rw [hf]; exact g.fine.frame
  -- the node may cross `C` with all that it has
  have hC : C ∈ (m.known.limits (record r)).cross := by
    rw [knowing_eq hc L] at hcr'
    rw [hkn]
    refine cross_wider ?_ ?_ ?_ ?_ hcr'
    · exact fun X hX => hX.1
    · rfl
    · rfl
    · rintro X ⟨A, hA, eA, -⟩
      exact ⟨⟨X.block, .open⟩, ⟨⟨A, hA, eA, nofun⟩, ⟨A, (tree_kept hc L).1 hA, eA, nofun⟩⟩, rfl⟩
  have hCi := S.cross_in (sp := params r) hC
  -- all locks of the node are on one chain
  obtain ⟨held, chain⟩ := entry_lockChain hv u k n e L.entry
  rw [← before_fg, ← hfg] at chain
  replace chain : AC.LockChain (sp := params r) Φ e.acPre := (congrArg (fun F => AC.LockChain (sp := params r) F e.acPre) g.fine.frame).mp chain
  rw [← before_fg, ← hfg] at held
  have hKm : K ∈ m.ac.locks := by rw [hac]; exact hK
  have hXi : In Slots.Name.root Φ X := by
    obtain ⟨A, hA, eA⟩ := held K hK
    exact (g.inFrame hc X).2 ⟨⟨A, hA, eA.trans (congrArg Node.root eX).symm⟩, hC.1.trans hCX⟩
  have hslot : (params r).slot (time r t) ≤ j + 2 := by
    refine Nat.lt_succ_iff.1 (Int.ofNat_lt.1 (not_le.1 fun h' => ?_))
    have h5 := (ProtocolBlocks.ts_le_iff_le_slot (params r) (mul_nonneg (Int.natCast_nonneg t) hΔ.le) (j + 3 : Nat)).2 h'
    have h6 : (params r).ts (j + 3 : Nat) = time r (4 * j + 12) := by
      change 4 * r.1.ΔAC * ((j + 3 : Nat) : Int) = ((4 * j + 12 : Nat) : Int) * r.1.ΔAC
      push_cast; ring
    rw [h6] at h5
    exact absurd h5 (not_le.2 (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : t < 4 * j + 12)) hΔ))
  obtain ⟨Y, hY⟩ := moves_to (sp := params r) S (g.root_cross hc) (hC.1.trans hCX)
  have hCY : C ≤ Y := hY.2 ⟨hC, hCX⟩
  have hKl := (live_iff (sp := params r) (t := time r t) S).2 ⟨K, hKm, hslot.trans k3, X, Y, hXi, eX, hY, rfl⟩
  -- so it finds something, and this is not below `C`
  set p : Node → Prop := fun x => AC.domain (params r) m.ac Φ Φ.tree x ∧ ∃ l ∈ AC.live (params r) m.ac Φ (time r t), l.fast ∧ (params r).slot (time r t) ≤ l.slot + 2 ∧ Extends Φ x l.target with hp
  have hroot : ∀ y, p y → ∃ A ∈ Φ.tree, A.root = y.root := fun y hy => let ⟨⟨A, hA, eA, _⟩, _⟩ := hy; ⟨A, hA.1, eA⟩
  have hpC : p (node Slots.Name.root C) := ⟨S.cross_all.1 hC, _, hKl, k2, by dsimp only; rw [k1]; exact hslot, (S.extends_iff hCi (S.cross_in (sp := params r) hY.1.1)).2 hCY⟩
  obtain ⟨x, hx⟩ := Confirmation.deepest_exists S.ok.finite hpC hroot
  obtain ⟨G, rfl, hGi, hpG, top⟩ := S.deepest_from (onPayload := onPayload (r := r)) hroot hx
  have hCG : C ≤ G := by
    refine top C hCi hpC ?_
    obtain ⟨-, l', hl', -, -, hGl⟩ := hpG
    obtain ⟨K', hK', -, X', Y', hX', eX', hY', rfl⟩ := (live_iff (sp := params r) S).1 hl'
    have hGX : G ≤ X' := ((S.extends_iff hGi (S.cross_in (sp := params r) hY'.1.1)).1 hGl).trans hY'.1.2
    have hK' : K' ∈ (e.acPre : State (Fintype.card V)).locks := by rw [hac] at hK'; exact hK'
    have hT := Reading.tree (sound hc)
    rcases AC.locksComparable_iff.1 (AC.lockChain_iff.1 chain) K hK K' hK' (eX ▸ hXi) (eX' ▸ hX') with h5 | h5
    · rw [← eX, ← eX'] at h5
      exact tree hT _ _ _ (hCX.trans ((S.extends_iff hXi hX').1 h5)) hGX
    · rw [← eX, ← eX'] at h5
      exact tree hT _ _ _ hCX (hGX.trans ((S.extends_iff hX' hXi).1 h5))
  have hj : AC.joined (params r) m.ac (time r t) := by
    have hr : ℓ.call ≠ .restart := by rw [L.kind]; nofun
    have e1 : m.ac.restartTime = (Reads.atCut r u k).node.ac.restartTime := (congrArg State.restartTime hac).trans (call_votes hc L.entry L.call hr).2.1
    unfold AC.joined
    rw [e1]
    have hk := (List.getElem?_eq_some_iff.1 L.event).1
    rcases restartTime_atCut (r := r) u k with h5 | ⟨l, hli, w, hlu, h5⟩ <;> rw [h5]
    · exact bot_le
    refine WithBot.coe_le_coe.2 ?_
    have h6 : l < cut r (4 * j) := not_le.1 fun h6 => no_restart hv haw h6 ((evtTime_mono hv hli.le hk).trans_eq hkt) w hlu
    have h7 : w ≤ time r (4 * j) := ((lt_cut hv hlu).1 h6).elim le_of_lt fun h => h.1.le
    refine h7.trans ?_
    have h8 : j + 1 ≤ (params r).slot (time r t) := by
      refine Int.ofNat_le.1 ((ProtocolBlocks.ts_le_iff_le_slot (params r) (mul_nonneg (Int.natCast_nonneg t) hΔ.le) (j + 1 : Nat)).1 (le_of_eq_of_le ?_ (time_mono (r := r) (by omega : 4 * j + 4 ≤ t))))
      change 4 * r.1.ΔAC * ((j + 1 : Nat) : Int) = ((4 * j + 4 : Nat) : Int) * r.1.ΔAC
      push_cast; ring
    change ((4 * j : Nat) : Int) * r.1.ΔAC ≤ 4 * r.1.ΔAC * (((params r).slot (time r t) : Int) - 1)
    have : (j : Int) ≤ ((params r).slot (time r t) : Int) - 1 := by omega
    calc ((4 * j : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * (j : Int) := by push_cast; ring
      _ ≤ _ := Int.mul_le_mul_of_nonneg_left this (by linarith)
  have hfind : Finds r u t (node Slots.Name.root G) := by
    refine ⟨k, n, e, ℓ, L, ?_⟩
    unfold foundIn
    dsimp only
    rw [hkt, hΦe, ← hac, ite_eq_left hj]
    exact hx
  refine ⟨_, (source_iff hc).2 ⟨_, hfind, rfl⟩, ?_⟩
  rw [spot_node]
  unfold onPaper
  split
  · exact hCG
  rename_i hnot
  rcases (show _ ∨ _ from hCG) with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · -- the place itself is on paper
    rcases h6 with h6 | h6
    · exact .inl ⟨h5, .inl h6⟩
    · refine (hnot ?_).elim
      obtain ⟨-, Z, ⟨hZ, -⟩, hCZ⟩ := hcr'
      rw [knowing_eq hc L] at hZ
      obtain ⟨_, g'⟩ := good_any hc ho u (t + 1)
      exact (Place.ext h5 h6 : C = G) ▸ has_below hc g' hZ.2 hCZ
  · exact .inr ⟨h5, h6⟩

/-- info: 'Consensus.Layers.Slots.EpbsRun.highest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms highest

end Consensus.Layers.Slots.EpbsRun
end
