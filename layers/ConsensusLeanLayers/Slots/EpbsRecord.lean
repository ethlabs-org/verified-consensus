module
public import ConsensusLeanLayers.Slots.EpbsCarry
public import ConsensusLeanLayers.Slots.EpbsRuns
public import ConsensusLeanLayers.Optimistic.Output
import ConsensusLeanLayers.Slots.EpbsCounts
import ConsensusLeanLayers.Check.QuickChain
import ConsensusLeanLayers.Check.EpbsWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The record of an ePBS node through a run

A node replaces its record by what it confirms, early or at a count, unless this is part of the
record already. The level does the same (`Chain.Run.record`, `Quick.renews`). So both have the same
record whenever a slot begins (`record_start`), and after each early confirmation
(`record_until`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} [Nonempty V] [Ordered r]

/-! ## One change of the record -/

section
variable {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

open Classical in
theorem optimistic_record {o : Option Node} (e : Confirmation.optimisticSelect sp Φ t (AC.joined sp A t) (AC.veto sp A Φ t) (A.headView Φ (sp.slot t) ⊤) = o) :
    (AC.optimistic sp A Φ t).latestConfirmed = o.elim A.latestConfirmed fun x => if Extends Φ x A.latestConfirmed then A.latestConfirmed else x := by
  subst e
  unfold AC.optimistic
  dsimp only
  split_ifs with hg
  all_goals
    change (match Confirmation.optimisticSelect sp Φ t (AC.joined sp A t) (AC.veto sp A Φ t) (A.headView Φ (sp.slot t) ⊤) with | none => _ | some x => _ : State sp.n).latestConfirmed = _
    rcases Confirmation.optimisticSelect sp Φ t (AC.joined sp A t) (AC.veto sp A Φ t) (A.headView Φ (sp.slot t) ⊤) with _ | x
    · rfl
    · dsimp only [Option.elim]
      unfold AC.record
      split_ifs <;> rfl
end

open Classical in
/-- **What becomes of the record `E`** when a node with the places `has` confirms `C`. -/
@[expose] noncomputable def renewed (has : Set (Spot r)) (R C E : Spot r) : Spot r := if C ≤ E ∧ InTree has R E then E else C

namespace Good
variable {t : Time} {m : Moment r}

omit [Ordered r] in
theorem finds_eq (h : Good t m) : finds t m = Confirmation.optimisticSelect (params r) m.fg.toFrame t (AC.joined (params r) m.ac t) (AC.veto (params r) m.ac m.fg.toFrame t) (m.ac.headView m.fg.toFrame ((params r).slot t) ⊤) := by
  unfold finds
  rw [show eraseFrame m.fg.toFrame = m.fg.toFrame from h.fine.frame]

/-- **The record of a node is part of a block** as today's node and the level say it. `has` are places that the node has by some later time. -/
theorem renews (hc : Faithful r) (h : Good t m) {x y : Node} (hx : ∃ B ∈ m.fg.toFrame.tree, B.root = x.root) (hy : ∃ B ∈ m.fg.tree, B.root = y.root) {has : Set (Spot r)} (hh : spot r y ∈ has) :
    Extends m.fg.toFrame x y ↔ spot r x ≤ spot r y ∧ InTree has m.root (spot r y) := by
  have S := h.sees hc
  have F := h.inFrame hc
  have hX : In Slots.Name.root m.fg.toFrame (spot r x) := hx
  constructor
  · intro e
    rw [← node_spot (r := r) x] at e
    obtain ⟨Y, h1, h2, h3⟩ := (S.extends_node hX).1 e
    obtain rfl : Y = spot r y := S.node_inj (h1.trans (node_spot y).symm)
    exact ⟨h3, hh, S.root_le h2⟩
  · rintro ⟨h1, -, h2⟩
    have hY : In Slots.Name.root m.fg.toFrame (spot r y) := (F _).2 ⟨hy, h2⟩
    have := (S.extends_iff hX hY).2 h1
    rwa [node_spot, node_spot] at this

omit [Ordered r] in
/-- What a check finds is a block of the node. -/
theorem finds_in (h : Good t m) {x : Node} (hx : finds t m = some x) : ∃ B ∈ m.fg.toFrame.tree, B.root = x.root := by
  rw [h.finds_eq] at hx
  unfold Confirmation.optimisticSelect at hx
  dsimp only at hx
  split_ifs at hx with hg
  obtain ⟨⟨B, hB, -, e, -⟩, -⟩ := (Confirmation.deepest_spec hx).1
  exact ⟨B, hB, e⟩

/-- **A check** renews the record. -/
theorem check_record (hc : Faithful r) (h : Good t m) (hE : ∃ B ∈ m.fg.tree, B.root = m.ac.latestConfirmed.root) {has : Set (Spot r)} (hh : spot r m.ac.latestConfirmed ∈ has) :
    spot r (AC.optimistic (params r) m.ac m.fg.toFrame t).latestConfirmed = (finds t m).elim (spot r m.ac.latestConfirmed) fun x => renewed has m.root (spot r x) (spot r m.ac.latestConfirmed) := by
  rw [optimistic_record h.finds_eq.symm]
  rcases hx : finds t m with _ | x
  · rfl
  dsimp only [Option.elim]
  have key := h.renews hc (h.finds_in hx) hE hh
  unfold renewed
  by_cases h1 : Extends m.fg.toFrame x m.ac.latestConfirmed
  · rw [ite_eq_left h1, ite_eq_left (key.1 h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt key.2 h1)]
end Good

/-! ## Until the count -/

section
variable (r)
/-- What these checks write in slot `s`. -/
@[expose] noncomputable def written (s d : Nat) (ms : List (Nat × Moment r)) : List (Write V (Spot r)) := ms.filterMap fun x => gives r s d (evtTime r x.1) x.2

/-- What these writes make of the record `E`. -/
@[expose] noncomputable def recorded (has : Set (Spot r)) (E : Spot r) (ws : List (Write V (Spot r))) : Spot r := ws.foldl (fun E w => renewed has w.limits.root w.block E) E
end

omit [Nonempty V] [Ordered r] in
/-- No node counts a slot between the start of a slot and its count. -/
theorem no_count (hv : (epbsSystem ep V).Valid r) {T T' : Nat} (hT : ∀ s, 4 * s + 6 < T ∨ T' ≤ 4 * s + 6) (v : V) (k s : Nat) (h1 : cut r T ≤ k) (h2 : k < cut r T') : r.2.events[k]? ≠ some (Model.Event.tick v (time r (4 * s + 6))) := by
  intro h
  have h3 := (event_between (T' := T') hv h Nat.one_ne_zero).1 h1
  have h4 := (event_between (T := T) hv h Nat.one_ne_zero).2 h2
  rw [show evtTime r k = _ from evtTime_of_getElem h] at h3 h4
  rcases hT s with h | h
  · exact absurd h3 (not_le.2 (mul_lt_mul_of_pos_right (by exact_mod_cast h) r.1.ΔAC_pos))
  · exact absurd h4 (not_lt.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h) r.1.ΔAC_pos.le))

/-- **From the start of slot `s + 1` until the count of slot `s`** the record is renewed by each early confirmation, first by those before the vote. -/
theorem record_until (hc : Faithful r) {v : V} {s : Nat} {has : Set (Spot r)} (hw : ∀ w ∈ (quick r).all v (s + 1), w.block ∈ has) (hE : spot r (Reads.atCut r v (cut r (4 * (s + 1)))).node.ac.latestConfirmed ∈ has)
    (hB : ∃ B ∈ (Reads.atCut r v (cut r (4 * (s + 1)))).node.fg.tree, B.root = (Reads.atCut r v (cut r (4 * (s + 1)))).node.ac.latestConfirmed.root) {k : Nat} (h1 : cut r (4 * (s + 1)) ≤ k) (h2 : k ≤ cut r (4 * s + 6)) :
    let N := (Reads.atCut r v k).node
    (N.ac.voted ≠ ((s + 1 : Nat) : Int) ∧ done r v (s + 1) 2 k = [] ∨ N.ac.voted = ((s + 1 : Nat) : Int)) ∧ (∃ B ∈ N.fg.tree, B.root = N.ac.latestConfirmed.root) ∧ spot r N.ac.latestConfirmed ∈ has ∧
      spot r N.ac.latestConfirmed = recorded r has (spot r (Reads.atCut r v (cut r (4 * (s + 1)))).node.ac.latestConfirmed) (done r v (s + 1) 1 k ++ done r v (s + 1) 2 k) := by
  have hv := hc.exec
  set E := spot r (Reads.atCut r v (cut r (4 * (s + 1)))).node.ac.latestConfirmed with hE'
  let I : List (Nat × Moment r) → Moment r → Prop := fun ms m =>
    (m.ac.voted ≠ ((s + 1 : Nat) : Int) ∧ written r (s + 1) 2 ms = [] ∨ m.ac.voted = ((s + 1 : Nat) : Int)) ∧ (∃ B ∈ m.fg.tree, B.root = m.ac.latestConfirmed.root) ∧ spot r m.ac.latestConfirmed ∈ has ∧
      spot r m.ac.latestConfirmed = recorded r has E (written r (s + 1) 1 ms ++ written r (s + 1) 2 ms)
  have slot_of : ∀ {l j e ℓ m}, cut r (4 * (s + 1)) ≤ l → l < cut r (4 * s + 6) → CheckAt v l j e ℓ m → (params r).slot (evtTime r l) = s + 1 := fun {l j e ℓ m} a b C => by
    obtain ⟨-, hnr, -⟩ := call_node hv C.entry C.call C.move
    obtain ⟨ev, hev, hy⟩ := log_event C.entry
    have hp : ev.phase ≠ 0 := by
      cases ev with
      | restart w t => obtain rfl : w = v := hy; exact (hnr t hev).elim
      | _ => nofun
    exact slot_at ((event_between (T' := 0) hv hev hp).1 a) (((event_between (T := 0) hv hev hp).2 b).trans_le (time_mono (by omega)))
  have H : Carries v (cut r (4 * (s + 1))) (cut r (4 * s + 6)) I := by
    refine ⟨fun l s' a b => no_count hv (fun s'' => by omega) v l s' a b, ?_, ?_, ?_⟩
    · rintro ms m m' e ht ⟨h1, ⟨B, hB, hB'⟩, h3, h4⟩
      have e1 : m'.ac.latestConfirmed = m.ac.latestConfirmed := congrArg Prod.fst e
      have e2 : m'.ac.voted = m.ac.voted := congrArg Prod.snd e
      change (m'.ac.voted ≠ _ ∧ _ ∨ m'.ac.voted = _) ∧ _
      rw [e1, e2]
      exact ⟨h1, ⟨B, ht hB, hB'⟩, h3, h4⟩
    · rintro ms l j e ℓ m a b C hm ⟨h1, h2, h3, h4⟩
      have hs := slot_of a b C
      have hk := (List.getElem?_eq_some_iff.1 (log_event C.entry).choose_spec.1).1
      have hvo : (AC.optimistic (params r) m.ac m.fg.toFrame (evtTime r l)).voted = m.ac.voted := AC.optimistic_voted ..
      have hrec := C.good.check_record hc h2 h3
      have split : ∀ d, written r (s + 1) d (ms ++ [(l, m)]) = written r (s + 1) d ms ++ (gives r (s + 1) d (evtTime r l) m).toList := fun d => by
        unfold written
        rw [List.filterMap_append]
        refine congrArg _ ?_
        cases h : gives r (s + 1) d (evtTime r l) m <;> simp [h]
      change (_ ≠ _ ∧ _ ∨ _ = _) ∧ _
      dsimp only
      rw [hvo, split 1, split 2]
      rcases hx : finds (evtTime r l) m with _ | x
      · have g : ∀ d, gives r (s + 1) d (evtTime r l) m = none := fun d => by unfold gives; rw [hx]; split <;> rfl
        rw [hx] at hrec
        have e : (AC.optimistic (params r) m.ac m.fg.toFrame (evtTime r l)).latestConfirmed = m.ac.latestConfirmed := by
          rw [optimistic_record (C.good.finds_eq.symm.trans hx)]; rfl
        rw [g, g, e, Option.toList_none, List.append_nil, List.append_nil]
        exact ⟨h1, h2, h3, h4⟩
      rw [hx] at hrec
      dsimp only [Option.elim] at hrec
      -- the new record is the old one or what was found
      have new : ∃ B ∈ m.fg.tree, B.root = (AC.optimistic (params r) m.ac m.fg.toFrame (evtTime r l)).latestConfirmed.root := by
        rw [optimistic_record (C.good.finds_eq.symm.trans hx)]
        dsimp only [Option.elim]
        split
        · exact h2
        · obtain ⟨B, hB, e⟩ := C.good.finds_in hx; exact ⟨B, hB.1, e⟩
      have mem : ∀ {d}, (d = 1 ∧ m.ac.voted ≠ ((s + 1 : Nat) : Int) ∨ d = 2 ∧ m.ac.voted = ((s + 1 : Nat) : Int)) → spot r x ∈ has := fun {d} hd => by
        have : write m (s + 1) d x ∈ quick r v (s + 1) d := mem_quick.2 ⟨l, hk, hs, m, hm, hd, x, hx, rfl⟩
        change (write m (s + 1) d x).block ∈ has
        refine hw _ (List.mem_append.2 ?_)
        rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [.inl this, .inr this]
      have stay : spot r x ∈ has → spot r (AC.optimistic (params r) m.ac m.fg.toFrame (evtTime r l)).latestConfirmed ∈ has := fun h => by
        rw [hrec]; unfold renewed; split; exacts [h3, h]
      have add : ∀ d ws, recorded r has E (ws ++ [write m (s + 1) d x]) = renewed has m.root (spot r x) (recorded r has E ws) := fun d ws => List.foldl_append
      by_cases hvm : m.ac.voted = ((s + 1 : Nat) : Int)
      · have g1 : gives r (s + 1) 1 (evtTime r l) m = none := ite_eq_right fun h => h.elim (fun h => h.2 hvm) fun h => absurd h.1 (by decide)
        have g2 : gives r (s + 1) 2 (evtTime r l) m = some (write m (s + 1) 2 x) := (ite_eq_left (.inr ⟨rfl, hvm⟩)).trans (by rw [hx]; rfl)
        rw [g1, g2, Option.toList_none, List.append_nil, Option.toList_some, ← List.append_assoc, add, ← h4]
        exact ⟨.inr hvm, new, stay (mem (.inr ⟨rfl, hvm⟩)), hrec⟩
      · have g1 : gives r (s + 1) 1 (evtTime r l) m = some (write m (s + 1) 1 x) := (ite_eq_left (.inl ⟨rfl, hvm⟩)).trans (by rw [hx]; rfl)
        have g2 : gives r (s + 1) 2 (evtTime r l) m = none := ite_eq_right fun h => h.elim (fun h => absurd h.1 (by decide)) fun h => hvm h.2
        have h5 := (h1.resolve_right hvm).2
        rw [h5, List.append_nil] at h4
        rw [g1, g2, h5, Option.toList_none, List.append_nil, List.append_nil, Option.toList_some, add, ← h4]
        exact ⟨.inl ⟨hvm, rfl⟩, new, stay (mem (.inl ⟨rfl, hvm⟩)), hrec⟩
    · rintro ms l j e ℓ m U a b C - - - ⟨q, rfl⟩ ⟨h1, h2, h3, h4⟩
      exact ⟨.inr (congrArg Int.ofNat (slot_of a b C)), h2, h3, h4⟩
  have start : I [] (cutAt r v (cut r (4 * (s + 1)))) := ⟨.inl ⟨(voted_before hv v (s + 1) _ le_rfl).ne, rfl⟩, hB, hE, rfl⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h1
  have key := H.cuts hc start h2
  -- the checks are those that `quick` lists
  have none' : ∀ d, done r v (s + 1) d (cut r (4 * (s + 1))) = [] := fun d => by
    refine List.flatMap_eq_nil_iff.2 fun l hl => ?_
    obtain ⟨hl, hs⟩ := List.mem_filter.1 hl
    refine List.filterMap_eq_nil_iff.2 fun m hm => ?_
    obtain ⟨j, e, ℓ, C⟩ := check_at hc hm
    obtain ⟨-, hnr, -⟩ := call_node hv C.entry C.call C.move
    obtain ⟨ev, hev, hy⟩ := log_event C.entry
    have hp : ev.phase ≠ 0 := by
      cases ev with
      | restart w t => obtain rfl : w = v := hy; exact (hnr t hev).elim
      | _ => nofun
    have h3 := (event_between (T := 0) hv hev hp).2 (List.mem_range.1 hl)
    have h4 := (ProtocolBlocks.ts_le_iff_le_slot (params r) (Family.cutTime_succ_mem hv (List.getElem?_eq_some_iff.1 hev).1).1 (s + 1 : Nat)).2 (Int.ofNat_le.2 (of_decide_eq_true hs).ge)
    refine absurd h3 (not_lt.2 (le_of_eq_of_le ?_ h4))
    change ((4 * (s + 1) : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int)
    push_cast; ring
  have same : ∀ d n, cut r (4 * (s + 1)) + n ≤ cut r (4 * s + 6) → written r (s + 1) d (checksFrom r v (cut r (4 * (s + 1))) n) = done r v (s + 1) d (cut r (4 * (s + 1)) + n) := by
    intro d n
    induction n with
    | zero => exact fun _ => (none' d).symm
    | succ n ih =>
      intro hn
      have hd : (params r).slot (evtTime r (cut r (4 * (s + 1)) + n)) = s + 1 ∨ checks r v (cut r (4 * (s + 1)) + n) = [] := by
        rcases hm : checks r v (cut r (4 * (s + 1)) + n) with _ | ⟨m, ms⟩
        · exact .inr rfl
        · obtain ⟨j, e, ℓ, C⟩ := check_at hc (hm ▸ List.mem_cons_self : m ∈ checks r v (cut r (4 * (s + 1)) + n))
          exact .inl (slot_of (Nat.le_add_right _ _) (by omega) C)
      rw [show cut r (4 * (s + 1)) + (n + 1) = cut r (4 * (s + 1)) + n + 1 from rfl, done_succ _ _ _ _ hd, ← ih (by omega)]
      unfold checksFrom written
      rw [List.range_succ, List.flatMap_append, List.filterMap_append]
      refine congrArg _ ?_
      rw [List.flatMap_singleton, List.filterMap_map]
      rfl
  dsimp only [I] at key
  rw [same 1 n h2, same 2 n h2] at key
  exact key

/-! ## The count -/

section
variable {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

open Classical in
/-- What a count makes of the record. -/
theorem regular_record (s : Nat) {o : Option Node} (e : Confirmation.getConfirmation Φ s (EpbsRules.counts sp A Φ s) = o) :
    (AC.regular sp A Φ t s).latestConfirmed = o.elim A.latestConfirmed fun x => if AC.veto sp A Φ t x ∨ Extends Φ x A.latestConfirmed then A.latestConfirmed else x := by
  subst e
  unfold AC.regular
  dsimp only
  change (match Confirmation.getConfirmation Φ s (EpbsRules.counts sp A Φ s) with | none => _ | some x => _ : State sp.n).latestConfirmed = _
  rcases Confirmation.getConfirmation Φ s (EpbsRules.counts sp A Φ s) with _ | x
  · rfl
  · dsimp only [Option.elim]
    by_cases h1 : AC.veto sp A Φ t x
    · rw [ite_eq_left (Or.inl h1), ite_eq_left h1]
    · rw [ite_eq_right h1]
      unfold AC.record
      by_cases h2 : Extends Φ x A.latestConfirmed
      · rw [ite_eq_left (Or.inr h2)]
        change (if Extends Φ x A.latestConfirmed then _ else _ : State sp.n).latestConfirmed = _
        rw [ite_eq_left h2]
      · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩)]
        change (if Extends Φ x A.latestConfirmed then _ else _ : State sp.n).latestConfirmed = _
        rw [ite_eq_right h2]

/-- What a tick at the count does to the record. -/
theorem tick_record (k : Fin sp.n) (hΔ : 0 < sp.Δ) (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ) (h0 : sp.slot t ≠ 0) :
    (AC.joined sp A t → (AC.tick sp A Φ t k).1.latestConfirmed = (AC.regular sp A Φ t (sp.slot t - 1)).latestConfirmed) ∧ (¬ AC.joined sp A t → (AC.tick sp A Φ t k).1.latestConfirmed = A.latestConfirmed) := by
  classical
  unfold AC.tick
  dsimp only
  constructor
  · intro hj
    rw [ite_eq_right (not_not.2 hj), ite_eq_right fun h => ?_, ite_eq_left ht, ite_eq_right h0]
    · split
      · exact congrArg Prod.fst (receive_kept _ _ _)
      · rfl
    · linarith
  · intro hj
    rw [ite_eq_left hj]

/-- **From 2 delays on** no call but the count changes the record. -/
theorem step_record (k : Fin sp.n) (hΔ : 0 < sp.Δ) (h : sp.ts (sp.slot t) + 2 * sp.Δ ≤ t) (c : (epbsAC sp).Call) (ht : c ≠ .tick) : ((epbsAC sp).step k A Φ t c).1.latestConfirmed = A.latestConfirmed := by
  have try' : ∀ (A : State sp.n) (Φ : Frame sp.n), (AC.tryHead sp A Φ t k).1.latestConfirmed = A.latestConfirmed := fun A Φ => by
    rcases tries (A := A) (Φ := Φ) (t := t) k with h1 | ⟨⟨-, -, h1⟩, -⟩
    · rw [h1]
    · exfalso; linarith
  have opt : ∀ (A : State sp.n) (Φ : Frame sp.n), (AC.optimistic sp A Φ t).latestConfirmed = A.latestConfirmed := fun A Φ => by
    refine optimistic_record (o := none) ?_
    unfold Confirmation.optimisticSelect
    dsimp only
    exact ite_eq_right fun h' => absurd h'.2.2 (not_lt.2 h)
  have same := fun c => congrArg Prod.fst (taking_kept A t c)
  cases c with
  | message m => exact (try' _ _).trans ((opt _ _).trans (same (.message m)))
  | block B => exact (try' _ _).trans ((opt _ _).trans (same (.block B)))
  | tick => exact absurd rfl ht
  | proposal =>
    obtain ⟨qs, hq, -⟩ := AC.proposal_eq sp (A := eraseState A) (Φ := eraseFrame Φ) (t := t)
    exact (congrArg State.latestConfirmed hq).trans rfl
  | toFG => rfl
  | restart => rfl
end

/-- After the count the record stays until the slot is over. -/
theorem record_late (hc : Faithful r) {v : V} {s i k : Nat} (h1 : cut r (4 * s + 6) ≤ i) (hk : i ≤ k) (h2 : k ≤ cut r (4 * (s + 1 + 1))) (hn : ∀ l : Nat, i ≤ l → l < k → r.2.events[l]? ≠ some (Model.Event.tick v (time r (4 * s + 6)))) :
    (Reads.atCut r v k).node.ac.latestConfirmed = (Reads.atCut r v i).node.ac.latestConfirmed := by
  have hv := hc.exec
  have H : Carries v i k fun _ (m : Moment r) => m.ac.latestConfirmed = (Reads.atCut r v i).node.ac.latestConfirmed := by
    refine ⟨fun l s' a b h => ?_, fun _ _ _ e _ h => (congrArg Prod.fst e).trans h, fun _ l j e ℓ m a b C hm h => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, e⟩ h => by rw [e]; exact h⟩
    · have e := evtTime_of_getElem h
      rcases Nat.lt_trichotomy s' s with h3 | rfl | h3
      · have := (event_between (T' := 0) hv h Nat.one_ne_zero).1 (h1.trans a)
        rw [show evtTime r l = _ from e] at this
        exact absurd this (not_le.2 (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 4 * s' + 6 < 4 * s + 6)) r.1.ΔAC_pos))
      · exact hn l a b h
      · have := (event_between (T := 0) hv h Nat.one_ne_zero).2 (b.trans_le h2)
        rw [show evtTime r l = _ from e] at this
        exact absurd this (not_lt.2 (time_mono (by omega)))
    · refine (optimistic_record (C.good.finds_eq.symm.trans ?_ : _ = none)).trans h
      by_contra hf
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hf
      obtain ⟨-, hnr, -⟩ := call_node hv C.entry C.call C.move
      obtain ⟨ev, hev, hy⟩ := log_event C.entry
      have hp : ev.phase ≠ 0 := by
        cases ev with
        | restart w t => obtain rfl : w = v := hy; exact (hnr t hev).elim
        | _ => nofun
      have h3 := (event_between (T' := 0) hv hev hp).1 (h1.trans a)
      have h4 := (event_between (T := 0) hv hev hp).2 (b.trans_le h2)
      exact absurd (finds_time (slot_at ((time_mono (by omega)).trans h3) h4) hx) (not_lt.2 ((time_mono (by omega)).trans h3))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact H.cuts hc rfl le_rfl

omit [Ordered r] in
/-- **The tick that counts slot `s`**: only its first call changes the record. -/
theorem count_record (hc : Faithful r) {v : V} {s i : Nat} (hi : r.2.events[i]? = some (Model.Event.tick v (time r (4 * s + 6)))) :
    ∃ x₀, (Reads.atCut r v (i + 1)).node.ac.latestConfirmed = (AC.tick (params r) (withInput (Reads.atCut r v i).node x₀).ac (Reads.atCut r v i).node.fg.toFrame (time r (4 * s + 6)) (r.2.ownKey v)).1.latestConfirmed := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  have hil := (List.getElem?_eq_some_iff.1 hi).1
  have hti : evtTime r i = time r (4 * s + 6) := evtTime_of_getElem hi
  have hs : (params r).slot (time r (4 * s + 6)) = s + 1 := slot_at (time_mono (by omega)) (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 4 * s + 6 < 4 * (s + 1 + 1))) hΔ)
  have e6 : time r (4 * s + 6) = (params r).ts ((params r).slot (time r (4 * s + 6))) + 2 * (params r).Δ := by
    rw [hs]
    change ((4 * s + 6 : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC
    push_cast; ring
  have hh : r.2.point.HonestAt v (time r (4 * s + 6)) := (show r.2.ExecutionValid from hv).honest_only _ (List.mem_of_getElem? hi)
  have h0 : 0 ≤ time r (4 * s + 6) := mul_nonneg (Int.natCast_nonneg _) hΔ.le
  have hf : Fine (sp := params r) (time r (4 * s + 6)) (Reads.atCut r v i).node.ac (Reads.atCut r v i).node.fg := fine_atCut hv v i h0 fun _ hl _ => hti ▸ evtTime_mono hv hl.le hil
  obtain ⟨x₀, ℓ', e0, p⟩ := event_path hv v hi rfl
  refine ⟨x₀, ?_⟩
  have hf' : Fine (sp := params r) (time r (4 * s + 6)) (withInput (Reads.atCut r v i).node x₀).ac (Reads.atCut r v i).node.fg := hf.quiet ⟨_, x₀, rfl⟩ fun _ h => h
  have hth := event_keeps hv (f := keptOf (n := Fintype.card V)) ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩ v i
  rw [e0] at hth
  obtain ⟨-, -, hth⟩ := hth
  refine (hth.through (fun _ z => z.1 = (AC.tick (params r) (withInput (Reads.atCut r v i).node x₀).ac (Reads.atCut r v i).node.fg.toFrame (time r (4 * s + 6)) (r.2.ownKey v)).1.latestConfirmed) ?_ fun j e he hfg hI => ?_).1
  · change (AC.tick (params r) (eraseState (withInput (Reads.atCut r v i).node x₀).ac) (eraseFrame (Reads.atCut r v i).node.fg.toFrame) (time r (4 * s + 6)) (r.2.ownKey v)).1.latestConfirmed = _
    exact congrArg₂ (fun A Φ => (AC.tick (params r) A Φ (time r (4 * s + 6)) (r.2.ownKey v)).1.latestConfirmed) hf'.erased hf'.frame
  · refine Eq.trans ?_ hI
    rcases hcut : e.cut with a | ℓ
    · exact congrArg Prod.fst (hfg fun a h => by rw [hcut] at h; cases h)
    have he' : (eventLog r v i)[j + 1]? = some e := by rw [e0]; exact he
    change e.acPost.latestConfirmed = e.acPre.latestConfirmed
    rw [(good_call hc he' hcut (by rw [hti]; exact hh)).2.2.1, hti]
    refine step_record (sp := params r) _ hΔ e6.symm.le _ fun h => ?_
    exact (p.calls he hcut).elim (fun h' => h'.2 h) fun ⟨B, h'⟩ => by rw [h] at h'; cases h'

open Classical in
/-- **What the count of slot `s` makes of the record**, once the node has counted it, until the slot is over. -/
theorem record_after (hc : Faithful r) (c W η : Time) {v : V} {s k : Nat} (h1 : cut r (4 * s + 6) ≤ k) (h2 : k ≤ cut r (4 * (s + 1 + 1))) (hn : ∀ l : Nat, k ≤ l → r.2.events[l]? ≠ some (Model.Event.tick v (time r (4 * s + 6)))) {E : Spot r}
    (hE : E = spot r (Reads.atCut r v (cut r (4 * s + 6))).node.ac.latestConfirmed) (hE' : E ∈ (run r c W η).has v (4 * s + 6)) (hB : ∃ B ∈ (Reads.atCut r v (cut r (4 * s + 6))).node.fg.tree, B.root = (Reads.atCut r v (cut r (4 * s + 6))).node.ac.latestConfirmed.root) :
    spot r (Reads.atCut r v k).node.ac.latestConfirmed = match (run r c W η).result v s with
      | none => E
      | some R => if (∃ X ∈ (level r c W η).vetoes (run r c W η) v s, ¬ OneChain R X) ∨ R ≤ E ∧ InTree ((run r c W η).has v (4 * s + 6)) ((level r c W η).root v (4 * s + 6)) E then E else R := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  by_cases ht : ∃ i : Nat, r.2.events[i]? = some (Model.Event.tick v (time r (4 * s + 6)))
  swap
  · -- it does not count
    have hres : (run r c W η).result v s = none := by
      rw [result_eq hv c W η (le_refl r.2.events.length) fun k _ h => ht ⟨k, h⟩, saved_early hv fun k _ h => ht ⟨k, h⟩]; rfl
    rw [hres, record_late hc le_rfl h1 h2 fun l _ _ h => ht ⟨l, h⟩]
    exact hE.symm
  obtain ⟨i, hi⟩ := ht
  have hil := (List.getElem?_eq_some_iff.1 hi).1
  have hik : i < k := not_le.1 fun h => hn i h hi
  have hci : cut r (4 * s + 6) ≤ i := not_lt.1 fun h => ((lt_cut hv hi).1 h).elim (lt_irrefl _) fun h => absurd h.2 Nat.one_ne_zero
  have hti : evtTime r i = time r (4 * s + 6) := evtTime_of_getElem hi
  have hsame := atTick_eq hv hi
  have only : ∀ l : Nat, i + 1 ≤ l → r.2.events[l]? ≠ some (Model.Event.tick v (time r (4 * s + 6))) := fun l hl h => by
    have hll := (List.getElem?_eq_some_iff.1 h).1
    have := (List.Nodup.getElem_inj_iff (show r.2.ExecutionValid from hv).toStructuralValid.nodup (hi := hil) (hj := hll)).1 (by rw [(List.getElem?_eq_some_iff.1 hi).2, (List.getElem?_eq_some_iff.1 h).2])
    omega
  have hs : (params r).slot (time r (4 * s + 6)) = s + 1 := slot_at (time_mono (by omega)) (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 4 * s + 6 < 4 * (s + 1 + 1))) hΔ)
  have e6 : time r (4 * s + 6) = (params r).ts ((params r).slot (time r (4 * s + 6))) + 2 * (params r).Δ := by
    rw [hs]
    change ((4 * s + 6 : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC
    push_cast; ring
  have hh : r.2.point.HonestAt v (time r (4 * s + 6)) := (show r.2.ExecutionValid from hv).honest_only _ (List.mem_of_getElem? hi)
  have h0 : 0 ≤ time r (4 * s + 6) := mul_nonneg (Int.natCast_nonneg _) hΔ.le
  have hf : Fine (sp := params r) (time r (4 * s + 6)) (Reads.atCut r v i).node.ac (Reads.atCut r v i).node.fg := fine_atCut hv v i h0 fun _ hl _ => hti ▸ evtTime_mono hv hl.le hil
  obtain ⟨x₀, first_call⟩ := count_record hc hi
  rw [record_late hc (hci.trans (Nat.le_succ i)) hik h2 fun l a _ => only l a, first_call]
  have K := ((begins hc c W η v s).count hc).1
  unfold cutAt at K
  rw [← hsame] at hE hB K
  set A : State (Fintype.card V) := (withInput (Reads.atCut r v i).node x₀).ac with hA
  have hf' : Fine (sp := params r) (time r (4 * s + 6)) A (Reads.atCut r v i).node.fg := hf.quiet ⟨_, x₀, rfl⟩ fun _ h => h
  set Φ := (Reads.atCut r v i).node.fg.toFrame with hΦ
  set D := EpbsRules.counts (params r) A Φ s with hD
  obtain ⟨tl1, tl2⟩ := tick_record (A := A) (Φ := Φ) (sp := params r) (r.2.ownKey v) hΔ e6 (by rw [hs]; omega)
  rw [hs, Nat.add_sub_cancel] at tl1
  have hsaved : savedAt r v (i + 1) s = if AC.joined (params r) A (time r (4 * s + 6)) then Confirmation.getConfirmation Φ s D else none := by
    have h1 := (tick_event_saved hv hi).1
    have old : savedAt r v i s = none := saved_early hv fun k hk h => by
      have hkl := (List.getElem?_eq_some_iff.1 h).1
      have := (List.Nodup.getElem_inj_iff (show r.2.ExecutionValid from hv).toStructuralValid.nodup (hi := hil) (hj := hkl)).1 (by rw [(List.getElem?_eq_some_iff.1 hi).2, (List.getElem?_eq_some_iff.1 h).2])
      omega
    rw [h1]
    by_cases hj : AC.joined (params r) A (time r (4 * s + 6))
    · rw [ite_eq_left hj]
      refine (congrFun (ite_eq_left (⟨hj, e6, by rw [show (paramsOf r v).slot (time r (4 * s + 6)) = s + 1 from hs]; omega⟩ : _ ∧ _ ∧ _)) _).trans ?_
      rw [show (paramsOf r v).slot (time r (4 * s + 6)) = s + 1 from hs, Nat.add_sub_cancel, Function.update_self]
      rfl
    · rw [ite_eq_right hj]
      exact (congrFun (ite_eq_right fun h => hj h.1) _).trans old
  have hres : (run r c W η).result v s = (savedAt r v (i + 1) s).map (spot r) := result_eq hv c W η hil fun k hk => only k hk
  rw [hres, hsaved]
  by_cases hj : AC.joined (params r) A (time r (4 * s + 6))
  swap
  · rw [ite_eq_right hj, tl2 hj]
    exact hE.symm
  rw [ite_eq_left hj, tl1 hj]
  rcases hx : Confirmation.getConfirmation Φ s D with _ | x <;> refine (congrArg (spot r) (regular_record (sp := params r) (A := A) (Φ := Φ) (t := time r (4 * s + 6)) s hx)).trans ?_
  · exact hE.symm
  dsimp only [Option.elim, Option.map]
  have g : Good (time r (4 * s + 6)) (⟨A, (Reads.atCut r v i).node.fg⟩ : Moment r) := ⟨hf', (good_atCut hv hil.le h0 (fun k hk => hti ▸ evtTime_mono hv hk.le hil) hh).honest⟩
  have hat : EpbsRun.at r v (4 * s + 6) = ⟨(Reads.atCut r v i).node.ac, (Reads.atCut r v i).node.fg⟩ := by
    rw [at_eq (by omega)]; unfold atTick; rw [← hsame]
  have hlim : limits r v (4 * s + 6) = (⟨A, (Reads.atCut r v i).node.fg⟩ : Moment r).known.limits (record r) := by
    change (EpbsRun.at r v (4 * s + 6)).known.limits (record r) = _
    rw [hat]; rfl
  have S := g.sees hc
  have hxi : ∃ B ∈ Φ.tree, B.root = x.root := by
    obtain ⟨⟨B, hB, -, e, -⟩, -⟩ := (Confirmation.deepest_spec hx).1
    exact ⟨B, hB, e⟩
  have hXi : In Slots.Name.root Φ (spot r x) := hxi
  obtain ⟨T, one⟩ := K
  obtain ⟨X, hX, hXin, eX⟩ := Stocked.anchor (sp := params r) (A := A) (t := time r (4 * s + 6)) S (g.inFrame hc) (hs.symm ▸ T) (one.stored (Reading.tree (sound hc)) _)
  have hr := g.renews hc hxi hB (has := (run r c W η).has v (4 * s + 6)) (by rw [← hE]; exact hE')
  have hroot : (⟨A, (Reads.atCut r v i).node.fg⟩ : Moment r).root = (level r c W η).root v (4 * s + 6) := (congrArg Framed.Limits.root hlim).symm
  have hveto : AC.veto (params r) A Φ (time r (4 * s + 6)) x ↔ ∃ X ∈ (level r c W η).vetoes (run r c W η) v s, ¬ OneChain (spot r x) X := by
    have e1 : (level r c W η).vetoes (run r c W η) v s = Chain.Lock.block '' ((full r c W η v s).stored (limits r v (4 * s + 6))).all := rfl
    rw [e1, hlim]
    have e2 : AC.veto (params r) A Φ (time r (4 * s + 6)) x ↔ ¬ OneChain (spot r x) X := by
      have i1 := S.extends_iff hXi hXin
      have i2 := S.extends_iff hXin hXi
      rw [node_spot, eX] at i1 i2
      exact ((not_congr i1).and (not_congr i2)).trans not_or.symm
    rw [e2]
    constructor
    · intro h
      rcases hX.1 with h3 | h3
      · exact absurd (.inr (h3.le.trans (S.root_le hXi))) h
      · exact ⟨X, h3, h⟩
    · rintro ⟨Y, hY, h⟩ h3
      exact h (one_down (tree (Reading.tree (sound hc))) h3 le_rfl (hX.2 (.inr hY)))
  have hE2 : spot r A.latestConfirmed = E := hE.symm
  by_cases h3 : AC.veto (params r) A Φ (time r (4 * s + 6)) x ∨ Extends Φ x A.latestConfirmed
  · rw [ite_eq_left h3, ite_eq_left (h3.imp hveto.1 fun h => by rw [← hE2, ← hroot]; exact hr.1 h)]
    exact hE2
  · rw [ite_eq_right h3, ite_eq_right fun h => h3 (h.imp hveto.2 fun h => hr.2 (by rw [← hE2, ← hroot] at h; exact h))]

/-- **In slot 0** a node keeps the record with which it began. -/
theorem record_first (hc : Faithful r) (v : V) : ∀ i ≤ cut r (4 * (0 + 1)), (Reads.atCut r v i).node.ac.latestConfirmed = (Reads.atCut r v 0).node.ac.latestConfirmed := by
  have hv := hc.exec
  intro i hi
  have H : Carries v 0 (cut r (4 * (0 + 1))) fun _ (m : Moment r) => m.ac.latestConfirmed = (Reads.atCut r v 0).node.ac.latestConfirmed := by
    refine ⟨fun l s' _ b h => ?_, fun _ _ _ e _ h => (congrArg Prod.fst e).trans h, fun _ l j e ℓ m a b C hm h => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, e⟩ h => by rw [e]; exact h⟩
    · have := (event_between (T := 0) hv h Nat.one_ne_zero).2 b
      rw [show evtTime r l = _ from evtTime_of_getElem h] at this
      exact absurd this (not_lt.2 (time_mono (by omega)))
    · refine (optimistic_record (C.good.finds_eq.symm.trans ?_ : _ = none)).trans h
      by_contra hf
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hf
      obtain ⟨-, hnr, -⟩ := call_node hv C.entry C.call C.move
      obtain ⟨ev, hev, hy, -, h0, -⟩ := call_event hv C.entry
      have hp : ev.phase ≠ 0 := by
        cases ev with
        | restart w t => obtain rfl : w = v := hy; exact (hnr t hev).elim
        | _ => nofun
      have h2 := (finds_some hx).2.1
      rw [slot_at (r := r) (n := 0) (by unfold time; simpa using h0) ((event_between (T := 0) hv hev hp).2 b)] at h2
      exact absurd h2 (lt_irrefl 0)
  have key := H.cuts hc rfl (n := i) (by omega)
  rwa [Nat.zero_add] at key

/-! ## From slot to slot -/

section
variable {c W η : Time} {f : Finality.Record V (Spot r)} {H : Set V} (R : TodayEpbsQuick.Runs ep.k ep.c (committee r c W η) slot Slots.Name.root (run r c W η) (mail r) f justified (knows r) H (quick r))
include R

/-- What a node confirms early, it has. -/
theorem quick_has (hc : Faithful r) {v : V} {s : Nat} : ∀ w ∈ (quick r).all v s, w.block ∈ (run r c W η).has v (4 * s + 2) := by
  intro w hw
  rcases s with _ | s
  · obtain ⟨d, -, h⟩ := mem_all hw
    rw [quick_start] at h
    cases h
  have h3 := (Optimistic.quick_allowed R.quick.toAllowed w hw).2
  obtain ⟨x, Y, hY, hLY⟩ : (Chain.backers w.votes w.block).Nonempty := by
    by_contra hn
    unfold ThreeQuarters at h3
    rw [Set.not_nonempty_iff_eq_empty.1 hn, Set.empty_inter] at h3
    have h4 : 3 * (committee r c W η (s + 1)).ncard ≤ 4 * (∅ : Set V).ncard := h3
    rw [Set.ncard_empty, committee_card hc.exec c W η (s + 1)] at h4
    have : 0 < (params r).committeeSize := seats_pos
    omega
  obtain ⟨d, hd, h⟩ := mem_all hw
  obtain ⟨N, hN, -, e⟩ := R.timed.moments v (s + 1) d hd w h
  rw [e] at hY
  exact R.chain.tied.knows.below v _ _ (R.chain.chain.stores v _ _ (by omega) (hN.blocks.2 hY.2.1)) _ hLY

/-- And so it has each result. -/
theorem result_has {v : V} {s : Nat} {X : Spot r} (hX : (run r c W η).result v s = some X) : X ∈ (run r c W η).has v (4 * s + 2) := by
  have hv : v ∈ (run r c W η).awake s := by
    by_contra h
    rw [R.chain.chain.asleep s v h] at hX
    cases hX
  obtain ⟨D, h1, -, h2⟩ := (R.chain.chain.results s v hv X).2 ⟨X, hX, le_rfl⟩
  obtain ⟨x, Y, hY, h3⟩ := Chain.voter (Paper.numbersCount V) h2
  exact R.chain.tied.knows.below v _ _ hY.2.1 _ (h1.trans h3)

/-- **Whenever a slot begins** the node has the record of the level, and it has the place. -/
theorem record_start (hc : Faithful r) (v : V) : ∀ s, spot r (Reads.atCut r v (cut r (4 * (s + 1)))).node.ac.latestConfirmed = (run r c W η).record (level r c W η) v s ((quick r).renews (run r c W η)) ∧
    (run r c W η).record (level r c W η) v s ((quick r).renews (run r c W η)) ∈ (run r c W η).has v (4 * s + 2) := by
  classical
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  intro s
  induction s with
  | zero =>
    exact ⟨(congrArg (spot r) (record_first hc v _ le_rfl)).trans rfl, R.chain.tied.genesis v _⟩
  | succ s ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set Q := (run r c W η).record (level r c W η) v s ((quick r).renews (run r c W η)) with hQ
    have e4 : 4 * (s + 1) + 2 = 4 * s + 6 := by omega
    have in6 : Q ∈ (run r c W η).has v (4 * (s + 1) + 2) := R.chain.chain.stores v _ _ (by omega) ih2
    -- a place that the node has is one of its blocks
    have block : ∀ {T : Nat} {y : Node}, T % 4 ≠ 1 → spot r y ∈ (run r c W η).has v T → ∃ B ∈ (Reads.atCut r v (cut r T)).node.fg.tree, B.root = y.root := fun {T y} hT h => by
      change spot r y ∈ (EpbsRun.at r v T).has at h
      rw [at_eq hT] at h
      obtain ⟨A, hA, e, -⟩ := h
      exact ⟨A, hA, e⟩
    obtain ⟨-, h2, h3, h4⟩ := record_until hc (v := v) (s := s) (has := (run r c W η).has v (4 * (s + 1) + 2)) (quick_has R hc) (by rw [ih1]; exact in6)
      (block (by omega) (by rw [ih1]; exact R.chain.chain.stores v _ _ (by omega) ih2)) (cut_le (time_mono (by omega))) (le_refl (cut r (4 * s + 6)))
    rw [done_all hc, done_all hc, ih1] at h4
    have hE : (quick r).renews (run r c W η) v (s + 1) 2 Q = recorded r ((run r c W η).has v (4 * (s + 1) + 2)) Q (quick r v (s + 1) 1 ++ quick r v (s + 1) 2) := rfl
    have key := record_after hc c W η (v := v) (s := s) (cut_le (time_mono (by omega))) (le_refl (cut r (4 * (s + 1 + 1)))) (fun l hl h => by
      have := (event_between (T' := 0) hv h Nat.one_ne_zero).1 hl
      rw [show evtTime r l = _ from evtTime_of_getElem h] at this
      exact absurd this (not_le.2 (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 4 * s + 6 < 4 * (s + 1 + 1))) hΔ))) h4.symm (by rw [← h4, ← e4]; exact h3) h2
    have eP : (run r c W η).record (level r c W η) v (s + 1) ((quick r).renews (run r c W η)) = match (run r c W η).result v s with
        | none => (quick r).renews (run r c W η) v (s + 1) 2 Q
        | some X => if (∃ Y ∈ (level r c W η).vetoes (run r c W η) v s, ¬ OneChain X Y) ∨ X ≤ (quick r).renews (run r c W η) v (s + 1) 2 Q ∧
            InTree ((run r c W η).has v (4 * s + 6)) ((level r c W η).root v (4 * s + 6)) ((quick r).renews (run r c W η) v (s + 1) 2 Q) then (quick r).renews (run r c W η) v (s + 1) 2 Q else X := by
      rw [Chain.Run.record]
      rcases (run r c W η).result v s with _ | X
      · rfl
      · dsimp only
    rw [eP, hE]
    refine ⟨key, ?_⟩
    rcases hX : (run r c W η).result v s with _ | X
    · dsimp only
      rw [← h4]; exact h3
    · dsimp only
      split
      · rw [← h4]; exact h3
      · exact R.chain.chain.stores v _ _ (by omega) (result_has R hX)
end

end Consensus.Layers.Slots.EpbsRun
end
