module
public import ConsensusLeanLayers.Slots.EpbsProgCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The locks of an ePBS node from event to event

`Prog.cuts`: if a node begins slot `s + 1` with the locks of the level, it has them until it counts
slot `s`, with the writes that `quick` lists up to then (`done`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules

/-! ## What the calls of an event hand on -/

section
variable {sp : Goldilocks.AC.ACParams}

/-- The locks and the last vote. -/
@[expose] def lockOf {n : Nat} (A : State n) : List EpbsGoldilocks.Lock × Int := (A.locks, A.voted)

/-- **Each call finds what the one before left**, as far as `f` tells. -/
@[expose] def Thread {α : Type} (f : State sp.n → α) : α → List (LogEntry sp) → α → Prop
  | x, [], y => x = y
  | x, e :: ℓ, y => f e.acPre = x ∧ ((∀ a, e.cut ≠ .ac a) → f e.acPost = f e.acPre) ∧ Thread f (f e.acPost) ℓ y

variable {α : Type} {f : State sp.n → α}

theorem Thread.append {ℓ ℓ' : List (LogEntry sp)} {y z} (h' : Thread f y ℓ' z) : ∀ {x}, Thread f x ℓ y → Thread f x (ℓ ++ ℓ') z := by
  induction ℓ with
  | nil => rintro x rfl; exact h'
  | cons e ℓ ih => exact fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ih h3⟩

/-- **To go through the calls one by one.** -/
theorem Thread.through {ℓ : List (LogEntry sp)} {y} : ∀ {x} (_ : Thread f x ℓ y) (I : Nat → α → Prop) (_ : I 0 x)
    (_ : ∀ j e, ℓ[j]? = some e → ((∀ a, e.cut ≠ .ac a) → f e.acPost = f e.acPre) → I j (f e.acPre) → I (j + 1) (f e.acPost)), I ℓ.length y ∧ ∀ j e, ℓ[j]? = some e → I j (f e.acPre) := by
  induction ℓ with
  | nil => rintro x rfl I h0 -; exact ⟨h0, fun j e he => by rw [List.getElem?_nil] at he; cases he⟩
  | cons e ℓ ih =>
    rintro x ⟨rfl, h2, h3⟩ I h0 step
    obtain ⟨h4, h5⟩ := ih h3 (fun j => I (j + 1)) (step 0 e rfl h2 h0) fun j e' he => step (j + 1) e' he
    refine ⟨h4, fun j e' he => ?_⟩
    rcases j with _ | j
    · obtain rfl := Option.some.inj he; exact h0
    · exact h5 j e' he
end

/-- What a node takes in beside its calls does not touch `f`. -/
structure Stays {n : Nat} {α : Type} (f : State n → α) : Prop where
  quiet : ∀ (A : State n) i x, f { A with proposalReceipts := i, input := x } = f A
  listed : ∀ (A : State n) d, f { A with declarations := d } = f A

section
variable {ep : EpbsParams} {p : Model.Public} {hn : 0 < p.n} {k : Fin p.n} {t : Time} {N N' : NodeSt ep p hn} {ℓ : List (LogEntry (clock ep p hn))} {may : (epbsAC (clock ep p hn)).Call → Prop}

theorem Path.thread {α : Type} {f : State p.n → α} (hf : Stays f) (s : Path may k t N ℓ N') : Thread (sp := clock ep p hn) f (f N.ac) ℓ (f N'.ac) := by
  induction s with
  | refl => exact rfl
  | tail s m ih =>
    refine Thread.append ?_ ih
    cases m with
    | quiet A hA => obtain ⟨i, x, rfl⟩ := hA; exact (hf.quiet _ i x).symm
    | refused g B hB hf' => exact ⟨hf.listed _ _, fun _ => rfl, rfl⟩
    | block g B fg hB hs hf' => exact ⟨hf.listed _ _, fun _ => rfl, rfl, fun h => absurd rfl (h _), rfl⟩
    | call g c hb hm => exact ⟨rfl, fun h => absurd rfl (h _), rfl⟩
    | _ => exact ⟨rfl, fun _ => rfl, rfl⟩
end

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

theorem event_keeps (hv : (epbsSystem ep V).Valid r) {α : Type} {f : State (Fintype.card V) → α} (hf : Stays f) (v : V) (k : Nat) : Thread (sp := paramsOf r v) f (f (Reads.atCut r v k).node.ac) (eventLog r v k) (f (Reads.atCut r v (k + 1)).node.ac) := by
  by_cases h : ∃ u, r.2.events[k]? = some (.restart v u)
  · obtain ⟨u, hu⟩ := h
    obtain ⟨e1, e2⟩ := event_path hv v hu rfl
    rw [e1, show f (Reads.atCut r v (k + 1)).node.ac = _ from congrArg (fun N : NodeSt ep (Model.pubOf r.1) (card_pos v) => f N.ac) e2]
    exact ⟨rfl, fun h => absurd rfl (h _), rfl⟩
  · exact (event_steps hv v fun u hu => h ⟨u, hu⟩).thread hf

theorem event_thread (hv : (epbsSystem ep V).Valid r) (v : V) (k : Nat) : Thread (sp := paramsOf r v) lockOf (lockOf (n := Fintype.card V) (Reads.atCut r v k).node.ac) (eventLog r v k) (lockOf (n := Fintype.card V) (Reads.atCut r v (k + 1)).node.ac) :=
  event_keeps hv ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩ v k

variable [Nonempty V]

variable (r) in
/-- The node at a cut. -/
noncomputable abbrev cutAt (v : V) (k : Nat) : Moment r := ⟨(Reads.atCut r v k).node.ac, (Reads.atCut r v k).node.fg⟩

/-- In a restart a node checks nothing. -/
theorem checks_restart (hv : (epbsSystem ep V).Valid r) {v : V} {k : Nat} {u : Time} (h : r.2.events[k]? = some (.restart v u)) : checks r v k = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun m hm => ?_
  exact (check_in hv hm).2.1 u h

variable [Ordered r]

variable (r) in
/-- **What `quick` lists up to event `k`.** -/
@[expose] noncomputable def done (v : V) (s d k : Nat) : List (Write V (Spot r)) :=
  ((List.range k).filter fun k => (params r).slot (evtTime r k) = s).flatMap fun k => (checks r v k).filterMap (gives r s d (evtTime r k))

variable (r) in
/-- What the node checked up to event `k`. -/
@[expose] noncomputable def checked (v : V) (s k : Nat) : List (Time × Moment r) :=
  ((List.range k).filter fun k => (params r).slot (evtTime r k) = s).flatMap fun k => (checks r v k).map (evtTime r k, ·)

omit [Ordered r] in
theorem checked_succ (v : V) (s k : Nat) (h : (params r).slot (evtTime r k) = s ∨ checks r v k = []) : checked r v s (k + 1) = checked r v s k ++ (checks r v k).map (evtTime r k, ·) := by
  unfold checked
  rw [List.range_succ, List.filter_append, List.flatMap_append]
  refine congrArg (_ ++ ·) ?_
  by_cases hs : (params r).slot (evtTime r k) = s
  · simp [hs]
  · simp [hs, h.resolve_left hs]

omit [Ordered r] in
theorem mem_checked {v : V} {s k : Nat} {x : Time × Moment r} : x ∈ checked r v s k ↔ ∃ l < k, (params r).slot (evtTime r l) = s ∧ ∃ m ∈ checks r v l, x = (evtTime r l, m) := by
  unfold checked
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map, decide_eq_true_eq]
  exact ⟨fun ⟨l, ⟨h1, h2⟩, m, hm, e⟩ => ⟨l, h1, h2, m, hm, e.symm⟩, fun ⟨l, h1, h2, m, hm, e⟩ => ⟨l, ⟨h1, h2⟩, m, hm, e.symm⟩⟩

theorem done_succ (v : V) (s d k : Nat) (h : (params r).slot (evtTime r k) = s ∨ checks r v k = []) : done r v s d (k + 1) = done r v s d k ++ (checks r v k).filterMap (gives r s d (evtTime r k)) := by
  unfold done
  rw [List.range_succ, List.filter_append, List.flatMap_append]
  refine congrArg (_ ++ ·) ?_
  by_cases hs : (params r).slot (evtTime r k) = s
  · simp [hs]
  · simp [hs, h.resolve_left hs]

/-- **An event** carries the node on, and each call finds it so. -/
theorem Prog.event (hc : Faithful r) {c W η : Time} {v : V} {s k : Nat} {ms : List (Time × Moment r)} {w₁ w₂ : List (Write V (Spot r))}
    (hT : ∀ ev, r.2.events[k]? = some ev → ev.node = v → ev.phase ≠ 0 → (params r).slot (evtTime r k) = s + 1 ∧ evtTime r k < time r (4 * s + 6)) (P : Prog r c W η v s ms w₁ w₂ (cutAt r v k)) :
    Prog r c W η v s (ms ++ (checks r v k).map (evtTime r k, ·)) (w₁ ++ (checks r v k).filterMap (gives r (s + 1) 1 (evtTime r k))) (w₂ ++ (checks r v k).filterMap (gives r (s + 1) 2 (evtTime r k))) (cutAt r v (k + 1)) ∧
      ∀ j e, (eventLog r v k)[j]? = some e → Prog r c W η v s (ms ++ ((List.range j).flatMap (atCall r v k)).map (evtTime r k, ·)) (w₁ ++ ((List.range j).flatMap (atCall r v k)).filterMap (gives r (s + 1) 1 (evtTime r k))) (w₂ ++ ((List.range j).flatMap (atCall r v k)).filterMap (gives r (s + 1) 2 (evtTime r k))) { before r v k j with ac := e.acPre } := by
  have hv := hc.exec
  by_cases hy : ∃ ev, r.2.events[k]? = some ev ∧ ev.node = v
  swap
  · have e := event_other (r := r) (y := v) (i := k) fun ev he h => hy ⟨ev, he, h⟩
    have e1 : checks r v k = [] := by rw [checks_eq, e.1]; rfl
    have e2 : cutAt r v (k + 1) = cutAt r v k := by unfold cutAt; rw [e.2]
    rw [e1, e2, List.filterMap_nil, List.filterMap_nil, List.map_nil, List.append_nil, List.append_nil, List.append_nil]
    exact ⟨P, fun j x hx => by rw [e.1] at hx; cases hx⟩
  obtain ⟨ev, hev, hy⟩ := hy
  have hk := (List.getElem?_eq_some_iff.1 hev).1
  have hh : r.2.point.HonestAt v (evtTime r k) := by rw [evtTime_of_getElem hev, ← hy]; exact (show r.2.ExecutionValid from hv).honest_only ev (List.mem_of_getElem? hev)
  have key := (event_thread hv v k).through (fun j z => ∃ A : State (Fintype.card V), lockOf A = z ∧
      Prog r c W η v s (ms ++ ((List.range j).flatMap (atCall r v k)).map (evtTime r k, ·)) (w₁ ++ ((List.range j).flatMap (atCall r v k)).filterMap (gives r (s + 1) 1 (evtTime r k))) (w₂ ++ ((List.range j).flatMap (atCall r v k)).filterMap (gives r (s + 1) 2 (evtTime r k))) { before r v k j with ac := A })
    ⟨(Reads.atCut r v k).node.ac, rfl, by simp only [List.range_zero, List.flatMap_nil, List.filterMap_nil, List.map_nil, List.append_nil]; exact P⟩ fun j e he hfg ⟨A, hA, P⟩ => ⟨e.acPost, rfl, ?_⟩
  · obtain ⟨⟨A, hA, P⟩, calls⟩ := key
    refine ⟨?_, fun j e he => let ⟨A, hA, P⟩ := calls j e he; P.mono (congrArg Prod.fst hA).symm (congrArg Prod.snd hA).symm subset_rfl le_rfl⟩
    obtain ⟨h1, h2⟩ := before_end hc hk hh (eventLog r v k).length
    rw [checks_eq]
    exact P.mono (congrArg Prod.fst hA).symm (congrArg Prod.snd hA).symm h1 h2
  · obtain ⟨h1, h2⟩ := before_later hc hk hh (Nat.le_succ j)
    have e3 : ∀ d, ((List.range (j + 1)).flatMap (atCall r v k)).filterMap (gives r (s + 1) d (evtTime r k)) = ((List.range j).flatMap (atCall r v k)).filterMap (gives r (s + 1) d (evtTime r k)) ++ (atCall r v k j).filterMap (gives r (s + 1) d (evtTime r k)) := fun d => by
      rw [List.range_succ, List.flatMap_append, List.filterMap_append]
      simp
    have e4 : ((List.range (j + 1)).flatMap (atCall r v k)).map (evtTime r k, ·) = ((List.range j).flatMap (atCall r v k)).map (evtTime r k, ·) ++ (atCall r v k j).map (evtTime r k, ·) := by
      rw [List.range_succ, List.flatMap_append, List.map_append]
      simp
    rw [e3, e3, e4, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    have P' : Prog r c W η v s _ _ _ { before r v k j with ac := e.acPre } := P.mono (congrArg Prod.fst hA).symm (congrArg Prod.snd hA).symm subset_rfl le_rfl
    refine Prog.mono (m := { before r v k j with ac := e.acPost }) ?_ rfl rfl h1 h2
    have quiet : atCall r v k j = [] → lockOf e.acPost = lockOf e.acPre → Prog r c W η v s ((ms ++ ((List.range j).flatMap (atCall r v k)).map (evtTime r k, ·)) ++ (atCall r v k j).map (evtTime r k, ·)) ((w₁ ++ ((List.range j).flatMap (atCall r v k)).filterMap (gives r (s + 1) 1 (evtTime r k))) ++ (atCall r v k j).filterMap (gives r (s + 1) 1 (evtTime r k)))
        ((w₂ ++ ((List.range j).flatMap (atCall r v k)).filterMap (gives r (s + 1) 2 (evtTime r k))) ++ (atCall r v k j).filterMap (gives r (s + 1) 2 (evtTime r k))) { before r v k j with ac := e.acPost } := by
      intro a1 a2
      rw [a1, List.filterMap_nil, List.filterMap_nil, List.map_nil, List.append_nil, List.append_nil, List.append_nil]
      exact P'.mono (congrArg Prod.fst a2) (congrArg Prod.snd a2) subset_rfl le_rfl
    rcases hcut : e.cut with a | ℓ
    · exact quiet (by unfold atCall; rw [he]; dsimp only; rw [hcut]) (hfg fun a h => by rw [hcut] at h; cases h)
    by_cases hr : ℓ.call = .restart
    · obtain ⟨-, -, hpost, hem⟩ := good_call hc he hcut hh
      refine quiet ?_ ?_
      · unfold atCall
        rw [he]; dsimp only; rw [hcut]; dsimp only
        rw [hem, hr]; rfl
      · rw [hpost, hr]; rfl
    · obtain ⟨-, hnr, -⟩ := call_node hv he hcut hr
      obtain ⟨h3, h4⟩ := hT ev hev hy (by cases ev with
        | restart w t => obtain rfl : w = v := hy; exact (hnr t hev).elim
        | _ => nofun)
      exact P'.call hc he hcut hr h3 h4

/-! ## From the start of a slot to the count -/

omit [Nonempty V] [Ordered r] in
/-- When an event is that is no restart, between two cuts. -/
theorem event_between (hv : (epbsSystem ep V).Valid r) {k T T' : Nat} {ev} (hev : r.2.events[k]? = some ev) (hp : ev.phase ≠ 0) :
    (cut r T ≤ k → time r T ≤ evtTime r k) ∧ (k < cut r T' → evtTime r k < time r T') := by
  rw [evtTime_of_getElem hev]
  exact ⟨fun h => not_lt.1 fun h' => absurd ((lt_cut hv hev).2 (.inl h')) (not_lt.2 h), fun h => ((lt_cut hv hev).1 h).resolve_right fun h => hp h.2⟩

omit [Ordered r] in
theorem slot_at {t : Time} {n : Nat} (h1 : time r (4 * n) ≤ t) (h2 : t < time r (4 * (n + 1))) : (params r).slot t = n := by
  refine ProtocolBlocks.slot_of_mem (params r) n (le_of_eq_of_le ?_ h1) (h2.trans_eq ?_)
  · change 4 * r.1.ΔAC * (n : Int) = ((4 * n : Nat) : Int) * r.1.ΔAC
    push_cast; ring
  · change ((4 * (n + 1) : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * ((n + 1 : Nat) : Int)
    push_cast; ring

/-- Checks that find nothing add nothing. -/
theorem done_quiet (v : V) (s d : Nat) {k k' : Nat} (hk : k ≤ k') (h : ∀ l, k ≤ l → l < k' → (params r).slot (evtTime r l) = s → ∀ m ∈ checks r v l, finds (evtTime r l) m = none) : done r v s d k' = done r v s d k := by
  induction k', hk using Nat.le_induction with
  | base => rfl
  | succ k' hk ih =>
    rw [← ih fun l a b => h l a (b.trans (Nat.lt_succ_self k'))]
    by_cases hs : (params r).slot (evtTime r k') = s
    · rw [done_succ _ _ _ _ (.inl hs), List.filterMap_eq_nil_iff.2 fun m hm => ?_, List.append_nil]
      unfold gives
      rw [h k' hk (Nat.lt_succ_self k') hs m hm]
      split <;> rfl
    · unfold done
      rw [List.range_succ, List.filter_append, List.flatMap_append]
      simp [hs]

/-- **Until the count of slot `s`** the node has the locks of the level, if it had them when slot `s + 1` began. -/
theorem Prog.cuts (hc : Faithful r) {c W η : Time} {v : V} {s : Nat} (P : Prog r c W η v s [] [] [] (cutAt r v (cut r (4 * (s + 1))))) {k : Nat} (h1 : cut r (4 * (s + 1)) ≤ k) (h2 : k ≤ cut r (4 * s + 6)) :
    Prog r c W η v s (checked r v (s + 1) k) (done r v (s + 1) 1 k) (done r v (s + 1) 2 k) (cutAt r v k) := by
  have hv := hc.exec
  have node : ∀ {l m}, m ∈ checks r v l → ∃ ev, r.2.events[l]? = some ev ∧ ev.node = v ∧ ev.phase ≠ 0 := fun {l m} hm => by
    obtain ⟨j, e, ℓ, he, -⟩ := mem_checks.1 hm
    obtain ⟨ev, hev, hy⟩ := log_event he
    refine ⟨ev, hev, hy, ?_⟩
    cases ev with
    | restart w t => obtain rfl : w = v := hy; exact ((check_in hv hm).2.1 t hev).elim
    | _ => nofun
  induction k, h1 using Nat.le_induction with
  | base =>
    have early : ∀ {l m}, l < cut r (4 * (s + 1)) → (params r).slot (evtTime r l) = s + 1 → m ∉ checks r v l := fun {l m} hl hs hm => by
      obtain ⟨ev, hev, -, hp⟩ := node hm
      have h3 := (event_between (T := 0) hv hev hp).2 hl
      have h4 := (ProtocolBlocks.ts_le_iff_le_slot (params r) (Family.cutTime_succ_mem hv (List.getElem?_eq_some_iff.1 hev).1).1 (s + 1 : Nat)).2 (Int.ofNat_le.2 hs.ge)
      refine absurd h3 (not_lt.2 (le_of_eq_of_le ?_ h4))
      change ((4 * (s + 1) : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int)
      push_cast; ring
    have e : ∀ d, done r v (s + 1) d (cut r (4 * (s + 1))) = [] := fun d => by
      refine List.flatMap_eq_nil_iff.2 fun l hl => ?_
      obtain ⟨hl, hs⟩ := List.mem_filter.1 hl
      exact List.filterMap_eq_nil_iff.2 fun m hm => (early (List.mem_range.1 hl) (of_decide_eq_true hs) hm).elim
    have e' : checked r v (s + 1) (cut r (4 * (s + 1))) = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
      obtain ⟨l, hl, hs, m, hm, -⟩ := mem_checked.1 hx
      exact early hl hs hm
    rw [e, e, e']
    exact P
  | succ k h1 ih =>
    have P' := ih (Nat.le_of_succ_le h2)
    have hT : ∀ ev, r.2.events[k]? = some ev → ev.node = v → ev.phase ≠ 0 → (params r).slot (evtTime r k) = s + 1 ∧ evtTime r k < time r (4 * s + 6) := fun ev hev _ hp => by
      have h3 := (event_between (T' := 0) hv hev hp).1 h1
      have h4 := (event_between (T := 0) hv hev hp).2 (Nat.lt_of_succ_le h2)
      exact ⟨slot_at h3 (h4.trans_le (time_mono (by omega))), h4⟩
    have hd : (params r).slot (evtTime r k) = s + 1 ∨ checks r v k = [] := by
      rcases hm : checks r v k with _ | ⟨m, ms⟩
      · exact .inr rfl
      · obtain ⟨ev, hev, hy, hp⟩ := node (hm ▸ List.mem_cons_self : m ∈ checks r v k)
        exact .inl (hT ev hev hy hp).1
    rw [done_succ _ _ _ _ hd, done_succ _ _ _ _ hd, checked_succ _ _ _ hd]
    exact (P'.event hc hT).1

/-- **At the count all writes of the slot are done.** -/
theorem done_all (hc : Faithful r) (v : V) (s d : Nat) : done r v (s + 1) d (cut r (4 * s + 6)) = quick r v (s + 1) d := by
  have hv := hc.exec
  refine (done_quiet v (s + 1) d (k' := r.2.events.length) List.countP_le_length fun l h1 h2 hs m hm => ?_).symm
  by_contra hf
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hf
  have h3 := finds_time hs hx
  obtain ⟨j, e, ℓ, he, -⟩ := mem_checks.1 hm
  obtain ⟨ev, hev, hy⟩ := log_event he
  have hp : ev.phase ≠ 0 := by
    cases ev with
    | restart w t => obtain rfl : w = v := hy; exact ((check_in hv hm).2.1 t hev).elim
    | _ => nofun
  have h4 := (event_between (T' := 0) hv hev hp).1 h1
  rw [show 4 * (s + 1) + 2 = 4 * s + 6 by ring] at h3
  exact absurd h3 (not_lt.2 h4)

end Consensus.Layers.Slots.EpbsRun
end
