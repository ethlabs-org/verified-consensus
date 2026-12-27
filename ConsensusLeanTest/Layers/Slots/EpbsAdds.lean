module
public import ConsensusLeanTest.Layers.Slots.EpbsMoments
public import ConsensusLeanTest.Layers.Slots.EpbsProposals
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeEffect
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # What an ePBS node has at an earlier time, read off its later state

Each entry in the state of a node bears the time when it came. So what the node had at the tick of
an earlier time are the entries from before this time (`had_stores`). A restart empties the pools of
votes, so for votes this is only so if the node did not restart in between (`had_votes`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog

/-- `L'` has beside `L` only entries whose time satisfies `P`. -/
@[expose] def More {α : Type} (P : Time → Prop) (L L' : List (α × Time)) : Prop := (∀ x ∈ L, x ∈ L') ∧ ∀ x ∈ L', x ∈ L ∨ P x.2

theorem More.refl {α : Type} {P : Time → Prop} {L : List (α × Time)} : More P L L := ⟨fun _ h => h, fun _ => .inl⟩

theorem More.trans {α : Type} {P : Time → Prop} {L L' L'' : List (α × Time)} (h : More P L L') (h' : More P L' L'') : More P L L'' :=
  ⟨fun x hx => h'.1 x (h.1 x hx), fun x hx => (h'.2 x hx).elim (h.2 x) .inr⟩

theorem More.mono {α : Type} {P Q : Time → Prop} {L L' : List (α × Time)} (h : More P L L') (hP : ∀ t, P t → Q t) : More Q L L' :=
  ⟨h.1, fun x hx => (h.2 x hx).imp_right (hP _)⟩

/-- Blocks and payloads. A restart keeps them. -/
@[expose] def Stores {n : Nat} (P : Time → Prop) (A A' : State n) : Prop := More P A.blocks A'.blocks ∧ More P A.envelopes A'.envelopes ∧ More P A.observations A'.observations

/-- Votes. -/
@[expose] def Pools {n : Nat} (P : Time → Prop) (A A' : State n) : Prop := More P A.heads A'.heads ∧ More P A.ptc A'.ptc

section
variable {n : Nat} {P Q : Time → Prop} {A A' A'' : State n}

theorem Stores.refl : Stores P A A := ⟨.refl, .refl, .refl⟩
theorem Pools.refl : Pools P A A := ⟨.refl, .refl⟩
theorem Stores.trans (h : Stores P A A') (h' : Stores P A' A'') : Stores P A A'' := ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩
theorem Pools.trans (h : Pools P A A') (h' : Pools P A' A'') : Pools P A A'' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem Stores.mono (h : Stores P A A') (hP : ∀ t, P t → Q t) : Stores Q A A' := ⟨h.1.mono hP, h.2.1.mono hP, h.2.2.mono hP⟩
theorem Pools.mono (h : Pools P A A') (hP : ∀ t, P t → Q t) : Pools Q A A' := ⟨h.1.mono hP, h.2.mono hP⟩
end

/-! ## Inside an event -/

section Calls
variable {sp : Goldilocks.AC.ACParams} {t : Time} {A A' : State sp.n}

theorem OwnVotes.adds {k : Fin sp.n} (h : OwnVotes sp k t A A') : Stores (· = t) A A' ∧ Pools (· = t) A A' :=
  ⟨⟨by rw [h.blocks]; exact .refl, by rw [h.envelopes]; exact .refl, by rw [h.observations]; exact .refl⟩, ⟨fun _ hx => h.heads.1 hx, fun x hx => (h.heads.2 x hx).imp_right And.left⟩, ⟨fun _ hx => h.ptc.1 hx, fun x hx => (h.ptc.2 x hx).imp_right And.left⟩⟩

theorem taking_adds (h : Plain A) (c : (epbsAC sp).Call) : Stores (· = t) A (taking A t c) ∧ Pools (· = t) A (taking A t c) := by
  classical
  have e := eraseState_eq h
  cases c with
  | message m =>
    change Stores _ A (AC.receive sp (eraseState A) t m) ∧ Pools _ A (AC.receive sp (eraseState A) t m)
    rw [e]
    obtain ⟨hs, ps, os, es, pl, e, h1, h2, -, h4, h5⟩ := AC.receive_eq sp A t m
    rw [e]
    have more : ∀ {α : Type} {L N : List (α × Time)}, (∀ x ∈ N, x.2 = t) → More (· = t) L (N ++ L) := fun h => ⟨fun _ hx => List.mem_append_right _ hx, fun x hx => (List.mem_append.1 hx).symm.imp_right (h x)⟩
    exact ⟨⟨.refl, more fun x hx => (h4 x hx).2.1, more fun x hx => (h5 x hx).1⟩, more fun x hx => (h1 x hx).2.1, more fun x hx => (h2 x hx).2.1⟩
  | block B =>
    unfold taking
    dsimp only
    rw [e]
    split
    · exact ⟨.refl, .refl⟩
    · exact ⟨⟨⟨fun _ hx => List.mem_cons_of_mem _ hx, fun x hx => (List.mem_cons.1 hx).symm.imp_right fun e => congrArg Prod.snd e⟩, .refl, .refl⟩, .refl⟩
  | tick | proposal | toFG | restart =>
    change Stores _ A (eraseState A) ∧ Pools _ A (eraseState A)
    rw [e]; exact ⟨.refl, .refl⟩
end Calls

section
variable {ep : EpbsParams} {p : Model.Public} {hn : 0 < p.n} {k : Fin p.n} {t : Time} {N N' : NodeSt ep p hn} {ℓ : List (LogEntry (clock ep p hn))} {may : (epbsAC (clock ep p hn)).Call → Prop}

/-- What a call does, if it is no restart. -/
private theorem call_adds {N : NodeSt ep p hn} (h : Plain (n := p.n) N.ac) (c : (epbsAC (clock ep p hn)).Call) (hc : c ≠ .restart) :
    Stores (n := p.n) (· = t) N.ac (Goldilocks.Node.acCall k N t c).1.ac ∧ Pools (n := p.n) (· = t) N.ac (Goldilocks.Node.acCall k N t c).1.ac :=
  have h1 := taking_adds (sp := clock ep p hn) (t := t) h c
  have h2 := (step_votes (sp := clock ep p hn) k (A := N.ac) (Goldilocks.Node.frame N) t c hc).adds
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem Move.adds (hr : ¬ may .restart) (s : Move may k t N ℓ N') (h : Fine (sp := clock ep p hn) t N.ac N.fg) :
    (Stores (n := p.n) (· = t) N.ac N'.ac ∧ Pools (n := p.n) (· = t) N.ac N'.ac) ∧
      ∀ (i : Nat) (e : LogEntry (clock ep p hn)) a, ℓ[i]? = some e → e.cut = .ac a → Stores (n := p.n) (· = t) N.ac (taking (sp := clock ep p hn) e.acPre t a.call) ∧ Pools (n := p.n) (· = t) N.ac (taking (sp := clock ep p hn) e.acPre t a.call) := by
  have one : ∀ {x e : LogEntry (clock ep p hn)} {i : Nat}, [x][i]? = some e → e = x := fun h => List.mem_singleton.1 (List.mem_of_getElem? h)
  cases s with
  | quiet A hA =>
    obtain ⟨i, x, rfl⟩ := hA
    exact ⟨⟨.refl, .refl⟩, fun i e a hi => by cases i <;> cases hi⟩
  | record | attestation | refused => exact ⟨⟨.refl, .refl⟩, fun i e a hi hc => by rw [one hi] at hc; cases hc⟩
  | block g B fg hB hs hf =>
    have hp : Plain (n := p.n) (listed N.ac B) := h.plainState
    refine ⟨call_adds (N := { N with ac := listed N.ac B, fg := fg }) hp (.block B) nofun, fun i e a hi hc => ?_⟩
    rcases (by simpa using List.mem_of_getElem? hi : e = _ ∨ e = _) with rfl | rfl
    · cases hc
    · cases hc; exact taking_adds (sp := clock ep p hn) hp (.block B)
  | call g c hb hc =>
    refine ⟨call_adds h.plainState c fun e => hr (e ▸ hc), fun i e a hi hc => ?_⟩
    obtain rfl := one hi
    cases hc
    exact taking_adds (sp := clock ep p hn) h.plainState c

theorem Path.adds (h0 : 0 ≤ t) (hr : ¬ may .restart) (s : Path may k t N ℓ N') (h : Fine (sp := clock ep p hn) t N.ac N.fg) :
    Stores (n := p.n) (· = t) N.ac N'.ac ∧ Pools (n := p.n) (· = t) N.ac N'.ac := by
  induction s with
  | refl => exact ⟨.refl, .refl⟩
  | tail s m ih =>
    have := (m.adds hr (s.fine h0 h)).1
    exact ⟨ih.1.trans this.1, ih.2.trans this.2⟩

theorem Path.adds_call (h0 : 0 ≤ t) (hr : ¬ may .restart) (s : Path may k t N ℓ N') (h : Fine (sp := clock ep p hn) t N.ac N.fg) {j : Nat} {e : LogEntry (clock ep p hn)} {a} (he : ℓ[j]? = some e) (hc : e.cut = .ac a) :
    Stores (n := p.n) (· = t) N.ac (taking (sp := clock ep p hn) e.acPre t a.call) ∧ Pools (n := p.n) (· = t) N.ac (taking (sp := clock ep p hn) e.acPre t a.call) := by
  obtain ⟨ℓ₁, N₁, m, N₂, ℓ₂, i, p1, mv, p2, rfl, rfl, hi⟩ := s.split he
  have h1 := p1.adds h0 hr h
  have h2 := (mv.adds hr (p1.fine h0 h)).2 i e a hi hc
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
end

/-! ## In a run -/

section Run
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The time of an event of node `y` that is no restart. -/
@[expose] def At (r : (epbsSystem ep V).Run) (y : V) (k : Nat) (u : Time) : Prop := ∃ ev, r.2.events[k]? = some ev ∧ ev.node = y ∧ ev.phase ≠ 0 ∧ ev.time = u

private theorem fine_event (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat} (hk : k < r.2.events.length) : 0 ≤ evtTime r k ∧ Fine (sp := paramsOf r y) (evtTime r k) (Reads.atCut r y k).node.ac (Reads.atCut r y k).node.fg :=
  have h0 := (Family.cutTime_succ_mem hv hk).1
  ⟨h0, fine_atCut hv y k h0 fun _ hi _ => evtTime_mono hv hi.le hk⟩

/-- **What an event adds.** -/
theorem event_adds (hv : (epbsSystem ep V).Valid r) (y : V) (k : Nat) :
    Stores (n := Fintype.card V) (At r y k) (Reads.atCut r y k).node.ac (Reads.atCut r y (k + 1)).node.ac ∧
      ((∀ t, r.2.events[k]? ≠ some (.restart y t)) → Pools (n := Fintype.card V) (At r y k) (Reads.atCut r y k).node.ac (Reads.atCut r y (k + 1)).node.ac) := by
  by_cases hy : ∃ ev, r.2.events[k]? = some ev ∧ ev.node = y
  swap
  · have e := (event_other (r := r) (y := y) (i := k) fun ev he h => hy ⟨ev, he, h⟩).2
    rw [e]; exact ⟨.refl, fun _ => .refl⟩
  obtain ⟨ev, he, hy⟩ := hy
  have ht := evtTime_of_getElem he
  obtain ⟨h0, hf⟩ := fine_event hv y (List.getElem?_eq_some_iff.1 he).1
  have p := event_path hv y he hy
  cases ev with
  | tick w t =>
    obtain rfl : evtTime r k = t := ht
    obtain ⟨x, ℓ, -, p⟩ := p
    have hP : ∀ u, u = evtTime r k → At r y k u := fun u e => ⟨_, he, hy, Nat.one_ne_zero, e.symm⟩
    have hf' : Fine (sp := paramsOf r y) (evtTime r k) (withInput (Reads.atCut r y k).node x).ac (Reads.atCut r y k).node.fg := hf.quiet ⟨_, x, rfl⟩ fun _ h => h
    have h1 := call_adds (ep := ep) (hn := card_pos y) (k := r.2.ownKey y) (t := evtTime r k) (N := withInput (Reads.atCut r y k).node x) hf'.plainState .tick nofun
    have h2 := p.adds h0 (fun h => h.1 rfl) (Fine.after (sp := paramsOf r y) hf' _ _ .tick nofun)
    exact ⟨(h1.1.trans h2.1).mono hP, fun _ => (h1.2.trans h2.2).mono hP⟩
  | deliver w o t =>
    obtain rfl : evtTime r k = t := ht
    have hP : ∀ u, u = evtTime r k → At r y k u := fun u e => ⟨_, he, hy, two_ne_zero, e.symm⟩
    have h2 := p.adds h0 (fun h => h.1 rfl) hf
    exact ⟨h2.1.mono hP, fun _ => h2.2.mono hP⟩
  | restart w t =>
    obtain rfl : w = y := hy
    have e : (Reads.atCut r w (k + 1)).node.ac = (Goldilocks.Node.acCall (r.2.ownKey w) (Reads.atCut r w k).node t .restart).1.ac := congrArg (fun M : NodeSt ep (Model.pubOf r.1) (card_pos w) => M.ac) p.2
    refine ⟨?_, fun h => (h t he).elim⟩
    have h1 : Stores (n := Fintype.card V) (At r w k) (Reads.atCut r w k).node.ac (Goldilocks.Node.acCall (r.2.ownKey w) (Reads.atCut r w k).node t .restart).1.ac := by
      change Stores _ _ { eraseState (Reads.atCut r w k).node.ac with heads := [], ptc := [], restartTime := t }
      rw [hf.erased]
      exact ⟨.refl, .refl, .refl⟩
    exact Eq.mpr (congrArg (fun A : State (Fintype.card V) => Stores (n := Fintype.card V) (At r w k) (Reads.atCut r w k).node.ac A) e) h1

/-- **A restart empties the pools.** -/
theorem restart_pools (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat} {t : Time} (he : r.2.events[k]? = some (.restart y t)) :
    ((Reads.atCut r y (k + 1)).node.ac : State (Fintype.card V)).heads = [] ∧ ((Reads.atCut r y (k + 1)).node.ac : State (Fintype.card V)).ptc = [] := by
  have p := (event_path hv y he rfl).2
  exact ⟨congrArg (fun M : NodeSt ep (Model.pubOf r.1) (card_pos y) => M.ac.heads) p, congrArg (fun M : NodeSt ep (Model.pubOf r.1) (card_pos y) => M.ac.ptc) p⟩

/-- **What a node adds between two cuts.** -/
theorem cuts_add (hv : (epbsSystem ep V).Valid r) (y : V) {i j : Nat} (hij : i ≤ j) :
    Stores (n := Fintype.card V) (fun u => ∃ k, i ≤ k ∧ k < j ∧ At r y k u) (Reads.atCut r y i).node.ac (Reads.atCut r y j).node.ac ∧
      ((∀ k, i ≤ k → k < j → ∀ t, r.2.events[k]? ≠ some (.restart y t)) → Pools (n := Fintype.card V) (fun u => ∃ k, i ≤ k ∧ k < j ∧ At r y k u) (Reads.atCut r y i).node.ac (Reads.atCut r y j).node.ac) := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨.refl, fun _ => .refl⟩
  | succ j hij ih =>
    have more : ∀ u, (∃ k, i ≤ k ∧ k < j ∧ At r y k u) → ∃ k, i ≤ k ∧ k < j + 1 ∧ At r y k u := fun u ⟨k, a, b, c⟩ => ⟨k, a, b.trans (Nat.lt_succ_self j), c⟩
    have new : ∀ u, At r y j u → ∃ k, i ≤ k ∧ k < j + 1 ∧ At r y k u := fun u h => ⟨j, hij, Nat.lt_succ_self j, h⟩
    have h := event_adds hv y j
    exact ⟨(ih.1.mono more).trans (h.1.mono new), fun hr => ((ih.2 fun k a b => hr k a (b.trans (Nat.lt_succ_self j))).mono more).trans ((h.2 (hr j hij (Nat.lt_succ_self j))).mono new)⟩

/-- **A node that stays awake does not restart.** -/
theorem no_restart (hv : (epbsSystem ep V).Valid r) {y : V} {T k : Nat} {t : Time} (h : ∀ u, time r T ≤ u → u ≤ t → r.1.awake y u = true) (hk : cut r T ≤ k) (ht : evtTime r k ≤ t) (u : Time) : r.2.events[k]? ≠ some (.restart y u) := by
  intro he
  have hx := (show r.2.ExecutionValid from hv).toStructuralValid
  obtain ⟨-, hw⟩ := hx.restart_at_wake y u (List.mem_of_getElem? he)
  rw [evtTime_of_getElem he] at ht
  change u ≤ t at ht
  have h1 : ¬ (u < time r T ∨ u = time r T ∧ 0 = 0) := (lt_cut (T := T) hv he).not.1 (not_lt.2 hk)
  have h2 : time r T < u := (not_lt.1 fun h => h1 (.inl h)).lt_of_ne fun e => h1 (.inr ⟨e.symm, rfl⟩)
  have h3 := h (u - 1) (Int.le_sub_one_of_lt h2) ((Int.sub_le_self u (by decide)).trans ht)
  rw [hw.2] at h3
  cases h3

/-- What came from the tick of time `T` on is stamped no earlier. -/
private theorem at_since (hv : (epbsSystem ep V).Valid r) {y : V} {T k : Nat} {u : Time} (hk : cut r T ≤ k) (h : At r y k u) : time r T ≤ u := by
  obtain ⟨ev, he, -, -, rfl⟩ := h
  exact not_lt.1 fun h => (lt_cut (T := T) hv he).not.1 (not_lt.2 hk) (.inl h)

private theorem at_before (hv : (epbsSystem ep V).Valid r) {y : V} {T k : Nat} {u : Time} (hk : k < cut r T) (h : At r y k u) : u < time r T := by
  obtain ⟨ev, he, -, hp, rfl⟩ := h
  exact ((lt_cut (T := T) hv he).1 hk).resolve_right fun h => hp h.2

/-- **Since the tick of time `T`**, at a later cut. -/
theorem since_cut (hv : (epbsSystem ep V).Valid r) (y : V) {T i : Nat} (hi : cut r T ≤ i) :
    Stores (n := Fintype.card V) (time r T ≤ ·) (Reads.atCut r y (cut r T)).node.ac (Reads.atCut r y i).node.ac ∧
      ∀ t, (∀ u, time r T ≤ u → u ≤ t → r.1.awake y u = true) → (∀ k < i, k < r.2.events.length → evtTime r k ≤ t) → Pools (n := Fintype.card V) (time r T ≤ ·) (Reads.atCut r y (cut r T)).node.ac (Reads.atCut r y i).node.ac := by
  have h := cuts_add hv y hi
  have hP : ∀ u, (∃ k, cut r T ≤ k ∧ k < i ∧ At r y k u) → time r T ≤ u := fun u ⟨k, a, _, b⟩ => at_since hv a b
  refine ⟨h.1.mono hP, fun t ha ht => (h.2 fun k a b u he => ?_).mono hP⟩
  exact no_restart hv ha a (ht k b (List.getElem?_eq_some_iff.1 he).1) u he

/-- **And inside a later call.** -/
theorem since_call (hv : (epbsSystem ep V).Valid r) {y : V} {T k j : Nat} (hk : cut r T ≤ k) {e} {ℓ} (he : (eventLog r y k)[j]? = some e) (hl : e.cut = .ac ℓ) (hr : ℓ.call ≠ .restart) :
    Stores (n := Fintype.card V) (time r T ≤ ·) (Reads.atCut r y (cut r T)).node.ac (taking (sp := paramsOf r y) e.acPre (evtTime r k) ℓ.call) ∧
      ((∀ u, time r T ≤ u → u ≤ evtTime r k → r.1.awake y u = true) → Pools (n := Fintype.card V) (time r T ≤ ·) (Reads.atCut r y (cut r T)).node.ac (taking (sp := paramsOf r y) e.acPre (evtTime r k) ℓ.call)) := by
  by_cases hy : ∃ ev, r.2.events[k]? = some ev ∧ ev.node = y
  swap
  · rw [(event_other (r := r) (y := y) (i := k) fun ev he h => hy ⟨ev, he, h⟩).1] at he
    cases he
  obtain ⟨ev, hev, hy⟩ := hy
  have hkl := (List.getElem?_eq_some_iff.1 hev).1
  have h := since_cut hv y hk
  have key : Stores (n := Fintype.card V) (· = evtTime r k) (Reads.atCut r y k).node.ac (taking (sp := paramsOf r y) e.acPre (evtTime r k) ℓ.call) ∧ Pools (n := Fintype.card V) (· = evtTime r k) (Reads.atCut r y k).node.ac (taking (sp := paramsOf r y) e.acPre (evtTime r k) ℓ.call) := by
    have ht := evtTime_of_getElem hev
    obtain ⟨h0, hf⟩ := fine_event hv y hkl
    have p := event_path hv y hev hy
    cases ev with
    | tick w t =>
      obtain rfl : evtTime r k = t := ht
      obtain ⟨x, ℓ', e0, p⟩ := p
      have hf' : Fine (sp := paramsOf r y) (evtTime r k) (withInput (Reads.atCut r y k).node x).ac (Reads.atCut r y k).node.fg := hf.quiet ⟨_, x, rfl⟩ fun _ h => h
      rw [e0] at he
      rcases j with _ | j
      · obtain rfl := Option.some.inj he
        cases hl
        exact taking_adds (sp := paramsOf r y) (t := evtTime r k) hf'.plainState .tick
      · have h1 := call_adds (ep := ep) (hn := card_pos y) (k := r.2.ownKey y) (t := evtTime r k) (N := withInput (Reads.atCut r y k).node x) hf'.plainState .tick nofun
        have h2 := p.adds_call h0 (fun h => h.1 rfl) (Fine.after (sp := paramsOf r y) hf' _ _ .tick nofun) (j := j) he hl
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    | deliver w o t =>
      obtain rfl : evtTime r k = t := ht
      exact p.adds_call h0 (fun h => h.1 rfl) hf he hl
    | restart w t =>
      obtain rfl : evtTime r k = t := ht
      rw [p.1] at he
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? he)
      cases hl
      exact absurd rfl hr
  have hT : ∀ u, u = evtTime r k → time r T ≤ u := by
    rintro _ rfl
    rw [evtTime_of_getElem hev]
    exact not_lt.1 fun h => (lt_cut (T := T) hv hev).not.1 (not_lt.2 hk) (.inl h)
  exact ⟨h.1.trans (key.1.mono hT), fun ha => (h.2 _ ha fun i hi hil => evtTime_mono hv hi.le hkl).trans (key.2.mono hT)⟩

private theorem had {α : Type} {τ : Time} {L₀ L L' : List (α × Time)} {P : Time → Prop} (h0 : ∀ x ∈ L₀, x.2 < τ) (h1 : More P L₀ L) (hP : ∀ u, P u → u < τ) (h2 : More (τ ≤ ·) L L') (x : α × Time) : x ∈ L ↔ x ∈ L' ∧ x.2 < τ :=
  ⟨fun h => ⟨h2.1 x h, (h1.2 x h).elim (h0 x) (hP _)⟩, fun ⟨h, h'⟩ => (h2.2 x h).resolve_right (not_le.2 h')⟩

/-- **The blocks and payloads that a node had at the tick of time `T`** are those from before. -/
theorem had_stores (hv : (epbsSystem ep V).Valid r) (y : V) {T : Nat} (hT : 0 < T) {A : State (Fintype.card V)} (h : Stores (time r T ≤ ·) (Reads.atCut r y (cut r T)).node.ac A) :
    (∀ x, x ∈ (Reads.atCut r y (cut r T)).node.ac.blocks ↔ x ∈ A.blocks ∧ x.2 < time r T) ∧ (∀ x, x ∈ (Reads.atCut r y (cut r T)).node.ac.envelopes ↔ x ∈ A.envelopes ∧ x.2 < time r T) ∧
      ∀ x, x ∈ (Reads.atCut r y (cut r T)).node.ac.observations ↔ x ∈ A.observations ∧ x.2 < time r T := by
  have h1 := (cuts_add hv y (Nat.zero_le (cut r T))).1
  have hP : ∀ u, (∃ k, 0 ≤ k ∧ k < cut r T ∧ At r y k u) → u < time r T := fun u ⟨k, _, a, b⟩ => at_before hv a b
  refine ⟨had (fun x hx => ?_) h1.1 hP h.1, had (fun _ h => (List.not_mem_nil h).elim) h1.2.1 hP h.2.1, had (fun _ h => (List.not_mem_nil h).elim) h1.2.2 hP h.2.2⟩
  obtain rfl := List.mem_singleton.1 hx
  exact mul_pos (by exact_mod_cast hT) r.1.ΔAC_pos

/-- **Every vote that a node has at the tick of time `T`** came before. -/
theorem heard_before (hv : (epbsSystem ep V).Valid r) (y : V) (T : Nat) : (∀ x ∈ (Reads.atCut r y (cut r T)).node.ac.heads, x.2 < time r T) ∧ ∀ x ∈ (Reads.atCut r y (cut r T)).node.ac.ptc, x.2 < time r T := by
  suffices key : ∀ i ≤ cut r T, (∀ x ∈ ((Reads.atCut r y i).node.ac : State (Fintype.card V)).heads, x.2 < time r T) ∧ ∀ x ∈ ((Reads.atCut r y i).node.ac : State (Fintype.card V)).ptc, x.2 < time r T from key _ le_rfl
  intro i hi
  induction i with
  | zero => exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hi)
    by_cases hr : ∃ t, r.2.events[i]? = some (.restart y t)
    · obtain ⟨t, he⟩ := hr
      obtain ⟨e1, e2⟩ := restart_pools hv he
      rw [e1, e2]
      exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
    · have h := (event_adds hv y i).2 fun t he => hr ⟨t, he⟩
      exact ⟨fun x hx => (h.1.2 x hx).elim (h1 x) (at_before hv hi), fun x hx => (h.2.2 x hx).elim (h2 x) (at_before hv hi)⟩

/-- **The votes that a node had at the tick of time `T`** are those from before, if it did not restart since. -/
theorem had_votes (hv : (epbsSystem ep V).Valid r) (y : V) {T : Nat} {A : State (Fintype.card V)} (h : Pools (time r T ≤ ·) (Reads.atCut r y (cut r T)).node.ac A) :
    (∀ x, x ∈ (Reads.atCut r y (cut r T)).node.ac.heads ↔ x ∈ A.heads ∧ x.2 < time r T) ∧ ∀ x, x ∈ (Reads.atCut r y (cut r T)).node.ac.ptc ↔ x ∈ A.ptc ∧ x.2 < time r T := by
  obtain ⟨h1, h2⟩ := heard_before hv y T
  exact ⟨had h1 (.refl (P := fun _ => False)) nofun h.1, had h2 (.refl (P := fun _ => False)) nofun h.2⟩
end Run

end Consensus.Layers.Slots.EpbsRun
end
