module
public import ConsensusLeanLayers.Slots.EpbsViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import Mathlib.Tactic.Ring

public section

/-! # What an ePBS node keeps

A node never forgets a block or a payload, and its root only climbs (`later`). While it stays awake
it forgets no vote either (`keeps`). This is said of the moments at which the level reads a node. If
the node votes early, one of these moments is in the middle of an event. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Chain Epbs Framed Goldilocks.AC

/-! ## From a call to the end of its event -/

section
variable {ep : EpbsParams} {p : Model.Public} {hn : 0 < p.n} {k : Fin p.n} {t : Time} {N N' : NodeSt ep p hn} {ℓ : List (LogEntry (clock ep p hn))} {may : (epbsAC (clock ep p hn)).Call → Prop}

private theorem Move.kept (hr : ¬ may .restart) (s : Move may k t N ℓ N') {i : Nat} {e : LogEntry (clock ep p hn)} {a} (he : ℓ[i]? = some e) (hc : e.cut = .ac a) :
    Stores (n := p.n) (· = t) (taking (sp := clock ep p hn) e.acPre t a.call) N'.ac ∧ Pools (n := p.n) (· = t) (taking (sp := clock ep p hn) e.acPre t a.call) N'.ac := by
  have one : ∀ {x e : LogEntry (clock ep p hn)} {i : Nat}, [x][i]? = some e → e = x := fun h => List.mem_singleton.1 (List.mem_of_getElem? h)
  cases s with
  | quiet A hA => cases i <;> cases he
  | record | attestation | refused => rw [one he] at hc; cases hc
  | block g B fg hB hs hf =>
    rcases (by simpa using List.mem_of_getElem? he : e = _ ∨ e = _) with rfl | rfl
    · cases hc
    · cases hc
      exact (step_votes (sp := clock ep p hn) k (A := listed N.ac B) _ t (.block B) nofun).adds
  | call g c hb hm =>
    obtain rfl := one he
    cases hc
    exact (step_votes (sp := clock ep p hn) k (A := N.ac) _ t c fun e => hr (e ▸ hm)).adds

private theorem Path.kept (h0 : 0 ≤ t) (hr : ¬ may .restart) (s : Path may k t N ℓ N') (h : Fine (sp := clock ep p hn) t N.ac N.fg) {j : Nat} {e : LogEntry (clock ep p hn)} {a} (he : ℓ[j]? = some e) (hc : e.cut = .ac a) :
    Stores (n := p.n) (· = t) (taking (sp := clock ep p hn) e.acPre t a.call) N'.ac ∧ Pools (n := p.n) (· = t) (taking (sp := clock ep p hn) e.acPre t a.call) N'.ac := by
  obtain ⟨ℓ₁, N₁, m, N₂, ℓ₂, i, p1, mv, p2, rfl, rfl, hi⟩ := s.split he
  have h1 := p1.fine h0 h
  have h2 := mv.kept hr hi hc
  have h3 := p2.adds h0 hr (mv.fine h0 h1).1
  exact ⟨h2.1.trans h3.1, h2.2.trans h3.2⟩
end

section
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **What a node has in a call it has at the end of the event.** -/
theorem call_kept (hv : (epbsSystem ep V).Valid r) {v : V} {k j : Nat} {e} {ℓ} (he : (eventLog r v k)[j]? = some e) (hl : e.cut = .ac ℓ) (hr : ℓ.call ≠ .restart) :
    Stores (n := Fintype.card V) (· = evtTime r k) (taking (sp := paramsOf r v) e.acPre (evtTime r k) ℓ.call) (Reads.atCut r v (k + 1)).node.ac ∧
      Pools (n := Fintype.card V) (· = evtTime r k) (taking (sp := paramsOf r v) e.acPre (evtTime r k) ℓ.call) (Reads.atCut r v (k + 1)).node.ac := by
  obtain ⟨ev, hev, hy, ht, h0, -⟩ := call_event hv he
  have hf := fine_atCut hv v k h0 fun i hi _ => evtTime_mono hv hi.le (List.getElem?_eq_some_iff.1 hev).1
  have p := event_path hv v hev hy
  cases ev with
  | tick w t =>
    obtain rfl : t = evtTime r k := ht
    obtain ⟨x, ℓ', e0, p⟩ := p
    have hf' : Fine (sp := paramsOf r v) (evtTime r k) (withInput (Reads.atCut r v k).node x).ac (Reads.atCut r v k).node.fg := hf.quiet ⟨_, x, rfl⟩ fun _ h => h
    have hf2 := Fine.after (sp := paramsOf r v) hf' (r.2.ownKey v) (Goldilocks.Node.frame (withInput (Reads.atCut r v k).node x)) .tick nofun
    rw [e0] at he
    rcases j with _ | j
    · obtain rfl := Option.some.inj he
      cases hl
      have h1 := (step_votes (sp := paramsOf r v) (r.2.ownKey v) (A := (withInput (Reads.atCut r v k).node x).ac) (Goldilocks.Node.frame (withInput (Reads.atCut r v k).node x)) (evtTime r k) .tick nofun).adds
      have h2 := p.adds h0 (fun h => h.1 rfl) hf2
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · exact p.kept h0 (fun h => h.1 rfl) hf2 (j := j) he hl
  | deliver w o t =>
    obtain rfl : t = evtTime r k := ht
    exact p.kept h0 (fun h => h.1 rfl) hf he hl
  | restart w t =>
    rw [p.1] at he
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? he)
    cases hl
    exact absurd rfl hr
end

/-! ## Blocks, payloads and the root -/

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- **Moment `m'` is later**, as far as blocks, payloads and the root tell. -/
structure Later (m m' : Moment r) : Prop where
  tree : m.fg.tree ⊆ m'.fg.tree
  root : m'.fg.Anc m.fg.F m'.fg.F
  envelopes : m.ac.envelopes ⊆ m'.ac.envelopes
  observations : m.ac.observations ⊆ m'.ac.observations

namespace Later
variable {m m' m'' : Moment r}

theorem refl : Later m m := ⟨fun _ h => h, .refl, fun _ h => h, fun _ h => h⟩

theorem trans (h : Later m m') (h' : Later m' m'') : Later m m'' :=
  ⟨h.tree.trans h'.tree, (Goldilocks.Anc.mono h'.tree h.root).trans h'.root, fun _ hx => h'.envelopes (h.envelopes hx), fun _ hx => h'.observations (h.observations hx)⟩

theorem has (h : Later m m') : m.has ⊆ m'.has := by
  rintro X ⟨A, hA, e, hp⟩
  refine ⟨A, h.tree hA, e, fun hX => ?_⟩
  obtain ⟨P, ⟨w, hP⟩, hb, u, hu⟩ := hp hX
  exact ⟨P, ⟨w, h.envelopes hP⟩, hb, u, h.observations hu⟩

theorem root_le [Ordered r] (h : Later m m') (hm : m'.fg.tree ⊆ HonestBlocks r) (hF : m'.fg.F ∈ m'.fg.tree) (hF' : m.fg.F ∈ m.fg.tree) : m.root ≤ m'.root :=
  open_le.2 (.inr (.inr ⟨m.fg.F, m'.fg.F, ⟨hm (h.tree hF'), rfl⟩, ⟨hm hF, rfl⟩, Goldilocks.Anc.mono hm h.root⟩))
end Later

omit [Nonempty V] in
private theorem fg_later (y : V) {i i' : Nat} (h : i ≤ i') : (Reads.atCut r y i).node.fg.tree ⊆ (Reads.atCut r y i').node.fg.tree ∧ (Reads.atCut r y i').node.fg.Anc (Reads.atCut r y i).node.fg.F (Reads.atCut r y i').node.fg.F := by
  rcases h.eq_or_lt with rfl | h
  · exact ⟨fun _ h => h, .refl⟩
  · exact fgBeforeCall_F_anc y 0 h

/-- From tick to tick. -/
private theorem ticks_later (hv : (epbsSystem ep V).Valid r) (v : V) {T T' : Nat} (h : T ≤ T') : Later (atTick r v T) (atTick r v T') := by
  have hc := cut_le (time_mono (r := r) h)
  have h1 := (since_cut hv v hc).1
  exact ⟨(fg_later v hc).1, (fg_later v hc).2, fun x => h1.2.1.1 x, fun x => h1.2.2.1 x⟩

/-- From a tick to an early vote of the same slot. -/
theorem Early.after (hv : (epbsSystem ep V).Valid r) {v : V} {s k j : Nat} {m : Moment r} {e ℓ} (E : Early r v s m k j e ℓ) {T : Nat} (h : T ≤ 4 * s) :
    Later (atTick r v T) m ∧ ((∀ u, time r T ≤ u → u ≤ evtTime r k → r.1.awake v u = true) → Pools (n := Fintype.card V) (time r T ≤ ·) (atTick r v T).ac m.ac) := by
  have hc := (cut_le (time_mono (r := r) h)).trans E.cut
  obtain ⟨h1, h2⟩ := since_call hv hc E.entry E.call E.move
  have h3 := fgBeforeCall_mono (r := r) v k (Nat.zero_le j)
  have h4 := fg_later (r := r) v hc
  rw [← before_fg v k j] at h3
  rw [E.is]
  exact ⟨⟨h4.1.trans h3.1, (Goldilocks.Anc.mono h3.1 h4.2).trans h3.2, fun x => h1.2.1.1 x, fun x => h1.2.2.1 x⟩, h2⟩

/-- From an early vote to a later tick. -/
theorem Early.until (hv : (epbsSystem ep V).Valid r) {v : V} {s k j : Nat} {m : Moment r} {e ℓ} (E : Early r v s m k j e ℓ) {T : Nat} (h : 4 * s + 1 ≤ T) :
    Later m (atTick r v T) ∧ ((∀ u, evtTime r k ≤ u → u ≤ time r T → r.1.awake v u = true) → m.ac.heads ⊆ (atTick r v T).ac.heads ∧ m.ac.ptc ⊆ (atTick r v T).ac.ptc) := by
  obtain ⟨ev, hev, -, ht, -⟩ := call_event hv E.entry
  have hk : k < EpbsRun.cut r T := (lt_cut hv hev).2 (.inl (ht ▸ E.before.trans_le (time_mono h)))
  obtain ⟨h1, h2⟩ := call_kept hv E.entry E.call E.move
  obtain ⟨h3, h4⟩ := cuts_add hv v (Nat.succ_le_of_lt hk)
  have h5 := fgBeforeCall_F_anc (r := r) v j hk
  rw [← before_fg v k j] at h5
  rw [E.is]
  refine ⟨⟨h5.1, h5.2, fun x hx => h3.2.1.1 x (h1.2.1.1 x hx), fun x hx => h3.2.2.1 x (h1.2.2.1 x hx)⟩, fun ha => ?_⟩
  have h4 := h4 fun i hi hic u hu => by
    obtain ⟨-, hw⟩ := (show r.2.ExecutionValid from hv).toStructuralValid.restart_at_wake v u (List.mem_of_getElem? hu)
    have hu1 : evtTime r i = u := evtTime_of_getElem hu
    have hi1 : evtTime r k ≤ u := hu1 ▸ evtTime_mono hv (Nat.le_of_succ_le hi) (List.getElem?_eq_some_iff.1 hu).1
    have hu2 : u ≤ time r T := ((lt_cut hv hu).1 hic).elim le_of_lt fun h => h.1.le
    -- a restart at the time of the vote would be before it
    have hne : evtTime r k ≠ u := fun e => by
      have hs := List.pairwise_iff_getElem.1 (show r.2.ExecutionValid from hv).toStructuralValid.sorted k i (List.getElem?_eq_some_iff.1 hev).1 (List.getElem?_eq_some_iff.1 hu).1 (Nat.lt_of_succ_le hi)
      rw [(List.getElem?_eq_some_iff.1 hev).2, (List.getElem?_eq_some_iff.1 hu).2] at hs
      rcases hs with hs | ⟨-, hs⟩
      · exact absurd hs (not_lt.2 (ht.trans e).ge)
      · rcases E.sends with h | ⟨o, h⟩ <;> (rw [h] at hev; cases hev; exact Nat.not_succ_le_zero _ hs)
    have h3 := ha (u - 1) (Int.le_sub_one_of_lt (hi1.lt_of_ne hne)) ((Int.sub_le_self u (by decide)).trans hu2)
    rw [hw.2] at h3
    cases h3
  exact ⟨fun x hx => h4.1.1 x (h2.1.1 x hx), fun x hx => h4.2.1 x (h2.2.1 x hx)⟩

/-- **A node never forgets a block or a payload, and its root only climbs**, also through a restart. -/
theorem later (hv : (epbsSystem ep V).Valid r) (v : V) {T T' : Nat} (h : T ≤ T') : Later (EpbsRun.at r v T) (EpbsRun.at r v T') := by
  induction T', h using Nat.le_induction with
  | base => exact .refl
  | succ T' _ ih =>
    refine ih.trans ?_
    rcases at_cases (r := r) v (T' + 1) with ⟨h1, he⟩ | ⟨-, h1⟩
    · obtain ⟨k, j, e, ℓ, E⟩ := early_of hv he
      rw [at_eq (by omega)]
      exact (E.after hv (by omega)).1
    · rw [h1]
      rcases at_cases (r := r) v T' with ⟨h2, he⟩ | ⟨-, h2⟩
      · obtain ⟨k, j, e, ℓ, E⟩ := early_of hv he
        exact (E.until hv (by omega)).1
      · rw [h2]
        exact ticks_later hv v (Nat.le_succ T')

/-- The root of one store is below that of a later one. -/
private theorem fg_root_le [Ordered r] {A A' : State (Fintype.card V)} {st st' : Goldilocks.Store (params r).toParams (Header (params r).n)} (h : (reading r).IsStore st) (h' : (reading r).IsStore st') (ha : st'.Anc st.F st'.F) :
    (⟨A, st⟩ : Moment r).root ≤ (⟨A', st'⟩ : Moment r).root :=
  open_le.2 (.inr (.inr ⟨st.F, st'.F, ⟨h.sub (Goldilocks.Store.cache_invariants _ _ _ _ h.reachable).1, rfl⟩, ⟨h'.sub (Goldilocks.Store.cache_invariants _ _ _ _ h'.reachable).1, rfl⟩, Goldilocks.Anc.mono h'.sub ha⟩))

/-- **Inside an event** too the blocks grow and the root climbs. -/
theorem before_later [Ordered r] (hc : Faithful r) {v : V} {k : Nat} (hk : k < r.2.events.length) (hy : r.2.point.HonestAt v (evtTime r k)) {j j' : Nat} (h : j ≤ j') :
    (before r v k j).fg.tree ⊆ (before r v k j').fg.tree ∧ (before r v k j).root ≤ (before r v k j').root := by
  have h1 := fgBeforeCall_mono (r := r) v k h
  rw [← before_fg v k j, ← before_fg v k j'] at h1
  exact ⟨h1.1, fg_root_le (isStore_before hc hk hy j) (isStore_before hc hk hy j') h1.2⟩

/-- And so they do from any call to the end of its event. -/
theorem before_end [Ordered r] (hc : Faithful r) {v : V} {k : Nat} (hk : k < r.2.events.length) (hy : r.2.point.HonestAt v (evtTime r k)) (j : Nat) :
    let m : Moment r := ⟨(Reads.atCut r v (k + 1)).node.ac, (Reads.atCut r v (k + 1)).node.fg⟩
    (before r v k j).fg.tree ⊆ m.fg.tree ∧ (before r v k j).root ≤ m.root := by
  have h1 := fgBeforeCall_F_anc (r := r) v j (Nat.lt_succ_self k)
  rw [← before_fg v k j] at h1
  have h0 := (Family.cutTime_succ_mem hc.exec hk).1
  exact ⟨h1.1, fg_root_le (isStore_before hc hk hy j) (isStore_atCut hk h0 (fun i hi => evtTime_mono hc.exec (Nat.le_of_lt_succ hi) hk) hy) h1.2⟩

/-! ## Votes -/

section Up
variable [Ordered r] (c W η : Time)

/-- **While a node is awake it forgets no vote**, until it has counted the slot. -/
theorem keeps (hv : (epbsSystem ep V).Valid r) {s : Nat} {v : V} : ∀ d', d' ≤ 6 → v ∈ (run r c W η).up s d' → ∀ d ≤ d',
    (EpbsRun.at r v (4 * s + d)).ac.heads ⊆ (EpbsRun.at r v (4 * s + d')).ac.heads ∧ (EpbsRun.at r v (4 * s + d)).ac.ptc ⊆ (EpbsRun.at r v (4 * s + d')).ac.ptc := by
  intro d'
  induction d' with
  | zero => intro _ _ d hd; obtain rfl := Nat.le_zero.1 hd; exact ⟨fun _ h => h, fun _ h => h⟩
  | succ d' ih =>
    intro h6 hu d hd
    rcases hd.eq_or_lt with rfl | hd
    · exact ⟨fun _ h => h, fun _ h => h⟩
    have old := ih (Nat.le_of_succ_le h6) (up_mono c W η hv s (Nat.le_succ d') hu) d (Nat.le_of_lt_succ hd)
    suffices h : (EpbsRun.at r v (4 * s + d')).ac.heads ⊆ (EpbsRun.at r v (4 * s + (d' + 1))).ac.heads ∧ (EpbsRun.at r v (4 * s + d')).ac.ptc ⊆ (EpbsRun.at r v (4 * s + (d' + 1))).ac.ptc from
      ⟨fun _ hx => h.1 (old.1 hx), fun _ hx => h.2 (old.2 hx)⟩
    rcases at_cases (r := r) v (4 * s + (d' + 1)) with ⟨h1, he⟩ | ⟨hn, h1⟩
    · -- it votes early now
      obtain ⟨k, j, e, ℓ, E⟩ := early_of hv he
      rw [at_eq (by omega)]
      have h := (E.after hv (T := 4 * s + d') (by omega)).2 fun u a b => E.awake u ((time_mono (by omega)).trans a) b
      exact ⟨fun x => h.1.1 x, fun x => h.2.1 x⟩
    · obtain ⟨⟨-, haw⟩, -⟩ : v ∈ (epbsToday r c W η).up s (d' + 1) ∧ time r (4 * s + (d' + 1)) ≤ r.2.horizon := by
        refine hu.resolve_right fun ⟨h5, hm⟩ => ?_
        exact hn ⟨by omega, by rwa [show (4 * s + (d' + 1)) / 4 = s + 1 by omega]⟩
      have haw : ∀ u, time r (4 * s) ≤ u → u ≤ time r (4 * s + (d' + 1)) → r.1.awake v u = true := haw
      rw [h1]
      rcases at_cases (r := r) v (4 * s + d') with ⟨h2, he⟩ | ⟨-, h2⟩
      · obtain ⟨k, j, e, ℓ, E⟩ := early_of hv he
        exact (E.until hv (by omega)).2 fun u a b => haw u ((time_mono (by omega)).trans (E.start.trans a)) b
      · rw [h2]
        have h := (since_cut hv v (cut_le (time_mono (r := r) (Nat.le_succ (4 * s + d'))))).2 _ (fun u a b => haw u ((time_mono (by omega)).trans a) b) fun k hk hkl => by
          have he := List.getElem?_eq_getElem hkl
          rw [evtTime_of_getElem he]
          exact ((lt_cut hv he).1 hk).elim le_of_lt fun h => h.1.le
        exact ⟨fun x => h.1.1 x, fun x => h.2.1 x⟩

/-- The same in the words of the run (`Chain.Run.Follows.keeps`). -/
theorem seen_keeps (hv : (epbsSystem ep V).Valid r) {s d' : Nat} (h6 : d' ≤ 6) {v : V} (hu : v ∈ (run r c W η).up s d') {d : Nat} (hd : d ≤ d') : (run r c W η).seen v s d ⊆ (run r c W η).seen v s d' ∧ (mail r).votes v s d ⊆ (mail r).votes v s d' :=
  have h := keeps c W η hv d' h6 hu d hd
  ⟨fun _ ⟨y, t, hy, h'⟩ => ⟨y, t, h.1 hy, h'⟩, fun _ ⟨y, t, hy, h'⟩ => ⟨y, t, h.2 hy, h'⟩⟩
end Up

end Consensus.Layers.Slots.EpbsRun
end
