module
public import ConsensusLeanTest.Layers.Slots.EpbsSound
public import ConsensusLeanTest.Layers.Slots.EpbsFine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeEffect
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Every moment of a node in a run is in order

`Good t m` says that moment `m` is in order at time `t`, and that its blocks are among those that
honest nodes held. This is so at each cut (`good_atCut`), before each call and inside it
(`good_call`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The state of a node at a cut is in order**, at any time after the events before the cut. -/
theorem fine_atCut (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) {T : Time} (h0 : 0 ≤ T) (hT : ∀ k < i, k < r.2.events.length → evtTime r k ≤ T) :
    let N : NodeSt ep (Model.pubOf r.1) (card_pos y) := (Reads.atCut r y i).node
    Fine (sp := clock ep (Model.pubOf r.1) (card_pos y)) T N.ac N.fg := by
  induction i generalizing T with
  | zero =>
    have h := (Fine.start (sp := clock ep (Model.pubOf r.1) (card_pos y))).later h0
    exact { h with }
  | succ i ih =>
    have old := fun T h0 h => ih (T := T) h0 h
    by_cases hy : ∃ ev, r.2.events[i]? = some ev ∧ ev.node = y
    · obtain ⟨ev, he, hy⟩ := hy
      have hi := (List.getElem?_eq_some_iff.1 he).1
      have ht := evtTime_of_getElem he
      have hpos : 0 ≤ ev.time := ht ▸ (Family.cutTime_succ_mem hv hi).1
      have h1 := old ev.time hpos fun k hk hkl => ht ▸ evtTime_mono hv hk.le hi
      have hle : ev.time ≤ T := ht ▸ hT i (Nat.lt_succ_self i) hi
      refine Fine.later ?_ hle
      have p := event_path hv y he hy
      cases ev with
      | tick w t =>
        obtain ⟨x, ℓ, -, p⟩ := p
        refine p.fine hpos (Fine.after (sp := clock ep (Model.pubOf r.1) (card_pos y)) (A := (withInput _ x).ac) ?_ _ _ .tick nofun)
        exact h1.quiet ⟨_, x, rfl⟩ fun _ h => h
      | deliver w o t => exact p.fine hpos h1
      | restart w t =>
        have h2 := Fine.after (sp := clock ep (Model.pubOf r.1) (card_pos y)) h1 (r.2.ownKey y) (Goldilocks.Node.frame (Reads.atCut r y i).node) .restart nofun
        exact Eq.mpr (congrArg (fun M : NodeSt ep (Model.pubOf r.1) (card_pos y) => Fine (sp := clock ep (Model.pubOf r.1) (card_pos y)) t M.ac M.fg) p.2) h2
    · have e := (event_other (r := r) (y := y) (i := i) fun ev he h => hy ⟨ev, he, h⟩).2
      dsimp only
      rw [e]
      exact old T h0 fun k hk => hT k (hk.trans (Nat.lt_succ_self i))

section Inside
variable {p : Model.Public} {hn : 0 < p.n} {k : Fin p.n} {t : Time} {N N' : NodeSt ep p hn} {ℓ m : List (LogEntry (clock ep p hn))} {may : (epbsAC (clock ep p hn)).Call → Prop}

theorem Move.tree (s : Move may k t N m N') : N.fg.tree ⊆ N'.fg.tree := by
  cases s with
  | attestation g a =>
    intro B hB
    change (N.fg.onAttestation a).blocks B.root = some B
    rw [(Goldilocks.Store.onAttestation_fields N.fg a).1]; exact hB
  | block g B fg hB hs hf =>
    obtain ⟨hn, hb⟩ := store_onBlock_blocks hf
    intro C hC
    have hC : N.fg.blocks C.root = some C := hC
    change fg.blocks C.root = some C
    rw [hb, Function.update_of_ne]
    · exact hC
    · intro e; rw [e, hn] at hC; cases hC
  | _ => exact fun _ h => h

theorem Path.tree (h : Path may k t N ℓ N') : N.fg.tree ⊆ N'.fg.tree := by
  induction h with
  | refl => exact fun _ h => h
  | tail _ s ih => exact fun _ h => s.tree (ih h)

private theorem mem_one' {α : Type} {x e : α} {i : Nat} (h : [x][i]? = some e) : i = 0 ∧ e = x := by
  rcases i with _ | i
  · exact ⟨rfl, (Option.some.inj h).symm⟩
  · simp at h

/-- **A call of the chain inside a move**: the state that it reads, and the store at this moment. -/
theorem Move.call_at (h0 : 0 ≤ t) (s : Move may k t N m N') (h : Fine (sp := clock ep p hn) t N.ac N.fg) {i : Nat} {e : LogEntry (clock ep p hn)} {a} (he : m[i]? = some e) (hc : e.cut = .ac a) :
    ∃ g M, e = acEntry g k M t a.call ∧ (m.take i).foldl (fun st e => EpbsRun.stored st e.cut) N.fg = M.fg ∧ M.fg = N'.fg ∧ Fine (sp := clock ep p hn) t (taking M.ac t a.call) M.fg := by
  obtain ⟨-, key⟩ := s.fine h0 h
  obtain ⟨g, M, h1, h2, h3, h4⟩ := key i e a he hc
  refine ⟨g, M, h1, ?_, h2, ?_⟩
  · rw [h2]
    cases s with
    | block g' B fg hB hs hf =>
      rcases i with _ | _ | i
      · cases Option.some.inj he; cases hc
      · change (N.fg.onBlock B).getD N.fg = fg
        rw [hf]; rfl
      · simp at he
    | quiet A hA => cases i <;> cases he
    | refused g' B hB hf => obtain ⟨-, rfl⟩ := mem_one' he; cases hc
    | attestation g' a' ha => obtain ⟨-, rfl⟩ := mem_one' he; cases hc
    | record g' B a' Λ ha => obtain ⟨-, rfl⟩ := mem_one' he; cases hc
    | call g' c hb hm => obtain ⟨rfl, -⟩ := mem_one' he; rfl
  · by_cases hr : a.call = .restart
    · cases s with
      | call g' c hb hm =>
        obtain ⟨-, e'⟩ := mem_one' he
        have hM : M.ac = N.ac := congrArg LogEntry.acPre (h1.symm.trans e')
        rw [hr, hM, h2]
        exact Fine.takes (sp := clock ep p hn) h .restart nofun
      | block g' B fg hB hs hf =>
        rcases i with _ | _ | i
        · cases Option.some.inj he; cases hc
        · cases Option.some.inj he; cases hc; cases hr
        · simp at he
      | quiet A hA => cases i <;> cases he
      | refused g' B hB hf => obtain ⟨-, rfl⟩ := mem_one' he; cases hc
      | attestation g' a' ha => obtain ⟨-, rfl⟩ := mem_one' he; cases hc
      | record g' B a' Λ ha => obtain ⟨-, rfl⟩ := mem_one' he; cases hc
    · exact h4 hr

/-- **A call of the chain on a path.** -/
theorem Path.call_at (h0 : 0 ≤ t) (s : Path may k t N ℓ N') (h : Fine (sp := clock ep p hn) t N.ac N.fg) {j : Nat} {e : LogEntry (clock ep p hn)} {a} (he : ℓ[j]? = some e) (hc : e.cut = .ac a) :
    ∃ g M, e = acEntry g k M t a.call ∧ (ℓ.take j).foldl (fun st e => EpbsRun.stored st e.cut) N.fg = M.fg ∧ M.fg.tree ⊆ N'.fg.tree ∧ Fine (sp := clock ep p hn) t (taking M.ac t a.call) M.fg := by
  obtain ⟨ℓ₁, N₁, m, N₂, ℓ₂, i, p1, mv, p2, rfl, rfl, hi⟩ := s.split he
  obtain ⟨g, M, h1, h2, h3, h4⟩ := mv.call_at h0 (p1.fine h0 h) hi hc
  refine ⟨g, M, h1, ?_, h3 ▸ p2.tree, h4⟩
  have hl : i ≤ m.length := (List.getElem?_eq_some_iff.1 hi).1.le
  rw [List.append_assoc, List.take_length_add_append, List.take_append_of_le_length hl]
  refine List.foldl_append.trans ?_
  rw [p1.stored]
  exact h2
end Inside

/-! ## Moments -/

variable [Nonempty V]

/-- **The moment is in order at time `t`.** -/
structure Good (t : Time) (m : Moment r) : Prop where
  fine : Fine (sp := params r) t m.ac m.fg
  honest : m.fg.tree ⊆ HonestBlocks r

/-- Own votes keep it. -/
theorem Good.votes {t : Time} {m : Moment r} {k : Fin (params r).n} {A : State (Fintype.card V)} (h : Good t m) (hv : OwnVotes (params r) k t m.ac A) : Good t { m with ac := A } :=
  ⟨h.fine.votes hv, h.honest⟩

/-- At a cut. The node is honest at time `t`, which is no earlier than the events before the cut. -/
theorem good_atCut (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} {t : Time} (hi : i ≤ r.2.events.length) (h0 : 0 ≤ t) (hT : ∀ k < i, evtTime r k ≤ t) (hy : r.2.point.HonestAt y t) :
    Good (r := r) t ⟨(Reads.atCut r y i).node.ac, (Reads.atCut r y i).node.fg⟩ :=
  ⟨fine_atCut hv y i h0 fun k hk _ => hT k hk, fun _ hB => ⟨y, i, t, hi, h0, hT, hy, hB⟩⟩

/-- **A call of the chain in a run**: the entry of the log, and the store at this moment. -/
theorem call_entry (hv : (epbsSystem ep V).Valid r) {v : V} {k j : Nat} {e} {ℓ} (he : (eventLog r v k)[j]? = some e) (hl : e.cut = .ac ℓ) :
    ∃ (g : _) (M : NodeSt ep (Model.pubOf r.1) (card_pos v)), e = acEntry g (r.2.ownKey v) M (evtTime r k) ℓ.call ∧ M.fg = (before r v k j).fg ∧
      Fine (sp := clock ep (Model.pubOf r.1) (card_pos v)) (evtTime r k) (taking (sp := clock ep (Model.pubOf r.1) (card_pos v)) M.ac (evtTime r k) ℓ.call) M.fg := by
  by_cases hy : ∃ ev, r.2.events[k]? = some ev ∧ ev.node = v
  swap
  · rw [(event_other (r := r) (y := v) (i := k) fun ev he h => hy ⟨ev, he, h⟩).1] at he
    cases he
  obtain ⟨ev, hev, hy⟩ := hy
  have hk := (List.getElem?_eq_some_iff.1 hev).1
  have ht := evtTime_of_getElem hev
  have hpos : 0 ≤ evtTime r k := (Family.cutTime_succ_mem hv hk).1
  have h1 := fine_atCut hv v k hpos fun i hi hil => evtTime_mono hv hi.le hk
  have p := event_path hv v hev hy
  unfold before
  dsimp only
  cases ev with
  | tick w t =>
    obtain rfl : evtTime r k = t := ht
    obtain ⟨x, ℓ', e0, p⟩ := p
    have h2 : Fine (sp := clock ep (Model.pubOf r.1) (card_pos v)) (evtTime r k) (withInput (Reads.atCut r v k).node x).ac (Reads.atCut r v k).node.fg := h1.quiet ⟨_, x, rfl⟩ fun _ h => h
    rw [e0] at he ⊢
    rcases j with _ | j
    · obtain rfl := Option.some.inj he
      cases hl
      exact ⟨_, withInput (Reads.atCut r v k).node x, rfl, rfl, Fine.takes (sp := clock ep (Model.pubOf r.1) (card_pos v)) h2 .tick nofun⟩
    · obtain ⟨g, M, e1, e2, -, e4⟩ := p.call_at hpos (Fine.after (sp := clock ep (Model.pubOf r.1) (card_pos v)) h2 _ _ .tick nofun) (j := j) he hl
      exact ⟨g, M, e1, e2.symm, e4⟩
  | deliver w o t =>
    obtain rfl : evtTime r k = t := ht
    obtain ⟨g, M, e1, e2, -, e4⟩ := p.call_at hpos h1 he hl
    exact ⟨g, M, e1, e2.symm, e4⟩
  | restart w t =>
    obtain rfl : evtTime r k = t := ht
    obtain ⟨e0, -⟩ := p
    rw [e0] at he ⊢
    obtain ⟨rfl, rfl⟩ := mem_one' he
    cases hl
    exact ⟨_, (Reads.atCut r v k).node, rfl, rfl, Fine.takes (sp := clock ep (Model.pubOf r.1) (card_pos v)) h1 .restart nofun⟩

/-- **Before each call of the chain, and inside it**: the state that the call takes is in order. The call reads the frame of this moment. -/
theorem good_call (hc : Clean r) {v : V} {k j : Nat} {e} {ℓ} (he : (eventLog r v k)[j]? = some e) (hl : e.cut = .ac ℓ) (hy : r.2.point.HonestAt v (evtTime r k)) :
    Good (r := r) (evtTime r k) { before r v k j with ac := taking (sp := params r) e.acPre (evtTime r k) ℓ.call } ∧ ℓ.frame = (before r v k j).fg.toFrame ∧
      e.acPost = ((epbsAC (params r)).step (r.2.ownKey v) e.acPre ℓ.frame (evtTime r k) ℓ.call).1 ∧
        ℓ.emits = ((epbsAC (params r)).step (r.2.ownKey v) e.acPre ℓ.frame (evtTime r k) ℓ.call).2 := by
  have hk : k < r.2.events.length := by
    by_contra hk
    rw [(event_other (r := r) (y := v) (i := k) fun ev he => absurd (List.getElem?_eq_some_iff.1 he).1 hk).1] at he
    cases he
  obtain ⟨g, M, rfl, e2, h⟩ := call_entry hc.exec he hl
  have hl' := Goldilocks.Cut.ac.inj hl
  have hf : ℓ.frame = Goldilocks.Node.frame M := (congrArg Goldilocks.ACLabel.frame hl').symm
  refine ⟨⟨?_, (isStore_before hc hk hy j).sub⟩, ?_, ?_, ?_⟩
  · rw [e2] at h; exact h
  · rw [hf, ← e2]; rfl
  · rw [hf]; rfl
  · rw [hf]; exact (congrArg Goldilocks.ACLabel.emits hl').symm

end Consensus.Layers.Slots.EpbsRun
end
