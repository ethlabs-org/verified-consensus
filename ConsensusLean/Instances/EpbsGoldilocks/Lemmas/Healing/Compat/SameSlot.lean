module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Confirmations
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # Reads of one slot

An honest read of slot `s` confirms a node `x` (`SlotRead`): regularly at `t_s + 6Δ`, or
optimistically before `t_s + 2Δ`. Its votes are HEAD ballots, whose targets are nodes: a beacon
block with a payload status. The counting is `ProtocolBlocks.AC.Confirms` (`SlotRead.counted`),
where a vote's signer is its seat and the committee is the slot's seats:

* `SlotRead.comparable`: two reads of one slot confirm comparable nodes, since a ballot that both
  count has its target above both;
* `SlotRead.supporter`: a read counts a ballot that an honest seat cast.

The first needs that a regular read holds each ballot that the other read supports, or two others of
its signer. The proofs for a sleepy run, the healing proofs and the lock writers get this from
different network services, so it is a premise. -/

public section

namespace Consensus.EpbsGoldilocks

open ProtocolBlocks.AC (Held Confirms)

/-- **`Q` holds `v` or an equivocation of its signer**: the form in which the head relay
(`head_held_before_freeze`) delivers a ballot, `v` itself or two other ballots of its signer and
slot. -/
def HoldsOrEquivocates {n : Nat} {α : Type} (Q : Declaration n α) (v : Ballot n α) : Prop :=
  v ∈ Q.held ∨ ∃ a₁ ∈ Q.held, ∃ a₂ ∈ Q.held, a₁ ≠ a₂ ∧ a₁ ≠ v ∧ a₂ ≠ v ∧
    a₁.signer = v.signer ∧ a₂.signer = v.signer ∧ a₁.slot = v.slot ∧ a₂.slot = v.slot

theorem holdsOrEquivocates_iff {n : Nat} {α : Type} {Q : Declaration n α} {v : Ballot n α} :
    HoldsOrEquivocates Q v ↔ v ∈ Q.held ∨ ∃ a₁ ∈ Q.held, ∃ a₂ ∈ Q.held, a₁ ≠ a₂ ∧ a₁ ≠ v ∧
      a₂ ≠ v ∧ a₁.signer = v.signer ∧ a₂.signer = v.signer ∧ a₁.slot = v.slot ∧
      a₂.slot = v.slot := Iff.rfl

private theorem HoldsOrEquivocates.held {n : Nat} {α : Type} {Q : Declaration n α}
    {v : Ballot n α} (h : HoldsOrEquivocates Q v) :
    Held Ballot.signer (↑Q.held : Set (Ballot n α)) v :=
  h.imp id fun ⟨a, ha, b, hb, hne, _, _, h1, h2, _⟩ => ⟨a, ha, b, hb, hne, h1, h2⟩

/-- A score for `q` that is a majority of the participants confirms. It counts the supporting
ballots for `q` that are their signer's only one. -/
private theorem confirms_of_score {n c : Nat} {α : Type} {Q : Declaration n α} {q : α → Prop}
    (h : Q.participants.card < 2 * Q.score q) (hc : Q.participants.card ≤ c) :
    Confirms Ballot.signer c {a | a ∈ Q.held ∧ a ∈ Q.support ∧ q a.target ∧
      ∀ b ∈ Q.held, b.signer = a.signer → b = a} (some ↑Q.held) := by
  classical
  have hp : (Ballot.signer '' (↑Q.held : Set (Ballot n α))).ncard = Q.participants.card := by
    rw [← Finset.coe_image, Set.ncard_coe_finset]; rfl
  refine .regular (hp.trans_le hc) (fun a ha => ⟨ha.1, ha.2.2.2⟩)
    (hp.trans_lt (h.trans_le (Nat.mul_le_mul_left 2 ?_)))
  unfold Declaration.score
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard fun k hk => ?_
  have hk := (Finset.mem_filter.mp hk).2
  dsimp only at hk
  split at hk
  · cases hk
  · rename_i hc
    obtain ⟨a, ha, hs, hq⟩ := hk
    obtain ⟨hh, rfl⟩ := Finset.mem_filter.mp ha
    exact ⟨a, ⟨hh, hs, hq, fun b hb hbe =>
      Finset.card_le_one.mp (not_lt.mp hc) b (Finset.mem_filter.mpr ⟨hb, hbe⟩) a ha⟩, rfl⟩

/-- Refined paths of a frame whose blocks are erased blocks of `T` are paths of `T`: erasure keeps
roots, parents, slots and the payload binding. -/
theorem extends_of_sub_erase {n : Nat} {Φ Ψ : Frame n} {T : Set (Beacon n)}
    (h : Φ.tree ⊆ eraseBlock '' T) (hT : T ⊆ Ψ.tree) {x y : Node} (hx : Extends Φ x y) :
    Extends Ψ x y := by
  induction hx with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨B, hB, hBr, he⟩ := he
    obtain ⟨X, hX, rfl⟩ := h hB
    refine ih.tail ⟨X, hT hX, hBr, ?_⟩
    rcases he with he | ⟨hp, C, hC, hCr, hb⟩
    · exact Or.inl he
    · obtain ⟨Y, hY, rfl⟩ := h hC
      obtain ⟨h1, h2, h3⟩ := hb
      exact Or.inr ⟨hp, Y, hT hY, hCr, h1, h2, h3⟩

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An honest regular read of slot `s` confirming `x`**: a regular tally recorded at event `i`
by a node honest after the event, whose confirmation over its own frame and view is `x`. -/
def RegularRead (r : (epbsSystem ep V).Run) (v : V) (i : Nat) (q : Tally (Fintype.card V))
    (s : Nat) (x : Node) : Prop :=
  i < r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime (i + 1)) ∧
    q ∈ Reads.talliesAt r v i ∧ q.kind = .regular ∧ q.slot = s ∧
    Confirmation.getConfirmation q.frame s q.heads = some x

theorem regularRead_iff {v : V} {i : Nat} {q : Tally (Fintype.card V)} {s : Nat} {x : Node} :
    RegularRead r v i q s x ↔ i < r.2.events.length ∧
      r.2.point.HonestAt v (r.2.cutTime (i + 1)) ∧ q ∈ Reads.talliesAt r v i ∧
      q.kind = .regular ∧ q.slot = s ∧
      Confirmation.getConfirmation q.frame s q.heads = some x := Iff.rfl

/-- A refined path of an honest tally's frame is a run path. -/
theorem runExtends_of_tally (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat}
    (hi : i < r.2.events.length) (hvi : r.2.point.HonestAt v (r.2.cutTime (i + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v i) {x y : Node}
    (h : Extends q.frame x y) : RunExtends r x y := by
  have hv' : r.2.ExecutionValid := hv
  obtain ⟨-, htree⟩ := tally_frame_retained r.2 hv' v i hi q hq
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hi) hvi
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (i + 1))).1
  have hG := (Goldilocks.Store.accepted_tree _ _ _ _ hreach).2.2.1
  exact ⟨_, hsub hG, extends_of_sub_erase (Ψ := ⟨HonestBlocks r, _, ∅⟩) htree hsub h⟩

/-- **Named input: regular reads are relayed** (X4's `relay_before_freeze` for the regular read).
Every resolved supporter of an honest regular read of slot `s` is held, or equivocated, by every
other honest regular read of slot `s`.

Stated for F2's `head_held_before_freeze` (Lemmas/Healing/HeadRelay.lean), with `S = ts(s)`:
a supporter of a regular view of slot `s` is in the reader's pool with stamp `< S + 2Δ` (the early
cut of `AC.regular`), so the reader admitted it before `S + 2Δ`: F2's sender condition. The other
reader's regular read is the tick at `ts(s+1) + 2Δ = S + 6Δ ≥ S + 3Δ`, F2's freeze; its view holds
the whole slot-`s` pool (cut `⊤`), which contains the pool before the call. The remaining F2
premises (honest call, relay deadline by `S + 3Δ`, no restart after `S`) are the discharge's;
it needs the slot to start after the GST `g` and the relay deadline `S + 3Δ` to be within the
service horizon `z`. The second read itself may be after `z`. -/
def RegularRelayed (r : (epbsSystem ep V).Run) (g z : Time) : Prop :=
  ∀ v₁ i₁ q₁ v₂ i₂ q₂ s x₁ x₂, RegularRead r v₁ i₁ q₁ s x₁ → RegularRead r v₂ i₂ q₂ s x₂ →
    g ≤ 4 * r.1.ΔAC * s → 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
    ∀ v ∈ q₁.heads.support, HoldsOrEquivocates q₂.heads v

theorem regularRelayed_iff {g z : Time} : RegularRelayed r g z ↔
    ∀ v₁ i₁ q₁ v₂ i₂ q₂ s x₁ x₂, RegularRead r v₁ i₁ q₁ s x₁ → RegularRead r v₂ i₂ q₂ s x₂ →
      g ≤ 4 * r.1.ΔAC * s → 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
      ∀ v ∈ q₁.heads.support, HoldsOrEquivocates q₂.heads v := Iff.rfl

/-- **An honest read of slot `s` confirming `x`**: a tally recorded at event `i` by a node honest
then, regular or optimistic. -/
structure SlotRead (r : (epbsSystem ep V).Run) (v : V) (i : Nat) (q : Tally (Fintype.card V))
    (s : Nat) (x : Node) : Prop where
  lt : i < r.2.events.length
  honest : r.2.point.HonestAt v (evtTime r i)
  tally : q ∈ Reads.talliesAt r v i
  slot : q.slot = s
  confirms : Compat.Confirms (Family.params (Reads.atCut r v i)) q x

theorem SlotRead.kind {v : V} {i s : Nat} {q : Tally (Fintype.card V)} {x : Node}
    (h : SlotRead r v i q s x) : q.kind = .regular ∨ q.kind = .optimistic :=
  (Compat.confirms_iff.mp h.confirms).imp And.left And.left

theorem SlotRead.regular {v : V} {i s : Nat} {q : Tally (Fintype.card V)} {x : Node}
    (h : SlotRead r v i q s x) (hk : q.kind = .regular) : RegularRead r v i q s x := by
  obtain ⟨hi, hv, hq, rfl, hx⟩ := h
  rcases Compat.confirms_iff.mp hx with ⟨-, hx⟩ | ⟨hk', -⟩
  · exact ⟨hi, hv, hq, hk, rfl, hx⟩
  · rw [hk] at hk'; cases hk'

theorem RegularRead.slotRead {v : V} {i s : Nat} {q : Tally (Fintype.card V)} {x : Node}
    (h : RegularRead r v i q s x) : SlotRead r v i q s x :=
  let ⟨hi, hv, hq, hk, hs, hx⟩ := h
  ⟨hi, hv, hq, hs, Compat.confirms_iff.mpr (.inl ⟨hk, hs ▸ hx⟩)⟩

theorem headSeats_card (hv : (epbsSystem ep V).Valid r) (s : Nat) :
    (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats :=
  ((show r.2.ExecutionValid from hv).selValid (.c1 s)).trans (min_comm _ _)

/-- The resolved supporters of an optimistic read extending its selection. -/
noncomputable def optimisticSupporters (q : Tally (Fintype.card V)) (x : Node) :
    Finset (HeadVote (Fintype.card V)) := by
  classical
  exact q.heads.support.filter fun v => Extends q.frame x v.target ∧
    ∃ B ∈ q.frame.tree, B.root = v.target.root

omit [DecidableEq V] in
theorem mem_optimisticSupporters {q : Tally (Fintype.card V)} {x : Node}
    {b : HeadVote (Fintype.card V)} : b ∈ optimisticSupporters q x ↔
      b ∈ q.heads.support ∧ Extends q.frame x b.target ∧
        ∃ B ∈ q.frame.tree, B.root = b.target.root := by
  classical
  unfold optimisticSupporters
  exact Finset.mem_filter

set_option linter.unusedSectionVars false in
/-- An optimistic writer's supporters: a three-quarter quorum of the committee, of resolved
ballots of the read extending its selection (fix (a′)). -/
theorem optimistic_quorum {L : Family.Local ep (Model.pubOf r.1)}
    {q : Tally (Fintype.card V)} {x : Node} (hk : q.kind = .optimistic)
    (hc : Compat.Confirms (Family.params L) q x) :
    3 * min (Fintype.card V) ep.headSeats ≤
      4 * ((optimisticSupporters q x).image Ballot.signer).card ∧
      ∀ b ∈ optimisticSupporters q x, b ∈ q.heads.support ∧ Extends q.frame x b.target := by
  classical
  rcases Compat.confirms_iff.mp hc with ⟨hk', -⟩ | ⟨-, jn, ve, hsel⟩
  · rw [hk] at hk'; cases hk'
  have hq := Confirmation.actual_quorum_of_optimisticSelect hsel .refl
  refine ⟨?_, fun b hb => ?_⟩
  · have he : Confirmation.actual q.frame ⟨q.heads.support, q.heads.support⟩ x =
        (optimisticSupporters q x).image Ballot.signer := by
      unfold Confirmation.actual optimisticSupporters
      rfl
    exact hq.trans_eq (congrArg (fun S : Finset (Fin (Fintype.card V)) => 4 * S.card) he)
  · obtain ⟨hbs, hx, -⟩ := Finset.mem_filter.mp hb
    exact ⟨hbs, hx⟩

/-- **The timing of a recorded read**: a regular read of slot `s` is at `ts(s+1) + 2Δ`, with its
ballots pooled after the event; an optimistic one is in `[ts(s), ts(s) + 2Δ)`. -/
theorem tallyRead_timing (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat}
    (hi : i < r.2.events.length) {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v i) :
    (q.kind = .regular →
      evtTime r i = 4 * r.1.ΔAC * q.slot + 6 * r.1.ΔAC ∧ ReadPooled r v i q) ∧
    (q.kind = .optimistic →
      4 * r.1.ΔAC * q.slot ≤ evtTime r i ∧ evtTime r i < 4 * r.1.ΔAC * q.slot + 2 * r.1.ΔAC) := by
  have hqt : q.time = evtTime r i := (tally_frame_retained r.2 hv v i hi q hq).1
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨-, -, -, -, A, hReg, -, hPool, -, -⟩ := Family.regular_event hv v hq hk
    obtain ⟨htime, -, -, hSupport, hHeld, -⟩ := AC.regTally_iff.mp hReg
    refine ⟨?_, readPooled_iff.mpr fun a ha => ?_⟩
    · change q.time = 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at htime
      push_cast at htime
      linarith
    · rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨t, ht, hs⟩ := hHeld a ha
        exact ⟨hs, t, hPool _ ht⟩
      · obtain ⟨t, -, ht, hs⟩ := hSupport a ha
        exact ⟨hs, t, hPool _ ht⟩
  · obtain ⟨hslot, hlt, -⟩ := AC.optTally_iff.mp (Family.optimistic_event hv v hq hk)
    have ht0 : 0 ≤ evtTime r i := by
      rw [evtTime_of_getElem (List.getElem?_eq_getElem hi)]
      exact (hv.in_horizon _ (List.getElem_mem hi)).1
    rw [hqt] at hslot hlt
    have hle := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r v i)) ht0
      (q.slot : Int)).mpr (by exact_mod_cast hslot.le)
    exact ⟨hle, hlt⟩

theorem headSeats_nonempty (hv : (epbsSystem ep V).Valid r) (v : V) (s : Nat) :
    (r.2.sel (.c1 s)).Nonempty :=
  Finset.card_pos.mp (by
    rw [headSeats_card hv]; exact lt_min (Fintype.card_pos_iff.mpr ⟨v⟩) ep.headSeats_pos)

/-- **What a read counts**: ballots `T` that confirm. Each is of the slot and of one of its seats,
supports `x` in the read, and was cast by the read if its signer is honest then. -/
private theorem SlotRead.counted (hv : (epbsSystem ep V).Valid r) {v : V} {i s : Nat}
    {q : Tally (Fintype.card V)} {x : Node} (h : SlotRead r v i q s x) :
    ∃ T p, Confirms Ballot.signer (min (Fintype.card V) ep.headSeats) T p ∧
      (∀ P ∈ p, q.kind = .regular ∧ P = ↑q.heads.held) ∧ (p = none → q.kind = .optimistic) ∧
      Ballot.signer '' T ⊆ ↑(r.2.sel (.c1 s)) ∧ ∀ a ∈ T, a ∈ q.heads.support ∧ a.slot = s ∧
        RunExtends r x a.target ∧
        (r.2.point.HonestAt (r.2.key a.signer) (evtTime r i) → ∃ j ≤ i, EmittedAt r a j) := by
  classical
  obtain ⟨hi, hy, hq, rfl, hx⟩ := h
  have seated {a u} (ha : (a, u) ∈ (Reads.atCut r v (i + 1)).node.ac.heads) :=
    (Compat.seated_iff.mp (Compat.seated_atCut hv v (i + 1))).2 _ ha
  have fin {T : Set (HeadVote (Fintype.card V))} (h : ∀ a ∈ T, a ∈ q.heads.support ∧
      Extends q.frame x a.target ∧ a.slot = q.slot ∧
        ∃ u, (a, u) ∈ (Reads.atCut r v (i + 1)).node.ac.heads) :
      Ballot.signer '' T ⊆ ↑(r.2.sel (.c1 q.slot)) ∧ ∀ a ∈ T, a ∈ q.heads.support ∧
        a.slot = q.slot ∧ RunExtends r x a.target ∧
        (r.2.point.HonestAt (r.2.key a.signer) (evtTime r i) → ∃ j ≤ i, EmittedAt r a j) := by
    refine ⟨?_, fun a ha => ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨-, -, hs, u, hu⟩ := h a ha
      exact hs ▸ seated hu
    · obtain ⟨hs, he, has, u, hu⟩ := h a ha
      refine ⟨hs, has, runExtends_of_tally hv hi hy hq he, fun hh => ?_⟩
      obtain ⟨j, hj, hem⟩ := pool_ballot_emitted hv hi hu hh
      exact ⟨j, Nat.lt_succ_iff.mp hj, hem⟩
  rcases Compat.confirms_iff.mp hx with ⟨hk, hc⟩ | ⟨hk, -⟩
  · have hp := ((tallyRead_timing hv hi hq).1 hk).2
    refine ⟨_, _, confirms_of_score (Confirmation.deepest_spec hc).1.2 ?_,
      fun _ e => ⟨hk, (Option.some.inj e).symm⟩, nofun, fin fun a ha =>
        ⟨ha.2.1, ha.2.2.1, readPooled_iff.mp hp a (Finset.mem_union_left _ ha.1)⟩⟩
    rw [← headSeats_card hv q.slot]
    refine Finset.card_le_card fun k hk => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact hp.seated hv a (Finset.mem_union_left _ ha)
  · obtain ⟨hS, hm⟩ := optimistic_quorum hk hx
    obtain ⟨-, -, hpool⟩ := AC.optTally_iff.mp (Family.optimistic_event hv v hq hk)
    refine ⟨↑(optimisticSupporters q x), none, .optimistic ?_, nofun, fun _ => hk,
      fin fun a ha => ?_⟩
    · rwa [← Finset.coe_image, Set.ncard_coe_finset]
    · obtain ⟨u, hu, hs⟩ := hpool a (hm a ha).1
      exact ⟨(hm a ha).1, (hm a ha).2, hs, u, hu⟩

open Classical in
/-- **Two honest reads of one slot confirm comparable nodes**, when a regular one holds the other's
resolved support or an equivocation of its signer. For two optimistic ones, fewer than half of the
seats are faulty at some time `d` no earlier than both. -/
theorem SlotRead.comparable (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {v w : V} {i j s : Nat} {q Q : Tally (Fintype.card V)} {x z : Node}
    (h : SlotRead r v i q s x) (h' : SlotRead r w j Q s z)
    (forth : Q.kind = .regular → ∀ a ∈ q.heads.support, HoldsOrEquivocates Q.heads a)
    (back : q.kind = .regular → ∀ a ∈ Q.heads.support, HoldsOrEquivocates q.heads a)
    (half : q.kind = .optimistic → Q.kind = .optimistic → ∃ d, evtTime r i ≤ d ∧ evtTime r j ≤ d ∧
      2 * ((r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) d).card <
        min (Fintype.card V) ep.headSeats) : NodesComparable r x z := by
  obtain ⟨T, p, hT, hp, ho, hC, h⟩ := h.counted hv
  obtain ⟨T', p', hT', hp', ho', hC', h'⟩ := h'.counted hv
  obtain ⟨a, ha, ha'⟩ := hT.meet hT'
    (fun P hP a ha => (hp' P hP).2 ▸ (forth (hp' P hP).1 a (h a ha).1).held)
    (fun P hP a ha => (hp P hP).2 ▸ (back (hp P hP).1 a (h' a ha).1).held) fun e e' => by
      obtain ⟨d, hi, hj, hd⟩ := half (ho e) (ho' e')
      refine ⟨hC, hC', (Set.ncard_coe_finset _).trans (headSeats_card hv s),
        ↑(Finset.univ.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) d), ?_,
        fun a ha b hb hab hh => ?_⟩
      · rwa [← Finset.coe_inter, Set.ncard_coe_finset, Finset.inter_filter, Finset.inter_univ]
      have hh : r.2.point.HonestAt (r.2.key a.signer) d := by simpa using hh
      obtain ⟨_, _, he⟩ := (h a ha).2.2.2 fun hf => hh (r.2.faultyAt_mono hi hf)
      obtain ⟨_, _, he'⟩ := (h' b hb).2.2.2 fun hf => hh (hab ▸ r.2.faultyAt_mono hj hf)
      exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a b _ _ he he' hab
        ((h a ha).2.1.trans (h' b hb).2.1.symm)
  exact nodesComparable_of_common hv hnc (h a ha).2.2.1 (h' a ha').2.2.1

open Classical in
/-- **An honest read counts a ballot that an honest seat cast**, if fewer than half of the seats are
faulty at an optimistic read, and if the honest participants of a regular one outnumber the faulty
seats. -/
theorem SlotRead.supporter (hv : (epbsSystem ep V).Valid r) {v : V} {i s : Nat}
    {q : Tally (Fintype.card V)} {x : Node} (h : SlotRead r v i q s x)
    (half : q.kind = .optimistic → 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) (evtTime r i)).card < min (Fintype.card V) ep.headSeats)
    (margin : q.kind = .regular →
      let F := Finset.univ.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) (evtTime r i)
      (r.2.sel (.c1 s) ∩ F).card < (q.heads.participants \ F).card) :
    ∃ a, ∃ j ≤ i, EmittedAt r a j ∧ a.slot = s ∧ RunExtends r x a.target := by
  obtain ⟨T, p, hT, hp, ho, hC, h⟩ := h.counted hv
  let F := Finset.univ.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) (evtTime r i)
  obtain ⟨a, ha, hF⟩ := hT.honest (F := ↑F) hC (fun P hP => by
      obtain ⟨hk, rfl⟩ := hp P hP
      rw [← Finset.coe_image, ← Finset.coe_inter, ← Finset.coe_sdiff, Set.ncard_coe_finset,
        Set.ncard_coe_finset]
      exact margin hk) fun e => by
    rw [← Finset.coe_inter, Set.ncard_coe_finset, Finset.inter_filter, Finset.inter_univ]
    exact half (ho e)
  obtain ⟨_, hs, hx, he⟩ := h a ha
  obtain ⟨j, hj, he⟩ := he (by simpa [F] using hF)
  exact ⟨a, j, hj, he, hs, hx⟩

/-- Regular reads of one slot after the GST confirm comparable nodes, from the named relay input, if
the relay deadline is within the service horizon. -/
theorem regularReads_comparable_of_relayed (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hR : RegularRelayed r g z) {v₁ v₂ : V}
    {i₁ i₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)} {s : Nat} {x₁ x₂ : Node}
    (h₁ : RegularRead r v₁ i₁ q₁ s x₁) (h₂ : RegularRead r v₂ i₂ q₂ s x₂)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hsz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z) :
    NodesComparable r x₁ x₂ :=
  h₁.slotRead.comparable hv hnc h₂.slotRead (fun _ => hR _ _ _ _ _ _ _ _ _ h₁ h₂ hg hsz)
    (fun _ => hR _ _ _ _ _ _ _ _ _ h₂ h₁ hg hsz) fun h => by
      rw [(regularRead_iff.mp h₁).2.2.2.1] at h; cases h

end Consensus.EpbsGoldilocks

end
