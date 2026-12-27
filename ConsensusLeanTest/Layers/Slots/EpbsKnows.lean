module
public import ConsensusLeanTest.Layers.Slots.EpbsBlocks
public import ConsensusLeanTest.Layers.Slots.EpbsVoter
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Slots.EpbsGrow
import ConsensusLeanTest.Layers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import Mathlib.Tactic.Ring

public section

/-! # What an ePBS node knows when it looks for a head

`voter` says what a voter goes by: which blocks and payloads it had in time, and which proposals it
got. `mail_voter` and `mail_proposer` say the same of the votes of the payload committee. With the
votes (`vote_votes`) and the locks these are what `EpbsRules.voter_head` asks for. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Chain Epbs Framed TodayEpbs Goldilocks.AC

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- A place as today's node. -/
abbrev nodeOfSpot (X : Spot r) : Node := EpbsRules.node Slots.Name.root X

theorem freeze_eq (s : Nat) : freeze (params r) (s + 1) = time r (4 * s + 3) := by
  unfold freeze time
  change 4 * r.1.ΔAC * (((s + 1 : Nat) : Int) - 1) + 3 * r.1.ΔAC = _
  push_cast; ring

/-- **Different votes of the payload committee stay different**, if no two headers have one digest. -/
theorem reports_injective (hc : Clean r) : (reports r).Injective := by
  classical
  have no : ∀ {x y : Sample}, (∃ A ∈ HonestBlocks r, A.root = x.root ∧ A.acPayload.bid.digest = x.digest) → (⟨x.root⟩ : Name r) ≠ never r (Nat.pair (Nat.pair y.root y.digest) y.yes.toNat) := fun ⟨A, hA, e, _⟩ h' => never_ne hA _ (e.trans (congrArg Slots.Name.root h'))
  rintro ⟨a, d, b⟩ ⟨a', d', b'⟩ e
  unfold reports at e
  split at e <;> rename_i h1 <;> split at e <;> rename_i h2 <;> obtain ⟨e1, e2⟩ := Prod.mk.inj e
  · obtain ⟨A, hA, eA, dA⟩ := h1
    obtain ⟨B, hB, eB, dB⟩ := h2
    have e1 : a = a' := congrArg Slots.Name.root e1
    obtain rfl := (sound hc).coherent.1 hA hB (eA.trans (e1.trans eB.symm))
    exact Sample.mk.injEq .. ▸ ⟨e1, dA.symm.trans dB, e2⟩
  · exact (no (y := ⟨a', d', b'⟩) h1 e1).elim
  · exact (no (y := ⟨a, d, b⟩) h2 e1.symm).elim
  · have := never_inj e1
    obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.1 this
    obtain ⟨h5, h6⟩ := Nat.pair_eq_pair.1 h3
    have h7 : b = b' := by cases b <;> cases b' <;> first | rfl | cases h4
    dsimp only at h5 h6
    rw [h5, h6, h7]

namespace Good
variable {t : Time} {m : Moment r}

/-- **When a place came**, for today's node and the level. -/
theorem stamp_iff (h : Good t m) {cut : ETime} (Y : Spot r) : m.ac.targetStamp (nodeOfSpot Y) < cut ↔ Y ∈ m.hasBy cut := by
  classical
  have hs : (nodeOfSpot Y).status = .full ↔ Y.payload = .paid := EpbsRules.status_full
  unfold State.targetStamp
  dsimp only
  constructor
  · intro h1
    have h2 : State.stamp m.ac.blocks (fun B => B.root = (nodeOfSpot Y).root) < cut := by
      split at h1
      · exact (max_lt_iff.1 h1).1
      · exact h1
    obtain ⟨⟨A, u⟩, hA, e, hu⟩ := AC.stamp_lt_iff.1 h2
    refine ⟨A, u, hA, hu, e, fun hp => ?_⟩
    rw [ite_eq_left (hs.2 hp)] at h1
    obtain ⟨⟨P, w⟩, hP, ⟨B, _, hB, eB, hb⟩, hw⟩ := AC.stamp_lt_iff.1 (max_lt_iff.1 h1).2
    obtain rfl : A = B := h.fine.one (h.fine.blocks _ hA).1 (h.fine.blocks _ hB).1 (e.trans eB.symm)
    exact ⟨P, w, hP, hw, hb⟩
  · rintro ⟨A, u, hA, hu, e, hp⟩
    have h2 : State.stamp m.ac.blocks (fun B => B.root = (nodeOfSpot Y).root) < cut := AC.stamp_lt_iff.2 ⟨(A, u), hA, e, hu⟩
    split
    · rename_i h1
      obtain ⟨P, w, hP, hw, hb⟩ := hp (hs.1 h1)
      exact max_lt h2 (AC.stamp_lt_iff.2 ⟨(P, w), hP, ⟨A, u, hA, e, hb⟩, hw⟩)
    · exact h2

theorem hasBy_sub (h : Good t m) (cut : ETime) : m.hasBy cut ⊆ m.has := by
  rw [← h.hasBy_top]
  rintro X ⟨A, u, hA, -, e, hp⟩
  exact ⟨A, u, hA, of_lt_top u, e, fun hX => let ⟨P, w, hP, _, hb⟩ := hp hX; ⟨P, w, hP, of_lt_top w, hb⟩⟩

/-- No block is of a later slot. -/
theorem now (h : Good t m) {C : Beacon (Fintype.card V)} (hC : C ∈ m.fg.tree) : C.slot ≤ (params r).slot t := by
  obtain ⟨u, hu⟩ := h.fine.noted C hC
  obtain ⟨-, h0, h1, h2⟩ := h.fine.blocks _ hu
  exact h2.trans (ProtocolBlocks.slot_mono (params r) h0 h1)

/-- A place of a block that the node has, above its root, is one of its frame. -/
theorem in_frame [Ordered r] (hc : Clean r) (h : Good t m) {A : Beacon (Fintype.card V)} (hA : A ∈ m.fg.tree) (hr : m.root.block ≤ (⟨A.root⟩ : Name r)) : A ∈ m.fg.toFrame.tree :=
  ⟨hA, (h.isStore.le_iff (sound hc) (Goldilocks.Store.cache_invariants _ _ _ _ h.fine.reach).1 hA).1 hr⟩

/-- **The payload votes of slot `s`** that a node goes by. -/
theorem sameMail (hc : Clean r) (h : Good t m) {s : Nat} (hb : ∀ x ∈ m.ac.ptc, x.2 < time r (4 * s + 6)) {cut : PayloadVotes V (Name r)} {T : Time}
    (hcut : cut = {x | ∃ y u, (y, u) ∈ m.ac.ptc ∧ u < T ∧ y.slot = s ∧ x = (r.2.key y.signer, reports r y.target)}) :
    EpbsRules.SameMail Slots.Name.root r.2.key.symm m.fg.toFrame m.ac.ptc s T cut (m.payloads s) (reports r) := by
  classical
  have who : ∀ {y : PtcVote (Fintype.card V)} {x : V}, r.2.key y.signer = x ↔ y.signer = r.2.key.symm x := fun {y x} => ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
  refine ⟨reports_injective hc, fun c C hC eC => ?_, fun x y => ?_, fun x y => ?_⟩
  · have : ∃ A ∈ HonestBlocks r, A.root = C.root ∧ A.acPayload.bid.digest = C.acPayload.bid.digest := ⟨C, h.honest hC.1, rfl, rfl⟩
    exact (ite_eq_left this).trans (congrArg (·, true) (Slots.Name.ext eC))
  · constructor
    · rintro ⟨z, u, hz, -, hs, e⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact ⟨(z, u), hz, hs, who.1 e1.symm, e2.symm⟩
    · rintro ⟨⟨z, u⟩, hz, hs, e1, e2⟩
      exact ⟨z, u, hz, hb _ hz, hs, by rw [who.2 e1, ← e2]⟩
  · rw [hcut]
    constructor
    · rintro ⟨z, u, hz, hu, hs, e⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact ⟨(z, u), hz, hs, who.1 e1.symm, e2.symm, hu⟩
    · rintro ⟨⟨z, u⟩, hz, hs, e1, e2, hu⟩
      exact ⟨z, u, hz, hu, hs, by rw [who.2 e1, ← e2]⟩
end Good

/-- **The payload votes that a node had at an earlier tick**, if it did not restart since. -/
theorem payloads_atTick (hv : (epbsSystem ep V).Valid r) {v : V} {T s : Nat} (hT : T ≤ 4 * s + 6) {m : Moment r}
    (hp : Pools (n := Fintype.card V) (time r T ≤ ·) (Reads.atCut r v (cut r T)).node.ac m.ac) :
    (atTick r v T).payloads s = {x | ∃ y u, (y, u) ∈ m.ac.ptc ∧ u < time r T ∧ y.slot = s ∧ x = (r.2.key y.signer, reports r y.target)} := by
  have h1 := (had_votes hv v hp).2
  ext x
  constructor
  · rintro ⟨y, u, hy, -, hs, e⟩
    have h := (h1 (y, u)).1 hy
    exact ⟨y, u, h.1, h.2, hs, e⟩
  · rintro ⟨y, u, hy, hu, hs, e⟩
    exact ⟨y, u, (h1 (y, u)).2 ⟨hy, hu⟩, hu.trans_le (time_mono hT), hs, e⟩

/-- **A node has a block no earlier than what it builds on**, at each moment. -/
theorem grow (hv : (epbsSystem ep V).Valid r) (v : V) (T : Nat) : let m := EpbsRun.at r v T
    ∀ C ∈ m.fg.toFrame.tree, ∀ E ∈ m.fg.toFrame.tree, ∀ st, ChildBinds C E st → m.ac.targetStamp ⟨C.root, st⟩ ≤ m.ac.targetStamp ⟨E.root, .pending⟩ := by
  intro m
  rcases at_cases (r := r) v T with ⟨-, he⟩ | ⟨-, e⟩
  · obtain ⟨k, j, e, ℓ, E⟩ := early_of hv he
    obtain ⟨ev, hev, -⟩ := call_event hv E.entry
    have hg := EpbsNode.grows_call hv v (List.getElem?_eq_some_iff.1 hev).1 e (List.mem_of_getElem? E.entry) ℓ E.call
    obtain ⟨g, M, rfl, e2, -⟩ := call_entry hv E.entry E.call
    have hl := Goldilocks.Cut.ac.inj E.call
    have hf : ℓ.frame = m.fg.toFrame := by
      change _ = (EpbsRun.at r v T).fg.toFrame
      rw [E.is]
      change _ = (before r v k j).fg.toFrame
      rw [← e2]
      exact (congrArg Goldilocks.ACLabel.frame hl).symm
    have o := step_votes (sp := paramsOf r v) (r.2.ownKey v) (A := M.ac) (Goldilocks.Node.frame M) (evtTime r k) ℓ.call E.move
    have hm : m.ac = taking (sp := paramsOf r v) M.ac (evtTime r k) ℓ.call := congrArg Moment.ac E.is
    have := hg.congr (A' := m.ac) (by rw [hm]; exact o.blocks.symm) (by rw [hm]; exact o.envelopes.symm)
    rw [hf] at this
    exact this
  · have hg := EpbsNode.grows_atCut hv v (cut r T)
    have : EpbsNode.Grows m.fg.tree m.ac := by
      change EpbsNode.Grows (EpbsRun.at r v T).fg.tree (EpbsRun.at r v T).ac
      rw [e]; exact hg
    exact this.mono fun _ h => h.1

/-! ## What a voter knows -/

section Voter
variable [Ordered r] (c W η : Time)

/-- **A block of the slot before is on this payload**, for the one proposal `C'` of slot `s + 1`: its parent is the block, and it has the payload. -/
theorem on_iff (hc : Clean r) (ho : (honest r).Nonempty) {t : Time} {m : Moment r} (h : Good t m) {s : Nat} {C C' : Beacon (Fintype.card V)} (hC : C ∈ m.fg.toFrame.tree) (hC' : C' ∈ m.fg.toFrame.tree) (hs : C.slot = s) (hs' : C'.slot = s + 1) :
    (⟨⟨C.root⟩, .paid⟩ : Spot r) ≤ ⟨⟨C'.root⟩, .open⟩ ↔ ChildBinds C C' .full := by
  have S := h.sees hc
  have eC := slot_eq hc (h.is hC.1)
  have eC' := slot_eq hc (h.is hC'.1)
  constructor
  · rintro (⟨-, h1 | h1⟩ | ⟨hlt, h1 | ⟨d, h1, h2, h3⟩⟩)
    · cases h1
    · cases h1
    · cases h1
    · obtain rfl : d = ⟨C'.root⟩ := by
        rcases h2.eq_or_lt with h2 | h2
        · exact h2
        · have a1 : slot d < slot (⟨C'.root⟩ : Name r) := slot_mono hc ho h2
          have a2 : slot (⟨C.root⟩ : Name r) < slot d := slot_mono hc ho h1.1
          omega
      have hpar := (S.next _ _ C hC C' hC' rfl rfl).1 h1
      refine ⟨hpar, by omega, ?_⟩
      rcases S.pays (⟨C'.root⟩ : Name r) C hC C' hC' rfl hpar with ⟨h4, -⟩ | ⟨-, h4⟩
      · exact h4
      · exact (h4 (h3.2 rfl)).elim
  · rintro ⟨hpar, -, hp⟩
    have h1 := (S.next (⟨C.root⟩ : Name r) ⟨C'.root⟩ C hC C' hC' rfl rfl).2 hpar
    refine .inr ⟨h1.1, .inr ⟨_, h1, le_rfl, ⟨fun _ => rfl, fun _ => ?_⟩⟩⟩
    rcases S.pays (⟨C'.root⟩ : Name r) C hC C' hC' rfl hpar with ⟨-, h4⟩ | ⟨h4, -⟩
    · exact h4
    · have hp : C'.acPayload.parentPayload = some C.acPayload.bid.digest := hp
      rw [h4] at hp; cases hp

/-- **What a voter knows** of blocks, payloads and proposals. -/
theorem voter (hc : Clean r) (ho : (honest r).Nonempty) {v : V} {s : Nat} (hv : v ∈ (run r c W η).up s 5) :
    let m := EpbsRun.at r v (4 * s + 5)
    EpbsRules.Voter Slots.Name.root slot m.ac m.fg.toFrame (sp := params r) (run r c W η) (mail r) v s (domain (run r c W η) v s) ((run r c W η).received (s + 1) v) := by
  intro m
  obtain ⟨t, h, hslot, hle, q1, q2⟩ : ∃ t, Good t m ∧ _ := vote_moment hc c W η hv
  have hx := hc.exec
  have S := h.sees hc
  have hy : r.2.point.HonestAt v (time r (4 * s + 3)) := ((up_mono c W η hx s (by omega : 3 ≤ 5) hv).resolve_right fun h => absurd h.1 (by omega)).1.1
  have had : (run r c W η).has v (4 * s + 3) = m.hasBy (ETime.of (freeze (params r) (s + 1))) := by
    change (EpbsRun.at r v (4 * s + 3)).has = _
    rw [at_eq (by omega), has_atTick hx (by omega) hy q1, freeze_eq]
  have offers : ∀ Q, Q ∈ (run r c W η).received (s + 1) v ↔ ∃ C ∈ m.fg.toFrame.tree, C.slot = s + 1 ∧ Q = proposal ⟨C.root⟩ := fun Q => and_iff_left (Nat.succ_pos s)
  have block : ∀ C ∈ m.fg.toFrame.tree, (proposal (⟨C.root⟩ : Name r)).block = ⟨⟨C.root⟩, .open⟩ := fun C hC => by rw [proposal_eq hc (h.honest hC.1)]
  have opens : ∀ Y : Spot r, EpbsRules.In Slots.Name.root m.fg.toFrame Y → (∃ Q ∈ (run r c W η).received (s + 1) v, Y ≤ Q.block) → Y ∈ m.has := by
    rintro Y - ⟨Q, hQ, hYQ⟩
    exact has_below hc h (onParent c W η hc ho (s + 1) v Q hQ).2 hYQ
  refine ⟨fun Y hY => ?_, fun Q hQ _ => ?_, fun d C hC eC hs => ?_, fun d C hC eC hs => ?_, fun d C hC eC hs => ?_⟩
  · -- the vote domain
    have core : ∀ X : Spot r, X.payload ≠ .missed → EpbsRules.In Slots.Name.root m.fg.toFrame X → (X ∈ (run r c W η).domain v s ↔ EpbsRules.InTime (params r) m.ac m.fg.toFrame (s + 1) (nodeOfSpot X)) := by
      intro X hX hin
      have hx' : (if (nodeOfSpot X).status = .full then nodeOfSpot X else ⟨(nodeOfSpot X).root, .pending⟩) = nodeOfSpot X := by
        obtain ⟨a, q⟩ := X
        cases q
        · rfl
        · rfl
        · exact absurd rfl hX
      unfold EpbsRules.InTime
      rw [hx']
      refine Iff.trans ?_ (or_congr_left ((h.stamp_iff X).trans (by rw [← had]))).symm
      constructor
      · rintro ⟨-, h1 | ⟨Q, hQ, h1⟩⟩
        · exact .inl h1
        · obtain ⟨C, hC, hs, rfl⟩ := (offers Q).1 hQ
          rw [block C hC] at h1
          have hin' : EpbsRules.In Slots.Name.root m.fg.toFrame (⟨⟨C.root⟩, .open⟩ : Spot r) := ⟨C, hC, rfl⟩
          exact .inr ⟨C, hC, hs, (S.extends_iff hin hin').2 h1⟩
      · rintro (h1 | ⟨C, hC, hs, h1⟩)
        · refine ⟨?_, .inl h1⟩
          rw [had] at h1
          exact h.hasBy_sub _ h1
        · have h1 := (S.extends_iff hin (Y := (⟨⟨C.root⟩, .open⟩ : Spot r)) ⟨C, hC, rfl⟩).1 h1
          have h2 : ∃ Q ∈ (run r c W η).received (s + 1) v, X ≤ Q.block := ⟨_, (offers _).2 ⟨C, hC, hs, rfl⟩, by rw [block C hC]; exact h1⟩
          exact ⟨opens X hin h2, .inr h2⟩
    by_cases hm : Y.payload = .missed
    · -- the place without the payload is there with the block
      have hO : (⟨Y.block, .open⟩ : Spot r) ∈ (run r c W η).domain v s ↔ EpbsRules.InTime (params r) m.ac m.fg.toFrame (s + 1) (nodeOfSpot Y) := by
        refine (core ⟨Y.block, .open⟩ nofun hY).trans ?_
        obtain ⟨a, q⟩ := Y
        obtain rfl : q = .missed := hm
        exact Iff.rfl
      refine Iff.trans ⟨?_, fun h1 => .inr ⟨hm, h1⟩⟩ hO
      rintro (⟨h1, h2⟩ | h1)
      · have down : ∀ {T}, Y ∈ (run r c W η).has v T → (⟨Y.block, .open⟩ : Spot r) ∈ (run r c W η).has v T := fun ⟨A, hA, e, _⟩ => ⟨A, hA, e, nofun⟩
        exact ⟨down h1, h2.imp down fun ⟨Q, hQ, h3⟩ => ⟨Q, hQ, (open_le.2 le_rfl).trans h3⟩⟩
      · exact h1.2
    · refine Iff.trans ⟨fun h1 => h1.resolve_right fun h2 => hm h2.1, .inl⟩ (core Y hm hY)
  · obtain ⟨C, hC, hs, rfl⟩ := (offers Q).1 hQ
    have h1 := (onParent c W η hc ho (s + 1) v _ hQ).1
    have h2 := block C hC
    exact ⟨by rw [h2], by rw [h2]; exact (slot_eq hc (h.is hC.1)).trans hs, h1⟩
  · obtain rfl : (⟨C.root⟩ : Name r) = d := Slots.Name.ext eC
    exact ⟨_, (offers _).2 ⟨C, hC, hs, rfl⟩, block C hC⟩
  · obtain rfl : (⟨C.root⟩ : Name r) = d := Slots.Name.ext eC
    have recv : (run r c W η).received (s + 1) v = m.offers (s + 1) := Set.ext offers
    have hl : (mail r).lone v (4 * s + 5) = m.lone (s + 1) := congrArg m.lone (by omega : (4 * s + 5) / 4 = s + 1)
    unfold bound
    rw [hl, recv]
    constructor
    · rintro ⟨h1, Q, h2, h3⟩
      obtain ⟨C', hC', hs', rfl⟩ : Q ∈ m.offers (s + 1) := h2 ▸ rfl
      rw [block C' hC'] at h3
      exact ⟨C', h.unique_iff.2 ⟨hC', hs', h2, h1⟩, (on_iff hc ho h hC hC' hs hs').1 h3⟩
    · rintro ⟨C', h1, h2⟩
      obtain ⟨hC', hs', h3, h4⟩ := h.unique_iff.1 h1
      exact ⟨h4, _, h3, by rw [block C' hC']; exact (on_iff hc ho h hC hC' hs hs').2 h2⟩
  · obtain rfl : (⟨C.root⟩ : Name r) = d := Slots.Name.ext eC
    rw [had]
    constructor
    · rintro ⟨A, u, hA, hu, e, hp⟩
      obtain rfl : A = C := h.fine.one (h.fine.blocks _ hA).1 hC.1 e
      obtain ⟨P, w, hP, hw, hb⟩ := hp rfl
      obtain ⟨-, -, o, ho, hO⟩ := h.fine.envelopes _ hP
      have hw := of_lt_of.1 hw
      exact ⟨⟨_, hA, rfl, of_lt_of.1 hu⟩, _, hP, hb, hw, _, hO, by obtain ⟨-, a, b, c⟩ := hb; simp only [payloadId, a, b, ← c, id_eq], ho.trans_lt hw⟩
    · rintro ⟨⟨⟨A, u⟩, hA, rfl, hu⟩, ⟨P, w⟩, hP, hb, hw, -⟩
      exact ⟨A, u, hA, of_lt_of.2 hu, rfl, fun _ => ⟨P, w, hP, of_lt_of.2 hw, hb⟩⟩

/-- **The votes of the payload committee** that a voter uses. -/
theorem mail_voter (hc : Clean r) {v : V} {s : Nat} (hv : v ∈ (run r c W η).up s 5) :
    let m := EpbsRun.at r v (4 * s + 5)
    EpbsRules.SameMail Slots.Name.root r.2.key.symm m.fg.toFrame m.ac.ptc s (freeze (params r) (s + 1)) ((mail r).votes v s 3) ((mail r).votes v s 5) (reports r) := by
  intro m
  obtain ⟨t, h, hslot, hle, q1, q2⟩ := vote_moment hc c W η hv
  refine h.sameMail hc (fun x hx => (h.fine.ptc x hx).1.trans_lt (hle.trans_lt (mul_lt_mul_of_pos_right (by push_cast; linarith) r.1.ΔAC_pos))) ?_
  change (EpbsRun.at r v (4 * s + 3)).payloads s = _
  rw [at_eq (by omega), payloads_atTick hc.exec (by omega) q2, freeze_eq]
end Voter

end Consensus.Layers.Slots.EpbsRun
end
