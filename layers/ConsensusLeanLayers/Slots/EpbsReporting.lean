module
public import ConsensusLeanLayers.Slots.EpbsVoting
import ConsensusLeanLayers.Check.EpbsWalk
import ConsensusLeanLayers.Slots.EpbsCheck
import ConsensusLeanLayers.Slots.EpbsHeads
import ConsensusLeanLayers.Slots.EpbsProposals
import ConsensusLeanLayers.Slots.EpbsResults
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import Mathlib.Tactic.Ring

public section

/-! # What a member of an ePBS payload committee reports

A member votes in its tick 2 delays into the slot, right after it has counted the slot before.
`member_reports` says that it reports the block of its one head, and whether it has the payload.
Like `voter_votes` it holds for any locks from which today's walk and that of the level start at the
same place. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs Goldilocks.AC

/-! ## The call -/

section Call
variable {sp : Goldilocks.AC.ACParams} {k : Fin sp.n} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- **Only a tick votes in the payload committee**, 2 delays into the slot. The node has counted the slot before then. -/
theorem step_ptc (c : (epbsAC sp).Call) {x} (hx : x ∈ ((epbsAC sp).step k A Φ t c).2) {y : PtcVote sp.n} (hy : x.msg = .ptc y) (hs : sp.slot t ≠ 0) : c = .tick ∧
    let U := AC.regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)
    y = payloadBallot k (sp.slot t) (AC.walk sp U (eraseFrame Φ) t false true).2.2.head U.holds U.sampled id := by
  classical
  have try' : ∀ (A : State sp.n) (Φ : Frame sp.n), ∀ x ∈ (AC.tryHead sp A Φ t k).2, x.msg ≠ .ptc y := by
    intro A Φ x hx e
    rcases (tryHead_casts (k := k) (t := t) A Φ).casts x hx with ⟨v, e', -⟩ | ⟨v, e', hv⟩
    · rw [e] at e'; cases e'
    · rcases EpbsRules.tries (A := A) (Φ := Φ) (t := t) k with h | ⟨-, U, -, ⟨-, h⟩ | ⟨-, z, d, h⟩⟩ <;> rw [h] at hx
      · cases hx
      · cases hx
      · rw [List.mem_singleton.1 hx] at e; cases e
  cases c with
  | message m => exact (try' _ _ x hx hy).elim
  | block B => exact (try' _ _ x hx hy).elim
  | proposal | toFG | restart => cases hx
  | tick =>
    refine ⟨rfl, ?_⟩
    have key : ∀ x ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t k).2, x.msg = .ptc y →
        let U := AC.regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)
        y = payloadBallot k (sp.slot t) (AC.walk sp U (eraseFrame Φ) t false true).2.2.head U.holds U.sampled id := by
      intro x hx hy
      unfold AC.tick at hx
      dsimp only at hx
      rw [ite_eq_right hs] at hx
      split_ifs at hx
      · exact (try' _ _ x hx hy).elim
      · obtain rfl := List.mem_singleton.1 hx
        injection hy with hy
        exact hy.symm
      · cases hx
      · cases hx
      · cases hx
    exact key x hx hy
end Call

section
variable {ep : EpbsParams} {p : Model.Public} {hn : 0 < p.n} {k : Fin p.n} {t : Time} {N N' : NodeSt ep p hn} {ℓ : List (LogEntry (clock ep p hn))} {may : (epbsAC (clock ep p hn)).Call → Prop}

/-- The calls of a path are those that it may have, and blocks. -/
private theorem Path.allows (s : Path may k t N ℓ N') {e : LogEntry (clock ep p hn)} {a} (he : e ∈ ℓ) (hc : e.cut = .ac a) : may a.call ∨ ∃ B, a.call = .block B := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he
  obtain ⟨ℓ₁, N₁, m, N₂, ℓ₂, i, -, mv, -, rfl, rfl, hi⟩ := s.split hj
  have hm := List.mem_of_getElem? hi
  cases mv with
  | quiet A hA => cases hm
  | record | attestation | refused => rw [List.mem_singleton.1 hm] at hc; cases hc
  | block g B fg hB hs hf =>
    rcases (by simpa using hm : e = _ ∨ e = _) with rfl | rfl
    · cases hc
    · cases hc; exact .inr ⟨B, rfl⟩
  | call g c hb h => rw [List.mem_singleton.1 hm] at hc; cases hc; exact .inl h
end

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- **What a member votes for**, read off its state before its tick: `U` is the state after its count of the slot before. -/
theorem report_at (hc : Faithful r) {v : V} {s k : Nat} {y : PtcVote (Fintype.card V)} (hcast : CastIn (sp := paramsOf r v) (eventLog r v k) (.ptc y)) (hs : y.slot = s + 1) :
    let m := atTick r v (4 * s + 6)
    let Φ := m.fg.toFrame
    let t := time r (4 * s + 6)
    r.2.events[k]? = some (.tick v t) ∧ AC.joined (params r) m.ac t ∧ ∃ i, let U := AC.regular (params r) { m.ac with input := i } Φ t s
      y = payloadBallot (r.2.ownKey v) (s + 1) (AC.walk (params r) U Φ t false true).2.2.head U.holds U.sampled id := by
  intro m Φ t
  have hx := hc.exec
  obtain ⟨-, m2, -, m4, m5⟩ := (event_casts hx v k).own _ hcast
  obtain ⟨hk, hsend, hh⟩ := cast_event hx hcast
  have hslot : (paramsOf r v).slot (evtTime r k) = s + 1 := m2.symm.trans hs
  have he : evtTime r k = t := by
    rw [hs] at m4
    refine m4.trans ?_
    change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC = ((4 * s + 6 : Nat) : Int) * r.1.ΔAC
    push_cast; ring
  obtain ⟨e, hel, a, ha, z, hz, hzm⟩ := id hcast
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hel
  obtain ⟨g, M, rfl, hM, -⟩ := call_entry hx hj ha
  have ha' := Goldilocks.Cut.ac.inj ha
  have hz : z ∈ ((epbsAC (paramsOf r v)).step (r.2.ownKey v) M.ac (Goldilocks.Node.frame M) (evtTime r k) a.call).2 := by
    have h : _ = a.emits := congrArg Goldilocks.ACLabel.emits ha'
    rw [← h] at hz; exact hz
  obtain ⟨hcall, hy⟩ := step_ptc a.call hz hzm (by rw [hslot]; omega)
  -- a call of the tick is the first one of the event of the tick
  rcases hsend with hev | ⟨o, hev⟩
  swap
  · rcases Path.allows (event_path hx v hev rfl) hel ha with h | ⟨B, h⟩
    · exact (h.2 hcall).elim
    · rw [hcall] at h; cases h
  obtain ⟨inp, ℓ₀, e0, p⟩ := event_path hx v hev rfl
  rw [e0] at hj hel
  rcases j with _ | j
  swap
  · rcases Path.allows p (List.mem_of_getElem? (show ℓ₀[j]? = some _ from hj)) ha with h | ⟨B, h⟩
    · exact (h.2 hcall).elim
    · rw [hcall] at h; cases h
  have e1 := (Option.some.inj hj).symm
  have hMac : M.ac = (withInput (Reads.atCut r v k).node inp : NodeSt ep (Model.pubOf r.1) (card_pos v)).ac := congrArg LogEntry.acPre e1
  have hframe : Goldilocks.Node.frame M = Goldilocks.Node.frame (withInput (Reads.atCut r v k).node inp : NodeSt ep (Model.pubOf r.1) (card_pos v)) := congrArg Goldilocks.ACLabel.frame (Goldilocks.Cut.ac.inj (congrArg LogEntry.cut e1))
  rw [he] at hev hy hh m5
  have hcut : Reads.atCut r v k = Reads.atCut r v (cut r (4 * s + 6)) := atTick_eq hx hev
  have hg : Good t m := good_atTick hx hh
  have hf : eraseFrame (Goldilocks.Node.frame M) = Φ := by
    have : Goldilocks.Node.frame M = Φ := by rw [hframe, hcut]; rfl
    rw [this]; exact hg.fine.frame
  have hE : eraseState M.ac = { m.ac with input := inp } := by
    have : M.ac = { m.ac with input := inp } := by rw [hMac, hcut]; rfl
    rw [this]; exact eraseState_eq hg.fine.plainState
  have hslot' : (paramsOf r v).slot t = s + 1 := he ▸ hslot
  dsimp only at hy
  rw [hf, hE, hslot', Nat.add_sub_cancel] at hy
  exact ⟨hev, by rw [hcut] at m5; exact m5, inp, hy⟩

/-! ## The member -/

/-- **The payload that the one block of the slot is on**, for a member. -/
theorem bound_iff [Ordered r] (hc : Faithful r) (ho : (honest r).Nonempty) (c W η : Time) {v : V} {s : Nat} {t : Time} (h : Good t (atTick r v (4 * s + 6))) (d : Name r) {C : Beacon (Fintype.card V)} (hC : C ∈ (atTick r v (4 * s + 6)).fg.toFrame.tree) (eC : C.root = d.root) (hs : C.slot + 1 = s + 1) :
    boundAt slot (run r c W η) (mail r) v (s + 1) (4 * (s + 1) + 2) d ↔ AC.fullBound (params r) (atTick r v (4 * s + 6)).ac (atTick r v (4 * s + 6)).fg.toFrame (s + 1) C := by
  set m := atTick r v (4 * s + 6)
  obtain rfl : (⟨C.root⟩ : Name r) = d := Slots.Name.ext eC
  have hat : EpbsRun.at r v (4 * (s + 1) + 2) = m := at_eq (by omega)
  have hl : (mail r).lone v (4 * (s + 1) + 2) = m.lone (s + 1) := by
    change (EpbsRun.at r v (4 * (s + 1) + 2)).lone ((4 * (s + 1) + 2) / 4) = _
    rw [hat, show (4 * (s + 1) + 2) / 4 = s + 1 by omega]
  have hhas : (run r c W η).has v (4 * (s + 1) + 2) = m.has := congrArg Moment.has hat
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _ h.fine.reach).1
  have hroot : m.root.block ≤ (⟨C.root⟩ : Name r) := (h.isStore.le_iff (sound hc) hF hC.1).2 hC.2
  have noted : ∀ {D : Beacon (Fintype.card V)}, D ∈ m.fg.tree → D.slot = s + 1 → (s + 1, D.root) ∈ m.ac.proposalReceipts := fun {D} hD hs => by
    have := h.fine.receipt D hD fun e => by rw [h.isStore.eq_genesis hD e] at hs; cases hs
    rwa [hs] at this
  unfold boundAt
  rw [hl, hhas]
  constructor
  · rintro ⟨h1, c', h2, h3⟩
    obtain ⟨hs', D, hD, eD, -⟩ : slot c' = s + 1 ∧ (⟨c', .open⟩ : Spot r) ∈ m.has := by
      have : c' ∈ {d | slot d = s + 1 ∧ (⟨d, .open⟩ : Spot r) ∈ m.has} := by rw [h2]; rfl
      exact this
    obtain rfl : (⟨D.root⟩ : Name r) = c' := Slots.Name.ext eD
    rw [slot_eq hc (h.is hD)] at hs'
    have hDΦ := h.in_frame hc hD (hroot.trans (TodayEpbs.block_le h3))
    exact ⟨D, ⟨hDΦ, hs', fun a ha => h1 a D.root ha (noted hD hs')⟩, (on_iff hc ho h hC hDΦ (by omega) hs').1 h3⟩
  · rintro ⟨D, ⟨hD, hs', h1⟩, h2⟩
    refine ⟨fun a b ha hb => (h1 a ha).trans (h1 b hb).symm, ⟨D.root⟩, Set.eq_singleton_iff_unique_mem.2 ⟨⟨(slot_eq hc (h.is hD.1)).trans hs', D, hD.1, rfl, nofun⟩, ?_⟩, (on_iff hc ho h hC hD (by omega) hs').2 h2⟩
    rintro a ⟨ha, E, hE, eE, -⟩
    obtain rfl : (⟨E.root⟩ : Name r) = a := Slots.Name.ext eE
    rw [slot_eq hc (h.is hE)] at ha
    exact Slots.Name.ext (h1 _ (noted hE ha))

/-- **Who votes on a payload reports its head.** `locks` are the locks that bind members. -/
theorem caster_reports [Ordered r] (c W η : Time) (hc : Faithful r) (ho : (honest r).Nonempty) {v : V} {s k : Nat} {y : PtcVote (Fintype.card V)} (hcast : CastIn (sp := paramsOf r v) (eventLog r v k) (.ptc y)) (hs : y.slot = s + 1) (locks : V → Nat → Look V (Spot r) → Set (Spot r))
    (start : let m := atTick r v (4 * s + 6)
      let Φ := m.fg.toFrame
      let t := time r (4 * s + 6)
      ∀ i, let U := AC.regular (params r) { m.ac with input := i } Φ t s
        ∃ X, IsGreatest (insert (limitsAt r v (4 * (s + 1) + 2)).root (locks v (s + 1) ((run r c W η).look v (s + 1) 2 (4 * (s + 1) + 2)))) X ∧
          nodeOfSpot X = AC.anchor (params r) (AC.unlock (params r) U Φ t (U.headView Φ (s + 1) ⊤) (s + 1)) Φ t) :
    ∃ H, Finds slot Slots.Name.root (limitsAt r) (run r c W η) (mail r) locks v (s + 1) H ∧ (reports r y.target).1 = H.block ∧
      ((reports r y.target).2 = true ↔ ⟨H.block, .paid⟩ ∈ (run r c W η).has v (4 * (s + 1) + 2)) := by
  classical
  have hx := hc.exec
  obtain ⟨hup, -⟩ := caster_up c W η hc hcast hs
  obtain ⟨⟨hh, haw⟩, hhor⟩ : v ∈ (epbsToday r c W η).up s 6 ∧ time r (4 * s + 6) ≤ r.2.horizon := hup.resolve_right fun h => absurd h.1 (by omega)
  have haw : ∀ u, time r (4 * s) ≤ u → u ≤ time r (4 * s + 6) → r.1.awake v u = true := haw
  obtain ⟨-, -, i, hy⟩ := report_at hc hcast hs
  obtain ⟨X, hX, hstart⟩ := start i
  set m := atTick r v (4 * s + 6) with hm
  set Φ := m.fg.toFrame with hΦ
  set t := time r (4 * s + 6) with ht
  have h : Good t m := good_atTick hx hh
  have S := h.sees hc
  have hat : EpbsRun.at r v (4 * (s + 1) + 2) = m := at_eq (by omega)
  have hslot : (params r).slot t = s + 1 := (slot_count (r := r) s).1
  have hltk : t < time r (4 * (s + 1) + 6) := mul_lt_mul_of_pos_right (by push_cast; linarith) r.1.ΔAC_pos
  obtain ⟨sv, lc, lk, q, hU⟩ : ∃ sv lc lk q, AC.regular (params r) { m.ac with input := i } Φ t s = { m.ac with input := i, saved := sv, latestConfirmed := lc, locks := lk, tallies := q } :=
    AC.regular_ind (params r) (Q := fun U => ∃ sv lc lk q, U = { m.ac with input := i, saved := sv, latestConfirmed := lc, locks := lk, tallies := q }) fun sv lc lk q _ _ => ⟨sv, lc, lk, _, rfl⟩
  dsimp only at hstart hy
  rw [hU] at hstart hy
  have hlook : (run r c W η).look v (s + 1) 2 (4 * (s + 1) + 2) = ⟨m.headsBy (s + 1) ⊤, {x ∈ m.headsBy (s + 1) ⊤ | x.2 ∈ m.hasBy ⊤ ∧ m.root ≤ x.2}, 4 * (s + 1) + 2⟩ := by
    change (⟨(EpbsRun.at r v (4 * (s + 1) + 2)).heads (s + 1), {x ∈ (EpbsRun.at r v (4 * (s + 1) + 2)).heads (s + 1) | x.2 ∈ (EpbsRun.at r v (4 * (s + 1) + 2)).has ∧ (EpbsRun.at r v (4 * (s + 1) + 2)).root ≤ x.2}, _⟩ : Look V (Spot r)) = _
    rw [hat, h.heads_eq hltk, h.hasBy_top]
  have hlim : limitsAt r v (4 * (s + 1) + 2) = m.known.limits (record r) := by change (EpbsRun.at r v (4 * (s + 1) + 2)).known.limits (record r) = _; rw [hat]
  -- what both know
  have M : EpbsRules.Moment (params r) Slots.Name.root slot r.2.key.symm { m.ac with input := i, saved := sv, latestConfirmed := lc, locks := lk, tallies := q } Φ t (limitsAt r v (4 * (s + 1) + 2)) ((run r c W η).look v (s + 1) 2 (4 * (s + 1) + 2))
      (m.ac.headView Φ (s + 1) ⊤) (target r (s + 1)) (s + 1) (s + 1) (locks v (s + 1) ((run r c W η).look v (s + 1) 2 (4 * (s + 1) + 2))) X := by
    refine ⟨hlim ▸ S, hslot, fun C hC => (h.now hC.1).trans hslot.le, ?_, ?_, ?_, hX, hstart⟩
    · have := grow hx v (4 * s + 6)
      dsimp only at this
      rw [show EpbsRun.at r v (4 * s + 6) = m from hat] at this
      exact this
    · rw [hlook]; exact h.sameVotes hc (s + 1) ⊤ _
    · exact EpbsRules.fit_view (sp := params r) (Φ := Φ) m.ac (s + 1) ⊤ S.ok.coherent.1
  have hmail : EpbsRules.SameMail Slots.Name.root r.2.key.symm Φ m.ac.ptc s (freeze (params r) (s + 1)) ((mail r).votes v s 3) ((mail r).votes v s 6) (reports r) := by
    have e6 : (mail r).votes v s 6 = m.payloads s := congrArg (fun m : Moment r => m.payloads s) hat
    rw [e6]
    refine h.sameMail hc (heard_before hx v (4 * s + 6)).2 ?_
    change (EpbsRun.at r v (4 * s + 3)).payloads s = _
    have hp := (since_cut hx v (cut_le (time_mono (r := r) (by omega : 4 * s + 3 ≤ 4 * s + 6)))).2 t (fun u a b => haw u ((time_mono (by omega)).trans a) b) fun k hk hkl => by
      have he := List.getElem?_eq_getElem hkl
      rw [evtTime_of_getElem he]
      exact ((lt_cut hx he).1 hk).elim le_of_lt fun h => h.1.le
    rw [at_eq (by omega), payloads_atTick hx (by omega) (m := m) hp, freeze_eq]
  obtain ⟨H, h1, h2⟩ := EpbsRules.member_head (run r c W η) (mail r) locks (limitsAt r) M rfl (fun d C hC eC hs => bound_iff hc ho c W η h d hC eC hs) hmail
  have hF := (h2 H).2 rfl
  refine ⟨H, hF, ?_⟩
  -- the head is a block of the frame
  have hhas := start_has hc h (A := AC.unlock (params r) { m.ac with input := i, saved := sv, latestConfirmed := lc, locks := lk, tallies := q } Φ t (m.ac.headView Φ (s + 1) ⊤) (s + 1)) ⟨rfl, rfl⟩ hstart
  have hcross : (limitsAt r v (4 * (s + 1) + 2)).cross ⊆ m.has := fun D ⟨_, W, hW, hD⟩ => by
    rw [hlim] at hW
    exact has_below hc h hW.1 hD
  obtain ⟨hH, hXH⟩ : H ∈ m.has ∧ X ≤ H := end_has (m := m) (g := entering slot (s + 1) (settling slot Slots.Name.root (s + 1) (Weighs slot Slots.Name.root (run r c W η) (mail r) v (s + 1) _) _ _ (s + 1) _)) hcross hX hhas.1 hF
  have hHin : EpbsRules.In Slots.Name.root Φ H := by
    obtain ⟨C, hC, e, -⟩ := hH
    exact ⟨C, h.in_frame hc hC (by rw [show (⟨C.root⟩ : Name r) = H.block from Slots.Name.ext e]; exact TodayEpbs.block_le (hhas.2.trans hXH)), e⟩
  obtain ⟨hD, eD⟩ := AC.beacon_spec (params r) Φ (x := nodeOfSpot H) hHin
  rw [show (AC.walk (params r) { m.ac with input := i, saved := sv, latestConfirmed := lc, locks := lk, tallies := q } Φ t false true).2.2.head = AC.beacon (params r) Φ (nodeOfSpot H) from
    (AC.walk_head (params r) _ _ _ _ _).trans (congrArg (AC.beacon (params r) Φ) h1.symm)] at hy
  set D := AC.beacon (params r) Φ (nodeOfSpot H)
  have htells : reports r y.target = (⟨D.root⟩, decide (ReadyPayload D m.ac.holds m.ac.sampled id)) := by
    rw [hy]
    refine (ite_eq_left (⟨D, h.honest hD.1, rfl, rfl⟩ : ∃ A ∈ HonestBlocks r, A.root = D.root ∧ A.acPayload.bid.digest = D.acPayload.bid.digest)).trans ?_
    exact congrArg (Prod.mk _) (decide_eq_decide.2 Iff.rfl)
  rw [htells]
  have eH : (⟨D.root⟩ : Name r) = H.block := Slots.Name.ext eD
  refine ⟨eH, ?_⟩
  change decide _ = true ↔ (⟨H.block, .paid⟩ : Spot r) ∈ (EpbsRun.at r v (4 * (s + 1) + 2)).has
  rw [decide_eq_true_iff, hat]
  constructor
  · exact fun h3 => ⟨D, hD.1, eD, fun _ => h3⟩
  · rintro ⟨E, hE, eE, h3⟩
    obtain rfl : E = D := h.fine.one hE hD.1 (eE.trans eD.symm)
    exact h3 rfl

/-- **An honest member reports its head** (`Reports.votes`). -/
theorem member_reports [Ordered r] (c W η : Time) (hc : Faithful r) (ho : (honest r).Nonempty) {v : V} {s : Nat} (hv : v ∈ (members r c W η).honest (s + 1)) (locks : V → Nat → Look V (Spot r) → Set (Spot r))
    (start : let m := atTick r v (4 * s + 6)
      let Φ := m.fg.toFrame
      let t := time r (4 * s + 6)
      ∀ i, let U := AC.regular (params r) { m.ac with input := i } Φ t s
        ∃ X, IsGreatest (insert (limitsAt r v (4 * (s + 1) + 2)).root (locks v (s + 1) ((run r c W η).look v (s + 1) 2 (4 * (s + 1) + 2)))) X ∧
          nodeOfSpot X = AC.anchor (params r) (AC.unlock (params r) U Φ t (U.headView Φ (s + 1) ⊤) (s + 1)) Φ t) :
    ∃ H, Finds slot Slots.Name.root (limitsAt r) (run r c W η) (mail r) locks v (s + 1) H ∧ ((members r c W η).tells (s + 1) v).1 = H.block ∧
      (((members r c W η).tells (s + 1) v).2 = true ↔ ⟨H.block, .paid⟩ ∈ (run r c W η).has v (4 * (s + 1) + 2)) := by
  obtain ⟨k, y, hcast, hs⟩ := member_cast c W η hc hv
  have : Nonempty Sample := ⟨⟨0, 0, false⟩⟩
  have h3 := released_ptc hc.exec hcast
  rw [hs] at h3
  rw [show (members r c W η).tells (s + 1) v = reports r y.target from congrArg (reports r) h3]
  exact caster_reports c W η hc ho hcast hs locks start

end Consensus.Layers.Slots.EpbsRun
end
