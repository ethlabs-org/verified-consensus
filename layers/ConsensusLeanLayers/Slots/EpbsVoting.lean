module
public import ConsensusLeanLayers.Slots.EpbsVoted
public import ConsensusLeanLayers.Slots.EpbsCounts
import ConsensusLeanLayers.Check.EpbsWalk
import ConsensusLeanLayers.Slots.EpbsLocks
import ConsensusLeanLayers.Slots.EpbsResults
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import Mathlib.Tactic.Ring

public section

/-! # What an ePBS voter votes for

`voter_votes` says that a voter has one head on paper, and that its vote is what the ballot allows
from there. It holds for any locks from which today's walk and that of the level start at the same
place. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs Goldilocks.AC

/-! ## The vote and the walk -/

/-- **A node votes for the end of its walk** if it has the payloads on the way there. Before 1 delay it does so only for a block of the slot. -/
theorem tryHead_target {sp : Goldilocks.AC.ACParams} {k : Fin sp.n} {A : State sp.n} {Φ : Frame sp.n} {t : Time} {x} (hx : x ∈ (AC.tryHead sp A Φ t k).2) {y : HeadVote sp.n} (hy : x.msg = .head y)
    (ready : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ (AC.walk sp A Φ t false).2.1 →
      ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ, ((⟨p.slot, p.root, p.payload⟩ : SampleObs), u) ∈ A.observations) id) :
    y.target = (AC.walk sp A Φ t false).2.1 ∧ (t < sp.ts (sp.slot t) + sp.Δ → (AC.walk sp A Φ t false).2.2.head.slot = sp.slot t) := by
  classical
  unfold AC.tryHead at hx
  dsimp only at hx
  split at hx
  · cases hx
  split at hx
  · cases hx
  rename_i h2
  split at hx
  · cases hx
  obtain rfl := List.mem_singleton.1 hx
  injection hy with hy
  subst hy
  refine ⟨rfl, fun h => ?_⟩
  by_contra hn
  exact h2 ⟨h, .inr (.inl hn)⟩

/-- **A vote noted before 1 delay is over is for a block of the slot**, which the node has. -/
private theorem tryHead_early {sp : Goldilocks.AC.ACParams} {k : Fin sp.n} {A : State sp.n} {Φ : Frame sp.n} {t : Time} (h : (AC.tryHead sp A Φ t k).1.voted ≠ A.voted) (ht : t < sp.ts (sp.slot t) + sp.Δ) (hF : Φ.F ∈ Φ.tree) :
    ∃ B ∈ Φ.tree, B.slot = sp.slot t := by
  classical
  refine ⟨(AC.walk sp A Φ t false).2.2.head, ?_, ?_⟩
  · rw [AC.walk_head_beacon]
    unfold AC.beacon
    split
    · rename_i h'; exact h'.choose_spec.1
    · exact hF
  unfold AC.tryHead at h
  dsimp only at h
  split at h
  · exact absurd rfl h
  split at h
  · exact absurd rfl h
  rename_i h2
  by_contra hn
  exact h2 ⟨ht, .inr (.inl hn)⟩

/-- The same for a call. -/
private theorem step_early {sp : Goldilocks.AC.ACParams} {k : Fin sp.n} {A : State sp.n} {Φ : Frame sp.n} {t : Time} (c : (epbsAC sp).Call) (hr : c ≠ .restart) (h : ((epbsAC sp).step k A Φ t c).1.voted ≠ A.voted)
    (ht : t < sp.ts (sp.slot t) + sp.Δ) (hF : (eraseFrame Φ).F ∈ (eraseFrame Φ).tree) : ∃ B ∈ (eraseFrame Φ).tree, B.slot = sp.slot t := by
  classical
  have voting : ∀ A₁ : State sp.n, A₁.voted = A.voted → (AC.tryHead sp (AC.optimistic sp A₁ (eraseFrame Φ) t) (eraseFrame Φ) t k).1.voted ≠ A.voted → ∃ B ∈ (eraseFrame Φ).tree, B.slot = sp.slot t := fun A₁ h1 h2 =>
    tryHead_early (by rwa [(optimistic_guards A₁ (eraseFrame Φ)).1, h1]) ht hF
  cases c with
  | tick =>
    change (AC.tick sp (eraseState A) (eraseFrame Φ) t k).1.voted ≠ A.voted at h
    unfold AC.tick at h
    dsimp only at h
    split at h
    · exact absurd rfl h
    rw [ite_eq_right ht.ne] at h
    have reg : (if sp.slot t = 0 then eraseState A else AC.regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).voted = A.voted := by
      split
      · rfl
      · exact AC.regular_ind sp (Q := fun U => U.voted = A.voted) fun _ _ _ _ _ _ => rfl
    generalize (if sp.slot t = 0 then eraseState A else AC.regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at h reg
    split at h
    · split at h
      · refine absurd ?_ h
        exact (receive_guards (t := t) _ _).1.trans reg
      · exact absurd reg h
    · exact absurd rfl h
  | proposal =>
    obtain ⟨qs, e, -⟩ := AC.proposal_eq sp (A := eraseState A) (Φ := eraseFrame Φ) (t := t)
    change (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1.voted ≠ A.voted at h
    rw [e] at h
    exact absurd rfl h
  | toFG => exact absurd rfl h
  | restart => exact absurd rfl hr
  | message m => exact voting _ (receive_guards (t := t) (eraseState A) m).1 h
  | block B => exact voting (taking A t (.block B)) (by unfold taking; dsimp only; split <;> rfl) h

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- **An honest vote fits its slot.** -/
theorem cast_fits (hc : Faithful r) {v : V} {k : Nat} {y : HeadVote (Fintype.card V)} (h : CastIn (sp := paramsOf r v) (eventLog r v k) (.head y)) : Fitting r y.slot y.target := by
  have hv := hc.exec
  obtain ⟨hs, ho⟩ := cast_released hv (.inl ⟨y, rfl⟩) h
  obtain ⟨hk, -, hh⟩ := cast_event hv h
  have hk' : r.2.key y.signer = v := by rw [((event_casts hv v k).own _ h).1]; exact r.2.key.apply_symm_apply v
  obtain ⟨j, hj, hE⟩ := emittedAt_of_release hv (a := y) (by rw [hk']; exact hs) ho rfl
  obtain ⟨T, hT, e, hle⟩ := emitted_target_slot_le hv hE
  have hp := emitted_target_pending hv hE hT e
  rw [hk'] at hT
  have hhon := (isStore_atCut (r := r) (y := v) (i := j + 1) (t := evtTime r k) (by omega) (Family.cutTime_succ_mem hv hk).1 (fun i hi => evtTime_mono hv (by omega) hk) hh).sub hT
  exact ⟨T, hhon, e, hle, hp⟩

/-! ## The voter -/

section Voter
variable (c W η : Time)

omit [DecidableEq V] in
/-- States that differ in nothing that a voter reads, but its locks. -/
def Alike (A A' : State (Fintype.card V)) : Prop := ∃ lk lc q i, A' = { A with locks := lk, latestConfirmed := lc, tallies := q, input := i }

theorem CastAt.alike {v : V} {s : Nat} {t : Time} {A : State (Fintype.card V)} {x y k} (h : CastAt r v s t A x y k) : Alike (EpbsRun.at r v (4 * s + 5)).ac A := by
  rcases h.state with ⟨-, h⟩ | ⟨-, i, h⟩
  · obtain ⟨lk, lc, q, e, -⟩ := AC.optimistic_eq (params r) (EpbsRun.at r v (4 * s + 5)).ac (EpbsRun.at r v (4 * s + 5)).fg.toFrame t
    exact ⟨lk, lc, _, _, h.trans e⟩
  · exact ⟨_, _, _, i, h⟩

private theorem views_slot {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {t t' : Time} (h : sp.slot t = sp.slot t') (p : Bool) : AC.views sp A Φ t p = AC.views sp A Φ t' p := by
  unfold AC.views
  dsimp only
  generalize sp.slot t = a at h ⊢
  subst h
  rfl

/-- The limits of a node. -/
noncomputable abbrev limitsAt (r : (epbsSystem ep V).Run) [Ordered r] (v : V) (t : Nat) : Limits (Spot r) := (knows r v t).limits (record r)

/-- **What today's voter and that of the level both know**, if their walks start at the same place `X`. -/
theorem voter_moment [Ordered r] (hc : Faithful r) {v : V} {s : Nat} (hv : v ∈ (run r c W η).up s 5) {t : Time} (h : Good t (EpbsRun.at r v (4 * s + 5))) (hslot : (params r).slot t = s + 1)
    {A : State (Fintype.card V)} (hA : Alike (EpbsRun.at r v (4 * s + 5)).ac A) {T : Set (Spot r)} {X : Spot r}
    (hX : IsGreatest (insert (limitsAt r v (4 * s + 5)).root T) X)
    (start : let Φ := (EpbsRun.at r v (4 * s + 5)).fg.toFrame; nodeOfSpot X = AC.anchor (params r) (AC.unlock (params r) A Φ t (AC.views (params r) A Φ t false) s) Φ t) :
    EpbsRules.Moment (params r) Slots.Name.root slot r.2.key.symm A (EpbsRun.at r v (4 * s + 5)).fg.toFrame t (limitsAt r v (4 * s + 5)) ((run r c W η).view (TodayEpbs.taking (mail r).lone) v s)
      (AC.views (params r) A (EpbsRun.at r v (4 * s + 5)).fg.toFrame t false) (target r s) (s + 1) s T X := by
  obtain ⟨lk, lc, q, i, rfl⟩ := hA
  obtain ⟨t', h1, -, -, h2⟩ := vote_votes hc c W η hv (b := TodayEpbs.taking (mail r).lone) fun S => rfl
  rw [show AC.views (params r) (EpbsRun.at r v (4 * s + 5)).ac (EpbsRun.at r v (4 * s + 5)).fg.toFrame t' false = AC.views (params r) (EpbsRun.at r v (4 * s + 5)).ac (EpbsRun.at r v (4 * s + 5)).fg.toFrame t false from views_slot (h1.trans hslot.symm) false] at h2
  refine ⟨h.sees hc, hslot, fun C hC => (h.now hC.1).trans hslot.le, grow hc.exec v (4 * s + 5), h2, ?_, hX, start⟩
  have := EpbsRules.fit_views (sp := params r) (Φ := (EpbsRun.at r v (4 * s + 5)).fg.toFrame) (EpbsRun.at r v (4 * s + 5)).ac t false (h.sees hc).ok.coherent.1
  rw [hslot, Nat.add_sub_cancel] at this
  exact this

/-- A walk ends at a place that the node has, if it starts at one, and this is above the start. -/
theorem end_has [Ordered r] {m : Moment r} {g : Guide (Spot r)} (hg : g.cross ⊆ m.has) {start : Set (Spot r)} {X H : Spot r} (hX : IsGreatest start X) (hXm : X ∈ m.has) (h : g.IsEnd start H) : H ∈ m.has ∧ X ≤ H := by
  obtain ⟨Y, hY, h, -⟩ := h
  obtain rfl := hX.unique hY
  refine ⟨?_, ?_⟩
  · rcases h.cases_tail with rfl | ⟨_, -, h⟩
    · exact hXm
    · exact hg h.1.2.1
  · induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans h.1.1.le

/-- The start of a walk is a place that the node has. -/
theorem start_has [Ordered r] (hc : Faithful r) {t : Time} {m : Moment r} (h : Good t m) {A : State (Fintype.card V)} (hA : A.holds = m.ac.holds ∧ A.sampled = m.ac.sampled) {X : Spot r}
    (start : nodeOfSpot X = AC.anchor (params r) A m.fg.toFrame t) : X ∈ m.has ∧ m.root ≤ X := by
  have S := h.sees hc
  have S' : EpbsRules.Sees Slots.Name.root slot A.holds A.sampled m.fg.toFrame (m.known.limits (record r)) := by rw [hA.1, hA.2]; exact S
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _ h.fine.reach).1
  have hroot : m.root ∈ m.has := ⟨_, hF, rfl, nofun⟩
  rcases AC.anchor_cases (sp := params r) (A := A) (Φ := m.fg.toFrame) (t := t) with e | ⟨L, hL, e⟩
  · have : X = m.root := S.node_inj (start.trans e)
    rw [this]; exact ⟨hroot, le_rfl⟩
  · obtain ⟨L', -, -, Y, Z, -, -, hZ, rfl⟩ := (EpbsRules.live_iff S').1 hL
    have : X = Z := S.node_inj (start.trans e.symm)
    subst this
    obtain ⟨h1, W, hW, h2⟩ := hZ.1.1
    exact ⟨has_below hc h hW.1 h2, h1⟩

/-- **Each payload came before the time at which the level reads the node.** -/
theorem envelopes_before (hc : Faithful r) (v : V) {T : Nat} (hT : 0 < T) : ∀ e ∈ (EpbsRun.at r v T).ac.envelopes, e.2 < time r T := by
  rcases at_cases (r := r) v T with ⟨h1, he⟩ | ⟨-, e⟩
  · obtain ⟨k, j, e, ℓ, E⟩ := early_of hc.exec he
    have hg := (good_call hc E.entry E.call E.honest).1
    rw [← E.is] at hg
    exact fun x hx => ((hg.fine.envelopes x hx).1.trans_lt E.before).trans_eq (by rw [show 4 * (T / 4) + 1 = T by omega])
  · rw [e]
    exact fun x hx => (((had_stores hc.exec v hT .refl).2.1 x).1 hx).2

/-- **Who votes early has a proposal of the slot**, also if it is not in the committee and only notes that it looked for a head. -/
theorem early_received [Ordered r] (hc : Faithful r) (c W η : Time) {v : V} {s : Nat} (he : v ∈ (run r c W η).early (s + 1)) : ((run r c W η).received (s + 1) v).Nonempty := by
  have hv := hc.exec
  have hat : votingEarly r v (s + 1) (EpbsRun.at r v (4 * s + 5)) := by
    rcases at_cases (r := r) v (4 * s + 5) with ⟨-, h⟩ | ⟨h, -⟩
    · rwa [show (4 * s + 5) / 4 = s + 1 by omega] at h
    · exact absurd ⟨by omega, by rw [show (4 * s + 5) / 4 = s + 1 by omega]; exact he⟩ h
  obtain ⟨k, j, e, ℓ, E⟩ := early_of hv hat
  obtain ⟨g, M, e1, hM, -⟩ := call_entry hv E.entry E.call
  have hg := (good_call hc E.entry E.call E.honest).1
  rw [← E.is] at hg
  have hf : eraseFrame (Goldilocks.Node.frame M) = (EpbsRun.at r v (4 * s + 5)).fg.toFrame := by
    have : Goldilocks.Node.frame M = (EpbsRun.at r v (4 * s + 5)).fg.toFrame := by rw [E.is]; exact congrArg _ hM
    rw [this]; exact hg.fine.frame
  have hpost : (e.acPost : State _) = ((epbsAC (paramsOf r v)).step (r.2.ownKey v) M.ac (Goldilocks.Node.frame M) (evtTime r k) ℓ.call).1 := congrArg LogEntry.acPost e1
  have hpre : (e.acPre : State _) = M.ac := congrArg LogEntry.acPre e1
  have hslot : (paramsOf r v).slot (evtTime r k) = s + 1 := E.slot
  obtain ⟨B, hB, hs⟩ := step_early (sp := paramsOf r v) (k := r.2.ownKey v) (A := M.ac) (Φ := Goldilocks.Node.frame M) (t := evtTime r k) ℓ.call E.move
    (by rw [← hpost, ← hpre, E.noted]; exact E.fresh.symm) (by
      rw [hslot]
      refine E.before.trans_eq ?_
      change _ = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + r.1.ΔAC
      unfold time; push_cast; ring) (by rw [hf]; exact ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hg.fine.reach).1, .refl⟩)
  rw [hf] at hB
  exact ⟨proposal ⟨B.root⟩, ⟨B, hB, hs.trans hslot, rfl⟩, Nat.succ_pos s⟩

/-- **A voter votes as the level says**, from its one head. `T` are the locks that bind its vote. -/
theorem voter_votes [Ordered r] (hc : Faithful r) (ho : (honest r).Nonempty) (hW : 4 * r.1.ΔAC ≤ W) {v : V} {s : Nat} (hvo : v ∈ (run r c W η).voters (s + 1)) {t : Time} {A : State (Fintype.card V)} {x y k} (C : CastAt r v s t A x y k)
    {T : Set (Spot r)} {X : Spot r} (hX : IsGreatest (insert (limitsAt r v (4 * s + 5)).root T) X)
    (start : let Φ := (EpbsRun.at r v (4 * s + 5)).fg.toFrame; nodeOfSpot X = AC.anchor (params r) (AC.unlock (params r) A Φ t (AC.views (params r) A Φ t false) s) Φ t) :
    let R := run r c W η
    let P := mail r
    let L := (limitsAt r v (4 * s + 5)).inside (domain R v s)
    ∃ H, (guide slot Slots.Name.root (TodayEpbs.ready R P) v L.cross L.stop s (R.view (TodayEpbs.taking P.lone) v s)).IsEnd (insert (limitsAt r v (4 * s + 5)).root T) H ∧
      (ballot slot Slots.Name.root (TodayEpbs.ready R P) (limitsAt r) P.lone (R.view (TodayEpbs.taking P.lone))).picks (s + 1) v {Q ∈ R.received (s + 1) v | Q.block ∈ L.cross} H (R.vote (s + 1) v) ∧
        (v ∈ R.early (s + 1) → ∃ Q ∈ R.received (s + 1) v, R.vote (s + 1) v = Q.block)  ∧
          R.vote (s + 1) v ∈ R.has v (4 * s + 5) := by
  intro R P L
  have hv := voter_up c W η hc hW s hvo
  have h := C.good
  have M := voter_moment c W η hc hv h C.slot C.alike hX start
  have N := voter c W η hc ho hv
  have hm := mail_voter c W η hc hv
  have hstart := start
  have hhas := start_has hc h (A := AC.unlock (params r) A (EpbsRun.at r v (4 * s + 5)).fg.toFrame t (AC.views (params r) A (EpbsRun.at r v (4 * s + 5)).fg.toFrame t false) s) (by
    obtain ⟨lk, lc, q, i, rfl⟩ := C.alike
    exact ⟨rfl, rfl⟩) start
  have S := h.sees hc
  have hmem := C.mem
  obtain ⟨lk, lc, q, i, rfl⟩ := C.alike
  obtain ⟨H, h1, Z, h2, h3⟩ := EpbsRules.voter_head M R P ⟨N.dom, N.offer, N.offered, N.bnd, N.got⟩ (limitsAt r) (R.view (TodayEpbs.taking P.lone)) rfl rfl rfl rfl hm
  have hcross : (limitsAt r v (4 * s + 5)).cross ⊆ (EpbsRun.at r v (4 * s + 5)).has := fun D ⟨_, W, hW, hD⟩ => has_below hc h hW.1 hD
  have hcross' : L.cross ⊆ (EpbsRun.at r v (4 * s + 5)).has := fun D ⟨a, W, hW, hD⟩ => hcross ⟨a, W, hW.1, hD⟩
  obtain ⟨hH, hXH⟩ := end_has hcross' hX hhas.1 ((h1 H).2 rfl)
  obtain ⟨hZ, hHZ⟩ : Z ∈ (EpbsRun.at r v (4 * s + 5)).has ∧ H ≤ Z := by
    rcases h3 with ⟨Q, hQ, rfl, rfl⟩ | ⟨-, h3⟩
    · have := onParent c W η hc ho (s + 1) v Q hQ.1
      exact ⟨this.2, this.1.1.le⟩
    · exact end_has (g := guide slot Slots.Name.root (TodayEpbs.ready R P) v _ _ s _) (fun D hD => hcross hD.1) isGreatest_singleton hH h3
  have hZin : EpbsRules.In Slots.Name.root (EpbsRun.at r v (4 * s + 5)).fg.toFrame Z := by
    obtain ⟨B, hB, e, -⟩ := hZ
    exact ⟨B, h.in_frame hc hB (by rw [show (⟨B.root⟩ : Name r) = Z.block from Slots.Name.ext e]; exact TodayEpbs.block_le (hhas.2.trans (hXH.trans hHZ))), e⟩
  have hdl : (params r).ts ((params r).slot t) + (params r).Δ = time r (4 * s + 5) := by
    rw [C.slot]
    change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + r.1.ΔAC = ((4 * s + 5 : Nat) : Int) * r.1.ΔAC
    push_cast; ring
  obtain ⟨h4, h5⟩ := tryHead_target hmem C.msg (fun D hD hle => by
    rw [← h2] at hle
    have hle := (S.extends_iff (X := (⟨⟨D.root⟩, .paid⟩ : Spot r)) ⟨D, hD, rfl⟩ hZin).1 hle
    obtain ⟨B, hB, e, hp⟩ := has_below hc h hZ hle
    obtain rfl : B = D := h.fine.one hB hD.1 e
    obtain ⟨E, ⟨w, hE⟩, hb, -⟩ := hp rfl
    obtain ⟨-, -, u, hu, hO⟩ := h.fine.envelopes _ hE
    refine ⟨E, ⟨w, hE⟩, hb, u, ?_, hO⟩
    rw [hdl]
    exact hu.trans_lt (envelopes_before hc v (by omega) _ hE))
  have hfit := cast_fits hc C.own
  rw [C.is] at hfit
  have hvote : R.vote (s + 1) v = Z := by
    have h6 := released_head hc.exec C.own
    rw [C.is] at h6
    change target r (s + 1) ((epbsToday r c W η).vote (s + 1) v) = Z
    rw [show (epbsToday r c W η).vote (s + 1) v = y.target from h6, target_fits hfit, h4, ← h2, spot_node]
  refine ⟨H, (h1 H).2 rfl, hvote ▸ h3, fun he => ?_, hvote ▸ hZ⟩
  rw [hvote]
  have h6 := h5 (by rw [hdl]; exact C.early he)
  have h6 : (AC.beacon (params r) (EpbsRun.at r v (4 * s + 5)).fg.toFrame (nodeOfSpot Z)).slot = (params r).slot t := by
    refine Eq.trans (congrArg (fun B : Beacon (Fintype.card V) => B.slot) ?_) h6
    exact ((AC.walk_head_beacon (sp := params r) ..).trans (congrArg (AC.beacon (params r) _) h2.symm)).symm
  obtain ⟨hD, eD⟩ := AC.beacon_spec (params r) (EpbsRun.at r v (4 * s + 5)).fg.toFrame (x := nodeOfSpot Z) hZin
  obtain ⟨Q, hQ, eQ⟩ := N.offered Z.block _ hD eD (h6.trans C.slot)
  refine ⟨Q, hQ, ?_⟩
  obtain ⟨B, hB, e, -, hp⟩ := hfit
  rw [h4, ← h2] at e hp
  obtain rfl := (sound hc).coherent.1 hB (h.honest hD.1) (e.trans eD.symm)
  rw [eQ]
  exact Place.ext rfl (EpbsRules.status_pending.1 (hp (h6.trans C.slot)))

end Voter

end Consensus.Layers.Slots.EpbsRun
end
