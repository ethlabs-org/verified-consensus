module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
import ConsensusLean.Lemmas.Model.Candidates
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Solo.Engine

@[expose] public section

/-! # A solo run: the invariant at every cut

`it1`: the item the node proposes at its tick of time `4`. Before every event cut `i` the node
satisfies `Inv it1 (phase i)` (`inv_cut`), with phase `false` through the cut before the tick of
time `4` and `true` after it; every object released at event `i` is good in the phase after it
(`released_good`). -/

namespace Consensus.EpbsGoldilocks.SoloRun

open Goldilocks Kit Model

variable {S : SoloRun} {it : Wire.Item S.pub1.n} {T : Time} {R : S.Req}

theorem Inv.clock {ph : Bool} {L : S.Loc} (h : S.Inv it ph T R L) {t : Time} (hT : T ≤ t)
    (ht : ph = true → 4 ≤ t ∧ t ≤ S.last) {tx : List Tx} : S.Inv it ph t R (S.P.clock L t tx) :=
  { h with
    now := rfl
    clean := h.clean.same rfl rfl rfl rfl rfl
    time := ht
    relay := fun _ ho => absurd ho List.not_mem_nil
    obsT := fun e he => (h.obsT e he).trans (h.now ▸ hT)
    envLe := fun e he => (h.envLe e he).trans (h.now ▸ hT)
    syncR := fun _ ho => absurd ho List.not_mem_nil }

theorem Inv.gossip {ph : Bool} {L : S.Loc} (h : S.Inv it ph T R L) {t : Time} :
    ∀ c ∈ gossipCandidates S.P L t, S.ObjGood it ph c := by
  intro c hc
  obtain ⟨⟨m, cs⟩, hm, rfl⟩ := List.mem_map.1 hc
  change (m, cs) ∈ (if L.relay.isEmpty then [] else [(.data .forwarded, L.relay)]) at hm
  split at hm
  · cases hm
  · cases hm with
    | head => exact objGood_mk trivial h.relay (fun _ h => by cases h)
    | tail _ hm => cases hm

/-- A tick whose duties all keep the invariant in one phase. -/
theorem Inv.tick {ph : Bool} {nd : Model.Node S.P} (h : S.Inv it ph T (S.Rs R nd.seen) nd.st)
    {t : Nat} (hT : T ≤ t) (ht : ph = true → 4 ≤ (t : Time) ∧ (t : Time) ≤ S.last)
    (hs0 : ph = false → S.sp1.slot t = 0 ∨ (t : Int) = 4)
    (hds : ∀ d ∈ S.P.duties t, S.run.ownKey S.me ∈ S.run.sel (S.P.role d) → ∀ (R : S.Req)
      (L : S.Loc),
      S.Inv it ph t R L → S.Inv it ph t R (Family.act L d).1 ∧ S.OutGood it ph R (Family.act L d).2)
        :
    S.Inv it ph t (S.Rs R (S.run.tick nd S.me t).1.seen) (S.run.tick nd S.me t).1.st ∧
      ∀ o ∈ (S.run.tick nd S.me t).2, S.ObjGood it ph o := by
  rw [S.run.tick_of_awake nd S.me t (S.awake_me t)]
  have h1 : S.Inv it ph t (S.Rs R nd.seen) (S.P.clock nd.st t (mempool S.run.inbox S.me t)) :=
    h.clock hT ht
  obtain ⟨h2, h3⟩ := Inv.runDuties hs0 (S.P.duties t) hds
    (⟨S.P.clock nd.st t (mempool S.run.inbox S.me t), nd.seen⟩, []) h1 (by simp)
  obtain ⟨h4, h5⟩ := Inv.releaseAll hs0 _ _ h2.gossip h2
  refine ⟨h4, fun o ho => ?_⟩
  rcases List.mem_append.1 ho with ho | ho
  · exact h3 o ho
  · exact h2.gossip o (h5 o ho)

/-- The duties that keep the invariant without a proposal. -/
theorem Inv.act_basic {ph : Bool} {L : S.Loc} (h : S.Inv it ph T R L)
    (hs0 : ph = false → S.sp1.slot T = 0 ∨ T = 4)
    {d : S.P.Duty} (hd : d = .tick T ∨ d = .receive T ∨ d = .release ∨ d = .attest ∨ d = .retry ∨
      ∃ s, d = .offer s) :
    S.Inv it ph T R (Family.act L d).1 ∧ S.OutGood it ph R (Family.act L d).2 := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | ⟨s, rfl⟩
  · exact h.act_tick hs0
  · exact h.act_receive
  · exact h.act_release
  · exact h.act_attest
  · exact h.act_retry
  · exact h.act_offer

/-! ## The run -/

theorem node_succ (i : Nat) (hi : i ≤ S.last) :
    S.run.stateBefore (i + 1) S.me = (S.run.tick (S.run.stateBefore i S.me) S.me i).1 := by
  rw [Run.stateBefore_succ S.run (S.tick i hi)]
  simp [Run.step]

variable (S) in
/-- The node before the tick of time `4`, after the clock and its tick duty. -/
noncomputable def nd4 : Model.Node S.P :=
  ⟨S.P.clock (S.run.stateBefore 4 S.me).st ((4 : Nat) : Int)
    (mempool S.run.inbox S.me ((4 : Nat) : Int)),
    (S.run.stateBefore 4 S.me).seen⟩

variable (S) in
noncomputable def L4 : S.Loc := (S.run.dutyStep S.me S.nd4 (.tick ((4 : Nat) : Int))).1.st

variable (S) in
/-- The proposed item. -/
noncomputable def it1 : Wire.Item S.pub1.n := S.itemOf S.L4 1

variable (S) in
/-- No requirement yet. -/
def R0 : S.Req := {}

theorem inv_init : S.Inv S.it1 false 0 (S.Rs S.R0 (S.run.initWorld S.me).seen)
    (S.run.initWorld S.me).st where
  key := S.ownKey_me
  offk := ⟨S.ownKey_me, fun _ h => by cases h⟩
  now := rfl
  item := by simp
  clean := ⟨fun _ he => absurd he List.not_mem_nil, fun _ he => absurd he List.not_mem_nil,
    fun _ he => absurd he List.not_mem_nil, fun _ _ hv => absurd hv (Finset.notMem_empty _),
    fun _ he => absurd he List.not_mem_nil⟩
  fg0 _ := rfl
  fg1 := by simp
  blocks e he := Or.inl (List.mem_singleton.1 he)
  locks _ := rfl
  votes0 _ _ he := absurd he List.not_mem_nil
  time := by simp
  pending := rfl
  inbox := rfl
  seen _ he := absurd he List.not_mem_nil
  relay _ he := absurd he List.not_mem_nil
  outbox _ he := absurd he List.not_mem_nil
  rt := rfl
  obsT _ he := absurd he List.not_mem_nil
  obs _ he := absurd he List.not_mem_nil
  env _ he := absurd he List.not_mem_nil
  envLe _ he := absurd he List.not_mem_nil
  stamped _ he := absurd he List.not_mem_nil
  released0 _ := rfl
  reqFix _ he := absurd he List.not_mem_nil
  reqB _ he := absurd he List.not_mem_nil
  reqO _ he := absurd he List.not_mem_nil
  reqE _ he := absurd he List.not_mem_nil
  syncS _ he := absurd he List.not_mem_nil
  syncR _ he := absurd he List.not_mem_nil
  syncO _ he := absurd he List.not_mem_nil
  wrappers := fun _ h => absurd h List.not_mem_nil
  forwards := fun _ h => absurd h List.not_mem_nil

theorem duties_basic (t : Nat) (ht : t < 4) : ∀ d ∈ S.P.duties t,
    d = .tick (t : Int) ∨ d = .receive (t : Int) ∨ d = .release ∨ d = .attest ∨ d = .retry ∨
      ∃ s, d = .offer s := by
  intro d hd
  have key : ∀ (l : List Duty), (∀ d ∈ l, d = .tick (t : Int) ∨ d = .receive (t : Int) ∨
      d = .release ∨ d = .attest ∨ d = .retry ∨ ∃ s, d = .offer s) → S.P.duties t = l →
      d = .tick (t : Int) ∨ d = .receive (t : Int) ∨ d = .release ∨ d = .attest ∨
        d = .retry ∨ ∃ s, d = .offer s := fun l hl he => hl d (he ▸ hd)
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
  · exact key [.tick 0, .receive 0, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 1, .receive 1, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 2, .offer 1, .receive 2, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 3, .receive 3, .release, .attest, .retry] (by simp) rfl

theorem slot_lt4 (t : Nat) (ht : t < 4) : S.sp1.slot (t : Int) = 0 := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

/-- Before the proposal (cuts `0` to `4`). -/
theorem inv_slot0 : ∀ i : Nat, i ≤ 4 →
    S.Inv S.it1 false (if i = 0 then 0 else ((i - 1 : Nat) : Int))
      (S.Rs S.R0 (S.run.stateBefore i S.me).seen) (S.run.stateBefore i S.me).st
  | 0, _ => inv_init
  | i + 1, hi => by
    have := S.last_ge
    rw [node_succ i (by omega)]
    have h := inv_slot0 i (by omega)
    have hT : (if i = 0 then (0 : Time) else ((i - 1 : Nat) : Int)) ≤ ((i : Nat) : Int) := by
      split
      · exact Int.natCast_nonneg i
      · exact Int.ofNat_le.2 (Nat.sub_le i 1)
    have := (h.tick (t := i) hT (by simp)
      (fun _ => Or.inl (slot_lt4 i (by omega)))
      (fun d hd _ R L hL => hL.act_basic (fun _ => Or.inl (slot_lt4 i (by omega)))
        (duties_basic i (by omega) d hd))).1
    simpa using this

theorem releasesAt_eq (i : Nat) (hi : i ≤ S.last) :
    S.run.releasesAt i = (S.run.tick (S.run.stateBefore i S.me) S.me i).2 := by
  simp [Run.releasesAt, S.tick i hi]

end Consensus.EpbsGoldilocks.SoloRun
