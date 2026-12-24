module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd

public section

/-! # Own HEAD provenance

An emitted HEAD is accounted for by the durable `voted` field before the wire
engine sees it. The field only advances when a handler takes a voting branch. -/

namespace Consensus.EpbsGoldilocks

namespace AC

/-- A call of validator `self` in slot `s` raises the voting guard `v` to at most `s`. It emits at
most one HEAD, of `self`, for a slot strictly above `v` that the guard then reaches. -/
private def VotedStep {sp : Goldilocks.AC.ACParams} (self : Fin sp.n) (s : Nat) (v : Int)
    (out : State sp.n × List (Em sp)) : Prop :=
  v ≤ out.1.voted ∧ out.1.voted ≤ s ∧ ∃ c : Option (HeadVote sp.n), ∀ e ∈ out.2, ∀ a,
    e.msg = .head a → c = some a ∧ a.signer = self ∧ v < a.slot ∧ (a.slot : Int) = out.1.voted

private theorem votedStep_nil {sp : Goldilocks.AC.ACParams} (self : Fin sp.n) {s : Nat} {v : Int}
    {U : State sp.n} (h : v ≤ U.voted) (hs : U.voted ≤ s) : VotedStep self s v (U, []) :=
  ⟨h, hs, none, fun _ he => (List.not_mem_nil he).elim⟩

private theorem votedStep_head {sp : Goldilocks.AC.ACParams} {self : Fin sp.n} {s : Nat} {v : Int}
    {U : State sp.n} {e : Em sp} {a : HeadVote sp.n} (he : e.msg = .head a) (hk : a.signer = self)
    (hv : v < a.slot) (hu : (a.slot : Int) = U.voted) (hs : a.slot = s) :
    VotedStep self s v (U, [e]) := by
  refine ⟨hv.le.trans hu.le, hu.ge.trans (hs ▸ le_rfl), some a, fun e' he' a' ha' => ?_⟩
  obtain rfl := List.mem_singleton.mp he'
  cases he.symm.trans ha'
  exact ⟨rfl, hk, hv, hu⟩

private theorem tryHead_votedStep (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) (h : A.voted ≤ sp.slot t) :
    VotedStep self (sp.slot t) A.voted (tryHead sp A Φ t self) := by
  unfold tryHead
  dsimp only
  split
  · exact votedStep_nil self le_rfl h
  rename_i hguard
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  split
  · exact votedStep_nil self le_rfl h
  split
  · exact votedStep_nil self h le_rfl
  exact votedStep_head rfl rfl (lt_of_le_of_ne h fun he => hguard (.inr (.inl he)))
    (by rw [optimistic_voted, receive_voted]) rfl

/-- Only the voting branch of a call moves the guard, and every HEAD it emits does. -/
private theorem step_votedStep (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (self : Fin sp.n) (c : (epbsAC sp).Call) (h : A.voted ≤ sp.slot t) :
    VotedStep self (sp.slot t) A.voted ((epbsAC sp).step self A Φ t c) := by
  classical
  have quiet {U : State sp.n} (hv : U.voted = A.voted) :
      VotedStep self (sp.slot t) A.voted (U, []) := votedStep_nil self hv.ge (hv ▸ h)
  have head (U : State sp.n) (hv : U.voted = A.voted) :
      VotedStep self (sp.slot t) A.voted (tryHead sp U (eraseFrame Φ) t self) :=
    hv ▸ tryHead_votedStep sp U (eraseFrame Φ) t self (hv ▸ h)
  cases c with
  | message m => exact head _ ((optimistic_voted ..).trans (receive_voted ..))
  | block B => exact head _ ((optimistic_voted ..).trans (by split <;> rfl))
  | toFG => exact quiet rfl
  | restart => exact quiet rfl
  | proposal =>
    refine quiet (U := (proposal sp (eraseState A) (eraseFrame Φ) t).1) ?_
    unfold proposal
    dsimp only
    split <;> rfl
  | tick =>
    change VotedStep self _ _ (tick sp (eraseState A) (eraseFrame Φ) t self)
    unfold tick
    dsimp only
    split
    · exact quiet rfl
    split
    · exact head _ rfl
    split
    · have hv : (if sp.slot t = 0 then eraseState A else
          regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).voted = A.voted := by
        split
        · rfl
        · unfold regular record
          dsimp only
          split <;> (try split_ifs) <;> rfl
      generalize (if sp.slot t = 0 then eraseState A else
        regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at hv
      split
      · refine ⟨hv.ge, hv.trans_le h, none, fun e he a ha => ?_⟩
        obtain rfl := List.mem_singleton.mp he
        cases ha
      · exact quiet hv
    · exact quiet rfl

end AC

namespace Family

open Wire Model

variable {ep : EpbsParams} {p : Public}

/-- `a` is the ballot of a HEAD candidate in `cs`. -/
private def headIn (cs : List (Candidate p.n)) (a : HeadVote p.n) : Prop :=
  ∃ c ∈ cs, c.1 = .data (.ac (.head a))

private theorem headIn_append {cs ds : List (Candidate p.n)} {a : HeadVote p.n} :
    headIn (cs ++ ds) a ↔ headIn cs a ∨ headIn ds a := by
  simp only [headIn, List.mem_append, or_and_right, exists_or]

/-- A HEAD already prepared for signing does not name a slot beyond the
validator's durable vote guard. This form allows the clock to advance while
the outbox still contains a candidate. -/
def QueuedHeads (L : Local ep p) : Prop :=
  ∀ c ∈ L.outbox, ∀ a : HeadVote p.n, c.1 = .data (.ac (.head a)) →
    a.signer = L.key ∧ (a.slot : Int) ≤ L.node.ac.voted

theorem queuedHeads_iff (L : Local ep p) : QueuedHeads L ↔
    ∀ c ∈ L.outbox, ∀ a : HeadVote p.n, c.1 = .data (.ac (.head a)) →
      a.signer = L.key ∧ (a.slot : Int) ≤ L.node.ac.voted := Iff.rfl
/-- A preparation guard bounded above by the current slot and below by a slot or
an earlier guard, together with the authenticated HEAD queue invariant. -/
def VotedAt (L : Local ep p) (lower : Int) : Prop :=
  lower ≤ L.node.ac.voted ∧ L.node.ac.voted ≤ (params L).slot L.time ∧ QueuedHeads L

/-- The components of the local preparation invariant. -/
theorem votedAt_iff (L : Local ep p) (lo : Int) : VotedAt L lo ↔
    lo ≤ L.node.ac.voted ∧ L.node.ac.voted ≤ (params L).slot L.time ∧ QueuedHeads L := Iff.rfl
private def anchor (L : Local ep p) := (L.key, L.time)

/-- Wire ingestion does not change the local clock or key. -/
theorem ingest_key_time (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    ((ingest L o ds).key, (ingest L o ds).time) = (L.key, L.time) :=
  ingest_ind (Q := fun U => (U.key, U.time) = (L.key, L.time)) rfl (fun _ _ _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ => rfl
/-- One step from `L` to `U` at the clock of `L`: the guard may rise within the slot, and all HEADs
queued at `U` but at most one, which reaches the guard, were queued at `L`. -/
private structure Voted (L U : Local ep p) : Prop where
  le : L.node.ac.voted ≤ U.node.ac.voted
  slot : U.node.ac.voted ≤ (params L).slot L.time
  heads : ∃ c : Option (HeadVote p.n), ∀ a, headIn U.outbox a → headIn L.outbox a ∨
    c = some a ∧ a.signer = L.key ∧ L.node.ac.voted < a.slot ∧ (a.slot : Int) = U.node.ac.voted

private theorem VotedAt.quiet {L U : Local ep p} {lo : Int} (h : VotedAt L lo)
    (hv : U.node.ac.voted = L.node.ac.voted) (ho : ∀ a, headIn U.outbox a → headIn L.outbox a) :
    Voted L U := ⟨hv.ge, hv.trans_le h.2.1, none, fun a ha => .inl (ho a ha)⟩

private theorem VotedAt.step {L U : Local ep p} {lo : Int} (h : VotedAt L lo) (s : Voted L U)
    (hk : anchor U = anchor L) : VotedAt U lo := by
  refine ⟨h.1.trans s.le, ?_, fun c hc a ha => ?_⟩
  · rw [show U.time = L.time from congrArg Prod.snd hk]
    exact s.slot
  obtain ⟨_, hn⟩ := s.heads
  rw [show U.key = L.key from congrArg Prod.fst hk]
  rcases hn a ⟨c, hc, ha⟩ with ⟨c', hc', ha'⟩ | ⟨-, hs, -, hv⟩
  · exact (h.2.2 c' hc' a ha').imp_right (·.trans s.le)
  · exact ⟨hs, hv.le⟩

/-- Publishing AC calls whose emissions are those of one voting step. -/
private theorem voted_publish {L : Local ep p} (o : Option (Object p.n))
    {r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))} {em}
    (h : AC.VotedStep L.key ((params L).slot L.time) L.node.ac.voted (r.1.ac, em))
    (hr : ∀ l, .ac l ∈ r.2 → l.emits = em) : Voted L (publish L o r) := by
  obtain ⟨hle, hs, c, hc⟩ := h
  refine ⟨hle, hs, c, fun a ha => (headIn_append.mp ha).imp_right ?_⟩
  rintro ⟨x, hx, ha⟩
  obtain ⟨cut, hcut, hx⟩ := List.mem_flatMap.mp hx
  cases cut with
  | fg _ => cases hx
  | ac l =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hc e (hr l hcut ▸ he) a (by injection ha with ha; injection ha)

/-- Handling an object may prepare a vote, but cannot undo preparation; a builder release queues no
HEAD. -/
private theorem voted_step {Ok} {L U : Local ep p} {ℓ} {lo : Int} (s : LocalStep Ok L U ℓ)
    (h : VotedAt L lo) : Voted L U := by
  cases s with
  | message o m =>
    exact voted_publish o (AC.step_votedStep (params L) L.node.ac (Goldilocks.Node.frame L.node)
      L.time L.key (.message m) h.2.1) fun _ hl => by cases List.mem_singleton.mp hl; rfl
  | block o ds B d _ _ _ _ hs =>
    suffices Voted (declared L d) _ from ⟨this.le, this.slot, this.heads⟩
    rcases CallLog.onBlock_cases (S := declared L d) hs with ⟨-, he⟩ | ⟨fg, -, he⟩ <;> rw [he]
    · exact voted_publish (em := []) (some o) (AC.votedStep_nil _ le_rfl h.2.1) fun _ hl => by
        cases List.mem_singleton.mp hl
    · refine voted_publish (some o) (AC.step_votedStep (params L) (declared L d).node.ac
        (Goldilocks.Node.frame { L.node with fg := fg }) L.time L.key (.block B) h.2.1) ?_
      intro l hl
      rcases List.mem_cons.mp hl with hl | hl
      · cases hl
      · cases List.mem_singleton.mp hl; rfl
  | envelope e =>
    refine h.quiet rfl fun a ha => (headIn_append.mp ha).resolve_right ?_
    rintro ⟨c, hc, ha⟩
    cases List.mem_singleton.mp hc
    cases ha
  | _ => exact h.quiet rfl fun _ ha => ha

/-- A property that every voting step keeps is kept while objects are handled. -/
private theorem voted_inv {lo : Int} {I : Local ep p → Prop} (c)
    (step : ∀ {L U}, VotedAt L lo → Voted L U → I L → I U) :
    LocalInv AnyObj fun L => anchor L = c ∧ VotedAt L lo ∧ I L where
  pending _ _ _ := trivial
  step {L U _} s h := by
    have hk : anchor U = anchor L := by cases s <;> rfl
    have hv := voted_step s h.2.1
    exact ⟨hk.trans h.1, h.2.1.step hv hk, step h.2.1 hv h.2.2⟩

/-- No step of handling an object changes the key or the clock. -/
private theorem anchor_inv {c} : LocalInv (ep := ep) (p := p) AnyObj fun L => anchor L = c where
  pending _ _ _ := trivial
  step s h := by cases s <;> exact h

/-- Own-object recording, including the sample retry, uses the current key and clock. -/
theorem recordOwn_key_time (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    ((recordOwn L o ds).key, (recordOwn L o ds).time) = (L.key, L.time) :=
  anchor_inv.recordAny rfl

/-- Only the receive duty updates the clock; no duty changes the key. -/
theorem act_key_time (L : Local ep p) (d : Duty) :
    ((act L d).1.key, (act L d).1.time) =
      (L.key, match d with | .receive t => t | _ => L.time) := by
  change anchor (act L d).1 = _
  classical
  cases d with
  | receive t =>
    exact anchor_inv.receive (L := {L with time := t, inbox := []}) rfl fun _ _ _ _ => trivial
  | tick => rfl
  | release => exact anchor_inv.release rfl
  | retry => exact anchor_inv.retry _ rfl
  | propose | offer => unfold act; dsimp only; split <;> rfl
  | attest => unfold act; dsimp only; split; · rfl
              split; · rfl
              split <;> rfl
/-- Recording an actual wire object preserves the queue invariant and can only
advance the vote guard within the current slot, including on an own sample's retry. -/
theorem recordOwn_queuedHeads {L : Local ep p} (h : QueuedHeads L)
    (hv : L.node.ac.voted ≤ (params L).slot L.time) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    let U := recordOwn L o ds
    L.node.ac.voted ≤ U.node.ac.voted ∧ U.node.ac.voted ≤ (params U).slot U.time ∧ QueuedHeads U :=
  ((voted_inv (I := fun _ => True) _ fun _ _ _ => trivial).recordAny
    ⟨rfl, ⟨le_rfl, hv, h⟩, trivial⟩).2.1

private theorem forwarded_noHead {fs : List (Forward p.n)} {a : HeadVote p.n} :
    ¬ headIn (fs.map forwardCandidate) a := by
  rintro ⟨c, hc, ha⟩
  obtain ⟨⟨t, _ | m, cs⟩, -, rfl⟩ := List.mem_map.mp hc <;> cases ha

/-- A duty that handles no object sends no HEAD. -/
private theorem own_noHead (L : Local ep p) {d : Duty} (hd : OwnDuty d) (a : HeadVote p.n) :
    ¬ headIn (Family.act L d).2 a := by
  classical
  rintro ⟨c, hc, ha⟩
  rcases hd with ⟨s, rfl⟩ | ⟨s, rfl⟩ | rfl <;> unfold Family.act at hc <;> dsimp only at hc <;>
    (repeat' split at hc) <;> simp only [List.not_mem_nil, List.mem_singleton] at hc <;>
    subst hc <;> cases ha

/-- **A duty** takes voting steps to a state `U`. It drains the queue of `U`, or it sends no
HEAD. -/
private theorem voted_act {lo : Int} {I : Local ep p → Prop}
    (step : ∀ {L U}, VotedAt L lo → Voted L U → I L → I U) {L : Local ep p} (h : VotedAt L lo)
    (hI : I L) (d : Duty) (ht : ∀ t, d = .receive t → (params L).slot L.time ≤ (params L).slot t)
    (htick : ∀ t, d = .tick t → t = L.time) : ∃ U, VotedAt U lo ∧ I U ∧
      ((Family.act L d).1 = {U with outbox := [], forwards := []} ∧
          (∀ a, headIn (Family.act L d).2 a → headIn U.outbox a) ∨
        (Family.act L d).1 = U ∧ ∀ a, ¬ headIn (Family.act L d).2 a) := by
  let J (U : Local ep p) := (∀ t, d = .tick t → t = U.time) ∧ VotedAt U lo ∧ I U
  have next {U W : Local ep p} (hU : J U) (s : Voted U W) (hk : anchor W = anchor U) : J W :=
    ⟨fun t hd => (hU.1 t hd).trans (congrArg Prod.snd hk).symm, hU.2.1.step s hk,
      step hU.2.1 s hU.2.2⟩
  have inv : LocalInv AnyObj J :=
    ⟨fun s hU => next hU (voted_step s hU.2.1) (by cases s <;> rfl), fun _ _ _ => trivial⟩
  have own {U W ℓ} (s : OwnStep U W d ℓ) (hU : J U) : J W := by
    have call (c) := AC.step_votedStep (params U) U.node.ac (Goldilocks.Node.frame U.node) U.time
      U.key c hU.2.1.2.1
    cases s with
    | tick t =>
      obtain rfl := hU.1 t rfl
      exact next hU (voted_publish none (call .tick) fun _ hl => by
        cases List.mem_singleton.mp hl; rfl) rfl
    | proposal => exact next hU ⟨(call .proposal).1, (call .proposal).2.1, none,
        fun _ ha => .inl ha⟩ rfl
    | _ => exact next hU (hU.2.1.quiet rfl fun _ ha => ha) rfl
  rcases inv.act ⟨htick, h, hI⟩ d own (fun t hd => ⟨⟨by subst hd; nofun,
    ⟨h.1, h.2.1.trans (Int.ofNat_le.mpr (ht t hd)), h.2.2⟩,
    step h (h.quiet rfl fun _ ha => ha) hI⟩, fun _ _ _ _ => trivial⟩) with ⟨U, hU, he⟩ | ⟨hd, hU⟩
  · refine ⟨U, hU.2.1, hU.2.2, .inl ?_⟩
    rw [he]
    exact ⟨rfl, fun a ha => (headIn_append.mp ha).resolve_right forwarded_noHead⟩
  · exact ⟨_, hU.2.1, hU.2.2, .inr ⟨rfl, own_noHead L hd⟩⟩

/-- A clock-aligned duty preserves preparation and accounts for its HEAD candidates. -/
theorem VotedAt.act {L : Local ep p} {lo : Int} (h : VotedAt L lo) (d : Duty)
    (ht : ∀ t, d = .receive t → (params L).slot L.time ≤ (params L).slot t)
    (htick : ∀ t, d = .tick t → t = L.time) :
    let U := Family.act L d
    VotedAt U.1 lo ∧ ∀ c ∈ U.2, ∀ a : HeadVote p.n,
      c.1 = .data (.ac (.head a)) → (a.slot : Int) ≤ U.1.node.ac.voted := by
  obtain ⟨U, hU, -, ⟨he, ho⟩ | ⟨he, ho⟩⟩ :=
    voted_act (I := fun _ => True) (fun _ _ _ => trivial) h trivial d ht htick <;>
    dsimp only <;> rw [he]
  · refine ⟨⟨hU.1, hU.2.1, nofun⟩, fun c hc a ha => ?_⟩
    obtain ⟨c', hc', ha'⟩ := ho a ⟨c, hc, ha⟩
    exact (hU.2.2 c' hc' a ha').2
  · exact ⟨hU, fun c hc a ha => (ho a ⟨c, hc, ha⟩).elim⟩

/-! ## One HEAD per slot

The HEADs that a node released or still queues have distinct slots, all at most the guard: a new one
is for a slot strictly above the earlier guard. -/

/-- The ballots `P` and the queued ones have distinct slots, and the guard bounds those of `P`. -/
private def Distinct (P : HeadVote p.n → Prop) (L : Local ep p) : Prop :=
  (∀ a, P a → (a.slot : Int) ≤ L.node.ac.voted) ∧ ∀ a b, P a ∨ headIn L.outbox a →
    P b ∨ headIn L.outbox b → a.slot = b.slot → a = b

private theorem Distinct.step {P : HeadVote p.n → Prop} {L U : Local ep p} {lo : Int}
    (hL : VotedAt L lo) (s : Voted L U) (h : Distinct P L) : Distinct P U := by
  obtain ⟨c, hc⟩ := s.heads
  have old {a} (ha : P a ∨ headIn L.outbox a) : (a.slot : Int) ≤ L.node.ac.voted :=
    ha.elim (h.1 a) fun ⟨c, hc, ha⟩ => (hL.2.2 c hc a ha).2
  have new {a} (ha : P a ∨ headIn U.outbox a) :
      (P a ∨ headIn L.outbox a) ∨ c = some a ∧ L.node.ac.voted < a.slot := by
    rcases ha with ha | ha
    · exact .inl (.inl ha)
    · exact (hc a ha).imp .inr fun h => ⟨h.1, h.2.2.1⟩
  refine ⟨fun a ha => (h.1 a ha).trans s.le, fun a b ha hb hs => ?_⟩
  rcases new ha with ha | ha <;> rcases new hb with hb | hb
  · exact h.2 a b ha hb hs
  · have := old ha; omega
  · have := old hb; omega
  · exact Option.some.inj (ha.1.symm.trans hb.1)

/-- `a` is the ballot of a HEAD object among `os`. -/
private def RelHead (os : List (Object p.n)) (a : HeadVote p.n) : Prop :=
  ∃ o ∈ os, o.msg = .data (.ac (.head a))

section Engine

variable {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

/-- The ballots of the HEADs that `v` released before cut `i`. -/
private def Released (v : V) (i : Nat) (a : HeadVote (Fintype.card V)) : Prop :=
  ∃ j < i, ∃ t, r.2.SendsAt v j t ∧ RelHead (r.2.releasesAt j) a

/-- During an event at `t`, with the objects `os` released or about to be: the clock is at most `t`,
and at `t` in a tick, and the ballots `P`, those of `os` and the queued ones are distinct. -/
private def Voting (k : Fin (pubOf r.1).n) (t : Time) (tick : Prop)
    (P : HeadVote (pubOf r.1).n → Prop) (os : List (Object (pubOf r.1).n))
    (L : Local ep (pubOf r.1)) : Prop :=
  (L.key = k ∧ 0 ≤ L.time ∧ L.time ≤ t ∧ (tick → L.time = t)) ∧ VotedAt L (-1) ∧
    Distinct (fun a => P a ∨ RelHead os a) L

private theorem voting_eventInd (v : V) (nd : Model.Node (protoOf (epbsFamily ep) r.1)) {t : Time}
    (h0 : 0 ≤ t) (k) (tick : Prop) (P : HeadVote (pubOf r.1).n → Prop) :
    CallLog.EventInd r.2 v (fun d => DutyAt t d ∧ ∀ u, d = .tick u → tick) nd fun nd R _ cs =>
      Voting r k t tick P (R ++ cs) nd.st where
  record nd R _ c cs d h := by
    erw [CallLog.recordOwnLog_state, List.append_assoc]
    obtain ⟨hk, hv, hd⟩ := (voted_inv _ Distinct.step).recordAny ⟨rfl, h.2⟩
    refine ⟨?_, hv, hd⟩
    rw [show Local.key _ = _ from congrArg Prod.fst hk,
      show Local.time _ = _ from congrArg Prod.snd hk]
    exact h.1
  skip nd R _ c cs _ h := by
    have hs {a} (ha : P a ∨ RelHead (R ++ cs) a) : P a ∨ RelHead (R ++ c :: cs) a :=
      ha.imp_right fun ⟨o, ho, ha⟩ => ⟨o, List.append_subset.mpr ⟨List.subset_append_left _ _,
        fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ h)⟩ ho, ha⟩
    exact ⟨h.1, h.2.1, fun a ha => h.2.2.1 a (hs ha), fun a b ha hb =>
      h.2.2.2 a b (ha.imp_left hs) (hb.imp_left hs)⟩
  act nd R _ d hd h := by
    erw [CallLog.actLog_state]
    obtain ⟨⟨hk, hpos, hle, htick⟩, hv, hdis⟩ := h
    have hkt := act_key_time nd.st d
    have clock : (Family.act nd.st d).1.key = k ∧ 0 ≤ (Family.act nd.st d).1.time ∧
        (Family.act nd.st d).1.time ≤ t ∧ (tick → (Family.act nd.st d).1.time = t) := by
      rw [show Local.key _ = _ from congrArg Prod.fst hkt,
        show Local.time _ = _ from congrArg Prod.snd hkt]
      cases d with
      | receive u => obtain rfl := hd.1 u (.inr rfl); exact ⟨hk, h0, le_rfl, fun _ => rfl⟩
      | _ => exact ⟨hk, hpos, hle, htick⟩
    have sent {a} (ha : RelHead (r.2.signedCandidate v d
        ((Family.act nd.st d).2.map withRole)) a) :
        headIn (Family.act nd.st d).2 a := by
      obtain ⟨o, ho, ha⟩ := ha
      obtain ⟨m, parts, hm, -, -, rfl⟩ := r.2.mem_signedCandidate_msgs.mp ho
      exact ⟨(m, parts), hm, ha⟩
    rw [List.append_nil] at hdis
    refine ⟨clock, ?_⟩
    obtain ⟨U, hU, hd', ⟨he, ho⟩ | ⟨he, ho⟩⟩ := voted_act Distinct.step hv hdis d
      (fun u hu => hd.1 u (.inr hu) ▸ params_slot_mono _ hle)
      (fun u hu => (hd.1 u (.inl hu)).trans (htick (hd.2 u hu)).symm) <;> rw [he]
    all_goals
      have split {a} (ha : P a ∨ RelHead (R ++ r.2.signedCandidate v d
          ((Family.act nd.st d).2.map withRole)) a) :
          (P a ∨ RelHead R a) ∨ headIn (Family.act nd.st d).2 a := by
        rcases ha with ha | ⟨o, h, ha⟩
        · exact .inl (.inl ha)
        · exact (List.mem_append.mp h).imp (fun h => .inr ⟨o, h, ha⟩) fun h => sent ⟨o, h, ha⟩
    · have all {a} (ha) := (split (a := a) ha).imp_right (ho a)
      refine ⟨⟨hU.1, hU.2.1, nofun⟩, fun a ha => (all ha).elim (hd'.1 a)
        fun ⟨c, hc, ha⟩ => (hU.2.2 c hc a ha).2, fun a b ha hb => ?_⟩
      exact hd'.2 a b (ha.elim all nofun) (hb.elim all nofun)
    · have all {a} (ha) := (split (a := a) ha).resolve_right (ho a)
      exact ⟨hU, fun a ha => hd'.1 a (all ha), fun a b ha hb =>
        hd'.2 a b (ha.imp_left all) (hb.imp_left all)⟩
  gossip nd R _ t h := by
    have none {a} (ha : RelHead (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t) a) :
        False := by
      obtain ⟨o, ho, ha⟩ := ha
      obtain ⟨mc, hc, rfl⟩ := mem_gossipCandidates.mp ho
      change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hc
      split at hc
      · cases hc
      · cases List.mem_singleton.mp hc
        cases ha
    have hs {a} (ha : P a ∨ RelHead (R ++
        gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t) a) : P a ∨ RelHead (R ++ []) a :=
      ha.imp_right fun ⟨o, ho, ha⟩ => (List.mem_append.mp ho).elim
        (fun ho => ⟨o, List.mem_append_left _ ho, ha⟩) fun ho => (none ⟨o, ho, ha⟩).elim
    exact ⟨h.1, h.2.1, fun a ha => h.2.2.1 a (hs ha), fun a b ha hb =>
      h.2.2.2 a b (ha.imp_left hs) (hb.imp_left hs)⟩

private theorem vote_state (hv : (epbsSystem ep V).Valid r) (v : V) {i : Nat}
    (hi : i ≤ r.2.events.length) :
    Voting r (r.2.ownKey v) (r.2.cutTime i) False (Released r v i) [] (r.2.stateBefore i v).st := by
  induction i with
  | zero =>
    exact ⟨⟨rfl, le_rfl, le_rfl, nofun⟩, ⟨le_rfl, (by omega : (-1 : Int) ≤ (0 : Nat)).trans
      (Int.ofNat_le.mpr (Nat.zero_le _)), nofun⟩, by simp [Released, RelHead],
      fun a _ ha => (ha.elim (by simp [Released, RelHead]) nofun : False).elim⟩
  | succ i ih =>
    obtain ⟨⟨hk, h0, htime, -⟩, hvoted, hdis⟩ := ih (Nat.le_of_succ_le hi)
    have hle : (r.2.stateBefore i v).st.time ≤ r.2.cutTime (i + 1) := htime.trans
      (((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono i (i + 1)
        (Nat.le_succ i) hi)
    have hpos := h0.trans hle
    have hslot := Int.ofNat_le.mpr (params_slot_mono (r.2.stateBefore i v).st hle)
    have hdis' : Distinct (fun a => Released r v i a ∨ RelHead (p := pubOf r.1) [] a)
      (r.2.stateBefore i v).st := hdis
    have ind (tick : Prop) := voting_eventInd r v (r.2.stateBefore i v) hpos (r.2.ownKey v) tick
      (Released r v i)
    have weaken {tick : Prop} {R : List (Object (pubOf r.1).n)} {U : Local ep (pubOf r.1)}
        (hU : Voting r (r.2.ownKey v) (r.2.cutTime (i + 1)) tick (Released r v i) (R ++ []) U) :
        Voting r (r.2.ownKey v) (r.2.cutTime (i + 1)) False (Released r v i) R U :=
      List.append_nil R ▸ ⟨⟨hU.1.1, hU.1.2.1, hU.1.2.2.1, nofun⟩, hU.2⟩
    suffices ∃ R, Voting r (r.2.ownKey v) (r.2.cutTime (i + 1)) False (Released r v i) R
        (r.2.stateBefore (i + 1) v).st ∧ ∀ t, r.2.SendsAt v i t → r.2.releasesAt i = R by
      obtain ⟨R, hU, hR⟩ := this
      have hs {a : HeadVote (pubOf r.1).n} (ha : Released r v (i + 1) a ∨ RelHead [] a) :
          Released r v i a ∨ RelHead R a := by
        rcases ha with ⟨j, hj, t, hs, ha⟩ | ⟨_, ho, -⟩
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
          · exact .inl ⟨j, hj, t, hs, ha⟩
          · exact .inr (hR t hs ▸ ha)
        · cases ho
      exact ⟨hU.1, hU.2.1, fun a ha => hU.2.2.1 a (hs ha), fun a b ha hb =>
        hU.2.2.2 a b (ha.imp_left hs) (hb.imp_left hs)⟩
    refine CallLog.next_cut_released (r := r) (I := fun U R _ =>
        Voting r (r.2.ownKey v) (r.2.cutTime (i + 1)) False (Released r v i) R U)
      ⟨⟨hk, h0, hle, nofun⟩, hvoted, hdis'⟩ (fun t he => ?_) (fun o t he => ?_) fun t he => ?_ <;>
      obtain rfl : r.2.cutTime (i + 1) = t := evtTime_of_getElem he
    · refine weaken (tick := True) ?_
      have clocked : Voting r (r.2.ownKey v) (r.2.cutTime (i + 1)) True (Released r v i) ([] ++ [])
          ((protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st (r.2.cutTime (i + 1))
            (mempool r.2.inbox v (r.2.cutTime (i + 1)))) :=
        ⟨⟨hk, hpos, le_rfl, fun _ => rfl⟩, ⟨hvoted.1, hvoted.2.1.trans hslot, hvoted.2.2⟩, hdis'⟩
      by_cases ha : r.1.awake v (r.2.cutTime (i + 1)) = true
      · exact (ind True).tick ha (fun d hd => ⟨duties_at (.inl hd), fun _ _ => trivial⟩) clocked
      · dsimp only
        rw [CallLog.tickLog_of_asleep ha]
        exact clocked
    · refine weaken ((ind False).deliver (fun d hd => ⟨duties_at (.inr hd), fun u hu => ?_⟩)
        ⟨⟨hk, h0, hle, nofun⟩, hvoted, hdis'⟩)
      subst hu
      change Duty.tick u ∈ [Duty.receive _, Duty.release] at hd
      simp at hd
    · exact ⟨⟨hk, hpos, le_rfl, nofun⟩, ⟨hvoted.1, hvoted.2.1.trans hslot, nofun⟩, hdis'.1,
        fun a b ha hb => hdis'.2 a b (.inl (ha.resolve_right nofun))
          (.inl (hb.resolve_right nofun))⟩

set_option linter.unusedVariables false in
/-- A released HEAD is accounted for by its sender's durable preparation guard at
every later cut, including after a restart. No converse about signing is needed. -/
theorem released_head_le_voted (hv : (epbsSystem ep V).Valid r) {v : V} {i j : Nat}
    (hi : i ≤ r.2.events.length) (hj : j < i) {t : Time} (hsend : r.2.SendsAt v j t)
    {o : Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt j) (a : HeadVote (Fintype.card V))
    (hm : o.msg = .data (.ac (.head a))) (ha : authentic o (.head a)) :
    (a.slot : Int) ≤ (r.2.stateBefore i v).st.node.ac.voted :=
  (vote_state r hv v hi).2.2.1 a (.inl ⟨j, hj, t, hsend, o, ho, hm⟩)

/-- The node's local clock never exceeds the cut time, and the preparation guard
and queued HEADs are consistent with that clock. -/
theorem key_time_queuedHeads (hv : (epbsSystem ep V).Valid r) (v : V) {i : Nat}
    (hi : i ≤ r.2.events.length) :
    let L := (r.2.stateBefore i v).st
    L.key = r.2.ownKey v ∧ 0 ≤ L.time ∧ L.time ≤ r.2.cutTime i ∧
      L.node.ac.voted ≤ (params L).slot L.time ∧ QueuedHeads L :=
  let ⟨⟨hk, h0, ht, _⟩, hg, _⟩ := vote_state r hv v hi
  ⟨hk, h0, ht, hg.2⟩

/-- **One HEAD per slot.** Two HEAD ballots that an honest node releases (at any of its ticks or
deliveries, across restarts) for the same slot are the same ballot: the node's preparation guard
only grows, and a HEAD is emitted only for a slot strictly above it, which it then reaches. -/
theorem released_heads_unique (hv : (epbsSystem ep V).Valid r) {v : V} {j j' : Nat}
    {t t' : Time} (hs : r.2.SendsAt v j t) (hs' : r.2.SendsAt v j' t')
    {o o' : Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt j) (ho' : o' ∈ r.2.releasesAt j')
    {a a' : HeadVote (Fintype.card V)} (hm : o.msg = .data (.ac (.head a)))
    (hm' : o'.msg = .data (.ac (.head a'))) (hslot : a.slot = a'.slot) : a = a' := by
  have hlt : ∀ {j t}, r.2.SendsAt v j t → j < r.2.events.length := by
    rintro j t (h | ⟨_, h⟩) <;> exact (List.getElem?_eq_some_iff.mp h).1
  exact (vote_state r hv v le_rfl).2.2.2 a a' (.inl (.inl ⟨j, hlt hs, t, hs, o, ho, hm⟩))
    (.inl (.inl ⟨j', hlt hs', t', hs', o', ho', hm'⟩)) hslot

end Engine

end Family

end Consensus.EpbsGoldilocks
