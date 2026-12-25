module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

/-! # Own HEAD provenance

An emitted HEAD is accounted for by the durable `voted` field before the wire
engine sees it. The field only advances when a handler takes a voting branch. -/

namespace Consensus.EpbsGoldilocks

namespace AC

/-- What a call of validator `self` in slot `s` does to the votes of `A`: it leaves the voting guard
or sets it to `s`, it pools only HEADs of slots up to `s`, it emits no envelope, and a HEAD that it
emits is of `self` and slot `s` and sets the guard. -/
private def VotedStep {sp : Goldilocks.AC.ACParams} (self : Fin sp.n) (s : Nat) (A : State sp.n)
    (out : State sp.n × List (Em sp)) : Prop :=
  (out.1.voted = A.voted ∨ out.1.voted = s) ∧
    (∀ e ∈ out.1.heads, e ∈ A.heads ∨ e.1.slot ≤ s) ∧
    ∀ e ∈ out.2, (∀ P, e.msg ≠ .envelope P) ∧
      ∀ a, e.msg = .head a → a.signer = self ∧ a.slot = s ∧ out.1.voted = s

private theorem votedStep_nil {sp : Goldilocks.AC.ACParams} (self : Fin sp.n) (s : Nat)
    {A U : State sp.n} (h : U.voted = A.voted) (hh : U.heads = A.heads) :
    VotedStep self s A (U, []) :=
  ⟨.inl h, fun _ he => .inl (hh ▸ he), List.forall_mem_nil _⟩

/-- The guard only rises, and stays within the slot of the call. -/
private theorem VotedStep.guard {sp : Goldilocks.AC.ACParams} {self : Fin sp.n} {s : Nat}
    {A : State sp.n} {out} (h : VotedStep self s A out) (hv : A.voted ≤ s) :
    A.voted ≤ out.1.voted ∧ out.1.voted ≤ s := by
  rcases h.1 with h | h <;> omega

/-- A receipt pools no HEAD of a later slot. -/
private theorem receive_heads {sp : Goldilocks.AC.ACParams} {A : State sp.n} {t : Time}
    {m : Message sp.n} {e} (he : e ∈ (receive sp A t m).heads) :
    e ∈ A.heads ∨ e.1.slot ≤ sp.slot t := by
  cases m with
  | head a =>
    simp only [receive, Pool.receive] at he
    split at he
    · rename_i h
      rcases List.mem_cons.mp he with rfl | he
      exacts [.inr h.2.1, .inl he]
    · exact .inl he
  | envelope | bid => simp only [receive] at he; split at he <;> exact .inl he
  | ptc | observation => exact .inl he

private theorem tryHead_votedStep (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    VotedStep self (sp.slot t) A (tryHead sp A Φ t self) := by
  unfold tryHead
  dsimp only
  split
  · exact votedStep_nil self _ rfl rfl
  have hw : (walk sp A Φ t false).1.heads = A.heads := rfl
  generalize walk sp A Φ t false = w at hw
  obtain ⟨U, H, d⟩ := w
  split
  · exact votedStep_nil self _ rfl rfl
  split
  · exact ⟨.inr rfl, fun _ he => .inl (hw ▸ he), List.forall_mem_nil _⟩
  have hv {X : State sp.n} {m : Message sp.n} :
      (optimistic sp (receive sp X t m) Φ t).voted = X.voted := by
    rw [optimistic_voted, receive_voted]
  refine ⟨.inr hv, fun e he => ?_, List.forall_mem_singleton.mpr
    ⟨fun _ h => (by cases h), fun a ha => by cases ha; exact ⟨rfl, rfl, hv⟩⟩⟩
  rw [optimistic_heads] at he
  exact (receive_heads he).imp_left (hw ▸ ·)

/-- **What a call does to the votes** (`VotedStep`). -/
theorem step_votes (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (self : Fin sp.n) (c : (epbsAC sp).Call) :
    let out := (epbsAC sp).step self A Φ t c
    (out.1.voted = A.voted ∨ out.1.voted = sp.slot t) ∧
      (∀ e ∈ out.1.heads, e ∈ A.heads ∨ e.1.slot ≤ sp.slot t) ∧
      ∀ e ∈ out.2, (∀ P, e.msg ≠ .envelope P) ∧
        ∀ a, e.msg = .head a → a.signer = self ∧ a.slot = sp.slot t ∧ out.1.voted = sp.slot t := by
  classical
  change VotedStep self (sp.slot t) A ((epbsAC sp).step self A Φ t c)
  have head (U : State sp.n) (hv : U.voted = A.voted) (hh : ∀ e ∈ U.heads, e ∈ A.heads ∨
      e.1.slot ≤ sp.slot t) : VotedStep self (sp.slot t) A (tryHead sp U (eraseFrame Φ) t self) :=
    let ⟨h₁, h₂, h₃⟩ := tryHead_votedStep sp U (eraseFrame Φ) t self
    ⟨hv ▸ h₁, fun e he => (h₂ e he).elim (hh e) .inr, h₃⟩
  have quiet {U : State sp.n} (hv : U.voted = A.voted) (hh : U.heads = A.heads) :
      VotedStep self (sp.slot t) A (U, []) := votedStep_nil self _ hv hh
  cases c with
  | message m => exact head _ ((optimistic_voted ..).trans (receive_voted ..)) fun e he =>
      receive_heads (A := eraseState A) (optimistic_heads .. ▸ he)
  | block B => exact head _ ((optimistic_voted ..).trans (by split <;> rfl)) fun e he => .inl (by
      rw [optimistic_heads] at he; split at he <;> exact he)
  | toFG => exact quiet rfl rfl
  | restart => exact ⟨.inl rfl, fun _ he => (List.not_mem_nil he).elim, List.forall_mem_nil _⟩
  | proposal =>
    refine quiet (U := (proposal sp (eraseState A) (eraseFrame Φ) t).1) ?_ ?_ <;>
      (unfold proposal; dsimp only; split <;> rfl)
  | tick =>
    change VotedStep self _ _ (tick sp (eraseState A) (eraseFrame Φ) t self)
    unfold tick
    dsimp only
    split
    · exact quiet rfl rfl
    split
    · exact head _ rfl fun _ => .inl
    split
    · have hU : (if sp.slot t = 0 then eraseState A else
          regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).voted = A.voted ∧
          (if sp.slot t = 0 then eraseState A else
            regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).heads = A.heads := by
        split
        · exact ⟨rfl, rfl⟩
        · unfold regular record
          dsimp only
          split <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩
      generalize (if sp.slot t = 0 then eraseState A else
        regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at hU
      split
      · exact ⟨.inl hU.1, fun e he => .inl (hU.2 ▸ he), List.forall_mem_singleton.mpr
          ⟨fun _ h => (by cases h), fun a ha => by cases ha⟩⟩
      · exact quiet hU.1 hU.2
    · exact quiet rfl rfl

end AC

namespace Family

open Wire Model

variable {ep : EpbsParams} {p : Public}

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

/-- Publishing AC calls whose emissions are those of one voting step. -/
private theorem VotedAt.publish {L : Local ep p} {lo : Int} (h : VotedAt L lo)
    (o : Option (Object p.n))
    {r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))} {em}
    (hs : AC.VotedStep L.key ((params L).slot L.time) L.node.ac (r.1.ac, em))
    (hr : ∀ l, .ac l ∈ r.2 → l.emits = em) : VotedAt (publish L o r) lo := by
  have hv := hs.guard h.2.1
  refine ⟨h.1.trans hv.1, hv.2, fun c hc a ha => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact (h.2.2 c hc a ha).imp_right (·.trans hv.1)
  obtain ⟨cut, hcut, hc⟩ := List.mem_flatMap.mp hc
  cases cut with
  | fg _ => cases hc
  | ac l =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h₁, h₂, h₃⟩ := (hs.2.2 e (hr l hcut ▸ he)).2 a (by injection ha with ha; injection ha)
    exact ⟨h₁, (Int.ofNat_le.mpr h₂.le).trans h₃.ge⟩

/-- Handling an object may prepare a vote, but cannot undo preparation; a builder release queues no
HEAD. -/
private theorem voted_inv (lo : Int) :
    LocalInv (ep := ep) (p := p) AnyObj fun L => VotedAt L lo where
  pending _ _ _ := trivial
  step {L _ _} s h := by
    cases s with
    | message o m =>
      exact h.publish o (AC.step_votes (params L) L.node.ac (Goldilocks.Node.frame L.node)
        L.time L.key (.message m)) fun _ hl => by cases List.mem_singleton.mp hl; rfl
    | block o ds B d _ _ _ _ hs =>
      have h : VotedAt (declared L d) lo := h
      rcases CallLog.onBlock_cases (S := declared L d) hs with ⟨-, he⟩ | ⟨fg, -, he⟩ <;> rw [he]
      · exact h.publish (em := []) (some o) (AC.votedStep_nil _ _ rfl rfl) fun _ hl => by
          cases List.mem_singleton.mp hl
      · refine h.publish (some o) (AC.step_votes (params L) (declared L d).node.ac
          (Goldilocks.Node.frame { L.node with fg := fg }) L.time L.key (.block B)) ?_
        intro l hl
        cases List.mem_singleton.mp ((List.mem_cons.mp hl).resolve_left nofun)
        rfl
    | envelope e =>
      refine ⟨h.1, h.2.1, fun c hc a ha =>
        (List.mem_append.mp hc).elim (h.2.2 c · a ha) fun hc => ?_⟩
      cases List.mem_singleton.mp hc
      cases ha
    | _ => exact h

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
  (voted_inv _).recordAny ⟨le_rfl, hv, h⟩

/-- A duty that handles no object sends no HEAD. -/
private theorem own_noHead (L : Local ep p) {d : Duty} (hd : OwnDuty d) (a : HeadVote p.n) :
    ∀ c ∈ (Family.act L d).2, c.1 ≠ .data (.ac (.head a)) := by
  classical
  intro c hc ha
  rcases hd with ⟨s, rfl⟩ | ⟨s, rfl⟩ | rfl <;> unfold Family.act at hc <;> dsimp only at hc <;>
    (repeat' split at hc) <;> simp only [List.not_mem_nil, List.mem_singleton] at hc <;>
    subst hc <;> cases ha

/-- A clock-aligned duty preserves preparation and accounts for its HEAD candidates. -/
theorem VotedAt.act {L : Local ep p} {lo : Int} (h : VotedAt L lo) (d : Duty)
    (ht : ∀ t, d = .receive t → (params L).slot L.time ≤ (params L).slot t)
    (htick : ∀ t, d = .tick t → t = L.time) :
    let U := Family.act L d
    VotedAt U.1 lo ∧ ∀ c ∈ U.2, ∀ a : HeadVote p.n,
      c.1 = .data (.ac (.head a)) → (a.slot : Int) ≤ U.1.node.ac.voted := by
  let J (U : Local ep p) := (∀ t, d = .tick t → t = U.time) ∧ VotedAt U lo
  have inv : LocalInv AnyObj J := ⟨fun {U W _} s hU => ⟨fun t hd => (hU.1 t hd).trans
    ((time_inv U.time).step s.any rfl).symm, (voted_inv lo).step s hU.2⟩, fun _ _ _ => trivial⟩
  have own {U W ℓ} (s : OwnStep U W d ℓ) (hU : J U) : J W := by
    cases s with
    | tick t =>
      obtain rfl := hU.1 t rfl
      exact ⟨hU.1, hU.2.publish none (AC.step_votes (params U) U.node.ac
        (Goldilocks.Node.frame U.node) U.time U.key .tick) fun _ hl => by
          cases List.mem_singleton.mp hl; rfl⟩
    | proposal =>
      have hv := AC.VotedStep.guard (AC.step_votes (params U) U.node.ac
        (Goldilocks.Node.frame U.node) U.time U.key .proposal) hU.2.2.1
      exact ⟨nofun, hU.2.1.trans hv.1, hv.2, fun c hc a ha =>
        (hU.2.2.2 c hc a ha).imp_right (·.trans hv.1)⟩
    | _ => exact hU
  rcases inv.act ⟨htick, h⟩ d own (fun t hd => ⟨⟨by subst hd; nofun, h.1,
    h.2.1.trans (Int.ofNat_le.mpr (ht t hd)), h.2.2⟩, fun _ _ _ _ => trivial⟩) with
    ⟨U, ⟨-, hU⟩, he⟩ | ⟨hd, -, hU⟩
  · dsimp only
    rw [he]
    refine ⟨⟨hU.1, hU.2.1, nofun⟩, fun c hc a ha => (hU.2.2 c ?_ a ha).2⟩
    obtain ⟨m, cs⟩ := c
    cases ha
    exact mem_outbox_of_mem_drain hc
  · exact ⟨hU, fun c hc a ha => (own_noHead L hd a c hc ha).elim⟩

/-- `a` is the ballot of a HEAD object among `os`. -/
private def RelHead (os : List (Object p.n)) (a : HeadVote p.n) : Prop :=
  ∃ o ∈ os, o.msg = .data (.ac (.head a))

section Engine

variable {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

/-- The ballots of the HEADs that `v` released before cut `i`. -/
private def Released (v : V) (i : Nat) (a : HeadVote (Fintype.card V)) : Prop :=
  ∃ j < i, ∃ t, r.2.SendsAt v j t ∧ RelHead (r.2.releasesAt j) a

/-- During an event at `t`, with the objects `os` released or about to be: the clock is at most `t`,
and at `t` in a tick, and the guard is at least `lo` and the slots of the HEADs in `os`. -/
private def Voting (k : Fin (pubOf r.1).n) (t : Time) (tick : Prop) (lo : Int)
    (os : List (Object (pubOf r.1).n)) (L : Local ep (pubOf r.1)) : Prop :=
  (L.key = k ∧ 0 ≤ L.time ∧ L.time ≤ t ∧ (tick → L.time = t)) ∧ VotedAt L lo ∧
    ∀ a, RelHead os a → (a.slot : Int) ≤ L.node.ac.voted

private theorem voting_eventInd (v : V) (nd : Model.Node (protoOf (epbsFamily ep) r.1)) {t : Time}
    (h0 : 0 ≤ t) (k) (tick : Prop) (lo : Int) :
    CallLog.EventInd r.2 v (fun d => DutyAt t d ∧ ∀ u, d = .tick u → tick) nd fun nd R _ cs =>
      Voting r k t tick lo (R ++ cs) nd.st where
  record nd R _ c cs d h := by
    erw [CallLog.recordOwnLog_state, List.append_assoc]
    let ds := digests (P := protoOf (epbsFamily ep) r.1) r.2.hash c
    have hk := recordOwn_key_time nd.st c ds
    have hU := recordOwn_queuedHeads h.2.1.2.2 h.2.1.2.1 c ds
    refine ⟨?_, ⟨h.2.1.1.trans hU.1, hU.2⟩, fun a ha => (h.2.2 a ha).trans hU.1⟩
    rw [show Local.key _ = _ from congrArg Prod.fst hk,
      show Local.time _ = _ from congrArg Prod.snd hk]
    exact h.1
  skip nd R _ c cs _ h := ⟨h.1, h.2.1, fun a ⟨o, ho, ha⟩ => h.2.2 a ⟨o, List.append_subset.mpr
    ⟨List.subset_append_left _ _,
      fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ h)⟩ ho, ha⟩⟩
  act nd R _ d hd h := by
    erw [CallLog.actLog_state]
    obtain ⟨⟨hk, hpos, hle, htick⟩, hv, hsent⟩ := h
    have hkt := act_key_time nd.st d
    obtain ⟨hU, hnew⟩ := VotedAt.act ⟨le_refl nd.st.node.ac.voted, hv.2⟩ d
      (fun u hu => hd.1 u (.inr hu) ▸ params_slot_mono _ hle)
      fun u hu => (hd.1 u (.inl hu)).trans (htick (hd.2 u hu)).symm
    refine ⟨?_, ⟨hv.1.trans hU.1, hU.2⟩, fun a ⟨o, ho, ha⟩ => ?_⟩
    · rw [show Local.key _ = _ from congrArg Prod.fst hkt,
        show Local.time _ = _ from congrArg Prod.snd hkt]
      cases d with
      | receive u => obtain rfl := hd.1 u (.inr rfl); exact ⟨hk, h0, le_rfl, fun _ => rfl⟩
      | _ => exact ⟨hk, hpos, hle, htick⟩
    · rcases List.mem_append.mp ho with ho | ho
      · exact (hsent a ⟨o, List.mem_append_left _ ho, ha⟩).trans hU.1
      · obtain ⟨m, parts, hm, -, -, rfl⟩ := r.2.mem_signedCandidate_msgs.mp ho
        exact hnew (m, parts) hm a ha
  gossip nd R _ t h := by
    refine ⟨h.1, h.2.1, fun a ⟨o, ho, ha⟩ => h.2.2 a ⟨o, ?_, ha⟩⟩
    refine (List.mem_append.mp ho).elim (List.mem_append_left _) fun ho => ?_
    obtain ⟨mc, hc, rfl⟩ := mem_gossipCandidates.mp ho
    change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hc
    split at hc
    · cases hc
    · cases List.mem_singleton.mp hc
      cases ha

private theorem vote_state (hv : (epbsSystem ep V).Valid r) (v : V) {i : Nat}
    (hi : i ≤ r.2.events.length) :
    let L := (r.2.stateBefore i v).st
    Voting r (r.2.ownKey v) (r.2.cutTime i) False (-1) [] L ∧
      ∀ a, Released r v i a → (a.slot : Int) ≤ L.node.ac.voted := by
  induction i with
  | zero =>
    exact ⟨⟨⟨rfl, le_rfl, le_rfl, nofun⟩, ⟨le_rfl, (by omega : (-1 : Int) ≤ (0 : Nat)).trans
      (Int.ofNat_le.mpr (Nat.zero_le _)), nofun⟩, by simp [RelHead]⟩, by simp [Released]⟩
  | succ i ih =>
    obtain ⟨⟨⟨hk, h0, htime, -⟩, hvoted, -⟩, hrel⟩ := ih (Nat.le_of_succ_le hi)
    let lo := (r.2.stateBefore i v).st.node.ac.voted
    have hle : (r.2.stateBefore i v).st.time ≤ r.2.cutTime (i + 1) := htime.trans
      (((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono i (i + 1)
        (Nat.le_succ i) hi)
    have hpos := h0.trans hle
    have hslot := Int.ofNat_le.mpr (params_slot_mono (r.2.stateBefore i v).st hle)
    have ind (tick : Prop) := voting_eventInd r v (r.2.stateBefore i v) hpos (r.2.ownKey v) tick lo
    have weaken {tick : Prop} {R : List (Object (pubOf r.1).n)} {U : Local ep (pubOf r.1)}
        (hU : Voting r (r.2.ownKey v) (r.2.cutTime (i + 1)) tick lo (R ++ []) U) :
        Voting r (r.2.ownKey v) (r.2.cutTime (i + 1)) False lo R U :=
      List.append_nil R ▸ ⟨⟨hU.1.1, hU.1.2.1, hU.1.2.2.1, nofun⟩, hU.2⟩
    have none {U : Local ep (pubOf r.1)} (a) (ha : RelHead (p := pubOf r.1) [] a) :
        (a.slot : Int) ≤ U.node.ac.voted := (List.not_mem_nil ha.choose_spec.1).elim
    suffices ∃ R, Voting r (r.2.ownKey v) (r.2.cutTime (i + 1)) False lo R
        (r.2.stateBefore (i + 1) v).st ∧ ∀ t, r.2.SendsAt v i t → r.2.releasesAt i = R by
      obtain ⟨R, hU, hR⟩ := this
      refine ⟨⟨hU.1, ⟨hvoted.1.trans hU.2.1.1, hU.2.1.2⟩, none⟩, ?_⟩
      rintro a ⟨j, hj, t, hs, ha⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact (hrel a ⟨j, hj, t, hs, ha⟩).trans hU.2.1.1
      · exact hU.2.2 a (hR t hs ▸ ha)
    refine CallLog.next_cut_released (r := r) (I := fun U R _ =>
        Voting r (r.2.ownKey v) (r.2.cutTime (i + 1)) False lo R U)
      ⟨⟨hk, h0, hle, nofun⟩, ⟨le_rfl, hvoted.2⟩, none⟩ (fun t he => ?_) (fun o t he => ?_)
      fun t he => ?_ <;> obtain rfl : r.2.cutTime (i + 1) = t := evtTime_of_getElem he
    · refine weaken (tick := True) ?_
      have clocked : Voting r (r.2.ownKey v) (r.2.cutTime (i + 1)) True lo ([] ++ [])
          ((protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st (r.2.cutTime (i + 1))
            (mempool r.2.inbox v (r.2.cutTime (i + 1)))) :=
        ⟨⟨hk, hpos, le_rfl, fun _ => rfl⟩, ⟨le_rfl, hvoted.2.1.trans hslot, hvoted.2.2⟩, none⟩
      by_cases ha : r.1.awake v (r.2.cutTime (i + 1)) = true
      · exact (ind True).tick ha (fun d hd => ⟨duties_at (.inl hd), fun _ _ => trivial⟩) clocked
      · dsimp only
        rw [CallLog.tickLog_of_asleep ha]
        exact clocked
    · refine weaken ((ind False).deliver (fun d hd => ⟨duties_at (.inr hd), fun u hu => ?_⟩)
        ⟨⟨hk, h0, hle, nofun⟩, ⟨le_rfl, hvoted.2⟩, none⟩)
      subst hu
      change Duty.tick u ∈ [Duty.receive _, Duty.release] at hd
      simp at hd
    · exact ⟨⟨hk, hpos, le_rfl, nofun⟩, ⟨le_rfl, hvoted.2.1.trans hslot, nofun⟩, none⟩

-- The proof does not need the signature `ha`; the statement keeps it because other files give it.
set_option linter.unusedVariables false in
/-- A released HEAD is accounted for by its sender's durable preparation guard at
every later cut, including after a restart. No converse about signing is needed. -/
theorem released_head_le_voted (hv : (epbsSystem ep V).Valid r) {v : V} {i j : Nat}
    (hi : i ≤ r.2.events.length) (hj : j < i) {t : Time} (hsend : r.2.SendsAt v j t)
    {o : Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt j) (a : HeadVote (Fintype.card V))
    (hm : o.msg = .data (.ac (.head a))) (ha : authentic o (.head a)) :
    (a.slot : Int) ≤ (r.2.stateBefore i v).st.node.ac.voted :=
  (vote_state r hv v hi).2 a ⟨j, hj, t, hsend, o, ho, hm⟩

/-- The node's local clock never exceeds the cut time, and the preparation guard
and queued HEADs are consistent with that clock. -/
theorem key_time_queuedHeads (hv : (epbsSystem ep V).Valid r) (v : V) {i : Nat}
    (hi : i ≤ r.2.events.length) :
    let L := (r.2.stateBefore i v).st
    L.key = r.2.ownKey v ∧ 0 ≤ L.time ∧ L.time ≤ r.2.cutTime i ∧
      L.node.ac.voted ≤ (params L).slot L.time ∧ QueuedHeads L :=
  let ⟨⟨⟨hk, h0, ht, _⟩, hg, _⟩, _⟩ := vote_state r hv v hi
  ⟨hk, h0, ht, hg.2⟩

end Engine

end Family

end Consensus.EpbsGoldilocks
