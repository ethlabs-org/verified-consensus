module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.MergedSplit
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd

/-! # The walk recorded by a proposal duty -/

public section

namespace Consensus.EpbsGoldilocks

private theorem domain_of_root {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {x : Node} (hs : x.status = .full) (h : AC.domain sp A Φ Φ.tree ⟨x.root, .full⟩) :
    AC.domain sp A Φ Φ.tree x := by
  obtain ⟨r, _⟩ := x
  cases hs
  exact h

private theorem anchor_full_in_domain {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (hs : (AC.anchor sp A Φ t).status = .full) :
    AC.domain sp A Φ Φ.tree (AC.anchor sp A Φ t) := by
  classical
  unfold AC.anchor at hs ⊢
  cases he : Confirmation.deepest Φ (fun x => ∃ l ∈ AC.live sp A Φ t, l.target = x) with
  | none => rw [he] at hs; cases hs
  | some x =>
    obtain ⟨l, hl, rfl⟩ := Confirmation.deepest_mem he
    unfold AC.live at hl
    obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hl
    split at hk
    · cases hdeep : Confirmation.deepest Φ
          (fun x => AC.domain sp A Φ Φ.tree x ∧ Extends Φ x k.target) with
      | none => rw [hdeep] at hk; cases hk
      | some x =>
        rw [hdeep] at hk
        have h := Option.some.inj hk
        rw [← h]
        exact (Confirmation.deepest_mem hdeep).1
    · cases hk

/-- A walk that starts at a FULL anchor starts in the domain. -/
private theorem anchor_beacon_in_domain {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (hs : (AC.anchor sp A Φ t).status = .full) :
    AC.domain sp A Φ Φ.tree ⟨(AC.beacon sp Φ (AC.anchor sp A Φ t)).root, .full⟩ := by
  obtain ⟨B, hB, hr, h⟩ := anchor_full_in_domain A Φ t hs
  rw [(AC.beacon_spec sp Φ ⟨B, hB.1, hr⟩).2, ← hs]
  exact ⟨B, hB, hr, h⟩

/-- Like a chosen FULL split, a FULL starting lock is in the domain of the output walk. -/
theorem outputHead_full_in_domain (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (h : (AC.outputHead sp A Φ t).status = .full) :
    AC.domain sp A Φ Φ.tree (AC.outputHead sp A Φ t) := by
  refine domain_of_root h ?_
  unfold AC.outputHead at h ⊢
  exact AC.headWalk_full (fun r => AC.domain sp A Φ Φ.tree ⟨r, .full⟩) (fun _ h => h) _ _ _
    (anchor_beacon_in_domain A Φ t) h

/-- A proposal only returns FULL at a node inside its domain, including when the
walk starts from a projected FULL lock rather than taking a status split. -/
theorem proposal_full_in_domain (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (h : (AC.walk sp A Φ t true).2.1.status = .full) :
    AC.domain sp A Φ Φ.tree (AC.walk sp A Φ t true).2.1 := by
  refine domain_of_root h ?_
  unfold AC.walk at h ⊢
  exact AC.headWalk_full (fun r => AC.domain sp A Φ Φ.tree ⟨r, .full⟩)
    (fun _ h => h.1.elim (fun h => h.1) fun h => h.2.2.2) _ _ _
    (anchor_beacon_in_domain (AC.unlock sp A Φ t _) Φ t) h

/-- The recorded proposer tally uses the full frame tree, without a receipt cutoff. -/
theorem proposer_tally_domain (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) {q : Tally sp.n}
    (hq : (AC.walk sp A Φ t true).1.tallies = q :: A.tallies) :
    q.frame = Φ ∧ ∀ a dom, q.walkDomain = some (a,dom) →
      ∀ x, dom x → AC.domain sp A Φ Φ.tree x := by
  classical
  unfold AC.walk at hq
  have he := (List.cons.inj hq).1
  subst q
  refine ⟨rfl, ?_⟩
  intro a dom h x hx
  have hd := congrArg Prod.snd (Option.some.inj h)
  change _ = dom at hd
  rw [← hd] at hx
  exact hx.1.elim (fun h => h.1) (fun h => h.2.2.2)

/-- A FULL header identifies a parent in the exact domain of its proposer walk. -/
theorem full_header_parent_domain {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {B C : Beacon sp.n}
    (unique : ∀ D ∈ Φ.tree, ∀ E ∈ Φ.tree, D.root = E.root → D = E)
    (hparent : C.parent = some (AC.walk sp A Φ t true).2.2.head.root)
    (hheader : C.acPayload.parentPayload =
      (if (AC.walk sp A Φ t true).2.1.status = .full then
        some (AC.walk sp A Φ t true).2.2.head.acPayload.bid.digest else none))
    (hbind : ChildBinds B C .full) : AC.domain sp A Φ Φ.tree ⟨B.root, .full⟩ := by
  classical
  let w := AC.walk sp A Φ t true
  have hs : w.2.1.status = .full := by
    by_contra hn
    rw [show (AC.walk sp A Φ t true).2.1.status = w.2.1.status from rfl, ite_eq_right hn] at hheader
    have h := hbind.2.2
    rw [hheader] at h
    cases h
  obtain ⟨D, hm, hr, hrest⟩ := proposal_full_in_domain sp A Φ t hs
  have hw : w.2.2.head = D := AC.beacon_eq_of_mem unique hm.1 hr
  change C.parent = some w.2.2.head.root at hparent
  rw [hw] at hparent
  exact ⟨D, hm, Option.some.inj (hparent.symm.trans hbind.1), hs ▸ hrest⟩

section Local

variable {ep : EpbsParams} {p : Model.Public}

/-- Unlike the backing wire hash, local frame uniqueness follows just from the FG
store being keyed by root, even after erasing payment evidence. -/
theorem erased_frame_root_unique (L : Family.Local ep p) :
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, B.root = C.root → B = C := by
  intro Φ B hB C hC hr
  obtain ⟨B', hB', rfl⟩ := hB
  obtain ⟨C', hC', rfl⟩ := hC
  change B'.root = C'.root at hr
  change L.node.fg.blocks B'.root = some B' ∧ _ at hB'
  change L.node.fg.blocks C'.root = some C' ∧ _ at hC'
  rw [hr] at hB'
  exact congrArg eraseBlock (Option.some.inj (hB'.1.symm.trans hC'.1))

/-- A ready payload stays ready while envelopes and payload stamps grow. -/
theorem ready_mono {n : Nat} {A U : State n} {B : Beacon n}
    (he : A.envelopes ⊆ U.envelopes) (ho : A.observations ⊆ U.observations)
    (h : ReadyPayload B A.holds A.sampled id) : ReadyPayload B U.holds U.sampled id :=
  let ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := h
  ⟨P, ⟨u, he hu⟩, hb, ⟨w, ho hw⟩⟩

/-- Readiness stores an observation of the exact slot, root, and payload digest. -/
theorem sample_of_ready {n : Nat} {B : Beacon n} {A : State n}
    (h : ReadyPayload B A.holds A.sampled id) : ∃ t, (payloadId B, t) ∈ A.observations := by
  obtain ⟨P, _, hP, t, ht⟩ := h
  obtain ⟨_, hs, hr, hp⟩ := hP
  exact ⟨t, by simpa only [payloadId, ← hs, ← hr, ← hp, id_eq] using ht⟩

/-- A duty never drops a payload observation. -/
theorem observations_act (L : Family.Local ep p) (d : Duty) :
    L.node.ac.observations ⊆ (Family.act L d).1.node.ac.observations := by
  have h := receipts_act L d
  cases d <;> exact h.2.2.2.1

/-- `U` has the input of `A`, and its tallies extend those of `A` by none of a proposer. -/
private def Quiet {n : Nat} (A U : State n) : Prop :=
  U.input = A.input ∧ ∃ qs, U.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.kind ≠ .proposer

private theorem Quiet.refl {n : Nat} (A : State n) : Quiet A A := ⟨rfl, [], rfl, by simp⟩

private theorem Quiet.trans {n : Nat} {A U W : State n} (h : Quiet A U) (h' : Quiet U W) :
    Quiet A W := by
  obtain ⟨hi, xs, hx, hxs⟩ := h
  obtain ⟨hi', ys, hy, hys⟩ := h'
  exact ⟨hi'.trans hi, ys ++ xs, by rw [hy, hx, List.append_assoc], fun q hq =>
    (List.mem_append.mp hq).elim (hys q) (hxs q)⟩

private theorem Quiet.record {sp : Goldilocks.AC.ACParams} {A U : State sp.n} (h : Quiet A U)
    (Φ : Frame sp.n) (x : Node) : Quiet A (AC.record sp U Φ x) := by
  unfold AC.record; split <;> exact h

private theorem quiet_receive (sp : Goldilocks.AC.ACParams) (A : State sp.n) (t : Time)
    (m : Message sp.n) : Quiet A (AC.receive sp A t m) := by
  refine ⟨?_, [], AC.receive_tallies sp A t m, by simp⟩
  cases m <;> simp only [AC.receive] <;> (try split) <;> rfl

private theorem quiet_optimistic (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : Quiet A (AC.optimistic sp A Φ t) := by
  unfold AC.optimistic
  dsimp only
  split <;> split_ifs <;> (try refine Quiet.record ?_ _ _) <;> first
    | exact ⟨rfl, [], rfl, by simp⟩
    | exact ⟨rfl, [_], rfl, by simp⟩

private theorem quiet_tryHead (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) : Quiet A (AC.tryHead sp A Φ t k).1 := by
  simp only [AC.tryHead]
  split
  · exact .refl A
  split
  · exact .refl A
  split
  · exact ⟨rfl, [_], rfl, by simp⟩
  · refine Quiet.trans ?_ ((quiet_receive sp _ t _).trans (quiet_optimistic sp _ Φ t))
    exact ⟨rfl, [_], rfl, by simp⟩

/-- Only a proposal call adds a proposer tally, and no call changes the input. -/
private theorem quiet_step (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (c : (epbsAC sp).Call) (hc : c ≠ .proposal) :
    Quiet A ((epbsAC sp).step k A Φ t c).1 := by
  classical
  have head {U : State sp.n} (h : Quiet A U) : Quiet A
      (AC.tryHead sp (AC.optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t k).1 :=
    h.trans ((quiet_optimistic ..).trans (quiet_tryHead ..))
  cases c with
  | message m => exact head (quiet_receive sp (eraseState A) t m)
  | block B => exact head (by split <;> exact .refl A)
  | proposal => exact (hc rfl).elim
  | toFG => exact .refl A
  | restart => exact .refl A
  | tick =>
    change Quiet A (AC.tick sp (eraseState A) (eraseFrame Φ) t k).1
    unfold AC.tick
    dsimp only
    split
    · exact .refl A
    split
    · exact quiet_tryHead sp (eraseState A) _ t k
    split
    · have hU : Quiet A (if sp.slot t = 0 then eraseState A else
          AC.regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) := by
        split
        · exact .refl A
        · unfold AC.regular
          dsimp only
          split <;> (try split_ifs) <;> (try refine Quiet.record ?_ _ _) <;>
            exact ⟨rfl, [_], rfl, by simp⟩
      generalize (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at hU
      split
      · exact hU.trans ⟨rfl, [_], rfl, by simp⟩
      · exact hU
    · exact .refl A

private theorem quiet_onBlock {L : Family.Local ep p} {B : Beacon p.n}
    (hs : ¬ (Family.params L).slot L.time < B.slot) :
    Quiet L.node.ac (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac := by
  rcases CallLog.onBlock_cases hs with ⟨-, he⟩ | ⟨fg, -, he⟩ <;> rw [he]
  · exact .refl _
  · exact quiet_step (Family.params L) L.node.ac _ _ L.key (.block B) nofun

/-- From `L` to `U`, within a tick or outside one, no proposal is made. -/
private def QuietFrom (L U : Family.Local ep p) : Prop :=
  U.atTick = L.atTick ∧ Quiet L.node.ac U.node.ac

private theorem quiet_inv (L : Family.Local ep p) : LocalInv AnyObj (QuietFrom L) where
  pending _ _ _ := trivial
  step {U _ _} s h := by
    refine ⟨by cases s <;> exact h.1, ?_⟩
    cases s with
    | message o m =>
      exact h.2.trans (quiet_step (Family.params U) U.node.ac _ _ U.key (.message m) nofun)
    | block o ds B d _ _ _ _ hs => exact h.2.trans (quiet_onBlock (L := Family.declared U d) hs)
    | _ => exact h.2

private theorem QuietFrom.act {L U : Family.Local ep p} (h : QuietFrom L U) {d : Duty}
    (hd : ∀ s, d ≠ .propose s) : QuietFrom L (Family.act U d).1 := by
  have own {U W ℓ} (s : OwnStep U W d ℓ) (hU : QuietFrom L U) : QuietFrom L W := by
    refine ⟨by cases s <;> exact hU.1, ?_⟩
    cases s with
    | proposal s => exact (hd s rfl).elim
    | tick t => exact hU.2.trans (quiet_step (Family.params U) U.node.ac _ t U.key .tick nofun)
    | toFG => exact hU.2.trans (quiet_step (Family.params U) U.node.ac _ U.time U.key .toFG nofun)
    | _ => exact hU.2
  rcases (quiet_inv L).act h d own fun _ _ => ⟨h, fun _ _ _ _ => trivial⟩ with
    ⟨W, hW, he⟩ | ⟨-, hW⟩
  · rw [he]; exact hW
  · exact hW

private def NoItems (L : Family.Local ep p) : Prop :=
  ∀ i cs, (Model.Msg.item i,cs) ∉ L.outbox

private theorem noItems_transition {L : Family.Local ep p} (h : NoItems L) (r) :
    NoItems (Family.transition L r) := by
  intro i cs hi
  simp only [Family.transition, List.mem_append, List.mem_flatMap] at hi
  rcases hi with hi | ⟨c, _, hi⟩
  · exact h i cs hi
  cases c with
  | fg _ => cases hi
  | ac l =>
    obtain ⟨_, _, he⟩ := List.mem_map.mp hi
    cases he

private theorem noItems_inv : DutyInv (ep := ep) (p := p) AnyObj NoItems :=
  .of_queues (fun _ _ _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ h => h) (fun _ r _ h => noItems_transition h r)
    (fun _ h i cs hi => h i cs (by simpa using hi)) fun _ _ _ => trivial

private theorem noItems_act {L : Family.Local ep p} (h : NoItems L) {d : Duty}
    (hd : ∀ s, d ≠ .propose s) (i) (cs) : (Model.Msg.item i, cs) ∉ (Family.act L d).2 := by
  classical
  rcases noItems_inv.act h d fun _ _ => ⟨h, fun _ _ _ _ => trivial⟩ with
    ⟨U, hU, he⟩ | ⟨⟨s, rfl⟩ | ⟨s, rfl⟩ | rfl, -⟩
  · rw [he]
    exact fun hi => (List.mem_append.mp hi).elim (hU i cs) Family.not_mem_forwards_item
  · exact (hd s rfl).elim
  all_goals
    unfold Family.act
    dsimp only
    repeat' split
  all_goals simp

end Local

section Run

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

private noncomputable abbrev Proto (ep : EpbsParams) (E : Env V) := protoOf (epbsFamily ep) E

omit [DecidableEq V] in
/-- No candidate item is queued at any cut. -/
private theorem noItems_run (ρ : Run (epbsFamily ep) E) (v : V) :
    RunInv ρ v AnyObj (NoItems (ep := ep) (p := pubOf E)) where
  toDutyInv := noItems_inv
  digests _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain _ _ _ := List.not_mem_nil
  receive_start _ h := h
  clock _ _ h := h
  deliver _ h := h
  restart _ _ _ _ := List.not_mem_nil

omit [DecidableEq V] in
private theorem noItem_duties (ρ : Run (epbsFamily ep) E) (v : V)
    (nd : Model.Node (Proto ep E)) {ds : List (Proto ep E).Duty} (h : NoItems nd.st)
    (hd : ∀ d ∈ ds, ∀ s, d ≠ Duty.propose s) {o : Wire.Object (Fintype.card V)}
    (ho : o ∈ (ρ.runDuties v nd ds).2) (it : Wire.Item (Fintype.card V)) :
    o.msg ≠ .item it := by
  induction ds generalizing nd with
  | nil => cases ho
  | cons d ds ih =>
    rw [ρ.runDuties_cons] at ho
    have htail : ∀ d ∈ ds, ∀ s, d ≠ Duty.propose s :=
      fun d hd' => hd d (List.mem_cons_of_mem _ hd')
    rw (config := {transparency := .default}) [ρ.dutyStep_msgs] at ho
    split at ho
    · rcases List.mem_append.mp ho with ho | ho
      · intro he
        have hc := releaseAll_subset (P := Proto ep E) ρ.hash (ρ.ownKey v) _ _ o ho
        obtain ⟨msg, cs, hm, _, _, rfl⟩ := (ρ.mem_signedMsgs (d := d)).mp hc
        change msg = .item it at he
        subst msg
        exact noItems_act h (hd d List.mem_cons_self) it cs hm
      · refine ih _ ((noItems_run ρ v).releaseAll _ _ (nd := ⟨_, nd.seen⟩) ?_) htail ho
        exact noItems_inv.act_state (fun _ _ _ _ => List.not_mem_nil) h d
          fun _ _ => ⟨h, fun _ _ _ _ => trivial⟩
    · exact ih nd h htail (by simpa using ho)

omit [DecidableEq V] in
private theorem QuietFrom.releaseAll (ρ : Run (epbsFamily ep) E) (v : V)
    {L : Family.Local ep (pubOf E)} {nd : Model.Node (Proto ep E)} (h : QuietFrom L nd.st)
    (cs : List (Wire.Object (Fintype.card V))) :
    QuietFrom L (Model.releaseAll (Proto ep E) ρ.hash (ρ.ownKey v) nd cs).1.st :=
  releaseAll_invariant (fun U : (Proto ep E).State => QuietFrom L U) _ _ _ _
    (fun _ _ _ _ hU => (quiet_inv L).recordAny hU) h

omit [DecidableEq V] in
private theorem QuietFrom.duties (ρ : Run (epbsFamily ep) E) (v : V)
    {L : Family.Local ep (pubOf E)} {nd : Model.Node (Proto ep E)} (h : QuietFrom L nd.st)
    {ds : List (Proto ep E).Duty} (hd : ∀ d ∈ ds, ∀ s, d ≠ Duty.propose s) :
    QuietFrom L (ρ.runDuties v nd ds).1.st :=
  ρ.runDuties_invariant (fun U => QuietFrom L U) v ds nd (fun _ d hm hU => hU.act (hd d hm))
    (fun _ _ _ _ hU => (quiet_inv L).recordAny hU) h

omit [DecidableEq V] in
private theorem proposal_act (L : Family.Local ep (pubOf E)) (s : Nat)
    (it : Wire.Item (Fintype.card V)) (cs : List (Wire.Object (Fintype.card V)))
    (hm : (Model.Msg.item it, cs) ∈ (Family.act L (.propose s)).2) :
    let sp := Family.params L
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    let w := AC.walk sp A Φ L.time true
    (Family.act L (.propose s)).1.node.ac.tallies = w.1.tallies ∧
    it.slot = s ∧ Wire.parentRoot ep.genesisRoot it.parent = w.2.2.head.root ∧
    it.header.parentPayload = (if w.2.1.status = .full then
      some w.2.2.head.acPayload.bid.digest else none) := by
  classical
  let a := AC.proposal (Family.params L) (eraseState L.node.ac)
    (eraseFrame (Goldilocks.Node.frame L.node)) L.time
  have hr : (Goldilocks.Node.acProposal L.node L.time).2.2 = a.2 := rfl
  have ha : (Goldilocks.Node.acProposal L.node L.time).1.ac = a.1 := rfl
  have hact : (Family.act L (.propose s)).1.node.ac = a.1 := by
    rw [← ha]
    simp only [Family.act]
    split <;> rfl
  simp only [Family.act, hr] at hm
  have hjoined : AC.joined (Family.params L) (eraseState L.node.ac) L.time := by
    by_contra hn
    have he : a.2 = none := by simp only [a, AC.proposal, hn, not_false_eq_true, ↓reduceIte]
    rw [he] at hm
    exact List.not_mem_nil hm
  dsimp only [a] at hm
  simp only [AC.proposal, hjoined, not_true_eq_false, ↓reduceIte,
    List.mem_singleton, Prod.mk.injEq, Model.Msg.item.injEq] at hm
  rcases hm with ⟨rfl, _⟩
  refine ⟨?_,rfl,FGProjection.Calls.parentRoot_parentRef _ _,rfl⟩
  have h : a.1.tallies = (AC.walk (Family.params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) L.time true).1.tallies := by
    simp only [a, AC.proposal, hjoined, not_true_eq_false, ↓reduceIte]
  exact (congrArg State.tallies hact).trans h

omit [DecidableEq V] in
private theorem duties_at_slot (s : Nat) (hs : 0 < s) :
    (Proto ep E).duties (4 * E.ΔAC * s) =
      [.tick (4 * E.ΔAC * s), .propose s, .receive (4 * E.ΔAC * s), .release, .attest, .retry] := by
  have hΔ : 0 < 4 * E.ΔAC := Int.mul_pos (by decide) E.ΔAC_pos
  have ht := Int.mul_pos hΔ (show 0 < (s : Int) by omega)
  have h₂ : (0 : Int) ≠ 2 * E.ΔAC := ne_of_lt (Int.mul_pos (by decide) E.ΔAC_pos)
  change [.tick (4 * E.ΔAC * s)] ++
      (if 4 * E.ΔAC * s > 0 ∧ (4 * E.ΔAC * s) % (4 * E.ΔAC) = 0 then
        [Duty.propose ((4 * E.ΔAC * s) / (4 * E.ΔAC)).toNat] else []) ++
      (if (4 * E.ΔAC * s) % (4 * E.ΔAC) = 2 * E.ΔAC then
        [Duty.offer (((4 * E.ΔAC * s) / (4 * E.ΔAC)).toNat + 1)] else []) ++ _ = _
  simp [Int.mul_emod_right, Int.mul_ediv_cancel_left _ hΔ.ne', ht, h₂]
  rfl

omit [DecidableEq V] in
private theorem noItem_gossip (ρ : Run (epbsFamily ep) E) (v : V)
    (nd : Model.Node (Proto ep E)) (t : Time) {o : Wire.Object (Fintype.card V)}
    (ho : o ∈ (releaseAll (Proto ep E) ρ.hash (ρ.ownKey v) nd
      (gossipCandidates (Proto ep E) nd.st t)).2) (it : Wire.Item (Fintype.card V)) :
    o.msg ≠ .item it := by
  have hc := releaseAll_subset (P := Proto ep E) ρ.hash (ρ.ownKey v) _ _ o ho
  change o ∈ gossipCandidates (Proto ep E) nd.st t at hc
  intro he
  obtain ⟨mc, hm, rfl⟩ := mem_gossipCandidates.mp hc
  change mc ∈ (if nd.st.relay.isEmpty then [] else
    [(Model.Msg.data Wire.Body.forwarded, nd.st.relay)] :
      List (Family.Candidate (Fintype.card V))) at hm
  split at hm
  · cases hm
  · obtain rfl := List.mem_singleton.mp hm
    cases he

/-- The duties of a slot-start tick after its `.tick` and `.propose` duties. -/
private theorem tail_no_propose (t : Time) :
    ∀ d ∈ ([.receive t, .release, .attest, .retry] : List Duty), ∀ s, d ≠ .propose s := by
  intro d hd s
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> exact nofun

omit [DecidableEq V] in
set_option backward.isDefEq.respectTransparency false in
/-- **The tick at the proposal time of slot `s > 0`** of an awake node: the `.tick` duty, the
`.propose s` duty, the other duties, and the gossip. -/
private theorem tick_at_slot (ρ : Run (epbsFamily ep) E) (v : V) (nd : Model.Node (Proto ep E))
    {s : Nat} (hpos : 0 < s) {t : Time} (ht : t = 4 * E.ΔAC * s) (hw : E.awake v t = true) :
    let pre : Model.Node (Proto ep E) := ⟨(Proto ep E).clock nd.st t (mempool ρ.inbox v t), nd.seen⟩
    let a := ρ.dutyStep v pre (.tick t)
    let b := ρ.dutyStep v a.1 (.propose s)
    let c := ρ.runDuties v b.1 [.receive t, .release, .attest, .retry]
    let g := releaseAll (Proto ep E) ρ.hash (ρ.ownKey v) c.1
      (gossipCandidates (Proto ep E) c.1.st t)
    ρ.tick nd v t = (g.1, a.2 ++ (b.2 ++ c.2) ++ g.2) := by
  subst ht
  intro pre a b c g
  rw [ρ.tick_of_awake nd v _ hw, duties_at_slot s hpos, ρ.runDuties_cons v pre (.tick _) _,
    ρ.runDuties_cons v a.1 (.propose s) _]

/-- A tick that releases an object is awake. -/
private theorem awake_of_releases {ρ : Run (epbsFamily ep) E} {i : Nat} {v : V} {t : Time}
    (htick : ρ.events[i]? = some (.tick v t)) {o : Wire.Object (Fintype.card V)}
    (ho : o ∈ ρ.releasesAt i) : E.awake v t = true := by
  cases h : E.awake v t
  · rw [show ρ.releasesAt i = (ρ.tick (ρ.stateBefore i v) v t).2 by
      simp only [Run.releasesAt, htick], ρ.tick_of_asleep _ v t h] at ho
    cases ho
  · rfl

set_option backward.isDefEq.respectTransparency false in
/-- An item released by a tick at the proposal time of slot `s > 0` is released by that tick's
`.propose s` duty, run after the clock and the `.tick` duty. -/
private theorem tick_item_proposal (ρ : Run (epbsFamily ep) E) {i : Nat} {v : V} {s : Nat}
    (hpos : 0 < s) (htick : ρ.events[i]? = some (.tick v (4 * E.ΔAC * s)))
    {o : Wire.Object (Fintype.card V)} (ho : o ∈ ρ.releasesAt i)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) :
    o ∈ (ρ.dutyStep v (ρ.dutyStep v ⟨(Proto ep E).clock (ρ.stateBefore i v).st
      (4 * E.ΔAC * s) (mempool ρ.inbox v (4 * E.ΔAC * s)), (ρ.stateBefore i v).seen⟩
      (.tick (4 * E.ΔAC * s))).1 (.propose s)).2 := by
  classical
  let t : Time := 4 * E.ΔAC * s
  let pre : Model.Node (Proto ep E) := ⟨(Proto ep E).clock (ρ.stateBefore i v).st t
    (mempool ρ.inbox v t), (ρ.stateBefore i v).seen⟩
  let a := ρ.dutyStep v pre (.tick t)
  let b := ρ.dutyStep v a.1 (.propose s)
  let c := ρ.runDuties v b.1 [.receive t, .release, .attest, .retry]
  have ho' : o ∈ a.2 ++ (b.2 ++ c.2) ++ (releaseAll (Proto ep E) ρ.hash (ρ.ownKey v) c.1
      (gossipCandidates (Proto ep E) c.1.st t)).2 := by
    have h : o ∈ (ρ.tick (ρ.stateBefore i v) v t).2 := by
      simpa only [Run.releasesAt, htick] using ho
    rwa [tick_at_slot ρ v _ hpos rfl (awake_of_releases htick ho)] at h
  have hNo : NoItems pre.st := (noItems_run ρ v).stateBefore (fun _ _ => List.not_mem_nil) i
  have step {nd : Model.Node (Proto ep E)} (h : NoItems nd.st) (d) :
      NoItems (ρ.dutyStep v nd d).1.st := by
    have h := (noItems_run ρ v).runDuties [d] h
    rwa [ρ.runDuties_cons v nd d [], ρ.runDuties_nil] at h
  have hb : NoItems b.1.st := step (nd := a.1) (step (nd := pre) hNo (.tick t)) (.propose s)
  have ha : o ∉ a.2 := fun ho' => by
    refine noItem_duties ρ v pre (ds := [.tick t]) hNo ?_ (o := o) ?_ it hm
    · intro e he s
      obtain rfl := List.mem_singleton.mp he
      exact nofun
    · rw [ρ.runDuties_cons v pre (.tick t) [], ρ.runDuties_nil, List.append_nil]; exact ho'
  change o ∈ b.2
  rcases List.mem_append.mp ho' with ho' | ho'
  · exact (List.mem_append.mp ((List.mem_append.mp ho').resolve_left ha)).resolve_right
      fun ho' => noItem_duties ρ v b.1 hb (tail_no_propose t) ho' it hm
  · exact (noItem_gossip ρ v c.1 t ho' it hm).elim

set_option backward.isDefEq.respectTransparency false in
/-- A released proposal carries the mempool encoded by the clock of its own tick. -/
theorem released_item_input {r : (epbsSystem ep V).Run} {i : Nat} {v : V} {s : Nat}
    (hpos : 0 < s) (htick : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * s)))
    {o : Wire.Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt i)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) :
    it.input = Blocks.encodeTxs (mempool r.2.inbox v (4 * r.1.ΔAC * s)) := by
  classical
  let t : Time := 4 * r.1.ΔAC * s
  let ρ := r.2
  let nd := ρ.stateBefore i v
  let tx := mempool ρ.inbox v t
  let pre : Model.Node (Proto ep r.1) := ⟨(Proto ep r.1).clock nd.st t tx, nd.seen⟩
  let mid := (ρ.dutyStep v pre (.tick t)).1
  have hmid : mid.st.node.ac.input = Blocks.encodeTxs tx := by
    have h := QuietFrom.duties ρ v (nd := pre) (L := pre.st) ⟨rfl, .refl _⟩ (ds := [.tick t])
      fun d hd => by cases List.mem_singleton.mp hd; exact nofun
    rw [ρ.runDuties_cons v pre (.tick t) [], ρ.runDuties_nil] at h
    exact h.2.1
  have hproposal : o ∈ (ρ.dutyStep v mid (.propose s)).2 := tick_item_proposal ρ hpos htick ho hm
  rw (config := {transparency := .default}) [ρ.dutyStep_msgs] at hproposal
  split at hproposal
  · have hc := releaseAll_subset (P := Proto ep r.1) ρ.hash (ρ.ownKey v) _ _ o hproposal
    obtain ⟨msg, args, hmem, _, _, hobj⟩ := (ρ.mem_signedMsgs (d := .propose s)).mp hc
    have hmsg : msg = .item it := (congrArg Model.Obj.msg hobj).symm.trans hm
    subst msg
    change (.item it, args) ∈ (Family.act mid.st (.propose s)).2 at hmem
    simp only [Family.act] at hmem
    split at hmem
    · cases hmem
    · simp only [List.mem_singleton, Prod.mk.injEq, Model.Msg.item.injEq] at hmem
      obtain ⟨rfl, _⟩ := hmem
      exact hmid
  · cases hproposal

set_option backward.isDefEq.respectTransparency false in
/-- A tick at the proposal time of slot `s > 0` that releases an item ran its duties: the node
was awake, its duty list starts with `.tick` then `.propose s`, and it holds the propose role. -/
theorem released_item_propose_selected {r : (epbsSystem ep V).Run} {i : Nat} {v : V} {s : Nat}
    (hpos : 0 < s) (htick : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * s)))
    {o : Wire.Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt i)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) :
    r.1.awake v (4 * r.1.ΔAC * s) = true ∧
      (protoOf (epbsFamily ep) r.1).duties (4 * r.1.ΔAC * s) =
        [.tick (4 * r.1.ΔAC * s), .propose s, .receive (4 * r.1.ΔAC * s), .release, .attest,
          .retry] ∧
      r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role (.propose s)) := by
  refine ⟨awake_of_releases htick ho, duties_at_slot s hpos, ?_⟩
  have hproposal := tick_item_proposal r.2 hpos htick ho hm
  by_contra hn
  rw (config := {transparency := .default}) [r.2.dutyStep_msgs, ite_eq_right hn] at hproposal
  cases hproposal

set_option backward.isDefEq.respectTransparency false in
/-- **A released item comes from the event's propose duty.** An item released by node `v`'s
tick at the proposal time `4 ΔAC s` of slot `s > 0` is a signed candidate of that tick's
`.propose s` duty, run on the local state `L` after the tick's clock and `.tick` duty, at time
`4 ΔAC s`. That duty appends exactly one proposer tally `q` to `L`'s tallies; `q` is the only
proposer tally among the tallies recorded at the event (`Reads.talliesAt`). `L`'s observations
persist to the next cut, and every property preserved by the duties, own recording and the clock
holds at `L` once it holds at the event's cut. -/
theorem released_item_propose_read {r : (epbsSystem ep V).Run} {i : Nat} {v : V} {s : Nat}
    (hpos : 0 < s) (htick : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * s)))
    {o : Wire.Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt i)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) :
    let L : Family.Local ep (pubOf r.1) := (r.2.dutyStep v
      ⟨(protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st (4 * r.1.ΔAC * s)
        (mempool r.2.inbox v (4 * r.1.ΔAC * s)), (r.2.stateBefore i v).seen⟩
      (.tick (4 * r.1.ΔAC * s))).1.st
    L.time = 4 * r.1.ΔAC * s ∧
      (∃ args, (Model.Msg.item it, args) ∈ (Family.act L (.propose s)).2 ∧
        o = .mk (.signed (r.2.ownKey v)
          (Wire.signRole (.item it))) (.item it) args) ∧
      (∃ q ∈ Reads.talliesAt r v i,
        (Family.act L (.propose s)).1.node.ac.tallies = q :: L.node.ac.tallies ∧
        q.kind = .proposer ∧
        ∀ q' ∈ Reads.talliesAt r v i, q'.kind = .proposer → q' = q) ∧
      (L.node.ac.observations ⊆ (Reads.atCut r v (i + 1)).node.ac.observations ∧
        L.node.ac.envelopes ⊆ (Reads.atCut r v (i + 1)).node.ac.envelopes) ∧
      ∀ Q : Family.Local ep (pubOf r.1) → Prop, (∀ U d, Q U → Q (Family.act U d).1) →
        (∀ U o ds, Q U → Q (Family.recordOwn U o ds)) →
        (∀ U u tx, Q U → Q ((protoOf (epbsFamily ep) r.1).clock U u tx)) →
        Q (Reads.atCut r v i) → Q L := by
  intro L₀
  classical
  let t : Time := 4 * r.1.ΔAC * s
  let ρ := r.2
  change ρ.events[i]? = some (.tick v t) at htick
  let nd := ρ.stateBefore i v
  let pre : Model.Node (Proto ep r.1) := ⟨(Proto ep r.1).clock nd.st t
    (mempool ρ.inbox v t), nd.seen⟩
  let tail : List (Proto ep r.1).Duty := [.receive t, .release, .attest, .retry]
  let d : (Proto ep r.1).Duty := .propose s
  let mid := (ρ.dutyStep v pre (.tick t)).1
  let next := (ρ.dutyStep v mid d).1
  let fin := (ρ.runDuties v next tail).1
  let post := (releaseAll (Proto ep r.1) ρ.hash (ρ.ownKey v) fin
    (gossipCandidates (Proto ep r.1) fin.st t)).1
  have hcut : ρ.stateBefore (i + 1) v = post := by
    rw [ρ.stateBefore_succ htick]
    refine (Function.update_self v _ _).trans ?_
    rw [tick_at_slot ρ v nd hpos rfl (awake_of_releases htick ho)]
  have hproposal : o ∈ (ρ.dutyStep v mid d).2 := tick_item_proposal ρ hpos htick ho hm
  have hsel : ρ.ownKey v ∈ ρ.sel ((Proto ep r.1).role d) := by
    by_contra hn
    rw (config := {transparency := .default}) [ρ.dutyStep_msgs, ite_eq_right hn] at hproposal
    cases hproposal
  have hstep := ρ.dutyStep_msgs v mid d
  rw [ite_eq_left hsel] at hstep
  rw [hstep] at hproposal
  have hcan := releaseAll_subset (P := Proto ep r.1) ρ.hash (ρ.ownKey v) _ _ o hproposal
  obtain ⟨msg, args, hmem, _, _, hobj⟩ := (ρ.mem_signedMsgs (d := d)).mp hcan
  have hmsg : msg = .item it := (congrArg Model.Obj.msg hobj).symm.trans hm
  subst msg
  have hact := proposal_act mid.st s it args hmem
  let L := mid.st
  have hpre : QuietFrom pre.st L := by
    have h := QuietFrom.duties ρ v (nd := pre) (L := pre.st) ⟨rfl, .refl _⟩ (ds := [.tick t])
      fun d hd => by cases List.mem_singleton.mp hd; exact nofun
    rwa [ρ.runDuties_cons v pre (.tick t) [], ρ.runDuties_nil] at h
  have htime : L.time = t := by
    have h := ρ.runDuties_invariant (fun U => U.time = t) v [.tick t] pre
      (fun U d hd hU => by
        cases List.mem_singleton.mp hd
        exact (receipts_act U (.tick t)).1.trans hU)
      (fun U o ds _ hU => (receipts_recordOwn U o ds).1.trans hU) rfl
    rwa [ρ.runDuties_cons v pre (.tick t) [], ρ.runDuties_nil] at h
  let w := AC.walk (Family.params L) (eraseState L.node.ac)
    (eraseFrame (Goldilocks.Node.frame L.node)) t true
  have hwalk : (Family.act L (.propose s)).1.node.ac.tallies = w.1.tallies := by
    dsimp only [w]
    rw [← htime]; exact hact.1
  have ⟨q, hq, hk⟩ : ∃ q, w.1.tallies = q :: L.node.ac.tallies ∧ q.kind = .proposer :=
    ⟨_, rfl, rfl⟩
  have hpost : QuietFrom (Family.act L (.propose s)).1 post.st := by
    refine (QuietFrom.duties ρ v ?_ (tail_no_propose t)).releaseAll ρ v _
    change QuietFrom _ (ρ.dutyStep v mid d).1.st
    rw [hstep]
    exact QuietFrom.releaseAll ρ v (nd := ⟨(Family.act L (.propose s)).1, mid.seen⟩)
      ⟨rfl, .refl _⟩ _
  obtain ⟨-, -, ys, hy, hys⟩ := hpost
  obtain ⟨-, -, xs, hx, hxs⟩ := hpre
  have hts : Reads.talliesAt r v i = (ys ++ q :: xs).reverse := by
    have H : post.st.node.ac.tallies = (ys ++ q :: xs) ++ nd.st.node.ac.tallies := by
      rw [hy, hwalk, hq, hx, List.append_assoc]
      rfl
    unfold Reads.talliesAt Reads.atCut
    change (((ρ.stateBefore (i + 1) v).st.node.ac.tallies.take
      ((ρ.stateBefore (i + 1) v).st.node.ac.tallies.length -
        nd.st.node.ac.tallies.length)).reverse) = _
    rw [hcut, H, List.length_append, Nat.add_sub_cancel]
    exact congrArg List.reverse (List.take_left (l₁ := ys ++ q :: xs))
  refine ⟨htime, ⟨args, hmem, hobj⟩, ⟨q, ?_, hwalk.trans hq, hk, ?_⟩, ?_, ?_⟩
  · rw [hts, List.mem_reverse]
    exact List.mem_append_right _ List.mem_cons_self
  · intro q' hq' hk'
    rw [hts, List.mem_reverse, List.mem_append, List.mem_cons] at hq'
    rcases hq' with hq' | rfl | hq'
    · exact (hys _ hq' hk').elim
    · rfl
    · exact (hxs _ hq' hk').elim
  · let Grows (X : (Proto ep r.1).State) := L.node.ac.observations ⊆ X.node.ac.observations ∧
      L.node.ac.envelopes ⊆ X.node.ac.envelopes
    have act (X d) (h : Grows X) : Grows (Family.act X d).1 :=
      ⟨List.Subset.trans h.1 (observations_act X d),
        List.Subset.trans h.2 (act_envelopes_mono X d)⟩
    have own (X o ds) (h : Grows X) : Grows (Family.recordOwn X o ds) :=
      ⟨List.Subset.trans h.1 (receipts_recordOwn X o ds).2.2.2.1,
        List.Subset.trans h.2 (recordOwn_envelopes_mono X o ds)⟩
    have h := ρ.runDuties_invariant Grows v (d :: tail) mid (fun X d _ => act X d)
      (fun X o ds _ => own X o ds) ⟨List.Subset.refl _, List.Subset.refl _⟩
    rw [ρ.runDuties_cons v mid d tail] at h
    change Grows (ρ.stateBefore (i + 1) v).st
    rw [hcut]
    exact releaseAll_invariant Grows _ _ fin _ (fun X o ds _ => own X o ds) h
  · intro Q hact hrec hclock h0
    have h := ρ.runDuties_invariant Q v [.tick t] pre (fun U d _ hU => hact U d hU)
      (fun U o ds _ hU => hrec U o ds hU) (hclock _ _ _ h0)
    rw [ρ.runDuties_cons v pre (.tick t) [], ρ.runDuties_nil] at h
    exact h

/-- `released_item_propose_read` without naming the read state. -/
theorem released_item_propose {r : (epbsSystem ep V).Run} {i : Nat} {v : V} {s : Nat}
    (hpos : 0 < s) (htick : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * s)))
    {o : Wire.Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt i)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) :
    ∃ L : Family.Local ep (pubOf r.1), L.time = 4 * r.1.ΔAC * s ∧
      (∃ args, (Model.Msg.item it, args) ∈ (Family.act L (.propose s)).2 ∧
        o = .mk (.signed (r.2.ownKey v)
          (Wire.signRole (.item it))) (.item it) args) ∧
      (∃ q ∈ Reads.talliesAt r v i,
        (Family.act L (.propose s)).1.node.ac.tallies = q :: L.node.ac.tallies ∧
        q.kind = .proposer ∧
        ∀ q' ∈ Reads.talliesAt r v i, q'.kind = .proposer → q' = q) ∧
      (L.node.ac.observations ⊆ (Reads.atCut r v (i + 1)).node.ac.observations ∧
        L.node.ac.envelopes ⊆ (Reads.atCut r v (i + 1)).node.ac.envelopes) ∧
      ∀ Q : Family.Local ep (pubOf r.1) → Prop, (∀ U d, Q U → Q (Family.act U d).1) →
        (∀ U o ds, Q U → Q (Family.recordOwn U o ds)) →
        (∀ U u tx, Q U → Q ((protoOf (epbsFamily ep) r.1).clock U u tx)) →
        Q (Reads.atCut r v i) → Q L :=
  ⟨_, released_item_propose_read hpos htick ho hm⟩

omit [DecidableEq V] in
set_option backward.isDefEq.respectTransparency false in
private theorem walk_of_propose_act {C : Beacon (Fintype.card V)}
    (L : Family.Local ep (pubOf E)) {t : Time} (htime : L.time = t)
    {it : Wire.Item (Fintype.card V)} {args : List (Wire.Object (Fintype.card V))}
    (hmem : (Model.Msg.item it, args) ∈ (Family.act L (.propose C.slot)).2)
    {q : Tally (Fintype.card V)}
    (happ : (Family.act L (.propose C.slot)).1.node.ac.tallies = q :: L.node.ac.tallies)
    {k : Fin (Fintype.card V)} {d : Nat} (hbeacon : C = it.beacon ep.genesisRoot d k) :
    let w := AC.walk (Family.params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) t true
    w.1.tallies = q :: (eraseState L.node.ac).tallies ∧ C.parent = some w.2.2.head.root ∧
      C.acPayload.parentPayload = (if w.2.1.status = .full then
        some w.2.2.head.acPayload.bid.digest else none) := by
  subst htime
  have hact := proposal_act L C.slot it args hmem
  refine ⟨hact.1.symm.trans happ, ?_, ?_⟩
  · exact (congrArg Goldilocks.Block.parent hbeacon).trans (congrArg some hact.2.2.1)
  · exact (congrArg (fun B => B.acPayload.parentPayload) hbeacon).trans hact.2.2.2

set_option backward.isDefEq.respectTransparency false in
/-- The unique new proposer tally comes from the same walk as the signed header, run on the
local state the proposal duty reads: the tick's clock and `.tick` duty applied to the cut. -/
theorem proposed_walk_read {r : (epbsSystem ep V).Run} {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot) :
    let t : Time := 4 * r.1.ΔAC * C.slot
    let v := r.2.key C.proposer
    let L : Family.Local ep (pubOf r.1) := (r.2.dutyStep v
      ⟨(protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st t
        (mempool r.2.inbox v t), (r.2.stateBefore i v).seen⟩ (.tick t)).1.st
    L.time = t ∧
      let sp := Family.params L
      let A := eraseState L.node.ac
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      let w := AC.walk sp A Φ t true
      ∃ q ∈ Reads.talliesAt r v i,
        w.1.tallies = q :: A.tallies ∧ q.kind = .proposer ∧
        (∀ q' ∈ Reads.talliesAt r v i, q'.kind = .proposer → q' = q) ∧
        C.parent = some w.2.2.head.root ∧
        (C.acPayload.parentPayload = (if w.2.1.status = .full then
          some w.2.2.head.acPayload.bid.digest else none)) ∧
      (L.node.ac.observations ⊆ (Reads.atCut r v (i + 1)).node.ac.observations ∧
        L.node.ac.envelopes ⊆ (Reads.atCut r v (i + 1)).node.ac.envelopes) ∧
      ∀ Q : Family.Local ep (pubOf r.1) → Prop, (∀ U d, Q U → Q (Family.act U d).1) →
        (∀ U o ds, Q U → Q (Family.recordOwn U o ds)) →
        (∀ U u tx, Q U → Q ((protoOf (epbsFamily ep) r.1).clock U u tx)) →
        Q (Reads.atCut r v i) → Q L := by
  intro t v L
  classical
  obtain ⟨htick, o, ho, it, hm, _, hbeacon⟩ := hC
  obtain ⟨htime, ⟨args, hmem, -⟩, ⟨q, hq, happ, hk, huniq⟩, hobs, hreach⟩ :=
    released_item_propose_read hpos htick ho hm
  obtain ⟨h1, h2, h3⟩ := walk_of_propose_act L htime hmem happ hbeacon
  exact ⟨htime, q, hq, h1, hk, huniq, h2, h3, hobs, hreach⟩

set_option backward.isDefEq.respectTransparency false in
/-- `proposed_walk_read` without naming the read state. -/
theorem proposed_walk {r : (epbsSystem ep V).Run} {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot) :
    let t : Time := 4 * r.1.ΔAC * C.slot
    let v := r.2.key C.proposer
    ∃ L : Family.Local ep (pubOf r.1), L.time = t ∧
      let sp := Family.params L
      let A := eraseState L.node.ac
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      let w := AC.walk sp A Φ t true
      ∃ q ∈ Reads.talliesAt r v i,
        w.1.tallies = q :: A.tallies ∧ q.kind = .proposer ∧
        (∀ q' ∈ Reads.talliesAt r v i, q'.kind = .proposer → q' = q) ∧
        C.parent = some w.2.2.head.root ∧
        (C.acPayload.parentPayload = (if w.2.1.status = .full then
          some w.2.2.head.acPayload.bid.digest else none)) ∧
      (L.node.ac.observations ⊆ (Reads.atCut r v (i + 1)).node.ac.observations ∧
        L.node.ac.envelopes ⊆ (Reads.atCut r v (i + 1)).node.ac.envelopes) ∧
      ∀ Q : Family.Local ep (pubOf r.1) → Prop, (∀ U d, Q U → Q (Family.act U d).1) →
        (∀ U o ds, Q U → Q (Family.recordOwn U o ds)) →
        (∀ U u tx, Q U → Q ((protoOf (epbsFamily ep) r.1).clock U u tx)) →
        Q (Reads.atCut r v i) → Q L :=
  ⟨_, proposed_walk_read hC hpos⟩

omit [DecidableEq V] in
/-- A proposal duty releases at most one candidate. -/
private theorem act_propose_eq (L : Family.Local ep (pubOf E)) (s : Nat)
    {x y : Family.Candidate (Fintype.card V)}
    (hx : x ∈ (Family.act L (.propose s)).2) (hy : y ∈ (Family.act L (.propose s)).2) :
    x = y := by
  revert hx hy
  simp only [Family.act]
  split
  · intro hx; cases hx
  · intro hx hy
    rw [List.mem_singleton] at hx hy
    rw [hx, hy]

omit [DecidableEq V] in
set_option backward.isDefEq.respectTransparency false in
/-- An item released by a `.propose s` duty is its signed candidate, of slot `s`. -/
private theorem propose_step_item (ρ : Run (epbsFamily ep) E) (v : V)
    (nd : Model.Node (Proto ep E)) (s : Nat) {o : Wire.Object (Fintype.card V)}
    (ho : o ∈ (ρ.dutyStep v nd (.propose s)).2) {it : Wire.Item (Fintype.card V)}
    (hm : o.msg = .item it) :
    ∃ args, (Model.Msg.item it, args) ∈ (Family.act nd.st (.propose s)).2 ∧
      o = (.mk (.signed (ρ.ownKey v) (Role.proposer s)) (.item it) args :
        Wire.Object (Fintype.card V)) := by
  by_cases hsel : ρ.ownKey v ∈ ρ.sel ((Proto ep E).role (.propose s))
  · have hstep := ρ.dutyStep_msgs v nd (.propose s)
    rw [ite_eq_left hsel] at hstep
    rw [hstep] at ho
    have hcan := releaseAll_subset (P := Proto ep E) ρ.hash (ρ.ownKey v) _ _ o ho
    obtain ⟨msg, args, hmem, _, _, hobj⟩ := (ρ.mem_signedMsgs (d := .propose s)).mp hcan
    have hmsg : msg = .item it := (congrArg Model.Obj.msg hobj).symm.trans hm
    subst msg
    have hsl := (proposal_act nd.st s it args hmem).2.1
    refine ⟨args, hmem, hobj.trans ?_⟩
    change Model.Obj.mk (.signed (ρ.ownKey v) (Role.proposer it.slot)) _ _ = _
    rw [hsl]
  · rw (config := {transparency := .default}) [ρ.dutyStep_msgs, ite_eq_right hsel] at ho
    cases ho

set_option backward.isDefEq.respectTransparency false in
/-- An item is released only by a tick at the proposal time of a slot `s > 0`. -/
private theorem item_release_tick (ρ : Run (epbsFamily ep) E) {i : Nat} {v : V} {t : Time}
    (hs : ρ.SendsAt v i t) {o : Wire.Object (Fintype.card V)} (ho : o ∈ ρ.releasesAt i)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) :
    ∃ s : Nat, 0 < s ∧ t = 4 * E.ΔAC * s ∧ ρ.events[i]? = some (.tick v t) := by
  have hNo : NoItems (ρ.stateBefore i v).st :=
    (noItems_run ρ v).stateBefore (fun _ _ => List.not_mem_nil) i
  rcases hs with he | ⟨p, he⟩
  · have ho' : o ∈ (ρ.tick (ρ.stateBefore i v) v t).2 := by
      simpa only [Run.releasesAt, he] using ho
    by_cases hc : t > 0 ∧ t % (4 * E.ΔAC) = 0
    · have hΔ : 0 < 4 * E.ΔAC := Int.mul_pos (by decide) E.ΔAC_pos
      have hq : t = 4 * E.ΔAC * (t / (4 * E.ΔAC)) :=
        (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hc.2)).symm
      obtain ⟨q, hq, hqpos⟩ : ∃ q : Int, t = 4 * E.ΔAC * q ∧ 0 < q := by
        refine ⟨_, hq, ?_⟩
        by_contra hneg
        have h0 := Int.mul_le_mul_of_nonneg_left (Int.not_lt.mp hneg) hΔ.le
        rw [Int.mul_zero, ← hq] at h0
        exact absurd hc.1 (Int.not_lt.mpr h0)
      refine ⟨q.toNat, by omega, ?_, he⟩
      rw [Int.toNat_of_nonneg hqpos.le]
      exact hq
    · exfalso
      cases hw : E.awake v t
      · rw [ρ.tick_of_asleep _ v t hw] at ho'
        cases ho'
      rw [ρ.tick_of_awake _ v t hw] at ho'
      rcases List.mem_append.mp ho' with ho' | ho'
      · refine noItem_duties ρ v _ ?_ ?_ ho' it hm
        · exact hNo
        intro d hd s' hds
        subst hds
        change Duty.propose s' ∈ [Duty.tick t] ++
          (if t > 0 ∧ t % (4 * E.ΔAC) = 0 then
            [Duty.propose (t / (4 * E.ΔAC)).toNat] else []) ++
          (if t % (4 * E.ΔAC) = 2 * E.ΔAC then
            [Duty.offer ((t / (4 * E.ΔAC)).toNat + 1)] else []) ++
          [.receive t, .release, .attest, .retry] at hd
        rw [ite_eq_right hc] at hd
        split at hd <;> simp at hd
      · exact noItem_gossip ρ v _ t ho' it hm
  · have ho' : o ∈ (ρ.deliver (ρ.stateBefore i v) v p t).2 := by
      simpa only [Run.releasesAt, he] using ho
    exfalso
    rw [ρ.deliver_eq] at ho'
    rcases List.mem_append.mp ho' with ho' | ho'
    · refine noItem_duties ρ v _ ?_ ?_ ho' it hm
      · exact hNo
      intro d hd s' hds
      subst hds
      change Duty.propose s' ∈ [Duty.receive t, .release] at hd
      simp at hd
    · exact noItem_gossip ρ v _ t ho' it hm

/-- A released proposer item comes from the releasing node's slot-start tick at the same event. -/
theorem released_proposer_item_tick_at {r : (epbsSystem ep V).Run} {v : V} {i : Nat}
    {o : Wire.Object (Fintype.card V)} {t : Time} (hsend : r.2.SendsAt v i t)
    (ho : o ∈ r.2.releasesAt i)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) {k : Fin (Fintype.card V)}
    {s : Nat} (ha : o.auth = .signed k (Role.proposer s)) :
    0 < s ∧ t = 4 * r.1.ΔAC * s ∧ r.2.events[i]? = some (.tick v t) := by
  obtain ⟨s', hs', ht, he⟩ := item_release_tick r.2 hsend ho hm
  subst ht
  obtain ⟨args, -, rfl⟩ := propose_step_item r.2 v _ s' (tick_item_proposal r.2 hs' he ho hm) hm
  cases ha
  exact ⟨hs', rfl, he⟩

/-- **A released proposer item is the slot's proposal.** If node `v` releases an item signed in
the proposer role of slot `s`, then `s > 0`, the release time is the proposal time `4 ΔAC s`, and
the releasing event is `v`'s tick at that time. -/
theorem released_proposer_item_tick {r : (epbsSystem ep V).Run} {v : V}
    {o : Wire.Object (Fintype.card V)} {t : Time} (hr : r.2.releases v o t)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) {k : Fin (Fintype.card V)}
    {s : Nat} (ha : o.auth = .signed k (Role.proposer s)) :
    0 < s ∧ t = 4 * r.1.ΔAC * s ∧
      ∃ i, r.2.events[i]? = some (.tick v t) ∧ o ∈ r.2.releasesAt i := by
  obtain ⟨i, hs, ho⟩ := hr
  obtain ⟨hs', rfl, he⟩ := released_proposer_item_tick_at hs ho hm ha
  exact ⟨hs', rfl, i, he, ho⟩

/-- **One proposer item per node and slot.** In a run without repeated events, two items that
node `v` releases, each signed in the proposer role of slot `s`, are the same object: both are
the single candidate of `v`'s one `.propose s` duty, at its tick at `4 ΔAC s`. -/
theorem released_proposer_item_unique {r : (epbsSystem ep V).Run} (hnd : r.2.events.Nodup)
    {v : V} {s : Nat} {o o' : Wire.Object (Fintype.card V)} {t t' : Time}
    (hr : r.2.releases v o t) (hr' : r.2.releases v o' t')
    {it it' : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) (hm' : o'.msg = .item it')
    {k k' : Fin (Fintype.card V)} (ha : o.auth = .signed k (Role.proposer s))
    (ha' : o'.auth = .signed k' (Role.proposer s)) : o = o' := by
  obtain ⟨hs, rfl, i, he, ho⟩ := released_proposer_item_tick hr hm ha
  obtain ⟨-, rfl, i', he', ho'⟩ := released_proposer_item_tick hr' hm' ha'
  obtain rfl : i = i' :=
    (hnd.getElem?_inj (List.getElem?_eq_some_iff.mp he).1).mp (he.trans he'.symm)
  obtain ⟨args, hmem, rfl⟩ :=
    propose_step_item r.2 v _ s (tick_item_proposal r.2 hs he ho hm) hm
  obtain ⟨args', hmem', rfl⟩ :=
    propose_step_item r.2 v _ s (tick_item_proposal r.2 hs he ho' hm') hm'
  cases act_propose_eq _ s hmem hmem'
  rfl

/-- A sample carried through the proposal event is available by that event's time, if
the availability service recognizes the recorded receipt. -/
theorem proposal_sample_available {r : (epbsSystem ep V).Run} {i : Nat}
    {C : Beacon (Fintype.card V)} {b : PayloadId} {τ : Time} {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (hC : Proposed ep r i C) (hAdm : Relayed r avail)
    (honest : r.2.point.HonestAt (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot))
    (hs : (b, τ) ∈ (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac.observations) :
    avail b (4 * r.1.ΔAC * C.slot) := by
  let t : Time := 4 * r.1.ΔAC * C.slot
  let v := r.2.key C.proposer
  have he : r.2.events[i]? = some (.tick v t) := hC.1
  have hi : i + 1 ≤ r.2.events.length := by
    by_contra hn
    rw [List.getElem?_eq_none_iff.mpr (by omega)] at he
    cases he
  have hcut : r.2.cutTime (i + 1) = t := by simp only [Run.cutTime, he, Event.time]
  have ht := sample_time_le_cut r.2 hv v hi hs
  have hτ := hAdm.2 v (i + 1) hi (hcut.symm ▸ honest) b τ hs
  exact hAdm.1.1 b τ t hτ (ht.trans_eq hcut)
    (hv.in_horizon _ (List.mem_of_getElem? he)).2

variable {r : (epbsSystem ep V).Run} {i : Nat} {B C : Beacon (Fintype.card V)}

private theorem ready_of_full_domain {p : Model.Public} (L : Family.Local ep p) (D : Beacon p.n)
    (h : AC.domain (Family.params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) (eraseFrame (Goldilocks.Node.frame L.node)).tree
      ⟨D.root, .full⟩)
    (identify : ∀ X ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree, X.root = D.root → X = D) :
    ReadyPayload D L.node.ac.holds L.node.ac.sampled id := by
  obtain ⟨X, hX, hr, hstatus | hReady⟩ := h
  · cases hstatus
  · exact identify X hX.1 hr ▸ hReady.1 rfl

/-- The exact FULL parent in an honest proposal's signed header had its payload ready at the
proposer: a held binding envelope and its payload stamp, kept to the cut after the proposal. -/
theorem proposed_parent_ready (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (q : Tally (Fintype.card V)) (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer)
    (hB : B = AC.beacon (Family.params (Reads.atCut r (r.2.key C.proposer) i)) q.frame
      ⟨B.root, .pending⟩)
    (hb : ChildBinds B C .full) :
    let A := (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac
    ReadyPayload B A.holds A.sampled id := by
  obtain ⟨L, _, q', _, hwalk, _, huniq, hparent, hheader, hobs, -⟩ := proposed_walk hC hpos
  have he := huniq q hq hk
  subst q
  have hd := proposer_tally_domain _ _ _ _ hwalk
  rw [hd.1] at hB
  have hD := full_header_parent_domain (erased_frame_root_unique L) hparent hheader hb
  exact ready_mono hobs.2 hobs.1 (ready_of_full_domain L B hD fun X hX hroot =>
    (AC.beacon_eq_of_mem (erased_frame_root_unique L) hX hroot).symm.trans hB.symm)

/-- A FULL node that the recorded domain permits has the exact beacon's payload ready at the
proposer, not merely some envelope with the same digest. -/
theorem proposed_domain_ready (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (q : Tally (Fintype.card V)) (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) (a : Node) (dom : Node → Prop) (hd : q.walkDomain = some (a, dom))
    (hB : B ∈ q.frame.viableTree q.frame.tree) (hf : dom ⟨B.root, .full⟩) :
    let A := (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac
    ReadyPayload B A.holds A.sampled id := by
  obtain ⟨L, _, q', _, hwalk, _, huniq, _, _, hobs, -⟩ := proposed_walk hC hpos
  have he := huniq q hq hk
  subst q
  have h := proposer_tally_domain _ _ _ _ hwalk
  rw [h.1] at hB
  exact ready_mono hobs.2 hobs.1 (ready_of_full_domain L B (h.2 a dom hd _ hf) fun X hX hroot =>
    erased_frame_root_unique L X hX B hB.1 hroot)

/-- `proposed_domain_ready`, as the payload stamp. -/
theorem proposed_domain_sample (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (q : Tally (Fintype.card V)) (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) (a : Node) (dom : Node → Prop) (hd : q.walkDomain = some (a, dom))
    (hB : B ∈ q.frame.viableTree q.frame.tree) (hf : dom ⟨B.root, .full⟩) :
    ∃ τ, (payloadId B, τ) ∈ (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac.observations :=
  sample_of_ready (proposed_domain_ready hC hpos q hq hk a dom hd hB hf)

end Run

end Consensus.EpbsGoldilocks

end
