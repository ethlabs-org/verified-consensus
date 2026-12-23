module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep

/-! # Writers of the confirmed record

Every change of an AC state's `latestConfirmed` is made by `record`, inside an optimistic step on
an exact input (`OptimisticInput`: after an inbound message or block, or after an own HEAD) or
inside a regular confirmation of the tick that is not vetoed; the selection does not extend the
record it replaces. `RecordWrite` states this at a logged AC entry, with the exact view, frame
and input. -/

public section

namespace Consensus.EpbsGoldilocks.Compat

open Goldilocks.AC (ACParams)

section AC

variable {sp : ACParams}

open Classical in
/-- How one AC call `c` at time `t` from `A` (frame `Ψ`, emissions `es`) to `A'` wrote `x` into
the record: an optimistic selection of `x` on an exact input `U`, or a regular confirmation of
`x` in a tally the call appended, not vetoed; either way `x` does not extend the record it
replaces. -/
def ACWrite (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call)
    (es : List (AC.Em sp)) (A' : State sp.n) (x : Node) : Prop :=
  (∃ U, ((∃ h ∈ es, ∃ v, h.msg = .head v ∧ U = AC.receive sp h.readPoint t h.msg) ∨
      (∃ m, c = .message m ∧ U = AC.receive sp (eraseState A) t m) ∨
      (∃ B, c = .block B ∧
        U = (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
          eraseState A else
          {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}))) ∧
    Confirmation.optimisticSelect sp (eraseFrame Ψ) t (AC.joined sp U t)
      (AC.veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some x ∧
    ¬ Extends (eraseFrame Ψ) x U.latestConfirmed) ∨
  (∃ q ∈ A'.tallies.take (A'.tallies.length - A.tallies.length), q.kind = .regular ∧
    q.frame = eraseFrame Ψ ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
    ¬ AC.veto sp (eraseState A) (eraseFrame Ψ) t x ∧
    ¬ Extends (eraseFrame Ψ) x A.latestConfirmed)

private theorem record_lc (U : State sp.n) (Φ : Frame sp.n) (x : Node) :
    (AC.record sp U Φ x).latestConfirmed = U.latestConfirmed ∨
      ((AC.record sp U Φ x).latestConfirmed = x ∧ ¬ Extends Φ x U.latestConfirmed) := by
  classical
  unfold AC.record
  split
  · exact Or.inl rfl
  · rename_i h
    exact Or.inr ⟨rfl, h⟩

private theorem optimistic_lc (U : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp U Φ t).latestConfirmed = U.latestConfirmed ∨
      (Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some (AC.optimistic sp U Φ t).latestConfirmed ∧
        ¬ Extends Φ (AC.optimistic sp U Φ t).latestConfirmed U.latestConfirmed) := by
  classical
  unfold AC.optimistic
  dsimp only
  split_ifs
  all_goals
    split
    · exact Or.inl rfl
    · rename_i x hx
      rcases record_lc _ Φ x with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨?_, ?_⟩
        · rw [h1]
          exact hx
        · rw [h1]
          exact h2

/-- The record after a HEAD attempt: unchanged, or written by the optimistic step on the pool
with the emitted HEAD received. -/
private def HeadWrite (B : State sp.n) (Φ : Frame sp.n) (t : Time)
    (out : State sp.n × List (AC.Em sp)) : Prop :=
  out.1.latestConfirmed = B.latestConfirmed ∨
    ∃ h ∈ out.2, ∃ v, h.msg = .head v ∧
      Confirmation.optimisticSelect sp Φ t (AC.joined sp (AC.receive sp h.readPoint t h.msg) t)
        (AC.veto sp (AC.receive sp h.readPoint t h.msg) Φ t)
        ((AC.receive sp h.readPoint t h.msg).headView Φ (sp.slot t) ⊤) =
          some out.1.latestConfirmed ∧
      ¬ Extends Φ out.1.latestConfirmed (AC.receive sp h.readPoint t h.msg).latestConfirmed

private theorem headWrite_vote {B R : State sp.n} (Φ : Frame sp.n) (t : Time) (b : HeadVote sp.n)
    (d : Option (Goldilocks.DutyHead sp.n (List (Goldilocks.FG.Att sp.n)) (Header sp.n)))
    (hR : R.latestConfirmed = B.latestConfirmed) :
    HeadWrite B Φ t (AC.optimistic sp (AC.receive sp R t (.head b)) Φ t,
      [⟨.head b, R, d⟩]) := by
  rcases optimistic_lc (AC.receive sp R t (.head b)) Φ t with h | h
  · left
    rw [h, (AC.receive_locks (.head b)).2, hR]
  · exact Or.inr ⟨_, List.mem_singleton_self _, b, rfl, h⟩

private theorem headWrite_tryHead (B : State sp.n) (Φ : Frame sp.n) (t : Time)
    (self : Fin sp.n) : HeadWrite B Φ t (AC.tryHead sp B Φ t self) := by
  unfold AC.tryHead
  dsimp only
  split
  · exact Or.inl rfl
  have hl : (AC.walk sp B Φ t false).1.latestConfirmed = B.latestConfirmed := rfl
  generalize AC.walk sp B Φ t false = w at hl
  obtain ⟨U, H, d⟩ := w
  dsimp only at hl ⊢
  split
  · exact Or.inl rfl
  split
  · exact Or.inl hl
  · exact headWrite_vote Φ t _ _ hl

private theorem record_tallies (U : State sp.n) (Φ : Frame sp.n) (x : Node) :
    (AC.record sp U Φ x).tallies = U.tallies := by
  classical
  unfold AC.record
  split <;> rfl

private theorem regular_lc (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (AC.regular sp A Φ t s).latestConfirmed = A.latestConfirmed ∨
      ∃ q, (AC.regular sp A Φ t s).tallies = q :: A.tallies ∧ q.kind = .regular ∧ q.frame = Φ ∧
        Confirmation.getConfirmation q.frame q.slot q.heads =
          some (AC.regular sp A Φ t s).latestConfirmed ∧
        ¬ AC.veto sp A Φ t (AC.regular sp A Φ t s).latestConfirmed ∧
        ¬ Extends Φ (AC.regular sp A Φ t s).latestConfirmed A.latestConfirmed := by
  classical
  let V : Declaration sp.n Node := {A.headView Φ s ⊤ with
    support := (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support}
  let q : Tally sp.n := ⟨.regular, Φ, t, s, V, none, none, none⟩
  have hreg : ∀ x, Confirmation.getConfirmation Φ s V = some x →
      ¬ AC.veto sp A Φ t x → ∀ L : List Lock,
      let U : State sp.n := {A with
        saved := Function.update A.saved (s : Int) (Confirmation.getConfirmation Φ s V),
        tallies := q :: A.tallies}
      ({AC.record sp U Φ x with locks := L} : State sp.n).latestConfirmed = A.latestConfirmed ∨
        ∃ q', ({AC.record sp U Φ x with locks := L} : State sp.n).tallies = q' :: A.tallies ∧
          q'.kind = .regular ∧ q'.frame = Φ ∧
          Confirmation.getConfirmation q'.frame q'.slot q'.heads =
            some ({AC.record sp U Φ x with locks := L} : State sp.n).latestConfirmed ∧
          ¬ AC.veto sp A Φ t ({AC.record sp U Φ x with locks := L} : State sp.n).latestConfirmed ∧
          ¬ Extends Φ ({AC.record sp U Φ x with locks := L} : State sp.n).latestConfirmed
            A.latestConfirmed := by
    intro x hx hveto L U
    rcases record_lc U Φ x with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨q, record_tallies U Φ x, rfl, rfl, ?_, ?_, ?_⟩
      · change _ = some (AC.record sp U Φ x).latestConfirmed
        rw [h1]; exact hx
      · change ¬ AC.veto sp A Φ t (AC.record sp U Φ x).latestConfirmed
        rw [h1]; exact hveto
      · change ¬ Extends Φ (AC.record sp U Φ x).latestConfirmed U.latestConfirmed
        rw [h1]; exact h2
  unfold AC.regular
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i x hx
    split
    · exact Or.inl rfl
    · rename_i hveto
      exact hreg x hx hveto _

private theorem regular_tallies (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    ∃ q, (AC.regular sp A Φ t s).tallies = q :: A.tallies := by
  classical
  unfold AC.regular
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, record_tallies _ _ _⟩

private theorem take_diff {A A' : State sp.n} {qs : List (Tally sp.n)}
    (h : A'.tallies = qs ++ A.tallies) :
    A'.tallies.take (A'.tallies.length - A.tallies.length) = qs := by
  rw [h, List.length_append, Nat.add_sub_cancel, List.take_left]

open Classical in
/-- The inputs of an outer optimistic step: after an inbound message or block. -/
private def OuterInput (A : State sp.n) (t : Time) (c : (epbsAC sp).Call) (U : State sp.n) :
    Prop :=
  (∃ m, c = .message m ∧ U = AC.receive sp (eraseState A) t m) ∨
  (∃ B, c = .block B ∧
    U = (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
      eraseState A else
      {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}))

private theorem write_of_head {A B : State sp.n} {Ψ : Frame sp.n} {t : Time}
    {c : (epbsAC sp).Call} (self : Fin sp.n)
    (hB : B.latestConfirmed = A.latestConfirmed ∨ ∃ U, OuterInput A t c U ∧
      Confirmation.optimisticSelect sp (eraseFrame Ψ) t (AC.joined sp U t)
        (AC.veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) =
          some B.latestConfirmed ∧
      ¬ Extends (eraseFrame Ψ) B.latestConfirmed U.latestConfirmed) :
    (AC.tryHead sp B (eraseFrame Ψ) t self).1.latestConfirmed = A.latestConfirmed ∨
      ACWrite A Ψ t c (AC.tryHead sp B (eraseFrame Ψ) t self).2
        (AC.tryHead sp B (eraseFrame Ψ) t self).1
        (AC.tryHead sp B (eraseFrame Ψ) t self).1.latestConfirmed := by
  rcases headWrite_tryHead B (eraseFrame Ψ) t self with h | ⟨h, hh, v, hv, hsel, hext⟩
  · rw [h]
    rcases hB with hB | ⟨U, hU, hsel, hext⟩
    · exact Or.inl hB
    · exact Or.inr (Or.inl ⟨U, Or.inr hU, hsel, hext⟩)
  · exact Or.inr (Or.inl ⟨_, Or.inl ⟨h, hh, v, hv, rfl⟩, hsel, hext⟩)

private theorem outer_lc (A U : State sp.n) (Ψ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call)
    (hU : OuterInput A t c U) (hl : U.latestConfirmed = A.latestConfirmed) :
    (AC.optimistic sp U (eraseFrame Ψ) t).latestConfirmed = A.latestConfirmed ∨
      ∃ U', OuterInput A t c U' ∧
        Confirmation.optimisticSelect sp (eraseFrame Ψ) t (AC.joined sp U' t)
          (AC.veto sp U' (eraseFrame Ψ) t) (U'.headView (eraseFrame Ψ) (sp.slot t) ⊤) =
            some (AC.optimistic sp U (eraseFrame Ψ) t).latestConfirmed ∧
        ¬ Extends (eraseFrame Ψ) (AC.optimistic sp U (eraseFrame Ψ) t).latestConfirmed
          U'.latestConfirmed := by
  rcases optimistic_lc U (eraseFrame Ψ) t with h | ⟨hsel, hext⟩
  · exact Or.inl (h.trans hl)
  · exact Or.inr ⟨U, hU, hsel, hext⟩

/-- **Every AC call but a restart leaves the record or writes it as `ACWrite` says.** -/
theorem lc_step (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    ((epbsAC sp).step self A Ψ t c).1.latestConfirmed = A.latestConfirmed ∨
      ACWrite A Ψ t c ((epbsAC sp).step self A Ψ t c).2 ((epbsAC sp).step self A Ψ t c).1
        ((epbsAC sp).step self A Ψ t c).1.latestConfirmed := by
  classical
  cases c with
  | restart => exact absurd rfl hc
  | toFG => exact Or.inl rfl
  | proposal =>
    left
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.latestConfirmed = _
    unfold AC.proposal
    dsimp only
    split <;> rfl
  | message m =>
    exact write_of_head self (outer_lc A _ Ψ t (.message m) (Or.inl ⟨m, rfl, rfl⟩)
      (AC.receive_locks m).2)
  | block B =>
    refine write_of_head self (outer_lc A _ Ψ t (.block B) (Or.inr ⟨B, rfl, rfl⟩) ?_)
    split <;> rfl
  | tick =>
    change (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1.latestConfirmed = _ ∨
      ACWrite A Ψ t .tick (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).2
        (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1
        (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1.latestConfirmed
    unfold AC.tick
    dsimp only
    split
    · exact Or.inl rfl
    split
    · exact write_of_head (B := eraseState A) self (Or.inl rfl)
    split
    · have hU : ∃ qs, (if sp.slot t = 0 then eraseState A else
          AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).tallies =
            qs ++ A.tallies ∧
          ((if sp.slot t = 0 then eraseState A else
            AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).latestConfirmed =
              A.latestConfirmed ∨
          ∃ q ∈ qs, q.kind = .regular ∧ q.frame = eraseFrame Ψ ∧
            Confirmation.getConfirmation q.frame q.slot q.heads =
              some (if sp.slot t = 0 then eraseState A else
                AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).latestConfirmed ∧
            ¬ AC.veto sp (eraseState A) (eraseFrame Ψ) t (if sp.slot t = 0 then eraseState A else
                AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).latestConfirmed ∧
            ¬ Extends (eraseFrame Ψ) (if sp.slot t = 0 then eraseState A else
                AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).latestConfirmed
              A.latestConfirmed) := by
        split
        · exact ⟨[], rfl, Or.inl rfl⟩
        · obtain ⟨q₀, hq₀⟩ := regular_tallies (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)
          rcases regular_lc (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1) with h |
            ⟨q, hq, hk, hf, hg, hv, he⟩
          · exact ⟨[q₀], hq₀, Or.inl h⟩
          · exact ⟨[q], hq, Or.inr ⟨q, List.mem_singleton_self _, hk, hf, hg, hv, he⟩⟩
      generalize (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)) = U at hU
      obtain ⟨qs, hqs, hU⟩ := hU
      split
      · obtain ⟨q', hq'⟩ : ∃ q', (AC.walk sp U (eraseFrame Ψ) t false true).1.tallies =
            q' :: U.tallies := ⟨_, rfl⟩
        rcases hU with h | ⟨q, hq, hk, hf, hg, hv, he⟩
        · exact Or.inl h
        · refine Or.inr (Or.inr ⟨q, ?_, hk, hf, hg, hv, he⟩)
          rw [take_diff (qs := q' :: qs) (by
            change (AC.walk sp U (eraseFrame Ψ) t false true).1.tallies = _
            rw [hq', hqs]; rfl)]
          exact List.mem_cons_of_mem _ hq
      · rcases hU with h | ⟨q, hq, hk, hf, hg, hv, he⟩
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨q, by rw [take_diff hqs]; exact hq, hk, hf, hg, hv, he⟩)
    · exact Or.inl rfl

open Classical in
/-- The selections of one AC call: an optimistic selection on an exact input (after an own HEAD,
an inbound message or a block), or a regular confirmation in a tally the call appended.
Every record write of the call writes one of them (`good_step`). -/
def ACSelect (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call)
    (es : List (AC.Em sp)) (A' : State sp.n) (x : Node) : Prop :=
  (∃ U, ((∃ h ∈ es, ∃ v, h.msg = .head v ∧ U = AC.receive sp h.readPoint t h.msg) ∨
      (∃ m, c = .message m ∧ U = AC.receive sp (eraseState A) t m) ∨
      (∃ B, c = .block B ∧
        U = (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
          eraseState A else
          {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}))) ∧
    Confirmation.optimisticSelect sp (eraseFrame Ψ) t (AC.joined sp U t)
      (AC.veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some x) ∨
  (∃ q ∈ A'.tallies.take (A'.tallies.length - A.tallies.length), q.kind = .regular ∧
    q.frame = eraseFrame Ψ ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some x)

open Classical in
theorem acSelect_iff {A : State sp.n} {Ψ : Frame sp.n} {t : Time} {c : (epbsAC sp).Call}
    {es : List (AC.Em sp)} {A' : State sp.n} {x : Node} : ACSelect A Ψ t c es A' x ↔
    (∃ U, ((∃ h ∈ es, ∃ v, h.msg = .head v ∧ U = AC.receive sp h.readPoint t h.msg) ∨
      (∃ m, c = .message m ∧ U = AC.receive sp (eraseState A) t m) ∨
      (∃ B, c = .block B ∧
        U = (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
          eraseState A else
          {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}))) ∧
    Confirmation.optimisticSelect sp (eraseFrame Ψ) t (AC.joined sp U t)
      (AC.veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some x) ∨
    (∃ q ∈ A'.tallies.take (A'.tallies.length - A.tallies.length), q.kind = .regular ∧
      q.frame = eraseFrame Ψ ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some x) :=
  Iff.rfl

private theorem optimistic_good (Good : Node → Prop) (U : State sp.n) (Φ : Frame sp.n) (t : Time)
    (hU : Good U.latestConfirmed)
    (hx : ∀ x, Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
      (U.headView Φ (sp.slot t) ⊤) = some x → ¬ Extends Φ x U.latestConfirmed → Good x) :
    Good (AC.optimistic sp U Φ t).latestConfirmed := by
  rcases optimistic_lc U Φ t with h | ⟨hs, he⟩
  · rw [h]; exact hU
  · exact hx _ hs he

private theorem tryHead_good (Good : Node → Prop) (B : State sp.n) (Φ : Frame sp.n) (t : Time)
    (self : Fin sp.n) (hB : Good B.latestConfirmed)
    (hx : ∀ h ∈ (AC.tryHead sp B Φ t self).2, ∀ v, h.msg = .head v → ∀ x,
      Confirmation.optimisticSelect sp Φ t (AC.joined sp (AC.receive sp h.readPoint t h.msg) t)
        (AC.veto sp (AC.receive sp h.readPoint t h.msg) Φ t)
        ((AC.receive sp h.readPoint t h.msg).headView Φ (sp.slot t) ⊤) = some x →
      ∀ cur, Good cur → ¬ Extends Φ x cur → Good x) :
    Good (AC.tryHead sp B Φ t self).1.latestConfirmed := by
  rcases headWrite_tryHead B Φ t self with h | ⟨h, hh, v, hv, hsel, hext⟩
  · rw [h]; exact hB
  · -- the readPoint's record is `B`'s: the walk and the vote keep it
    have hR : (AC.receive sp h.readPoint t h.msg).latestConfirmed = B.latestConfirmed := by
      revert hh
      unfold AC.tryHead
      dsimp only
      split
      · intro hh; cases hh
      have hl : (AC.walk sp B Φ t false).1.latestConfirmed = B.latestConfirmed := rfl
      generalize AC.walk sp B Φ t false = w at hl
      obtain ⟨U, H, d⟩ := w
      dsimp only at hl ⊢
      split
      · intro hh; cases hh
      split
      · intro hh; cases hh
      · intro hh
        obtain rfl := List.mem_singleton.mp hh
        rw [(AC.receive_locks _).2]
        exact hl
    exact hx h hh v hv _ hsel _ (hR ▸ hB) (hR ▸ hext)

/-- **Every record write of an AC call writes a selection of the call, against the record just
before it.** If a property of nodes holds of the record before the call, and every selection of
the call that does not extend a record with the property has the property, it holds of the
record after the call. Restarts excluded. -/
theorem good_step (Good : Node → Prop) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (self : Fin sp.n) (c : (epbsAC sp).Call) (hc : c ≠ .restart)
    (hsel : ∀ x, ACSelect A Ψ t c ((epbsAC sp).step self A Ψ t c).2
      ((epbsAC sp).step self A Ψ t c).1 x →
      ∀ cur, Good cur → ¬ Extends (eraseFrame Ψ) x cur → Good x)
    (hA : Good A.latestConfirmed) :
    Good ((epbsAC sp).step self A Ψ t c).1.latestConfirmed := by
  classical
  cases c with
  | restart => exact absurd rfl hc
  | toFG => exact hA
  | proposal =>
    change Good (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.latestConfirmed
    unfold AC.proposal
    dsimp only
    split <;> exact hA
  | message m =>
    refine tryHead_good Good (AC.optimistic sp (AC.receive sp (eraseState A) t m)
      (eraseFrame Ψ) t) (eraseFrame Ψ) t self ?_ fun h hh v hv x hx =>
        hsel x (Or.inl ⟨_, Or.inl ⟨h, hh, v, hv, rfl⟩, hx⟩)
    have hU : Good (AC.receive sp (eraseState A) t m).latestConfirmed := by
      rw [(AC.receive_locks m).2]; exact hA
    refine optimistic_good Good _ _ t hU fun x hx hn =>
      hsel x (Or.inl ⟨_, Or.inr (Or.inl ⟨m, rfl, rfl⟩), hx⟩) _ hU hn
  | block B =>
    have hU : (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
        eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}).latestConfirmed
          = A.latestConfirmed := by
      split <;> rfl
    refine tryHead_good Good (AC.optimistic sp (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧
        D.root = (eraseBlock B).root then eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
      (eraseFrame Ψ) t) (eraseFrame Ψ) t self ?_ fun h hh v hv x hx =>
        hsel x (Or.inl ⟨_, Or.inl ⟨h, hh, v, hv, rfl⟩, hx⟩)
    refine optimistic_good Good _ _ t (hU ▸ hA) fun x hx hn =>
      hsel x (Or.inl ⟨_, Or.inr (Or.inr ⟨B, rfl, rfl⟩), hx⟩) _ (hU ▸ hA) hn
  | tick =>
    change Good (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1.latestConfirmed
    have hsel' : ∀ x, ACSelect A Ψ t .tick (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).2
        (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1 x →
        ∀ cur, Good cur → ¬ Extends (eraseFrame Ψ) x cur → Good x := hsel
    revert hsel'
    unfold AC.tick
    dsimp only
    split
    · intro _; exact hA
    split
    · intro hsel'
      exact tryHead_good Good (eraseState A) (eraseFrame Ψ) t self hA fun h hh v hv x hx =>
        hsel' x (Or.inl ⟨_, Or.inl ⟨h, hh, v, hv, rfl⟩, hx⟩)
    split
    · intro hsel'
      -- the regular update, then (maybe) a PTC walk that keeps the record
      have hreg : ∃ qs, (if sp.slot t = 0 then eraseState A else
          AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).tallies =
            qs ++ A.tallies ∧
          ((if sp.slot t = 0 then eraseState A else
            AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).latestConfirmed =
              A.latestConfirmed ∨
          ∃ q ∈ qs, q.kind = .regular ∧ q.frame = eraseFrame Ψ ∧
            Confirmation.getConfirmation q.frame q.slot q.heads =
              some (if sp.slot t = 0 then eraseState A else
                AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).latestConfirmed ∧
            ¬ Extends (eraseFrame Ψ) (if sp.slot t = 0 then eraseState A else
                AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).latestConfirmed
              A.latestConfirmed) := by
        split
        · exact ⟨[], rfl, Or.inl rfl⟩
        · obtain ⟨q₀, hq₀⟩ := regular_tallies (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)
          rcases regular_lc (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1) with h |
            ⟨q, hq, hk, hf, hg, -, he⟩
          · exact ⟨[q₀], hq₀, Or.inl h⟩
          · exact ⟨[q], hq, Or.inr ⟨q, List.mem_singleton_self _, hk, hf, hg, he⟩⟩
      revert hsel'
      generalize (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)) = U at hreg
      obtain ⟨qs, hqs, hU⟩ := hreg
      split
      · intro hsel'
        obtain ⟨q', hq'⟩ : ∃ q', (AC.walk sp U (eraseFrame Ψ) t false true).1.tallies =
            q' :: U.tallies := ⟨_, rfl⟩
        rcases hU with h | ⟨q, hq, hk, hf, hg, he⟩
        · change Good U.latestConfirmed; rw [h]; exact hA
        · refine hsel' _ (Or.inr ⟨q, ?_, hk, hf, hg⟩) _ hA he
          rw [take_diff (qs := q' :: qs) (by
            change (AC.walk sp U (eraseFrame Ψ) t false true).1.tallies = _
            rw [hq', hqs]; rfl)]
          exact List.mem_cons_of_mem _ hq
      · intro hsel'
        rcases hU with h | ⟨q, hq, hk, hf, hg, he⟩
        · rw [h]; exact hA
        · exact hsel' _ (Or.inr ⟨q, by rw [take_diff hqs]; exact hq, hk, hf, hg⟩) _ hA he
    · intro _; exact hA

end AC

section Log

variable {sp : ACParams}

/-- **A logged AC entry wrote `x` into the record** at time `t`: `x` is the entry's post-record,
written by an optimistic selection on an exact `OptimisticInput` `U`, or by a regular
confirmation, not vetoed, in a tally appended by the entry (in the entry's erased frame, at the
tally's slot); `x` does not extend the record it replaced. With several writes inside one entry
(an outer optimistic step, then one after an own HEAD) this is the last. -/
def RecordWrite (e : LogEntry sp) (ℓ : Goldilocks.ACLabel (epbsAC sp)) (t : Time) (x : Node) :
    Prop :=
  e.acPost.latestConfirmed = x ∧
  ((∃ U, OptimisticInput e ℓ t U ∧
      Confirmation.optimisticSelect sp (eraseFrame ℓ.frame) t (AC.joined sp U t)
        (AC.veto sp U (eraseFrame ℓ.frame) t) (U.headView (eraseFrame ℓ.frame) (sp.slot t) ⊤) =
        some x ∧
      ¬ Extends (eraseFrame ℓ.frame) x U.latestConfirmed) ∨
    (∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
      q.kind = .regular ∧ q.frame = eraseFrame ℓ.frame ∧
      Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
      ¬ AC.veto sp (eraseState e.acPre) (eraseFrame ℓ.frame) t x ∧
      ¬ Extends (eraseFrame ℓ.frame) x e.acPre.latestConfirmed))

theorem recordWrite_iff {e : LogEntry sp} {ℓ : Goldilocks.ACLabel (epbsAC sp)} {t : Time}
    {x : Node} : RecordWrite e ℓ t x ↔
    e.acPost.latestConfirmed = x ∧
    ((∃ U, OptimisticInput e ℓ t U ∧
        Confirmation.optimisticSelect sp (eraseFrame ℓ.frame) t (AC.joined sp U t)
          (AC.veto sp U (eraseFrame ℓ.frame) t)
          (U.headView (eraseFrame ℓ.frame) (sp.slot t) ⊤) = some x ∧
        ¬ Extends (eraseFrame ℓ.frame) x U.latestConfirmed) ∨
      (∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
        q.kind = .regular ∧ q.frame = eraseFrame ℓ.frame ∧
        Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
        ¬ AC.veto sp (eraseState e.acPre) (eraseFrame ℓ.frame) t x ∧
        ¬ Extends (eraseFrame ℓ.frame) x e.acPre.latestConfirmed)) := Iff.rfl

end Log

section LocalWriter

open Family CallLog

variable {ep : EpbsParams} {p : Model.Public}

/-- A store whose block map is keyed by root and whose tree holds every block's parent. -/
def StoreOk {P : Goldilocks.Params} {ACP : Type} (st : Goldilocks.Store P ACP) : Prop :=
  (∀ ρ X, st.blocks ρ = some X → X.root = ρ) ∧
    ∀ X ∈ st.tree, ∀ pr, X.parent = some pr → ∃ Q ∈ st.tree, Q.root = pr

theorem storeOk_iff {P : Goldilocks.Params} {ACP : Type} {st : Goldilocks.Store P ACP} :
    StoreOk st ↔ (∀ ρ X, st.blocks ρ = some X → X.root = ρ) ∧
      ∀ X ∈ st.tree, ∀ pr, X.parent = some pr → ∃ Q ∈ st.tree, Q.root = pr :=
  Iff.rfl

private theorem onBlock_tree_mono {P : Goldilocks.Params} {ACP : Type}
    {st st' : Goldilocks.Store P ACP} {B : Goldilocks.NodeBlock P ACP}
    (h : st.onBlock B = some st') : st.tree ⊆ st'.tree := by
  intro X hX
  obtain ⟨-, -, hn, -, -, -, hb, -, -⟩ := Goldilocks.Store.onBlock_fields h
  change st'.blocks X.root = some X
  change st.blocks X.root = some X at hX
  rw [hb, Function.update_of_ne fun he => by rw [he, hn] at hX; cases hX]
  exact hX

private theorem onBlock_storeOk {P : Goldilocks.Params} {ACP : Type}
    {st st' : Goldilocks.Store P ACP} {B : Goldilocks.NodeBlock P ACP}
    (h : st.onBlock B = some st') (hc : StoreOk st) : StoreOk st' := by
  obtain ⟨q, -, hn, hq, hpB, -, hb, -, -⟩ := Goldilocks.Store.onBlock_fields h
  have hmono := onBlock_tree_mono h
  refine ⟨fun ρ X hX => ?_, fun X hX pr hpr => ?_⟩
  · rw [hb] at hX
    by_cases hr : ρ = B.root
    · subst hr
      rw [Function.update_self] at hX
      obtain rfl := Option.some.inj hX
      rfl
    · rw [Function.update_of_ne hr] at hX
      exact hc.1 ρ X hX
  · change st'.blocks X.root = some X at hX
    rw [hb] at hX
    by_cases hr : X.root = B.root
    · rw [hr, Function.update_self] at hX
      obtain rfl := (Option.some.inj hX).symm
      rw [hpB] at hpr
      obtain rfl := Option.some.inj hpr
      obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp hq
      have hQr := hc.1 _ Q hQ
      exact ⟨Q, hmono (show st.blocks Q.root = some Q by rw [hQr]; exact hQ), hQr⟩
    · rw [Function.update_of_ne hr] at hX
      obtain ⟨Q, hQ, hQr⟩ := hc.2 X hX pr hpr
      exact ⟨Q, hmono hQ, hQr⟩

private theorem release_fg (L : Local ep p) : (release L).node.fg = L.node.fg := by
  unfold Family.release
  dsimp only
  split <;> rfl

/-- **The record kept by a log.** From `L0` to `L` with log `es` at time `t`: every property
of (store tree, record) monotone in the store holds at `L` if it holds at `L0` and every
selection of each AC entry of `es` that does not extend a record with the property, at the
entry's store, has the property there. -/
def RecPres (t : Time) (L0 L : Local ep p) (es : List (LogEntry (params L0))) : Prop :=
  StoreOk L0.node.fg →
  ∀ G : Set (Beacon p.n) → Node → Prop, (∀ S S' c, S ⊆ S' → G S c → G S' c) →
    (∀ e ∈ es, ∀ ℓ, e.cut = .ac ℓ →
      ∀ st : Goldilocks.Store (params L0).toParams (epbsAC (params L0)).Payload,
      ℓ.frame = st.toFrame → st.tree ⊆ L.node.fg.tree → StoreOk st →
      ∀ x, ACSelect e.acPre ℓ.frame t ℓ.call ℓ.emits e.acPost x →
      ∀ cur, G st.tree cur → ¬ Extends (eraseFrame ℓ.frame) x cur → G st.tree x) →
    G L0.node.fg.tree L0.node.ac.latestConfirmed → G L.node.fg.tree L.node.ac.latestConfirmed

theorem recPres_iff {t : Time} {L0 L : Local ep p} {es : List (LogEntry (params L0))} :
    RecPres t L0 L es ↔ (StoreOk L0.node.fg →
      ∀ G : Set (Beacon p.n) → Node → Prop, (∀ S S' c, S ⊆ S' → G S c → G S' c) →
      (∀ e ∈ es, ∀ ℓ, e.cut = .ac ℓ →
        ∀ st : Goldilocks.Store (params L0).toParams (epbsAC (params L0)).Payload,
        ℓ.frame = st.toFrame → st.tree ⊆ L.node.fg.tree → StoreOk st →
        ∀ x, ACSelect e.acPre ℓ.frame t ℓ.call ℓ.emits e.acPost x →
        ∀ cur, G st.tree cur → ¬ Extends (eraseFrame ℓ.frame) x cur → G st.tree x) →
      G L0.node.fg.tree L0.node.ac.latestConfirmed →
        G L.node.fg.tree L.node.ac.latestConfirmed) :=
  Iff.rfl

/-- From `L0` to `L` with log `es` at time `t`: the record is `L0`'s, or the last write of an AC
entry of `es`; the store only grows; and the log keeps the record's properties (`RecPres`, at
entry stores inside `L`'s). -/
def LastWrite (t : Time) (L0 L : Local ep p) (es : List (LogEntry (params L0))) : Prop :=
  (L.node.ac.latestConfirmed = L0.node.ac.latestConfirmed ∨
    ∃ e ∈ es, ∃ ℓ, e.cut = .ac ℓ ∧ RecordWrite e ℓ t L.node.ac.latestConfirmed) ∧
  L0.node.fg.tree ⊆ L.node.fg.tree ∧
    (StoreOk L0.node.fg → StoreOk L.node.fg) ∧ RecPres t L0 L es

private theorem LastWrite.of_eq {t : Time} {L0 L : Local ep p} {es : List (LogEntry (params L0))}
    (h : L.node.ac.latestConfirmed = L0.node.ac.latestConfirmed)
    (hs : L0.node.fg.tree ⊆ L.node.fg.tree := by exact fun _ h => h)
    (hc : StoreOk L0.node.fg → StoreOk L.node.fg := by exact fun h => h) :
    LastWrite t L0 L es :=
  ⟨Or.inl h, hs, hc, fun _ _ hm _ h0 => h ▸ hm _ _ _ hs h0⟩

private theorem LastWrite.trans {t : Time} {L0 M U : Local ep p}
    {es₁ es₂ : List (LogEntry (params L0))} (h₁ : LastWrite t L0 M es₁)
    (h₂ : LastWrite t M U es₂) : LastWrite t L0 U (es₁ ++ es₂) := by
  refine ⟨?_, h₁.2.1.trans h₂.2.1, fun h => h₂.2.2.1 (h₁.2.2.1 h), fun hpc G hm hsel h0 =>
    h₂.2.2.2 (h₁.2.2.1 hpc) G hm (fun e he => hsel e (List.mem_append_right _ he))
    (h₁.2.2.2 hpc G hm (fun e he ℓ hℓ st hf hst => hsel e (List.mem_append_left _ he) ℓ hℓ st hf
      (hst.trans h₂.2.1)) h0)⟩
  rcases h₂.1 with h | ⟨e, he, ℓ, hℓ, hw⟩
  · rcases h₁.1 with h' | ⟨e, he, ℓ, hℓ, hw⟩
    · exact Or.inl (h.trans h')
    · exact Or.inr ⟨e, List.mem_append_left _ he, ℓ, hℓ, h ▸ hw⟩
  · exact Or.inr ⟨e, List.mem_append_right _ he, ℓ, hℓ, hw⟩

/-- The entries of an AC call (not a restart) at time `t` and the call's transition. -/
private theorem lastWrite_call (L : Local ep p) (o : Origin p.n)
    (nd : Goldilocks.NodeState (epbsAC (params L))) (hnd : nd.ac = L.node.ac) (t : Time)
    (c : (epbsAC (params L)).Call) (hc : c ≠ .restart)
    (pre : List (Goldilocks.Cut (epbsAC (params L)))) (U : Local ep p)
    (hU : U.node = (Goldilocks.Node.acCall L.key nd t c).1)
    (hs : L.node.fg.tree ⊆ nd.fg.tree := by exact fun _ h => h)
    (hpcl : StoreOk L.node.fg → StoreOk nd.fg := by exact fun h => h) :
    LastWrite t L U (entries L o ((Goldilocks.Node.acCall L.key nd t c).1,
      pre ++ [(Goldilocks.Node.acCall L.key nd t c).2])) := by
  have hUfg : U.node.fg = nd.fg := by rw [hU]; rfl
  refine ⟨?_, hUfg ▸ hs, fun h => hUfg ▸ hpcl h, fun hpc G hm hsel h0 => ?_⟩
  · rcases lc_step nd.ac (Goldilocks.Node.frame nd) t L.key c hc with h | h
    · left
      rw [hU, ← hnd]
      exact h
    · right
      refine ⟨_, List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩,
        _, rfl, ?_⟩
      rw [hU]
      refine ⟨rfl, ?_⟩
      rw [← hnd] at *
      exact h
  · obtain ⟨fg, ac, rc⟩ := nd
    change ac = L.node.ac at hnd
    subst hnd
    have hmem : (⟨o, (Goldilocks.Node.acCall L.key ⟨fg, L.node.ac, rc⟩ t c).2, L.node.ac,
        (Goldilocks.Node.acCall L.key ⟨fg, L.node.ac, rc⟩ t c).1.ac⟩ : LogEntry (params L)) ∈
        entries L o ((Goldilocks.Node.acCall L.key ⟨fg, L.node.ac, rc⟩ t c).1,
          pre ++ [(Goldilocks.Node.acCall L.key ⟨fg, L.node.ac, rc⟩ t c).2]) :=
      List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    have hG := hsel _ hmem _ rfl fg rfl (by rw [hUfg]) (hpcl hpc)
    rw [hU]
    exact good_step (G fg.tree) L.node.ac fg.toFrame t L.key c hc hG (hm _ _ _ hs h0)

private theorem LastWrite.congr {t : Time} {L0 L U : Local ep p}
    {es : List (LogEntry (params L0))} (h : LastWrite t L0 L es)
    (hU : U.node.ac.latestConfirmed = L.node.ac.latestConfirmed)
    (hs : L.node.fg.tree ⊆ U.node.fg.tree := by exact fun _ h => h)
    (hc : StoreOk L.node.fg → StoreOk U.node.fg := by exact fun h => h) :
    LastWrite t L0 U es := by
  refine ⟨?_, h.2.1.trans hs, fun h' => hc (h.2.2.1 h'), fun hpc G hm hsel h0 =>
    hU ▸ hm _ _ _ hs (h.2.2.2 hpc G hm
      (fun e he ℓ hℓ st hf hst => hsel e he ℓ hℓ st hf (hst.trans hs)) h0)⟩
  rw [hU]
  exact h.1

private theorem lastWrite_onBlock (L : Local ep p) (o : Origin p.n) (o' : Wire.Object p.n)
    (B : Beacon p.n) {t : Time}
    (ht : L.time = t) :
    LastWrite t L (publish L (some o') (Goldilocks.Node.onBlock L.key L.node L.time B))
      (entries L o (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  unfold Goldilocks.Node.onBlock
  split
  · exact .of_eq rfl
  split
  · exact .of_eq rfl
  · rename_i fg' hfg
    subst ht
    exact lastWrite_call L o {L.node with fg := fg'} rfl _ (.block B) nofun [_] _ rfl
      (onBlock_tree_mono hfg) (onBlock_storeOk hfg)

private theorem lastWrite_inv (t : Time) (L₀ : Local ep p) :
    LogDutyInv L₀ (DutyAt t) AnyObj fun L ℓ => L.time = t ∧ LastWrite t L₀ L ℓ where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := ⟨h.1, h.2.congr rfl⟩
  start u hd h := ⟨hd u (.inr rfl), h.2.congr rfl⟩
  step {L _ _ _} s h := by
    refine ⟨by cases s <;> exact h.1, h.2.trans ?_⟩
    obtain rfl := h.1
    clear h
    cases s with
    | message o m _ _ _ _ _ _ _ g =>
      exact lastWrite_call L g L.node rfl L.time (.message m) nofun [] _ rfl
    | attestation o a =>
      obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq L.node.fg a
      refine .of_eq rfl (fun X hX => ?_) (fun hok => ?_)
      · change X ∈ (L.node.fg.onAttestation a).tree
        rw [he]
        exact hX
      · change StoreOk (L.node.fg.onAttestation a)
        rw [he]
        exact hok
    | block o ds B d _ _ _ _ _ g => exact lastWrite_onBlock (declared L d) g o B rfl
    | _ => exact .of_eq rfl
  own {L _ _ _ _} s hd h := by
    refine ⟨by cases s <;> exact h.1, h.2.trans ?_⟩
    obtain rfl := h.1
    clear h
    cases s with
    | tick u =>
      obtain rfl := hd u (.inl rfl)
      exact lastWrite_call L (.duty (.tick L.time)) L.node rfl L.time .tick nofun [] _ rfl
    | proposal s =>
      exact lastWrite_call L (.duty (.propose s)) L.node rfl L.time .proposal nofun [] _ rfl
    | toFG => exact lastWrite_call L (.duty .attest) L.node rfl L.time .toFG nofun [] _ rfl
    | _ => exact .of_eq rfl

end LocalWriter

section EngineLog

open Family CallLog Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

set_option linter.unusedSectionVars false

private theorem lastWrite_ind (y : V) (t : Time) (nd₀ : EngineNode ep r.1) :
    EventInd r.2 y (DutyAt t) nd₀ fun nd _ ℓ _ => nd.st.time = t ∧ LastWrite t nd₀.st nd.st ℓ :=
  (lastWrite_inv t _).eventInd ((digestsOk_iff _ _).mpr fun _ _ _ => trivial)

private theorem lastWrite_releaseAll (y : V) (d : Option Duty) {t : Time}
    (cs : List (Wire.Object (Fintype.card V))) (nd : EngineNode ep r.1) (ht : nd.st.time = t) :
    (releaseAllLog r.2 y d nd cs).1.1.st.time = t ∧
      LastWrite t nd.st (releaseAllLog r.2 y d nd cs).1.1.st (releaseAllLog r.2 y d nd cs).2 :=
  (lastWrite_ind r y t nd).releaseAll d cs nd [] [] ⟨ht, .of_eq rfl⟩

private theorem lastWrite_runDuties (y : V) (nd : EngineNode ep r.1) (ds : List Duty) {t : Time}
    (hd : ∀ d ∈ ds, DutyAt t d) (ht : nd.st.time = t) :
    (runDutiesLog r.2 y nd ds).1.1.st.time = t ∧
      LastWrite t nd.st (runDutiesLog r.2 y nd ds).1.1.st (runDutiesLog r.2 y nd ds).2 :=
  (lastWrite_ind r y t nd).duties ds hd ((nd, []), []) ⟨ht, .of_eq rfl⟩

/-- The duty fold's node and log do not depend on its accumulated candidates or prior log. -/
private theorem runDutiesLog_cons (y : V) (nd : EngineNode ep r.1) (d : Duty) (ds : List Duty) :
    (runDutiesLog r.2 y nd (d :: ds)).1.1 =
        (runDutiesLog r.2 y (dutyStepLog r.2 y nd d).1.1 ds).1.1 ∧
      (runDutiesLog r.2 y nd (d :: ds)).2 =
        (dutyStepLog r.2 y nd d).2 ++ (runDutiesLog r.2 y (dutyStepLog r.2 y nd d).1.1 ds).2 := by
  let f := fun (acc : EngineNode ep r.1 × List (protoOf (epbsFamily ep) r.1).Object) (d : Duty) =>
    let u := dutyStepLog r.2 y acc.1 d
    ((u.1.1, acc.2 ++ u.1.2), u.2)
  let F := fun (acc : (EngineNode ep r.1 × List (protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (Family.params nd.st))) (d : Duty) =>
    let u := f acc.1 d
    (u.1, acc.2 ++ u.2)
  have key : ∀ (ds : List Duty) (n : EngineNode ep r.1)
      (o o' : List (protoOf (epbsFamily ep) r.1).Object)
      (l : List (LogEntry (Family.params nd.st))),
      (ds.foldl F ((n, o), l)).1.1 = (ds.foldl F ((n, o'), [])).1.1 ∧
        (ds.foldl F ((n, o), l)).2 = l ++ (ds.foldl F ((n, o'), [])).2 := by
    intro ds
    induction ds with
    | nil => intro n o o' l; exact ⟨rfl, (List.append_nil l).symm⟩
    | cons d ds ih =>
      intro n o o' l
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (dutyStepLog r.2 y n d).1.1 (o ++ (dutyStepLog r.2 y n d).1.2) []
        (l ++ (dutyStepLog r.2 y n d).2)
      obtain ⟨h3, h4⟩ := ih (dutyStepLog r.2 y n d).1.1 (o' ++ (dutyStepLog r.2 y n d).1.2) []
        ([] ++ (dutyStepLog r.2 y n d).2)
      refine ⟨h1.trans h3.symm, ?_⟩
      change (ds.foldl F (((dutyStepLog r.2 y n d).1.1, o ++ (dutyStepLog r.2 y n d).1.2),
          l ++ (dutyStepLog r.2 y n d).2)).2 = l ++ (ds.foldl F
          (((dutyStepLog r.2 y n d).1.1, o' ++ (dutyStepLog r.2 y n d).1.2),
          [] ++ (dutyStepLog r.2 y n d).2)).2
      rw [h2, h4, List.nil_append, List.append_assoc]
  unfold runDutiesLog foldLog
  simp only [List.foldl_cons]
  obtain ⟨h1, h2⟩ := key ds (dutyStepLog r.2 y nd d).1.1 ([] ++ (dutyStepLog r.2 y nd d).1.2) []
    ([] ++ (dutyStepLog r.2 y nd d).2)
  exact ⟨h1, h2.trans (by rw [List.nil_append])⟩

/-- **A tick's log after its first entry.** At an awake, selected tick, the log starts with the
tick call's entry `e`, after which the node's record is `e`'s post-record; the rest of the log
leaves it or writes it (`LastWrite`). -/
private theorem lastWrite_tick_first (nd : EngineNode ep r.1) (y : V) (t : Time)
    (haw : r.1.awake y t = true) (hsel : r.2.ownKey y ∈ r.2.sel .localDuty) :
    ∃ (e : LogEntry (Family.params nd.st)) (rest : List (LogEntry (Family.params nd.st)))
      (U : Local ep (pubOf r.1)),
      (tickLog r.2 nd y t).2 = e :: rest ∧ U.node.ac.latestConfirmed = e.acPost.latestConfirmed ∧
        U.node.fg = nd.st.node.fg ∧
        LastWrite t U (tickLog r.2 nd y t).1.1.st rest := by
  let P := protoOf (epbsFamily ep) r.1
  let start : EngineNode ep r.1 := ⟨P.clock nd.st t (mempool r.2.inbox y t), nd.seen⟩
  obtain ⟨ds, hds⟩ : ∃ ds, P.duties t = .tick t :: ds := ⟨_, rfl⟩
  have hdsT : ∀ d ∈ ds, DutyAt t d :=
    fun d hd => duties_at (.inl (hds ▸ List.mem_cons_of_mem _ hd))
  have hr : P.role (.tick t) = .localDuty := rfl
  have hst : start.st.time = t := rfl
  let a := actLog start.st (.tick t)
  let b := releaseAllLog r.2 y (some (.tick t)) ⟨a.1.1, start.seen⟩
    (r.2.signedMsgs y (.tick t) a.1.2)
  have hu : dutyStepLog r.2 y start (.tick t) = (b.1, a.2 ++ b.2) := by
    have hk : r.2.ownKey y ∈ r.2.sel (P.role (.tick t)) := hr ▸ hsel
    rw (config := {transparency := .default}) [CallLog.dutyStepLog_msgs]
    exact ite_eq_left_of_eq_true _ _ (eq_true hk)
  obtain ⟨e, ha2, hea⟩ : ∃ e, a.2 = [e] ∧
      e.acPost.latestConfirmed = a.1.1.node.ac.latestConfirmed := ⟨_, rfl, rfl⟩
  have hat : a.1.1.time = t := by
    have h := congrArg Prod.snd (act_key_time start.st (.tick t))
    simp only at h
    have ha : a.1.1 = (act start.st (.tick t)).1 := congrArg Prod.fst (actLog_state _ _)
    rw [ha]
    exact h.trans hst
  obtain ⟨hbt, hab⟩ := lastWrite_releaseAll r y (some (.tick t)) (r.2.signedMsgs y (.tick t) a.1.2)
    ⟨a.1.1, start.seen⟩ hat
  obtain ⟨hc1, hc2⟩ := runDutiesLog_cons r y start (.tick t) ds
  rw [hu] at hc1 hc2
  have hmid := (lastWrite_runDuties r y b.1.1 ds hdsT hbt).2
  let R := runDutiesLog r.2 y start (P.duties t)
  have hRt : R.1.1.st.time = t :=
    (lastWrite_runDuties r y start (P.duties t) (fun d hd => duties_at (.inl hd)) hst).1
  have hfin := (lastWrite_releaseAll r y none (gossipCandidates P R.1.1.st t) R.1.1 hRt).2
  have hR1 : R.1.1 = (runDutiesLog r.2 y b.1.1 ds).1.1 := by
    change (runDutiesLog r.2 y start (P.duties t)).1.1 = _
    rw [hds]; exact hc1
  have hR2 : R.2 = (a.2 ++ b.2) ++ (runDutiesLog r.2 y b.1.1 ds).2 := by
    change (runDutiesLog r.2 y start (P.duties t)).2 = _
    rw [hds]; exact hc2
  refine ⟨e, b.2 ++ (runDutiesLog r.2 y b.1.1 ds).2 ++
    (releaseAllLog r.2 y none R.1.1 (gossipCandidates P R.1.1.st t)).2, a.1.1, ?_, ?_,
    rfl, ?_⟩
  · simp only [tickLog, haw, ↓reduceIte]
    change R.2 ++ (releaseAllLog r.2 y none R.1.1 (gossipCandidates P R.1.1.st t)).2 = _
    rw [hR2, ha2]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  · exact hea.symm
  · simp only [tickLog, haw, ↓reduceIte]
    change LastWrite t a.1.1
      (releaseAllLog r.2 y none R.1.1 (gossipCandidates P R.1.1.st t)).1.1.st _
    have h2 := hab.trans (hR1 ▸ hmid)
    exact (h2.trans (hR1 ▸ hfin))

private theorem lastWrite_event (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) :
    LastWrite (evtTime r j) (Reads.atCut r y j) (Reads.atCut r y (j + 1)) (eventLog r y j) := by
  refine (lastWrite_inv (evtTime r j) _).next_cut_valid hv
    ((digestsOk_iff _ _).mpr fun _ _ _ => trivial) (Q := LastWrite _ _) And.right (.of_eq rfl)
    (fun _ => ⟨rfl, .of_eq rfl⟩) (fun _ => ⟨rfl, .of_eq rfl⟩)
    (fun _ _ _ _ _ => trivial) (.of_eq rfl)

/-- **Across one event, the record of `y` is unchanged or is the last write of an AC entry of
the event's log.** -/
theorem lastWrite_atCut (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) :
    (Reads.atCut r y (j + 1)).node.ac.latestConfirmed =
        (Reads.atCut r y j).node.ac.latestConfirmed ∨
      ∃ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
        (eventLog r y j)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
        RecordWrite e ℓ (evtTime r j) (Reads.atCut r y (j + 1)).node.ac.latestConfirmed := by
  rcases (lastWrite_event r hv y j).1 with h | ⟨e, he, ℓ, hℓ, hw⟩
  · exact Or.inl h
  · obtain ⟨p, hp⟩ := List.getElem?_of_mem he
    exact Or.inr ⟨p, e, hp, ℓ, hℓ, hw⟩

/-- **Across one event, the record keeps every property closed under the event's writes**
(`RecPres`): a property of (store tree, record), monotone in the store, holding at cut `j`, holds
at cut `j + 1` when every selection of each AC entry of the event's log that does not extend a
record with the property, at the entry's store, has the property there. -/
theorem recPres_atCut (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) :
    RecPres (evtTime r j) (Reads.atCut r y j) (Reads.atCut r y (j + 1)) (eventLog r y j) :=
  (lastWrite_event r hv y j).2.2.2

/-- **The record kept after a tick's first entry** (`RecPres` for the rest of the tick). At an
awake, selected tick event `g` of `y` with first entry `e`: a property of (store tree, record),
monotone in the store, holding of `e`'s post-record at the cut's store holds at cut `g + 1` when
every selection of each AC entry at a later position of the log that does not extend a record
with the property, at the entry's store, has the property there. -/
theorem tick_recPres_after_first (y : V) {g : Nat} {t : Time}
    (he : r.2.events[g]? = some (.tick y t)) (haw : r.1.awake y t = true)
    (hsel : r.2.ownKey y ∈ r.2.sel .localDuty) :
    ∃ e, (eventLog r y g)[0]? = some e ∧
      ∀ G : Set (Beacon (Fintype.card V)) → Node → Prop, (∀ S S' c, S ⊆ S' → G S c → G S' c) →
      (∀ p, 0 < p → ∀ e' ∈ (eventLog r y g)[p]?, ∀ ℓ, e'.cut = .ac ℓ →
        ∀ st : Goldilocks.Store (Family.params (Reads.atCut r y g)).toParams
          (epbsAC (Family.params (Reads.atCut r y g))).Payload,
        ℓ.frame = st.toFrame → st.tree ⊆ (Reads.atCut r y (g + 1)).node.fg.tree →
        StoreOk st → ∀ x, ACSelect e'.acPre ℓ.frame (evtTime r g) ℓ.call ℓ.emits e'.acPost x →
          ∀ cur, G st.tree cur → ¬ Extends (eraseFrame ℓ.frame) x cur → G st.tree x) →
      StoreOk (Reads.atCut r y g).node.fg →
      G (Reads.atCut r y g).node.fg.tree e.acPost.latestConfirmed →
      G (Reads.atCut r y (g + 1)).node.fg.tree
        (Reads.atCut r y (g + 1)).node.ac.latestConfirmed := by
  have ht : evtTime r g = t := by simp only [evtTime, Model.Run.cutTime, he, Event.time]
  have hlog : eventLog r y g = (tickLog r.2 (r.2.stateBefore g y) y t).2 := by
    simp only [eventLog, he, ↓reduceIte]
  have hcut : Reads.atCut r y (g + 1) = (tickLog r.2 (r.2.stateBefore g y) y t).1.1.st := by
    unfold Reads.atCut
    rw [r.2.stateBefore_succ he]
    simp only [Model.Run.step, Function.update_self]
    rw [← tickLog_state]
  obtain ⟨e, rest, U, hes, hU, hst, hw⟩ :=
    lastWrite_tick_first r (r.2.stateBefore g y) y t haw hsel
  refine ⟨e, by rw [hlog, hes]; rfl, fun G hm hS hok h0 => ?_⟩
  rw [hcut]
  refine hw.2.2.2 (by rw [hst]; exact hok) G hm
    (fun e' he' ℓ hℓ st hf hstU hsok x hx cur hcur hn => ?_) ?_
  · obtain ⟨p, hp⟩ := List.getElem?_of_mem he'
    exact hS (p + 1) (by omega) e' (by rw [hlog, hes]; simpa using hp) ℓ hℓ st hf
      (hcut ▸ hstU) hsok x (by rw [ht]; exact hx) cur hcur hn
  · rw [hU, hst]
    exact h0

/-- **The writer of the record at a cut.** The record of `y` at cut `i` is the genesis node, or
the value written (`RecordWrite`) by the AC entry at position `p` of `y`'s log of an event
`j < i`. -/
theorem latestConfirmed_writer (hv : (epbsSystem ep V).Valid r) (y : V) :
    ∀ i, (Reads.atCut r y i).node.ac.latestConfirmed = ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ j < i, ∃ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
        (eventLog r y j)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
          RecordWrite e ℓ (evtTime r j) (Reads.atCut r y i).node.ac.latestConfirmed := by
  intro i
  induction i with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rcases lastWrite_atCut r hv y j with h | ⟨p, e, he, ℓ, hℓ, hw⟩
    · rw [h]
      rcases ih with h' | ⟨j', hj', p, e, he, ℓ, hℓ, hw⟩
      · exact Or.inl h'
      · exact Or.inr ⟨j', by omega, p, e, he, ℓ, hℓ, hw⟩
    · exact Or.inr ⟨j, Nat.lt_succ_self j, p, e, he, ℓ, hℓ, hw⟩

end EngineLog

end Consensus.EpbsGoldilocks.Compat

end
