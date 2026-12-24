module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers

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
/-- The states that the optimistic steps of the call `c` with emissions `es` read: after an own
HEAD, an inbound message or a block. -/
private def OptInput (A : State sp.n) (t : Time) (c : (epbsAC sp).Call) (es : List (AC.Em sp))
    (U : State sp.n) : Prop :=
  (∃ h ∈ es, ∃ v, h.msg = .head v ∧ U = AC.receive sp h.readPoint t h.msg) ∨
    (∃ m, c = .message m ∧ U = AC.receive sp (eraseState A) t m) ∨
    ∃ B, c = .block B ∧
      U = (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
        eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})

/-- How one AC call `c` at time `t` from `A` (frame `Ψ`, emissions `es`) to `A'` wrote `x` into
the record: an optimistic selection of `x` on an exact input `U`, or a regular confirmation of
`x` in a tally the call appended, not vetoed. Either way `x` does not extend the record it
replaces, and the record that an optimistic step replaces has the property `G`. -/
private def ACWrite (G : Node → Prop) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) (es : List (AC.Em sp)) (A' : State sp.n) (x : Node) : Prop :=
  (∃ U, OptInput A t c es U ∧
    Confirmation.optimisticSelect sp (eraseFrame Ψ) t (AC.joined sp U t)
      (AC.veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some x ∧
    ¬ Extends (eraseFrame Ψ) x U.latestConfirmed ∧ G U.latestConfirmed) ∨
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

/-- A regular confirmation appends one tally, and it leaves the record or writes that tally's
confirmation. -/
private theorem regular_lc (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    ∃ q, (AC.regular sp A Φ t s).tallies = q :: A.tallies ∧
      ((AC.regular sp A Φ t s).latestConfirmed = A.latestConfirmed ∨
        q.kind = .regular ∧ q.frame = Φ ∧ Confirmation.getConfirmation q.frame q.slot q.heads =
          some (AC.regular sp A Φ t s).latestConfirmed ∧
        ¬ AC.veto sp A Φ t (AC.regular sp A Φ t s).latestConfirmed ∧
        ¬ Extends Φ (AC.regular sp A Φ t s).latestConfirmed A.latestConfirmed) := by
  classical
  unfold AC.regular
  dsimp only
  split
  · exact ⟨_, rfl, .inl rfl⟩
  rename_i x hx
  split
  · exact ⟨_, rfl, .inl rfl⟩
  rename_i hv
  unfold AC.record
  split
  · exact ⟨_, rfl, .inl rfl⟩
  · rename_i he
    exact ⟨_, rfl, .inr ⟨rfl, rfl, hx, hv, he⟩⟩

/-- **Every AC call but a restart keeps a property of the record that each of its writes has.** -/
private theorem write_step (G : Node → Prop) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (self : Fin sp.n) (c : (epbsAC sp).Call) (hc : c ≠ .restart) (hA : G A.latestConfirmed)
    (h : ∀ x, ACWrite G A Ψ t c ((epbsAC sp).step self A Ψ t c).2
      ((epbsAC sp).step self A Ψ t c).1 x → G x) :
    G ((epbsAC sp).step self A Ψ t c).1.latestConfirmed := by
  classical
  have opt {es A' U} (h : ∀ x, ACWrite G A Ψ t c es A' x → G x) (hi : OptInput A t c es U)
      (hU : G U.latestConfirmed) : G (AC.optimistic sp U (eraseFrame Ψ) t).latestConfirmed := by
    rcases optimistic_lc U (eraseFrame Ψ) t with e | ⟨hs, he⟩
    · rw [e]; exact hU
    · exact h _ (.inl ⟨U, hi, hs, he, hU⟩)
  have head {B : State sp.n} (hB : G B.latestConfirmed)
      (h : ∀ x, ACWrite G A Ψ t c (AC.tryHead sp B (eraseFrame Ψ) t self).2
        (AC.tryHead sp B (eraseFrame Ψ) t self).1 x → G x) :
      G (AC.tryHead sp B (eraseFrame Ψ) t self).1.latestConfirmed := by
    revert h
    unfold AC.tryHead
    dsimp only
    split
    · exact fun _ => hB
    have hl : G (AC.walk sp B (eraseFrame Ψ) t false).1.latestConfirmed := hB
    generalize AC.walk sp B (eraseFrame Ψ) t false = w at hl
    obtain ⟨U, H, d⟩ := w
    dsimp only at hl ⊢
    split
    · exact fun _ => hB
    split
    · exact fun _ => hl
    · exact fun h => opt h (.inl ⟨_, List.mem_singleton_self _, _, rfl, rfl⟩)
        (by rw [(AC.receive_locks _).2]; exact hl)
  cases c with
  | restart => exact absurd rfl hc
  | toFG => exact hA
  | proposal =>
    change G (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.latestConfirmed
    unfold AC.proposal
    dsimp only
    split <;> exact hA
  | message m =>
    exact head (opt h (.inr (.inl ⟨m, rfl, rfl⟩)) (by rw [(AC.receive_locks m).2]; exact hA)) h
  | block B => exact head (opt h (.inr (.inr ⟨B, rfl, rfl⟩)) (by split <;> exact hA)) h
  | tick =>
    -- the regular update, then (maybe) a PTC walk that adds a tally and keeps the record
    have reg {V A' : State sp.n} {es} (hV : V = eraseState A ∨
        V = AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1))
        (hl : A'.latestConfirmed = V.latestConfirmed) (qs) (hqs : A'.tallies = qs ++ V.tallies)
        (h : ∀ x, ACWrite G A Ψ t .tick es A' x → G x) : G A'.latestConfirmed := by
      rcases hV with rfl | rfl
      · rw [hl]; exact hA
      obtain ⟨q, hq, e | hw⟩ := regular_lc (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)
      · rw [hl, e]; exact hA
      · refine h _ (.inr ⟨q, ?_, hl ▸ hw⟩)
        have hT : A'.tallies = (qs ++ [q]) ++ A.tallies := by
          rw [hqs, hq, List.append_assoc]; rfl
        rw [hT, List.length_append, Nat.add_sub_cancel, List.take_left]
        exact List.mem_append_right _ (List.mem_singleton_self _)
    revert h
    change (∀ x, ACWrite G A Ψ t .tick (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).2
      (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1 x → G x) →
        G (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1.latestConfirmed
    unfold AC.tick
    dsimp only
    split
    · exact fun _ => hA
    split
    · exact head (B := eraseState A) hA
    split
    · generalize hV : (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)) = V
      have hV := hV ▸ ite_eq_or_eq (sp.slot t = 0) (eraseState A) _
      split
      · exact reg hV rfl [_] rfl
      · exact reg hV rfl [] rfl
    · exact fun _ => hA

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
    Good ((epbsAC sp).step self A Ψ t c).1.latestConfirmed :=
  write_step Good A Ψ t self c hc hA fun x h => h.elim
    (fun ⟨_, hi, hs, he, hU⟩ => hsel x (.inl ⟨_, hi, hs⟩) _ hU he)
    fun ⟨q, hq, hk, hf, hg, _, he⟩ => hsel x (.inr ⟨q, hq, hk, hf, hg⟩) _ hA he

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

/-- An AC call other than a restart keeps the record, or its entry writes it. -/
private theorem lastWrite_call (L : Local ep p) (o : Origin p.n)
    (nd : Goldilocks.NodeState (epbsAC (params L))) (hnd : nd.ac = L.node.ac) (t : Time)
    (c : (epbsAC (params L)).Call) (hc : c ≠ .restart)
    (pre : List (Goldilocks.Cut (epbsAC (params L)))) (U : Local ep p)
    (hU : U.node = (Goldilocks.Node.acCall L.key nd t c).1)
    (hs : L.node.fg.tree ⊆ nd.fg.tree := by exact fun _ h => h)
    (hpcl : StoreOk L.node.fg → StoreOk nd.fg := by exact fun h => h) :
    LastWrite t L U (entries L o ((Goldilocks.Node.acCall L.key nd t c).1,
      pre ++ [(Goldilocks.Node.acCall L.key nd t c).2])) := by
  obtain ⟨fg, ac, rc⟩ := nd
  change ac = L.node.ac at hnd
  subst hnd
  have hUfg : U.node.fg = fg := by rw [hU]; rfl
  have hmem : (acEntry o L.key ⟨fg, L.node.ac, rc⟩ t c : LogEntry (params L)) ∈ entries L o
      ((Goldilocks.Node.acCall L.key ⟨fg, L.node.ac, rc⟩ t c).1,
        pre ++ [(Goldilocks.Node.acCall L.key ⟨fg, L.node.ac, rc⟩ t c).2]) :=
    List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  refine ⟨?_, hUfg ▸ hs, fun h => hUfg ▸ hpcl h, fun hpc G hm hsel h0 => ?_⟩
  · rw [hU]
    refine (write_step (fun x => x = L.node.ac.latestConfirmed ∨
      ACWrite (fun _ => True) _ _ t c _ _ x) L.node.ac fg.toFrame t L.key c hc (.inl rfl)
        fun x h => .inr (h.imp_left fun ⟨V, hi, hx, he, _⟩ => ⟨V, hi, hx, he, trivial⟩)).imp_right
          fun h => ?_
    exact ⟨_, hmem, _, rfl, rfl, h.imp_left fun ⟨V, hi, hx, he, _⟩ => ⟨V, hi, hx, he⟩⟩
  · have hG := hsel _ hmem _ rfl fg rfl (by rw [hUfg]) (hpcl hpc)
    rw [hU]
    exact good_step (G fg.tree) L.node.ac fg.toFrame t L.key c hc hG (hm _ _ _ hs h0)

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

/-- After the first calls `ℓ₀`, which end in the state `U`, the steps of an event at `t` keep or
write the record. -/
private theorem lastWrite_inv (t : Time) (L₀ U : Local ep p) (ℓ₀ : List (LogEntry (params L₀))) :
    LogDutyInv L₀ (DutyAt t) AnyObj fun L ℓ =>
      L.time = t ∧ ∃ ℓ₁, ℓ = ℓ₀ ++ ℓ₁ ∧ LastWrite t U L ℓ₁ where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain := fun ⟨ht, ℓ₁, h, hw⟩ => ⟨ht, ℓ₁, h, List.append_nil ℓ₁ ▸ hw.trans (.of_eq rfl)⟩
  start u hd := fun ⟨_, ℓ₁, h, hw⟩ =>
    ⟨hd u (.inr rfl), ℓ₁, h, List.append_nil ℓ₁ ▸ hw.trans (.of_eq rfl)⟩
  step {L _ _ _} s := fun ⟨ht, ℓ₁, h, hw⟩ => by
    refine ⟨by cases s <;> exact ht, ℓ₁ ++ _, by rw [h, List.append_assoc], hw.trans ?_⟩
    obtain rfl := ht
    clear h hw
    cases s with
    | message o m _ g =>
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
  own {L _ _ _ _} s hd := fun ⟨ht, ℓ₁, h, hw⟩ => by
    refine ⟨by cases s <;> exact ht, ℓ₁ ++ _, by rw [h, List.append_assoc], hw.trans ?_⟩
    obtain rfl := ht
    clear h hw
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

set_option linter.unusedSectionVars false in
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
  let a := actLog start.st (.tick t)
  have hat : a.1.1.time = t := (congrArg Local.time (congrArg Prod.fst (actLog_state _ _))).trans
    (congrArg Prod.snd (act_key_time start.st (.tick t)))
  have h : EventInd r.2 y (DutyAt t) nd _ := (lastWrite_inv t nd.st a.1.1 a.2).eventInd
    ((digestsOk_iff _ _).mpr fun _ _ _ => trivial)
  have hd := h.releaseAll (some (.tick t)) (r.2.signedMsgs y (.tick t) a.1.2) ⟨a.1.1, start.seen⟩
    [] a.2 ⟨hat, [], (List.append_nil _).symm, .of_eq rfl⟩
  have hu := dutyStepLog_msgs r.2 y start (.tick t)
  rw [ite_eq_left_of_eq_true _ _ (eq_true (show r.2.ownKey y ∈ r.2.sel (P.role (.tick t)) from
    hsel))] at hu
  let R := runDutiesLog r.2 y start (.tick t :: ds)
  have hD : R.1.1.st.time = t ∧ ∃ ℓ₁, R.2 = a.2 ++ ℓ₁ ∧ LastWrite t a.1.1 R.1.1.st ℓ₁ :=
    h.duties ds (fun d hd => duties_at (.inl (hds ▸ List.mem_cons_of_mem _ hd)))
      ((dutyStepLog r.2 y start (.tick t)).1, (dutyStepLog r.2 y start (.tick t)).2)
      (by rw [hu]; exact hd)
  obtain ⟨-, rest, hr, hw⟩ := h.releaseAll none (gossipCandidates P R.1.1.st t)
    R.1.1 R.1.2 R.2 hD
  obtain ⟨e, he, hea⟩ : ∃ e, a.2 = [e] ∧
    e.acPost.latestConfirmed = a.1.1.node.ac.latestConfirmed := ⟨_, rfl, rfl⟩
  unfold tickLog
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true haw), hds]
  exact ⟨e, rest, a.1.1, hr.trans (by rw [he]; rfl), hea.symm, rfl, hw⟩

private theorem lastWrite_event (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) :
    LastWrite (evtTime r j) (Reads.atCut r y j) (Reads.atCut r y (j + 1)) (eventLog r y j) :=
  (lastWrite_inv (evtTime r j) _ (Reads.atCut r y j) []).next_cut_valid hv
    ((digestsOk_iff _ _).mpr fun _ _ _ => trivial) (Q := LastWrite _ _)
    (fun ⟨_, _, h, hw⟩ => h ▸ hw) (.of_eq rfl) (fun _ => ⟨rfl, [], rfl, .of_eq rfl⟩)
    (fun _ => ⟨rfl, [], rfl, .of_eq rfl⟩) (fun _ _ _ _ _ => trivial) (.of_eq rfl)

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
