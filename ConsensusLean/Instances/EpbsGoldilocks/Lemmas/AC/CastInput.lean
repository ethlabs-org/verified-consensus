module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DeclCorrespondence
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd

/-! # The pre-cast state of an emitted HEAD

`PreCast M pre post t q h A`: the tally `q` with the emitted HEAD `h` was produced by a concrete
`tryHead` call on the state `A` between `pre` and `post`: its walk, frame and pools; `A` keeps the
pools, blocks and payload evidence of `pre`, and `post` keeps those of `A`. Every AC call, local
action and run event appends only such tallies (`CastAppend`), so every emitted HEAD of an event has
its pre-cast state (`preCast_atCut`; `walkInput_of_head_cast` and the theorems after it). -/

public section

namespace Consensus.EpbsGoldilocks

variable (sp : Goldilocks.AC.ACParams)

/-! ## What an AC call keeps -/

/-- `post` keeps the pools, the payload evidence and the proposal receipts of `pre`, and its blocks,
possibly with their payment evidence erased. -/
private structure Kept {n : Nat} (pre post : State n) : Prop where
  heads : pre.heads ⊆ post.heads := by exact fun _ h => h
  blocks : ∀ e ∈ pre.blocks, e ∈ post.blocks ∨ (eraseBlock e.1, e.2) ∈ post.blocks := by
    exact fun _ => .inl
  ptc : pre.ptc ⊆ post.ptc := by exact fun _ h => h
  receipts : pre.proposalReceipts ⊆ post.proposalReceipts := by exact fun _ h => h
  envelopes : ∀ x ∈ pre.envelopes, x ∈ post.envelopes := by exact fun _ h => h
  observations : ∀ x ∈ pre.observations, x ∈ post.observations := by exact fun _ h => h

private theorem Kept.refl {n : Nat} (A : State n) : Kept A A := {}

private theorem Kept.of_eq {n : Nat} {A U : State n} (hh : U.heads = A.heads)
    (hb : U.blocks = A.blocks) (hp : U.ptc = A.ptc) (hr : U.proposalReceipts = A.proposalReceipts)
    (he : U.envelopes = A.envelopes) (ho : U.observations = A.observations) : Kept A U := by
  constructor <;> simp only [*] <;> first | exact fun _ h => h | exact fun _ => .inl

private theorem Kept.trans {n : Nat} {A U W : State n} (h : Kept A U) (h' : Kept U W) :
    Kept A W where
  heads := fun _ hx => h'.heads (h.heads hx)
  blocks e he := (h.blocks e he).elim (h'.blocks e) fun hU => .inr
    ((h'.blocks _ hU).elim id (by rw [eraseBlock_idem]; exact id))
  ptc := fun _ hx => h'.ptc (h.ptc hx)
  receipts := fun _ hx => h'.receipts (h.receipts hx)
  envelopes := fun x hx => h'.envelopes x (h.envelopes x hx)
  observations := fun x hx => h'.observations x (h.observations x hx)

def OptReceipts (P : State sp.n) (q : Tally sp.n) : Prop :=
  q.kind = .optimistic → ∀ a ∈ q.heads.support,
    (∃ B ∈ q.frame.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
      (B.slot = a.slot → a.target.status = .pending)) ∧
    (∃ B u, ((B, u) ∈ P.blocks ∨ (eraseBlock B, u) ∈ P.blocks) ∧ B.root = a.target.root) ∧
    (a.target.status = .full → ∃ E u, (E, u) ∈ P.envelopes ∧ ∃ B w,
      ((B, w) ∈ P.blocks ∨ (eraseBlock B, w) ∈ P.blocks) ∧ B.root = a.target.root ∧
        E.Binds B id)

theorem optReceipts_iff (P : State sp.n) (q : Tally sp.n) : OptReceipts sp P q ↔
    (q.kind = .optimistic → ∀ a ∈ q.heads.support,
      (∃ B ∈ q.frame.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
        (B.slot = a.slot → a.target.status = .pending)) ∧
      (∃ B u, ((B, u) ∈ P.blocks ∨ (eraseBlock B, u) ∈ P.blocks) ∧ B.root = a.target.root) ∧
      (a.target.status = .full → ∃ E u, (E, u) ∈ P.envelopes ∧ ∃ B w,
        ((B, w) ∈ P.blocks ∨ (eraseBlock B, w) ∈ P.blocks) ∧ B.root = a.target.root ∧
          E.Binds B id)) := Iff.rfl

/-- An optimistic read of `X`, whose blocks and envelopes `P` keeps, has its receipts in `P`. -/
private theorem OptReceipts.of_view {X P : State sp.n} {q : Tally sp.n} {s : Nat}
    (hq : q.heads = X.headView q.frame s ⊤) (hK : Kept X P) : OptReceipts sp P q := by
  intro _ a ha
  rw [hq] at ha
  obtain ⟨h1, ⟨B, u, hB, hr, -⟩, h3⟩ := AC.headStamp_lt_iff.mp (AC.mem_read_support.mp ha).2
  refine ⟨h1, ⟨B, u, hK.blocks _ hB, hr⟩, fun hf => ?_⟩
  obtain ⟨E, u, hE, -, B, w, hB, hr, hb⟩ := h3 hf
  exact ⟨E, u, hK.envelopes _ hE, B, w, hK.blocks _ hB, hr, hb⟩

private theorem headView_pooled {A : State sp.n} {Φ : Frame sp.n} {s : Nat}
    {cut : Goldilocks.AC.ETime} {a : HeadVote sp.n} (ha : a ∈ (A.headView Φ s cut).support) :
    ∃ u, (a, u) ∈ A.heads :=
  let ⟨u, hu, _⟩ := AC.mem_read_held.mp (AC.mem_read_support.mp ha).1
  ⟨u, hu⟩

/-- The blocks in the log of `A`, without their payment evidence. -/
private def logTree {n : Nat} (A : State n) : Set (Beacon n) :=
  {B | ∃ e ∈ A.blocks, eraseBlock e.1 = B}

private theorem Kept.logTree {n : Nat} {A U : State n} (h : Kept A U) :
    logTree A ⊆ logTree U := by
  rintro _ ⟨e, he, rfl⟩
  exact (h.blocks e he).elim (fun h => ⟨e, h, rfl⟩) fun h => ⟨_, h, eraseBlock_idem _⟩

/-- `x` refines `y` in the block log of `A`. -/
private def LogExtends {n : Nat} (A : State n) (x y : Node) : Prop :=
  ∀ F, Extends ⟨logTree A, F, ∅⟩ x y

private theorem LogExtends.mono {n : Nat} {A U : State n} (hK : Kept A U) {x y : Node}
    (h : LogExtends A x y) : LogExtends U x y := fun F => extends_mono hK.logTree (h F)

private theorem LogExtends.of_extends {n : Nat} {A : State n} {Φ : Frame n}
    (hΦ : ∀ B ∈ Φ.tree, ∃ t, (B, t) ∈ A.blocks) {x y : Node} (h : Extends Φ x y) :
    LogExtends A x y := by
  have hin : ∀ B ∈ Φ.tree, eraseBlock B ∈ logTree A := fun B hB =>
    let ⟨t, ht⟩ := hΦ B hB; ⟨(B, t), ht, rfl⟩
  intro F
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨B, hB, hr, he⟩ := he
    exact ih.tail ⟨_, hin B hB, hr, he.imp_right fun ⟨hp, C, hC, hc⟩ => ⟨hp, _, hin C hC, hc⟩⟩

/-! ## Tallies appended by a call -/

/-- `post` has the tallies of `pre` and newer ones in front. -/
private def Grew {n : Nat} (pre post : State n) : Prop := ∃ qs, post.tallies = qs ++ pre.tallies

/-- The tally `q` was appended after `pre`. -/
private def Since {n : Nat} (pre post : State n) (q : Tally n) : Prop :=
  ∃ xs ys, post.tallies = (ys ++ q :: xs) ++ pre.tallies

private theorem since_iff {n : Nat} {pre post : State n} {qs} (h : post.tallies = qs ++ pre.tallies)
    {q : Tally n} : Since pre post q ↔ q ∈ qs := by
  refine ⟨fun ⟨xs, ys, h'⟩ => ?_, fun hq => ?_⟩
  · rw [List.append_cancel_right (h.symm.trans h')]
    simp
  · obtain ⟨ys, xs, rfl⟩ := List.append_of_mem hq
    exact ⟨xs, ys, h⟩

private theorem since_trans {n : Nat} {A U W : State n} (h : Grew A U) (h' : Grew U W)
    {q : Tally n} : Since A W q ↔ Since U W q ∨ Since A U q := by
  obtain ⟨xs, hx⟩ := h
  obtain ⟨ys, hy⟩ := h'
  rw [since_iff hx, since_iff hy, ← List.mem_append,
    since_iff (by rw [hy, hx, List.append_assoc])]

/-! ## Locks and the voting guard -/

/-- Every lock of `post` is a lock of `pre` moved down, keeping its slot, kind and expiry, or below
a confirmation of a regular or optimistic read appended since `pre` whose ballots are pooled. -/
private def LockMoved (pre post : State sp.n) : Prop :=
  ∀ l ∈ post.locks,
    (∃ l₀ ∈ pre.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
      LogExtends post l.target l₀.target) ∨
    ∃ q, Since pre post q ∧ q.slot = l.slot ∧ (q.kind = .optimistic → l.fast = true) ∧
      (∃ x, Compat.Confirms sp q x ∧ LogExtends post l.target x) ∧
      (∀ B ∈ q.frame.tree, eraseBlock B ∈ logTree post) ∧
      ∀ c ∈ q.heads.held ∪ q.heads.support, c.slot = q.slot ∧ ∃ u, (c, u) ∈ post.heads

private theorem LockMoved.of_locks {A U : State sp.n} (hl : U.locks = A.locks) :
    LockMoved sp A U := fun l hlU =>
  .inl ⟨l, hl ▸ hlU, rfl, rfl, rfl, fun _ => .refl⟩

private theorem LockMoved.trans {A U W : State sp.n} (h₁ : LockMoved sp A U)
    (h₂ : LockMoved sp U W) (hK : Kept U W) (hg : Grew A U) (hg' : Grew U W) :
    LockMoved sp A W := by
  intro l hl
  rcases h₂ l hl with ⟨l₁, hl₁, hs₁, hf₁, he₁, hx₁⟩ | ⟨q, hq, h⟩
  · rcases h₁ l₁ hl₁ with
      ⟨l₀, hl₀, hs₀, hf₀, he₀, hx₀⟩ | ⟨q, hq, hqs, hko, ⟨x, hc, hx⟩, hlog, hp⟩
    · exact .inl ⟨l₀, hl₀, hs₀.trans hs₁, hf₀.trans hf₁, he₀.trans he₁,
        fun F => (hx₁ F).trans (hx₀.mono hK F)⟩
    · exact .inr ⟨q, (since_trans hg hg').mpr (.inr hq), hqs.trans hs₁, fun hk => hf₁ ▸ hko hk,
        ⟨x, hc, fun F => (hx₁ F).trans (hx.mono hK F)⟩, fun B hB => hK.logTree (hlog B hB),
        fun c hc => (hp c hc).imp_right fun ⟨u, hu⟩ => ⟨u, hK.heads hu⟩⟩
  · exact .inr ⟨q, (since_trans hg hg').mpr (.inl hq), h⟩

/-- A write step of an AC call in its frame, whose blocks the pre-call state holds, is a
lock move. -/
private theorem LockMoved.of_writeStep {A U : State sp.n} {Φ : Frame sp.n}
    (hW : Compat.WriteStep Φ A U) (hΦ : ∀ B ∈ Φ.tree, ∃ t, (B, t) ∈ A.blocks) (hK : Kept A U) :
    LockMoved sp A U := by
  obtain ⟨-, qs, hqs, hS⟩ := Compat.writeStep_iff.mp hW
  intro l hl
  rcases hS l hl with ⟨l₀, hl₀, hf, hs, hx, he⟩ | ⟨q, hq, rfl, hqs₁, hko, hw, -, hp⟩
  · exact .inl ⟨l₀, hl₀, hs, hf, he, (LogExtends.of_extends hΦ hx).mono hK⟩
  · obtain ⟨x, hx, hc⟩ := Compat.writes_iff.mp hw
    exact .inr ⟨q, (since_iff hqs).mpr hq, hqs₁, hko,
      ⟨x, hc, (LogExtends.of_extends hΦ hx).mono hK⟩,
      fun B hB => let ⟨t, ht⟩ := hΦ B hB; hK.logTree ⟨(B, t), ht, rfl⟩, hp⟩

/-- From a guard at most the slot of `t`: the guard grows and stays at most that slot, and every new
HEAD entry has a source in `M` or names a slot at most the new guard. -/
private def Guard (M : HeadVote sp.n → Prop) (pre post : State sp.n) (t : Time) : Prop :=
  pre.voted ≤ sp.slot t → pre.voted ≤ post.voted ∧ post.voted ≤ sp.slot t ∧
    ∀ x ∈ post.heads, x ∈ pre.heads ∨ M x.1 ∨ (x.1.slot : Int) ≤ post.voted

section Calls

variable {sp} {M : HeadVote sp.n → Prop} {t : Time}

private theorem Guard.trans {A U W : State sp.n} (h₁ : Guard sp M A U t)
    (h₂ : Guard sp M U W t) : Guard sp M A W t := by
  intro hA
  obtain ⟨a1, a2, a3⟩ := h₁ hA
  obtain ⟨b1, b2, b3⟩ := h₂ a2
  exact ⟨a1.trans b1, b2, fun x hx => (b3 x hx).elim
    (fun hU => (a3 x hU).imp_right (.imp_right (·.trans b1))) .inr⟩

/-- An unmoved guard, when every new HEAD entry has a source or names a slot at most the guard. -/
private theorem Guard.of_voted {A U : State sp.n} (hv : U.voted = A.voted)
    (hh : ∀ x ∈ U.heads, x ∈ A.heads ∨ M x.1 ∨ (x.1.slot : Int) ≤ A.voted) :
    Guard sp M A U t := by
  unfold Guard
  rw [hv]
  exact fun h => ⟨le_rfl, h, hh⟩

/-- A guard at the slot stays there. -/
private theorem Guard.eq {A U : State sp.n} (h : Guard sp M A U t) (hA : A.voted = sp.slot t) :
    U.voted = sp.slot t :=
  have ⟨h1, h2, _⟩ := h hA.le
  le_antisymm h2 (hA ▸ h1)

/-! ## The invariant of the calls -/

variable (sp M) in
/-- What the calls at time `t` change from `pre` to `post`, apart from the tallies they append. -/
private structure Grown (pre post : State sp.n) (t : Time) : Prop extends Kept pre post where
  mayHead : post.mayHead = pre.mayHead
  locks : LockMoved sp pre post
  guard : Guard sp M pre post t
  tallies : Grew pre post

private theorem Grown.refl (A : State sp.n) : Grown sp M A A t :=
  ⟨.refl A, rfl, .of_locks sp rfl, .of_voted rfl fun _ => .inl, [], rfl⟩

private theorem Grown.trans {A U W : State sp.n} (h : Grown sp M A U t) (h' : Grown sp M U W t) :
    Grown sp M A W t :=
  ⟨h.toKept.trans h'.toKept, h'.mayHead.trans h.mayHead,
    h.locks.trans sp h'.locks h'.toKept h.tallies h'.tallies, h.guard.trans h'.guard,
    let ⟨xs, hx⟩ := h.tallies; let ⟨ys, hy⟩ := h'.tallies
    ⟨ys ++ xs, by rw [hy, hx, List.append_assoc]⟩⟩

/-- `q` is an optimistic read only of a state whose pools and blocks `post` keeps. -/
private def ReadOf (post : State sp.n) (q : Tally sp.n) : Prop :=
  q.kind = .optimistic → ∃ X s, q.heads = X.headView q.frame s ⊤ ∧ Kept X post

private theorem ReadOf.mono {U W : State sp.n} {q : Tally sp.n} (h : ReadOf U q)
    (hK : Kept U W) : ReadOf W q := fun hk =>
  let ⟨X, s, hq, hX⟩ := h hk; ⟨X, s, hq, hX.trans hK⟩

private theorem ReadOf.pooled {U : State sp.n} {q : Tally sp.n} (h : ReadOf U q)
    (hk : q.kind = .optimistic) : ∀ c ∈ q.heads.support, ∃ u, (c, u) ∈ U.heads := by
  obtain ⟨X, s, hq, hX⟩ := h hk
  rw [hq]
  exact fun c hc => (headView_pooled sp hc).imp fun _ => (hX.heads ·)

/-- The frame `Φ` of a call on `A`: anchored at its root, with distinct roots, all of its blocks
and their declarations logged in `A`, and no other logged block at their roots. -/
private structure Framed (Φ : Frame sp.n) (A : State sp.n) : Prop where
  anchored : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y
  roots : Set.InjOn Goldilocks.Block.root Φ.tree
  root : Φ.F ∈ Φ.tree
  logged : ∀ B ∈ Φ.tree, ∃ t, (B, t) ∈ A.blocks
  unique : ∀ B t, (B, t) ∈ A.blocks → ∀ D ∈ Φ.tree, D.root = B.root → D = B
  declared : ∀ B ∈ Φ.tree, A.declarations B.root = declOf B

private theorem Framed.congr {Φ : Frame sp.n} {A U : State sp.n} (h : Framed Φ A)
    (hb : U.blocks = A.blocks) (hd : U.declarations = A.declarations) : Framed Φ U :=
  ⟨h.anchored, h.roots, h.root, hb ▸ h.logged, hb ▸ h.unique, hd ▸ h.declared⟩

variable (sp M) in
/-- The pre-cast state `A` of the HEAD `h` emitted in the tally `q` between `pre` and `post`, by
calls at time `t`: the state that the emitting `tryHead` reads. -/
private structure PreCast (pre post : State sp.n) (t : Time) (q : Tally sp.n) (h : HeadVote sp.n)
    (A : State sp.n) : Prop where
  grown : Grown sp M pre A t
  kept : Kept A post
  kind : q.kind = .voter
  time : q.time = t
  slot : h.slot = sp.slot q.time
  deadline : q.time ≤ sp.ts (sp.slot q.time) + sp.Δ
  joined : AC.joined sp A q.time
  walk : WalkInput sp q false A
  framed : Framed q.frame A
  emits : ∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h
  fresh : A.voted ≠ (sp.slot q.time : Int)
  before : ∀ q', Since pre A q' → q'.emittedHead = none ∧ ReadOf A q'
  after : ∃ ys, post.tallies = ys ++ q :: A.tallies ∧ ∀ q' ∈ ys, q'.emittedHead = none
  voted : post.voted = sp.slot t

variable (sp M) in
/-- The calls at time `t` between `pre` and `post` append only tallies with their pre-cast state and
reads of kept states. -/
private structure CastAppend (pre post : State sp.n) (t : Time) : Prop
    extends Grown sp M pre post t where
  casts : ∀ q, Since pre post q → ∀ h, q.emittedHead = some h → ∃ A, PreCast sp M pre post t q h A
  reads : ∀ q, Since pre post q → ReadOf post q

/-- A tally appended before `U`, at whose guard a cast happened, forbids a later cast. -/
private theorem CastAppend.no_cast {A U : State sp.n} (h : CastAppend sp M A U t)
    {S : State sp.n} (hg : Guard sp M U S t) (hS : S.voted ≠ (sp.slot t : Int)) {q : Tally sp.n}
    (hq : Since A U q) : q.emittedHead = none := by
  cases hh : q.emittedHead with
  | none => rfl
  | some b => exact (hS (hg.eq (h.casts q hq b hh).choose_spec.voted)).elim

private theorem CastAppend.trans {A U W : State sp.n} (h₁ : CastAppend sp M A U t)
    (h₂ : CastAppend sp M U W t) : CastAppend sp M A W t where
  toGrown := h₁.toGrown.trans h₂.toGrown
  casts q hq h hh := by
    rcases (since_trans h₁.tallies h₂.tallies).mp hq with hq | hq
    · obtain ⟨S, c⟩ := h₂.casts q hq h hh
      refine ⟨S, { c with
        grown := h₁.toGrown.trans c.grown
        before := fun q' hq' => ?_ }⟩
      rcases (since_trans h₁.tallies c.grown.tallies).mp hq' with hq' | hq'
      · exact c.before q' hq'
      · exact ⟨h₁.no_cast c.grown.guard (c.time ▸ c.fresh) hq',
          (h₁.reads q' hq').mono c.grown.toKept⟩
    · obtain ⟨S, c⟩ := h₁.casts q hq h hh
      obtain ⟨ys, hy, hn⟩ := c.after
      obtain ⟨zs, hz⟩ := h₂.tallies
      refine ⟨S, { c with
        kept := c.kept.trans h₂.toKept
        voted := h₂.guard.eq c.voted
        after := ⟨zs ++ ys, by rw [hz, hy, List.append_assoc], fun q' hq' => ?_⟩ }⟩
      refine (List.mem_append.mp hq').elim (fun hq' => ?_) (hn q')
      cases hh' : q'.emittedHead with
      | none => rfl
      | some b =>
        obtain ⟨S', c'⟩ := h₂.casts q' ((since_iff hz).mpr hq') b hh'
        exact (c'.fresh (c'.time ▸ c'.grown.guard.eq c.voted)).elim
  reads q hq := ((since_trans h₁.tallies h₂.tallies).mp hq).elim (h₂.reads q)
    fun hq => (h₁.reads q hq).mono h₂.toKept

/-- A call that casts nothing. -/
private theorem CastAppend.quiet {A U : State sp.n} (hk : Kept A U) (hm : U.mayHead = A.mayHead)
    (hl : LockMoved sp A U) (hg : Guard sp M A U t) {qs} (hqs : U.tallies = qs ++ A.tallies)
    (hn : ∀ q ∈ qs, q.emittedHead = none ∧
      (q.kind = .optimistic → ∃ s, q.heads = A.headView q.frame s ⊤)) : CastAppend sp M A U t :=
  ⟨⟨hk, hm, hl, hg, qs, hqs⟩, fun q hq h hh => (by
      rw [(hn q ((since_iff hqs).mp hq)).1] at hh; cases hh),
    fun q hq ho => let ⟨s, hs⟩ := (hn q ((since_iff hqs).mp hq)).2 ho; ⟨A, s, hs, hk⟩⟩

/-- A change of fields that the casts do not read, or an erasure of payment evidence. -/
private theorem CastAppend.same {A U : State sp.n} (hk : Kept A U)
    (hh : U.heads = A.heads := by rfl) (hv : U.voted = A.voted := by rfl)
    (hm : U.mayHead = A.mayHead := by rfl) (hl : U.locks = A.locks := by rfl)
    (ht : U.tallies = A.tallies := by rfl) : CastAppend sp M A U t :=
  .quiet hk hm (.of_locks sp hl) (.of_voted hv (hh ▸ fun _ => .inl)) (qs := []) ht
    (List.forall_mem_nil _)

private theorem CastAppend.refl (A : State sp.n) : CastAppend sp M A A t := .same (.refl A)

/-- Erasing payment evidence keeps a state. -/
private theorem kept_erase {n : Nat} (A : State n) : Kept A (eraseState A) :=
  { blocks := fun _ he => .inr (List.mem_map_of_mem (f := Prod.map eraseBlock id) he) }

/-! ## The AC calls -/

private theorem pool_receive {n : Nat} {α : Type} (pool : Pool n α) (t : Time) (ok) (v) :
    pool ⊆ pool.receive sp t ok v ∧ ∀ x ∈ pool.receive sp t ok v, x ∈ pool ∨ x.1 = v := by
  classical
  unfold Pool.receive
  dsimp only
  split
  · refine ⟨List.subset_cons_self _ _, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    exacts [.inr rfl, .inl hx]
  · exact ⟨fun _ h => h, fun _ => .inl⟩

/-- Receiving a message keeps the state and pools only that message. -/
private theorem receive_kept (A : State sp.n) (t : Time) (m : Message sp.n) :
    Kept A (AC.receive sp A t m) ∧
      ∀ x ∈ (AC.receive sp A t m).heads, x ∈ A.heads ∨ m = .head x.1 := by
  classical
  cases m with
  | head v =>
    have h := pool_receive (sp := sp) A.heads t (fun _ => True) v
    exact ⟨{ heads := h.1 }, fun x hx => (h.2 x hx).imp_right fun h => by rw [h]⟩
  | ptc v => exact ⟨{ ptc := (pool_receive A.ptc t (fun _ => True) v).1 }, fun _ => .inl⟩
  | bid _ => simp only [AC.receive]; split <;> exact ⟨{}, fun _ => .inl⟩
  | observation _ => exact ⟨{}, fun _ => .inl⟩
  | envelope _ =>
    simp only [AC.receive]
    split
    · exact ⟨{}, fun _ => .inl⟩
    · refine ⟨{
        envelopes := fun _ h => List.mem_cons_of_mem _ h
        observations := ?_ }, fun _ => .inl⟩
      dsimp only
      split
      · exact fun _ h => h
      · exact fun _ h => List.mem_cons_of_mem _ h

private theorem optimistic_kept (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    Kept A (AC.optimistic sp A Φ t) :=
  .of_eq (AC.optimistic_heads sp A Φ t) (AC.optimistic_blocks sp A Φ t)
    (optimistic_pools sp A Φ t).2 (AC.optimistic_receipts sp A Φ t) (optimistic_envelopes sp A Φ t)
    (optimistic_observations sp A Φ t)

/-- The tally of an optimistic step reads the state of the step. -/
private theorem optimistic_read (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    ∃ qs, (AC.optimistic sp A Φ t).tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.emittedHead = none ∧ ∃ s, q.heads = A.headView q.frame s ⊤ := by
  classical
  have record (U : State sp.n) (x : Node) : (AC.record sp U Φ x).tallies = U.tallies := by
    unfold AC.record
    split <;> rfl
  suffices h : ∃ qs, (AC.optimistic sp A Φ t).tallies = qs ++ A.tallies ∧ ∀ q ∈ qs,
      q.emittedHead = none ∧ q.frame = Φ ∧ q.heads = A.headView Φ (sp.slot t) ⊤ from
    let ⟨qs, hqs, h⟩ := h
    ⟨qs, hqs, fun q hq => ⟨(h q hq).1, sp.slot t, (h q hq).2.1.symm ▸ (h q hq).2.2⟩⟩
  unfold AC.optimistic
  dsimp only
  split <;> split_ifs <;> first
    | exact ⟨[], rfl, by simp⟩
    | exact ⟨[_], rfl, by simp⟩
    | (simp only [record]; first | exact ⟨[], rfl, by simp⟩ | exact ⟨[_], rfl, by simp⟩)

/-- A regular step changes only the confirmations, the locks and the tallies. -/
@[elab_as_elim]
private theorem regular_ind {Q : State sp.n → Prop} (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (s : Nat) (h : ∀ sv lc lk (q : Tally sp.n), q.kind = .regular → q.emittedHead = none →
      Q {A with saved := sv, latestConfirmed := lc, locks := lk, tallies := q :: A.tallies}) :
    Q (AC.regular sp A Φ t s) := by
  classical
  unfold AC.regular AC.record
  dsimp only
  split
  · exact h _ _ _ _ rfl rfl
  · split_ifs <;> exact h _ _ _ _ rfl rfl

/-- The three outcomes of a HEAD attempt: nothing, a walk with no ballot, or a ballot `b` received
by its own node, followed by an optimistic step. -/
@[elab_as_elim]
private theorem tryHead_ind {Q : State sp.n → Prop} (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (k : Fin sp.n) (same : Q A)
    (walk : ∀ lk q, q.kind = .voter → q.emittedHead = none →
      Q {A with locks := lk, voted := sp.slot t, tallies := q :: A.tallies})
    (cast : ∀ U (q : Tally sp.n) (b : HeadVote sp.n), Kept A U → U.mayHead = A.mayHead →
      U.voted = sp.slot t → (∀ x ∈ U.heads, x ∈ A.heads ∨ x.1 = b) → b.slot = sp.slot t →
      U.tallies = q :: A.tallies → q.kind = .voter → Q (AC.optimistic sp U Φ t)) :
    Q (AC.tryHead sp A Φ t k).1 := by
  classical
  obtain ⟨lk, q, hW, hk, hn⟩ : ∃ lk q, (AC.walk sp A Φ t false).1 =
      {A with locks := lk, tallies := q :: A.tallies} ∧ q.kind = .voter ∧ q.emittedHead = none :=
    ⟨_, _, rfl, rfl, rfl⟩
  unfold AC.tryHead
  generalize AC.walk sp A Φ t false = w at hW
  obtain ⟨U, H, d⟩ := w
  obtain rfl : U = _ := hW
  dsimp only
  split; · exact same
  split; · exact same
  split
  · exact walk lk q hk hn
  · have key (b : HeadVote sp.n) (hb : b.slot = sp.slot t) : Q (AC.optimistic sp (AC.receive sp
        {A with locks := lk, voted := sp.slot t, tallies := {q with emittedHead := some b} ::
          A.tallies} t (.head b)) Φ t) :=
      have hp := pool_receive (sp := sp) A.heads t (fun _ => True) b
      cast _ _ b { heads := hp.1 } rfl rfl hp.2 hb rfl hk
    exact key _ rfl

/-- What a HEAD attempt changes: it pools only a ballot of a slot at most its guard; only its oldest
tally may emit, and then the guard is at the slot. -/
private theorem tryHead_facts (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    let U := (AC.tryHead sp A Φ t k).1
    Kept A U ∧ U.mayHead = A.mayHead ∧ (U.voted = A.voted ∨ U.voted = sp.slot t) ∧
      (∀ x ∈ U.heads, x ∈ A.heads ∨ (x.1.slot : Int) ≤ U.voted) ∧
      ∃ qs, U.tallies = qs ++ A.tallies ∧
        (∀ q ∈ qs, q.emittedHead ≠ none → U.voted = sp.slot t ∧
          ∃ rest, qs = rest ++ [q] ∧ ∀ q' ∈ rest, q'.emittedHead = none) ∧
        ∀ q ∈ qs, ReadOf U q := by
  refine tryHead_ind A Φ t k
    ⟨.refl A, rfl, .inl rfl, fun _ => .inl, [], rfl, List.forall_mem_nil _,
      List.forall_mem_nil _⟩ (fun lk q hk hn => ?_)
    fun X q₀ b hX hm hv hh hb ht hk => ?_
  · exact ⟨{}, rfl, .inr rfl, fun _ => .inl, [q], rfl,
      List.forall_mem_singleton.mpr fun h => (h hn).elim,
      List.forall_mem_singleton.mpr fun h => by cases hk.symm.trans h⟩
  · have hK := optimistic_kept X Φ t
    obtain ⟨qs, hqs, hq⟩ := optimistic_read X Φ t
    have hv' := (AC.optimistic_voted sp X Φ t).trans hv
    refine ⟨hX.trans hK, (Compat.optimistic_mayHead X Φ t).trans hm, .inr hv', fun x hx => ?_,
      qs ++ [q₀], by rw [hqs, ht, List.append_assoc]; rfl, fun q hq' he => ?_, fun q hq' ho => ?_⟩
    · rw [AC.optimistic_heads] at hx
      exact (hh x hx).imp_right fun h => by rw [h, hb, hv']
    · refine (List.mem_append.mp hq').elim (fun h => (he (hq q h).1).elim) fun h => ?_
      exact ⟨hv', qs, by rw [List.mem_singleton.mp h], fun q' hq' => (hq q' hq').1⟩
    · refine (List.mem_append.mp hq').elim (fun h => ?_) fun h => ?_
      · exact let ⟨s, hs⟩ := (hq q h).2; ⟨X, s, hs, hK⟩
      · rw [List.mem_singleton.mp h] at ho
        cases hk.symm.trans ho

/-- Receiving a message whose HEAD has a source in `M` or is of a slot at most the guard. -/
private theorem CastAppend.receive {A : State sp.n} (m : Message sp.n)
    (hm : ∀ a, m = .head a → M a ∨ (a.slot : Int) ≤ A.voted) :
    CastAppend sp M A (AC.receive sp A t m) t := by
  have hr := receive_kept (sp := sp) A t m
  have h1 := Compat.receive_mayHead A t m
  have h2 := AC.receive_tallies sp A t m
  have h3 : LockMoved sp A (AC.receive sp A t m) := .of_locks sp (AC.receive_locks m).1
  have h4 : Guard sp M A (AC.receive sp A t m) t :=
    .of_voted (AC.receive_voted sp A t m) fun x hx => (hr.2 x hx).imp_right (hm _)
  exact .quiet hr.1 h1 h3 h4 (qs := []) h2 (List.forall_mem_nil _)

private theorem CastAppend.optimistic {A : State sp.n} {Φ : Frame sp.n}
    (hB : ∀ B ∈ Φ.tree, ∃ u, (B, u) ∈ A.blocks) :
    CastAppend sp M A (AC.optimistic sp A Φ t) t := by
  have hK := optimistic_kept A Φ t
  obtain ⟨qs, hqs, hq⟩ := optimistic_read A Φ t
  exact .quiet hK (Compat.optimistic_mayHead A Φ t)
    (.of_writeStep sp (Compat.writeStep_optimistic A) hB hK)
    (.of_voted (AC.optimistic_voted sp A Φ t) ((AC.optimistic_heads sp A Φ t).symm ▸ fun _ => .inl))
    hqs
    fun q hq' => ⟨(hq q hq').1, fun _ => (hq q hq').2⟩

private theorem CastAppend.regular {A : State sp.n} {Φ : Frame sp.n}
    (hB : ∀ B ∈ Φ.tree, ∃ u, (B, u) ∈ A.blocks) :
    CastAppend sp M A (AC.regular sp A Φ t (sp.slot t - 1)) t := by
  have hW := Compat.writeStep_regular (sp := sp) (Φ := Φ) (t := t) A
  revert hW
  exact regular_ind A Φ t _ fun _ _ _ q hk hn hW => .quiet {} rfl (.of_writeStep sp hW hB {})
    (.of_voted rfl fun _ => .inl) (qs := [q]) rfl
    (List.forall_mem_singleton.mpr ⟨hn, fun h => by cases hk.symm.trans h⟩)

/-- A HEAD attempt emits only if its slot is not yet voted. -/
private theorem tryHead_voted {A : State sp.n} {Φ : Frame sp.n} {t : Time} {k : Fin sp.n}
    {e : AC.Em sp} (he : e ∈ (AC.tryHead sp A Φ t k).2) : A.voted ≠ (sp.slot t : Int) := by
  intro hv
  unfold AC.tryHead at he
  rw [ite_eq_left (Or.inr (Or.inl hv))] at he
  exact List.not_mem_nil he

private theorem Framed.tryHead {A : State sp.n} {Φ : Frame sp.n} (hΦ : Framed Φ A)
    (k : Fin sp.n) : CastAppend sp M A (AC.tryHead sp A Φ t k).1 t := by
  obtain ⟨qs, hqs, hcast⟩ := tryHead_cast sp A Φ t k
  obtain ⟨hK, hm, hvo, hsrc, zs, hzs, hem, hread⟩ := tryHead_facts A Φ t k
  obtain rfl : zs = qs := List.append_cancel_right (hzs.symm.trans hqs)
  refine ⟨⟨hK, hm, .of_writeStep sp (Compat.writeStep_tryHead hΦ.anchored A k) hΦ.logged hK,
    fun hv => ⟨?_, ?_, fun x hx => (hsrc x hx).imp_right .inr⟩, zs, hzs⟩,
    fun q hq b hb => ?_, fun q hq => hread q ((since_iff hzs).mp hq)⟩
  · rcases hvo with h | h <;> omega
  · rcases hvo with h | h <;> omega
  · replace hq := (since_iff hzs).mp hq
    obtain ⟨hv, rest, hr, hrn⟩ := hem q hq (by simp [hb])
    obtain ⟨hk, rfl, rfl, hs, ht, hj, hw, e, he, hm⟩ := hcast q hq b hb
    exact ⟨A, .refl A, hK, hk, rfl, hs, ht, hj, hw, hΦ, ⟨k, e, he, hm⟩, tryHead_voted he,
      fun q' hq' => (List.not_mem_nil ((since_iff (qs := []) rfl).mp hq')).elim,
      ⟨rest, by rw [hzs, hr, List.append_assoc]; rfl, hrn⟩, hv⟩

private theorem Framed.tick {A : State sp.n} {Φ : Frame sp.n} (hΦ : Framed Φ A) (k : Fin sp.n) :
    CastAppend sp M A (AC.tick sp A Φ t k).1 t := by
  classical
  have hr : CastAppend sp M A
      (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) t := by
    split
    · exact .refl A
    · exact .regular hΦ.logged
  unfold AC.tick
  dsimp only
  split; · exact .refl A
  split; · exact hΦ.tryHead k
  split
  · generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hr ⊢
    split
    · obtain ⟨q, hq, hn, hk⟩ : ∃ q, (AC.walk sp U Φ t false true).1.tallies = q :: U.tallies ∧
        q.emittedHead = none ∧ q.kind = .voter := ⟨_, rfl, rfl, rfl⟩
      generalize AC.walk sp U Φ t false true = w at hq ⊢
      exact hr.trans (.quiet { ptc := (pool_receive U.ptc t (fun _ => True) _).1 } rfl
        (.of_locks sp rfl) (.of_voted rfl fun _ => .inl) (qs := [q]) hq
        (List.forall_mem_singleton.mpr ⟨hn, fun h => by cases hk.symm.trans h⟩))
    · exact hr
  · exact .refl A

end Calls

section Family

open Family
variable {ep : EpbsParams} {p : Model.Public} {M : HeadVote p.n → Prop}

/-- The block and declaration correspondences and the node chain. -/
private def Corr (L : Local ep p) : Prop :=
  BlockCorrespondence L ∧ DeclCorrespondence L ∧ AC.NodeChain (sp := params L) L.node

/-- The correspondences read only the store and the AC state's blocks, declarations and locks. -/
private theorem Corr.keep {L U : Local ep p} (h : Corr L)
    (hf : U.node.fg = L.node.fg := by rfl) (hb : U.node.ac.blocks = L.node.ac.blocks := by rfl)
    (hd : U.node.ac.declarations = L.node.ac.declarations := by rfl)
    (hl : U.node.ac.locks = L.node.ac.locks := by rfl) : Corr U :=
  ⟨h.1.keep (by rw [hf]) hb (by rw [hf]), h.2.1.keep (by rw [hf]) hd,
    AC.nodeChain_keep h.2.2 hf hl⟩

private theorem corr_inv (hn : 0 < p.n) : LocalInv (ep := ep) (p := p) AnyObj Corr where
  pending _ _ _ := trivial
  step {L _ _} s h := by
    refine ⟨?_, (declCorrespondence_inv hn).step s h.2.1, nodeChain_inv.step s h.2.2⟩
    cases s with
    | message o m => exact h.1.call L.time (.message m) nofun rfl
    | attestation o a => exact h.1.attestation a
    | block o ds B d =>
      exact (BlockCorrespondence.onBlock (L := declared L d) (h.1.keep rfl rfl) B).keep rfl rfl
    | _ => exact h.1.keep rfl rfl

private theorem Corr.act {L : Local ep p} (h : Corr L) (d : Duty) : Corr (Family.act L d).1 :=
  ⟨h.1.act d, (declCorrespondence_inv (Nat.zero_lt_of_lt L.key.isLt)).act_state
      (fun _ h => h.keep rfl rfl) h.2.1 d fun _ _ => ⟨h.2.1.keep rfl rfl, fun _ _ _ _ => trivial⟩,
    nodeChain_inv.act_state (fun _ h => h) h.2.2 d fun _ _ => ⟨h.2.2, fun _ _ _ _ => trivial⟩⟩

/-- The erased frame of a node is the frame of its calls. -/
private theorem Corr.framed {L : Local ep p} (h : Corr L) :
    Framed (sp := params L) (eraseFrame (Goldilocks.Node.frame L.node)) L.node.ac where
  anchored := AC.erase_anchored (AC.nodeChain_iff.mp h.2.2).2.1
  roots := erased_frame_root_unique L
  root := h.1.F_mem
  logged _ hB := h.1.frame hB
  unique _ _ hB _ hD hr := h.1.frame_eq hB hD hr
  declared _ hB := h.2.1.frame hB

/-- An optimistic step and a HEAD attempt in the frame of a call. -/
private theorem CastAppend.read {sp : Goldilocks.AC.ACParams} {M : HeadVote sp.n → Prop} {t : Time}
    {A U : State sp.n} {Φ : Frame sp.n} (h : CastAppend sp M A U t) (hΦ : Framed Φ U)
    (k : Fin sp.n) : CastAppend sp M A (AC.tryHead sp (AC.optimistic sp U Φ t) Φ t k).1 t :=
  (h.trans (.optimistic hΦ.logged)).trans
    ((hΦ.congr (AC.optimistic_blocks sp U Φ t) (optimistic_declarations U Φ t)).tryHead k)

private theorem CastAppend.onMessage {L : Local ep p} (m : Message p.n) (hb : Corr L)
    (hm : ∀ a, m = .head a → M a ∨ (a.slot : Int) ≤ L.node.ac.voted) :
    CastAppend (params L) M L.node.ac
      (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac L.time := by
  let A := AC.receive (params L) (eraseState L.node.ac) L.time m
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  have hA : CastAppend (params L) M L.node.ac A L.time :=
    (CastAppend.same (kept_erase _)).trans (.receive (sp := params L) m hm)
  have hΦ : Framed (sp := params L) Φ A := hb.framed.congr
    ((AC.receive_blocks (params L) (eraseState L.node.ac) L.time m).trans hb.1.erase)
    (receive_declarations (sp := params L) (eraseState L.node.ac) L.time m)
  exact hA.read hΦ L.key

private theorem CastAppend.onBlock {L : Local ep p} (B : Beacon p.n) (hb : Corr L)
    (hB : L.node.ac.declarations B.root = declOf B)
    (hbind : ∀ Q ∈ L.node.fg.tree, B.parent = some Q.root →
      B.acPayload.parentPayload = none ∨ B.acPayload.parentPayload = some Q.acPayload.bid.digest) :
    CastAppend (params L) M L.node.ac
      (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac L.time := by
  classical
  have hpost := hb.1.onBlock B
  have hdecl := hb.2.1.onBlock B hB
  revert hpost hdecl
  unfold Goldilocks.Node.onBlock
  split; · exact fun _ _ => .refl _
  split; · exact fun _ _ => .refl _
  rename_i fg hfg
  intro hpost hdecl
  let A := eraseState L.node.ac
  let Φ := eraseFrame (Goldilocks.Node.frame {L.node with fg := fg})
  let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = (eraseBlock B).root then A else
    {A with blocks := (eraseBlock B, L.time) :: A.blocks}
  have hU : ∃ bl, U = {L.node.ac with blocks := bl} ∧
      ∀ e ∈ L.node.ac.blocks, e ∈ bl ∨ (eraseBlock e.1, e.2) ∈ bl := by
    dsimp only [U]
    split
    · exact ⟨_, rfl, (kept_erase _).blocks⟩
    · exact ⟨_, rfl, fun e he => .inr (List.mem_cons_of_mem _
        (List.mem_map_of_mem (f := Prod.map eraseBlock id) he))⟩
  have hbl : (AC.tryHead (params L) (AC.optimistic (params L) U Φ L.time) Φ L.time L.key).1.blocks =
      U.blocks := (AC.tryHead_blocks (params L) ..).trans (AC.optimistic_blocks (params L) ..)
  obtain ⟨bl, h, hk⟩ := hU
  have hc : Corr {L with node := {L.node with fg := fg, ac := U}} := by
    refine ⟨hpost.keep rfl hbl.symm, hdecl.keep rfl ?_, AC.nodeChain_keep
      (AC.nodeChain_fgBlock hb.2.2 hfg hbind) rfl ?_⟩ <;> dsimp only <;> rw [h]
    exact (step_declarations (sp := params L) L.node.ac _ L.time L.key (.block B)).symm
  have hA : CastAppend (params L) M L.node.ac U L.time := by
    rw [h]
    exact .same { blocks := hk }
  change CastAppend (params L) M L.node.ac
    (AC.tryHead (params L) (AC.optimistic (params L) U Φ L.time) Φ L.time L.key).1 L.time
  exact hA.read hc.framed L.key

/-! ## The handlers and the duties -/

/-- The HEAD that `o` says, if any, has a source in `M` or is of a slot at most the guard of `U`. -/
private def HeadFrom (M : HeadVote p.n → Prop) (U : Local ep p) (o : Wire.Object p.n) : Prop :=
  ∀ a, o.msg = .data (.ac (.head a)) → Wire.authentic o (.head a) →
    M a ∨ (a.slot : Int) ≤ U.node.ac.voted

/-- The invariant of the local steps of an event from `L₀` at time `t`: the AC state grows by
`CastAppend`, the clock reads `t`, and the HEADs of the deferred objects have sources. -/
private structure Casting (M : HeadVote p.n → Prop) (L₀ : Local ep p) (t : Time) (U : Local ep p) :
    Prop where
  start : L₀.node.ac.voted ≤ ((params L₀).slot t : Int)
  cast : CastAppend (params L₀) M L₀.node.ac U.node.ac t
  time : U.time = t
  corr : Corr U
  queued : ∀ e ∈ U.pending, HeadFrom M U e.1

namespace Casting

variable {L₀ U : Local ep p} {t : Time}

private theorem voted (h : Casting M L₀ t U) :
    U.node.ac.voted ≤ ((params L₀).slot U.time : Int) :=
  h.time ▸ (h.cast.guard h.start).2.1

/-- One more step at the clock of `U`. -/
private theorem step {W : Local ep p} (h : Casting M L₀ t U)
    (hW : CastAppend (params U) M U.node.ac W.node.ac U.time)
    (ht : W.time = U.time) (hc : Corr W)
    (hp : ∀ e ∈ W.pending, HeadFrom M U e.1) : Casting M L₀ t W :=
  ⟨h.start, h.cast.trans (h.time ▸ hW), ht.trans h.time, hc, fun e he a h1 h2 =>
    (hp e he a h1 h2).imp_right (·.trans (hW.guard h.voted).1)⟩

private theorem note (h : Casting M L₀ t U) (os : List (Wire.Object p.n))
    (ds : List (Wire.Item p.n × Nat)) : Casting M L₀ t (noteProposals U os ds) := by
  refine h.step (.same { receipts := ?_ }) rfl h.corr.keep h.queued
  classical
  refine List.foldlRecOn (motive := fun xs => U.node.ac.proposalReceipts ⊆ xs) _ _
    (fun _ h => h) fun acc h o _ => ?_
  (repeat' split) <;> first | exact h | exact fun _ hx => List.mem_insert_of_mem (h hx)

private theorem ingest (h : Casting M L₀ t U) {o : Wire.Object p.n}
    {ds : List (Wire.Item p.n × Nat)} (ho : HeadFrom M U o) :
    Casting M L₀ t (Family.ingest U o ds) := by
  have hi : CastAppend (params U) M U.node.ac (Family.ingest U o ds).node.ac U.time ∧
      ∀ e ∈ (Family.ingest U o ds).pending, HeadFrom M U e.1 := by
    refine ingest_ind (Q := fun W => CastAppend (params U) M U.node.ac W.node.ac U.time ∧
        ∀ e ∈ W.pending, HeadFrom M U e.1) ⟨.refl _, h.queued⟩
      (fun _ _ _ _ hpd => ⟨.refl _, fun e he => ((hpd e).mp he).elim (h.queued e) (· ▸ ho)⟩)
      (fun _ _ => ⟨.refl _, h.queued⟩)
      (fun _ m hm ha _ _ => ⟨.onMessage m h.corr fun a e => ho a (e ▸ hm) (e ▸ ha), h.queued⟩)
      (fun _ _ _ _ _ _ _ => ⟨.refl _, h.queued⟩) (fun _ B d hc _ _ _ => ⟨?_, h.queued⟩)
    have hb := hc.binds
    obtain ⟨i, k, s, dg, -, -, -, rfl, hn, rfl, -, -, -, hd⟩ := hc
    refine (CastAppend.same (U := (declared U d).node.ac) {}).trans <| CastAppend.onBlock
      (L := declared U d) _ ⟨h.corr.1.keep rfl rfl,
      h.corr.2.1.update hn _ rfl hd, AC.nodeChain_keep h.corr.2.2 rfl rfl⟩ ?_ hb
    change d _ = _
    rw [hd, Function.update_self, declOf_eq]
    rfl
  exact h.step hi.1 (ingest_time U o ds)
    ((corr_inv (Nat.zero_lt_of_lt U.key.isLt)).ingest h.corr trivial) hi.2

private theorem release (h : Casting M L₀ t U) : Casting M L₀ t (Family.release U) := by
  refine h.step ?_ (release_time U) ((corr_inv (Nat.zero_lt_of_lt U.key.isLt)).release h.corr)
    fun e he => h.queued e (release_pending U ▸ he)
  simp only [Family.release]
  split <;> exact .refl _

private theorem retry (k : Nat) (h : Casting M L₀ t U) : Casting M L₀ t (Family.retry k U) := by
  classical
  induction k generalizing U with
  | zero => exact h
  | succ k ih =>
    unfold Family.retry
    split
    · exact h
    · rename_i e he
      have h' : Casting M L₀ t {U with pending := U.pending.erase e} :=
        h.step (.refl _) rfl h.corr.keep fun x hx => h.queued x (List.erase_subset hx)
      exact ih (h'.ingest (h.queued e (List.mem_of_find?_eq_some he))).release

private theorem process (h : Casting M L₀ t U) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (ho : ∀ x ∈ o.parts, ∀ a, x.msg = .data (.ac (.head a)) →
      Wire.authentic x (.head a) → M a) : Casting M L₀ t (Family.process U o ds) := by
  unfold Family.process
  exact List.foldlRecOn (motive := Casting M L₀ t) _ _ (h.note _ _) fun W hW x hx =>
    ((hW.ingest fun a h1 h2 => .inl (ho x (List.mem_reverse.mp hx) a h1 h2)).release).retry _

private theorem recordOwn (h : Casting M L₀ t U) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (ho : HeadFrom M U o) :
    Casting M L₀ t (Family.recordOwn U o ds) :=
  Family.recordOwn_ind ((h.note [o] ds).ingest ho) (fun _ h => h.release) fun k _ h => h.retry k

private theorem act (h : Casting M L₀ t U) (d : Duty)
    (hd : ∀ u, d = .receive u ∨ d = .tick u → u = t)
    (hi : ∀ e ∈ U.inbox, ∀ x ∈ e.1.parts, ∀ a, x.msg = .data (.ac (.head a)) →
      Wire.authentic x (.head a) → M a) : Casting M L₀ t (Family.act U d).1 := by
  classical
  have hc := h.corr.act d
  have drain {W : Local ep p} (h : Casting M L₀ t W)
      (hc : Corr {W with outbox := [], forwards := []}) :
      Casting M L₀ t {W with outbox := [], forwards := []} := h.step (.refl _) rfl hc h.queued
  cases d with
  | retry => exact drain (h.retry _) hc
  | release => exact drain h.release hc
  | receive u =>
    obtain rfl := (hd u (.inl rfl)).trans h.time.symm
    exact drain (List.foldlRecOn (motive := Casting M L₀ t) U.inbox _
      (h.step (W := {U with inbox := []}) (.refl _) rfl h.corr.keep h.queued)
      fun W hW e he => hW.process e.1 e.2 (hi e he)) hc
  | tick u =>
    obtain rfl := (hd u (.inr rfl)).trans h.time.symm
    refine h.step ?_ rfl hc h.queued
    change CastAppend (params U) M U.node.ac (AC.tick (params U) (eraseState U.node.ac)
      (eraseFrame (Goldilocks.Node.frame U.node)) U.time U.key).1 U.time
    have hE : CastAppend (params U) M U.node.ac (eraseState U.node.ac) U.time :=
      .same (kept_erase _)
    have hΦ : Framed (sp := params U) (eraseFrame (Goldilocks.Node.frame U.node))
        (eraseState U.node.ac) := h.corr.framed.congr h.corr.1.erase rfl
    exact hE.trans (hΦ.tick U.key)
  | propose s =>
    have hP : CastAppend (params U) M U.node.ac
        (Goldilocks.Node.acProposal U.node U.time).1.ac U.time := by
      change CastAppend (params U) M U.node.ac (AC.proposal (params U) (eraseState U.node.ac)
        (eraseFrame (Goldilocks.Node.frame U.node)) U.time).1 U.time
      unfold AC.proposal
      dsimp only
      split
      · exact .same (kept_erase _)
      · exact .quiet ((kept_erase _).trans {}) rfl (.of_locks _ rfl) (.of_voted rfl fun _ => .inl)
          (qs := [_]) rfl (List.forall_mem_singleton.mpr ⟨rfl, fun h => by cases h⟩)
    revert hc
    unfold Family.act
    dsimp only
    split <;> exact fun hc => h.step hP rfl hc h.queued
  | offer s =>
    revert hc
    unfold Family.act
    dsimp only
    split
    · exact fun hc => h.step (.refl _) rfl hc h.queued
    · exact fun _ => h
  | attest =>
    have hT : CastAppend (params U) M U.node.ac
        (Goldilocks.Node.acToFG U.node U.time).1.ac U.time := .same (kept_erase _)
    revert hc
    unfold Family.act
    dsimp only
    split; · exact fun _ => h
    split; · exact fun hc => h.step hT rfl hc h.queued
    split <;> exact fun hc => h.step hT rfl hc h.queued

end Casting

end Family

section Run

open Model
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
variable (r : (epbsSystem ep V).Run)

/-- The HEAD sources of event `j` of `v` at `t`: authentic HEAD parts of a packet that the
event delivers to `v` at `t`. -/
private def EventHeads (v : V) (j : Nat) (t : Time) (a : HeadVote (Fintype.card V)) : Prop :=
  ∃ o x, r.2.events[j]? = some (.deliver v o t) ∧ x ∈ o.parts ∧
    x.msg = .data (.ac (.head a)) ∧ Wire.authentic x (.head a)

/-- The invariant of the engine's steps: `Casting`, own queued HEADs covered by the guard, and every
HEAD still to be received sourced by `M`. -/
private def Inv (M : HeadVote (Fintype.card V) → Prop) (L₀ : Family.Local ep (pubOf r.1)) (t : Time)
    (U : Family.Local ep (pubOf r.1)) : Prop :=
  Casting M L₀ t U ∧ Family.QueuedHeads U ∧ ∀ e ∈ U.inbox, ∀ x ∈ e.1.parts, ∀ a,
    x.msg = .data (.ac (.head a)) → Wire.authentic x (.head a) → M a

/-- A duty at the time of the event keeps the invariant, and the guard covers the HEADs that it
outputs. -/
private theorem inv_act {M : HeadVote (Fintype.card V) → Prop} {L₀ U : Family.Local ep (pubOf r.1)}
    {t : Time} (h : Inv r M L₀ t U) (d : Duty) (hd : ∀ u, d = .receive u ∨ d = .tick u → u = t) :
    Inv r M L₀ t (Family.act U d).1 ∧ ∀ c ∈ (Family.act U d).2, ∀ a : HeadVote (Fintype.card V),
      c.1 = .data (.ac (.head a)) → (a.slot : Int) ≤ (Family.act U d).1.node.ac.voted := by
  obtain ⟨hc, hq, hi⟩ := h
  obtain ⟨hv, hcand⟩ := Family.VotedAt.act ((Family.votedAt_iff U _).mpr ⟨le_rfl, hc.voted, hq⟩) d
    (fun u hu => by rw [(hd u (.inl hu)).trans hc.time.symm])
    fun u hu => (hd u (.inr hu)).trans hc.time.symm
  refine ⟨⟨hc.act d hd hi, ((Family.votedAt_iff _ _).mp hv).2.2, ?_⟩, hcand⟩
  rw (config := {transparency := .default}) [inbox_act]
  cases d with
  | receive u => exact List.forall_mem_nil _
  | _ => exact hi

open CallLog in
/-- The engine's steps in an event keep the invariant, and the guard covers the HEADs still to be
released. -/
private theorem inv_event {M : HeadVote (Fintype.card V) → Prop} {L₀ : Family.Local ep (pubOf r.1)}
    {t : Time} (v : V) (nd₀ : EngineNode ep r.1) :
    EventInd r.2 v (fun d => ∀ u, d = .receive u ∨ d = .tick u → u = t) nd₀ fun nd _ _ cs =>
      Inv r M L₀ t nd.st ∧ ∀ c ∈ cs, ∀ a : HeadVote (Fintype.card V),
        c.msg = .data (.ac (.head a)) → (a.slot : Int) ≤ nd.st.node.ac.voted where
  record nd _ _ c cs d := by
    rintro ⟨⟨hc, hq, hi⟩, hcs⟩
    rw (config := {transparency := .default}) [recordOwnLog_state]
    obtain ⟨hle, -, hq'⟩ := Family.recordOwn_queuedHeads hq hc.voted c (digests r.2.hash c)
    exact ⟨⟨hc.recordOwn c _ fun a h1 _ => .inr (hcs c List.mem_cons_self a h1), hq',
      (inbox_recordOwn nd.st c _).symm ▸ hi⟩, fun x hx a h1 =>
        (hcs x (List.mem_cons_of_mem _ hx) a h1).trans hle⟩
  skip _ _ _ _ _ _ h := ⟨h.1, fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩
  act nd _ _ d hd h := by
    rw (config := {transparency := .default}) [actLog_state]
    obtain ⟨hI, hc⟩ := inv_act r h.1 d hd
    refine ⟨hI, fun c hc' a h1 => ?_⟩
    obtain ⟨m, cs, hmc, -, -, rfl⟩ := r.2.mem_signedCandidate_msgs.mp hc'
    exact hc (m, cs) hmc a h1
  gossip nd _ _ t h := by
    refine ⟨h.1, fun c hc a h1 => ?_⟩
    obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp hc
    change mc ∈ (if nd.st.relay.isEmpty then [] else [(Msg.data Wire.Body.forwarded, nd.st.relay)] :
      List (Family.Candidate (Fintype.card V))) at hmc
    split at hmc
    · cases hmc
    · obtain rfl := List.mem_singleton.mp hmc
      cases h1

/-- The state before an event: its guard is within the slot of the event, the correspondences hold,
its deferred objects are items, and nothing is still to be received. -/
private theorem cut_facts (hv : (epbsSystem ep V).Valid r) (v : V) {j : Nat}
    (hj : j < r.2.events.length) :
    let L := Reads.atCut r v j
    L.node.ac.voted ≤ ((Family.params L).slot (evtTime r j) : Int) ∧ Family.QueuedHeads L ∧ Corr L ∧
      (∀ x ∈ L.pending, ∃ i, x.1.msg = .item i) ∧ L.inbox = [] := by
  intro L
  obtain ⟨-, h0, ht, hvs, hq⟩ := Family.key_time_queuedHeads r hv v hj.le
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    j (j + 1) (Nat.le_succ j) hj
  have hin := inputs_atCut r hv v j
  exact ⟨hvs.trans (Int.ofNat_le.mpr (ProtocolBlocks.slot_mono _ h0 (ht.trans hmono))), hq,
    ⟨blockCorrespondence_atCut r v j, declCorrespondence_atCut r v j,
      Family.nodeChain_atCut r v j⟩, (deferredItems_iff _).mp hin.1, hin.2⟩

/-- The start of an event at the state before it, with the clock of the event. -/
private theorem inv_start (hv : (epbsSystem ep V).Valid r) (v : V) {j : Nat}
    (hj : j < r.2.events.length) {M : HeadVote (Fintype.card V) → Prop}
    {U : Family.Local ep (pubOf r.1)} (ht : U.time = evtTime r j)
    (ho : U.outbox = (Reads.atCut r v j).outbox) (hk : U.key = (Reads.atCut r v j).key)
    (hp : U.pending = (Reads.atCut r v j).pending) (hf : U.node.fg = (Reads.atCut r v j).node.fg)
    (ha : ∃ x, U.node.ac = {(Reads.atCut r v j).node.ac with input := x})
    (hi : ∀ e ∈ U.inbox, ∀ x ∈ e.1.parts, ∀ a, x.msg = .data (.ac (.head a)) →
      Wire.authentic x (.head a) → M a) : Inv r M (Reads.atCut r v j) (evtTime r j) U := by
  obtain ⟨hvs, hq, hcorr, hitem, -⟩ := cut_facts r hv v hj
  obtain ⟨x, ha⟩ := ha
  refine ⟨⟨hvs, ?_, ht, hcorr.keep hf (by rw [ha]) (by rw [ha]) (by rw [ha]), fun e he a h1 => ?_⟩,
    (Family.queuedHeads_iff _).mpr ?_, hi⟩
  · rw [ha]
    exact .same {}
  · obtain ⟨i, hi⟩ := hitem e (hp ▸ he)
    cases hi.symm.trans h1
  · rw [ho, hk, ha]
    exact (Family.queuedHeads_iff _).mp hq

/-- What an event appends to the tallies `L.tallies` of the state before it. -/
private structure EventTallies (v : V) (j : Nat) (L U : Family.Local ep (pubOf r.1)) : Prop where
  grew : Grew L.node.ac U.node.ac
  casts : ∀ q, Since L.node.ac U.node.ac q → ∀ h, q.emittedHead = some h →
    ∃ A, PreCast (Family.params L) (EventHeads r v j (evtTime r j)) L.node.ac U.node.ac
      (evtTime r j) q h A
  reads : ∀ q, Since L.node.ac U.node.ac q → ReadOf U.node.ac q

open CallLog in
/-- **The tallies of an event** are appended by calls at its time, each with its pre-cast state. -/
private theorem eventTallies_cut (hv : (epbsSystem ep V).Valid r) (v : V) (j : Nat) :
    EventTallies r v j (Reads.atCut r v j) (Reads.atCut r v (j+1)) := by
  have same {U : Family.Local ep (pubOf r.1)}
      (h : U.node.ac.tallies = (Reads.atCut r v j).node.ac.tallies) :
      EventTallies r v j (Reads.atCut r v j) U := by
    have hn (q) (hq : Since (Reads.atCut r v j).node.ac U.node.ac q) : False :=
      List.not_mem_nil ((since_iff (qs := []) h).mp hq)
    exact ⟨⟨[], h⟩, fun q hq => (hn q hq).elim, fun q hq => (hn q hq).elim⟩
  have done {U} (h : Inv r (EventHeads r v j (evtTime r j)) (Reads.atCut r v j) (evtTime r j) U) :
      EventTallies r v j (Reads.atCut r v j) U :=
    ⟨h.1.cast.tallies, h.1.cast.casts, h.1.cast.reads⟩
  have hE := inv_event r (M := EventHeads r v j (evtTime r j)) (L₀ := Reads.atCut r v j)
    (t := evtTime r j) v (r.2.stateBefore j v)
  refine next_cut_cases (r := r) (y := v) (k := j)
    (I := fun U _ => EventTallies r v j (Reads.atCut r v j) U) (same rfl) (fun t he => ?_)
    (fun o t he => ?_) fun t _ => same rfl
  all_goals
    have hj := (List.getElem?_eq_some_iff.mp he).1
    obtain rfl : evtTime r j = t := evtTime_of_getElem he
    have hin : (r.2.stateBefore j v).st.inbox = [] := (cut_facts r hv v hj).2.2.2.2
  · have h₀ := inv_start r hv v hj (M := EventHeads r v j (evtTime r j))
      (U := (RunProto r).clock (r.2.stateBefore j v).st (evtTime r j)
        (mempool r.2.inbox v (evtTime r j))) rfl rfl rfl rfl rfl ⟨_, rfl⟩ fun e he' => by
          change e ∈ (r.2.stateBefore j v).st.inbox at he'
          rw [hin] at he'
          cases he'
    by_cases hw : r.1.awake v (evtTime r j) = true
    · exact done (hE.tick hw (fun d hd u hu => Family.duty_time (.inl hd) hu)
        ⟨h₀, List.forall_mem_nil _⟩).1
    · rw [tickLog_of_asleep hw]
      exact done h₀
  · let start : EngineNode ep r.1 := ⟨(RunProto r).process (r.2.stateBefore j v).st o
      (digests r.2.hash o), (r.2.stateBefore j v).seen ++ [o]⟩
    have h₀ := inv_start r hv v hj (M := EventHeads r v j (evtTime r j))
      (U := {start.st with time := evtTime r j}) rfl rfl rfl rfl rfl ⟨_, rfl⟩
      fun e he' x hx a h1 h2 => by
        change e ∈ (r.2.stateBefore j v).st.inbox ++ [_] at he'
        rw [hin, List.nil_append, List.mem_singleton] at he'
        subst he'
        exact ⟨o, x, he, hx, h1, h2⟩
    have h₁ : Inv r (EventHeads r v j (evtTime r j)) (Reads.atCut r v j) (evtTime r j)
        (dutyStepLog r.2 v start (.receive (evtTime r j))).1.1.st := by
      have hsel : r.2.ownKey v ∈ r.2.sel ((RunProto r).role (.receive (evtTime r j))) := by
        change _ ∈ r.2.sel .localDuty
        rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
        exact Finset.mem_univ _
      unfold dutyStepLog
      dsimp only
      rw [ite_eq_left hsel]
      -- The duty sets the clock first.
      exact (hE.releaseAll _ _ _ [] [] (hE.act ⟨{start.st with time := evtTime r j}, start.seen⟩
        [] [] (.receive (evtTime r j)) (by rintro u (hu | hu) <;> cases hu; rfl)
        ⟨h₀, List.forall_mem_nil _⟩)).1
    unfold deliverLog
    exact done (hE.releaseAll none _ _ [] [] (hE.gossip _ [] [] _ (hE.duties [.release]
      (by simp) ((_, []), []) ⟨h₁, List.forall_mem_nil _⟩))).1
/-- The tallies of an event in append order. -/
private theorem talliesAt_eq {v : V} {j : Nat} {qs}
    (h : (Reads.atCut r v (j+1)).node.ac.tallies = qs ++ (Reads.atCut r v j).node.ac.tallies) :
    Reads.talliesAt r v j = qs.reverse := by
  simp only [Reads.talliesAt, h, List.length_append, Nat.add_sub_cancel, List.take_left]

private theorem since_of_talliesAt {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hg : Grew (Reads.atCut r v j).node.ac (Reads.atCut r v (j+1)).node.ac)
    (hq : q ∈ Reads.talliesAt r v j) :
    Since (Reads.atCut r v j).node.ac (Reads.atCut r v (j+1)).node.ac q := by
  obtain ⟨qs, hqs⟩ := hg
  exact (since_iff hqs).mpr (List.mem_reverse.mp (talliesAt_eq r hqs ▸ hq))

/-- **An optimistic read's receipts.** Every optimistic tally appended in event `j` has, for each
ballot its read supports, a frame block at its target root of the right shape, a block at that
root in the voter's AC log at the next cut (possibly with payment evidence erased), and for a
FULL target an envelope there binding such a block (`OptReceipts`). -/
theorem optimistic_tally_receipts (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j) :
    OptReceipts (Family.params (Reads.atCut r v j)) (Reads.atCut r v (j+1)).node.ac q := by
  obtain ⟨hg, -, hr⟩ := eventTallies_cut r hv v j
  intro hk
  obtain ⟨_, _, hX, hK⟩ := hr q (since_of_talliesAt r hg hq) hk
  exact OptReceipts.of_view _ hX hK hk

theorem cast_event (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    ∃ e, r.2.events[j]? = some e ∧ e.time = q.time := by
  obtain ⟨hg, hc, -⟩ := eventTallies_cut r hv v j
  cases he : r.2.events[j]? with
  | some e =>
    obtain ⟨A, c⟩ := hc q (since_of_talliesAt r hg hq) h hh
    exact ⟨e, rfl, (evtTime_of_getElem he).symm.trans c.time.symm⟩
  | none =>
    have hlen : r.2.events.length ≤ j := List.getElem?_eq_none_iff.mp he
    have hcut : r.2.stateBefore (j+1) = r.2.stateBefore j := by
      unfold Run.stateBefore
      rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ j))]
    rw [talliesAt_eq r (qs := []) (by unfold Reads.atCut; rw [hcut]; rfl)] at hq
    exact (List.not_mem_nil hq).elim

/-- The pre-cast state `A` of the HEAD `h` cast by `v` in event `j` from the tally `q`, which is at
position `i` of the event's tallies: the facts of the theorems below. -/
private structure CastAt (v : V) (j : Nat) (q : Tally (Fintype.card V))
    (h : HeadVote (Fintype.card V)) (A : State (Family.params (Reads.atCut r v j)).n) (i : Nat) :
    Prop extends PreCast (Family.params (Reads.atCut r v j)) (EventHeads r v j q.time)
      (Reads.atCut r v j).node.ac (Reads.atCut r v (j+1)).node.ac q.time q h A where
  here : (Reads.talliesAt r v j)[i]? = some q
  /-- No other tally of the event emits a HEAD. -/
  unique : ∀ (i' : Nat) (q' : Tally (Fintype.card V)), (Reads.talliesAt r v j)[i']? = some q' →
    q'.emittedHead ≠ none → i' = i
  /-- `A` pools the support of the earlier optimistic reads. -/
  pooled : ∀ (i' : Nat) (q' : Tally (Fintype.card V)), (Reads.talliesAt r v j)[i']? = some q' →
    i' < i → q'.kind = .optimistic → ∀ c ∈ q'.heads.support, ∃ u, (c, u) ∈ A.heads
  guarded : (Reads.atCut r v j).node.ac.voted ≤ A.voted ∧
    A.voted ≤ ((Family.params (Reads.atCut r v j)).slot q.time : Int) ∧
    ∀ x ∈ A.heads, x ∈ (Reads.atCut r v j).node.ac.heads ∨ EventHeads r v j q.time x.1 ∨
      (x.1.slot : Int) ≤ A.voted
  /-- Each lock of `A` is a lock from before the event or comes from an earlier tally of it. -/
  origins : ∀ l ∈ A.locks,
    (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
      l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
    ∃ (i' : Nat) (q' : Tally (Fintype.card V)), (Reads.talliesAt r v j)[i']? = some q' ∧ i' < i ∧
      q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
      (∃ x, Compat.Confirms (Family.params (Reads.atCut r v j)) q' x ∧
        LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
      (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
        eraseBlock D = eraseBlock B) ∧
      ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads

/-- `A` keeps the pools and blocks of the state before the event. -/
private theorem CastAt.lower {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    {h : HeadVote (Fintype.card V)} {A : State (Family.params (Reads.atCut r v j)).n} {i : Nat}
    (c : CastAt r v j q h A i) : let L := (Reads.atCut r v j).node.ac
    L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
      (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations :=
  ⟨c.grown.heads, c.grown.blocks, c.grown.envelopes, c.grown.observations⟩

private theorem CastAt.locks {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    {h : HeadVote (Fintype.card V)} {A : State (Family.params (Reads.atCut r v j)).n} {i : Nat}
    (c : CastAt r v j q h A i) : ∀ l ∈ A.locks,
    (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
      l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
    ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
      (∃ x, Compat.Confirms (Family.params (Reads.atCut r v j)) q' x ∧
        LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
      (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
        eraseBlock D = eraseBlock B) ∧
      ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads :=
  fun l hl => (c.origins l hl).imp_right fun ⟨_, q', hq', _, h⟩ =>
    ⟨q', List.mem_of_getElem? hq', h⟩

private theorem reverse_append_cons {α : Type} (ys xs : List α) (q : α) :
    (ys ++ q :: xs).reverse = xs.reverse ++ q :: ys.reverse := by simp

/-- **Every emitted HEAD has its pre-cast state.** -/
private theorem castAt (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) : ∃ A i, CastAt r v j q h A i := by
  obtain ⟨hg, hcast, -⟩ := eventTallies_cut r hv v j
  obtain ⟨A, c⟩ := hcast q (since_of_talliesAt r hg hq) h hh
  obtain ⟨e, he, -⟩ := cast_event r hv hq hh
  have hvs := (cut_facts r hv v (List.getElem?_eq_some_iff.mp he).1).1
  have ht := c.time
  rw [← ht] at c hvs
  obtain ⟨as, has⟩ := c.grown.tallies
  obtain ⟨zs, hzs, hzn⟩ := c.after
  let T := Tally (Family.params (Reads.atCut r v j)).n
  have hT : Reads.talliesAt r v j = as.reverse ++ List.cons (α := T) q zs.reverse := by
    rw [talliesAt_eq r (qs := zs ++ List.cons (α := T) q as)
      (by rw [hzs, has, List.append_assoc]; rfl)]
    exact reverse_append_cons ..
  have hbefore {i' : Nat} {q' : Tally (Fintype.card V)}
      (hi' : (Reads.talliesAt r v j)[i']? = some q') (hlt : i' < as.length) : q' ∈ as := by
    rw [hT, List.getElem?_append_left (by simpa using hlt)] at hi'
    exact List.mem_reverse.mp (List.mem_of_getElem? hi')
  have hlog {B} (hB : B ∈ logTree (Reads.atCut r v (j+1)).node.ac) :
      ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree, eraseBlock D = B := by
    obtain ⟨⟨B, t⟩, he, rfl⟩ := hB
    obtain ⟨D, hD, rfl⟩ :=
      (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v (j+1))).2.1 B t he
    exact ⟨D, hD, (eraseBlock_idem D).symm⟩
  have hloc {x y : Node} (hx : LogExtends A x y) : LocalExtends (Reads.atCut r v (j+1)) x y := by
    refine localExtends_iff.mpr (extends_of_eraseFrame (extends_mono (fun _ hB => ?_)
      (hx.mono c.kept (Reads.atCut r v (j+1)).node.fg.F)))
    exact hlog hB
  refine ⟨A, as.length, { c with
    here := by
      rw [hT, List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]
      rfl
    unique := fun i' q' hi' hne => ?_
    pooled := fun i' q' hi' hlt =>
      (c.before q' ((since_iff has).mpr (hbefore hi' hlt))).2.pooled
    guarded := c.grown.guard hvs
    origins := fun l hl => ?_ }⟩
  · rcases lt_trichotomy i' as.length with hlt | heq | hgt
    · exact (hne (c.before q' ((since_iff has).mpr (hbefore hi' hlt))).1).elim
    · exact heq
    · obtain ⟨m, rfl⟩ : ∃ m, i' = as.reverse.length + (m + 1) :=
        ⟨i' - as.length - 1, by simp; omega⟩
      rw [hT, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hi'
      exact (hne (hzn q' (List.mem_reverse.mp (List.mem_of_getElem? (i := m) hi')))).elim
  · rcases c.grown.locks l hl with
      ⟨l₀, hl₀, hs, hf, he, hx⟩ | ⟨q', hq', hs, hko, ⟨x, hc, hx⟩, hB, hp⟩
    · exact .inl ⟨l₀, hl₀, hs, hf, he, hloc hx⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr ((since_iff has).mp hq'))
      have hlt : k < as.length := by simpa using (List.getElem?_eq_some_iff.mp hk).1
      exact .inr ⟨k, q', by rw [hT, List.getElem?_append_left (by simpa using hlt)]; exact hk,
        hlt, hs, hko, ⟨x, hc, hloc hx⟩, fun B hB' => hlog (c.kept.logTree (hB B hB')), hp⟩


/-- The emitted HEAD in an event tally comes from a concrete pre-cast walk, even when
the event subsequently processes other parts or retries. -/
theorem walkInput_of_head_cast (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    ∃ A, q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput sp q false A ∧ A.heads ⊆ (Reads.atCut r v (j+1)).node.ac.heads ∧
      A.ptc ⊆ (Reads.atCut r v (j+1)).node.ac.ptc ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
      (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      A.proposalReceipts ⊆ (Reads.atCut r v (j+1)).node.ac.proposalReceipts :=
  let ⟨A, _, c⟩ := castAt r hv hq hh
  ⟨A, c.kind, c.slot, c.deadline, c.joined, c.framed.roots, c.walk,
    c.kept.heads, c.kept.ptc, c.framed.logged, c.framed.unique, c.emits, c.kept.receipts⟩

/-- **The pre-cast state keeps the cut's pools.** `walkInput_of_head_cast`, with the state `A`
that the emitting `tryHead` reads also holding the voter's HEAD pool, AC blocks (possibly with
payment evidence erased), envelopes and observations at the cut before the event. -/
theorem walkInput_of_head_cast_lower (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    ∃ A, (L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
      (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations) ∧
      q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput sp q false A ∧ A.heads ⊆ (Reads.atCut r v (j+1)).node.ac.heads ∧
      A.ptc ⊆ (Reads.atCut r v (j+1)).node.ac.ptc ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
      (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      A.proposalReceipts ⊆ (Reads.atCut r v (j+1)).node.ac.proposalReceipts :=
  let ⟨A, _, c⟩ := castAt r hv hq hh
  ⟨A, c.lower, c.kind, c.slot, c.deadline, c.joined, c.framed.roots, c.walk,
    c.kept.heads, c.kept.ptc, c.framed.logged, c.framed.unique, c.emits, c.kept.receipts⟩

/-- The envelope and sample pools used by the actual HEAD survive its event. -/
theorem head_cast_payload_at_next_cut (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    ∃ (A : State sp.n) (self : Fin sp.n) (e : AC.Em sp),
      e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h ∧
      A.envelopes ⊆ (Reads.atCut r v (j + 1)).node.ac.envelopes ∧
      A.observations ⊆ (Reads.atCut r v (j + 1)).node.ac.observations :=
  let ⟨A, _, c⟩ := castAt r hv hq hh
  let ⟨k, e, he, hm⟩ := c.emits
  ⟨A, k, e, he, hm, c.kept.envelopes, c.kept.observations⟩

/-- **The whole pre-cast witness.** For an emitted HEAD's tally, one state `A` that its
`tryHead` reads: `walkInput_of_head_cast_lower`'s facts, the payload evidence kept from the cut
before the event into `A` and from `A` into the next cut, and at the root of every block of the
cast frame the declaration that block's proposal header carries (`declOf`,
`DeclCorrespondence`). -/
theorem walkInput_of_head_cast_decl (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    let L' := (Reads.atCut r v (j+1)).node.ac
    ∃ A, (L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
      (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations) ∧
      q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput sp q false A ∧ A.heads ⊆ L'.heads ∧ A.ptc ⊆ L'.ptc ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
      (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      A.proposalReceipts ⊆ L'.proposalReceipts ∧
      A.envelopes ⊆ L'.envelopes ∧ A.observations ⊆ L'.observations ∧
      ∀ B ∈ q.frame.tree, A.declarations B.root = declOf B :=
  let ⟨A, _, c⟩ := castAt r hv hq hh
  ⟨A, c.lower, c.kind, c.slot, c.deadline, c.joined, c.framed.roots, c.walk,
    c.kept.heads, c.kept.ptc, c.framed.logged, c.framed.unique, c.emits, c.kept.receipts,
    c.kept.envelopes, c.kept.observations, c.framed.declared⟩

/-- **One cast witness with its PTC lower bound, cast-state facts, kept blocks, voting guard,
pool sources and pre-cast locks**: the tuple of `walkInput_of_head_cast_fresh`, with the PTC lower
bound and the kept blocks. -/
theorem walkInput_of_head_cast_ptc_locks (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) : let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac; let L' := (Reads.atCut r v (j+1)).node.ac
    ∃ A, L.ptc ⊆ A.ptc ∧ ((L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨
      (eraseBlock e.1, e.2) ∈ A.blocks) ∧ (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧
      ∀ x ∈ L.observations, x ∈ A.observations) ∧ q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧ WalkInput sp q false A ∧ A.heads ⊆ L'.heads ∧
      A.ptc ⊆ L'.ptc ∧ (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧ (∀ B t, (B,t) ∈ A.blocks →
      ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧ (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time
      self).2 ∧ e.msg = .head h) ∧ A.proposalReceipts ⊆ L'.proposalReceipts ∧
      A.envelopes ⊆ L'.envelopes ∧ A.observations ⊆ L'.observations ∧
      ∀ B ∈ q.frame.tree, A.declarations B.root = declOf B) ∧
      (∀ e ∈ A.blocks, e ∈ L'.blocks ∨ (eraseBlock e.1, e.2) ∈ L'.blocks) ∧
      A.voted ≠ (sp.slot q.time : Int) ∧ L.voted ≤ A.voted ∧ A.voted ≤ (sp.slot q.time : Int) ∧
      (∀ x ∈ A.heads, x ∈ L.heads ∨
        (∃ o x', r.2.events[j]? = some (.deliver v o q.time) ∧ x' ∈ o.parts ∧
          x'.msg = .data (.ac (.head x.1)) ∧ Wire.authentic x' (.head x.1)) ∨
        (x.1.slot : Int) ≤ A.voted) ∧
      ∀ l ∈ A.locks,
        (∃ l₀ ∈ L.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
          LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
        ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
          (∃ x, Compat.Confirms sp q' x ∧ LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
          (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
            eraseBlock D = eraseBlock B) ∧
          ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads :=
  let ⟨A, _, c⟩ := castAt r hv hq hh
  ⟨A, c.grown.ptc, ⟨c.lower, c.kind, c.slot, c.deadline, c.joined, c.framed.roots, c.walk,
    c.kept.heads, c.kept.ptc, c.framed.logged, c.framed.unique, c.emits, c.kept.receipts,
    c.kept.envelopes, c.kept.observations, c.framed.declared⟩,
    c.kept.blocks, c.fresh, c.guarded.1, c.guarded.2.1, c.guarded.2.2, c.locks⟩

/-- **The pre-cast locks and pool sources.** `walkInput_of_head_cast_locks`'s tuple for one
witness `A`, which also has the voting guard at least the guard at the cut before the event and
at most the cast's slot, and each of whose HEAD pool entries is in the voter's pool at that cut,
is an authentic HEAD part of a packet that this event delivers to the voter, or names a slot at
most `A`'s guard. -/
theorem walkInput_of_head_cast_fresh (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    let L' := (Reads.atCut r v (j+1)).node.ac
    ∃ A, ((L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
        (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations) ∧
        q.kind = .voter ∧ h.slot = sp.slot q.time ∧
        q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
        Set.InjOn Goldilocks.Block.root q.frame.tree ∧
        WalkInput sp q false A ∧ A.heads ⊆ L'.heads ∧ A.ptc ⊆ L'.ptc ∧
        (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
        (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
        A.proposalReceipts ⊆ L'.proposalReceipts ∧
        A.envelopes ⊆ L'.envelopes ∧ A.observations ⊆ L'.observations ∧
        (∀ B ∈ q.frame.tree, A.declarations B.root = declOf B) ∧
        A.voted ≠ (sp.slot q.time : Int) ∧
        (∀ l ∈ A.locks,
          (∃ l₀ ∈ L.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
            LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
          ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
            (∃ x, Compat.Confirms sp q' x ∧
              LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
            (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
              eraseBlock D = eraseBlock B) ∧
            ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads) ∧
        A.mayHead = L.mayHead) ∧
      L.voted ≤ A.voted ∧ A.voted ≤ (sp.slot q.time : Int) ∧
      ∀ x ∈ A.heads, x ∈ L.heads ∨
        (∃ o x', r.2.events[j]? = some (.deliver v o q.time) ∧ x' ∈ o.parts ∧
          x'.msg = .data (.ac (.head x.1)) ∧ Wire.authentic x' (.head x.1)) ∨
        (x.1.slot : Int) ≤ A.voted :=
  let ⟨A, _, c⟩ := castAt r hv hq hh
  ⟨A, ⟨c.lower, c.kind, c.slot, c.deadline, c.joined, c.framed.roots, c.walk,
    c.kept.heads, c.kept.ptc, c.framed.logged, c.framed.unique, c.emits, c.kept.receipts,
    c.kept.envelopes, c.kept.observations, c.framed.declared,
    c.fresh, c.locks, c.grown.mayHead⟩, c.guarded⟩

/-- **The pre-cast locks.** `walkInput_of_head_cast_decl`'s witness `A` has not yet voted in
the cast's slot, and each of its locks is a lock of the voter at the cut before the event moved
down in the store at the next cut (same slot, kind and expiry), or lies in that store below a
confirmation of a regular or optimistic read appended in this event, whose frame's blocks the
store at the next cut holds (up to payment evidence) and whose counted ballots `A` pools. `A`
keeps the cut's HEAD permissions. -/
theorem walkInput_of_head_cast_locks (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    let L' := (Reads.atCut r v (j+1)).node.ac
    ∃ A, (L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
      (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations) ∧
      q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput sp q false A ∧ A.heads ⊆ L'.heads ∧ A.ptc ⊆ L'.ptc ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
      (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      A.proposalReceipts ⊆ L'.proposalReceipts ∧
      A.envelopes ⊆ L'.envelopes ∧ A.observations ⊆ L'.observations ∧
      (∀ B ∈ q.frame.tree, A.declarations B.root = declOf B) ∧
      A.voted ≠ (sp.slot q.time : Int) ∧
      (∀ l ∈ A.locks,
        (∃ l₀ ∈ L.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
          LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
        ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
          (∃ x, Compat.Confirms sp q' x ∧
            LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
          (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
            eraseBlock D = eraseBlock B) ∧
          ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads) ∧
      A.mayHead = L.mayHead :=
  let ⟨A, hA, _⟩ := walkInput_of_head_cast_fresh r hv hq hh
  ⟨A, hA⟩

/-- **The pre-cast state in event order.** For a HEAD cast from tally `q` appended in event `j`:
`q` sits at position `i` of the event's tallies (in append order), the only position whose tally
emits a HEAD. The state `A` that the emitting `tryHead` reads has `q` as walk input and emits the
HEAD, and each of its locks is a lock of the voter at the cut before the event moved down in the
store at the next cut (same slot, kind and expiry), or lies in that store below a confirmation
of a tally `q'` appended earlier in the same event (position `i' < i`), whose frame's blocks that
store holds (up to payment evidence) and whose counted ballots `A` pools. Every optimistic tally
before position `i` has its support pooled in `A`. `A`'s guard is at least the cut's and below
the cast's slot, and each HEAD pool entry of `A` is in the cut's pool, is an authentic HEAD part
of a packet this event delivers to the voter, or names a slot at most `A`'s guard. The same `A`
retains the cut's blocks (possibly erased), envelopes and observations. -/
theorem walkInput_of_head_cast_emit_order_retained (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    ∃ A, ∃ i : Nat, (Reads.talliesAt r v j)[i]? = some q ∧ WalkInput sp q false A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      (∀ l ∈ A.locks,
        (∃ l₀ ∈ L.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
          LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
        ∃ (i' : Nat) (q' : Tally (Fintype.card V)),
          (Reads.talliesAt r v j)[i']? = some q' ∧ i' < i ∧
          q'.slot = l.slot ∧
          (q'.kind = .optimistic → l.fast = true) ∧
          (∃ x, Compat.Confirms sp q' x ∧
            LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
          (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
            eraseBlock D = eraseBlock B) ∧
          ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads) ∧
      (∀ (i' : Nat) (q' : Tally (Fintype.card V)), (Reads.talliesAt r v j)[i']? = some q' →
        q'.emittedHead ≠ none → i' = i) ∧
      (∀ (i' : Nat) (q' : Tally (Fintype.card V)), (Reads.talliesAt r v j)[i']? = some q' →
        i' < i → q'.kind = .optimistic → ∀ c ∈ q'.heads.support, ∃ u, (c, u) ∈ A.heads) ∧
      L.voted ≤ A.voted ∧ A.voted < (sp.slot q.time : Int) ∧
      (∀ x ∈ A.heads, x ∈ L.heads ∨
        (∃ o x', r.2.events[j]? = some (.deliver v o q.time) ∧ x' ∈ o.parts ∧
          x'.msg = .data (.ac (.head x.1)) ∧ Wire.authentic x' (.head x.1)) ∨
        (x.1.slot : Int) ≤ A.voted) ∧
      (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
      (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations :=
  let ⟨A, i, c⟩ := castAt r hv hq hh
  ⟨A, i, c.here, c.walk, c.emits, c.origins, c.unique, c.pooled, c.guarded.1,
    lt_of_le_of_ne c.guarded.2.1 c.fresh, c.guarded.2.2, c.lower.2⟩

/-- The emitting input, its event-ordered lock origins and its HEAD sources. -/
theorem walkInput_of_head_cast_emit_order (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    ∃ A, ∃ i : Nat, (Reads.talliesAt r v j)[i]? = some q ∧ WalkInput sp q false A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      (∀ l ∈ A.locks,
        (∃ l₀ ∈ L.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
          LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
        ∃ (i' : Nat) (q' : Tally (Fintype.card V)),
          (Reads.talliesAt r v j)[i']? = some q' ∧ i' < i ∧
          q'.slot = l.slot ∧
          (q'.kind = .optimistic → l.fast = true) ∧
          (∃ x, Compat.Confirms sp q' x ∧
            LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
          (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
            eraseBlock D = eraseBlock B) ∧
          ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads) ∧
      (∀ (i' : Nat) (q' : Tally (Fintype.card V)), (Reads.talliesAt r v j)[i']? = some q' →
        q'.emittedHead ≠ none → i' = i) ∧
      (∀ (i' : Nat) (q' : Tally (Fintype.card V)), (Reads.talliesAt r v j)[i']? = some q' →
        i' < i → q'.kind = .optimistic → ∀ c ∈ q'.heads.support, ∃ u, (c, u) ∈ A.heads) ∧
      L.voted ≤ A.voted ∧ A.voted < (sp.slot q.time : Int) ∧
      ∀ x ∈ A.heads, x ∈ L.heads ∨
        (∃ o x', r.2.events[j]? = some (.deliver v o q.time) ∧ x' ∈ o.parts ∧
          x'.msg = .data (.ac (.head x.1)) ∧ Wire.authentic x' (.head x.1)) ∨
        (x.1.slot : Int) ≤ A.voted :=
  let ⟨A, i, hi, hW, hEm, hLock, hUnique, hOpt, hLo, hHi, hHead, _⟩ :=
    walkInput_of_head_cast_emit_order_retained r hv hq hh
  ⟨A, i, hi, hW, hEm, hLock, hUnique, hOpt, hLo, hHi, hHead⟩

/-- **A cast frame holds its root.** The frame of an emitted HEAD's tally is the erased frame
of the voter's store at the call, which holds its finalized block. -/
theorem cast_frame_F_mem (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) : q.frame.F ∈ q.frame.tree :=
  let ⟨_, _, c⟩ := castAt r hv hq hh
  c.framed.root

/-- **A cast frame's blocks are held at the next cut.** Every block of the frame of an
emitted HEAD's tally is held, possibly erased, by the voter's AC state at the next cut. -/
theorem cast_frame_blocks (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    ∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ (Reads.atCut r v (j+1)).node.ac.blocks ∨
      (eraseBlock B,t) ∈ (Reads.atCut r v (j+1)).node.ac.blocks :=
  let ⟨_, _, c⟩ := castAt r hv hq hh
  fun B hB => (c.framed.logged B hB).imp fun _ => c.kept.blocks _

end Run

end Consensus.EpbsGoldilocks

end
