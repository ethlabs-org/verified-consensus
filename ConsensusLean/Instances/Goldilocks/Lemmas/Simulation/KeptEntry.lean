module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Cuts
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Groups

public section

/-! # Entry into the dependency store `K` along a handler's cuts

A node queues a forwarding wrapper for a block when a handler call newly admits the block to the
dependency store `K` (`AsChainShape.witnessedApply`). This module locates that admission at a cut: the cut
that first writes the root into `K` is a block cut of that very block, and the block is kept in
its post-state (`kept_entry`). On a trace, `RunTrace.KeptAt` names such a cut: a block call of
`y` at which the block's root is new to `y`'s `K` and after which the block is in it, whether the
call accepted it into `Σ.T` or kept it only. On a trace whose calls follow the cut law,
`RunTrace.keptAt_first` finds the cut of fresh admission between a cut where the root is absent
and one after which the block is kept. -/

namespace Consensus.Goldilocks

namespace RunTrace

variable {P : Params} {A : NodeAC P} (tr : RunTrace A)

/-- `y` freshly admits `B` to `K` at cut `k`: an `fg_on_block(B)` call, accepted into `Σ.T` or
not, at which `B`'s root is not in `y`'s `K` and after which `B` is the kept block of its root. -/
def KeptAt (y : Fin P.n) (k : Nat) (B : A.Blk) : Prop :=
  ∃ acc, tr.CallAt y k (.fg (.block B acc)) ∧ (tr.state y k).fg.kept B.root = none ∧
    (tr.post k).fg.kept B.root = some B

theorem keptAt_iff (y : Fin P.n) (k : Nat) (B : A.Blk) :
    tr.KeptAt y k B ↔
      ∃ acc, tr.CallAt y k (.fg (.block B acc)) ∧ (tr.state y k).fg.kept B.root = none ∧
        (tr.post k).fg.kept B.root = some B :=
  Iff.rfl

/-- A cut that admits `B` to `K` is a block call of `B`. -/
theorem KeptAt.blockCallAt {tr : RunTrace A} {y : Fin P.n} {k : Nat} {B : A.Blk}
    (h : tr.KeptAt y k B) : tr.BlockCallAt y k B :=
  let ⟨acc, hc, _⟩ := h; ⟨acc, hc⟩

end RunTrace

namespace Node

variable {P : Params} {A : NodeAC P}

/-- A cut changes `K` only by admitting the block of a block cut under a root new to `K`. -/
theorem cutPost_kept (self : Fin P.n) (t : Time) (st : NodeState A) (c : Cut A) :
    (cutPost self t st c).fg.kept = st.fg.kept ∨
      ∃ C acc, c = .fg (.block C acc) ∧ st.fg.kept C.root = none ∧
        (cutPost self t st c).fg.kept = Function.update st.fg.kept C.root (some C) := by
  rw [cutPost_eq]
  rcases c with ((⟨C, _ | _⟩ | a | ⟨C, _ | a⟩) | ℓ)
  · cases hk : st.fg.keep C with
    | none => left; simp only [hk, Option.getD_none]
    | some st' =>
      have hkn := (Store.keep_eq_some hk).choose_spec.choose_spec.2.1
      refine Or.inr ⟨C, false, rfl, hkn, ?_⟩
      simp only [hk, Option.getD_some]
      obtain ⟨-, -, -, -, -, -, -, rfl⟩ := Store.keep_eq_some hk
      rfl
  · cases hb : st.fg.onBlock C with
    | none => left; simp only [hb, Option.getD_none]
    | some st' =>
      obtain ⟨pr, -, hp, -⟩ := Store.onBlock_eq_some hb
      refine Or.inr ⟨C, true, rfl, (Store.onBlock_kept_guards hb hp).1, ?_⟩
      simp only [hb, Option.getD_some]
      exact (Store.onBlock_kept hb).1
  · left
    obtain ⟨atts, he⟩ := st.fg.onAttestation_eq a
    simp only [he]
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- A kept root keeps its block along any cuts. -/
theorem kept_foldl_mono (self : Fin P.n) (t : Time) {r : Nat} {X : A.Blk} :
    ∀ (cs : List (Cut A)) (st : NodeState A), st.fg.kept r = some X →
      (cs.foldl (cutPost self t) st).fg.kept r = some X := by
  intro cs
  induction cs with
  | nil => exact fun _ h => h
  | cons c cs ih =>
    intro st h
    apply ih
    rcases cutPost_kept self t st c with he | ⟨C, acc, -, hn, he⟩
    · rw [he]; exact h
    · rw [he]
      by_cases hr : r = C.root
      · subst hr; rw [hn] at h; cases h
      · rw [Function.update_of_ne hr]; exact h

/-- **The cut of entry into `K`.** Along cuts whose block cuts are all of `B`, a root of `B` new
to `K` that is kept at the end is first written by a block cut of `B`, after which `B` is its
kept block. -/
theorem kept_entry (self : Fin P.n) (t : Time) (B : A.Blk) :
    ∀ (cs : List (Cut A)) (st : NodeState A),
      (∀ C acc, Cut.fg (.block C acc) ∈ cs → C = B) →
      st.fg.kept B.root = none → ((cs.foldl (cutPost self t) st).fg.kept B.root).isSome →
      ∃ j, ∃ hj : j < cs.length, ∃ acc, cs[j] = .fg (.block B acc) ∧
        ((cs.take (j + 1)).foldl (cutPost self t) st).fg.kept B.root = some B := by
  intro cs
  induction cs with
  | nil =>
    intro st _ h0 h1
    simp only [List.foldl_nil, h0, Option.isSome_none, Bool.false_eq_true] at h1
  | cons c cs ih =>
    intro st hall h0 h1
    rcases cutPost_kept self t st c with he | ⟨C, acc, hc, hn, he⟩
    · obtain ⟨j, hj, acc, hcj, hk⟩ :=
        ih (cutPost self t st c) (fun C acc h => hall C acc (List.mem_cons_of_mem _ h))
          (by rw [he]; exact h0) h1
      exact ⟨j + 1, by simp only [List.length_cons]; omega, acc, by simpa using hcj,
        by simpa only [List.take_succ_cons, List.foldl_cons] using hk⟩
    · subst hc
      have hCB := hall C acc List.mem_cons_self
      subst hCB
      refine ⟨0, by simp, acc, rfl, ?_⟩
      simp only [List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
      rw [he, Function.update_self]

end Node

namespace RunTrace

open Node

variable {P : Params} {A : NodeAC P} {tr : RunTrace A} {y : Fin P.n}

/-- On a trace whose calls of `y` follow the cut law, `y`'s `K` only grows. -/
theorem kept_state_mono
    (hlaw : ∀ k c, tr.CallAt y k c → CutStep y (tr.time k) (tr.state y k) c (tr.post k))
    {m n : Nat} (hmn : m ≤ n) {r : Nat} {X : A.Blk}
    (h : (tr.state y m).fg.kept r = some X) : (tr.state y n).fg.kept r = some X := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    by_cases hc : ∃ c, tr.CallAt y n c
    · obtain ⟨c, hc⟩ := hc
      rw [tr.state_succ_of_call hc, ← cutPost_of_cutStep (hlaw n c hc)]
      exact kept_foldl_mono y (tr.time n) [c] _ ih
    · rw [tr.state_succ_of_not fun c hc' => hc ⟨c, hc'⟩]
      exact ih

/-- A cut at which `B`'s root is absent from `y`'s `K` and after which `B` is kept is a fresh
admission of `B`. -/
theorem keptAt_of_step
    (hlaw : ∀ k c, tr.CallAt y k c → CutStep y (tr.time k) (tr.state y k) c (tr.post k))
    {m : Nat} {B : A.Blk} (h0 : (tr.state y m).fg.kept B.root = none)
    (h1 : (tr.state y (m + 1)).fg.kept B.root = some B) : tr.KeptAt y m B := by
  by_cases hc : ∃ c, tr.CallAt y m c
  · obtain ⟨c, hc⟩ := hc
    have hpost : tr.post m = cutPost y (tr.time m) (tr.state y m) c :=
      (cutPost_of_cutStep (hlaw m c hc)).symm
    rw [tr.state_succ_of_call hc, hpost] at h1
    rcases cutPost_kept y (tr.time m) (tr.state y m) c with he | ⟨C, acc, rfl, -, he⟩
    · rw [he, h0] at h1; cases h1
    · rw [he] at h1
      by_cases hr : B.root = C.root
      · rw [hr, Function.update_self] at h1
        obtain rfl := (Option.some.inj h1).symm
        exact ⟨acc, hc, h0, by rw [hpost, he, Function.update_self]⟩
      · rw [Function.update_of_ne hr, h0] at h1; cases h1
  · rw [tr.state_succ_of_not fun c hc' => hc ⟨c, hc'⟩, h0] at h1
    cases h1

/-- **The cut of fresh admission.** On a trace whose calls of `y` follow the cut law, between a
cut `a` at which `B`'s root is absent from `y`'s `K` and a cut `k ≥ a` after which `B` is kept, a
cut `m ∈ [a, k]` freshly admits `B`. -/
theorem keptAt_first
    (hlaw : ∀ k c, tr.CallAt y k c → CutStep y (tr.time k) (tr.state y k) c (tr.post k))
    {a k : Nat} (hak : a ≤ k) {B : A.Blk} (h0 : (tr.state y a).fg.kept B.root = none)
    (h1 : (tr.state y (k + 1)).fg.kept B.root = some B) :
    ∃ m, a ≤ m ∧ m ≤ k ∧ tr.KeptAt y m B := by
  induction k, hak using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, keptAt_of_step hlaw h0 h1⟩
  | succ k hak ih =>
    by_cases hk : (tr.state y (k + 1)).fg.kept B.root = some B
    · obtain ⟨m, ham, hmk, hm⟩ := ih hk
      exact ⟨m, ham, by omega, hm⟩
    · cases hX : (tr.state y (k + 1)).fg.kept B.root with
      | none => exact ⟨k + 1, by omega, le_rfl, keptAt_of_step hlaw hX h1⟩
      | some X =>
        have := kept_state_mono hlaw (Nat.le_succ (k + 1)) hX
        rw [h1] at this
        obtain rfl := Option.some.inj this
        exact absurd hX hk

end RunTrace

namespace Compose

open Node

variable {P : Params} {A : NodeAC P} (proposer : Nat → Fin P.n)
  (dg : Digest (List (FG.Att P.n)) A.Payload) (self : Fin P.n)

/-- The block cuts of the proposal step of a tick are all of one block. -/
private theorem proposal_block_cuts_eq (st : NodeState A) (t : Time) (x : Nat)
    {b b' : A.Blk} {acc acc' : Bool}
    (h : Cut.fg (.block b acc) ∈ (tickStep proposer dg self st t x .proposal).2)
    (h' : Cut.fg (.block b' acc') ∈ (tickStep proposer dg self st t x .proposal).2) :
    b = b' := by
  simp only [tickStep] at h h'
  split_ifs at h h'
  · revert h h'
    split
    · intro h; simp [Node.acProposal] at h
    · intro h h'
      simp only [List.mem_cons, reduceCtorEq, false_or, proposeBlock, Node.acProposal] at h h'
      exact (mem_onBlock_block _ _ _ _ h).trans (mem_onBlock_block _ _ _ _ h').symm
  · simp at h

/-- A block cut of a tick is a cut of its proposal step. -/
theorem tick_block_cut_proposal (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool)
    {b : A.Blk} {acc : Bool}
    (h : Cut.fg (.block b acc) ∈ (exec proposer dg self st t (.tick x fgDue)).2) :
    Cut.fg (.block b acc) ∈ (tickStep proposer dg self
      (tickStep proposer dg self st t x .acTick).1 t x .proposal).2 := by
  change Cut.fg (.block b acc) ∈ (onTick proposer dg self st t x fgDue).2 at h
  rw [onTick_cuts] at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · simp [tickStep, acCall] at h
    · exact h
  · split at h
    · simp only [tickStep] at h
      split at h
      · simp [acToFG] at h
      · simp only [attest, List.mem_cons, acToFG, reduceCtorEq, false_or] at h
        split at h <;> simp at h
    · simp at h

/-- **The block cuts of a tick are all of one block** (its own proposal). -/
theorem tick_block_cuts_eq (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool)
    {b b' : A.Blk} {acc acc' : Bool}
    (h : Cut.fg (.block b acc) ∈ (exec proposer dg self st t (.tick x fgDue)).2)
    (h' : Cut.fg (.block b' acc') ∈ (exec proposer dg self st t (.tick x fgDue)).2) :
    b = b' :=
  proposal_block_cuts_eq proposer dg self _ t x
    (tick_block_cut_proposal proposer dg self st t x fgDue h)
    (tick_block_cut_proposal proposer dg self st t x fgDue h')

/-- **The block cuts of a non-tick event are all of one block**: only a block event has block
cuts, all of its block. -/
theorem event_block_cuts_eq (st : NodeState A) (t : Time) (e : Event A)
    {b b' : A.Blk} {acc acc' : Bool}
    (h : Cut.fg (.block b acc) ∈ (exec proposer dg self st t e).2)
    (h' : Cut.fg (.block b' acc') ∈ (exec proposer dg self st t e).2) : b = b' := by
  cases e with
  | tick x fgDue => exact tick_block_cuts_eq proposer dg self st t x fgDue h h'
  | block C =>
    exact (mem_onBlock_block _ _ _ _ h).trans (mem_onBlock_block _ _ _ _ h').symm
  | message m => simp [exec, onMessage, acCall] at h
  | attestation a => simp [exec, onAttestation] at h
  | restart => simp [exec, restart, acCall] at h

/-- The FG state after a tick is the one after its proposal step: the AC tick and the FG update
(`ac_to_fg`, then `fg_attest`) leave `Σ` unchanged. -/
theorem tick_exec_fg (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool) :
    (exec proposer dg self st t (.tick x fgDue)).1.fg =
      (tickStep proposer dg self (tickStep proposer dg self st t x .acTick).1 t x
        .proposal).1.fg := by
  change (onTick proposer dg self st t x fgDue).1.fg = _
  cases fgDue
  · simp [onTick, runSteps, tickSteps]
  · simp only [onTick, runSteps, tickSteps, ↓reduceIte, List.foldl_cons, List.foldl_nil]
    simp only [tickStep]
    split
    · simp [acToFG]
    · simp only [attest, acToFG]
      split <;> rfl

end Compose

namespace Simulation

open Node AsChainShape
open AC (ACParams Payload)

variable {sp : ACParams}
  (proposer : Nat → Fin sp.n) (dg : Digest (List (FG.Att sp.n)) (Payload sp.n)) (self : Fin sp.n)

/-- The post-state of the cut at position `k` of a group. -/
theorem getElem_groupRecs_post (st : NodeState (goldilocksNode sp)) (t : Time) (id : Nat)
    (e : Event (goldilocksNode sp)) (k : Nat)
    (hk : k < (groupRecs proposer dg self st t id e).length) :
    (groupRecs proposer dg self st t id e)[k].post =
      ((exec proposer dg self st t e).2.take (k + 1)).foldl (cutPost self t) st := by
  have hk' : k < (cutPosts self t (exec proposer dg self st t e).2 st).length := by
    rw [length_cutPosts, ← length_groupRecs proposer dg self st t id e]; exact hk
  rw [← cutPosts_getElem self t _ st k hk', List.getElem_of_eq (groupRecs_eq _ _ _ _ _ _ _) hk]
  simp

/-- **A handler's entry into `K` is a cut of its group.** When a handler call writes the root of
one of its block cuts' blocks `B` into `K` (new before the call, kept after it), a cut of its
group is a block cut of `B` with `B` kept in its post-state. -/
theorem groupRecs_kept_entry (st : NodeState (goldilocksNode sp)) (t : Time) (id : Nat)
    (e : Event (goldilocksNode sp)) {B : Blk sp} {acc : Bool}
    (hm : Cut.fg (.block B acc) ∈ (exec proposer dg self st t e).2)
    (h0 : st.fg.kept B.root = none)
    (h1 : ((exec proposer dg self st t e).1.fg.kept B.root).isSome) :
    ∃ r ∈ groupRecs proposer dg self st t id e, ∃ acc', r.label = .fg (.block B acc') ∧
      r.post.fg.kept B.root = some B ∧ r.node = self ∧ r.time = t := by
  rw [← foldl_cutPost_exec proposer dg self st t e] at h1
  have hall : ∀ (C : Blk sp) (a : Bool),
      Cut.fg (.block C a) ∈ (exec proposer dg self st t e).2 → C = B :=
    fun C _ hC => Compose.event_block_cuts_eq (A := goldilocksNode sp) proposer dg self st t e hC hm
  have hent := kept_entry (P := sp.toParams) (A := goldilocksNode sp) self t B
    (exec proposer dg self st t e).2 st
  obtain ⟨j, hj, acc', hcj, hk⟩ := hent hall h0 h1
  have hj' : j < (groupRecs proposer dg self st t id e).length := by
    rw [length_groupRecs]; exact hj
  obtain ⟨hn, ht, -, -, hl⟩ := getElem_groupRecs proposer dg self st t id e j hj'
  refine ⟨_, List.getElem_mem hj', acc', ?_, ?_, hn, ht⟩
  · rw [hl]; exact hcj
  · rw [getElem_groupRecs_post proposer dg self st t id e j hj']; exact hk

end Simulation

end Consensus.Goldilocks

end
