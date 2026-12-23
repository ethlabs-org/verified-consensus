module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.ExpiryFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordLocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation

public section

/-! # Goldilocks under `Sleepy`: record writes inside one call

Which blocks one AC call can write as the record (`Writes`, `call_writes`), and that a changed
record has an actual writer whose optimistic fast lock stays stored (`call_record_writer`), with
the keep and write toolkit (`KeepAll`, `RecLock`, `call_reclock`) that `Compose/Sleepy/Served`
builds the record step on. Both read the record and lock changes of the call one by one
(`RecordLocks.call_steps`). Split out of `Compose/Sleepy/Served`, so that a new writer fact does
not rebuild Served's cone. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote Payload)
open RecordLocks (RecordStep call_steps tryVote_steps)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-! ### Record writes inside one call -/

section Writes

variable {FGP : Type} {sp : ACParams}

/-- The record moves from `r` to `r'` by a sequence of `update_latest_confirmed` writes with
candidates `C ∈ Φ.tree` satisfying `New`: each keeps the record when `C ⪯` it in the tree and
moves it to `C` otherwise. -/
def Writes (Φ : AC.Frm sp.n FGP) (New : AC.Blk sp.n FGP → Prop) : Nat → Nat → Prop :=
  Relation.ReflTransGen fun r r' => ∃ C ∈ Φ.tree, New C ∧
    ((AC.AncR Φ C r ∧ r' = r) ∨ (¬ AC.AncR Φ C r ∧ r' = C.root))

theorem writes_iff {Φ : AC.Frm sp.n FGP} {New : AC.Blk sp.n FGP → Prop} {r r' : Nat} :
    Writes Φ New r r' ↔ Relation.ReflTransGen (fun r r' => ∃ C ∈ Φ.tree, New C ∧
      ((AC.AncR Φ C r ∧ r' = r) ∨ (¬ AC.AncR Φ C r ∧ r' = C.root))) r r' := Iff.rfl

theorem Writes.mono {Φ : AC.Frm sp.n FGP} {New New' : AC.Blk sp.n FGP → Prop}
    {r r' : Nat} (h : Writes Φ New r r') (hN : ∀ C, New C → New' C) : Writes Φ New' r r' :=
  Relation.ReflTransGen.mono (fun _ _ ⟨C, hC, hn, h⟩ => ⟨C, hC, hN C hn, h⟩) _ _ h

theorem Writes.of_eq {Φ : AC.Frm sp.n FGP} {New : AC.Blk sp.n FGP → Prop} {r r' : Nat}
    (h : r' = r) : Writes Φ New r r' :=
  h ▸ .refl

/-- The record and lock changes of a call (`RecordStep`) write their selections and results. -/
private theorem writes_of_steps {Φ : AC.Frm sp.n FGP} {t : Time} {Res Opt : AC.Blk sp.n FGP → Prop}
    {A A' : AC.ACState sp.n} (hs : Relation.ReflTransGen (RecordStep Φ t Res Opt) A A') :
    Writes Φ (fun C => Res C ∨ Opt C) A.latestConfirmed A'.latestConfirmed := by
  have write (A : AC.ACState sp.n) {C : AC.Blk sp.n FGP} (hC : C ∈ Φ.tree) (h : Res C ∨ Opt C) :
      Writes Φ (fun C => Res C ∨ Opt C) A.latestConfirmed
        (AC.updateLatestConfirmed sp A Φ C).latestConfirmed := by
    refine Relation.ReflTransGen.single ⟨C, hC, h, ?_⟩
    unfold AC.updateLatestConfirmed
    split_ifs with h
    exacts [Or.inl ⟨h, rfl⟩, Or.inr ⟨h, rfl⟩]
  induction hs with
  | refl => exact .refl
  | @tail A₁ _ _ hstep ih =>
    refine ih.trans ?_
    cases hstep with
    | keep hr => exact Writes.of_eq hr
    | optimistic hs hB =>
      rw [AC.optimisticConfirmation_latestConfirmed_of_some hs]
      exact write A₁ (AC.optimisticSelect_mem_tree hs) (Or.inr hB)
    | @update C hC hR =>
      by_cases hv : AC.conflictsWithLock sp A₁.locks Φ t C
      · exact Writes.of_eq (AC.updateConfirmation_latestConfirmed_of_veto hC hv)
      · rw [AC.updateConfirmation_latestConfirmed_of_some hC hv]
        exact write A₁ (AC.deepest_mem hC).1.1 (Or.inl hR)

theorem writes_tryVote (x : Fin sp.n) (A : AC.ACState sp.n) (Φ : AC.Frm sp.n FGP)
    (t : Time) :
    Writes Φ (fun B => ∃ e ∈ (AC.tryVote sp x A Φ t).2,
        AC.optimisticSelect sp (AC.admitVote sp e.readPoint t e.msg) Φ t = some B)
      A.latestConfirmed (AC.tryVote sp x A Φ t).1.latestConfirmed :=
  (writes_of_steps (tryVote_steps (Res := fun _ => False) x fun e he _ hB => ⟨e, he, hB⟩)).mono
    fun _ h => h.resolve_left id

variable {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n FGP)}
  {tr : AC.GTrace sp FGP}

/-- The record and lock changes of an honest call. -/
private theorem honest_call_steps {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    {x : Fin sp.n} (hx : x ∈ H) {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)}
    (hc : tr.CallAt x i ℓ) :
    Relation.ReflTransGen (RecordStep ℓ.frame (tr.time i)
        (fun C => ∃ CV, AC.ResultAt tr x i (sp.slot (tr.time i) - 1) C CV)
        (fun C => ∃ CV, AC.OptimisticLockAt tr x i (sp.slot (tr.time i)) C CV))
      (tr.state x i) (tr.post i) := by
  have he := hr.exec i ℓ hc.2 (hc.1 ▸ hx)
  rw [hc.1] at he
  exact call_steps hc (AC.frameIn_of_callAt hr hx hc).1 (hr.time_nonneg i) he

/-- **The record writes of a call**: every candidate is the result of the call's update or the
selection of one of its optimistic checks. -/
theorem call_writes {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini) {x : Fin sp.n}
    (hx : x ∈ H) {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)} (hc : tr.CallAt x i ℓ) :
    Writes ℓ.frame (fun C => ∃ s CV, AC.ResultAt tr x i s C CV ∨ AC.OptimisticLockAt tr x i s C CV)
      (tr.state x i).latestConfirmed (tr.post i).latestConfirmed :=
  (writes_of_steps (honest_call_steps hr hx hc)).mono fun _ h =>
    h.elim (fun ⟨CV, h⟩ => ⟨_, CV, Or.inl h⟩) fun ⟨CV, h⟩ => ⟨_, CV, Or.inr h⟩

/-! ### The record and its fast lock inside one call -/

/-- A lock that every lock function keeps at `(Φ, t)`: of the previous slot or later, live at
`t`, on a block of the tree that is its own viable ancestor. -/
def KeepOK (Φ : AC.Frm sp.n FGP) (t : Time) (l : AC.Lock) : Prop :=
  sp.slot t ≤ l.slot + 1 ∧ l.LiveAt sp t ∧ ∃ B ∈ Φ.tree, B.root = l.block ∧
    (B ∈ Φ.viableTree Φ.tree ∨ Φ.Anc B Φ.F)

/-- `A'` holds every lock of `A` that the lock functions keep. -/
def KeepAll (Φ : AC.Frm sp.n FGP) (t : Time) (A A' : AC.ACState sp.n) : Prop :=
  ∀ l ∈ A.locks, KeepOK Φ t l → l ∈ A'.locks

theorem keepOK_iff {Φ : AC.Frm sp.n FGP} {t : Time} {l : AC.Lock} :
    KeepOK Φ t l ↔ sp.slot t ≤ l.slot + 1 ∧ l.LiveAt sp t ∧ ∃ B ∈ Φ.tree, B.root = l.block ∧
      (B ∈ Φ.viableTree Φ.tree ∨ Φ.Anc B Φ.F) := Iff.rfl

theorem keepAll_iff {Φ : AC.Frm sp.n FGP} {t : Time} {A A' : AC.ACState sp.n} :
    KeepAll Φ t A A' ↔ ∀ l ∈ A.locks, KeepOK Φ t l → l ∈ A'.locks := Iff.rfl

private theorem live_keep {Φ : AC.Frm sp.n FGP} (hΦ : FrameOK Φ) {t : Time} {L : Set AC.Lock}
    {l : AC.Lock} (hl : l ∈ L) (hk : KeepOK Φ t l) : l ∈ AC.liveLocks sp L Φ t := by
  obtain ⟨-, hs, B, hB, hBr, hc⟩ := hk
  exact ⟨l, hl, B, hB, hBr, hs, by rw [AC.viableAncestor_self hΦ hB hc, hBr]⟩

private theorem keepAll_unlock {Φ : AC.Frm sp.n FGP} (hΦ : FrameOK Φ) {t : Time}
    {A A' : AC.ACState sp.n} {V : AC.View sp.n}
    (h : A'.locks = AC.unlock sp A.locks Φ t ((sp.slot t : Int) - 1) V) : KeepAll Φ t A A' := by
  intro l hl hk
  rw [h]
  obtain ⟨B, hB, hBr, -⟩ := hk.2.2
  refine ⟨l, live_keep hΦ hl hk, B, hB, hBr, ?_⟩
  rw [ite_eq_right (by have := hk.1; omega)]

/-- The record of a state inside a call from the record `r₀`: unchanged, or the root of a block
`C` of the tree that the call wrote, with `Res C` (a result), or with `Opt C` (an optimistic
selection) and the fast lock of the slot on the viable ancestor of `C`. -/
def RecLock (Φ : AC.Frm sp.n FGP) (t : Time) (r₀ : Nat)
    (Res Opt : AC.Blk sp.n FGP → Prop) (A : AC.ACState sp.n) : Prop :=
  A.latestConfirmed = r₀ ∨ ∃ C ∈ Φ.tree, A.latestConfirmed = C.root ∧
    (Res C ∨ (Opt C ∧ ∃ e, sp.slot t + 2 ≤ e ∧
      (⟨(Φ.viableAncestor C).root, sp.slot t, true, e⟩ : AC.Lock) ∈ A.locks))

theorem recLock_iff {Φ : AC.Frm sp.n FGP} {t : Time} {r₀ : Nat}
    {Res Opt : AC.Blk sp.n FGP → Prop} {A : AC.ACState sp.n} :
    RecLock Φ t r₀ Res Opt A ↔ A.latestConfirmed = r₀ ∨ ∃ C ∈ Φ.tree, A.latestConfirmed = C.root ∧
      (Res C ∨ (Opt C ∧ ∃ e, sp.slot t + 2 ≤ e ∧
        (⟨(Φ.viableAncestor C).root, sp.slot t, true, e⟩ : AC.Lock) ∈ A.locks)) := Iff.rfl

private theorem RecLock.keep {Φ : AC.Frm sp.n FGP} (hΦ : FrameOK Φ) {t : Time} {r₀ : Nat}
    {Res Opt : AC.Blk sp.n FGP → Prop} {A A' : AC.ACState sp.n}
    (h : RecLock Φ t r₀ Res Opt A) (hk : KeepAll Φ t A A')
    (hr : A'.latestConfirmed = A.latestConfirmed) : RecLock Φ t r₀ Res Opt A' := by
  rcases h with h | ⟨C, hC, hCr, hres | ⟨hopt, e, he, hl⟩⟩
  · exact Or.inl (hr.trans h)
  · exact Or.inr ⟨C, hC, hr.trans hCr, Or.inl hres⟩
  · have hcan := Frame.ancestorCandidate_iff.mp
      (Frame.isViableAncestor_iff.mp (AC.viableAncestor_spec hΦ hC)).2.1
    exact Or.inr ⟨C, hC, hr.trans hCr, Or.inr ⟨hopt, e, he, hk _ hl ⟨Nat.le_succ _,
      (Nat.le_add_right _ 2).trans he, _, (AC.viableAncestor_anc hΦ hC).1, rfl, hcan.symm⟩⟩⟩

/-- The record and lock changes of a call keep the keepable locks, and a record that they change
is the last block written, with its fast lock if an optimistic check wrote it. -/
private theorem recLock_of_steps {Φ : AC.Frm sp.n FGP} (hΦ : FrameOK Φ) {t : Time}
    {Res Opt : AC.Blk sp.n FGP → Prop} {A A' : AC.ACState sp.n} (hwf : AC.LocksWF sp A.locks)
    (hs : Relation.ReflTransGen (RecordStep Φ t Res Opt) A A') :
    AC.LocksWF sp A'.locks ∧ KeepAll Φ t A A' ∧ RecLock Φ t A.latestConfirmed Res Opt A' := by
  have added {A A' : AC.ACState sp.n} {s : Nat} {N : Set (Nat × Bool × Nat)}
      (h : A'.locks = AC.addLocks sp A.locks Φ t s N) : KeepAll Φ t A A' :=
    fun _ hl hk => h ▸ live_keep hΦ (Or.inl hl) hk
  induction hs with
  | refl => exact ⟨hwf, fun _ hl _ => hl, Or.inl rfl⟩
  | @tail A₁ A₂ _ hstep ih =>
    obtain ⟨hwf₁, hk₁, h₁⟩ := ih
    suffices h : AC.LocksWF sp A₂.locks ∧ KeepAll Φ t A₁ A₂ ∧
        RecLock Φ t A.latestConfirmed Res Opt A₂ from
      ⟨h.1, fun l hl hk => h.2.1 l (hk₁ l hl hk) hk, h.2.2⟩
    cases hstep with
    | keep hr hl =>
      have hk : KeepAll Φ t A₁ A₂ := by
        rcases hl with hl | ⟨V, hl⟩
        exacts [fun _ h _ => hl ▸ h, keepAll_unlock hΦ hl]
      refine ⟨?_, hk, h₁.keep hΦ hk hr⟩
      rcases hl with hl | ⟨V, hl⟩ <;> rw [hl]
      exacts [hwf₁, hwf₁.unlock Φ t _ V]
    | @optimistic B hs hB =>
      have hBt := AC.optimisticSelect_mem_tree hs
      have he := AC.le_fastExpiry (sp := sp) A₁.locks Φ t _ (fun l hl => hwf₁.cap hl) le_rfl
      have hk := added (AC.optimisticConfirmation_locks_of_some hs)
      refine ⟨hwf₁.optimisticConfirmation Φ t, hk, ?_⟩
      have hr := AC.updateLatestConfirmed_mem (sp := sp) A₁ Φ B
      rw [← AC.optimisticConfirmation_latestConfirmed_of_some hs] at hr
      refine hr.elim (h₁.keep hΦ hk) fun hr => Or.inr ⟨B, hBt, hr, Or.inr ⟨hB, _, he, ?_⟩⟩
      rw [AC.optimisticConfirmation_locks_of_some hs]
      exact ⟨⟨B.root, sp.slot t, true, _⟩, Or.inr ⟨_, Set.mem_singleton _, rfl⟩, B, hBt, rfl,
        (Nat.le_add_right _ 2).trans he, rfl⟩
    | @update C hC hR =>
      have hk := added (AC.updateConfirmation_locks_of_some (t := t) hC)
      refine ⟨hwf₁.updateConfirmation Φ t _ (Nat.sub_le _ _), hk, ?_⟩
      by_cases hv : AC.conflictsWithLock sp A₁.locks Φ t C
      · exact h₁.keep hΦ hk (AC.updateConfirmation_latestConfirmed_of_veto hC hv)
      have hr := AC.updateLatestConfirmed_mem (sp := sp) A₁ Φ C
      rw [← AC.updateConfirmation_latestConfirmed_of_some hC hv] at hr
      exact hr.elim (h₁.keep hΦ hk) fun hr =>
        Or.inr ⟨C, (AC.deepest_mem hC).1.1, hr, Or.inl hR⟩

/-- **The record and its fast lock across a call**: the call keeps the keepable locks, and leaves
the record unchanged or names a block of the frame that it wrote, as a result of its update, or
as the selection of one of its optimistic checks with that slot's fast lock on its viable
ancestor. -/
theorem call_reclock {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y)) {x : Fin sp.n}
    (hx : x ∈ H) {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)} (hc : tr.CallAt x i ℓ) :
    KeepAll ℓ.frame (tr.time i) (tr.state x i) (tr.post i) ∧
      RecLock ℓ.frame (tr.time i) (tr.state x i).latestConfirmed
        (fun C => ∃ s CV, AC.ResultAt tr x i s C CV)
        (fun C => ∃ CV, AC.OptimisticLockAt tr x i (sp.slot (tr.time i)) C CV) (tr.post i) := by
  obtain ⟨-, hk, h⟩ := recLock_of_steps (AC.frameIn_of_callAt hr hx hc).1
    (AC.locksWF_state hr hini hx i) (honest_call_steps hr hx hc)
  exact ⟨hk, h.imp_right fun ⟨C, hC, hCr, h⟩ =>
    ⟨C, hC, hCr, h.imp_left fun ⟨CV, h⟩ => ⟨_, CV, h⟩⟩⟩

/-- A changed record has an actual writer in this call. An optimistic writer also
leaves its normalized fast lock in the post-state; no read invariant is required. -/
theorem call_record_writer {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {x : Fin sp.n} (hx : x ∈ H) {i : Nat}
    {ℓ : ACLabel (AC.goldilocksAC sp FGP)} (hc : tr.CallAt x i ℓ)
    (hne : (tr.post i).latestConfirmed ≠ (tr.state x i).latestConfirmed) :
    ∃ C ∈ ℓ.frame.tree, (tr.post i).latestConfirmed = C.root ∧
      ((∃ s CV, AC.ResultAt tr x i s C CV) ∨
        ((∃ CV, AC.OptimisticLockAt tr x i (sp.slot (tr.time i)) C CV) ∧
          ∃ e, (⟨(ℓ.frame.viableAncestor C).root, sp.slot (tr.time i), true, e⟩ : AC.Lock) ∈
            (tr.post i).locks)) :=
  ((call_reclock hr hini hx hc).2.resolve_left hne).imp fun _ ⟨hC, hr, h⟩ =>
    ⟨hC, hr, h.imp_right fun ⟨ho, e, _, hl⟩ => ⟨ho, e, hl⟩⟩

end Writes

end Consensus.Goldilocks.Compose

end
