module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.LockComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The base of the optimistic window

The window invariant of G4(b) holds from the call that first sees a full batch: every honest seat
has a vote of the slot at or above `x` in the full view of the slot, and a fact `R` about the
payload (for a FULL candidate, the payload held) holds. A full batch only appears at a receive that
the same call follows with an optimistic step, so one AC call carries
`full batch ∧ R → confirmation and fast lock at or above x` (`step_base`). -/

public section

namespace Consensus.EpbsGoldilocks

/-- A vote in the full view names a target rooted in the frame. -/
theorem root_of_support {n : Nat} {A : State n} {Φ : Frame n} {s : Nat} {a : HeadVote n}
    (ha : a ∈ (A.headView Φ s ⊤).support) : ∃ B ∈ Φ.tree, B.root = a.target.root :=
  let ⟨⟨B, hB, hr, _⟩, _⟩ := AC.headStamp_lt_iff.mp (mem_headView_top_support.mp ha).2
  ⟨B, hB, hr⟩

namespace AC

open Goldilocks.AC (ACParams)

private theorem stamp_map {α β : Type} (l : List (α × Time)) (f : α → β) (p : β → Prop) :
    State.stamp (l.map (Prod.map f id)) p = State.stamp l (p ∘ f) := by
  unfold State.stamp
  rw [List.foldl_map]
  rfl

/-- Target stamps ignore the erasure of payment evidence. -/
theorem targetStamp_eraseState {n : Nat} (A : State n) (x : Node) :
    (eraseState A).targetStamp x = A.targetStamp x := by
  have hb : (eraseState A).blocks = A.blocks.map (Prod.map eraseBlock id) := rfl
  have hp : (fun p : Envelope n => ∃ B t, (B, t) ∈ (eraseState A).blocks ∧ B.root = x.root ∧
      p.Binds B id) = fun p => ∃ B t, (B, t) ∈ A.blocks ∧ B.root = x.root ∧ p.Binds B id := by
    funext p
    apply propext
    rw [hb]
    constructor
    · rintro ⟨B, t, hBt, hr, hbd⟩
      obtain ⟨⟨B₀, t₀⟩, h₀, he⟩ := List.mem_map.mp hBt
      simp only [Prod.map, id, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨B₀, t₀, h₀, hr, hbd⟩
    · rintro ⟨B, t, hBt, hr, hbd⟩
      exact ⟨eraseBlock B, t, List.mem_map.mpr ⟨(B, t), hBt, rfl⟩, hr, hbd⟩
  unfold State.targetStamp
  dsimp only
  rw [hp, hb, stamp_map]
  rfl

/-- Full views ignore the erasure of payment evidence. -/
theorem headView_eraseState {n : Nat} (A : State n) (Φ : Frame n) (s : Nat)
    (cut : Goldilocks.AC.ETime) : (eraseState A).headView Φ s cut = A.headView Φ s cut := by
  have h : (eraseState A).headStamp Φ = A.headStamp Φ := by
    funext v
    unfold State.headStamp
    rw [targetStamp_eraseState]
  unfold State.headView
  rw [h]
  rfl

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- **A non-restart AC call keeps the restart time.** -/
theorem step_restartTime (self : Fin sp.n) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    ((epbsAC sp).step self A Ψ t c).1.restartTime = A.restartTime :=
  Compat.step_restartTime A Ψ t self c hc

/-- **A full batch**: every seat of `Hn` has a vote of slot `σ` in the full view. -/
def FullBatch (Φ : Frame sp.n) (σ : Nat) (Hn : Finset (Fin sp.n)) (A : State sp.n) : Prop :=
  ∀ k ∈ Hn, ∃ a ∈ (A.headView Φ σ ⊤).support, a.signer = k

theorem fullBatch_iff {σ : Nat} {Hn : Finset (Fin sp.n)} : FullBatch Φ σ Hn A ↔
    ∀ k ∈ Hn, ∃ a ∈ (A.headView Φ σ ⊤).support, a.signer = k := Iff.rfl

/-- A full batch reads only the pool, the blocks and the envelopes. -/
theorem FullBatch.congr {σ : Nat} {Hn : Finset (Fin sp.n)} {B : State sp.n}
    (h : FullBatch Φ σ Hn A) (hh : B.heads = A.heads) (hb : B.blocks = A.blocks)
    (he : B.envelopes = A.envelopes) : FullBatch Φ σ Hn B := by
  have hv : B.headView Φ σ ⊤ = A.headView Φ σ ⊤ := by
    unfold State.headView State.headStamp State.targetStamp
    rw [hh, hb, he]
  unfold FullBatch
  rw [hv]
  exact h

theorem FullBatch.erase {σ : Nat} {Hn : Finset (Fin sp.n)} :
    FullBatch Φ σ Hn (eraseState A) ↔ FullBatch Φ σ Hn A := by
  unfold FullBatch
  rw [headView_eraseState]

private theorem optimistic_view : (optimistic sp A Φ t).heads = A.heads ∧
    (optimistic sp A Φ t).blocks = A.blocks ∧ (optimistic sp A Φ t).envelopes = A.envelopes := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- The pool facts a call needs: its ballots of the slot are assigned, the honest ones at or
above `x` and the ones outside `F` on `x`'s line. -/
def PoolAbove (Φ : Frame sp.n) (x : Node) (σ : Nat) (seats Hn F : Finset (Fin sp.n))
    (pool : Pool sp.n Node) : Prop :=
  PoolOnLine Φ x σ seats F pool ∧ ∀ e ∈ pool, e.1.slot = σ → e.1.signer ∈ Hn →
    (∃ B ∈ Φ.tree, B.root = e.1.target.root) → Extends Φ x e.1.target

theorem poolAbove_iff {x : Node} {σ : Nat} {seats Hn F : Finset (Fin sp.n)}
    {pool : Pool sp.n Node} : PoolAbove Φ x σ seats Hn F pool ↔
    PoolOnLine Φ x σ seats F pool ∧ ∀ e ∈ pool, e.1.slot = σ → e.1.signer ∈ Hn →
      (∃ B ∈ Φ.tree, B.root = e.1.target.root) → Extends Φ x e.1.target := Iff.rfl

theorem PoolAbove.mono {x : Node} {σ : Nat} {seats Hn F : Finset (Fin sp.n)}
    {pool pool' : Pool sp.n Node}
    (h : PoolAbove Φ x σ seats Hn F pool') (hsub : ∀ e ∈ pool, e ∈ pool') :
    PoolAbove Φ x σ seats Hn F pool :=
  ⟨poolOnLine_iff.mpr fun e he => poolOnLine_iff.mp h.1 e (hsub e he),
    fun e he => h.2 e (hsub e he)⟩

section Base

variable (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
  {x : Node} (hxT : ∃ B ∈ Φ.tree, B.root = x.root) (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ x)
  (hx : Confirmation.Candidate Φ (sp.slot t) x) (h0 : 0 < sp.slot t)
  (hlt : t < sp.ts (sp.slot t) + 2 * sp.Δ)
  (seats Hn F : Finset (Fin sp.n)) (hHs : Hn ⊆ seats) (hseats : seats.card = sp.committeeSize)
  (hFault : 4 * (seats \ Hn).card < seats.card) (hFault' : 4 * (seats ∩ F).card < 3 * seats.card)
  (R : State sp.n → Prop)
  (hR : ∀ A B : State sp.n, GrowsPayload A B → R A → R B)

include hTree hRoot hFb hx h0 hlt hHs hseats hFault in
/-- **An optimistic step on a full batch confirms and fast-locks at or above `x`**, with every
lock on `x`'s line. -/
theorem optimistic_base (hj : joined sp A t) (hlocks : LocksLine Φ x (sp.slot t) A)
    (hP : PoolAbove Φ x (sp.slot t) seats Hn F A.heads) (hB : FullBatch Φ (sp.slot t) Hn A) :
    Extends Φ x (optimistic sp A Φ t).latestConfirmed ∧
      LockAbove Φ x (sp.slot t) (optimistic sp A Φ t) := by
  have hveto : ¬ veto sp A Φ t x := fun hv =>
    (anchor_comparable hFb fun l hl => live_comparable hRoot
      (fun l hl he hr => locksIn_iff.mp hlocks l hl he hr) hl).elim hv.1 hv.2
  refine optimistic_establish hTree hRoot ⟨hj, h0, hlt⟩ hx hveto seats Hn hHs hseats hFault
    (fun a ha => ?_) (fun a ha hk => ?_) (fun k hk => ?_)
  · obtain ⟨⟨u, hu, hs⟩, -⟩ := mem_headView_top_support.mp ha
    exact (poolOnLine_iff.mp hP.1 (a, u) hu hs).1
  · obtain ⟨⟨u, hu, hs⟩, -⟩ := mem_headView_top_support.mp ha
    exact hP.2 (a, u) hu hs hk (root_of_support ha)
  · obtain ⟨a, ha, rfl⟩ := hB k hk
    exact ⟨a, ha, rfl, root_of_support ha⟩

include hTree hRoot hxT hFb hx h0 hlt hHs hseats hFault hFault' hR in
/-- **One AC call carries the base of the optimistic window** at a time of the slot before the
regular confirmation: when the call ends with a full batch and `R`, its confirmation and a fast
lock of the slot are at or above `x`. Every optimistic
step that a full batch reaches confirms (`optimistic_base`), and an unlock keeps both. -/
theorem step_base {Ψ : Frame sp.n} (hΦ : Φ = eraseFrame Ψ) (self : Fin sp.n)
    (hj : joined sp A t) (hlocks : LocksLine Φ x (sp.slot t) A)
    (hDom : ∀ A' : State sp.n, GrowsPayload A A' → R A' → domain sp A' Φ Φ.tree x)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart)
    (hW : (∀ B, c ≠ .block B) → FullBatch Φ (sp.slot t) Hn A ∧ R A →
      Extends Φ x A.latestConfirmed ∧ LockAbove Φ x (sp.slot t) A)
    (hP : PoolAbove Φ x (sp.slot t) seats Hn F ((epbsAC sp).step self A Ψ t c).1.heads) :
    FullBatch Φ (sp.slot t) Hn ((epbsAC sp).step self A Ψ t c).1 ∧
        R ((epbsAC sp).step self A Ψ t c).1 →
      Extends Φ x ((epbsAC sp).step self A Ψ t c).1.latestConfirmed ∧
        LockAbove Φ x (sp.slot t) ((epbsAC sp).step self A Ψ t c).1 := by
  subst hΦ
  let P₀ (B : State sp.n) : Prop := joined sp B t ∧ LocksLine (eraseFrame Ψ) x (sp.slot t) B ∧
    GrowsPayload A B
  let P (B : State sp.n) : Prop := P₀ B ∧ (FullBatch (eraseFrame Ψ) (sp.slot t) Hn B ∧ R B →
    Extends (eraseFrame Ψ) x B.latestConfirmed ∧ LockAbove (eraseFrame Ψ) x (sp.slot t) B)
  have closed (z w : Node) (h : Extends (eraseFrame Ψ) z w) (hw : Extends (eraseFrame Ψ) x w ∨
      Extends (eraseFrame Ψ) w x) := comparable_of_extends hRoot hw h
  have h₀ : P₀ (eraseState A) :=
    ⟨hj, locksIn_of_locks_eq (A := A) rfl hlocks, growsPayload_iff.mpr ⟨fun _ h => h, fun _ h => h⟩⟩
  refine (step_ind (P₀ := P₀) (P := P) (fun _ h => h.1) (fun B B' hs hl h => ?_) self
    (ne_of_lt hlt) c hc (fun B C hr hsub h => ?_) h₀ fun hc' => ⟨h₀, fun h => ?_⟩).2
  · obtain ⟨⟨hj, hlk, hg⟩, hW⟩ := h
    refine ⟨⟨hs.restartTime.trans_le hj, unlocked_in closed (.inr hFb) hlk hl,
      hg.trans (growsPayload_iff.mpr
        ⟨fun _ h => hs.envelopes ▸ h, fun _ h => hs.observations ▸ h⟩)⟩,
      fun h => ?_⟩
    have hRB : R B := hR _ _ (growsPayload_iff.mpr
      ⟨fun _ h => hs.envelopes ▸ h, fun _ h => hs.observations ▸ h⟩) h.2
    obtain ⟨h1, h2⟩ := hW ⟨h.1.congr hs.heads.symm hs.blocks.symm hs.envelopes.symm, hRB⟩
    exact ⟨hs.latest ▸ h1, unlocked_lockAbove hTree hRoot hxT (hDom B hg hRB) h2 hl⟩
  · obtain ⟨hj, hlk, hg⟩ := h
    have hP' := hP.mono hsub
    have hjC : joined sp C t := hr.restartTime.trans_le hj
    have hlC : LocksLine (eraseFrame Ψ) x (sp.slot t) C := locksIn_of_locks_eq hr.locks hlk
    refine ⟨⟨(optimistic_restartTime ..).trans_le hjC,
      optimistic_in closed hlC seats F hseats hFault' (poolOnLine_iff.mp hP'.1),
      (hg.trans hr.payload).trans optimistic_growsPayload⟩, fun h => ?_⟩
    obtain ⟨hh, hb, he⟩ := optimistic_view (sp := sp) (A := C) (Φ := eraseFrame Ψ) (t := t)
    exact optimistic_base hTree hRoot hFb hx h0 hlt seats Hn F hHs hseats hFault hjC hlC hP'
      (h.1.congr hh.symm hb.symm he.symm)
  · obtain ⟨h1, h2⟩ := hW hc' ⟨FullBatch.erase.mp h.1, hR (eraseState A) A
      (growsPayload_iff.mpr ⟨fun _ h => h, fun _ h => h⟩) h.2⟩
    obtain ⟨l, hl, h2⟩ := lockAbove_iff.mp h2
    exact ⟨h1, lockAbove_iff.mpr ⟨l, hl, h2⟩⟩

end Base

end AC

section Run

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The ballots of slot `s` in a pool are assigned to `seats`, those of signers outside `F` are
comparable with `x` and those of signers in `Hn` are at or above `x`, in the honest tree. -/
def PoolAboveRun (r : (epbsSystem ep V).Run) (x : Node) (s : Nat)
    (seats Hn F : Finset (Fin (Fintype.card V))) (pool : Pool (Fintype.card V) Node) : Prop :=
  PoolRun r x s seats F pool ∧
    ∀ e ∈ pool, e.1.slot = s → e.1.signer ∈ Hn → RunExtends r x e.1.target

theorem poolAboveRun_iff {x : Node} {s : Nat} {seats Hn F : Finset (Fin (Fintype.card V))}
    {pool : Pool (Fintype.card V) Node} : PoolAboveRun r x s seats Hn F pool ↔
      PoolRun r x s seats F pool ∧
        ∀ e ∈ pool, e.1.slot = s → e.1.signer ∈ Hn → RunExtends r x e.1.target := Iff.rfl

theorem PoolAboveRun.mono {x : Node} {s : Nat} {seats Hn F : Finset (Fin (Fintype.card V))}
    {pool pool' : Pool (Fintype.card V) Node} (h : PoolAboveRun r x s seats Hn F pool')
    (hsub : ∀ e ∈ pool, e ∈ pool') : PoolAboveRun r x s seats Hn F pool :=
  ⟨h.1.mono hsub, fun e he => h.2 e (hsub e he)⟩

/-- **The run-level pool facts in a call's frame**, at a node whose store lies in the honest
tree and holds `x`'s beacon above its finalized tip. -/
theorem poolAbove_of_run {L : Family.Local ep (Model.pubOf r.1)}
    (hr : L.node.fg.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hHon : L.node.fg.tree ⊆ HonestBlocks r)
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    {x : Node} {X : Beacon (Fintype.card V)} (hX : X ∈ L.node.fg.tree) (hXr : X.root = x.root)
    (hFX : L.node.fg.Anc L.node.fg.F X) {s : Nat} {seats Hn F : Finset (Fin (Fintype.card V))}
    {pool : Pool (Fintype.card V) Node} (hP : PoolAboveRun r x s seats Hn F pool) :
    AC.PoolAbove (eraseFrame (Goldilocks.Node.frame L.node)) x s seats Hn F pool := by
  refine AC.poolAbove_iff.mpr ⟨poolOnLine_of_run hr hHon hinj hX hXr hFX hP.1,
    fun e he hs hk hB => ?_⟩
  obtain ⟨_, ⟨B, ⟨hB, -⟩, rfl⟩, hBr⟩ := hB
  obtain ⟨B₀, -, h⟩ := runExtends_iff.mp (hP.2 e he hs hk)
  exact extends_erase_of_local hr (localExtends_of_extends hr hHon hinj h ⟨B, hB, hBr⟩) hX hXr hFX

/-- The confirmation of a node and a fast lock of slot `s`, unexpired then, are store paths above
`x`. -/
abbrev WindowRead (L : Family.Local ep (Model.pubOf r.1)) (x : Node) (s : Nat) : Prop :=
  LocalExtends L x L.node.ac.latestConfirmed ∧ ∃ l ∈ L.node.ac.locks, l.fast = true ∧
    l.slot = s ∧ s ≤ l.expiry ∧ LocalExtends L x l.target

/-- The antecedents of the base at a node. -/
abbrev BaseAnte (r : (epbsSystem ep V).Run) (x : Node) (s : Nat)
    (seats Hn F : Finset (Fin (Fintype.card V))) (T : Set (Beacon (Fintype.card V)))
    (L : Family.Local ep (Model.pubOf r.1)) (P : Prop) : Prop :=
  L.node.fg.tree ⊆ T → (∃ X ∈ L.node.fg.tree, X.root = x.root ∧ L.node.fg.Anc L.node.fg.F X) →
    L.node.ac.restartTime ≤ (((Family.params L).ts ((s : Int) - 1) : Time) : WithBot Time) →
    PoolAboveRun r x s seats Hn F L.node.ac.heads → P

/-- **The base of the optimistic window at a node.** When the store lies in `T` and holds `x`'s
beacon above its finalized tip, the node joined before slot `s - 1` and the slot-`s` pool has the
run-level facts: every lock is on `x`'s line, and on a full batch with `R` the confirmation and a
fast lock of slot `s` are store paths above `x`. -/
def BaseWin (r : (epbsSystem ep V).Run) (x : Node) (s : Nat)
    (seats Hn F : Finset (Fin (Fintype.card V))) (T : Set (Beacon (Fintype.card V)))
    (R : State (Fintype.card V) → Prop) (L : Family.Local ep (Model.pubOf r.1)) : Prop :=
  BaseAnte r x s seats Hn F T L
    (AC.FullBatch (eraseFrame (Goldilocks.Node.frame L.node)) s Hn L.node.ac → R L.node.ac →
      WindowRead L x s)

theorem baseWin_iff {x : Node} {s : Nat} {seats Hn F : Finset (Fin (Fintype.card V))}
    {T : Set (Beacon (Fintype.card V))} {R : State (Fintype.card V) → Prop}
    {L : Family.Local ep (Model.pubOf r.1)} : BaseWin r x s seats Hn F T R L ↔
      BaseAnte r x s seats Hn F T L
        (AC.FullBatch (eraseFrame (Goldilocks.Node.frame L.node)) s Hn L.node.ac → R L.node.ac →
          WindowRead L x s) := Iff.rfl

theorem BaseWin.congr {x : Node} {s : Nat} {seats Hn F : Finset (Fin (Fintype.card V))}
    {T : Set (Beacon (Fintype.card V))} {R : State (Fintype.card V) → Prop}
    {L U : Family.Local ep (Model.pubOf r.1)} (h : BaseWin r x s seats Hn F T R L)
    (hn : U.node = L.node) : BaseWin r x s seats Hn F T R U := by
  intro hT hX hJ hP hB hRL
  unfold WindowRead
  rw [hn] at hT hX hJ hP hB hRL ⊢
  obtain ⟨h3, l, hl, hf, hs, he, hx⟩ := h hT hX hJ hP hB hRL
  exact ⟨LocalExtends.congr (by rw [hn]) h3, l, hl, hf, hs, he, LocalExtends.congr (by rw [hn]) hx⟩

/-- **One AC call of a node carries the base** at a time of slot `s` before the regular
confirmation, from the locks on `x`'s line before the call and, unless the call is a block call,
the base's confirmation clause before the call. -/
theorem base_acCall
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    {x : Node} {s : Nat} {seats Hn F : Finset (Fin (Fintype.card V))}
    {T : Set (Beacon (Fintype.card V))} (hTH : T ⊆ HonestBlocks r)
    (hxs : x.status = .pending ∨ ∀ X ∈ T, X.root = x.root → X.slot < s) (h0 : 0 < s)
    {R : State (Fintype.card V) → Prop}
    (hHs : Hn ⊆ seats) (hFault : 4 * (seats \ Hn).card < seats.card)
    (hFault' : 4 * (seats ∩ F).card < 3 * seats.card) {L : Family.Local ep (Model.pubOf r.1)}
    (hR : ∀ A B : State (Fintype.card V), AC.GrowsPayload (sp := Family.params L) A B →
      R A → R B)
    (hseats : seats.card = (Family.params L).committeeSize)
    (hDom : ∀ st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V)),
      st.Reachable (epbsAC (Family.params L)).genesisPayload → st.tree ⊆ T →
      (∃ X ∈ st.tree, X.root = x.root ∧ st.Anc st.F X) → ∀ A' : State (Fintype.card V), R A' →
        AC.domain (Family.params L) A' (eraseFrame st.toFrame) (eraseFrame st.toFrame).tree x)
    (hn : AC.NodeChain L.node) {τ : Time} (hslot : (Family.params L).slot τ = s)
    (hτ : τ < (Family.params L).ts s + 2 * (Family.params L).Δ)
    (c : (epbsAC (Family.params L)).Call) (hc : c ≠ .restart)
    (hlk : BaseAnte r x s seats Hn F T L
      (AC.LocksLine (eraseFrame (Goldilocks.Node.frame L.node)) x s L.node.ac))
    (hW : (∀ B, c ≠ .block B) → BaseAnte r x s seats Hn F T L
      (AC.FullBatch (eraseFrame (Goldilocks.Node.frame L.node)) s Hn L.node.ac → R L.node.ac →
        WindowRead L x s)) :
    BaseWin r x s seats Hn F T R
      {L with node := (Goldilocks.Node.acCall L.key L.node τ c).1} := by
  intro hT hX hJ hP
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp hn
  have hJL : L.node.ac.restartTime ≤
      (((Family.params L).ts ((s : Int) - 1) : Time) : WithBot Time) :=
    (AC.step_restartTime (sp := Family.params L) L.key L.node.ac (Goldilocks.Node.frame L.node) τ
      c hc).symm.trans_le hJ
  have hsub := (Compat.lockStep_iff.mp (Compat.lockStep_step (sp := Family.params L) (t := τ)
    (AC.erase_anchored hb) rfl L.node.ac L.key c hc)).1
  have hPL : PoolAboveRun r x s seats Hn F L.node.ac.heads := hP.mono fun e he => hsub he
  obtain ⟨X, hX, hXr, hFX⟩ := hX
  have hpool := poolAbove_of_run hr (fun _ h => hTH (hT h)) hinj hX hXr hFX hP
  have hlocks := hlk hT ⟨X, hX, hXr, hFX⟩ hJL hPL
  have hxT : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree, B.root = x.root :=
    ⟨eraseBlock X, ⟨X, ⟨hX, hFX⟩, rfl⟩, hXr⟩
  have hFb := AC.erase_anchored hb x hxT
  have hx : Confirmation.Candidate (eraseFrame (Goldilocks.Node.frame L.node)) s x :=
    ⟨eraseBlock X, ⟨X, ⟨hX, hFX⟩, rfl⟩,
      anc_erase (Φ := L.node.fg.toFrame) (Goldilocks.Anc.restrict .refl hFX), hXr,
      hxs.imp id fun h => h X (hT hX) hXr⟩
  subst hslot
  intro hB hRB
  obtain ⟨hlat, hlock⟩ := AC.step_base (sp := Family.params L) (AC.erase_finite hr)
    (AC.erase_injOn hr) hxT hFb hx h0 hτ seats Hn F hHs hseats hFault hFault' R hR rfl L.key hJL
    hlocks (fun A' _ hRA => hDom L.node.fg hr hT ⟨X, hX, hXr, hFX⟩ A' hRA) c hc
    (fun hc' hB' => by
      obtain ⟨h1, l, hl, hf, hs, he, hxl⟩ := hW hc' hT ⟨X, hX, hXr, hFX⟩ hJL hPL hB'.1 hB'.2
      exact ⟨extends_erase_of_local hr h1 hX hXr hFX,
        AC.lockAbove_iff.mpr ⟨l, hl, hf, hs, he, extends_erase_of_local hr hxl hX hXr hFX⟩⟩)
    hpool ⟨hB, hRB⟩
  obtain ⟨l, hl, hf, hs, he, hxl⟩ := AC.lockAbove_iff.mp hlock
  exact ⟨LocalExtends.of_erase hlat, l, hl, hf, hs, he, LocalExtends.of_erase hxl⟩

/-- **The base of the optimistic window is carried by every engine step**, together with the
comparability of the node's locks with `x`, at times of slot `s` before the regular confirmation.
-/
theorem baseWin_step
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    (x : Node) (s : Nat) (seats Hn F : Finset (Fin (Fintype.card V)))
    (T : Set (Beacon (Fintype.card V))) (hTH : T ⊆ HonestBlocks r)
    (hxs : x.status = .pending ∨ ∀ X ∈ T, X.root = x.root → X.slot < s) (h0 : 0 < s)
    (R : State (Fintype.card V) → Prop)
    (hR : ∀ (L : Family.Local ep (Model.pubOf r.1)) (A B : State (Fintype.card V)),
      AC.GrowsPayload (sp := Family.params L) A B → R A → R B)
    (hHs : Hn ⊆ seats) (hFault : 4 * (seats \ Hn).card < seats.card)
    (hFault' : 4 * (seats ∩ F).card < 3 * seats.card)
    (hseats : ∀ L : Family.Local ep (Model.pubOf r.1), seats.card = (Family.params L).committeeSize)
    (hDom : ∀ (L : Family.Local ep (Model.pubOf r.1))
      (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V))),
      st.Reachable (epbsAC (Family.params L)).genesisPayload → st.tree ⊆ T →
      (∃ X ∈ st.tree, X.root = x.root ∧ st.Anc st.F X) → ∀ A' : State (Fintype.card V), R A' →
        AC.domain (Family.params L) A' (eraseFrame st.toFrame) (eraseFrame st.toFrame).tree x)
    (ok : Wire.Object (Fintype.card V) → Prop) :
    Family.NodeStepOn ok (fun τ => ∀ L : Family.Local ep (Model.pubOf r.1),
      (Family.params L).slot τ = s ∧ τ < (Family.params L).ts s + 2 * (Family.params L).Δ)
      (fun L => LockComparable r x s seats F L ∧ BaseWin r x s seats Hn F T R L) := by
  have H1 := (lockComparable_step hinj x s seats F hseats hFault' ok).mono
    fun τ (h : ∀ L : Family.Local ep (Model.pubOf r.1), (Family.params L).slot τ = s ∧
      τ < (Family.params L).ts s + 2 * (Family.params L).Δ) L => ⟨(h L).1, ne_of_lt (h L).2⟩
  have hlkOf : ∀ L : Family.Local ep (Model.pubOf r.1), AC.NodeChain L.node →
      LockComparable r x s seats F L → BaseAnte r x s seats Hn F T L
        (AC.LocksLine (eraseFrame (Goldilocks.Node.frame L.node)) x s L.node.ac) := by
    intro L hn hc hT hX _ hP
    obtain ⟨X, hX, hXr, hFX⟩ := hX
    have hHon : L.node.fg.tree ⊆ HonestBlocks r := fun _ h => hTH (hT h)
    exact locksLine_of_comparable (AC.nodeChain_iff.mp hn).1 hHon hinj hX hXr hFX
      (lockComparable_iff.mp hc hHon (finalized_comparable_of_anchored hn hHon ⟨X, hX, hXr, hFX⟩)
        hP.1)
  have hcall : ∀ (L : Family.Local ep (Model.pubOf r.1)) (τ : Time)
      (c : (epbsAC (Family.params L)).Call), c ≠ .restart → (∀ B, c ≠ .block B) →
      AC.NodeChain L.node →
      LockComparable r x s seats F L ∧ BaseWin r x s seats Hn F T R L →
      ((Family.params L).slot τ = s ∧ τ < (Family.params L).ts s + 2 * (Family.params L).Δ) →
      LockComparable r x s seats F {L with node := (Goldilocks.Node.acCall L.key L.node τ c).1} ∧
        BaseWin r x s seats Hn F T R
          {L with node := (Goldilocks.Node.acCall L.key L.node τ c).1} :=
    fun L τ c hc hb hn hq hg =>
      ⟨lockComparable_acCall hinj hFault' (hseats L) hn hg.1 (ne_of_lt hg.2) c hc hq.1,
        base_acCall hinj hTH hxs h0 hHs hFault hFault' (hR L) (hseats L) (hDom L) hn hg.1 hg.2 c
          hc (hlkOf L hn hq.1) fun _ => baseWin_iff.mp hq.2⟩
  refine ⟨fun L U hn hs hq hk hnn => ⟨H1.frame L U hn hs hq.1 hk hnn, hq.2.congr hnn⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro L U hn hs hq hk hf ⟨tal, dec, rcp, inp, blk, ha⟩
    refine ⟨H1.keep L U hn hs hq.1 hk hf ⟨tal, dec, rcp, inp, blk, ha⟩, ?_⟩
    intro hT hX hJ hP hB hRU
    rw [hf] at hT hX
    rw [show Goldilocks.Node.frame U.node = Goldilocks.Node.frame L.node from
      congrArg Goldilocks.Store.toFrame hf] at hB
    unfold WindowRead
    rw [ha] at hJ hP hB hRU ⊢
    have hBL : AC.FullBatch (eraseFrame (Goldilocks.Node.frame L.node)) s Hn L.node.ac := by
      rcases blk.2 with h | h
      · exact hB.congr rfl h.symm rfl
      · exact AC.FullBatch.erase.mp (hB.congr rfl h.symm rfl)
    obtain ⟨h3, l, hl, hf', hs', he, hx⟩ := hq.2 hT hX hJ hP hBL
      (hR L _ _ (by exact AC.growsPayload_iff.mpr ⟨fun _ h => h, fun _ h => h⟩) hRU)
    exact ⟨LocalExtends.congr hf h3, l, hl, hf', hs', he, LocalExtends.congr hf hx⟩
  · intro L m hn hs hq hG hc
    exact (hcall L L.time (.message m) nofun nofun hn hq (hG L)).elim fun h1 h2 =>
      ⟨h1.congr rfl, h2.congr rfl⟩
  · intro L B hn hs hq hG hbind
    unfold Goldilocks.Node.onBlock
    split
    · exact hq
    split
    · exact hq
    rename_i fg' hfg
    have hnM := AC.nodeChain_fgBlock hn hfg hbind
    have hcM := lockComparable_fgBlock hinj hn hfg hbind hq.1
    exact ⟨lockComparable_acCall (L := {L with node := {L.node with fg := fg'}}) hinj hFault'
        (hseats _) hnM (hG _).1 (ne_of_lt (hG _).2) (.block B) nofun hcM,
      base_acCall (L := {L with node := {L.node with fg := fg'}}) hinj hTH hxs h0 hHs hFault
        hFault' (hR _) (hseats _) (hDom _) hnM (hG _).1 (hG _).2 (.block B) nofun
        (hlkOf _ hnM hcM) fun h => absurd rfl (h B)⟩
  · intro L a hn hs hq hG
    refine ⟨H1.attestation L a hn hs hq.1 hG, ?_⟩
    obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hn
    have hT := (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).2 a
    have hFe := (Goldilocks.Store.finalized_monotone _ _ L.node.fg).2 a
    have hΦ := (Goldilocks.Store.accept_is_frame_step _ _ _ L.node.fg hr).2 a
    intro hTT hX hJ hP
    change (L.node.fg.onAttestation a).tree ⊆ _ at hTT
    change ∃ X ∈ (L.node.fg.onAttestation a).tree, X.root = x.root ∧
      Goldilocks.Anc (L.node.fg.onAttestation a).tree (L.node.fg.onAttestation a).F X at hX
    rw [hT] at hTT
    rw [hT, hFe] at hX
    have key : ∀ y, LocalExtends L x y →
        LocalExtends {L with node := (Goldilocks.Node.onAttestation L.node a).1} x y :=
      fun y h => by
        rw [localExtends_iff] at h ⊢
        change Extends ⟨(L.node.fg.onAttestation a).tree, (L.node.fg.onAttestation a).F, ∅⟩ x y
        rw [hT, hFe]
        exact h
    intro hB hRB
    change AC.FullBatch (eraseFrame (L.node.fg.onAttestation a).toFrame) s Hn L.node.ac at hB
    rw [hΦ] at hB
    obtain ⟨h3, l, hl', hrest⟩ := hq.2 hTT hX hJ hP hB hRB
    exact ⟨key _ h3, l, hl', hrest.1, hrest.2.1, hrest.2.2.1, key _ hrest.2.2.2⟩
  · intro L t hn hs hq hG
    exact hcall L t .tick nofun nofun hn hq (hG L)

/-- The end-of-time cut is monotone in the time. -/
theorem endCut_mono {t t' : Time} (h : t ≤ t') :
    ((epbsSystem ep V).trace r).endCut t ≤ ((epbsSystem ep V).trace r).endCut t' :=
  Nat.findGreatest_mono_left (P := fun i => ((epbsSystem ep V).trace r).cutTime i ≤ t)
    (fun _ hi => le_trans hi h) _

/-- **Collecting the votes.** When every seat of `Hn` has a vote satisfying `P` in a reader's
full slot view at some time of `[t₀, t₁)`, all of them are in the view at one such time, the
latest arrival, provided the reader does not restart in between and the votes' target blocks it
holds stay above its finalized tip. -/
theorem collect_votes (hv : (epbsSystem ep V).Valid r) (v : V) {s : Nat}
    {Hn : Finset (Fin (Fintype.card V))} {P : HeadVote (Fintype.card V) → Prop} {t₀ t₁ : Time}
    (ht : t₀ < t₁)
    (harr : ∀ k ∈ Hn, ∃ a : HeadVote (Fintype.card V), a.signer = k ∧ P a ∧ ∃ z, t₀ ≤ z ∧ z < t₁ ∧
      a ∈ ((localAt ep r v z).node.ac.headView (Goldilocks.Node.frame (localAt ep r v z).node) s
        ⊤).support)
    (hno : ∀ u, t₀ ≤ u → u < t₁ → ∀ j, ((epbsSystem ep V).trace r).endCut t₀ ≤ j →
      j < ((epbsSystem ep V).trace r).endCut u → ∀ w, r.2.events[j]? ≠ some (.restart v w))
    (hFB : ∀ u, t₀ ≤ u → u < t₁ → ∀ a, P a → ∀ B ∈ (localAt ep r v u).node.fg.tree,
      B.root = a.target.root → (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F B) :
    ∃ u, t₀ ≤ u ∧ u < t₁ ∧ ∀ k ∈ Hn, ∃ a : HeadVote (Fintype.card V), a.signer = k ∧ P a ∧
      a ∈ ((localAt ep r v u).node.ac.headView (Goldilocks.Node.frame (localAt ep r v u).node) s
        ⊤).support := by
  rcases Hn.eq_empty_or_nonempty with rfl | hne
  · exact ⟨t₀, le_rfl, ht, fun k hk => absurd hk (Finset.notMem_empty k)⟩
  classical
  choose a hsig hP z hz₀ hz₁ hmem using harr
  let z' : Fin (Fintype.card V) → Time := fun k => if hk : k ∈ Hn then z k hk else t₀
  have hz' : ∀ k (hk : k ∈ Hn), z' k = z k hk := fun k hk => dite_eq_left hk
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image Hn z' hne
  rw [hz' k₀ hk₀] at hmax
  refine ⟨z k₀ hk₀, hz₀ k₀ hk₀, hz₁ k₀ hk₀, fun k hk => ⟨a k hk, hsig k hk, hP k hk, ?_⟩⟩
  have hle := endCut_mono (r := r) ((hz' k hk).symm.trans_le (hmax k hk))
  exact headSupport_persist_full hv v hle (Nat.findGreatest_le _)
    (fun j h₁ h₂ => hno _ (hz₀ k₀ hk₀) (hz₁ k₀ hk₀) j ((endCut_mono (hz₀ k hk)).trans h₁) h₂)
    (hmem k hk) (hFB _ (hz₀ k₀ hk₀) (hz₁ k₀ hk₀) _ (hP k hk))

end Run

end Consensus.EpbsGoldilocks

end
