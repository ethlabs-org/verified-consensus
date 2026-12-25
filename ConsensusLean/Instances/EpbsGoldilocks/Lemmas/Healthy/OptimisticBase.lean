module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.LockComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # The base of the optimistic window

The window invariant of G4(b) holds from the call that first sees a full batch: every honest seat
has a vote of the slot at or above `x` in the full view of the slot, and a fact `R` about the
payload (for a FULL candidate, the payload held) holds. A full batch only appears at a receive that
the same call follows with an optimistic step, so one AC call carries
`full batch ∧ R → confirmation and fast lock at or above x` (`step_base`). -/

public section

namespace Consensus.EpbsGoldilocks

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
    ((epbsAC sp).step self A Ψ t c).1.restartTime = A.restartTime := by
  classical
  have hopt : ∀ B : State sp.n, (optimistic sp B (eraseFrame Ψ) t).restartTime = B.restartTime :=
    fun B => by
      unfold optimistic record
      dsimp only
      split <;> split_ifs <;> rfl
  cases c with
  | tick =>
    change (tick sp (eraseState A) (eraseFrame Ψ) t self).1.restartTime = _
    unfold tick
    dsimp only
    split
    · rfl
    split
    · exact tryHead_restartTime _ ..
    split
    · generalize hU : (if sp.slot t = 0 then eraseState A else
          regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)) = U
      have he : U.restartTime = A.restartTime := by
        rw [← hU]
        split
        · rfl
        · unfold regular record
          dsimp only
          split <;> (try split) <;> (try split_ifs) <;> rfl
      split
      · exact he
      · exact he
    · rfl
  | proposal =>
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.restartTime = _
    unfold AC.proposal
    dsimp only
    split <;> rfl
  | toFG => rfl
  | message m =>
    change (tryHead sp (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Ψ) t)
      (eraseFrame Ψ) t self).1.restartTime = _
    rw [tryHead_restartTime _, hopt]
    cases m <;> dsimp only [receive] <;> (try split_ifs) <;> rfl
  | block B =>
    change (tryHead sp (optimistic sp (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
      (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1.restartTime = _
    rw [tryHead_restartTime _, hopt]
    split <;> rfl
  | restart => exact absurd rfl hc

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

private theorem growsPayload_of_eq {B : State sp.n} (he : A.envelopes = B.envelopes)
    (ho : A.observations = B.observations) : GrowsPayload A B :=
  growsPayload_iff.mpr ⟨fun _ h => he ▸ h, fun _ h => ho ▸ h⟩

private theorem cast_of_support {σ : Nat} {a : HeadVote sp.n}
    (ha : a ∈ (A.headView Φ σ ⊤).support) : ∃ B ∈ Φ.tree, B.root = a.target.root := by
  classical
  have h := (mem_headView_top_support.mp ha).2
  unfold State.headStamp at h
  split at h
  · obtain ⟨B, hB, hr, -⟩ := ‹∃ B ∈ Φ.tree, _›
    exact ⟨B, hB, hr⟩
  · exact absurd h (lt_irrefl _)

private theorem optimistic_fields : (optimistic sp A Φ t).blocks = A.blocks ∧
    (optimistic sp A Φ t).envelopes = A.envelopes ∧
    (optimistic sp A Φ t).observations = A.observations ∧
    (optimistic sp A Φ t).restartTime = A.restartTime := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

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

/-- **The base of the optimistic window at a node.** When the store lies in `T` and holds `x`'s
beacon above its finalized tip, the node joined before slot `s - 1` and the slot-`s` pool has the
run-level facts: every lock is on `x`'s line, and on a full batch with `R` the confirmation and a
fast lock of slot `s` are store paths above `x`. -/
def BaseWin (r : (epbsSystem ep V).Run) (x : Node) (s : Nat)
    (seats Hn F : Finset (Fin (Fintype.card V))) (T : Set (Beacon (Fintype.card V)))
    (R : State (Fintype.card V) → Prop) (L : Family.Local ep (Model.pubOf r.1)) : Prop :=
  L.node.fg.tree ⊆ T → (∃ X ∈ L.node.fg.tree, X.root = x.root ∧ L.node.fg.Anc L.node.fg.F X) →
    L.node.ac.restartTime ≤ (((Family.params L).ts ((s : Int) - 1) : Time) : WithBot Time) →
    PoolAboveRun r x s seats Hn F L.node.ac.heads →
    AC.FullBatch (eraseFrame (Goldilocks.Node.frame L.node)) s Hn L.node.ac → R L.node.ac →
      LocalExtends L x L.node.ac.latestConfirmed ∧ ∃ l ∈ L.node.ac.locks, l.fast = true ∧
        l.slot = s ∧ s ≤ l.expiry ∧ LocalExtends L x l.target

/-- The antecedents of the base at a node. -/
abbrev BaseAnte (r : (epbsSystem ep V).Run) (x : Node) (s : Nat)
    (seats Hn F : Finset (Fin (Fintype.card V))) (T : Set (Beacon (Fintype.card V)))
    (L : Family.Local ep (Model.pubOf r.1)) (P : Prop) : Prop :=
  L.node.fg.tree ⊆ T → (∃ X ∈ L.node.fg.tree, X.root = x.root ∧ L.node.fg.Anc L.node.fg.F X) →
    L.node.ac.restartTime ≤ (((Family.params L).ts ((s : Int) - 1) : Time) : WithBot Time) →
    PoolAboveRun r x s seats Hn F L.node.ac.heads → P

theorem baseWin_iff {x : Node} {s : Nat} {seats Hn F : Finset (Fin (Fintype.card V))}
    {T : Set (Beacon (Fintype.card V))} {R : State (Fintype.card V) → Prop}
    {L : Family.Local ep (Model.pubOf r.1)} : BaseWin r x s seats Hn F T R L ↔
      BaseAnte r x s seats Hn F T L
        (AC.FullBatch (eraseFrame (Goldilocks.Node.frame L.node)) s Hn L.node.ac → R L.node.ac →
          LocalExtends L x L.node.ac.latestConfirmed ∧ ∃ l ∈ L.node.ac.locks, l.fast = true ∧
            l.slot = s ∧ s ≤ l.expiry ∧ LocalExtends L x l.target) := Iff.rfl

theorem BaseWin.congr {x : Node} {s : Nat} {seats Hn F : Finset (Fin (Fintype.card V))}
    {T : Set (Beacon (Fintype.card V))} {R : State (Fintype.card V) → Prop}
    {L U : Family.Local ep (Model.pubOf r.1)} (h : BaseWin r x s seats Hn F T R L)
    (hn : U.node = L.node) : BaseWin r x s seats Hn F T R U := by
  intro hT hX hJ hP
  rw [hn] at hT hX hJ hP
  intro hB hRL
  rw [hn] at hB hRL
  obtain ⟨h3, l, hl, hrest⟩ := h hT hX hJ hP hB hRL
  refine ⟨by rw [hn]; exact LocalExtends.congr (by rw [hn]) h3, l, by rw [hn]; exact hl,
    hrest.1, hrest.2.1, hrest.2.2.1, LocalExtends.congr (by rw [hn]) hrest.2.2.2⟩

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
