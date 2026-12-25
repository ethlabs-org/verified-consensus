module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeEffect
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

public section

/-! # A stored FULL lock target always has a ready payload

At every cut of every run (`run_locks_ready`), and at every state on which an AC call evaluates
`live` (`Sound`), the target of a lock that is FULL is a stored block with a held, stamped envelope,
and so is every FULL ancestor. Hence the payload test of `live` never moves a lock: `live` with the
test (`liveStrict`) and without it (`liveWeak`) are equal (`Sound.live_eq`, `run_live_eq`).

The file uses `AC.live` only through `live_source` and `Sound.live_eq`, which hold for both forms of
the definition, so it compiles against the original and against the weakened `Spec/AC.lean`. -/

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams ETime)

namespace AC

variable {sp : ACParams} {Φ : Frame sp.n} {t : Time} {A U : State sp.n} {ls : List Lock}

/-- The domain test of `live` without the payload. -/
def weakDomain (sp : ACParams) (A : State sp.n) (Φ : Frame sp.n) (x : Node) : Prop :=
  domain sp A Φ Φ.tree x ∨ ∃ B ∈ Φ.viableTree Φ.tree, B.root = x.root ∧
    (x.status = .pending ∨ B ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds B C x.status)

open Classical in
/-- `live` for a domain test `D`. -/
noncomputable def liveBy (sp : ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (D : Node → Prop) : List Lock :=
  A.locks.filterMap fun l => if sp.slot t ≤ l.expiry ∧ (∃ B ∈ Φ.tree, B.root = l.target.root)
    then (Confirmation.deepest Φ fun x => D x ∧ Extends Φ x l.target).map
      (fun x => {l with target := x}) else none

/-- `live` with the payload test. -/
noncomputable abbrev liveStrict (sp : ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time) :=
  liveBy sp A Φ t (domain sp A Φ Φ.tree)

/-- `live` without the payload test. -/
noncomputable abbrev liveWeak (sp : ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time) :=
  liveBy sp A Φ t (weakDomain sp A Φ)

/-- A live lock is a stored one of the frame, moved to an ancestor. True for both forms. -/
theorem live_source {l : Lock} (hl : l ∈ live sp A Φ t) : ∃ l₀ ∈ A.locks,
    (∃ B ∈ Φ.tree, B.root = l₀.target.root) ∧ Extends Φ l.target l₀.target := by
  classical
  unfold live at hl
  obtain ⟨l₀, h₀, he⟩ := List.mem_filterMap.mp hl
  split at he
  · rename_i hc
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp he
    exact ⟨l₀, h₀, hc.2, (Confirmation.deepest_spec hx).1.2⟩
  · contradiction

/-- If `x` is FULL, it is a frame block with a ready payload. -/
def Good (Φ : Frame sp.n) (A : State sp.n) (x : Node) : Prop :=
  x.status = .full → ∃ B ∈ Φ.tree, B.root = x.root ∧ ReadyPayload B A.holds A.sampled id

/-- What an AC call keeps, from the locks `ls` of the state it was called on: a frame child binds
its parent FULL only if the payload is ready; logged blocks are the frame's; held envelopes are
stamped; and every lock is one of `ls` or has a good target. -/
structure Sound (Φ : Frame sp.n) (ls : List Lock) (A : State sp.n) : Prop where
  inj : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, B.root = C.root → B = C
  full : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ChildBinds B C .full → ReadyPayload B A.holds A.sampled id
  logged : ∀ e ∈ A.blocks, ∀ C ∈ Φ.tree, C.root = e.1.root → e.1 = C
  stamped : ∀ P, A.holds P → A.sampled P
  base : ∀ l ∈ ls, (∃ B ∈ Φ.tree, B.root = l.target.root) → Good Φ A l.target
  old : ∀ l ∈ A.locks, l ∈ ls ∨ Good Φ A l.target

theorem Good.mono {x : Node} (h : Good Φ A x) (he : A.envelopes ⊆ U.envelopes)
    (ho : A.observations ⊆ U.observations) : Good Φ U x :=
  fun hx => let ⟨B, hB, hr, hp⟩ := h hx; ⟨B, hB, hr, ready_mono he ho hp⟩

/-- A positive score without wildcards has a resolved vote. -/
theorem score_vote {n : Nat} {V : Declaration n Node} {q : Node → Prop} (h : 0 < V.score q) :
    ∃ v ∈ V.support, q v.target := by
  unfold Declaration.score at h
  obtain ⟨k, hk⟩ := Finset.card_pos.mp h
  simp only [Finset.mem_filter] at hk
  replace hk := hk.2
  split at hk
  · cases hk
  · obtain ⟨v, -, hv, hx⟩ := hk
    exact ⟨v, hv, hx⟩

namespace Sound

/-- A FULL ancestor of a good node is good: a strict one has a frame child that binds it. -/
theorem down (h : Sound Φ ls A) {x y : Node} (hx : Good Φ A x) (hyx : Extends Φ y x) :
    Good Φ A y := by
  intro hy
  rcases hyx.cases_head with rfl | ⟨c, ⟨B, hB, hr, he⟩, -⟩
  · exact hx hy
  · rcases he with ⟨hp, -⟩ | ⟨-, C, hC, -, hb⟩
    · rw [hy] at hp; cases hp
    · exact ⟨B, hB, hr, h.full B hB C hC (hy ▸ hb)⟩

theorem lock (h : Sound Φ ls A) {l : Lock} (hl : l ∈ A.locks)
    (hr : ∃ B ∈ Φ.tree, B.root = l.target.root) : Good Φ A l.target :=
  (h.old l hl).elim (h.base l · hr) id

theorem of_live (h : Sound Φ ls A) {l : Lock} (hl : l ∈ live sp A Φ t) : Good Φ A l.target :=
  let ⟨_, h₀, hr, he⟩ := live_source hl
  h.down (h.lock h₀ hr) he

/-- A FULL anchor is a frame block with a ready payload, for both forms of `live`. -/
theorem anchor (h : Sound Φ ls A) : Good Φ A (anchor sp A Φ t) := by
  classical
  unfold AC.anchor
  cases hd : Confirmation.deepest Φ (fun x => ∃ l ∈ live sp A Φ t, l.target = x) with
  | none => exact nofun
  | some x =>
    obtain ⟨l, hl, rfl⟩ := (Confirmation.deepest_spec hd).1
    exact h.of_live hl

/-- **The payload test of `live` moves no lock.** -/
theorem weak_eq_strict (h : Sound Φ ls A) : liveWeak sp A Φ t = liveStrict sp A Φ t := by
  classical
  unfold liveWeak liveStrict liveBy
  refine List.filterMap_congr fun l hl => ?_
  split
  · rename_i hc
    have hp : (fun x => weakDomain sp A Φ x ∧ Extends Φ x l.target) =
        fun x => domain sp A Φ Φ.tree x ∧ Extends Φ x l.target := by
      funext x
      refine propext (and_congr_left fun hx => ⟨fun hd => hd.elim id ?_, .inl⟩)
      rintro ⟨B, hB, hr, hs⟩
      refine ⟨B, hB, hr, hs.imp_right fun hs => ⟨fun hf => ?_, hs⟩⟩
      obtain ⟨C, hC, hCr, hready⟩ := h.down (h.lock hl hc.2) hx hf
      exact h.inj C hC B hB.1 (hCr.trans hr.symm) ▸ hready
    rw [hp]
  · rfl

/-- `live`, in the original and in the weakened form, is both. -/
theorem live_eq (h : Sound Φ ls A) :
    live sp A Φ t = liveStrict sp A Φ t ∧ live sp A Φ t = liveWeak sp A Φ t := by
  first
    | exact ⟨rfl, h.weak_eq_strict.symm⟩
    | exact ⟨h.weak_eq_strict, rfl⟩

/-- A step that keeps envelopes, stamps and the block log. -/
theorem step (h : Sound Φ ls A) (hl : ∀ l ∈ U.locks, l ∈ A.locks ∨ Good Φ A l.target)
    (he : U.envelopes = A.envelopes := by rfl) (ho : U.observations = A.observations := by rfl)
    (hb : U.blocks = A.blocks := by rfl) : Sound Φ ls U := by
  have good {x : Node} (hx : Good Φ A x) : Good Φ U x :=
    hx.mono (he ▸ List.Subset.refl _) (ho ▸ List.Subset.refl _)
  exact {
    inj := h.inj
    full := fun B hB C hC hc => ready_mono (he ▸ List.Subset.refl _) (ho ▸ List.Subset.refl _)
      (h.full B hB C hC hc)
    logged := hb ▸ h.logged
    stamped := fun P hP => by
      have hA : A.holds P := by unfold State.holds at hP ⊢; rwa [he] at hP
      have hs := h.stamped P hA
      unfold State.sampled at hs ⊢
      rwa [ho]
    base := fun l hm hr => good (h.base l hm hr)
    old := fun l hm => (hl l hm).elim (fun hm => (h.old l hm).imp_right good) fun hg =>
      .inr (good hg) }

/-- **A resolved support vote has a good target**: a FULL one is resolved by a held envelope. -/
theorem vote (h : Sound Φ ls A) {s : Nat} {cut : ETime} {v : HeadVote sp.n}
    (hv : v ∈ (A.headView Φ s cut).support) : Good Φ A v.target := by
  intro hf
  obtain ⟨⟨C, hC, hCr, -⟩, -, hE⟩ := headStamp_lt_iff.mp (mem_read_support.mp hv).2
  obtain ⟨E, u, hE, -, B, w, hB, hBr, hb⟩ := hE hf
  obtain rfl : B = C := h.logged _ hB C hC (hCr.trans hBr.symm)
  exact ⟨B, hC, hCr, E, ⟨u, hE⟩, hb, h.stamped E ⟨u, hE⟩⟩

/-- An optimistic selection extends no further than a resolved vote. -/
theorem optimisticSelect (h : Sound Φ ls A) (hN : 0 < sp.committeeSize) {j : Prop}
    {ve : Node → Prop} {s : Nat} {cut : ETime} {x : Node}
    (hx : Confirmation.optimisticSelect sp Φ t j ve (A.headView Φ s cut) = some x) :
    Good Φ A x := by
  classical
  let S := Confirmation.actual Φ { A.headView Φ s cut with held := (A.headView Φ s cut).support } x
  have hq : 3 * sp.committeeSize ≤ 4 * S.card :=
    Confirmation.actual_quorum_of_optimisticSelect hx (Relation.ReflTransGen.refl)
  have hc : 0 < S.card := by omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hc
  obtain ⟨v, hv, -⟩ := Finset.mem_image.mp hk
  obtain ⟨hv, hxv, -⟩ := Finset.mem_filter.mp hv
  exact h.down (h.vote hv) hxv

theorem optimistic (h : Sound Φ ls A) (hN : 0 < sp.committeeSize) :
    Sound Φ ls (optimistic sp A Φ t) :=
  h.step (fun _ hl => (optimistic_locks hl).imp_right fun hl => hl.elim h.of_live
      fun hl => h.optimisticSelect hN hl.2)
    (optimistic_envelopes ..) (optimistic_observations ..) (by
      classical
      unfold AC.optimistic AC.record
      dsimp only
      split <;> split_ifs <;> rfl)

theorem unlock (h : Sound Φ ls A) (V : Declaration sp.n Node) (batch : Nat) :
    Sound Φ ls (unlock sp A Φ t V batch) := by
  refine h.step (fun l hl => .inr ?_)
  obtain ⟨l₀, hl₀, -, -, -, hk, hd⟩ := unlock_locks hl
  by_cases hs : l₀.slot < batch
  · rcases hd hs with he | ⟨x, hx, -, hxl, -⟩
    · rw [he]; exact nofun
    · rw [hx]; exact h.down (h.of_live hl₀) hxl
  · rw [hk (Nat.le_of_not_lt hs)]; exact h.of_live hl₀

theorem regular (h : Sound Φ ls A) (s : Nat) : Sound Φ ls (regular sp A Φ t s) := by
  classical
  unfold AC.regular
  dsimp only
  split
  · exact h.step fun _ hl => .inl hl
  rename_i x hx
  -- the confirmed node has a positive score, so a resolved vote extends it
  have hgx : Good Φ A x := by
    obtain ⟨-, hq⟩ := (Confirmation.deepest_spec hx).1
    obtain ⟨v, hv, hxv⟩ := score_vote (Nat.pos_of_ne_zero fun h0 => by
      rw [h0] at hq; exact Nat.not_lt_zero _ hq)
    exact h.down (h.vote hv) hxv
  have kept (W : State sp.n) (y : Node) : (record sp W Φ y).envelopes = W.envelopes ∧
      (record sp W Φ y).observations = W.observations ∧ (record sp W Φ y).blocks = W.blocks := by
    unfold AC.record; split <;> exact ⟨rfl, rfl, rfl⟩
  refine h.step (fun l hl => .inr ?_) ?_ ?_ ?_
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl <;>
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at hl
        obtain ⟨y, hy, rfl⟩ := hl
        exact h.down hgx (Confirmation.deepest_spec hy).1.1.2.2.1
    · exact h.of_live hl
  all_goals dsimp only; split <;> simp only [kept]

/-- A received message may add an envelope, with its stamp. -/
theorem receive (h : Sound Φ ls A) (m : Message sp.n) : Sound Φ ls (receive sp A t m) := by
  classical
  cases m with
  | envelope P =>
    simp only [AC.receive]
    split
    · exact h
    have he : A.envelopes ⊆ (P, t) :: A.envelopes := fun _ hx => List.mem_cons_of_mem _ hx
    have ho : A.observations ⊆ if ∃ u, ((⟨P.slot, P.root, P.payload⟩ : SampleObs), u) ∈
        A.observations then A.observations else (⟨P.slot, P.root, P.payload⟩, t) ::
          A.observations := by
      split
      · exact List.Subset.refl _
      · exact fun _ hx => List.mem_cons_of_mem _ hx
    exact {
      inj := h.inj
      full := fun B hB C hC hc => ready_mono he ho (h.full B hB C hC hc)
      logged := h.logged
      stamped := by
        rintro Q ⟨u, hu⟩
        rcases List.mem_cons.mp hu with hu | hu
        · cases hu
          unfold State.sampled
          dsimp only
          split
          · assumption
          · exact ⟨t, List.mem_cons_self⟩
        · exact (h.stamped Q ⟨u, hu⟩).imp fun _ hw => ho hw
      base := fun l hl hr => (h.base l hl hr).mono he ho
      old := fun l hl => (h.old l hl).imp_right fun hg => hg.mono he ho }
  | head | ptc => exact h.step fun _ hl => .inl hl
  | bid | observation =>
    simp only [AC.receive]
    first | exact h | (split <;> first | exact h | exact h.step fun _ hl => .inl hl)

/-- The state that the head walk of a call reads (`unlock`) and returns. -/
theorem walk (h : Sound Φ ls A) (proposer atPtc : Bool) :
    Sound Φ ls (walk sp A Φ t proposer atPtc).1 := by
  exact (h.unlock (t := t) _ _).step (U := (AC.walk sp A Φ t proposer atPtc).1) fun _ hl => .inl hl

theorem tryHead (h : Sound Φ ls A) (hN : 0 < sp.committeeSize) (self : Fin sp.n) :
    Sound Φ ls (tryHead sp A Φ t self).1 := by
  unfold AC.tryHead
  dsimp only
  split
  · exact h
  have hw := h.walk (t := t) false false
  generalize AC.walk sp A Φ t false = w at hw ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only
  split
  · exact h
  split
  · exact hw.step fun _ hl => .inl hl
  · refine Sound.optimistic (Sound.receive ?_ _) hN
    exact hw.step fun _ hl => .inl hl

theorem tick (h : Sound Φ ls A) (hN : 0 < sp.committeeSize) (self : Fin sp.n) :
    Sound Φ ls (tick sp A Φ t self).1 := by
  classical
  unfold AC.tick
  dsimp only
  split
  · exact h
  split
  · exact h.tryHead hN self
  split
  · have hU : Sound Φ ls (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact h
      · exact h.regular _
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    split
    · exact hU.step fun _ hl => .inl hl
    · exact hU
  · exact h

end Sound

private theorem eraseState_idem (A : State sp.n) : eraseState (eraseState A) = eraseState A := by
  unfold eraseState
  simp only [List.map_map]
  rfl

/-- **Every AC call keeps `Sound`.** The block of a block call is the frame's, if it is in it. -/
theorem sound_step {Φ : Frame sp.n} (hN : 0 < sp.committeeSize)
    (h : Sound (eraseFrame Φ) ls (eraseState A)) (self : Fin sp.n) (c : (epbsAC sp).Call)
    (hc : ∀ B, c = .block B → ∀ C ∈ (eraseFrame Φ).tree, C.root = B.root → eraseBlock B = C) :
    Sound (eraseFrame Φ) ls ((epbsAC sp).step self A Φ t c).1 := by
  classical
  cases c with
  | tick => exact h.tick hN self
  | toFG => exact h
  | restart => exact h.step fun _ hl => .inl hl
  | proposal =>
    change Sound _ ls (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1
    unfold AC.proposal
    dsimp only
    split
    · exact h
    · exact h.step fun _ hl => .inl hl
  | message m => exact ((h.receive (t := t) m).optimistic (t := t) hN).tryHead hN self
  | block B =>
    refine Sound.tryHead (Sound.optimistic ?_ hN) hN self
    split
    · exact h
    · exact {h with
        logged := List.forall_mem_cons.mpr ⟨fun C hC hr => hc B rfl C hC hr, h.logged⟩}

end AC

section Node

open Goldilocks Family

variable {ep : EpbsParams} {p : Model.Public} {hn : 0 < p.n}

/-- **The run invariant**: the logged blocks are stored, held envelopes are stamped, and the target
of a FULL lock is a stored block with a ready payload. -/
structure LocksReady (st : NodeSt ep p hn) : Prop where
  full : FullParentsReady st
  logged : ∀ e ∈ st.ac.blocks, ∃ X, st.fg.blocks e.1.root = some X ∧ eraseBlock X = eraseBlock e.1
  stamped : ∀ P, st.ac.holds P → st.ac.sampled P
  locks : ∀ l ∈ st.ac.locks, l.target.status = .full →
    ∃ B, st.fg.blocks l.target.root = some B ∧ ReadyPayload B st.ac.holds st.ac.sampled id

theorem committee_pos : 0 < (clock ep p hn).committeeSize := by
  exact lt_min hn ep.headSeats_pos

namespace LocksReady

variable {st : NodeSt ep p hn}

private theorem sound_of (hf : ∀ {B C : Beacon p.n}, st.fg.blocks B.root = some B →
      st.fg.blocks C.root = some C → ChildBinds B C .full →
        ReadyPayload B st.ac.holds st.ac.sampled id) (hl : ∀ e ∈ st.ac.blocks, ∀ X,
      st.fg.blocks e.1.root = some X → eraseBlock X = eraseBlock e.1)
    (hs : ∀ P, st.ac.holds P → st.ac.sampled P) (hk : ∀ l ∈ st.ac.locks, l.target.status = .full →
      ∃ B, st.fg.blocks l.target.root = some B ∧ ReadyPayload B st.ac.holds st.ac.sampled id) :
    AC.Sound (sp := clock ep p hn) (eraseFrame (Node.frame st)) st.ac.locks (eraseState st.ac) where
  inj := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ hr
    have hB' : st.fg.blocks B.root = some B := hB.1
    have hC' : st.fg.blocks C.root = some C := hC.1
    rw [show B.root = C.root from hr, hC'] at hB'
    rw [Option.some.inj hB']
  full := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ hb
    exact hf (B := B) (C := C) hB.1 hC.1 hb
  logged := by
    rintro _ hm _ ⟨C, hC, rfl⟩ hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    have hr' : C.root = e.1.root := hr
    exact (hl e he C ((congrArg st.fg.blocks hr').symm.trans hC.1)).symm
  stamped := hs
  base := by
    rintro l hl ⟨_, ⟨C, hC, rfl⟩, hr⟩ hst
    obtain ⟨B, hB, hready⟩ := hk l hl hst
    have hC' : st.fg.blocks C.root = some C := hC.1
    rw [show C.root = l.target.root from hr, hB] at hC'
    obtain rfl := Option.some.inj hC'
    exact ⟨_, ⟨B, hC, rfl⟩, hr, hready⟩
  old _ hl := .inl hl

/-- **What an AC call of a node reads and writes is sound.** -/
theorem sound (h : LocksReady st) : AC.Sound (sp := clock ep p hn)
    (eraseFrame (Node.frame st)) st.ac.locks (eraseState st.ac) :=
  sound_of h.full.ready_of_binding (fun e he X hX => by
    obtain ⟨Y, hY, hE⟩ := h.logged e he
    obtain rfl := Option.some.inj (hX.symm.trans hY)
    exact hE) h.stamped h.locks

/-- The same for the frame and state that the node outputs read, without erasure. `live` does not
read the block log, which is dropped here. -/
theorem sound_output (h : LocksReady st) : AC.Sound (sp := clock ep p hn) (Node.frame st)
    st.ac.locks {st.ac with blocks := []} where
  inj B hB C hC hr := by
    have hB' : st.fg.blocks B.root = some B := hB.1
    have hC' : st.fg.blocks C.root = some C := hC.1
    rw [hr, hC'] at hB'
    rw [Option.some.inj hB']
  full B hB C hC hb := h.full.ready_of_binding (B := B) (C := C) hB.1 hC.1 hb
  logged := nofun
  stamped := h.stamped
  base := by
    rintro l hl ⟨C, hC, hr⟩ hst
    obtain ⟨B, hB, hready⟩ := h.locks l hl hst
    have hC' : st.fg.blocks C.root = some C := hC.1
    rw [hr, hB] at hC'
    obtain rfl := Option.some.inj hC'
    exact ⟨B, hC, hr, hready⟩
  old _ hl := .inl hl

private theorem locks_of_sound {ac' : State (clock ep p hn).n}
    (h : AC.Sound (sp := clock ep p hn) (eraseFrame (Node.frame st)) st.ac.locks ac')
    (hk : ∀ l ∈ st.ac.locks, l.target.status = .full → ∃ B, st.fg.blocks l.target.root = some B ∧
      ReadyPayload B ac'.holds ac'.sampled id) :
    ∀ l ∈ ac'.locks, l.target.status = .full → ∃ B, st.fg.blocks l.target.root = some B ∧
      ReadyPayload B ac'.holds ac'.sampled id := by
  intro l hl hs
  rcases h.old l hl with hl | hg
  · exact hk l hl hs
  · obtain ⟨_, ⟨B, hB, rfl⟩, hr, hready⟩ := hg hs
    exact ⟨B, (congrArg st.fg.blocks (show B.root = l.target.root from hr)).symm.trans hB.1, hready⟩

private theorem block_payload {sp : ACParams} (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (B : Beacon sp.n) :
    ((epbsAC sp).step self A Φ t (.block B)).1.envelopes = A.envelopes ∧
      ((epbsAC sp).step self A Φ t (.block B)).1.observations = A.observations := by
  constructor
  · refine (tryHead_envelopes ..).trans ((optimistic_envelopes ..).trans ?_)
    split <;> rfl
  · refine (tryHead_observations ..).trans ((optimistic_observations ..).trans ?_)
    split <;> rfl

private theorem logged_step {k : Fin p.n} {st' : NodeSt ep p hn} (hs : NodeStep k st st')
    (h : LocksReady st) : ∀ e ∈ st'.ac.blocks, ∃ X, st'.fg.blocks e.1.root = some X ∧
      eraseBlock X = eraseBlock e.1 := by
  have erased : ∀ e ∈ (eraseState st.ac).blocks, ∃ X, st.fg.blocks e.1.root = some X ∧
      eraseBlock X = eraseBlock e.1 := by
    intro _ hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    exact h.logged e he
  rcases hs.log fun B hB => (by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hB
      obtain ⟨X, hX, -⟩ := h.logged e he
      rw [hX]; exact Option.some_ne_none X) with ⟨hf, hb | hb⟩ | ⟨B, t, hB, hf, hb⟩
  · rw [hf, hb]; exact h.logged
  · rw [hf, hb]; exact erased
  · rw [hf, hb]
    refine List.forall_mem_cons.mpr ⟨⟨B, by rw [Function.update_self], rfl⟩, fun e he => ?_⟩
    obtain ⟨X, hX, hE⟩ := erased e he
    refine ⟨X, ?_, hE⟩
    rw [Function.update_of_ne]
    · exact hX
    · intro hr; rw [hr, hB.fresh] at hX; cases hX

/-- **Every step of a node keeps the invariant.** -/
theorem inv (k : Fin p.n) : NodeInv (hn := hn) (ep := ep) k LocksReady := by
  intro st st' hs h
  have hf := FullParentsReady.inv k _ _ hs h.full
  have hlog := logged_step hs h
  have hready {Q : Beacon p.n} := hs.ready (Q := Q)
  cases hs with
  | call t c hc =>
    have hS := AC.sound_step (t := t) committee_pos h.sound k c fun B hB => (hc B hB).elim
    exact ⟨hf, hlog, hS.stamped, locks_of_sound (st := st) hS fun l hl hst =>
      (h.locks l hl hst).imp fun _ hB => ⟨hB.1, hready hB.2⟩⟩
  | attestation a =>
    have hb := (Goldilocks.Store.onAttestation_fields st.fg a).1
    exact ⟨hf, hlog, h.stamped, fun l hl hst => (h.locks l hl hst).imp fun _ hB =>
      ⟨(congrFun hb _).trans hB.1, hB.2⟩⟩
  | receipts | input | record => exact ⟨hf, hlog, h.stamped, h.locks⟩
  | block t B hB =>
    unfold Node.onBlock at hf hlog hready ⊢
    split at hf
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact ⟨hf, h.logged, h.stamped, h.locks⟩
    rename_i hc
    simp only [hc, ↓reduceIte] at hlog hready ⊢
    split at hf
    · rename_i hfg
      simp only [hfg]
      exact ⟨hf, h.logged, h.stamped, h.locks⟩
    rename_i fg hfg
    simp only [hfg] at hlog hready ⊢
    obtain ⟨-, hbl⟩ := store_onBlock_blocks hfg
    have old {ρ : Nat} {X} (hX : st.fg.blocks ρ = some X) : fg.blocks ρ = some X := by
      rw [hbl, Function.update_of_ne]
      · exact hX
      · rintro rfl
        exact Option.some_ne_none X (hX.symm.trans hB.fresh)
    let m : NodeSt ep p hn := {st with fg := fg, ac := {st.ac with
      declarations := Function.update st.ac.declarations B.root (declOf B)}}
    obtain ⟨henv, hobs⟩ := block_payload (sp := clock ep p hn) k m.ac (Node.frame m) t B
    have hS : AC.Sound (sp := clock ep p hn) (eraseFrame (Node.frame m)) m.ac.locks
        (eraseState m.ac) := sound_of (fun hB hC hb => ready_mono
          (henv ▸ List.Subset.refl _) (hobs ▸ List.Subset.refl _) (hf.ready_of_binding hB hC hb))
          (fun e he X hX => by
          obtain ⟨Y, hY, hE⟩ := h.logged e he
          obtain rfl := Option.some.inj (hX.symm.trans (old hY))
          exact hE) h.stamped fun l hl hst => (h.locks l hl hst).imp fun _ hB => ⟨old hB.1, hB.2⟩
    have hS' := AC.sound_step (t := t) committee_pos hS k (.block B) (by
      rintro _ ⟨⟩ _ ⟨C, hC, rfl⟩ hr
      have hC' : fg.blocks C.root = some C := hC.1
      rw [show C.root = B.root from hr, hbl, Function.update_self] at hC'
      rw [Option.some.inj hC'])
    exact ⟨hf, hlog, hS'.stamped, locks_of_sound (st := m) hS' fun l hl hst =>
      (h.locks l hl hst).imp fun _ hB => ⟨old hB.1, hready hB.2⟩⟩

theorem init (k : Fin p.n) (own : Role → Bool) :
    LocksReady (hn := hn) (Family.init ep p k own).node where
  full := .init k own
  logged := List.forall_mem_singleton.mpr ⟨_, ite_eq_left rfl, rfl⟩
  stamped _ h := nomatch h.choose_spec
  locks := nofun

end LocksReady

end Node

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **At every cut of every run, the target of a FULL lock is a stored block with a held, stamped
envelope.** -/
theorem run_locks_ready (r : (epbsSystem ep V).Run) (y : V) (i : Nat) :
    LocksReady (hn := Nat.zero_lt_of_lt (r.2.ownKey y).isLt) (Reads.atCut r y i).node :=
  (LocksReady.inv _).stateBefore (fun own => .init _ own) i

/-- **At every cut, a FULL node at or below a lock's target has a ready payload**, if the target's
block is in the frame. -/
theorem run_lock_line_ready (r : (epbsSystem ep V).Run) (y : V) (i : Nat) :
    let L := Reads.atCut r y i
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    ∀ l ∈ L.node.ac.locks, (∃ B ∈ Φ.tree, B.root = l.target.root) →
      ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ l.target →
        ReadyPayload B L.node.ac.holds L.node.ac.sampled id := by
  intro L Φ l hl hr B hB he
  have h := (run_locks_ready r y i).sound
  obtain ⟨C, hC, hCr, hready⟩ := h.down (h.lock hl hr) he rfl
  exact h.inj C hC B hB hCr ▸ hready

/-- **At every cut, `live` with and without the payload test agree**, at any time. -/
theorem run_live_eq (r : (epbsSystem ep V).Run) (y : V) (i : Nat) (t : Time) :
    let L := Reads.atCut r y i
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    AC.liveWeak (Family.params L) A Φ t = AC.liveStrict (Family.params L) A Φ t :=
  (run_locks_ready r y i).sound.weak_eq_strict

/-- The same for the frame and state that the outputs `confirmed` and `finalized` read. -/
theorem run_output_live_eq (r : (epbsSystem ep V).Run) (y : V) (i : Nat) (t : Time) :
    let L := Reads.atCut r y i
    let Φ := Goldilocks.Node.frame L.node
    AC.liveWeak (Family.params L) L.node.ac Φ t = AC.liveStrict (Family.params L) L.node.ac Φ t :=
  (run_locks_ready r y i).sound_output.weak_eq_strict (t := t)

/-- The same at every state inside an event that duties, records of own objects and
clock updates reach. -/
theorem reach_live_eq (r : (epbsSystem ep V).Run) (y : V) (i : Nat)
    {L : Family.Local ep (Model.pubOf r.1)}
    (hr : ∀ Q : Family.Local ep (Model.pubOf r.1) → Prop, (∀ U d, Q U → Q (Family.act U d).1) →
      (∀ U o ds, Q U → Q (Family.recordOwn U o ds)) →
      (∀ U u tx, Q U → Q (((epbsFamily ep) (Model.pubOf r.1)).clock U u tx)) →
      Q (Reads.atCut r y i) → Q L) (t : Time) :
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    AC.liveWeak (Family.params L) A Φ t = AC.liveStrict (Family.params L) A Φ t :=
  ((LocksReady.inv _).reach hr (run_locks_ready r y i)).sound.weak_eq_strict

end Run

end Consensus.EpbsGoldilocks

end
