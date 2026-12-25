module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # Settled AC states

An AC state is *settled* at a frame, time and key when a HEAD attempt there is idle (not joined,
already voted in the slot, or past the deadline), or when it is the output `optimistic R` of an AC
step whose HEAD attempt emitted nothing, up to the tallies and to declarations at roots that name
no held block. Neither is read by the HEAD walk. Every AC message or block call leaves a settled
state; a current-slot payload message on a settled state casts no HEAD when no lock, unlocked
target or walk head reaches the payload's FULL child (`settled_payload_quiet`). -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- A HEAD attempt at `t` is idle: not joined, already voted in the slot, or past the deadline. -/
def HeadIdle (A : State sp.n) (t : Time) : Prop :=
  ¬ joined sp A t ∨ A.voted = sp.slot t ∨ sp.ts (sp.slot t) + sp.Δ < t

theorem headIdle_iff {A : State sp.n} {t : Time} :
    HeadIdle A t ↔ ¬ joined sp A t ∨ A.voted = sp.slot t ∨ sp.ts (sp.slot t) + sp.Δ < t :=
  Iff.rfl

/-- `A` is `B` up to the tallies and to declarations at roots that name no held block of `B`. -/
def WalkAgree (A B : State sp.n) : Prop :=
  ∃ tal dec, A = {B with tallies := tal, declarations := dec} ∧
    ∀ e ∈ B.blocks, dec e.1.root = B.declarations e.1.root

theorem walkAgree_iff {A B : State sp.n} : WalkAgree A B ↔ ∃ tal dec,
    A = {B with tallies := tal, declarations := dec} ∧
      ∀ e ∈ B.blocks, dec e.1.root = B.declarations e.1.root := Iff.rfl

/-- **A settled state.** -/
def Settled (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) : Prop :=
  HeadIdle A t ∨ ∃ R, LockChain Φ R ∧ WalkAgree A (optimistic sp R Φ t) ∧
    (tryHead sp (optimistic sp R Φ t) Φ t self).2 = []

theorem settled_iff {A : State sp.n} {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} :
    Settled A Φ t self ↔ HeadIdle A t ∨ ∃ R, LockChain Φ R ∧ WalkAgree A (optimistic sp R Φ t) ∧
      (tryHead sp (optimistic sp R Φ t) Φ t self).2 = [] := Iff.rfl

theorem walkAgree_refl (A : State sp.n) : WalkAgree A A :=
  ⟨A.tallies, A.declarations, rfl, fun _ _ => rfl⟩

/-- Rewriting the tallies keeps the agreement. -/
theorem WalkAgree.tallies {A B : State sp.n} (h : WalkAgree A B) (tal : List (Tally sp.n)) :
    WalkAgree { A with tallies := tal } B := by
  obtain ⟨_, dec, rfl, hd⟩ := h
  exact ⟨tal, dec, rfl, hd⟩

theorem WalkAgree.trans {A B C : State sp.n} (h : WalkAgree A B) (h' : WalkAgree B C) :
    WalkAgree A C := by
  obtain ⟨tal, dec, rfl, hd⟩ := h
  obtain ⟨_, _, rfl, hd'⟩ := h'
  exact ⟨tal, dec, rfl, fun e he => (hd e he).trans (hd' e he)⟩

/-- A declaration at a root that names no held block is not read. -/
theorem walkAgree_declare {A : State sp.n} {r : Nat} (hr : ∀ e ∈ A.blocks, e.1.root ≠ r)
    (d : Declaration sp.n Node) :
    WalkAgree {A with declarations := Function.update A.declarations r d} A :=
  ⟨A.tallies, _, rfl, fun e he => Function.update_of_ne (hr e he) _ _⟩

variable {Φ : Frame sp.n} {t : Time}

/-- The voter and proposer views read declarations only at held blocks. -/
theorem views_walkAgree {A B : State sp.n} (h : WalkAgree A B) (p : Bool) :
    views sp A Φ t p = views sp B Φ t p := by
  classical
  obtain ⟨tal, dec, rfl, hd⟩ := h
  unfold views
  dsimp only
  split_ifs
  · rfl
  · rfl
  · congr 1
    change List.map (fun C => dec C.root) (List.filter
      (fun C => decide (uniqueProposal sp B Φ (sp.slot t) C)) (List.map Prod.fst B.blocks)) = _
    apply List.map_congr_left
    intro C hC
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hC).1
    exact hd e he

/-- The HEAD walk returns the same head and duty head on agreeing states. -/
theorem walk_walkAgree {A B : State sp.n} (h : WalkAgree A B) (p atPtc : Bool) :
    (walk sp A Φ t p atPtc).2 = (walk sp B Φ t p atPtc).2 := by
  have hv := views_walkAgree (Φ := Φ) (t := t) h p
  obtain ⟨tal, dec, rfl, -⟩ := h
  unfold walk
  rw [hv]
  rfl

/-- **Agreeing states emit alike.** -/
theorem tryHead_nil_walkAgree {A B : State sp.n} (h : WalkAgree A B) (self : Fin sp.n) :
    (tryHead sp A Φ t self).2 = [] ↔ (tryHead sp B Φ t self).2 = [] := by
  have hw := walk_walkAgree (Φ := Φ) (t := t) h false false
  obtain ⟨tal, dec, rfl, -⟩ := h
  rw [tryHead_nil_iff, tryHead_nil_iff, walk_head_beacon, walk_head_beacon]
  have h1 : (walk sp {B with tallies := tal, declarations := dec} Φ t false).2.1 =
      (walk sp B Φ t false).2.1 := congrArg Prod.fst hw
  rw [h1]
  exact Iff.rfl

/-- Receiving a message keeps the agreement. -/
theorem receive_walkAgree {A B : State sp.n} (h : WalkAgree A B) (τ : Time) (m : Message sp.n) :
    WalkAgree (receive sp A τ m) (receive sp B τ m) := by
  classical
  obtain ⟨tal, dec, rfl, hd⟩ := h
  have hb : (receive sp B τ m).blocks = B.blocks ∧
      (receive sp B τ m).declarations = B.declarations := by
    cases m <;> dsimp only [receive] <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩
  refine ⟨tal, dec, ?_, fun e he => hb.2 ▸ hd e (hb.1 ▸ he)⟩
  cases m <;> dsimp only [receive] <;> (try split_ifs) <;>
    first | rfl | (exfalso; contradiction)

/-- An optimistic step keeps the agreement. -/
theorem optimistic_walkAgree {A B : State sp.n} (h : WalkAgree A B) :
    WalkAgree (optimistic sp A Φ t) (optimistic sp B Φ t) := by
  classical
  obtain ⟨tal, dec, rfl, hd⟩ := h
  have hb := (optimistic_fields (Φ := Φ) (t := t) B).2.2.1
  suffices hs : ∃ tal', optimistic sp {B with tallies := tal, declarations := dec} Φ t =
      {optimistic sp B Φ t with tallies := tal', declarations := dec} by
    obtain ⟨tal', he⟩ := hs
    exact ⟨tal', dec, he, fun e he' => by
      have := (optimistic_fields (Φ := Φ) (t := t) B).2.1
      rw [this]; exact hd e (hb ▸ he')⟩
  have e1 : ∀ tl dc, joined sp {B with tallies := tl, declarations := dc} t = joined sp B t :=
    fun _ _ => rfl
  have e2 : ∀ tl dc, veto sp {B with tallies := tl, declarations := dc} Φ t = veto sp B Φ t :=
    fun _ _ => rfl
  have e3 : ∀ tl dc, live sp {B with tallies := tl, declarations := dc} Φ t = live sp B Φ t :=
    fun _ _ => rfl
  have e4 : ∀ tl dc s, fastExpiry sp {B with tallies := tl, declarations := dc} Φ t s =
    fastExpiry sp B Φ t s := fun _ _ _ => rfl
  have e5 : ∀ tl dc, State.headView {B with tallies := tl, declarations := dc} Φ (sp.slot t) ⊤ =
    B.headView Φ (sp.slot t) ⊤ := fun _ _ => rfl
  unfold optimistic record
  simp only [e1, e5]
  split_ifs <;> simp only [e1, e2, e3, e4] <;> split <;> (try split_ifs) <;> exact ⟨_, rfl⟩

/-- An idle attempt stays idle through a receipt and an optimistic step. -/
theorem HeadIdle.receive_optimistic {A : State sp.n} (h : HeadIdle A t) (m : Message sp.n) :
    HeadIdle (optimistic sp (receive sp A t m) Φ t) t := by
  unfold HeadIdle joined at h ⊢
  rwa [optimistic_voted, optimistic_restartTime, receive_voted, receive_restartTime]

/-- An idle attempt emits nothing. -/
theorem HeadIdle.tryHead_nil {A : State sp.n} (h : HeadIdle A t) (self : Fin sp.n) :
    (tryHead sp A Φ t self).2 = [] :=
  (tryHead_nil_iff A Φ t self).mpr (Or.inl h)

/-- **An AC step leaves a settled state.** -/
theorem settled_tryHead_optimistic {X : State sp.n} (hX : LockChain Φ X) (self : Fin sp.n) :
    Settled (tryHead sp (optimistic sp X Φ t) Φ t self).1 Φ t self := by
  rcases tryHead_cases (optimistic sp X Φ t) Φ t self with h | ⟨h, -⟩
  · rw [h]
    exact Or.inr ⟨X, hX, walkAgree_refl _, congrArg Prod.snd h⟩
  · exact Or.inl (Or.inr (Or.inl h))

/-- Settledness reads the agreement class only. -/
theorem Settled.of_walkAgree {A A' : State sp.n} {self : Fin sp.n} (h : Settled A Φ t self)
    (hA : WalkAgree A' A) : Settled A' Φ t self := by
  rcases h with h | ⟨R, hR, ha, hq⟩
  · obtain ⟨_, _, rfl, -⟩ := hA
    exact .inl h
  · exact .inr ⟨R, hR, hA.trans ha, hq⟩

/-- **A current-slot payload message on a settled state casts no HEAD.** The side conditions are
read at the state itself: no lock, unlocked target or walk head reaches `⟨Xr, FULL⟩`, and every
frame block of root `Xr` is at least the slot. -/
theorem settled_payload_quiet (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (hF : Φ.F ∈ Φ.tree) {A : State sp.n} {self : Fin sp.n} (hS : Settled A Φ t self) {Xr : Nat}
    (m : Message sp.n)
    (hm : (∃ E : Envelope sp.n, m = .envelope E ∧ E.root = Xr) ∨
      ∃ o : SampleObs, m = .observation o ∧ o.root = Xr)
    (hX : ∀ C ∈ Φ.tree, C.root = Xr → sp.slot t ≤ C.slot)
    (hz : ∀ l ∈ A.locks, ¬ Extends Φ ⟨Xr, .full⟩ l.target)
    (hzU : ∀ l ∈ (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)).locks,
      ¬ Extends Φ ⟨Xr, .full⟩ l.target)
    (hH : ∀ C ∈ Φ.tree, C.root = Xr → ¬ Extends Φ ⟨C.root, .full⟩ (walk sp A Φ t false).2.1) :
    (tryHead sp (optimistic sp (receive sp A t m) Φ t) Φ t self).2 = [] := by
  rcases hS with hi | ⟨R, hR, ha, hq⟩
  · exact (hi.receive_optimistic m).tryHead_nil self
  have hv := views_walkAgree (Φ := Φ) (t := t) ha false
  have hw := congrArg Prod.fst (walk_walkAgree (Φ := Φ) (t := t) ha false false)
  rw [tryHead_nil_walkAgree (optimistic_walkAgree (receive_walkAgree ha t m))]
  obtain ⟨tal, dec, rfl, -⟩ := ha
  refine payload_message_quiet hTree hRoot hAnch hF hR self m hm hX hz ?_ ?_ hq
  · intro l hl
    apply hzU l
    rw [hv]
    exact hl
  · intro C hC hr
    rw [← hw]
    exact hH C hC hr

/-! ## Pools and emissions of a step -/

open Classical in
/-- The node's own seat for `v` is settled in the pool: `v` is held there, or two ballots of
its slot and signer are, so receiving `v` again changes nothing. -/
def HeadHeld (A : State sp.n) (v : HeadVote sp.n) : Prop :=
  v ∈ (A.heads.map Prod.fst).filter (fun w => w.slot = v.slot ∧ w.signer = v.signer) ∨
    2 ≤ ((A.heads.map Prod.fst).filter (fun w => w.slot = v.slot ∧ w.signer = v.signer)).length

/-- A held seat stays held when the pool grows at the front. -/
theorem HeadHeld.mono {A B : State sp.n} {v : HeadVote sp.n} (h : HeadHeld A v)
    (hp : ∃ l, B.heads = l ++ A.heads) : HeadHeld B v := by
  classical
  obtain ⟨l, hl⟩ := hp
  unfold HeadHeld at h ⊢
  rw [hl, List.map_append, List.filter_append, List.length_append]
  rcases h with h | h
  · exact Or.inl (List.mem_append_right _ h)
  · exact Or.inr (by omega)

/-- Receiving a ballot whose seat is held leaves the state unchanged. -/
theorem receive_of_headHeld {A : State sp.n} {v : HeadVote sp.n} (h : HeadHeld A v) (τ : Time) :
    receive sp A τ (.head v) = A := by
  classical
  unfold receive Pool.receive
  dsimp only
  split_ifs with hc
  · exfalso
    obtain ⟨-, -, -, h1, h2⟩ := hc
    rcases h with h | h
    · exact h1 h
    · omega
  · rfl

/-- Receiving a message grows the HEAD pool at the front and keeps the blocks. -/
theorem receive_heads_blocks (A : State sp.n) (τ : Time) (m : Message sp.n) :
    (∃ l, (receive sp A τ m).heads = l ++ A.heads) ∧ (receive sp A τ m).blocks = A.blocks := by
  classical
  cases m with
  | head v =>
    refine ⟨?_, rfl⟩
    unfold receive Pool.receive
    dsimp only
    split_ifs
    · exact ⟨[(v, τ)], rfl⟩
    · exact ⟨[], rfl⟩
  | _ => dsimp only [receive]; (try split_ifs) <;> exact ⟨⟨[], rfl⟩, rfl⟩

/-- A received ballot holds its seat. -/
private theorem headHeld_receive (A : State sp.n) {b : HeadVote sp.n} (hb : b.slot = sp.slot t) :
    HeadHeld (receive sp A t (.head b)) b := by
  classical
  unfold HeadHeld receive Pool.receive
  dsimp only
  split_ifs with hc
  · simp
  · simp only [true_and, not_and, not_lt] at hc
    refine or_iff_not_imp_left.mpr fun hm => ?_
    by_contra h
    exact h (hc (by omega) (by omega) hm)

/-- **The state and emissions of a HEAD attempt.** The pool grows at the front, the blocks stay, the
guard stays or moves to the slot, and an emitted ballot is an own HEAD whose seat is held, with the
guard at the slot. -/
theorem tryHead_facts (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    let r := tryHead sp A Φ t self
    (∃ l, r.1.heads = l ++ A.heads) ∧ r.1.blocks = A.blocks ∧
      (r.1.voted = A.voted ∨ r.1.voted = sp.slot t) ∧
      ∀ e ∈ r.2, ∃ v : HeadVote sp.n, e.msg = .head v ∧ r.1.voted = sp.slot t ∧ HeadHeld r.1 v := by
  refine tryHead_ind sp (Q := fun r => (∃ l, r.1.heads = l ++ A.heads) ∧ r.1.blocks = A.blocks ∧
      (r.1.voted = A.voted ∨ r.1.voted = sp.slot t) ∧ ∀ e ∈ r.2, ∃ v : HeadVote sp.n,
        e.msg = .head v ∧ r.1.voted = sp.slot t ∧ HeadHeld r.1 v)
    ⟨⟨[], rfl⟩, rfl, .inl rfl, List.forall_mem_nil _⟩
    (fun _ _ _ _ => ⟨⟨[], rfl⟩, rfl, .inr rfl, List.forall_mem_nil _⟩)
    fun _ lk q b _ _ _ _ hb => ?_
  let U : State sp.n := {A with
    locks := lk, voted := sp.slot t, tallies := {q with emittedHead := some b} :: A.tallies}
  have hv : (optimistic sp (receive sp U t (.head b)) Φ t).voted = sp.slot t :=
    (optimistic_voted ..).trans (receive_voted ..)
  have hh := optimistic_heads sp (receive sp U t (.head b)) Φ t
  exact ⟨by rw [hh]; exact (receive_heads_blocks U t (.head b)).1,
    (optimistic_blocks ..).trans (receive_blocks ..), .inr hv,
    List.forall_mem_singleton.mpr ⟨b, rfl, hv, (headHeld_receive U hb).mono ⟨[], hh⟩⟩⟩

/-- **A HEAD attempt that emits nothing** keeps the pool, the blocks and the payload receipts. -/
theorem tryHead_quiet_fields (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    (tryHead sp A Φ t self).2 = [] →
    (tryHead sp A Φ t self).1.heads = A.heads ∧ (tryHead sp A Φ t self).1.blocks = A.blocks ∧
      (tryHead sp A Φ t self).1.envelopes = A.envelopes ∧
      (tryHead sp A Φ t self).1.observations = A.observations :=
  tryHead_ind sp (Q := fun r => r.2 = [] → r.1.heads = A.heads ∧ r.1.blocks = A.blocks ∧
      r.1.envelopes = A.envelopes ∧ r.1.observations = A.observations)
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩)
    fun _ _ _ _ _ _ _ _ _ h => (List.cons_ne_nil _ _ h).elim

/-- **A tick leaves the state unchanged or an idle HEAD attempt.** -/
theorem tick_cases (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    (tick sp A Φ t self).1 = A ∨ HeadIdle (tick sp A Φ t self).1 t := by
  have late (h : t = sp.ts (sp.slot t) + 2 * sp.Δ) (U : State sp.n) : HeadIdle U t := by
    have hΔ : sp.toParams.Δ < 2 * sp.toParams.Δ :=
      (lt_add_of_pos_left _ sp.toParams.hΔ).trans_eq (two_mul _).symm
    exact .inr (.inr ((add_lt_add_right hΔ _).trans_eq h.symm))
  exact tick_ind sp (Q := fun r => r.1 = A ∨ HeadIdle r.1 t) (.inl rfl)
    (fun _ => (tryHead_cases A Φ t self).imp (congrArg Prod.fst) fun h => .inr (.inl h.1))
    (fun h _ _ => .inr (late h _)) fun h _ _ _ _ _ _ _ _ _ _ => .inr (late h _)

end Consensus.EpbsGoldilocks.AC

end
