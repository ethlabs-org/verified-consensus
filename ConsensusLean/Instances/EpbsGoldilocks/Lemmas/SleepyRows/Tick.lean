module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Regular
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

/-! # The regular update tick

At `t = t_{s'} + 2Δ` a joined node's tick runs the regular update of slot `s' − 1` (and maybe
its PTC duty, which writes no record). Later in the same event no handler writes the record:
optimism and early HEADs are over for the slot. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- The tally the regular update of slot `s` writes. -/
noncomputable def regularTally (Φ : Frame sp.n) (A : State sp.n) (t : Time) (s : Nat) :
    Tally sp.n :=
  ⟨.regular, Φ, t, s, regularView A Φ s, none, none, none⟩

theorem regularTally_kind (s : Nat) : (regularTally Φ A t s).kind = .regular := by rfl
theorem regularTally_slot (s : Nat) : (regularTally Φ A t s).slot = s := by rfl
theorem regularTally_frame (s : Nat) : (regularTally Φ A t s).frame = Φ := by rfl
theorem regularTally_heads (s : Nat) : (regularTally Φ A t s).heads = regularView A Φ s := by rfl

theorem regular_tallies (s : Nat) :
    (regular sp A Φ t s).tallies = regularTally Φ A t s :: A.tallies := by
  classical
  unfold regular regularTally
  rw [regularView_eq]
  dsimp only
  split
  · rfl
  · dsimp only
    split <;> (try unfold record) <;> (try split) <;> rfl

theorem walk_tallies (proposer atPtc : Bool) :
    ∃ q, (walk sp A Φ t proposer atPtc).1.tallies = q :: A.tallies := by
  classical
  unfold walk
  exact ⟨_, rfl⟩

theorem receive_latest (m : Message sp.n) :
    (receive sp A t m).latestConfirmed = A.latestConfirmed := by
  cases m <;> simp only [receive] <;> (try split) <;> rfl

/-- **The update tick.** -/
theorem tick_update (self : Fin sp.n) (hj : joined sp A t) (hΔ : 0 < sp.Δ)
    (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ) (hs : 0 < sp.slot t) :
    (∃ pre, (tick sp A Φ t self).1.tallies =
        pre ++ regularTally Φ A t (sp.slot t - 1) :: A.tallies) ∧
      (tick sp A Φ t self).1.latestConfirmed =
        (regular sp A Φ t (sp.slot t - 1)).latestConfirmed := by
  classical
  have hne : t ≠ sp.ts (sp.slot t) + sp.Δ := by
    intro h; have := ht.symm.trans h; linarith
  have hreg := regular_tallies (sp := sp) (A := A) (Φ := Φ) (t := t) (sp.slot t - 1)
  unfold tick
  simp only [hj, not_true_eq_false, ↓reduceIte, hne, ← ht, Nat.pos_iff_ne_zero.mp hs]
  split
  · rename_i hp
    obtain ⟨q, hq⟩ := walk_tallies (sp := sp) (A := regular sp A Φ t (sp.slot t - 1))
      (Φ := Φ) (t := t) false true
    refine ⟨⟨[q], ?_⟩, ?_⟩
    · change (receive sp {regular sp A Φ t (sp.slot t - 1) with tallies :=
        (walk sp (regular sp A Φ t (sp.slot t - 1)) Φ t false true).1.tallies} t _).tallies = _
      rw [receive_tallies _ _ _]
      change (walk sp _ Φ t false true).1.tallies = _
      rw [hq, hreg]
      rfl
    · change (receive sp {regular sp A Φ t (sp.slot t - 1) with tallies :=
        (walk sp (regular sp A Φ t (sp.slot t - 1)) Φ t false true).1.tallies} t _).latestConfirmed
          = _
      rw [receive_latest]
  · exact ⟨⟨[], hreg⟩, rfl⟩

/-- Optimism is over after the support cutoff. -/
theorem optimistic_late (h : sp.ts (sp.slot t) + 2 * sp.Δ ≤ t) : optimistic sp A Φ t = A := by
  classical
  have hn : ¬ t < sp.ts (sp.slot t) + 2 * sp.Δ := not_lt.mpr h
  unfold optimistic Confirmation.optimisticSelect
  simp only [hn, and_false, ↓reduceIte]

/-- An early HEAD is over after the support cutoff. -/
theorem tryHead_late (self : Fin sp.n) (hΔ : 0 < sp.Δ) (h : sp.ts (sp.slot t) + 2 * sp.Δ ≤ t) :
    tryHead sp A Φ t self = (A, []) := by
  classical
  have hd : sp.ts (sp.slot t) + sp.Δ < t := by linarith
  unfold tryHead
  simp only [hd, or_true, ↓reduceIte]

end Consensus.EpbsGoldilocks.AC

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- The local time is after the support cutoff of its slot. -/
def LateAt (L : Local ep p) : Prop :=
  (params L).ts ((params L).slot L.time) + 2 * (params L).Δ ≤ L.time

/-- The record and the clock. -/
def stamp (L : Local ep p) : Node × Time := (L.node.ac.latestConfirmed, L.time)

theorem lateAt_iff (L : Local ep p) : LateAt L ↔
    (params L).ts ((params L).slot L.time) + 2 * (params L).Δ ≤ L.time := Iff.rfl

theorem stamp_def (L : Local ep p) : stamp L = (L.node.ac.latestConfirmed, L.time) := by rfl

theorem stamp_eq_iff {L U : Local ep p} :
    stamp U = stamp L ↔ U.node.ac.latestConfirmed = L.node.ac.latestConfirmed ∧ U.time = L.time :=
  Prod.ext_iff

theorem LateAt.of_stamp {L U : Local ep p} (h : LateAt L) (hs : stamp U = stamp L) : LateAt U := by
  have ht : U.time = L.time := (stamp_eq_iff.mp hs).2
  unfold LateAt at h ⊢
  rw [ht]
  exact h

private theorem delta_pos (L : Local ep p) : 0 < (params L).Δ := p.ΔAC_pos

private theorem latest_message (L : Local ep p) (hL : LateAt L) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.latestConfirmed =
      L.node.ac.latestConfirmed := by
  change (AC.tryHead _
    (AC.optimistic _ (AC.receive _ (eraseState L.node.ac) _ m) _ _) _ _ _).1.latestConfirmed = _
  rw (config := {transparency := .default}) [AC.tryHead_late _ (delta_pos L) hL,
    AC.optimistic_late hL, AC.receive_latest]
  rfl

private theorem latest_block (L : Local ep p) (hL : LateAt L) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.latestConfirmed =
      L.node.ac.latestConfirmed := by
  classical
  unfold Goldilocks.Node.onBlock
  split <;> try rfl
  split <;> try rfl
  change (AC.tryHead _
    (AC.optimistic _ (if _ then eraseState L.node.ac else _) _ _) _ _ _).1.latestConfirmed = _
  rw (config := {transparency := .default}) [AC.tryHead_late _ (delta_pos L) hL,
    AC.optimistic_late hL]
  split <;> rfl

/-- After the support cutoff, no step of handling an object writes the record. -/
private theorem stamp_inv {c : Node × Time} :
    LocalInv (ep := ep) (p := p) AnyObj fun L => LateAt L ∧ stamp L = c where
  pending _ _ _ := trivial
  step {L U} s h := by
    have hs : stamp U = stamp L := by
      cases s with
      | message origin m => exact Prod.ext (latest_message L h.1 m) rfl
      | block o ds B d => exact Prod.ext (latest_block (declared L d) h.1 B) rfl
      | _ => rfl
    exact ⟨h.1.of_stamp hs, hs.trans h.2⟩

theorem stamp_recordOwn (L : Local ep p) (hL : LateAt L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : stamp (recordOwn L o ds) = stamp L :=
  (stamp_inv.recordOwn ⟨hL, rfl⟩ trivial).2

/-- **No duty but the tick writes the record after the support cutoff.** -/
theorem stamp_act (L : Local ep p) (hL : LateAt L) (d : Duty) (hd : ∀ t, d ≠ .tick t)
    (hr : ∀ t, d = .receive t → t = L.time) : stamp (act L d).1 = stamp L := by
  classical
  cases d with
  | tick t => exact absurd rfl (hd t)
  | receive t =>
    obtain rfl := hr t rfl
    exact (stamp_inv.receive (L := {L with inbox := []}) ⟨hL, rfl⟩ fun _ _ _ _ => trivial).2
  | retry => exact (stamp_inv.retry _ ⟨hL, rfl⟩).2
  | release => exact (stamp_inv.release ⟨hL, rfl⟩).2
  | offer s => simp only [act]; split <;> rfl
  | propose s =>
    have hp : (Goldilocks.Node.acProposal L.node L.time).1.ac.latestConfirmed =
        L.node.ac.latestConfirmed := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.latestConfirmed = _
      simp only [AC.proposal]
      split <;> rfl
    simp only [act]
    split <;> exact Prod.ext hp rfl
  | attest =>
    simp only [act]
    split
    · rfl
    · cases (Goldilocks.Node.acToFG L.node L.time).2.2 with
      | none => rfl
      | some B =>
        dsimp only
        cases (Goldilocks.Node.acToFG L.node L.time).1.fg.attest
            (Goldilocks.Node.acToFG L.node L.time).1.record L.key B <;> rfl

end Consensus.EpbsGoldilocks.Family

end
