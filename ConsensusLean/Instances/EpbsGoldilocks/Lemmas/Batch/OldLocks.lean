module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # Locks of older slots across one AC call

Obligation O1 of G4(b), slots below `s`. Inside the window `[ts(s+1), ts(s+1) + 2Δ)` an AC call
writes no lock of a slot below `s`: every such lock after the call is a lock of the same slot
before it, moved to a refined ancestor (`live`, `unlock`). A HEAD attempt of slot `s + 1`
unlocks against its views `V` and records them in the voter tally it appends; every older lock
after the call is then below an admissible unlock destination against that tally's views
(`UnlockOk`), which a half-committee batch supporting `b` puts on `b`'s line
(`unlockOk_comparable`). The voting guard rises only by such an attempt. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

open Classical in
/-- `x` is an admissible unlock destination against the declaration `V` in `Φ`: the fallback
`⟨F, PENDING⟩`, or fewer than half of the committee equivocate or support off `x`'s line. -/
def UnlockOk (Φ : Frame sp.n) (V : Declaration sp.n Node) (x : Node) : Prop :=
  x = ⟨Φ.F.root, .pending⟩ ∨ 2 * (V.participants.filter fun i =>
    1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = i).card ∨
      ∃ v ∈ V.support, v.signer = i ∧ ¬Extends Φ x v.target ∧ ¬Extends Φ v.target x).card <
    sp.committeeSize

open Classical in
theorem unlockOk_iff {Φ : Frame sp.n} {V : Declaration sp.n Node} {x : Node} :
    UnlockOk Φ V x ↔ x = ⟨Φ.F.root, .pending⟩ ∨ 2 * (V.participants.filter fun i =>
      1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = i).card ∨
        ∃ v ∈ V.support, v.signer = i ∧ ¬Extends Φ x v.target ∧ ¬Extends Φ v.target x).card <
      sp.committeeSize := Iff.rfl

/-- **An admissible unlock destination against a supported candidate is on its line.** -/
theorem unlockOk_comparable {Φ : Frame sp.n}
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {V : Declaration sp.n Node} {b : Node}
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ b) (H : Finset (Fin sp.n))
    (hH : sp.committeeSize ≤ 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ v ∈ V.support, v ∈ V.held ∧ v.signer = k ∧ Extends Φ b v.target)
    {x : Node} (hx : UnlockOk Φ V x) : Extends Φ b x ∨ Extends Φ x b :=
  (unlockOk_iff.mp hx).elim (fun h => Or.inr (h ▸ hFb))
    (comparable_of_few_opposed hRoot H hH hVotes)

/-- **Older locks across a step** from `A` to `A'` in `Φ`: tallies are prepended; every lock of
slot below `lo` after is a lock of that slot before, moved down; a prepended voter tally records
`Φ`, and when it reads slot `lo` or later, every such lock is below an admissible unlock destination
against its views; and when the voting guard passes a value `k`, a prepended voter tally reads a
slot at least `k - 1`. -/
def OldStep (lo : Nat) (Φ : Frame sp.n) (A A' : State sp.n) : Prop :=
  ∃ qs, A'.tallies = qs ++ A.tallies ∧
    (∀ l' ∈ A'.locks, l'.slot < lo →
      ∃ l ∈ A.locks, l.slot = l'.slot ∧ Extends Φ l'.target l.target) ∧
    (∀ q ∈ qs, q.kind = .voter → q.frame = Φ ∧ (lo ≤ q.slot → ∀ l' ∈ A'.locks, l'.slot < lo →
      ∃ x, Extends Φ l'.target x ∧ UnlockOk Φ q.heads x)) ∧
    ∀ k : Int, A.voted < k → k ≤ A'.voted → ∃ q ∈ qs, q.kind = .voter ∧ k ≤ (q.slot : Int) + 1

theorem oldStep_iff {lo : Nat} {Φ : Frame sp.n} {A A' : State sp.n} : OldStep lo Φ A A' ↔
    ∃ qs, A'.tallies = qs ++ A.tallies ∧
      (∀ l' ∈ A'.locks, l'.slot < lo →
        ∃ l ∈ A.locks, l.slot = l'.slot ∧ Extends Φ l'.target l.target) ∧
      (∀ q ∈ qs, q.kind = .voter → q.frame = Φ ∧ (lo ≤ q.slot → ∀ l' ∈ A'.locks, l'.slot < lo →
        ∃ x, Extends Φ l'.target x ∧ UnlockOk Φ q.heads x)) ∧
      ∀ k : Int, A.voted < k → k ≤ A'.voted → ∃ q ∈ qs, q.kind = .voter ∧
        k ≤ (q.slot : Int) + 1 := Iff.rfl

variable {lo : Nat} {Φ : Frame sp.n} {t : Time}

private theorem OldStep.refl (A : State sp.n) : OldStep lo Φ A A :=
  ⟨[], rfl, fun l h _ => ⟨l, h, rfl, .refl⟩, List.forall_mem_nil _,
    fun _ h₁ h₂ => absurd (h₁.trans_le h₂) (lt_irrefl _)⟩

private theorem OldStep.trans {A B C : State sp.n} (h₁ : OldStep lo Φ A B)
    (h₂ : OldStep lo Φ B C) : OldStep lo Φ A C := by
  obtain ⟨qs₁, ht₁, hm₁, hu₁, hr₁⟩ := h₁
  obtain ⟨qs₂, ht₂, hm₂, hu₂, hr₂⟩ := h₂
  refine ⟨qs₂ ++ qs₁, by rw [ht₂, ht₁, List.append_assoc], fun l' hl hs => ?_, fun q hq hk => ?_,
    fun k hA hC => ?_⟩
  · obtain ⟨l, hlB, hsl, hx⟩ := hm₂ l' hl hs
    obtain ⟨l₀, hl₀, hs₀, hx₀⟩ := hm₁ l hlB (hsl ▸ hs)
    exact ⟨l₀, hl₀, hs₀.trans hsl, hx.trans hx₀⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact hu₂ q hq hk
    refine ⟨(hu₁ q hq hk).1, fun hqs l' hl hs => ?_⟩
    obtain ⟨l, hlB, hsl, hx⟩ := hm₂ l' hl hs
    obtain ⟨x, hx', hok⟩ := (hu₁ q hq hk).2 hqs l hlB (hsl ▸ hs)
    exact ⟨x, hx.trans hx', hok⟩
  · by_cases hB : k ≤ B.voted
    · obtain ⟨q, hq, h⟩ := hr₁ k hA hB
      exact ⟨q, List.mem_append_right _ hq, h⟩
    · obtain ⟨q, hq, h⟩ := hr₂ k (lt_of_not_ge hB) hC
      exact ⟨q, List.mem_append_left _ hq, h⟩

/-- A write of an AC call before the support cutoff of a slot at least `lo` is an older-lock
step. -/
private theorem oldStep_write (hanch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) →
      Extends Φ ⟨Φ.F.root, .pending⟩ y) {A A' : State sp.n} (h : CallWrite sp Φ t A A')
    (hlo : lo ≤ sp.slot t) (ht : t < sp.ts (sp.slot t) + 2 * sp.Δ) : OldStep lo Φ A A' := by
  cases h with
  | ptc _ _ _ _ _ h => exact absurd h ht.ne
  | other qs hqs hr hl hv =>
    refine ⟨qs, hqs, fun l h hs => ?_, fun q hq hk => ((hr q hq).2 hk).elim,
      fun k h₁ h₂ => absurd (h₁.trans_le (hv ▸ h₂)) (lt_irrefl _)⟩
    rcases hl l h with h | h | ⟨h, -⟩ | ⟨-, h⟩
    · exact ⟨l, h, rfl, .refl⟩
    · obtain ⟨l₀, h₀, -, -, hsl, -, -, -, hx⟩ := mem_live h
      exact ⟨l₀, h₀, hsl.symm, hx⟩
    · omega
    · exact absurd h ht.ne
  | walk q hq hk hs hf hV hl hv =>
    refine ⟨[q], hq, fun l h _ => ?_, fun q' hq' _ => ?_, fun k _ hk2 =>
      ⟨q, List.mem_singleton_self _, hk, by omega⟩⟩
    · obtain ⟨l₀, h₀, hsl, -, -, hkeep, hmove⟩ := unlock_locks (hl ▸ h)
      obtain ⟨l₁, h₁, -, -, hsl₁, -, -, -, hx₁⟩ := mem_live h₀
      refine ⟨l₁, h₁, hsl₁.symm.trans hsl.symm, ?_⟩
      by_cases hb : sp.slot t - 1 ≤ l₀.slot
      · rw [hkeep hb]; exact hx₁
      · rcases hmove (Nat.lt_of_not_le hb) with h | ⟨x, rfl, -, hx, -⟩
        · rw [h]; exact (hanch _ (live_root h₀)).trans hx₁
        · exact hx.trans hx₁
    · obtain rfl := List.mem_singleton.mp hq'
      refine ⟨hf, fun hqs l h hls => ⟨l.target, .refl, ?_⟩⟩
      obtain ⟨l₀, -, hsl, -, -, -, hmove⟩ := unlock_locks (hl ▸ h)
      rw [hV]
      rcases hmove (by omega) with h | ⟨x, hxe, -, -, hc⟩
      · exact Or.inl h
      · rw [hxe]; exact Or.inr hc

/-- **Every AC call but a restart at a time of slot at least `lo`, before its support cutoff,** is
an older-lock step in the erased frame. -/
theorem oldStep_step {Ψ : Frame sp.n} (hanch : ∀ y : Node,
      (∃ B ∈ (eraseFrame Ψ).tree, B.root = y.root) →
      Extends (eraseFrame Ψ) ⟨(eraseFrame Ψ).F.root, .pending⟩ y) (A : State sp.n)
    (self : Fin sp.n) (c : (epbsAC sp).Call) (hc : c ≠ .restart) (hlo : lo ≤ sp.slot t)
    (ht : t < sp.ts (sp.slot t) + 2 * sp.Δ) :
    OldStep lo (eraseFrame Ψ) A ((epbsAC sp).step self A Ψ t c).1 := by
  have hpath := callWrite_step (t := t) A Ψ self c hc
  generalize ((epbsAC sp).step self A Ψ t c).1 = A' at hpath ⊢
  induction hpath with
  | refl => exact .refl _
  | tail _ h ih => exact ih.trans (oldStep_write hanch h hlo ht)

/-- **The voter walk's anchor is on a supported candidate's line.** At a walk whose views hold a
half-committee batch supporting `b`, and whose state's locks of the read slot and later are on
`b`'s line, the recorded anchor (the anchor after the unlock) is on `b`'s line. -/
theorem walk_anchor_comparable (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (A : State sp.n) {b : Node} (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ b) (H : Finset (Fin sp.n))
    (hH : sp.committeeSize ≤ 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ v ∈ (views sp A Φ t false).support, v ∈ (views sp A Φ t false).held ∧
      v.signer = k ∧ Extends Φ b v.target)
    (hRecent : ∀ l ∈ A.locks, sp.slot t - 1 ≤ l.slot →
      (∃ B ∈ Φ.tree, B.root = l.target.root) → Extends Φ b l.target ∨ Extends Φ l.target b) :
    ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      Extends Φ b a ∨ Extends Φ a b := by
  intro a d hd
  obtain rfl : anchor sp (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)) Φ t = a :=
    congrArg Prod.fst (Option.some.inj hd)
  refine anchor_comparable hFb fun l hl => ?_
  obtain ⟨l₀, h₀, -, -, -, -, -, -, hx₀⟩ := mem_live hl
  refine comparable_of_extends hRoot ?_ hx₀
  by_cases hb : l₀.slot < sp.slot t - 1
  · exact unlock_comparable hRoot hFb H hH hVotes h₀ hb
  obtain ⟨l₁, h₁, hs₁, -, -, hkeep, -⟩ := unlock_locks h₀
  rw [hkeep (by omega)]
  obtain ⟨l₂, h₂, -, hr₂, hs₂, -, -, -, hx₂⟩ := mem_live h₁
  exact comparable_of_extends hRoot (hRecent l₂ h₂ (by omega) hr₂) hx₂

end Consensus.EpbsGoldilocks.AC

end
