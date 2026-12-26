module
public import ConsensusLeanTest.Layers.Chain.Output
public import ConsensusLeanTest.Layers.Check.TodayCallsStep
public import ConsensusLeanTest.Layers.Check.TodayRecovery
public import ConsensusLeanTest.Layers.Combined.TodayCallsRecovery
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Preorder.Finite

public section

/-! # What a node reads between two calls, once the chain is renewed

Not part of the design and not measured.

The claims of a chain are about what nodes do when they vote and when they count. A user can ask a
node at any other time too, also in the middle of a step. The votes of slot `s` give the head then,
from 2 delays after its start until its count (`Chain.slotAt`). Here is what holds of the state of
a node in this time (`Reads`). The slots before `s` must be good. Of slot `s` it is only asked that
its votes arrived, so all this holds also in the last slot of a run. -/

namespace Consensus.Layers.Today

open Chain Finality Framed

section Between
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c g H : Nat}
  {committee : Nat → Set V} {x : TodayCalls.Text V B} {r : Run V B} {K : V → Nat → Known B}
  {honest : Set V}

/-- All votes of slot `i` extend every earlier firm block above height `H`. `Setting.fol` gives
this. -/
@[expose] def FirmFollowed (k H : Nat) (committee : Nat → Set V) (f : Record V B) (r : Run V B)
    (i : Nat) : Prop :=
  ∀ j < i, ∀ X, H < f.height X → Firm k committee r j X → ∀ y ∈ r.voters i, X ≤ r.vote i y

namespace Setting
variable (S : Setting k c g H committee x.rank r x.record x.justified K honest) {K' : Known B}
  {i t : Nat} {w : V} {C : B} (hK : TodayCalls.Sane x K') (hsub : K'.chains ⊆ r.has w t)
  (hF : FirmFollowed k H committee x.record r i) (ht : t ≤ 4 * (i + 1) + 2)
include S hK hsub hF ht

/-- As `root_cases`, for a node that knows some of the blocks that a node of the chain has. -/
theorem root_in : (∀ y ∈ r.voters i, K'.root ≤ r.vote i y) ∨
    ∀ C, H < x.record.height C → K'.root ≤ C := by
  rcases hK.root with h0 | ⟨b, hb, e, he⟩
  · exact .inl (h0 ▸ fun _ _ => bot_le)
  obtain ⟨-, h4, -, h5, -⟩ := S.runs.finality.finalize b e _ he
  have h6 := (S.final_on he h4).2
  rcases Nat.lt_or_ge H e with h | h
  · exact .inl (S.passed_all hF ht (hsub hb) h h6 h5)
  · exact .inr fun C hC => (S.final_on he (by omega)).1

/-- As `fits_all`, for such a node. -/
theorem fits_in (hk : C ∈ K'.chains) (hC : H < x.record.height C)
    (h1 : ∀ X, (∀ y ∈ r.voters i, X ≤ r.vote i y) → OneChain C X) :
    (K'.limits x.record).Fits C := by
  have h := S.runs.tied
  have hf := S.runs.finality
  have hroot : OneChain C K'.root :=
    (S.root_in hK hsub hF ht).elim (h1 _) fun h => .inr (h C hC)
  suffices h : K'.root ≤ C → ∃ W ∈ (K'.limits x.record).stop, C ≤ W from
    hroot.symm.imp (fun hr => ⟨hr, h hr⟩) id
  intro hr
  obtain ⟨d, hd, hmax⟩ := Set.exists_max_image _ x.record.height hK.finite ⟨_, hk⟩
  -- a passed block as high as `C` is above it
  have up : ∀ {b T}, b ∈ K'.chains → x.record.height C ≤ x.record.height T →
      Record.Passed (twoThirds V B) (x.record.leaving b) (x.record.height T, T) → ¬ T ≤ C →
        C ≤ T := fun hb hh hq hn =>
    (h1 _ (S.passed_all hF ht (hsub hb) (by omega) rfl hq)).resolve_right hn
  -- such a block is a place to stop, or the justified one is
  have stop : ∀ T ∈ K'.chains, C ≤ T → x.record.height d ≤ x.record.height T + 1 →
      ∃ W ∈ (K'.limits x.record).stop, C ≤ W := by
    intro T hT hCT hh
    have all : ∀ c' ∈ K'.chains, x.record.height c' ≤ x.record.height T + 1 :=
      fun c' hc' => (hmax c' hc').trans hh
    by_cases hJ : ∀ J, K'.justified = some (x.record.height T, J) → J ≤ T
    · exact ⟨T, ⟨hT, hr.trans hCT, .inr ⟨all, hJ⟩⟩, hCT⟩
    · push Not at hJ
      obtain ⟨J, hJ, hn⟩ := hJ
      obtain ⟨b, hb, hbJ⟩ := hK.pair _ hJ
      obtain ⟨hJb, hhJ, hq⟩ := h.justifies b _ J hbJ
      have := h.grows _ _ hCT
      have hCJ := up hb (by omega) (hhJ ▸ hq) fun h3 => hn (h3.trans hCT)
      refine ⟨J, ⟨hK.below b hb J hJb, hr.trans hCJ,
        .inr ⟨fun c' hc' => hhJ ▸ all c' hc', fun J' hJ' => ?_⟩⟩, hCJ⟩
      rw [hhJ, hJ] at hJ'
      exact (Prod.mk.inj (Option.some.inj hJ')).2.ge
  by_cases hh : x.record.height d ≤ x.record.height C + 1
  · exact stop C hk le_rfl hh
  · -- the block with which the highest chain left the height before
    obtain ⟨T, hT, hhT, hq⟩ := hf.leave d (x.record.height d - 1) (by omega) (by omega)
    have hCT := up hd (by omega) (hhT.symm ▸ hq) fun h3 => by have := h.grows _ _ h3; omega
    exact stop T (hK.below d hd T hT) hCT (by omega)

end Setting

/-- **What holds in slot `s`** after the renewal in slot `a`, for whatever a node knows between
the votes of the slot and its count. -/
theorem between {a s : Nat}
    (hr : Runs k c committee x.rank r x.record x.justified K honest)
    (hmem : ∀ s, r.voters s ∪ r.others s ⊆ committee s)
    (hfew : 3 * {v | x.record.Offends v}.ncard < Nat.card V) :
    let P := goldilocks k c committee x.rank (fun v t => (K v t).limits x.record) r.domain
    Renewed x.record P r g H a → a < s → (∀ i, a ≤ i → i < s → r.Good P.toCount i) →
      r.OnTime P.toCount s →
      (∀ v t K', TodayCalls.Sane x K' → K'.chains ⊆ r.has v t → t ≤ 4 * (s + 1) + 2 →
        ∀ y ∈ r.voters s, K'.root ≤ r.vote s y) ∧
      (∀ v ∈ r.up s 2, ∀ t K', TodayCalls.Sane x K' → r.has v (4 * s + 2) ⊆ K'.chains →
        K'.chains ⊆ r.has v t → t ≤ 4 * (s + 1) + 2 → ∀ C ∈ K'.chains,
          (∀ X, (∀ y ∈ r.voters s, X ≤ r.vote s y) → OneChain C X) →
            (K'.limits x.record).Fits C) ∧
      ∀ v, (∀ i, g ≤ i → i < s → v ∈ r.up i 5) → ∀ X ∈ P.holds r v s,
        ∀ y ∈ r.voters s, X ≤ r.vote s y := by
  intro P hren has hgood hon
  have S : Setting k c g H committee x.rank r x.record x.justified K honest :=
    ⟨hr, hmem, hfew, hren.stayed, hren.old⟩
  have hc : r.Counted P := S.counted
  -- the block of the renewal
  obtain ⟨v₀, T, hT₀, hT⟩ := hren.raised
  obtain ⟨j₀, hj, -, fT⟩ := S.written (.inl hT₀)
  have hgj := S.age hT fT.found
  have gs : ∀ i, g ≤ i → i < s → r.Good P.toCount i := fun i h1 h2 =>
    (Nat.le_total i a).elim (hren.good i h1) fun h => hgood i h h2
  have hF : ∀ i, g ≤ i → i ≤ s → FirmFollowed k H committee x.record r i := fun i _ h2 =>
    S.fol i fun i' h3 h4 => gs i' h3 (by omega)
  have hs := hF s (by omega) le_rfl
  have aT := hs j₀ (by omega) T hT fT
  have roots : ∀ v t K', TodayCalls.Sane x K' → K'.chains ⊆ r.has v t → t ≤ 4 * (s + 1) + 2 →
      ∀ y ∈ r.voters s, K'.root ≤ r.vote s y := fun v t K' h1 h2 h3 =>
    (S.root_in h1 h2 hs h3).elim id fun h y hy => (h T hT).trans (aT y hy)
  obtain ⟨y₀, hy₀⟩ := hc.someone s hon
  have low : ∀ {C}, OneChain C T → ¬ H < x.record.height C → C ≤ T := fun h hh =>
    h.resolve_right fun h => by have := S.runs.tied.grows _ _ h; omega
  refine ⟨roots, fun v hv t K' h1 h2 h3 h4 C hC hX => ?_, fun v hup X hX => ?_⟩
  · by_cases hh : H < x.record.height C
    · exact S.fits_in h1 h3 hs h4 hC hh hX
    have hr2 : (K v (4 * s + 2)).root ≤ r.vote s y₀ :=
      (S.root_cases (w := v) (t := 4 * s + 2) hs (by omega)).elim (fun h => h y₀ hy₀)
        fun h => (h.2 T hT).trans (aT y₀ hy₀)
    have hT' := S.fits_in h1 h3 hs h4 (h1.below _ (h2 (hon.blocks y₀ hy₀ v hv hr2)) T (aT y₀ hy₀))
      hT fun X hX => S.tree _ _ _ (aT y₀ hy₀) (hX y₀ hy₀)
    have hCT := low (hX T aT) hh
    exact hT'.elim (fun ⟨_, W, hW, h5⟩ => (hX _ (roots v t K' h1 h3 h4)).symm.imp
      (fun h => ⟨h, W, hW, hCT.trans h5⟩) id) fun h => .inr (hCT.trans h)
  · obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    have hF' := fun i h1 (h2 : i ≤ m) => hF i h1 (by omega)
    have gs' := fun i h1 (h2 : i ≤ m) => gs i h1 (by omega)
    have aw := fun i h1 (h2 : i ≤ m) => hup i h1 (by omega)
    have moved := S.lock_one (v := v) (t := m) (by omega) hT fT gs' hF' aw
    have held := S.held_one (aw m (by omega) le_rfl) (fun w hw => (S.firm_maj (by omega) hT fT
      (gs' m (by omega) le_rfl) (hF' m (by omega) le_rfl) w hw).1) moved
    obtain ⟨j, h3, -, h5⟩ := S.written (.inl hX)
    obtain ⟨L, hL, rfl⟩ := hX
    by_cases hh : H < x.record.height L.block
    · exact hs j h3 _ hh h5
    · exact fun y hy => (low (held L hL).symm hh).trans (aT y hy)

end Between

end Consensus.Layers.Today

namespace Consensus.Layers.TodayCalls

open Chain Finality Framed Node

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat}
  {committee : Nat → Set V} {x : Text V B} {r : Run (goldilocks k c committee x)}

/-- `holds_lock`, with the slot of the lock of the chain: it is the last slot whose votes the node
may read, or the one before. -/
theorem holds_lock_near (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) {u : V} {t : Nat} {L : Lock B}
    (hL : L ∈ (goldilocks k c committee x).keeper.holds (r.state u t).locks (t / 4)) :
    ∃ s, s ≤ slotAt t ∧ slotAt t ≤ s + 1 ∧
      ∃ X ∈ (Pp k c committee x r).holds r.paper u s, L.block ≤ X := by
  unfold slotAt
  obtain ⟨i, hi, hl⟩ : ∃ i, (i, L) ∈ (lk r u t).locks ∧ t / 4 ≤ L.last := hL
  -- a lock of the node after the count of slot `s - 1` that binds a vote in slot `s + 1`
  have found : ∀ s, s ≤ (t - 2) / 4 → (t - 2) / 4 ≤ s + 1 →
      ∀ L', (i, L') ∈ (lk r u (4 * s + 2)).locks → s < L'.last → L.block ≤ L'.block →
        ∃ s, s ≤ (t - 2) / 4 ∧ (t - 2) / 4 ≤ s + 1 ∧
          ∃ X ∈ (Pp k c committee x r).holds r.paper u s, L.block ≤ X := by
    intro s h0 h1 L' h2 h3 h4
    have K := kept h u s
    refine ⟨s, h0, h1, L'.block, ⟨L', ?_, rfl⟩, h4⟩
    change L' ∈ (Lk k c committee r).held u (did r u) s
    rw [← K.held]
    exact ⟨i, K.old _ h2, h2, h3⟩
  have empty : ∀ t ≤ 2, ∀ y, y ∉ (lk r u t).locks := fun t ht y hy => by
    rw [lk_first u t ht] at hy
    exact hy
  rcases Nat.lt_or_ge (t % 4) 2 with hd | hd
  · rcases Nat.eq_zero_or_pos (t / 4) with h0 | h0
    · exact absurd hi (empty t (by omega) _)
    · obtain ⟨s, hs⟩ : ∃ s, t / 4 = s + 1 := ⟨t / 4 - 1, by omega⟩
      obtain ⟨L', h1, h2, h3⟩ := downs u s (t % 4 + 2) (by omega) (i, L)
        (by rwa [show 4 * s + 2 + (t % 4 + 2) = t by omega])
      exact found s (by omega) (by omega) L' h1 (by have h3 : L.last = L'.last := h3; omega) h2
  · obtain ⟨L', h1, h2, h3⟩ := downs u (t / 4) (t % 4 - 2) (by omega) (i, L)
      (by rwa [show 4 * (t / 4) + 2 + (t % 4 - 2) = t by omega])
    have h3 : L.last = L'.last := h3
    rcases hl.lt_or_eq with hl | hl
    · exact found (t / 4) (by omega) (by omega) L' h1 (by omega) h2
    -- the last vote that it binds is the one of this slot
    rcases Nat.eq_zero_or_pos (t / 4) with h0 | h0
    · exact absurd h1 (empty _ (by omega) _)
    obtain ⟨s, hs⟩ : ∃ s, t / 4 = s + 1 := ⟨t / 4 - 1, by omega⟩
    rw [hs, show 4 * (s + 1) + 2 = 4 * s + 6 by omega] at h1
    rcases down_count h hk hc u s _ h1 with h4 | ⟨L₁, h4, h5, h6⟩
    · have h4 : s + 2 ≤ L'.last := h4
      omega
    · obtain ⟨L₂, h7, h8, h9⟩ := downs u s 3 le_rfl (i, L₁) h4
      have h6 : L'.last = L₁.last := h6
      have h9 : L₁.last = L₂.last := h9
      exact found s (by omega) (by omega) L₂ h7 (by omega) (h2.trans (h5.trans h8))

/-- **What a node reads in slot `s`**, after the calls so far of a step `t + 1`, from 2 delays
after the slot began until it counts the slot. -/
structure Reads (r : Run (goldilocks k c committee x)) (g s : Nat) : Prop where
  /-- All voters of the slot voted for the root. -/
  root : ∀ v t i, t ≤ 4 * s + 5 → r.outcome.AllVoteFor s (r.within v t i).known.root
  someone : (r.voters s).Nonempty
  one : ∀ C D, r.outcome.AllVoteFor s C → r.outcome.AllVoteFor s D → OneChain C D
  /-- What all voted for, the node has. -/
  has : ∀ C, r.outcome.AllVoteFor s C → ∀ v ∈ r.upTo s 2, ∀ t i, 4 * s + 2 ≤ t →
    C ∈ (r.within v t i).known.chains
  /-- Finality rules out no block that the node has and that fits what everybody voted for. -/
  fits : ∀ v ∈ r.upTo s 2, ∀ t i, 4 * s + 2 ≤ t → t ≤ 4 * s + 5 →
    ∀ C ∈ (r.within v t i).known.chains, (∀ X, r.outcome.AllVoteFor s X → OneChain C X) →
      (r.within v t i).limits.Fits C
  /-- All voters voted for every lock that is not expired. -/
  locks : ∀ v ∈ r.upTo (s - 1) 6, (∀ i, g ≤ i → i < s → v ∈ r.upTo i 5) → ∀ t i,
    slotAt t = s → ∀ L ∈ (goldilocks k c committee x).keeper.holds (r.within v t i).locks (t / 4),
      r.outcome.AllVoteFor s L.block
  /-- What all voted for has a majority. -/
  majority : ∀ C, r.outcome.AllVoteFor s C → ∀ v ∈ r.upTo s 2,
    (∀ τ, 4 * s + 2 < τ → .restart ∉ r.calls v τ) → ∀ t i, 4 * s + 2 ≤ t → t ≤ 4 * s + 5 →
      let m := r.within v t i
      Majority (fun _ A => A.ncard) s
        {y | (∃ a, (y, a) ∈ m.votes s ∧ a ≤ 4 * s + 2) ∧ y.2 ∈ (r.state v (4 * s + 2)).known.chains
          ∧ m.known.root ≤ y.2} {y | ∃ a, (y, a) ∈ m.votes s} C

/-- **A settled slot is counted well**: every node confirms what all voted for, and its result. -/
structure CountsWell (r : Run (goldilocks k c committee x)) (g s : Nat) : Prop where
  all : ∀ C, r.outcome.AllVoteFor s C → ∀ v ∈ r.outcome.awake s, r.outcome.confirms v s C
  result : ∀ v ∈ r.outcome.awake s, (∀ i, g ≤ i → i < s → v ∈ r.upTo i 5) → ∀ R,
    (r.state v (4 * s + 6)).result = some R → r.outcome.confirms v s R

theorem recovers_reads {g H a : Nat} (hk : 2 ≤ k) (hc : 2 ≤ c) (hx : x.Valid) (hf : r.Follows)
    (hq : 3 * r.honestᶜ.ncard < 2 * Nat.card V) (hmem : ∀ s, r.voters s ∪ r.others s ⊆ committee s)
    (hfew : 3 * {v | x.record.Offends v}.ncard < Nat.card V) (hren : r.Renewed g H a)
    (safe : r.outcome.Safe 1 a) :
    (∀ s, r.outcome.Settled 1 a s → CountsWell r g s) ∧
      ∀ s > a, (∀ i, a ≤ i → i < s → r.outcome.good i) → r.outcome.onTime s → Reads r g s := by
  obtain ⟨runs, ref, sub⟩ := nodesRun V B k c committee x r hk hc hx hf hq
  -- the run is renewed on paper, maybe earlier
  obtain ⟨a', ha', hga, ren⟩ : ∃ a' ≤ a, g ≤ a' ∧
      Today.Renewed x.record (Pp k c committee x r) r.paper g H a' := by
    have stayed : ∀ s, (∀ i, g ≤ i → i < s → r.outcome.good i) → ∀ v ∈ r.paper.up s 4,
        ∀ i, g ≤ i → i < s → v ∈ r.paper.up i 5 := fun s hs v hv i h1 h2 =>
      (hren.stayed s hs v (hv.resolve_right fun h => absurd h.1 (by decide)) i h1 h2).imp_right
        fun h => ⟨rfl, h⟩
    have old : ∀ v, ∀ b ∈ r.paper.has v (4 * g + 2), x.record.height b ≤ H := by
      intro v b hb
      refine hren.old v b ?_
      change b ∈ (r.at v (4 * g + 2)).known.chains at hb
      rwa [at_id (by omega)] at hb
    have S : Today.Setting k c g H committee x.rank r.paper x.record x.justified r.knows r.honest :=
      ⟨runs, hmem, hfew, stayed, old⟩
    obtain ⟨v, t, ht, i, L, ⟨j, hj, hl⟩, hH⟩ := hren.raised
    obtain ⟨L₀, h4, h5, h6⟩ := low_within (r := r) v t i (j, L) hj
    obtain ⟨s, h7, -, X, hX, h9⟩ := holds_lock_near hf hk hc (u := v) (t := t) (L := L₀)
      ⟨j, h4, h6 ▸ hl⟩
    have hXH : H < x.record.height X := hH.trans_le (hx.grows _ _ (h5.trans h9))
    obtain ⟨j₀, h10, -, hT⟩ := S.written (.inl hX)
    have hg := S.age hXH hT.found
    unfold slotAt at h7
    exact ⟨s, by omega, by omega, fun i h1 h2 => hren.good i h1 (by omega), stayed, old, v, X, hX,
      hXH⟩
  obtain ⟨-, -, after⟩ := Today.recovers_after committee x.rank r.paper x.record x.justified r.knows
    r.honest g H a' runs hmem hfew ren
  have good : ∀ {n}, (∀ i, a ≤ i → i < n → r.outcome.good i) → ∀ i, a' ≤ i → i < n →
      r.outcome.good i := fun hn i h1 h2 =>
    (Nat.le_total i a).elim (hren.good i (by omega)) fun h => hn i h h2
  have settled : ∀ {s}, r.outcome.Settled 1 a s → (r.paper.outcome (Pp k c committee x r)).Settled
      1 a' s := fun {s} hs => ref.settled ⟨fun i h1 h2 =>
    good (n := s + 1) (fun i h3 h4 => hs.1 i h3 (by omega)) i h1 (by omega),
      by have := hs.2.1; omega, .inr (by have := hs.2.1; omega)⟩
  have counted : ∀ s, r.outcome.Settled 1 a s → CountsWell r g s := by
    intro s hs
    have A := after s (settled hs)
    have all : ∀ C, r.outcome.AllVoteFor s C → ∀ v ∈ r.outcome.awake s, r.outcome.confirms v s C :=
      fun C hC v hv => (ref.confirms ..).2 (A.confirms C (ref.all.2 hC) v ((awake_eq s).ge hv))
    refine ⟨all, fun v hv hup R hR => (ref.confirms ..).2 ?_⟩
    have hres : r.paper.result v s = some R := (result_eq hf hv).1.trans hR
    refine ⟨⟨R, .inl hres, le_rfl⟩, fun X hX => .inr ?_⟩
    have hX := (A.locks v fun i h1 h2 => .inl (hup i h1 h2)).1 X (.inr (.inr hX))
    obtain ⟨⟨R', hR', hle⟩, -⟩ := A.confirms X hX v ((awake_eq s).ge hv)
    rcases hR' with hR' | ⟨h0, -⟩
    · exact hle.trans_eq (Option.some.inj (hR'.symm.trans hres))
    · exact absurd (h0.symm.trans hres) nofun
  refine ⟨counted, fun s hs hgood hon => ?_⟩
  obtain ⟨b1, b2, b3⟩ := Today.between runs hmem hfew ren (show a' < s by omega) (good hgood) hon
  -- the state within a step, and that at the count
  have chains : ∀ v t i, t ≤ 4 * s + 5 →
      Grows (r.within v t i).known (r.at v (4 * s + 6)).known := by
    intro v t i ht
    rw [at_id (by omega)]
    have h1 := (later_within (r := r) v t (Nat.le_add_right i (len r v t))).1
    rw [within_len (Nat.le_add_left _ i)] at h1
    exact (h1.trans le_rfl ((succ_view (r := r) v t).later t)).grows.trans
      (later_state (r := r) v (by omega : t + 1 ≤ 4 * s + 6)).1.grows
  have before : ∀ v t i, 4 * s + 2 ≤ t →
      Later (4 * s + 2) (r.state v (4 * s + 2)) (r.within v t i) := fun v t i ht =>
    (later_state (r := r) v ht).1.trans ht (later_within (r := r) v t (Nat.zero_le i)).1
  have root : ∀ v t i, t ≤ 4 * s + 5 → r.outcome.AllVoteFor s (r.within v t i).known.root :=
    fun v t i ht => b1 v (4 * s + 6) _ ((fine (r := r) v t).2 i).sane (chains v t i ht).1 (by omega)
  have cn : r.paper.Counted (Pp k c committee x r) :=
    countingWorks V B _ r.paper (Paper.numbersCount V) runs.chain
  obtain ⟨y₀, hy₀⟩ := cn.someone s hon
  refine ⟨root, ⟨y₀, hy₀⟩, fun C D hC hD => hx.rules.tree _ _ _ (hC y₀ hy₀) (hD y₀ hy₀),
      fun C hC v hv t i h1 => ?_,
      fun v hv t i h1 h2 C hC hX => ?_, fun v hv hup t i ht L hL => ?_,
      fun C hC v hv hno t i h1 h2 => ?_⟩
  · refine ((fine (r := r) v t).2 i).sane.below _ ((before v t i h1).grows.1 ?_) C (hC y₀ hy₀)
    have hr := root v (4 * s + 2) 0 (by omega) y₀ hy₀
    rw [within_zero] at hr
    have h := hon.blocks y₀ hy₀ v (.inl hv) (show (r.at v (4 * s + 2)).known.root ≤ _ by
      rwa [at_id (by omega)])
    change r.vote s y₀ ∈ (r.at v (4 * s + 2)).known.chains at h
    rwa [at_id (by omega)] at h
  · refine b2 v (.inl hv) (4 * s + 6) _ ((fine (r := r) v t).2 i).sane ?_ (chains v t i h2).1
      (by omega) C hC hX
    change (r.at v (4 * s + 2)).known.chains ⊆ _
    rw [at_id (by omega)]
    exact (before v t i h1).grows.1
  · obtain ⟨j, hj, hl⟩ := hL
    obtain ⟨L₀, h4, h5, h6⟩ := low_within (r := r) v t i (j, L) hj
    obtain ⟨s', h7, h8, X, hX, h9⟩ := holds_lock_near hf hk hc (u := v) (t := t) (L := L₀)
      ⟨j, h4, h6 ▸ hl⟩
    rw [ht] at h7 h8
    suffices h : r.outcome.AllVoteFor s X from fun y hy => (h5.trans h9).trans (h y hy)
    rcases h7.lt_or_eq with h7 | rfl
    · obtain rfl : s = s' + 1 := by omega
      have hset : r.outcome.Settled 1 a s' :=
        ⟨fun i h1 h2 => hgood i h1 (by omega), by omega, .inr (by omega)⟩
      have hX := ((after s' (settled hset)).locks v
        fun i h1 h2 => .inl (hup i h1 (by omega))).1 X (.inl hX)
      exact (safe s' v X hset ((counted s' hset).all X (ref.all.1 hX) v hv)).1 s' le_rfl hset
    · exact b3 v (fun i h1 h2 => .inl (hup i h1 h2)) X hX
  · intro m
    have stays : Stays r v (4 * s + 2) t := fun τ h3 _ => hno τ h3
    have hears : Hears (4 * s + 2) (r.state v (4 * s + 2)) m :=
      ((later_state (r := r) v h1).2 stays).trans h1 ((later_within (r := r) v t (Nat.zero_le i)).2
        fun l _ _ => no_restart (hno _ (by omega)))
    have h6 : Hears t m (r.state v (4 * s + 6)) := by
      have h1 := (later_within (r := r) v t (Nat.le_add_right i (len r v t))).2
        fun l _ _ => no_restart (hno _ (by omega))
      rw [within_len (Nat.le_add_left _ i)] at h1
      exact (h1.trans le_rfl ((succ_view (r := r) v t).hears t)).trans (Nat.le_succ t)
        ((later_state (r := r) v (by omega : t + 1 ≤ 4 * s + 6)).2 fun τ h3 _ => hno τ (by omega))
    refine cn.all s C hon hC v (.inl hv) (4 * s + 6) (by omega) (b1 v (4 * s + 6) _
      (at_fine (r := r) v (4 * s + 6)).sane subset_rfl (by omega)) v 6 _ _ ?_ (backed_of ?_)
    · rintro y ⟨h3, h4, h5⟩
      change y ∈ r.paper.seen v s 2 at h3
      change y.2 ∈ (r.at v (4 * s + 2)).known.chains at h4
      rw [seen_eq v (by omega), at_id (by omega)] at h3
      rw [at_id (by omega)] at h4
      obtain ⟨b, hb⟩ := h3
      exact ⟨⟨b, hears.keeps s hb, ((fine (r := r) v (4 * s + 2)).1.votes s _ hb).1⟩, h4,
        (chains v t i h2).2.trans h5⟩
    · rintro y ⟨b, hb⟩
      rw [seen_eq v le_rfl, at_id (by omega)]
      exact ⟨b, h6.keeps s hb⟩

end Consensus.Layers.TodayCalls

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.TodayCalls.recovers_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.TodayCalls.recovers_reads
end
