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
node at any other time too, also in the middle of a step (`Reader`). The votes of slot `s` give the
head then, from 2 delays after its start until its count (`Chain.slotAt`).

* What all voted for in slot `s` has a majority for whoever asks, whatever happened before
  (`Reader.majority`).
* It is shown if nothing that the node knows is against it (`Fits`). `fits_from` says what this
  takes of the chain.
* Once the chain is renewed, it fits (`recovers_reads`). The slots before `s` must be good. Of slot
  `s` it is only asked that its votes arrived, so all this holds also in the last slot of a run.

`TodayCallsStart` has the same for a run that was good from its start, and `TodayCallsOutage` for
one with an outage. -/

namespace Consensus.Layers.Today

open Chain Finality Framed

section Fits
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {x : TodayCalls.Text V B}
  {K' : Known B} {C : B}

omit [Finite V] in
/-- **Finality rules out no block of a node** that is on one chain with its root, and with every
block that is as high and with which one of the node's chains has left its height. -/
theorem fits_of (h : x.Valid) (hK : TodayCalls.Sane x K') (hk : C ∈ K'.chains)
    (hroot : OneChain C K'.root)
    (hup : ∀ b ∈ K'.chains, ∀ T, x.record.height C ≤ x.record.height T →
      Record.Passed (twoThirds V B) (x.record.leaving b) (x.record.height T, T) → OneChain C T) :
    (K'.limits x.record).Fits C := by
  suffices h : K'.root ≤ C → ∃ W ∈ (K'.limits x.record).stop, C ≤ W from
    hroot.symm.imp (fun hr => ⟨hr, h hr⟩) id
  intro hr
  obtain ⟨d, hd, hmax⟩ := Set.exists_max_image _ x.record.height hK.finite ⟨_, hk⟩
  -- a passed block as high as `C` is above it
  have up : ∀ {b T}, b ∈ K'.chains → x.record.height C ≤ x.record.height T →
      Record.Passed (twoThirds V B) (x.record.leaving b) (x.record.height T, T) → ¬ T ≤ C →
        C ≤ T := fun hb hh hq hn => (hup _ hb _ hh hq).resolve_right hn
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
    obtain ⟨T, hT, hhT, hq⟩ := h.rules.leave d (x.record.height d - 1) (by omega) (by omega)
    have hCT := up hd (by omega) (hhT.symm ▸ hq) fun h3 => by have := h.grows _ _ h3; omega
    exact stop T (hK.below d hd T hT) hCT (by omega)

end Fits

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
theorem fits_in (h : x.Valid) (hk : C ∈ K'.chains) (hC : H < x.record.height C)
    (h1 : ∀ X, (∀ y ∈ r.voters i, X ≤ r.vote i y) → OneChain C X) :
    (K'.limits x.record).Fits C := by
  exact fits_of h hK hk ((S.root_in hK hsub hF ht).elim (h1 _) fun h => .inr (h C hC))
    fun b hb T hh hq => h1 _ (S.passed_all hF ht (hsub hb) (by omega) rfl hq)

end Setting

/-- **What holds in slot `s`** after the renewal in slot `a`, for whatever a node knows between
the votes of the slot and its count. -/
theorem between {a s : Nat} (hx : x.Valid)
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
    · exact S.fits_in h1 h3 hs h4 hx hC hh hX
    have hr2 : (K v (4 * s + 2)).root ≤ r.vote s y₀ :=
      (S.root_cases (w := v) (t := 4 * s + 2) hs (by omega)).elim (fun h => h y₀ hy₀)
        fun h => (h.2 T hT).trans (aT y₀ hy₀)
    have hT' := S.fits_in h1 h3 hs h4 hx
      (h1.below _ (h2 (hon.blocks y₀ hy₀ v hv hr2)) T (aT y₀ hy₀)) hT
      fun X hX => S.tree _ _ _ (aT y₀ hy₀) (hX y₀ hy₀)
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

/-- **Somebody asks node `v` after `i` calls of step `t + 1`**, in slot `j`: from 2 delays after the
slot began until its count. The node is up since the slot before began. It may restart later. -/
structure Reader (r : Run (goldilocks k c committee x)) (v : V) (t i j : Nat) : Prop where
  slot : 4 * j + 2 ≤ t ∧ t ≤ 4 * j + 5
  up : v ∈ r.upTo j (t - 4 * j)
  last : 0 < j → v ∈ r.upTo (j - 1) 6
  calm : ∀ l < i, (r.step v t)[l]? ≠ some .restart

omit [Finite V] in
/-- It was up for the first 2 delays of the slot. -/
theorem Reader.two {v : V} {t i j : Nat} (R : Reader r v t i j) : v ∈ r.upTo j 2 :=
  have := R.slot
  ⟨fun τ a b => R.up.1 τ a (by omega), fun τ a b => R.up.2 τ a (by omega)⟩

/-- **Nothing that the node knows then is against block `C`.** -/
structure Fits (r : Run (goldilocks k c committee x)) (v : V) (t i : Nat) (C : B) : Prop where
  /-- Not its root. -/
  root : OneChain C (r.within v t i).known.root
  /-- Not what it knows of finality. -/
  limits : C ∈ (r.within v t i).known.chains → (r.within v t i).limits.Fits C
  /-- And no lock that is not expired. -/
  locks : ∀ L ∈ (goldilocks k c committee x).keeper.holds (r.within v t i).locks (t / 4),
    OneChain C L.block

/-- **What all voted for has a majority for whoever asks**, unless it is part of the node's root. -/
theorem Reader.majority {v : V} {t i j : Nat} {C : B} (R : Reader r v t i j) (h : r.Follows)
    (hon : r.outcome.onTime j) (hC : r.outcome.AllVoteFor j C)
    (hr : (r.within v t i).known.root ≤ C) :
    let m := r.within v t i
    C ∈ m.known.chains ∧ Majority (fun _ A => A.ncard) j
      {y | (∃ a, (y, a) ∈ m.votes j ∧ a ≤ 4 * j + 2) ∧ y.2 ∈ (r.state v (4 * j + 2)).known.chains ∧
        m.known.root ≤ y.2} {y | ∃ a, (y, a) ∈ m.votes j} C := by
  intro m
  obtain ⟨h1, h2⟩ := R.slot
  have hv := R.two
  have stays : Stays r v (4 * j + 2) t := fun τ a b => R.up.2 τ (by omega) (by omega)
  have later := (later_state (r := r) v h1).1.trans h1 (later_within (r := r) v t (Nat.zero_le i)).1
  have hears := ((later_state (r := r) v h1).2 stays).trans h1
    ((later_within (r := r) v t (Nat.zero_le i)).2 fun l _ hl => R.calm l hl)
  -- the votes are there, with their blocks
  have there : ∀ y ∈ r.voters j, r.vote j y ∈ (r.state v (4 * j + 2)).known.chains ∧
      ∃ a, ((y, r.vote j y), a) ∈ m.votes j ∧ a ≤ 4 * j + 2 := fun y hy => by
    have h3 := hon.blocks y hy v (.inl hv) (by
      change (r.at v (4 * j + 2)).known.root ≤ _
      rw [at_id (by omega)]
      exact (later.grows.2.trans hr).trans (hC y hy))
    have h4 := hon.arrive y hy v (.inl hv)
    change _ ∈ (r.at v (4 * j + 2)).known.chains at h3
    rw [seen_eq v (by omega)] at h4
    rw [at_id (by omega)] at h3 h4
    obtain ⟨a, ha⟩ := h4
    exact ⟨h3, a, hears.keeps j ha, ((fine (r := r) v (4 * j + 2)).1.votes j _ ha).1⟩
  have genuine : ∀ y a, (y, a) ∈ m.votes j → (y.1 ∈ r.voters j ∨ y.1 ∈ r.others j) ∧
      (y.1 ∈ r.voters j → y.2 = r.vote j y.1) := fun y a ha => by
    obtain ⟨h3, h4⟩ := ((fine (r := r) v t).2 i).votes j _ ha
    exact h.genuine v a j y.1 y.2 (by dsimp only at h3; omega) (from_calls h4)
  have hlt : (r.others j).ncard < (r.voters j).ncard := hon.majority
  obtain ⟨y₀, hy₀⟩ : (r.voters j).Nonempty := by
    rw [← Set.ncard_pos]
    omega
  refine ⟨((fine (r := r) v t).2 i).sane.below _ (later.grows.1 (there y₀ hy₀).1) C (hC y₀ hy₀), ?_⟩
  have s1 := Set.ncard_le_ncard (s := heard {y | ∃ a, (y, a) ∈ m.votes j})
    (t := r.voters j ∪ r.others j) (fun y ⟨X, a, ha⟩ => (genuine _ a ha).1) (Set.toFinite _)
  have s2 := Set.ncard_union_le (r.voters j) (r.others j)
  have s3 := Set.ncard_le_ncard (s := r.voters j) (t := support
      {y | (∃ a, (y, a) ∈ m.votes j ∧ a ≤ 4 * j + 2) ∧
        y.2 ∈ (r.state v (4 * j + 2)).known.chains ∧ m.known.root ≤ y.2}
      {y | ∃ a, (y, a) ∈ m.votes j} C) (fun y hy =>
    ⟨⟨r.vote j y, ⟨(there y hy).2, (there y hy).1, hr.trans (hC y hy)⟩, hC y hy⟩,
      fun X Y ⟨a, ha⟩ ⟨b, hb⟩ => ((genuine _ a ha).2 hy).trans ((genuine _ b hb).2 hy).symm⟩)
    (Set.toFinite _)
  change (heard _).ncard < 2 * (support _ _ C).ncard
  omega

omit [Finite V] in
/-- What a node knows after some calls of step `t + 1`, the chain sees at the next count. -/
theorem grows_count {v : V} {t i j : Nat} (ht : t ≤ 4 * j + 5) :
    Grows (r.within v t i).known (r.at v (4 * j + 6)).known := by
  rw [at_id (by omega)]
  have h1 := (later_within (r := r) v t (Nat.le_add_right i (len r v t))).1
  rw [within_len (Nat.le_add_left _ i)] at h1
  exact (h1.trans le_rfl ((succ_view (r := r) v t).later t)).grows.trans
    (later_state (r := r) v (by omega : t + 1 ≤ 4 * j + 6)).1.grows

/-- **How a block fits**: no lock of the chain is against it, no root, and no block with which a
chain has left a height. -/
theorem fits_from (hk : 2 ≤ k) (hc : 2 ≤ c) (hx : x.Valid) (h : r.Follows) {v : V} {t i j : Nat}
    {C : B} (h1 : 4 * j + 2 ≤ t) (h2 : t ≤ 4 * j + 5)
    (locks : ∀ u, ∀ s ≤ j, ∀ X ∈ (Pp k c committee x r).holds r.paper u s, OneChain C X)
    (roots : ∀ t ≤ 4 * j + 6, OneChain C ((Pp k c committee x r).root v t))
    (passed : ∀ t ≤ 4 * j + 6, ∀ b ∈ r.paper.has v t, ∀ h T,
      Record.Passed (twoThirds V B) (x.record.leaving b) (h, T) → OneChain C T) :
    Fits r v t i C := by
  have down : ∀ {X Y : B}, OneChain C X → Y ≤ X → OneChain C Y := fun h h' =>
    h.elim (fun h => hx.rules.tree _ _ _ h h') fun h => .inr (h'.trans h)
  have hg := grows_count (r := r) (v := v) (i := i) h2
  have hroot : OneChain C (r.within v t i).known.root := down (roots _ le_rfl) hg.2
  refine ⟨hroot, fun hC => Today.fits_of hx ((fine (r := r) v t).2 i).sane hC hroot
    fun b hb T _ hT => passed _ le_rfl b (hg.1 hb) _ T hT, fun L hL => ?_⟩
  obtain ⟨j', hj, hl⟩ := hL
  obtain ⟨L₀, h4, h5, h6⟩ := low_within (r := r) v t i (j', L) hj
  obtain ⟨s, h7, -, X, hX, h9⟩ := holds_lock_near h hk hc (u := v) (t := t) (L := L₀)
    ⟨j', h4, h6 ▸ hl⟩
  exact down (locks v s (by unfold slotAt at h7; omega) X hX) (h5.trans h9)

/-- **What a run is like once it is renewed in slot `a`**, as its nodes see it. -/
theorem recovers_reads {g H a : Nat} (hk : 2 ≤ k) (hc : 2 ≤ c) (hx : x.Valid) (hf : r.Follows)
    (hq : 3 * r.honestᶜ.ncard < 2 * Nat.card V) (hmem : ∀ s, r.voters s ∪ r.others s ⊆ committee s)
    (hfew : 3 * {v | x.record.Offends v}.ncard < Nat.card V) (hren : r.Renewed g H a)
    (safe : r.outcome.Safe 1 a) :
    (∀ s, r.outcome.Settled 1 a s → ∀ C, r.outcome.AllVoteFor s C → ∀ v ∈ r.outcome.awake s,
      r.outcome.confirms v s C) ∧
      ∀ s > a, (∀ i, a ≤ i → i < s → r.outcome.good i) → r.outcome.onTime s →
        (∀ v t i, t ≤ 4 * s + 5 → r.outcome.AllVoteFor s (r.within v t i).known.root) ∧
          ∀ v t i, Reader r v t i s → (∀ i, g ≤ i → i < s → v ∈ r.upTo i 5) →
            ∀ C, r.outcome.AllVoteFor s C → Fits r v t i C := by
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
  have counted : ∀ s, r.outcome.Settled 1 a s → ∀ C, r.outcome.AllVoteFor s C →
      ∀ v ∈ r.outcome.awake s, r.outcome.confirms v s C := fun s hs C hC v hv =>
    (ref.confirms ..).2 ((after s (settled hs)).confirms C (ref.all.2 hC) v ((awake_eq s).ge hv))
  refine ⟨counted, fun s hs hgood hon => ?_⟩
  obtain ⟨b1, b2, b3⟩ := Today.between hx runs hmem hfew ren (show a' < s by omega) (good hgood) hon
  have before : ∀ v t i, 4 * s + 2 ≤ t →
      Later (4 * s + 2) (r.state v (4 * s + 2)) (r.within v t i) := fun v t i ht =>
    (later_state (r := r) v ht).1.trans ht (later_within (r := r) v t (Nat.zero_le i)).1
  have root : ∀ v t i, t ≤ 4 * s + 5 → r.outcome.AllVoteFor s (r.within v t i).known.root :=
    fun v t i ht => b1 v (4 * s + 6) _ ((fine (r := r) v t).2 i).sane (grows_count ht).1 (by omega)
  have cn : r.paper.Counted (Pp k c committee x r) :=
    countingWorks V B _ r.paper (Paper.numbersCount V) runs.chain
  obtain ⟨y₀, hy₀⟩ := cn.someone s hon
  have one : ∀ {C D}, r.outcome.AllVoteFor s C → r.outcome.AllVoteFor s D → OneChain C D :=
    fun hC hD => hx.rules.tree _ _ _ (hC y₀ hy₀) (hD y₀ hy₀)
  refine ⟨root, fun v t i R hup C hC => ?_⟩
  obtain ⟨h1, h2⟩ := R.slot
  have hv := R.two
  refine ⟨one hC (root v t i h2), fun hk => ?_, fun L hL => one hC ?_⟩
  · refine b2 v (.inl hv) (4 * s + 6) _ ((fine (r := r) v t).2 i).sane ?_ (grows_count h2).1
      (by omega) C hk fun X hX => one hC hX
    change (r.at v (4 * s + 2)).known.chains ⊆ _
    rw [at_id (by omega)]
    exact (before v t i h1).grows.1
  · obtain ⟨j, hj, hl⟩ := hL
    obtain ⟨L₀, h4, h5, h6⟩ := low_within (r := r) v t i (j, L) hj
    obtain ⟨s', h7, h8, X, hX, h9⟩ := holds_lock_near hf hk hc (u := v) (t := t) (L := L₀)
      ⟨j, h4, h6 ▸ hl⟩
    rw [show slotAt t = s by unfold slotAt; omega] at h7 h8
    suffices h : r.outcome.AllVoteFor s X from fun y hy => (h5.trans h9).trans (h y hy)
    rcases h7.lt_or_eq with h7 | rfl
    · obtain rfl : s = s' + 1 := by omega
      have hset : r.outcome.Settled 1 a s' :=
        ⟨fun i h1 h2 => hgood i h1 (by omega), by omega, .inr (by omega)⟩
      have hX := ((after s' (settled hset)).locks v
        fun i h1 h2 => .inl (hup i h1 (by omega))).1 X (.inl hX)
      exact (safe s' v X hset (counted s' hset X (ref.all.1 hX) v (R.last hs.pos))).1 s' le_rfl hset
    · exact b3 v (fun i h1 h2 => .inl (hup i h1 h2)) X hX

end Consensus.Layers.TodayCalls

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.TodayCalls.recovers_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.TodayCalls.recovers_reads
end
