module
public import ConsensusLeanLayers.Check.QuickStretch
public import ConsensusLeanLayers.Check.ResetFrames
public import ConsensusLeanLayers.Combined.TodayReset

public section

/-! # A stretch of the reset is a `Stretch`

Not part of the design and not measured.

`Check/ResetFrames` reads the frame from the levels of nodes: all that are up in slot `s₀` are at
level `x`, and one that is up in slot `s'` is not above it. `Check/QuickStretch.Stretch` asks the
frame of every node when it acts. This file gives the second from the first, for the level with
early confirmation and any `Way`: the stretch runs from slot `s₀ + 1` to slot `s'`, its greatest
height is `x / 2`, and `top` is the block of the pair right below it, which exists exactly if `x`
is odd.

The three moments at which a node acts are the three hops that the relay of a good slot covers:

* 3 delays into a slot: the relay from delay 3 to delay 4 (`Passing.none_above`);
* at its vote, 5 delays into a slot: the relay from delay 5 to the count, where `Settling.counted`
  says that the node at the end of the stretch was up;
* when it proposes, 4 delays into a slot: the relay to a voter that does not vote early, whose own
  bound is the one of the vote.

It uses of `Settling`: `agree` (one block per justified height), `finalized`, `pairs` and
`counted`. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Today

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c g H : Nat} {committee : Nat → Set V} {way : Way V B} {dom : V → Nat → Set B}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {q : Quick V B}

namespace Ground
variable (S : Ground k c g H committee way dom r f justified K honest q) [works : way.Works k c committee (lim f K) dom q r]
include S

/-- **The level with early confirmation passes blocks on** in good slots. -/
theorem passing {n : Nat} (good : ∀ i, g ≤ i → i ≤ n → (q.outcome (wider k c committee way (lim f K) dom q) r).good i)
    (left : ∀ b h J, justified b = some (h, J) → h < f.height b) (counted : ∀ i, g ≤ i → i < n → ∀ v ∈ r.up (i + 1) 4, v ∈ r.up i 6) : Passing r f justified (fun v t => (K v t).root) g n where
  stores := S.given.chain.stores
  before := S.given.chain.before
  stayed := fun s s' hg hlt hn v hv => S.given.chain.before s 5 6 (by omega) (up_later S.given.chain.before (lo := g) (n := n) (fun i h1 h2 v hv => counted i h1 h2 v hv) hg hlt hn hv)
  relay := fun s hg hn v hv w hw b hb hr => ((S.turn (good s hg hn) hg).good.relay 3 (by omega) (by omega) v hv w hw (by omega)).2 b hb hr
  rooted := S.runs.tied.root
  ended := fun b h T hb => (S.runs.finality.finalize b h T hb).2.1
  left := left
  binds := S.runs.finality.binds S.few

/-- **A node is at level `x` and not above it whenever it acts** in the stretch. -/
theorem acts_level {x s₀ s' : Nat} (good : ∀ i, g ≤ i → i ≤ s' → (q.outcome (wider k c committee way (lim f K) dom q) r).good i)
    (left : ∀ b h J, justified b = some (h, J) → h < f.height b) (hs : g ≤ s₀)
    (lo : Level r f justified x s₀) (hi : ¬ Level r f justified (x + 1) s') (counted : ∀ i, g ≤ i → i < s' → ∀ v ∈ r.up (i + 1) 4, v ∈ r.up i 6)
    {v : V} {t : Nat} (hv : Acts r (s₀ + 1) s' v t) : Lev f justified x (r.has v t) ∧ ¬ Lev f justified (x + 1) (r.has v t) := by
  have P := S.passing good left counted
  -- the bound at a vote
  have vote : ∀ i u, s₀ ≤ i → i < s' → u ∈ r.up i 5 → ¬ Lev f justified (x + 1) (r.has u (4 * i + 5)) := fun i u h1 h2 hu =>
    P.none_of_hop hi (t' := 4 * i + 6) (by omega) fun w hw b hb hr => by
      have hw4 : w ∈ r.up (i + 1) 4 := (Nat.lt_or_ge (i + 1) s').elim (fun h => P.before (i + 1) 4 5 (by omega) (P.stayed (i + 1) s' (by omega) h le_rfl hw))
        fun h => (show i + 1 = s' by omega) ▸ hw
      exact ((S.turn (good i (by omega) h2.le) (by omega)).good.relay 5 (by omega) le_rfl u hu w (counted i (by omega) h2 w hw4) (by omega)).2 b hb hr
  rcases hv with ⟨i, h1, h2, hv, rfl⟩ | ⟨i, h1, h2, hv, rfl⟩ | ⟨i, h1, h2, hv, rfl, u, hu, he⟩
  · exact ⟨P.held hs lo (by omega) h2 hv (by omega), P.none_above hi le_rfl (by omega) h2 (P.before i 3 4 (by omega) hv) le_rfl⟩
  · exact ⟨P.held hs lo (by omega) h2.le (P.before i 4 5 (by omega) hv) (by omega), vote i v (by omega) h2 hv⟩
  · have hu5 := S.given.chain.joined i hu
    refine ⟨P.held hs lo (by omega) h2.le hv (by omega), P.none_of (vote i u (by omega) h2 hu5) fun b hb hr => ?_⟩
    exact ((S.turn (good i (by omega) h2.le) (by omega)).good.relay 4 (by omega) (by omega) v hv u hu5 (fun _ => he)).2 b hb hr

/-- **The frame stays from slot `s₀ + 1` to slot `s'`.** -/
theorem stretch_of_levels {rank : B → Nat} {x s₀ s' : Nat} (good : ∀ i, g ≤ i → i ≤ s' → (q.outcome (wider k c committee way (lim f K) dom q) r).good i)
    (left : ∀ b h J, justified b = some (h, J) → h < f.height b) (hs : g ≤ s₀) (hk : g + k ≤ s₀ + 2) (hlt : s₀ < s')
    (lo : Level r f justified x s₀) (hi : ¬ Level r f justified (x + 1) s') (counted : ∀ i, g ≤ i → i < s' → ∀ v ∈ r.up (i + 1) 4, v ∈ r.up i 6)
    (agree : ∀ v t v' t', t ≤ 4 * s' + 6 → t' ≤ 4 * s' + 6 → ∀ b ∈ r.has v t, ∀ b' ∈ r.has v' t', ∀ h J J', justified b = some (h, J) → justified b' = some (h, J') → J = J')
    (finalized : ∀ v t, t ≤ 4 * s' + 6 → ∀ b ∈ r.has v t, ∀ p, f.final b = some p → ∃ a ≤ b, justified a = some p)
    (pairs : ∀ v t, NewestPair justified rank (K v t)) :
    ∃ top, Stretch k g (wider k c committee way (lim f K) dom q) r f justified K q (s₀ + 1) s' (x / 2) top := by
  have P := S.passing good left counted
  have lev := fun {v t} (hv : Acts r (s₀ + 1) s' v t) => S.acts_level good left hs lo hi counted hv
  have time : ∀ {v t}, Acts r (s₀ + 1) s' v t → t ≤ 4 * s' + 6 := fun hv => by
    rcases hv with ⟨i, -, h2, -, rfl⟩ | ⟨i, -, h2, -, rfl⟩ | ⟨i, -, h2, -, rfl, -⟩ <;> omega
  have start : g + k ≤ s₀ + 1 + 1 ∧ g < s₀ + 1 ∧ s₀ + 1 ≤ s' := ⟨by omega, by omega, by omega⟩
  have cnt : ∀ i, s₀ + 1 ≤ i + 1 → i < s' → r.up (i + 1) 4 ⊆ r.up i 6 := fun i h1 h2 v hv => counted i (by omega) h2 v hv
  by_cases hx : x % 2 = 1
  swap
  · -- no pair is justified right below the greatest height
    have none : ∀ {v t}, Acts r (s₀ + 1) s' v t → ∀ b ∈ r.has v t, ∀ h J, justified b = some (h, J) → h + 1 ≠ x / 2 := fun hv => Lev.unpaired (lev hv).2 (by omega)
    refine ⟨Option.none, start, good, fun v t hv => Lev.greatest (lev hv).2, fun v t hv => Lev.reached left (lev hv).1 (lev hv).2,
      fun v t hv b hb h J hJ e => absurd e (none hv b hb h J hJ), fun v t hv b hb h F hF e => ?_, fun v t hv J hJ => (by cases hJ), cnt⟩
    obtain ⟨a, ha, hJ⟩ := finalized v t (time hv) b hb _ hF
    exact absurd e (none hv a (S.given.knows.below v t b hb a ha) h F hJ)
  by_cases hex : ∃ v t, Acts r (s₀ + 1) s' v t
  swap
  · exact ⟨Option.none, start, good, fun v t hv => absurd ⟨v, t, hv⟩ hex, fun v t hv => absurd ⟨v, t, hv⟩ hex, fun v t hv => absurd ⟨v, t, hv⟩ hex,
      fun v t hv => absurd ⟨v, t, hv⟩ hex, fun v t hv => absurd ⟨v, t, hv⟩ hex, cnt⟩
  obtain ⟨v₀, t₀, hv₀⟩ := hex
  obtain ⟨b₀, hb₀, h₀, J₀, e₀, hJ₀⟩ := Lev.paired (lev hv₀).1 (lev hv₀).2 hx
  -- every pair right below the greatest height is this one
  have just : ∀ {v t}, Acts r (s₀ + 1) s' v t → ∀ b ∈ r.has v t, ∀ h J, justified b = some (h, J) → h + 1 = x / 2 → some J₀ = some J := fun {v t} hv b hb h J hJ e => by
    obtain rfl : h = h₀ := by omega
    exact congrArg some (agree v₀ t₀ v t (time hv₀) (time hv) b₀ hb₀ b hb h J₀ J hJ₀ hJ)
  have final : ∀ {v t}, Acts r (s₀ + 1) s' v t → ∀ b ∈ r.has v t, ∀ h F, f.final b = some (h, F) → h + 1 = x / 2 → some J₀ = some F := fun {v t} hv b hb h F hF e => by
    obtain ⟨a, ha, hJ⟩ := finalized v t (time hv) b hb _ hF
    exact just hv a (S.given.knows.below v t b hb a ha) h F hJ e
  refine ⟨some J₀, start, good, fun v t hv => Lev.greatest (lev hv).2, fun v t hv => Lev.reached left (lev hv).1 (lev hv).2, fun v t hv => just hv, fun v t hv => final hv,
    fun v t hv J hJ => ?_, cnt⟩
  obtain rfl : J₀ = J := Option.some.inj hJ
  -- the node knows a chain with this pair, its root is below the pair's block, so it goes by a pair of this height
  obtain ⟨b, hb, h, J, e, hJ'⟩ := Lev.paired (lev hv).1 (lev hv).2 hx
  obtain rfl : J₀ = J := Option.some.inj (just hv b hb h J hJ' e)
  have hh := (S.runs.tied.justifies b h J₀ hJ').2.1
  have hr : (K v t).root ≤ J₀ := by
    rcases P.root_below (lev hv).2 (D := J₀) (by omega) with h1 | ⟨c, hc, e', h1, h2⟩
    · exact h1
    · exact (Option.some.inj (final hv c hc e' _ h2 h1)) ▸ le_rfl
  obtain ⟨p, hp, hlt'⟩ := pairs v t b ((S.runs.tied.same v t).symm ▸ hb) (h, J₀) hJ' hr
  obtain ⟨b', hb', hp'⟩ := S.runs.tied.pair v t p hp
  have h3 := left b' p.1 p.2 hp'
  have h4 := Lev.greatest (lev hv).2 b' hb'
  have h5 : h = p.1 := hlt'.elim (fun h6 => by change h < p.1 at h6; omega) fun h6 => h6.1
  refine ⟨h, e, ?_⟩
  rw [hp]
  have h6 : J₀ = p.2 := Option.some.inj (just hv b' hb' p.1 p.2 hp' (by omega))
  exact congrArg some (Prod.ext h5.symm h6.symm)
end Ground

end Consensus.Layers.Optimistic
end
