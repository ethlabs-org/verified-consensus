module
public import ConsensusLeanLayers.Check.EpbsQuick
public import ConsensusLeanLayers.Check.QuickRecovery
public import ConsensusLeanLayers.Combined.TodayEpbsRecovery

public section

/-! # A proof that today's ePBS with optimistic confirmation recovers

Not part of the design and not measured. The proof is that of `Check/QuickRecovery`, for the walk
and the ballot of ePBS. It never asks whether the limits let a node cross the lock that renews the
chain: they do for each place above height `H` that a count found or that three quarters voted for,
since all that is finalized or left above `H` is on one chain with it (`Setting.fits_at`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayEpbsQuick
open Chain Epbs Finality Framed TodayEpbs Optimistic

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {k c : Nat} {committee : Nat → Set V} {slot rank : B → Nat}
  {r : Run V (Place onPayload)} {W : Mail V B} {f : Record V (Place onPayload)} {justified : Place onPayload → Option (Nat × Place onPayload)}
  {K : V → Nat → Known (Place onPayload)} {honest : Set V} {q : Quick V (Place onPayload)} {g H a : Nat}

/-- What is given without a word on who slept. -/
theorem ground (R : Runs k c committee slot rank r W f justified K honest q) (some : ∀ s, (committee s).Nonempty) (few : Today.FewOthers committee r g)
    (off : 3 * {v | f.Offends v}.ncard < Nat.card V) (old : ∀ v, ∀ b ∈ r.has v (4 * g + 2), f.height b ≤ H) :
    Ground k c g H committee (way slot rank f K r W) (TodayEpbs.domain r) r f justified K honest q :=
  ⟨⟨R.timed, R.chain.finality, R.chain.tied, R.chain.enough⟩, (start_from R (fun s => (Set.ncard_pos (Set.toFinite _)).2 (some s)) few).1, off, old⟩

/-- What is given, in the words of `Check/QuickRecovery`. -/
theorem setting (R : Runs k c committee slot rank r W f justified K honest q) (some : ∀ s, (committee s).Nonempty) (few : Today.FewOthers committee r g)
    (off : 3 * {v | f.Offends v}.ncard < Nat.card V) {free : Nat → Prop} (hren : Today.Before r f (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W) g H free) (later : ∀ i, free i → Later H k committee r f q i) :
    Setting k c g H committee (way slot rank f K r W) (TodayEpbs.domain r) r f justified K honest q :=
  ⟨⟨⟨R.timed, R.chain.finality, R.chain.tied, R.chain.enough⟩, (start_from R (fun s => (Set.ncard_pos (Set.toFinite _)).2 (some s)) few).1, off, hren.old⟩, fun s hs v hv i h1 h2 => (hren.stayed s hs v hv i h1 h2).imp_right (later i)⟩

/-- What renews the chain: a lock, whether its node may cross it or not, or an early confirmation. -/
theorem renewal (hren : Optimistic.Renewed f (lev slot rank k c committee f K r W q) q r g H a (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W)) :
    ∃ j N, Setting.Renewal H k committee r f q a j N :=
  renewal_of (way := way slot rank f K r W) (Φ := TodayEpbs.lim f K) (dom := TodayEpbs.domain r) hren.raised

/-- The same after a renewal. -/
theorem setting_renewed (R : Runs k c committee slot rank r W f justified K honest q) (some : ∀ s, (committee s).Nonempty) (few : Today.FewOthers committee r g)
    (off : 3 * {v | f.Offends v}.ncard < Nat.card V) (hren : Optimistic.Renewed f (lev slot rank k c committee f K r W q) q r g H a (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W)) :
    Setting k c g H committee (way slot rank f K r W) (TodayEpbs.domain r) r f justified K honest q :=
  setting R some few off hren.toBefore fun _ => later_of (way := way slot rank f K r W) (Φ := TodayEpbs.lim f K) (dom := TodayEpbs.domain r) hren.raised
end

/-- **Recovery.** -/
theorem recovers (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) : Recovers V B onPayload k c := by
  intro committee slot rank r W f justified K honest q g H a G o R some few off hren
  have := works R
  obtain ⟨j, N, hN⟩ := renewal hren
  exact (setting_renewed R some few off hren).recovered hN R.quick hren.good

/-- **Payloads get in again.** -/
theorem payloadsReturn (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) : PayloadsReturn V B onPayload k c := by
  intro committee slot rank r W f justified K honest q g H a G o R some few off hren s p Q p' Q' b has hg hl hl' hQ hready
  have := works R
  obtain ⟨j, N, hN⟩ := renewal hren
  have S := setting_renewed R some few off hren
  have good : ∀ i, g ≤ i → i ≤ s + 2 → o.good i := fun i h1 h2 => (Nat.le_total i a).elim (hren.good i h1) fun h => hg i h h2
  have T₀ := S.round hN has fun i h1 h2 => good i h1 (by omega)
  have T := S.round hN (s := s + 1) (by omega) fun i h1 h2 => good i h1 (by omega)
  have h := T.chain
  have hpaid := (agreed_of R T₀ T hl hQ).payload (core R) hl'.1 hready
  obtain ⟨-, hlt, -⟩ := h.proposes (s + 1) p' Q' (hl'.1.1 ▸ rfl)
  have hle : (⟨b, .paid⟩ : Place onPayload) ≤ Q'.block := hpaid.ge.trans hlt.le
  refine ⟨hpaid, fun v hv => ?_⟩
  obtain ⟨⟨Z, hZ, h3⟩, h4⟩ := (S.recovered hN R.quick hren.good).1.live (s + 1) p' Q' ⟨fun i h1 h2 => hg i h1 (by omega), by omega, Or.inr (by omega)⟩ hl' trivial (s + 2) (by omega) (fun i h1 h2 => hg i (by omega) h2) v hv
  exact ⟨⟨Z, hZ, hle.trans h3⟩, fun X hX => one_down h.tree (h4 X hX) hle le_rfl⟩

end Consensus.Layers.TodayEpbsQuick

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.TodayEpbsQuick.recovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.TodayEpbsQuick.recovers
/-- info: 'Consensus.Layers.TodayEpbsQuick.payloadsReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.TodayEpbsQuick.payloadsReturn
end
