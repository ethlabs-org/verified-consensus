module
public import ConsensusLeanTest.Layers.Check.EpbsRecovery
public import ConsensusLeanTest.Layers.Check.QuickFinality
public import ConsensusLeanTest.Layers.Combined.TodayEpbsFinality

public section

/-! # A proof that finality keeps growing in today's ePBS

Not part of the design and not measured. The proof is that of `Check/QuickFinality`. What ePBS adds
is that a leader builds on all that is carried (`builds`), by its walk over blocks and payloads. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayEpbsQuick
open Chain Epbs Finality Framed TodayEpbs Optimistic

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {k c : Nat} {committee : Nat → Set V} {slot rank : B → Nat}
  {r : Run V (Place onPayload)} {W : Mail V B} {f : Record V (Place onPayload)} {justified : Place onPayload → Option (Nat × Place onPayload)}
  {K : V → Nat → Known (Place onPayload)} {honest : Set V} {q : Quick V (Place onPayload)}

/-- **A leader builds on all that is carried.** -/
theorem builds (R : Runs k c committee slot rank r W f justified K honest q) {s lo : Nat} (T : Round k c committee (way slot rank f K r W) (TodayEpbs.lim f K) (TodayEpbs.domain r) q r s lo) {p : V} {Q : Proposal V (Place onPayload)} (hQ : (p, Q) ∈ r.leaders (s + 1))
    {C : Place onPayload} (hC : Carried (wid slot rank k c committee f K r W q) q r s C) : C ≤ Q.parent := by
  have := works R
  have h := T.chain
  obtain ⟨hp, -, hD, H, hH, hbd⟩ := h.proposes s p Q hQ
  rw [hD] at hH
  obtain ⟨Z, hZ, hrZ, low, ⟨x, Y, hY, hZY, -⟩, free⟩ := T.top hp
  have hl := T.looked (show Backed (r.look p s 4 (4 * s + 4)).all (r.seen p s 4) from backed_of le_rfl) T.from'
  have hZp : Z ∈ (TodayEpbs.lim f K p (4 * s + 4)).stop := free p _ (by omega) _ (Walk.sees h R.chain.tied.knows (Or.inl rfl) hY hZY) le_rfl
  refine (low C hC).trans (le_of_le_of_eq (strong_takes (core R) (strong_or (Strong.majority look_sub h.tree) (strong_heavy look_sub h.tree hl.1 hl.2)) look_sub (look_fits (core R)) hH
    (fun X hX => Or.inr (low X (T.binds p hp X hX))) (Or.inr hrZ) hZ ?_) hbd.symm)
  change (forHead (TodayEpbs.lim f K) (TodayEpbs.domain r) p s (4 * s + 4)).Fits Z
  rw [forHead_propose]
  exact Or.inl ⟨hrZ, Z, hZp, le_rfl⟩

/-- **Every node gets the block of a sole leader** two delays after the start of its slot: the voters of this slot vote for it. -/
theorem leader_there (R : Runs k c committee slot rank r W f justified K honest q) {g H a j s : Nat} {N : Place onPayload} (S : Setting k c g H committee (way slot rank f K r W) (TodayEpbs.domain r) r f justified K honest q) (hN : Setting.Renewal H k committee r f q a j N)
    (has : a ≤ s) (good : (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W).GoodFrom g (s + 1)) {p : V} {Q : Proposal V (Place onPayload)} (hQ : (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W).onlyLeader s p Q) {v : V} (hv : v ∈ r.up (s + 1) 2) :
    Q.block ∈ r.has v (4 * (s + 1) + 2) := by
  have := works R
  have T := S.round hN has fun i h1 h2 => good i h1 (by omega)
  have T' := S.round hN (s := s + 1) (by omega) good
  have hl : (p, Q) ∈ r.leaders (s + 1) := hQ.1.1 ▸ rfl
  exact T'.there (Or.inl fun w hw => ((works R).leader s T p Q hQ w hw).ge) hv ((builds R T hl (T.root v _ le_rfl)).trans (T.chain.proposes s p Q hl).2.1.le)

/-- **Finality keeps growing.** -/
theorem finalityGrows (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) : FinalityGrows V B onPayload k c := by
  intro committee slot rank r W f justified K honest q e g H a z G o R some few grow hren
  have := works R
  obtain ⟨j, N, hN⟩ := renewal hren
  exact Setting.finalizes_of (way := way slot rank f K r W) (fun _ _ _ hQ => hQ.1.1 ▸ rfl) (fun _ _ T _ _ hQ _ hC => builds R T hQ hC) (setting R some few grow.few hren) hN grow

end Consensus.Layers.TodayEpbsQuick

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.TodayEpbsQuick.finalityGrows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.TodayEpbsQuick.finalityGrows
end
