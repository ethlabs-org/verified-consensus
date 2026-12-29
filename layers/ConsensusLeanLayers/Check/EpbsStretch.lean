module
public import ConsensusLeanLayers.Check.EpbsQuick
public import ConsensusLeanLayers.Check.QuickStretch

public section

/-! # What a vote says of finality, in today's ePBS

Not part of the design and not measured. With this `Check/QuickStretch` speaks about ePBS too. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayEpbsQuick
open Chain Epbs Finality Framed Run Relation TodayEpbs Optimistic

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {k c : Nat} {committee : Nat → Set V} {slot rank : B → Nat}
  {r : Run V (Place onPayload)} {W : Mail V B} {f : Record V (Place onPayload)} {justified : Place onPayload → Option (Nat × Place onPayload)}
  {K : V → Nat → Known (Place onPayload)} {honest : Set V} {q : Quick V (Place onPayload)}

/-- **A vote is for a place that the voter may cross, and extends what lies below all its stops.** -/
theorem stop_votes (R : Runs k c committee slot rank r W f justified K honest q) {lo : Nat} (G : Given k c committee (way slot rank f K r W) (TodayEpbs.lim f K) (TodayEpbs.domain r) q r lo) :
    Votes (wid slot rank k c committee f K r W q) (TodayEpbs.lim f K) (TodayEpbs.domain r) r := by
  have ends : ∀ s, ∀ w ∈ r.voters (s + 1), ∃ H, (Go slot rank f K r W w s (r.view (Bt slot rank f K r W) w s)).IsEnd (insert (TodayEpbs.lim f K w (4 * s + 5)).root ((wid slot rank k c committee f K r W q).binds r w s (r.view (Bt slot rank f K r W) w s))) H ∧
      H ≤ r.vote (s + 1) w ∧ (r.vote (s + 1) w = H ∨ r.vote (s + 1) w ∈ (TodayEpbs.lim f K w (4 * s + 5)).cross) := fun s w hw => by
    obtain ⟨H, hH, hp, -⟩ := G.chain.votes s w hw
    refine ⟨H, ?_, picks_up (fun Q hQ => (G.chain.onParent _ _ Q hQ.1).1) hp, ?_⟩
    · rw [← forHead_root (Φ := TodayEpbs.lim f K) (dom := TodayEpbs.domain r) (v := w) (s := s)]
      exact hH
    · rcases hp with ⟨Q, hQ, -, h⟩ | ⟨-, Y, hY, hwalk, -⟩
      · exact Or.inr (forHead_sub (dom := TodayEpbs.domain r) (s := s) (h ▸ hQ.2))
      · obtain rfl : Y = H := hY.1
        exact (step_cross hwalk).imp_right fun h => h.1
  refine ⟨fun s w hw => ?_, fun s w hw X one h1 h2 => ?_, fun s w hw h1 low => ?_, fun v s => domain_from (core R) (G.rule.direct (s + 1) v)⟩
  · obtain ⟨H, hH, -, h | h⟩ := ends s w hw
    · rw [h]
      exact end_fits (congrArg Limits.cross forHead_vote) (G.binds_fit w s (r.view (Bt slot rank f K r W) w s)) hH
    · exact Or.inl h
  · obtain ⟨H, hH, h, -⟩ := ends s w hw
    exact (end_beyond G.chain.tree (congrArg Limits.cross forHead_vote) (congrArg Limits.stop forHead_vote) (G.finite w _) (fun _ h => h.2.1) (fun Y hY => one Y (by rw [Run.locks, used_view (G.chain.joined s hw)]; exact hY)) h1 h2 hH).trans h
  · obtain ⟨H, hH, h, -⟩ := ends s w hw
    exact ⟨H, end_stands (congrArg Limits.cross forHead_vote) (congrArg Limits.stop forHead_vote) (G.finite w _) (fun _ h => h.2.1) h1 (fun Y hY => low Y (by rw [Run.locks, used_view (G.chain.joined s hw)]; exact hY)) hH, h⟩
end Consensus.Layers.TodayEpbsQuick
end
