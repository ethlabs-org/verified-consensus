module
public import ConsensusLeanLayers.Check.Backed
public import ConsensusLeanLayers.Check.EpbsRecovery
public import ConsensusLeanLayers.Check.QuickFinality
public import ConsensusLeanLayers.Combined.TodayBacked
public import ConsensusLeanLayers.Combined.TodayEpbsFinality
import ConsensusLeanLayers.Check.TodayFinalityProof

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
  obtain ⟨Z, hZ, hrZ, low, -⟩ := T.common.top hp (T.root p _ (by omega))
  obtain ⟨x, Y, hY, hZY, -⟩ := hZ.supporter T.counts
  have hZp : Z ∈ (TodayEpbs.lim f K p (4 * s + 4)).stop := T.free p _ (Or.inl (by omega)) _ (Walk.sees h R.chain.tied.knows (Or.inl rfl) hY hZY) low
  refine (low C hC).trans (le_of_le_of_eq (head_takes (core R) look_sub (look_fits (core R)) hH
    (fun X hX => Or.inr (low X (T.binds p hp X hX))) (Or.inr hrZ) hZ ?_) hbd.symm)
  change (forHead (TodayEpbs.lim f K) (TodayEpbs.domain r) p s (4 * s + 4)).Fits Z
  rw [forHead_propose]
  exact Or.inl ⟨hrZ, Z, hZp, le_rfl⟩

/-- **Every node gets the block of a sole leader** by one delay after the start of its slot. Who votes early must have a proposal then. -/
theorem leader_there (R : Runs k c committee slot rank r W f justified K honest q) {g H a j s : Nat} {N : Place onPayload} (S : Setting k c g H committee (way slot rank f K r W) (TodayEpbs.domain r) r f justified K honest q) (hN : Setting.Renewal H k committee r f q a j N)
    (has : a ≤ s) (good : (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W).GoodFrom g s) {p : V} {Q : Proposal V (Place onPayload)} (hQ : (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W).onlyLeader s p Q) {v : V} (hv : v ∈ r.up s 5)
    (early : v ∈ r.early (s + 1) → (r.received (s + 1) v).Nonempty) : Q.block ∈ r.has v (4 * s + 5) := by
  have := works R
  have T := S.round hN has good
  have hl : (p, Q) ∈ r.leaders (s + 1) := hQ.1.1 ▸ rfl
  suffices h : Q ∈ r.received (s + 1) v from (T.chain.onParent (s + 1) v Q h).2
  by_cases he : v ∈ r.early (s + 1)
  · obtain ⟨Q', h⟩ := early he
    exact (hQ.1.2 v hv h : Q' = Q) ▸ h
  · exact T.good.proposal (p, Q) hl v hv he ((builds R T hl (T.root v _ (by omega))).trans (T.chain.proposes s p Q hl).2.1.le)

/-- **A leader builds on the sole leaders before it**, from the renewal on. -/
theorem leaders_chain (R : Runs k c committee slot rank r W f justified K honest q) {g H a j s s' : Nat} {N : Place onPayload} (S : Setting k c g H committee (way slot rank f K r W) (TodayEpbs.domain r) r f justified K honest q) (hN : Setting.Renewal H k committee r f q a j N)
    (has : a ≤ s) (hs : s < s') (good : (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W).GoodFrom g s') {p p' : V} {Q Q' : Proposal V (Place onPayload)}
    (hQ : (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W).onlyLeader s p Q) (hQ' : (p', Q') ∈ r.leaders (s' + 1)) : Q.block ≤ Q'.block := by
  have := works R
  have T : ∀ i, a ≤ i → i ≤ s' → Round k c committee (way slot rank f K r W) (TodayEpbs.lim f K) (TodayEpbs.domain r) q r i g := fun i h1 h2 => S.round hN h1 fun i' h3 h4 => good i' h3 (by omega)
  have votes : ∀ i, s + 1 ≤ i → i ≤ s' → Outcome.AllVoteFor (Run.outcome r (wid slot rank k c committee f K r W q)) i Q.block := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ w hw => (this.leader s (T s has (by omega)).common p Q hQ w hw).ge
    | succ i hi ih => exact fun h => (T i (by omega) (by omega)).next (Or.inl (Or.inl (ih (by omega))))
  have T' := T s' (by omega) le_rfl
  exact (builds R T' hQ' (Or.inl (votes s' hs le_rfl))).trans (T'.chain.proposes s' p' Q' hQ').2.1.le

/-- **Finality keeps growing.** -/
theorem finalityGrows (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) : FinalityGrows V B onPayload k c := by
  intro committee slot rank r W f justified K honest q e g H a z G o R some few grow hren
  have := works R
  obtain ⟨j, N, hN⟩ := renewal hren
  have S := setting_renewed R some few grow.few hren
  exact Setting.finalizes_of (L := f.leaving) (F := f.finalizing) (way := way slot rank f K r W) (fun _ _ _ hQ => hQ.1.1 ▸ rfl) (fun _ _ T _ _ hQ _ hC => builds R T hQ hC) S hN S.runs.finality (S.runs.tied.toBacked (honest_votes S.runs.enough)) (grow.toBacked S.runs.finality S.runs.enough)

/-- **For any quorum rule**, where the run on paper is one in which everybody voted for what a chain decided. -/
theorem finalizes_backed {enough tested : Place onPayload → Set V → Prop} {honest' : Nat → Set V} {e : Today.FinalityRun V (Place onPayload)} {g H a z : Nat}
    (R : Runs k c committee slot rank r W (f.byAll justified enough) justified K honest q) (some : ∀ s, (committee s).Nonempty) (few : Today.FewOthers committee r g)
    (off : 3 * {v | (f.byAll justified enough).Offends v}.ncard < Nat.card V) (rules : f.Rules enough)
    (tied : Backed f justified K (signerLocks slot rank k c committee f K q r W).holds r enough)
    (grow : Today.BackedGrowing committee (signerLocks slot rank k c committee f K q r W) r f justified K honest' e enough tested g z)
    (hren : Optimistic.Renewed (f.byAll justified enough) (lev slot rank k c committee (f.byAll justified enough) K r W q) q r g H a (heeding (q.outcome (lev slot rank k c committee (f.byAll justified enough) K r W q) r) r W)) :
    Today.Finalizes (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W) r f K e g a z := by
  have : (way slot rank f K r W).Works k c committee (TodayEpbs.lim f K) (TodayEpbs.domain r) q r := by
    have h := works R
    exact h
  obtain ⟨j, N, hN⟩ := renewal hren
  have S := setting_renewed R some few off hren
  exact Setting.finalizes_of (L := (f.byAll justified enough).leaving) (F := (f.byAll justified enough).finalizing) (way := way slot rank f K r W) (fun _ _ _ hQ => hQ.1.1 ▸ rfl)
    (fun _ _ T _ _ hQ _ hC => builds R T hQ hC) S hN rules tied grow

end Consensus.Layers.TodayEpbsQuick

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.TodayEpbsQuick.finalityGrows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.TodayEpbsQuick.finalityGrows
end
