module
public import ConsensusLeanTest.Layers.Check.EpbsRecovery
public import ConsensusLeanTest.Layers.Check.MomentsSeen
public import ConsensusLeanTest.Layers.Combined.TodayEpbsOutput

public section

/-! # A proof of the claims about what users see of today's ePBS

Not part of the design and not measured. The proof is that of `Check/MomentsSeen`, for the head of
ePBS (`led`). What the payload committee says plays no part: a side of a payload that enough votes
are for has more votes than the other one. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayEpbsQuick
open Chain Epbs Finality Framed Relation TodayEpbs Optimistic

variable {V B T : Type} [Finite V] [PartialOrder B] [OrderBot B] [Preorder T] {onPayload : B → Prop} {k c : Nat} {committee : Nat → Set V} {slot rank : B → Nat}
  {r : Run V (Place onPayload)} {W : Mail V B} {f : Record V (Place onPayload)} {justified : Place onPayload → Option (Nat × Place onPayload)}
  {K : V → Nat → Known (Place onPayload)} {honest : Set V} {q : Quick V (Place onPayload)} {M : Moments V (Place onPayload) T} {head : V → T → Place onPayload} {lo : Nat}

omit [Finite V] [OrderBot B] [Preorder T] in
/-- **A side with enough votes is the one that the node takes**, whatever the payload committee says. -/
theorem pays_side {n s : Nat} {S : Look V (Place onPayload)} {E : Place onPayload → Prop} {tie : B → Prop} (hE : Strong s S E) {D : Place onPayload} (hp : D.payload ≠ .open) (hm : E D) : D.payload = .paid ↔ Pays slot rank tie n S D.block := by
  obtain ⟨b, p⟩ := D
  cases p
  · exact absurd rfl hp
  · have h : score (fun _ A => A.ncard) s S (⟨b, .missed⟩ : Place onPayload) < score (fun _ A => A.ncard) s S (⟨b, .paid⟩ : Place onPayload) := hE.most (open_cover (by decide)) (open_cover (by decide)) (by simp) hm
    exact ⟨fun _ => ⟨fun _ => Or.inl h, fun _ => ⟨hE.enough hm, h.le⟩⟩, fun _ => rfl⟩
  · have h : score (fun _ A => A.ncard) s S (⟨b, .paid⟩ : Place onPayload) < score (fun _ A => A.ncard) s S (⟨b, .missed⟩ : Place onPayload) := hE.most (open_cover (by decide)) (open_cover (by decide)) (by simp) hm
    refine ⟨fun h => (by cases h), fun ⟨h1, h2⟩ => ?_⟩
    by_cases e : slot b + 1 = n
    · exact (h1 e).elim (fun h' => absurd h' h.asymm) fun h' => absurd h'.1 h.ne'
    · exact absurd (h2 e).2 h.not_ge

/-- **The head of ePBS goes where the proofs ask.** -/
theorem led (R : Runs k c committee slot rank r W f justified K honest q) (A : Asks k c committee slot rank r W f justified K q M head)
    (G : Given k c committee (way slot rank f K r W) (TodayEpbs.lim f K) (TodayEpbs.domain r) q r lo) : Led k c committee (way slot rank f K r W) q r f K M head lo where
  above v m hv := by
    obtain ⟨tie, X, hX, hw, -⟩ := A.heads v m hv
    exact (hX.2 (Or.inl rfl)).trans (walk_le hw)
  starts v m hv X hl hfit := by
    obtain ⟨tie, Y, hY, hw, -⟩ := A.heads v m hv
    exact (hY.2 (Or.inr ⟨X, hl, highestUpTo_eq hfit⟩)).trans (walk_le hw)
  climbs v m hv hlo C hr hin hl hm := by
    obtain ⟨tie, X, hX, hw, he⟩ := A.heads v m hv
    have ht := G.chain.tree
    have hN := A.knows v m
    have hRX : (M.known v m).root ≤ X := hX.2 (Or.inl rfl)
    rcases hin with hin | hin
    swap; · exact (hin.trans hRX).trans (walk_le hw)
    have one : OneChain C X := by
      rcases hX.1 with e | ⟨Y, hY, rfl⟩
      · rw [e]; exact Or.inr hr
      · exact one_down ht (hl Y hY) le_rfl (highestUpTo_le _ _)
    refine one.elim (·.trans (walk_le hw)) fun hXC => ?_
    have genuine := A.genuine v m hv
    have hsub : (M.view v m).resolved ⊆ (M.view v m).all := fun _ h => h.1
    have hh : heard (M.view v m).all ⊆ committee (slotAt (M.time m)) := fun x ⟨Y, hY⟩ => G.rule.members _ (genuine x Y hY).1
    have htw : FewTwice (ncards V) committee (slotAt (M.time m)) (M.view v m).all := by
      have h1 := Set.ncard_le_ncard (s := votedTwice (M.view v m).all ∩ committee (slotAt (M.time m))) (t := r.others (slotAt (M.time m)) \ r.voters (slotAt (M.time m)))
        (fun x ⟨⟨Y, Z, hY, hZ, hne⟩, _⟩ => have hn : x ∉ r.voters (slotAt (M.time m)) := fun hx => hne (((genuine x Y hY).2 hx).trans ((genuine x Z hZ).2 hx).symm); ⟨(genuine x Y hY).1.resolve_left hn, hn⟩) (Set.toFinite _)
      have h2 := G.few' _ hlo
      unfold FewTwice
      change 2 * (votedTwice (M.view v m).all ∩ committee (slotAt (M.time m))).ncard < (committee (slotAt (M.time m))).ncard
      change 2 * (r.others (slotAt (M.time m)) \ r.voters (slotAt (M.time m))).ncard < (committee (slotAt (M.time m))).ncard at h2
      omega
    have hE := strong_or (Strong.majority hsub ht) (strong_heavy hsub ht hh htw)
    have fin : ∀ D ∈ ((M.known v m).limits f).cross, ({Y | Y ≤ D} : Set (Place onPayload)).Finite := fun D ⟨_, Z, hZ, hD⟩ =>
      ((R.chain.tied.knows.finite v _).subset hN.blocks.2).subset fun Y hY => hN.below Z hZ.1 Y (le_trans hY hD)
    exact walk_le (strong_more hE hsub R.chain.placed.later (fun x Y h => A.fits v m hv x Y h.1 ⟨v, _, hN.blocks.2 h.2.1⟩) _ (fun _ h => Or.inl h) (show slotAt (M.time m) ≤ M.time m / 4 by unfold slotAt; omega)
      (fun D hp hD => pays_side hE hp hD) fin hXC hm (fun D h1 h2 => cross_between hin (hRX.trans h1.le) h2) hw he).2

omit [Finite V] in
/-- What a run gives for finality. -/
theorem ruled (R : Runs k c committee slot rank r W f justified K honest q) : Ruled k c committee (way slot rank f K r W) (TodayEpbs.domain r) r f justified K honest q := ⟨R.timed, R.chain.finality, R.chain.tied, R.chain.enough⟩

/-- **The claims about the output hold** from a good start. -/
theorem outputClaims (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) : OutputClaims V B onPayload k c := by
  intro T _ committee slot rank r W f justified K honest q M head G o d R few A
  have := works R
  have G := (start R few).1
  exact moments_shown A.toFit (ruled R) G (led R A G)

/-- **The output recovers.** -/
theorem outputRecovers (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) : OutputRecovers V B onPayload k c := by
  intro T _ committee slot rank r W f justified K honest q M head g H a G o d R some few off hren A
  have := works R
  obtain ⟨j, N, hN⟩ := renewal hren
  have S := setting R some few off hren
  exact moments_again A.toFit S hN hren.good (led R A S.given)

end Consensus.Layers.TodayEpbsQuick

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.TodayEpbsQuick.outputClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.TodayEpbsQuick.outputClaims
/-- info: 'Consensus.Layers.TodayEpbsQuick.outputRecovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.TodayEpbsQuick.outputRecovers
end
