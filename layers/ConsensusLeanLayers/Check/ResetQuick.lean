module
public import ConsensusLeanLayers.Check.QuickStretches
public import ConsensusLeanLayers.Check.ResetToday
public import ConsensusLeanLayers.Optimistic.Reset

public section

/-! # The reset for the level with early confirmation

Not part of the design and not measured.

`Setting.renews` joins the count (`Check/ResetCount.reset_count`), the frame (`Check/ResetFrames`,
`Check/ResetStretch`), the bound on heights (`Check/ResetLow`) and what a stretch gives
(`Check/QuickStretches.Setting.stretches`), for any `Way`. Within `resetSlots` slots a node holds a
lock on a block above height `H`, **or has confirmed one early**. This is not before slot `g`: a
block above `H` is firm only from slot `g` on (`Setting.age`).

**Why the second case.** The proof is by contradiction, and it needs that no chain leaves height
`H + 1` while the chain is not renewed. A chain leaves a height with the vote of a validator that
signed with a lock, and with early confirmation it can sign with a block that it has just confirmed
(`Quick.signs`), before that lock is in its stock. Where the lock is stored then depends on the
writer's limits up to 2 delays later, and on whether new locks move at once (`Way.moved`). So
"nobody holds a lock above `H`" does not exclude such a vote, and "nobody holds one or confirmed
one early" does. An early confirmation above `H` renews the chain as well as a lock does:
`Check/QuickRecovery.Setting.recovered` starts from a firm block above `H`, and a block that was
confirmed early is firm. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Today

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c g H : Nat} {committee : Nat → Set V} {way : Way V B} {dom : V → Nat → Set B}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {q : Quick V B} {e : FinalityRun V B} {z : Nat}

/-- **A healthy run is renewed in time**: by slot `n` a node holds a lock on a block above height `H`, or has confirmed such a block early. What is known of the chain (`S`) may be said
of a record with other votes, such as those of `Record.byAll`. The growth of finality is about the real votes. -/
theorem Ground.renews {rank : B → Nat} {X n : Nat} (S : Ground k c g H committee way dom r f justified K honest q) [works : way.Works k c committee (lim f K) dom q r]
    (W : Votes (wider k c committee way (lim f K) dom q) (lim f K) dom r) (builds : ∀ s p H X, way.ballot.builds s p H X → H ≤ X) (lead : ∀ s p Q, way.leads r s p Q → (p, Q) ∈ r.leaders (s + 1)) (hk : 2 ≤ k) (hc : 2 ≤ c)
    {L₀ F₀ : B → Set (V × Nat × B)} {honest' : Nat → Set V} {enough tested : B → Set V → Prop}
    (rules : ({ f with leaving := L₀, finalizing := F₀ } : Record V B).Rules enough) (tied' : Backed { f with leaving := L₀, finalizing := F₀ } justified K (wayLocks k c committee way dom f K q r).holds r enough)
    (grow : BackedGrowing committee (wayLocks k c committee way dom f K q r) r { f with leaving := L₀, finalizing := F₀ } justified K honest' e enough tested g z)
    (D : Settling rank (wayLocks k c committee way dom f K q r) r f justified K honest' e (way.led r (q.outcome (level k c committee way (lim f K) dom q) r)) g H X n)
    (good : ∀ i, g ≤ i → i ≤ n → (q.outcome (wider k c committee way (lim f K) dom q) r).good i) (hz : 4 * n + 6 ≤ z) (h6 : 6 + e.wait + e.way ≤ 4 * e.timeout) (h8 : 8 + e.wait ≤ 4 * e.timeout)
    (hn : g + resetSlots k X e.timeout ≤ n) :
    ∃ a, g ≤ a ∧ a ≤ n ∧ ∃ v, (∃ Y ∈ (level k c committee way (lim f K) dom q).holds r v a, H < f.height Y) ∨ ∃ x ∈ q.all v a, H < f.height x.block := by
  by_contra hno
  have un : ∀ a ≤ n, ∀ v, ∀ Y ∈ (level k c committee way (lim f K) dom q).holds r v a, f.height Y ≤ H := fun a ha v Y hY => by
    by_contra h
    obtain ⟨j, N, hN⟩ := renewal_of (k := k) (c := c) (committee := committee) (way := way) (Φ := lim f K) (dom := dom) (q := q) (r := r) (f := f) (H := H) ⟨v, Or.inl ⟨Y, hY, by omega⟩⟩
    have := S.age hN.high hN.firm
    have := hN.time
    exact hno ⟨a, by omega, ha, v, Or.inl ⟨Y, hY, by omega⟩⟩
  have un' : ∀ a ≤ n, ∀ v, ∀ x ∈ q.all v a, f.height x.block ≤ H := fun a ha v x hx => by
    by_contra h
    have hq : Quickly q a x.block := (List.mem_append.1 hx).elim (fun h1 => quickly_of (Or.inl rfl) h1 le_rfl) fun h1 => quickly_of (Or.inr rfl) h1 le_rfl
    exact hno ⟨a, S.age (X := x.block) (by omega) (Or.inr hq), ha, v, Or.inr ⟨x, hx, by omega⟩⟩
  have hr := S.runs
  have tied := hr.tied.toBacked (honest_votes hr.enough)
  have hgn : g ≤ n := by omega
  obtain ⟨v₀, hv₀⟩ := grow.counted n hgn hz
  have left : ∀ b h J, justified b = some (h, J) → h < f.height b := fun b h J hJ => (justified_left grow tied' v₀ _ b le_rfl h J hJ).1
  have P := S.passing good left fun i h1 h2 v hv => D.counted i h1 h2 v hv
  have hs : g + settleSlots k + 1 ≤ n := by
    have := resetSlots_eq k X e.timeout
    unfold settleSlots
    omega
  have base : Level r f justified (2 * H) (g + settleSlots k + 1) := P.later (s := g + 1) (by omega) (fun v hv => by
    obtain ⟨b, hb, hh⟩ := D.reached v (P.before (g + 1) 2 4 (by omega) hv)
    exact Or.inl ⟨b, P.stores v _ _ (by omega) hb, by omega⟩) (by omega) hs
  -- nobody signs with a block above `H`, so no chain is above height `H + 1`
  have top : ¬ Level r f justified (2 * H + 4) n := not_level_of_low (fun v _ b hb =>
    low_of_unlocked tied hr.finality (hr.finality.binds S.few) (S.old v₀ ⊥ (hr.tied.genesis _ _)) (z := 4 * n + 4)
      (fun w t T ht hT => by
        rcases hT with (⟨_, Y, hY, hT⟩ | ⟨_, x, hx, hT⟩) | ⟨_, x, hx, hT⟩
        · exact (hr.tied.grows _ _ hT).trans (un _ (by omega) w Y hY)
        · exact (hr.tied.grows _ _ hT).trans (un' _ (by omega) w x hx)
        · exact (hr.tied.grows _ _ hT).trans (un' _ (by omega) w x hx)) _ le_rfl v b hb) ⟨v₀, P.before n 4 6 (by omega) hv₀⟩
  have st := S.stretches (rank := rank) W builds lead hk hc rules tied' grow D good hz h6 h8
  have e0 : stretchRounds 0 = 2 := rfl
  have e1 : stretchRounds 1 = 1 := rfl
  have e2 : stretchRounds 2 = 1 := rfl
  have e3 : stretchRounds 3 = 0 := rfl
  obtain ⟨a, ha, v, Y, hY, hh⟩ := reset_count (A := Level r f justified) (Led := fun i => ∃ p Q, (way.led r (q.outcome (level k c committee way (lim f K) dom q) r)).onlyLeader i p Q)
    (At := fun i h => ∃ p Q, (way.led r (q.outcome (level k c committee way (lim f K) dom q) r)).onlyLeader i p Q ∧ h ≤ f.height Q.block + 1)
    (Raised := fun a => ∃ v, ∃ Y ∈ (level k c committee way (lim f K) dom q).holds r v a, H < f.height Y)
    (g := g) (H := H) (k := settleSlots k) (X := X) (T := e.timeout) (n := n) (S := fun i => stretchSlots k X e.timeout (stretchRounds i))
    (fun i _ => by unfold stretchSlots roundSlots; omega)
    (by rw [e0, e1, e2, e3]; unfold resetSlots at hn; omega)
    base top (fun s h1 h2 => D.led s h1 h2)
    (fun x s s' h1 h2 lo hi i h3 h4 ⟨p, Q, hl⟩ => ⟨p, Q, hl, st.near x s s' h1 h2 lo hi i h3 h4 p Q hl⟩)
    (fun x s s' h1 h2 lo hi i h h3 ⟨p, Q, hl, hh⟩ i' h4 h5 ⟨p', Q', hl'⟩ => ⟨p', Q', hl', by
      have := st.climbs x s s' h1 h2 lo hi i h3 p Q hl i' h4 h5 p' Q' hl'
      omega⟩)
    (fun x s s' h1 h2 lo hi i h h3 h4 h5 ⟨p, Q, hl, hh⟩ => st.locks x s s' h1 h2 lo hi i h3 h4 p Q hl (by omega))
  have := un a ha v Y hY
  omega

/-- **A healthy run is renewed in time, with early confirmation**: the claim for today's walk. -/
theorem renewsInTime {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : Optimistic.RenewsInTime V B k c := by
  intro committee rank r f justified K honest q e g H z X P o n hr some few grow set good hz hX h6 h8 hk hc
  have S : Ground k c g H committee rank r.domain r f justified K honest q := ⟨hr.ruled, given_from hr (fun s => (Set.ncard_pos (Set.toFinite _)).2 (some s)) few, grow.few, set.old⟩
  obtain ⟨a, h1, h2, h3⟩ := S.renews (rank := rank) (L₀ := f.leaving) (F₀ := f.finalizing) (S.given.walk_votes fun v t W hW => hW.2.1) (fun _ _ _ _ h => h.ge) (fun _ _ _ hQ => hQ.1 ▸ rfl) hk hc hr.finality
    (hr.tied.toBacked (honest_votes hr.enough)) (grow.toBacked hr.finality hr.enough) set good hz h6 h8 le_rfl
  exact ⟨a, h1, h2, set.toBefore.mono fun i (h : n < i) => h2.trans_lt h, fun i a b => good i a (by omega), h3⟩

/-- **For any quorum rule**: the chain is that of a run in which everybody voted for what a chain decided. -/
theorem backedRenewsInTime {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : Optimistic.BackedRenewsInTime V B k c := by
  intro committee rank r f justified K honest q e enough tested g H z X P o n hr some few sole grow set good hz hX h6 h8 hk hc
  have : Nonempty V := (some 0).to_type
  have hr' := hr.toRuns
  have S : Ground k c g H committee rank r.domain r (f.byAll justified enough) justified K Set.univ q :=
    ⟨hr'.ruled, given_from hr' (fun s => (Set.ncard_pos (Set.toFinite _)).2 (some s)) few, sole.byAll, set.old⟩
  obtain ⟨a, h1, h2, h3⟩ := S.renews (rank := rank) (L₀ := f.leaving) (F₀ := f.finalizing) (S.given.walk_votes fun v t W hW => hW.2.1) (fun _ _ _ _ h => h.ge) (fun _ _ _ hQ => hQ.1 ▸ rfl) hk hc hr.finality
    hr.tied grow { set with } good hz h6 h8 le_rfl
  exact ⟨a, h1, h2, set.toBefore.mono fun i (h : n < i) => h2.trans_lt h, fun i a b => good i a (by omega), h3⟩

end Consensus.Layers.Optimistic
end
