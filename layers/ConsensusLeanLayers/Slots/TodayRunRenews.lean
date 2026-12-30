module
public import ConsensusLeanLayers.Combined.TodayReset
public import ConsensusLeanLayers.Check.NodesTrim
public import ConsensusLeanLayers.Optimistic.Reset
public import ConsensusLeanLayers.Slots.TodayRunGrows
import ConsensusLeanLayers.Check.All
import ConsensusLeanLayers.Check.Backed
import ConsensusLeanLayers.Check.LeaderStops
import ConsensusLeanLayers.Check.NodesPaper
import ConsensusLeanLayers.Check.TodayCallsStep
import ConsensusLeanLayers.Slots.EpbsHeard
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.TodayRunAssumed
import ConsensusLeanLayers.Slots.TodayRunBacked
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunFew
import ConsensusLeanLayers.Slots.TodayRunHeads
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunHealthySlots
import ConsensusLeanLayers.Slots.TodayRunPremises
import ConsensusLeanLayers.Slots.TodayRunSettling
import ConsensusLeanLayers.Framed.Glue
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A healthy run of today's engine meets the conditions of the renewal in time

`settling` puts together what `TodayRunSettling` and `TodayRunPremises` prove one by one. `growing`
(`TodayRunGrows`) gives the other conditions of the claim, `pays` the two on the timeout, and
`by_heal` the room before the heal point. `meets_on` and `meets_off` have all premises of the claims
with and without early confirmation. All this holds for any quorum rule, so also while the validator
set changes. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain Finality Layers.Today

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {A : HealthyAssumptions S}
  {X : (healthyAdvert A).Idx} {gst W till : Time} {s₀ n : Nat} {on : Bool} [Ordered S rho hn]

/-- **The conditions under which a healthy run is renewed** (`Settling`), from the slot when readers are ready to a slot `n` that is over by the heal point. A leader builds on a block where a head may stop: `stop` is from the claims of the level. -/
theorem settling (hsn : s₀ ≤ n) (hnz : time E (4 * n + 6) ≤ till) (hc : Faithful S rho on) (hC : Counted S rho hn till) (hW : 4 * E.ΔAC ≤ W) (h : ServiceRun S rho A X gst s₀ W till) {honest : Set V} {L enough} {o : Outcome V (Name S rho hn)}
    (ht : Framed.Tied (text S rho hn).record (text S rho hn).justified (healthyRun S rho hn A W on).knows L (healthyRun S rho hn A W on).paper honest enough)
    (led : ∀ s, s₀ ≤ s → s + (X.1 : Nat) ≤ n + 1 → ∃ i, s ≤ i ∧ i < s + (X.1 : Nat) ∧ ∃ p Q, o.onlyLeader i p Q)
    (stop : ∀ s p Q, (p, Q) ∈ (healthyRun S rho hn A W on).paper.leaders (s + 1) → Q.parent ∈ (((healthyRun S rho hn A W on).knows p (4 * (s + 1))).limits (text S rho hn).record).stop) :
    ∃ H, Settling (text S rho hn).rank (locksOf on (healthyRun S rho hn A W on)) (healthyRun S rho hn A W on).paper (text S rho hn).record (text S rho hn).justified (healthyRun S rho hn A W on).knows
      (honestBy rho) (votes S rho hn A W on) o s₀ H (X.1 : Nat) n := by
  have hf := engineFollows (hn := hn) hc (c := delays rho (healthyAdvert A).params.catchUp) hW (.inl le_rfl)
  obtain ⟨H, old, top⟩ := reached hc h le_rfl hW ((time_le (by omega)).trans hnz) (textValid (hn := hn) hc).rules (binds hc hC) ht
  exact ⟨H, {
    stayed := fun s _ v hv i hi hs => (Nat.lt_or_ge n i).elim .inr fun hin => .inl (.inl (stayed hc h s v (hv.resolve_right fun h => absurd h.1 (by decide)) i hi hs ((time_le (by omega)).trans hnz)))
    old := old
    reached := top
    pairs := pairs hc _ W 0
    recent := fun _ _ _ _ hX => recent hc hW hf _ _ hX
    agree := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 => agree hc hC h1 h2
    finalized := fun _ _ _ b _ p hp => finalized hc b p hp
    lifts := fun s _ _ p Q hQ _ _ hJ => lifts hc hC hf hQ (stop s p Q hQ) hJ
    counted := fun i hi hin v hv => .inl (counted hc h i hi (by decide) ((time_le (by omega)).trans hnz) v (hv.resolve_right fun h => absurd h.1 (by decide)))
    led := led }⟩

omit [Fintype V] [DecidableEq V] in
/-- **A timeout pays for the count, the turn and the way of a vote**, if it is one final slot spacing long or more. -/
theorem pays (h : A.finalSlots ≤ S.δt) : 6 + A.signGap + ((A.fgDelay : Nat) + A.releaseGap) ≤ 4 * S.δt ∧ 8 + A.signGap ≤ 4 * S.δt := by
  have h2 := A.two_le_fgSlots
  have e : (A.fgDelay : Nat) = 4 * A.fgSlots - 6 := rfl
  change A.fgSlots + (A.releaseGap + A.signGap + 3) / 4 ≤ S.δt at h
  omega

omit [Ordered S rho hn] in
/-- **The renewal is over by the heal point.** -/
theorem room (h : ServiceRun S rho A X gst s₀ W till) (hn' : n ≤ s₀ + resetSlots S.k (X.1 : Nat) S.δt) : time E (4 * n + 6) ≤ healFrom (healthyAdvert A) rho .available X gst := by
  rw [resetSlots_eq] at hn'
  exact (time_le (by omega)).trans (by_heal h (n := 20 * S.k + 32 * (X.1 : Nat) + 16 * S.δt + 38) (by omega))

/-! ## All premises together -/

omit [Fintype V] [DecidableEq V] in
/-- With which locks a node signs does not depend on who the others are. -/
private theorem locks_others [Finite V] {B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {com : Nat → Set V} {rank : B → Nat} {f : Record V B} {K : V → Nat → Framed.Known B} {q : Quick V B} {R : Chain.Run V B} {o : Nat → Set V} :
    Optimistic.signerLocks k c com rank f K q { R with others := o } = Optimistic.signerLocks k c com rank f K q R := by
  have h1 : q.signs (Optimistic.goldilocks k c com rank (fun v t => (K v t).limits f) R.domain q) { R with others := o } = q.signs (Optimistic.goldilocks k c com rank (fun v t => (K v t).limits f) R.domain q) R := by
    unfold Quick.signs Quick.locked Chain.Parts.locked
    rw [show (Optimistic.goldilocks k c com rank (fun v t => (K v t).limits f) R.domain q).holds { R with others := o } = _ from EpbsRun.holds_others]
    rfl
  have h2 : Optimistic.newLocks k c com (fun v t => (K v t).limits f) (.fast k c) twoProposals q { R with others := o } = Optimistic.newLocks k c com (fun v t => (K v t).limits f) (.fast k c) twoProposals q R := by
    funext v j
    unfold Optimistic.newLocks
    dsimp only
    rw [EpbsRun.stock_others]
    rfl
  unfold Optimistic.signerLocks
  dsimp only
  congr 1
  funext v j C
  exact congrArg (fun S => ∃ L ∈ S, C ≤ L.block) (congrFun (congrFun h2 v) j)

omit [Fintype V] [DecidableEq V] in
/-- The trimmed run of nodes, read on paper: only its others differ. -/
private theorem trimmed_runs [Finite V] {B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {com : Nat → Set V} {x : TodayCalls.Text V B} {r : TodayCalls.Run (Optimistic.nodes k c com x)} {finals} {honest : Nat → Set V} {enough : B → Set V → Prop}
    (hk : 2 ≤ k) (hc : 2 ≤ c) (hx : x.Valid enough) (hf : r.Follows) (ha : Optimistic.Assumed r com finals enough) (hb : Optimistic.NodesBacked r com honest enough) :
    let R := { r.paper with others := Optimistic.Link.reached r }
    Optimistic.BackedRuns k c com x.rank R x.record x.justified r.knows enough (Optimistic.writes r) ∧
      (Optimistic.outcome (Optimistic.Link.trim r)).Refines ((Optimistic.writes r).outcome (Optimistic.goldilocks k c com x.rank (fun v t => (r.knows v t).limits x.record) R.domain (Optimistic.writes r)) R) ∧
        (Optimistic.Link.trim r).paper = R := by
  have h := Optimistic.quickNodesRun V B k c com x (Optimistic.Link.trim r) finals honest enough hk hc hx (Optimistic.Link.trim_follows hf) (Optimistic.Link.trim_assumed ha) (Optimistic.Link.trim_backed hb)
  have h1 := h.1
  have h2 := h.2.1
  rw [Optimistic.Link.trim_paper, Optimistic.Link.trim_knows, Optimistic.Link.trim_writes] at h1 h2
  exact ⟨h1, h2, Optimistic.Link.trim_paper⟩

/-- **A healthy run meets every premise of `Optimistic.BackedRenewsInTime`**, with early confirmation. The others are cut down to those whose vote reaches somebody (`trim`), since today's conditions say nothing of slots after the end of the run. -/
theorem meets_on (hsn : s₀ ≤ n) (hc : Faithful S rho true) (hC : Counted S rho hn till) (hW : 4 * E.ΔAC ≤ W) (h : ServiceRun S rho A X gst s₀ W till) (hn' : time E (4 * n + 6) ≤ healFrom (healthyAdvert A) rho .available X gst) :
    let r := healthyRun S rho hn A W true
    let com : Nat → Set V := fun s => ↑((today S rho (delays rho (healthyAdvert A).params.catchUp) W 0).committee s)
    let R := { r.paper with others := Optimistic.Link.reached r }
    let q := Optimistic.writes r
    let P := Optimistic.goldilocks S.k S.c com (text S rho hn).rank (fun v t => (r.knows v t).limits (text S rho hn).record) R.domain q
    Optimistic.BackedRuns S.k S.c com (text S rho hn).rank R (text S rho hn).record (text S rho hn).justified r.knows (counts S rho hn) q ∧ (∀ s, (com s).Nonempty) ∧ Today.FewOthers com R s₀ ∧
      BackedGrowing com (Optimistic.signerLocks S.k S.c com (text S rho hn).rank (text S rho hn).record r.knows q R) R (text S rho hn).record (text S rho hn).justified r.knows (honestBy rho) (votes S rho hn A W true) (counts S rho hn) Reading.tested s₀ (4 * n + 6) ∧
        (q.outcome P R).GoodFrom s₀ n ∧ ∃ H, Settling (text S rho hn).rank (Optimistic.signerLocks S.k S.c com (text S rho hn).rank (text S rho hn).record r.knows q R) R (text S rho hn).record (text S rho hn).justified r.knows
          (honestBy rho) (votes S rho hn A W true) (q.outcome P R) s₀ H (X.1 : Nat) n := by
  intro r com R q P
  have : Nonempty V := Fintype.card_pos_iff.1 hn
  have hV := textValid (hn := hn) hc
  have hf := engineFollows (hn := hn) hc (c := delays rho (healthyAdvert A).params.catchUp) hW (.inl le_rfl)
  have ha := assumed (hn := hn) (c := delays rho (healthyAdvert A).params.catchUp) (η := 0) hc hW
  have hb := nodesBacked (hn := hn) (c := delays rho (healthyAdvert A).params.catchUp) (η := 0) hc hC.faulty hW
  have hk := (params (E := E) S hn).two_le_k
  have hc2 := (params (E := E) S hn).two_le_c
  obtain ⟨runs, ref, trimmed⟩ := trimmed_runs (r := r) hk hc2 hV hf ha hb
  have some : ∀ s, 0 < ((today S rho (delays rho (healthyAdvert A).params.catchUp) W 0).committee s).card := fun s => by
    rw [← committee_size (hn := hn) _ _ _ hc s]
    exact committee_pos
  have good : ∀ i, s₀ ≤ i → i ≤ n → (Optimistic.outcome (Optimistic.Link.trim r)).good i := fun i h1 h2 =>
    Optimistic.Link.trim_good (serviceGood hc hW h h1 ((((time_le (by omega)).trans hn').trans h.reached).trans h.service.within))
  have locks : Optimistic.signerLocks S.k S.c com (text S rho hn).rank (text S rho hn).record r.knows q R = Optimistic.signerLocks S.k S.c com (text S rho hn).rank (text S rho hn).record r.knows q r.paper := locks_others
  have others : ∀ s ≥ s₀, 2 * (R.others s).ncard < (com s).ncard := fun s hs => by
    exact few_reached hc hW (.inl le_rfl) (World.counts_late (half h.service)) some s (h.ready.trans (time_le (Nat.mul_le_mul_left 4 hs)))
  have G := growing (W := W) (hn := hn) hc hC hW h (hn'.trans h.reached)
  rw [locks]
  refine ⟨runs, fun s => Finset.coe_nonempty.2 (Finset.card_pos.1 (some s)), others, { G with members := fun s x hx => G.members s (hx.imp_right fun h => h.1), signing := { G.signing with } }, fun i h1 h2 => ref.good i (good i h1 h2), ?_⟩
  have D := settling (o := q.outcome P R) hsn (hn'.trans h.reached) hc hC hW h (Optimistic.quickNodesRun V (Name S rho hn) S.k S.c com (text S rho hn) r (finals S rho hn) _ _ hk hc2 hV hf ha hb).1.tied.toTied (fun s hs hX => by
      obtain ⟨i, h1, h2, p, Q, h3⟩ := led (W := W) (hn := hn) hc h hV hn' hs hX
      exact ⟨i, h1, h2, p, Q, ref.onlyLeader i p Q (good i (by omega) (by omega)) ((congrArg (·.OnlyLeader i p Q) trimmed).mpr h3)⟩)
    fun s p Q hQ => Optimistic.leader_stops runs.toRuns (fun s => Finset.coe_nonempty.2 (Finset.card_pos.1 (some s))) others (sole hc hC).byAll hQ
  obtain ⟨H, D⟩ := D
  exact ⟨H, { D with }⟩

omit [Fintype V] [DecidableEq V] in
/-- The same trimmed run without early confirmation. -/
private theorem trimmed_off [Finite V] {B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {com : Nat → Set V} {x : TodayCalls.Text V B} {r : TodayCalls.Run (TodayCalls.goldilocks k c com x)} {honest : Nat → Set V} {enough : B → Set V → Prop}
    (hk : 2 ≤ k) (hc : 2 ≤ c) (hx : x.Valid enough) (hf : r.Follows) (hb : r.Backed honest enough) :
    let R := { r.paper with others := Optimistic.Link.reached r }
    Today.BackedRuns k c com x.rank R x.record x.justified r.knows enough ∧
      ∀ i, r.paper.Good r.counting i → (R.outcome (Today.goldilocks k c com x.rank (fun v t => (r.knows v t).limits x.record) R.domain)).good i := by
  have h := TodayCalls.nodesRun V B k c com x (Optimistic.Link.trim r) honest enough hk hc hx (Optimistic.Link.trim_follows hf) (Optimistic.Link.trim_signed hb)
  have h1 := h.1
  have h2 := h.2.1
  rw [Optimistic.Link.trim_paper, Optimistic.Link.trim_knows] at h1 h2
  exact ⟨h1, fun i hi => h2.good i (Optimistic.Link.trim_slot hi)⟩

/-- **And every premise of `Today.BackedRenewsInTime`**, without early confirmation, for the same others. -/
theorem meets_off (hsn : s₀ ≤ n) (hc : Faithful S rho) (hC : Counted S rho hn till) (hW : 4 * E.ΔAC ≤ W) (h : ServiceRun S rho A X gst s₀ W till) (hn' : time E (4 * n + 6) ≤ healFrom (healthyAdvert A) rho .available X gst) :
    let r := healthyRun S rho hn A W
    let com : Nat → Set V := fun s => ↑((today S rho (delays rho (healthyAdvert A).params.catchUp) W 0).committee s)
    let R := { r.paper with others := Optimistic.Link.reached r }
    let P := Today.goldilocks S.k S.c com (text S rho hn).rank (fun v t => (r.knows v t).limits (text S rho hn).record) R.domain
    Today.BackedRuns S.k S.c com (text S rho hn).rank R (text S rho hn).record (text S rho hn).justified r.knows (counts S rho hn) ∧ (∀ s, (com s).Nonempty) ∧ Today.FewOthers com R s₀ ∧ (∀ s v, ∀ Q ∈ R.received s v, Q.parent ⋖ Q.block) ∧
      LockedFirst P R (text S rho hn).record r.knows ∧
        BackedGrowing com (Today.signerLocks S.k S.c com (text S rho hn).rank (text S rho hn).record r.knows R) R (text S rho hn).record (text S rho hn).justified r.knows (honestBy rho) (votes S rho hn A W) (counts S rho hn) Reading.tested s₀ (4 * n + 6) ∧
          (R.outcome P).GoodFrom s₀ n ∧ ∃ H, Settling (text S rho hn).rank (Today.signerLocks S.k S.c com (text S rho hn).rank (text S rho hn).record r.knows R) R (text S rho hn).record (text S rho hn).justified r.knows
            (honestBy rho) (votes S rho hn A W) (R.outcome P) s₀ H (X.1 : Nat) n := by
  intro r com R P
  have hV := textValid (hn := hn) hc
  have hf := engineFollows (hn := hn) hc (c := delays rho (healthyAdvert A).params.catchUp) hW (.inl le_rfl)
  have hb : r.Backed (honestBy rho) (counts S rho hn) := backed hc hC.faulty
  have hk := (params (E := E) S hn).two_le_k
  have hc2 := (params (E := E) S hn).two_le_c
  obtain ⟨runs₀, -⟩ := TodayCalls.nodesRun V (Name S rho hn) S.k S.c com (text S rho hn) r _ _ hk hc2 hV hf hb
  obtain ⟨runs, ref⟩ := trimmed_off hk hc2 hV hf hb
  have some : ∀ s, 0 < ((today S rho (delays rho (healthyAdvert A).params.catchUp) W 0).committee s).card := fun s => by
    rw [← committee_size (hn := hn) _ _ _ hc s]
    exact committee_pos
  have G := growing (W := W) (hn := hn) hc hC hW h (hn'.trans h.reached)
  obtain ⟨H, D⟩ := settling (o := R.outcome P) hsn (hn'.trans h.reached) hc hC hW h runs₀.tied.toTied (fun s hs hX => led (W := W) (hn := hn) hc h hV hn' hs hX)
    fun s p Q hQ => Framed.leader_stops ((todayBacked_ok _ _ _ _ _ _ _ runs₀).stops (binds hc hC)) runs₀.chain (fun _ _ _ _ h => h) hQ
  refine ⟨runs, fun s => Finset.coe_nonempty.2 (Finset.card_pos.1 (some s)), fun s hs => ?_, Optimistic.Link.direct_ok hV fun b hb => direct_parent hc hb, fun v t b hv p hp => ?_, { G with members := fun s x hx => G.members s (hx.imp_right fun h => h.1), signing := { G.signing with } },
    fun i h1 h2 => ref i (serviceGood hc hW h h1 ((((time_le (by omega)).trans hn').trans h.reached).trans h.service.within)), H, { D with }⟩
  · exact few_reached hc hW (.inl le_rfl) (World.counts_late (half h.service)) some s (h.ready.trans (time_le (Nat.mul_le_mul_left 4 hs)))
  · exact TodayCalls.final_first hV hf hk hc2 hb (fun b p hF v t h => let ⟨t', h1, u, i, h2, b', h3, _, h4⟩ := justified_first hc hC.faulty b p hF v t h; ⟨t', h1, u, i, h2, b', h3, h4⟩) hv hp

/-! ## From paper to nodes -/

/-- **A lock that a node holds on paper in slot `a`, it holds 2 delays into this slot**, whoever the others are. -/
theorem node_holds_off {com : Nat → Set V} {k c : Nat} {x : TodayCalls.Text V (Name S rho hn)} {r : TodayCalls.Run (TodayCalls.goldilocks k c com x)} (hf : r.Follows) {o : Nat → Set V} {v : V} {a : Nat} {Y : Name S rho hn}
    (hY : Y ∈ (Today.goldilocks k c com x.rank (fun v t => (r.knows v t).limits x.record) r.paper.domain).holds { r.paper with others := o } v a) :
    ∃ L ∈ (TodayCalls.goldilocks k c com x).keeper.holds (r.within v (4 * a + 2) 0).locks ((4 * a + 2) / 4), L.block = Y := by
  obtain ⟨L, hL, rfl⟩ := hY
  obtain ⟨i, -, h1, h2⟩ := (TodayCalls.kept hf v a).held.ge hL
  exact ⟨L, ⟨i, h1, by omega⟩, rfl⟩

/-- **The same with early confirmation.** -/
theorem node_holds_on {com : Nat → Set V} {k c : Nat} {x : TodayCalls.Text V (Name S rho hn)} {r : TodayCalls.Run (Optimistic.nodes k c com x)} (hf : r.Follows) (hk : 1 ≤ k) {o : Nat → Set V} {v : V} {a : Nat} {Y : Name S rho hn}
    (hY : Y ∈ (Optimistic.goldilocks k c com x.rank (fun v t => (r.knows v t).limits x.record) r.paper.domain (Optimistic.writes r)).holds { r.paper with others := o } v a) :
    ∃ L ∈ (Optimistic.nodes k c com x).keeper.holds (r.within v (4 * a + 2) 0).locks ((4 * a + 2) / 4), L.block = Y := by
  rw [show (Optimistic.goldilocks k c com x.rank (fun v t => (r.knows v t).limits x.record) r.paper.domain (Optimistic.writes r)).holds { r.paper with others := o } = _ from EpbsRun.holds_others] at hY
  obtain ⟨L, hL, rfl⟩ := hY
  obtain ⟨⟨i, h1⟩, h2⟩ := ((Optimistic.Link.fit hf hk v a).rel.all L).1 hL
  exact ⟨L, ⟨i, h1, by omega⟩, rfl⟩

end Consensus.Layers.Slots.TodayRun
end
