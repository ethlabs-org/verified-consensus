module
public import ConsensusLeanTest.Layers.Check.EpbsCore
public import ConsensusLeanTest.Layers.Combined.TodayEpbsMembers

public section

/-! # A slot of today's ePBS in which all vote for one new block, whatever the locks

Not part of the design and not measured. The next proposer builds on the payload of this block if it
has it and the committee says that it came. A member of the committee finds this block. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.TodayEpbs
open Chain Epbs Finality Framed Run Relation

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {slot rank : B → Nat}
  {r : Run V (Place onPayload)} {W : Mail V B} {f : Record V (Place onPayload)} {justified : Place onPayload → Option (Nat × Place onPayload)}
  {K : V → Nat → Known (Place onPayload)} {honest : Set V} {locked : V → (time : Nat) → Place onPayload → Prop} {M : Members V B}

/-- **A member takes the side that has a majority.** -/
theorem weighs_side {v : V} {s : Nat} {S : Look V (Place onPayload)} (hsub : S.resolved ⊆ S.all) (ht : Chain.Tree B) (hs : StrictMono slot) (fits : ∀ x X, (x, X) ∈ S.resolved → X.Fits slot s)
    {D : Place onPayload} (hp : D.payload ≠ .open) (hm : Majority (fun _ A => A.ncard) s S.resolved S.all D) : D.payload = .paid ↔ Weighs slot rank r W v s S D.block := by
  obtain ⟨b, q⟩ := D
  cases q
  · exact absurd rfl hp
  · have h3 := side_most (q' := .missed) hsub ht hs fits (by decide) (by decide) (by decide) hm
    exact ⟨fun _ => ⟨fun _ => Or.inl h3, fun _ => ⟨enough_of (cards V) hm, h3.le⟩⟩, fun _ => rfl⟩
  · have h3 := side_most (q' := .paid) hsub ht hs fits (by decide) (by decide) (by decide) hm
    refine ⟨fun h => (by cases h), fun ⟨h4, h5⟩ => ?_⟩
    by_cases e : slot b + 1 = s
    · exact (h4 e).elim (fun h => absurd h h3.asymm) fun h => absurd h.1 h3.ne'
    · exact absurd (h5 e).2 h3.not_ge

/-- **All voters of the good slot `s` vote for its new block `a`**, and until the next vote nothing else binds a node. -/
structure Agreed (slot rank : B → Nat) (f : Record V (Place onPayload)) (K : V → Nat → Known (Place onPayload)) (r : Run V (Place onPayload)) (W : Mail V B)
    (binds : Run V (Place onPayload) → V → Nat → Look V (Place onPayload) → Set (Place onPayload)) (s : Nat) (a : B) : Prop where
  good : r.Good (Ct slot rank f K r W) s
  new : slot a = s
  votes : ∀ w ∈ r.voters s, r.vote s w = ⟨a, .open⟩
  roots : ∀ v, ∀ t ≤ 4 * s + 6, (lim f K v t).root ≤ ⟨a, .open⟩
  stops : ∀ v, ∀ t ≤ 4 * (s + 1) + 1, ⟨a, .open⟩ ∈ r.has v t → ⟨a, .open⟩ ∈ (lim f K v t).stop
  low : ∀ v ∈ r.up s 4, ∀ X ∈ binds r v s (r.look v s 4 (4 * s + 4)), X ≤ ⟨a, .open⟩

section
variable {binds : Run V (Place onPayload) → V → Nat → Look V (Place onPayload) → Set (Place onPayload)} {vetoes holds : Run V (Place onPayload) → V → Nat → Set (Place onPayload)}
  (R : RunsOf (On slot rank f K r W binds vetoes holds) locked slot rank r W f justified K honest) {s : Nat} {a : B} (A : Agreed slot rank f K r W binds s a)
include R A

theorem Agreed.majority {v d} (hv : v ∈ r.up s d) (h2 : 2 ≤ d) (h6 : d ≤ 6) : Majority (ncards V) s (r.look v s d (4 * s + d)).resolved (r.look v s d (4 * s + d)).all (⟨a, .open⟩ : Place onPayload) :=
  (countingWorks V _ (On slot rank f K r W binds vetoes holds) r (cards V) R.chain).all s _ A.good.toOnTime (fun x hx => (A.votes x hx).ge) v (R.chain.before s 2 d h2 hv) (4 * s + d) (by omega)
    (fun x hx => (A.roots v _ (by omega)).trans (A.votes x hx).ge) v d _ _ (resolved_mono R.chain hv h2 h6 le_rfl) (backed_of le_rfl)
theorem Agreed.stop {v d} (hv : v ∈ r.up s d) (h2 : 2 ≤ d) (h5 : d ≤ 5) : (⟨a, .open⟩ : Place onPayload) ∈ (lim f K v (4 * s + d)).stop := by
  obtain ⟨y, Y, hY, hYa⟩ := voter (cards V) (A.majority R hv h2 (by omega))
  exact A.stops v _ (by omega) (R.tied.knows.below v _ Y hY.2.1 _ hYa)

/-- **The next proposer builds on the payload**, if it is ready for it. -/
theorem Agreed.payload {p Q} (hl : r.OnlyLeader s p Q) (hready : ready r W p s (4 * s + 4) a) : Q.parent = ⟨a, .paid⟩ := by
  have h := R.chain
  obtain ⟨hp, hlt, hD, H, hH, hbd⟩ := h.proposes s p Q (hl.1 ▸ rfl)
  replace hbd : Q.parent = H := hbd
  rw [hD] at hH
  set S := r.look p s 4 (4 * s + 4) with hS
  have hm := A.majority R hp (by omega) (by omega)
  have hstop := A.stop R hp (by omega) (by omega)
  have hside : ∀ {q}, (⟨a, q⟩ : Place onPayload) ∈ r.has p (4 * s + 4) → (⟨a, q⟩ : Place onPayload) ∈ (lim f K p (4 * s + 4)).stop := fun hq => same_stop R hstop (open_le.2 le_rfl) rfl hq
  have cross : ∀ {X}, X ∈ (lim f K p (4 * s + 4)).stop → X ∈ (lim f K p (4 * s + 4)).cross := fun hX => ⟨hX.2.1, _, hX, le_rfl⟩
  have hready' : (⟨a, .paid⟩ : Place onPayload) ∈ r.has p (4 * s + 4) := by
    unfold ready at hready; rw [ite_eq_right (by omega)] at hready; exact hready.1
  have hmissed := hside (R.placed.missed p _ a (R.tied.same p _ ▸ hstop.1))
  obtain ⟨X, hX, h1, h2⟩ := hH
  have e1 : forHead (lim f K) (domain r) p s S.time = lim f K p (4 * s + 4) := forHead_propose
  have hXa : X ≤ ⟨a, .open⟩ := hX.1.elim (fun e => by rw [e, e1]; exact hstop.2.1) (A.low p hp X)
  have hR : (lim f K p (4 * s + 4)).root ≤ X := by have := hX.2 (Or.inl rfl); rwa [e1] at this
  obtain ⟨-, walk⟩ := strong_all (Strong.majority look_sub h.tree) look_sub R.placed.later (look_fits R) (below_finite R) hXa hm (fun D h3 h4 => by rw [e1]; exact ⟨hR.trans h3.le, _, hstop, h4⟩) h1 h2
  have hle : slot a ≤ s := A.new.le
  rw [hbd]
  rcases walk.cases_head with e | ⟨D, hD, walk⟩
  · have : (⟨a, .missed⟩ : Place onPayload) ∈ (Go slot rank f K r W p s S).children H := ⟨by rw [← e]; exact open_cover (by decide), (congrArg Limits.cross e1).ge (cross hmissed), fun _ => (side_counts (by simp)).2 (Nat.lt_succ_of_le hle)⟩
    exact absurd (h2 ▸ this : _ ∈ (∅ : Set _)) (Set.notMem_empty _)
  obtain ⟨hp1, hb1⟩ := from_open' hD.1.1 rfl (below_finite R D hD.1.2.1)
  replace hb1 : D.block = a := hb1
  have hset : Settles slot rank (ready r W) p s S D.block := by rw [hb1]; exact ⟨fun _ => hready, fun h => absurd A.new h⟩
  have hDp : D.payload = .paid := (side_iff hD hp1 (by rw [e1, hb1]; exact cross hmissed) (fun _ => by rw [e1, hb1]; exact cross (hside hready')) (by rw [e1]; exact hstop)).2 hset
  have eD : D = ⟨a, .paid⟩ := Place.ext hb1 hDp
  rcases walk.cases_head with e | ⟨E, hE, -⟩
  · exact e.symm.trans eD
  · have hlt : D.block < E.block := (block_le hE.1.1.1.le).lt_of_ne fun e => (same_block hE.1.1.1.le e).elim hp1 hE.1.1.1.ne
    have hEc := hE.1.2.1
    rw [e1] at hEc
    rcases R.placed.start p _ E (cross_has R hEc) with h3 | h3
    · exact absurd (h3 ▸ hlt) not_lt_bot
    · have := R.placed.later hlt
      rw [hb1, A.new] at this
      omega

/-- **A member finds the block.** -/
theorem Agreed.member {locks : V → Nat → Look V (Place onPayload) → Set (Place onPayload)} {v} (hl : ∀ S, ∀ X ∈ locks v s S, X ≤ ⟨a, .open⟩) (hv : v ∈ r.up s 2) {H} (hH : Finds slot rank (lim f K) r W locks v s H) : H = ⟨a, .open⟩ := by
  have h := R.chain
  have hm := A.majority R hv le_rfl (by omega)
  have hstop := A.stop R hv le_rfl (by omega)
  have fin : ∀ D ∈ (lim f K v (4 * s + 2)).cross, ({Y | Y ≤ D} : Set (Place onPayload)).Finite := fun D hD =>
    (R.tied.knows.finite v _).subset fun Y hY => R.tied.knows.below v _ D (cross_has R hD) Y hY
  obtain ⟨X, hX, h1, h2⟩ := hH
  have hXa : X ≤ ⟨a, .open⟩ := hX.1.elim (fun e => e ▸ hstop.2.1) (hl _ X)
  have hR : (lim f K v (4 * s + 2)).root ≤ X := hX.2 (Or.inl rfl)
  obtain ⟨-, walk⟩ := passes_more look_sub (tree_of h.tree) R.placed.later (look_fits R) _ (fun _ h => Or.inl h) le_rfl (fun D hp hm => weighs_side look_sub (tree_of h.tree) R.placed.later (look_fits R) hp hm)
    fin hXa hm (fun D h3 h4 => ⟨hR.trans h3.le, _, hstop, h4⟩) h1 h2
  rcases walk.cases_head with e | ⟨D, hD, -⟩
  · exact e.symm
  · obtain ⟨hp, hb⟩ := from_open' hD.1.1 rfl (fin D hD.1.2.1)
    have := (hD.1.2.2 hstop).elim (side_counts hp).1 fun h => absurd h.2 hp
    rw [show D.block = a from hb, A.new] at this
    exact absurd this (lt_irrefl _)

/-- So members vote on this block. -/
theorem Agreed.tells {locks : V → Nat → Look V (Place onPayload) → Set (Place onPayload)} (hl : ∀ v S, ∀ X ∈ locks v s S, X ≤ ⟨a, .open⟩) (hM : Reports slot rank (lim f K) r W locks M) (h0 : 0 < s) : ∀ v ∈ M.honest s, (M.tells s v).1 = a ∧ ((M.tells s v).2 = true ↔ ⟨a, .paid⟩ ∈ r.has v (4 * s + 2)) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  intro v hv
  obtain ⟨H, hH, h1, h2⟩ := hM.votes n v hv
  obtain rfl := A.member R (hl v) (hM.awake n hv).2 hH
  exact ⟨h1, h2⟩

/-- **The next proposer is ready for a payload that its committee saw in time.** -/
theorem Agreed.ready {locks : V → Nat → Look V (Place onPayload) → Set (Place onPayload)} (hl : ∀ v S, ∀ X ∈ locks v s S, X ≤ ⟨a, .open⟩) (hM : Reports slot rank (lim f K) r W locks M) (h0 : 0 < s) {p} (hp : p ∈ r.up s 4) (hW : Works r W M s)
    (hhas : ∀ v ∈ M.honest s, ⟨a, .paid⟩ ∈ r.has v (4 * s + 2)) : TodayEpbs.ready r W p s (4 * s + 4) a := by
  have h := R.chain
  have hawake : ∀ x ∈ M.honest s, x ∈ r.up s 2 := fun x hx => by
    obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
    exact (hM.awake n hx).2
  have told : ∀ x ∈ M.honest s, M.tells s x = (a, true) := fun x hx =>
    have ⟨h1, h2⟩ := A.tells R hl hM h0 x hx
    Prod.ext h1 (h2.2 (hhas x hx))
  obtain ⟨x, hx⟩ : (M.honest s).Nonempty := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt ((Nat.zero_le _).trans_lt hW.1))
  have hroot : (lim f K p (4 * s + 3)).root ≤ ⟨a, .paid⟩ := (A.roots p _ (by omega)).trans (open_le.2 le_rfl)
  have hup := h.before s 3 4 (by omega) hp
  have paid : (⟨a, .paid⟩ : Place onPayload) ∈ r.has p (4 * s + 3) := (A.good.relay 2 le_rfl (by omega) x (hawake x hx) p hup (by omega)).2 _ (hhas x hx) hroot
  have there : ∀ x ∈ M.honest s, (x, a, true) ∈ W p s 4 := fun x hx => R.keeps s 4 (by omega) p hp 3 (by omega) (told x hx ▸ hW.2 x hx p hup)
  have only : ∀ x ∈ M.honest s, ∀ y, (x, y) ∈ W p s 4 → y = (a, true) := fun x hx y hy => ((hM.genuine p s 4 x y hy).2 hx).trans (told x hx)
  unfold TodayEpbs.ready
  rw [ite_eq_right (by omega)]
  refine ⟨h.stores p _ _ (by omega) paid, fun h => h.elim, fun _ => ?_⟩
  -- honest members count for the payload, and for the other side only the others
  have hF : ∀ x ∈ favoured (W p s 4) {y | y = (a, true) ↔ False}, x ∉ M.honest s := by
    rintro x (⟨y, h1, h2⟩ | ⟨y, z, h1, h2, h3⟩) hx
    · exact h1.1 (only x hx y h2)
    · exact h3 ((only x hx y h1).trans (only x hx z h2).symm)
  have hO : favoured (W p s 4) {y | y = (a, true) ↔ False} ⊆ M.others s := fun x hx =>
    have ⟨y, hy⟩ : ∃ y, (x, y) ∈ W p s 4 := hx.elim (fun ⟨y, _, h⟩ => ⟨y, h⟩) fun ⟨y, _, h, _⟩ => ⟨y, h⟩
    (hM.genuine p s 4 x y hy).1.resolve_left (hF x hx)
  exact (Set.ncard_le_ncard hO (Set.toFinite _)).trans_lt (hW.1.trans_le (Set.ncard_le_ncard (fun x hx => ⟨⟨_, there x hx⟩, fun h => hF x h hx⟩) (Set.toFinite _)))
end

end Consensus.Layers.TodayEpbs
end
