module
public import ConsensusLeanTest.Layers.Check.EpbsClaims
public import ConsensusLeanTest.Layers.Combined.TodayEpbsMembers

public section

/-! # The payload committee of today's ePBS reports a payload that is out in time

Not part of the design and not measured. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayEpbs
open Chain Epbs Finality Framed Run Relation

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {k c : Nat} {committee : Nat → Set V} {slot rank : B → Nat}
  {r : Run V (Place onPayload)} {W : Mail V B} {f : Record V (Place onPayload)} {justified : Place onPayload → Option (Nat × Place onPayload)}
  {K : V → Nat → Known (Place onPayload)} {honest : Set V} {M : Members V B}

/-- **A member takes the side that has a majority.** -/
theorem weighs_side {v : V} {s : Nat} {S : Look V (Place onPayload)} (hsub : S.resolved ⊆ S.all) (ht : Chain.Tree B) (hs : StrictMono slot) (fits : ∀ x X, (x, X) ∈ S.all → X.Fits slot s)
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

section
variable (R : Runs k c committee slot rank r W f justified K honest)
include R

/-- What all vote for in the slot of a sole honest proposer. -/
theorem all_vote {s p Q a} (hg : (outcome (lev slot rank k c committee f K r W) r W).GoodFrom 0 (s + 1)) (hl : (outcome (lev slot rank k c committee f K r W) r W).onlyLeader s p Q) (hQ : Q.block = ⟨a, .open⟩) :
    (∀ t ≤ s + 1, r.LocksFollowed (lev slot rank k c committee f K r W) t) ∧ ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = ⟨a, .open⟩ := by
  obtain ⟨-, rest, -⟩ := holds_each (lev slot rank k c committee f K r W).toCount (fun _ => (Today.locks (ncards V) committee k c).within (lim f K)) (lev slot rank k c committee f K r W).ballot r k (fun _ _ => True) (fun _ _ _ => trivial)
    R.chain.tree (fun _ => (locks_ok (f := f) (K := K)).1) fun _ => (locks_ok (f := f) (K := K)).2.1
  have foll : ∀ t ≤ s + 1, r.LocksFollowed (lev slot rank k c committee f K r W) t := fun t ht u t' ht' X hX =>
    (facts R).bind R.chain rest (fun i hi => hg i (Nat.zero_le _) (by omega)) ht' X (Or.inl hX)
  exact ⟨foll, fun w hw => (exact_vote R (hg s (Nat.zero_le _) (by omega)) (foll s (by omega)) hl w hw).trans hQ⟩

/-- **The head of a member is the block of a sole honest proposer.** -/
theorem member_head {s p Q a} (hg : (outcome (lev slot rank k c committee f K r W) r W).GoodFrom 0 (s + 1)) (hl : (outcome (lev slot rank k c committee f K r W) r W).onlyLeader s p Q) (hQ : Q.block = ⟨a, .open⟩)
    {v} (hv : v ∈ r.up (s + 1) 2) {H} (hH : Finds slot rank (lim f K) r W (lev slot rank k c committee f K r W) v (s + 1) H) : H = ⟨a, .open⟩ := by
  have h := R.chain
  obtain ⟨foll, all⟩ := all_vote R hg hl hQ
  have hs : r.Good (lev slot rank k c committee f K r W).toCount (s + 1) := hg (s + 1) (Nat.zero_le _) le_rfl
  have hall : (r.outcome (lev slot rank k c committee f K r W)).AllVoteFor (s + 1) ⟨a, .open⟩ := fun w hw => (all w hw).ge
  have tB := tree_of h.tree
  obtain ⟨x, hx⟩ := (counted R).someone _ hs.toOnTime
  have fol : (r.outcome (lev slot rank k c committee f K r W)).AllVoteFor (s + 1) (lim f K v (4 * (s + 1) + 2)).root := fun x hx => (h.climbs v _ (4 * (s + 1 + 1) + 2) (by omega)).trans ((facts R).roots (foll (s + 1) le_rfl) v x hx)
  have hroot : (lim f K v (4 * (s + 1) + 2)).root ≤ ⟨a, .open⟩ := (fol x hx).trans (all x hx).le
  have hm : Majority (ncards V) (s + 1) (r.look v (s + 1) 2 (4 * (s + 1) + 2)).resolved (r.look v (s + 1) 2 (4 * (s + 1) + 2)).all ⟨a, .open⟩ :=
    (counted R).all (s + 1) _ hs.toOnTime hall v hv _ le_rfl fol v 2 _ _ le_rfl (backed_of le_rfl)
  have hslot : slot a = s + 1 := leader_slot R (hg s (Nat.zero_le _) (by omega)) (foll s (by omega)) hl hQ hx
  have below : ∀ u, ∀ t ≤ s + 1, ∀ X ∈ (lev slot rank k c committee f K r W).holds r u t, X ≤ ⟨a, .open⟩ := fun u t ht X hX => (foll (s + 1) le_rfl u t ht X hX x hx).trans (all x hx).le
  have hstop : (⟨a, .open⟩ : Place onPayload) ∈ (lim f K v (4 * (s + 1) + 2)).stop :=
    (lawful R).free v (s + 1 + 1) _ (by omega) _ (all x hx ▸ hs.blocks x hx v hv (hroot.trans (all x hx).ge)) fun u t ht X hX => below u t (by omega) X hX
  have fin : ∀ D ∈ (lim f K v (4 * (s + 1) + 2)).cross, ({Y | Y ≤ D} : Set (Place onPayload)).Finite := fun D hD =>
    (R.tied.knows.finite v _).subset fun Y hY => R.tied.knows.below v _ D (cross_has R hD) Y hY
  obtain ⟨X, hX, h1, h2⟩ := hH
  have hXa : X ≤ ⟨a, .open⟩ := hX.1.elim (fun e => e ▸ hroot) fun h => have ⟨Z, hZ, h3⟩ := binds_held h; h3.trans (below v (s + 1) le_rfl Z hZ)
  have hR : (lim f K v (4 * (s + 1) + 2)).root ≤ X := hX.2 (Or.inl rfl)
  obtain ⟨-, walk⟩ := passes_more look_sub tB R.placed.later (look_fits R) _ (fun _ h => Or.inl h) le_rfl (fun D hp hm => weighs_side look_sub tB R.placed.later (look_fits R) hp hm)
    fin hXa hm (fun D h3 h4 => ⟨hR.trans h3.le, _, hstop, h4⟩) h1 h2
  rcases walk.cases_head with e | ⟨D, hD, -⟩
  · exact e.symm
  · obtain ⟨hp, hb⟩ := from_open' hD.1.1 rfl (fin D hD.1.2.1)
    have := (hD.1.2.2 hstop).elim (side_counts hp).1 fun h => absurd h.2 hp
    rw [show D.block = a from hb, hslot] at this
    exact absurd this (lt_irrefl _)

theorem membersAgree (hM : Reports slot rank (lim f K) r W (lev slot rank k c committee f K r W) M) : MembersAgree (outcome (lev slot rank k c committee f K r W) r W) r M := by
  intro s p Q a hg hl hQ v hv
  obtain ⟨H, hH, h1, h2⟩ := hM.votes s v hv
  obtain rfl := member_head R hg hl hQ (hM.awake s hv).2 hH
  exact ⟨h1, h2⟩

theorem timelyIn (hM : Reports slot rank (lim f K) r W (lev slot rank k c committee f K r W) M) : TimelyIn (lev slot rank k c committee f K r W) r W M := by
  intro s p Q p' Q' a hg hl hl' hQ hW hhas
  have h := R.chain
  refine payloadIn R s p Q p' Q' a hg hl hl' hQ ?_
  have hg' : (outcome (lev slot rank k c committee f K r W) r W).GoodFrom 0 (s + 1) := fun i a b => hg i a (by omega)
  have hs : r.Good (lev slot rank k c committee f K r W).toCount (s + 1) := hg' (s + 1) (Nat.zero_le _) le_rfl
  obtain ⟨foll, all⟩ := all_vote R hg' hl hQ
  obtain ⟨hp, -⟩ := h.proposes (s + 1) p' Q' (hl'.1.1 ▸ rfl)
  have told : ∀ x ∈ M.honest (s + 1), M.tells (s + 1) x = (a, true) := fun x hx =>
    have ⟨h1, h2⟩ := membersAgree R hM s p Q a hg' hl hQ x hx
    Prod.ext h1 (h2.2 (hhas x hx))
  obtain ⟨x, hx⟩ : (M.honest (s + 1)).Nonempty := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt ((Nat.zero_le _).trans_lt hW.1))
  obtain ⟨y, hy⟩ := (counted R).someone _ hs.toOnTime
  have hroot : (lim f K p' (4 * (s + 1) + 3)).root ≤ ⟨a, .paid⟩ := (h.climbs p' _ (4 * (s + 1 + 1) + 2) (by omega)).trans
    ((((facts R).roots (foll (s + 1) le_rfl) p' y hy).trans (all y hy).le).trans (open_le.2 le_rfl))
  have hup := h.before (s + 1) 3 4 (by omega) hp
  have paid : (⟨a, .paid⟩ : Place onPayload) ∈ r.has p' (4 * (s + 1) + 3) := (hs.relay 2 le_rfl (by omega) x (hM.awake s hx).2 p' hup (by omega)).2 _ (hhas x hx) hroot
  have there : ∀ x ∈ M.honest (s + 1), (x, a, true) ∈ W p' (s + 1) 4 := fun x hx => R.keeps (s + 1) 4 (by omega) p' hp 3 (by omega) (told x hx ▸ hW.2 x hx p' hup)
  have only : ∀ x ∈ M.honest (s + 1), ∀ y, (x, y) ∈ W p' (s + 1) 4 → y = (a, true) := fun x hx y hy => ((hM.genuine p' (s + 1) 4 x y hy).2 hx).trans (told x hx)
  unfold ready
  rw [ite_eq_right (by omega)]
  refine ⟨h.stores p' _ _ (by omega) paid, fun h => h.elim, fun _ => ?_⟩
  -- honest members count for the payload, and for the other side only the others
  have hF : ∀ x ∈ favoured (W p' (s + 1) 4) {y | y = (a, true) ↔ False}, x ∉ M.honest (s + 1) := by
    rintro x (⟨y, h1, h2⟩ | ⟨y, z, h1, h2, h3⟩) hx
    · exact h1.1 (only x hx y h2)
    · exact h3 ((only x hx y h1).trans (only x hx z h2).symm)
  have hO : favoured (W p' (s + 1) 4) {y | y = (a, true) ↔ False} ⊆ M.others (s + 1) := fun x hx =>
    have ⟨y, hy⟩ : ∃ y, (x, y) ∈ W p' (s + 1) 4 := hx.elim (fun ⟨y, _, h⟩ => ⟨y, h⟩) fun ⟨y, _, h, _⟩ => ⟨y, h⟩
    (hM.genuine p' (s + 1) 4 x y hy).1.resolve_left (hF x hx)
  exact (Set.ncard_le_ncard hO (Set.toFinite _)).trans_lt (hW.1.trans_le (Set.ncard_le_ncard (fun x hx => ⟨⟨_, there x hx⟩, fun h => hF x h hx⟩) (Set.toFinite _)))

end

theorem memberClaimed (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) : MemberClaims V B onPayload k c :=
  fun _ _ _ _ _ _ _ _ _ _ R hM => ⟨membersAgree R hM, timelyIn R hM⟩

end Consensus.Layers.TodayEpbs
end
