module
public import ConsensusLeanTest.Layers.Check.EpbsRun

public section

/-! # A run of today's ePBS in which a second block of a slot changes a vote

Not part of the design and not measured. Nodes 0 and 1 are honest and vote. Block 1 is proposed in
slot 1, and its payload comes. In slot 2 all receive block 2, which is on this payload, and also
get another block that they cannot take. The payload committee of slot 1 votes as in `split` of
`Check/EpbsRun`, so the voters go on without the payload. Nothing is proposed from slot 3 on. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayEpbs.Second
open Chain Epbs Finality Framed Run Relation TodayEpbs Turns

/-- The vote of slot `s`. -/
@[expose] def pick (s : Nat) : Pl := if s ≤ 1 then top s else ⟨1, .missed⟩
/-- The head of a voter in slot `s + 1`. -/
@[expose] def hd (s : Nat) : Pl := if s = 0 then ⟨0, .missed⟩ else ⟨1, .missed⟩
@[expose] def Vt (s : Nat) : Votes N4 Pl := {x | x.1 ∈ half ∧ x.2 = pick s}
@[expose] def Hs (t : Nat) : Set Pl := {X ∈ Has t | X.block ≤ 2}
/-- Block 2 is on the payload of block 1. -/
@[expose] def offer (s : Nat) : Proposal N4 Pl := ⟨top (s + 1), side s, full (Vt s) (4 * s + 4)⟩

open Classical in
@[expose] noncomputable def two : Run N4 Pl where
  voters _ := half
  others _ := ∅
  up _ _ := half
  vote s _ := pick s
  seen _ s _ := Vt s
  has _ t := Hs t
  root _ _ := ⊥
  early _ := ∅
  result v s := if v ∈ half then some (pick s) else none
  received s _ := {Q | 1 ≤ s ∧ s ≤ 2 ∧ Q = offer (s - 1)}
  leaders s := {x | s = 1 ∧ x = (0, offer 0)}
/-- From slot 2 on nobody has heard of one block only. -/
@[expose] def mail : Mail N4 Nat := ⟨split, fun _ t => t < 9⟩
@[expose] def Kn (_ : N4) (t : Nat) : Known Pl := ⟨Hs t, ⊥, none⟩
noncomputable abbrev G : Parts N4 Pl := lev id id 2 2 com record Kn two mail

/-! ## Blocks and votes -/

theorem came_one : Came 1 := by decide
theorem side_one : side 1 = ⟨1, .paid⟩ := Place.ext rfl ((side_paid 1).2 came_one)
theorem side_zero : side 0 = ⟨0, .missed⟩ := rfl
theorem pick_low {s} (h : s ≤ 1) : pick s = top s := ite_eq_left h
theorem pick_high {s} (h : 2 ≤ s) : pick s = ⟨1, .missed⟩ := ite_eq_right (by omega)
theorem hd_high {s} (h : 1 ≤ s) : hd s = ⟨1, .missed⟩ := ite_eq_right (by omega)
theorem pick_hd (s) : pick s ≤ hd s := by
  rcases Nat.lt_trichotomy s 1 with h | rfl | h
  · obtain rfl : s = 0 := by omega
    exact open_le.2 le_rfl
  · exact open_le.2 le_rfl
  · rw [pick_high h, hd_high (by omega)]
theorem hd_next (s) : hd s ≤ pick (s + 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | h
  · exact (side_top 0).le
  · rw [pick_high (by omega), hd_high h]
theorem pick_mono {i j : Nat} (h : i ≤ j) : pick i ≤ pick j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((pick_hd _).trans (hd_next _))

theorem hs_mono {t t' : Nat} (h : t ≤ t') : Hs t ⊆ Hs t' := fun _ h1 => ⟨has_mono h h1.1, h1.2⟩
theorem hs_below {t : Nat} : ∀ b ∈ Hs t, ∀ a ≤ b, a ∈ Hs t := fun b h a hab => ⟨has_below b h.1 a hab, (block_le hab).trans h.2⟩
theorem hs_finite (t : Nat) : (Hs t).Finite := (has_finite t).subset fun _ h => h.1
theorem hs_top {s t : Nat} (h : s = 0 ∨ 4 * s < t) (h2 : s ≤ 2) : top s ∈ Hs t := ⟨has_top h, h2⟩
theorem hs_hd {s t : Nat} (h : 4 * s + 1 ≤ t) : hd s ∈ Hs t := by
  unfold hd
  split
  · exact ⟨⟨Or.inl rfl, fun h => by cases h⟩, by simp⟩
  · exact ⟨⟨Or.inr (by change 4 * 1 < t; omega), fun h => by cases h⟩, by simp⟩
theorem hs_pick {s t : Nat} (h : 4 * s + 1 ≤ t) : pick s ∈ Hs t := hs_below _ (hs_hd h) _ (pick_hd s)
theorem hs_paid {t : Nat} (h : 6 ≤ t) : (⟨1, .paid⟩ : Pl) ∈ Hs t := ⟨⟨Or.inr (by change 4 * 1 < t; omega), fun _ => ⟨came_one, h⟩⟩, by simp⟩

theorem fits (s) : (pick s).Fits id s := by
  unfold pick
  split
  · exact ⟨le_rfl, by simp⟩
  · exact ⟨by change 1 ≤ s; omega, by simp; omega⟩
theorem heard_all (s) : heard (Vt s) = half := Set.ext fun _ => ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨pick s, h, rfl⟩⟩
theorem twice_none (s) : votedTwice (Vt s) = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h1, h2, h3⟩ => h3 (h1.2.trans h2.2.symm)
theorem support_eq (s) (C : Pl) : support (Vt s) (Vt s) C = {v | v ∈ half ∧ C ≤ pick s} :=
  Set.ext fun _ => ⟨fun ⟨⟨_, h1, h2⟩, _⟩ => ⟨h1.1, h2.trans (le_of_eq h1.2)⟩, fun h => ⟨⟨pick s, ⟨h.1, rfl⟩, h.2⟩, fun _ _ h1 h2 => h1.2.trans h2.2.symm⟩⟩
theorem maj_iff (s) (C : Pl) : Majority (ncards N4) s (Vt s) (Vt s) C ↔ C ≤ pick s := by
  have := size_pos fair_split.zero
  unfold Majority ncards
  rw [heard_all, support_eq]
  by_cases h : C ≤ pick s
  · simp only [h, and_true, Set.ofPred_mem_eq, iff_true]; omega
  · simp [h]

theorem look_eq (v s d t) (hd : 1 ≤ d) : two.look v s d t = full (Vt s) t :=
  congrArg (fun S => (⟨Vt s, S, t⟩ : Look N4 Pl)) (Set.ext fun x => ⟨fun h => h.1, fun hx => ⟨hx, by rw [show x.2 = pick s from hx.2]; exact hs_pick (by omega), bot_le⟩⟩)
theorem view_eq (v s) : two.view (taking mail.lone) v s = full (Vt s) (4 * s + 5) := by
  have sub : Prod.snd '' two.taken (taking mail.lone) v s ⊆ Vt s := by
    rintro _ ⟨x, ⟨-, -, h⟩, rfl⟩
    exact h.elim id fun h => absurd h (by rw [show two.seen v s 5 = Vt s from rfl, twice_none]; exact id)
  unfold Run.view
  rw [look_eq v s _ _ (by omega)]
  exact congrArg₂ (fun S S' => (⟨S, S', 4 * s + 5⟩ : Look N4 Pl)) (Set.union_eq_self_of_subset_right sub)
    (Set.union_eq_self_of_subset_right ((Set.image_mono fun _ h => h.1).trans sub))

/-! ## Limits, locks and what a voter settles -/

theorem stop_eq (v t) : (lim record Kn v t).stop = Hs t :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, bot_le, Or.inl fun _ _ => le_rfl⟩⟩
theorem stops {v s} {X : Pl} {t : Nat} (h : X ∈ Hs t) (hd : X ∈ domain two v s) : X ∈ (forHead (lim record Kn) (domain two) v s t).stop := by
  unfold forHead
  split
  · exact ⟨stop_eq v t ▸ h, fun _ => hd⟩
  · exact stop_eq v t ▸ h
theorem crosses {v s} {X Y : Pl} {t : Nat} (h : X ∈ Hs t) (hd : X ∈ domain two v s) (hY : Y ≤ X) : Y ∈ (forHead (lim record Kn) (domain two) v s t).cross :=
  ⟨by rw [forHead_root]; exact bot_le, X, stops h hd, hY⟩
theorem cross_in {v s} {X : Pl} {t : Nat} (h : X ∈ (forHead (lim record Kn) (domain two) v s t).cross) : X ∈ Hs t :=
  have ⟨_, Y, hY, hX⟩ := forHead_sub h
  hs_below Y hY.1 X hX
theorem hd_domain (v s) : hd s ∈ domain two v s := Or.inl ⟨hs_hd (by omega), Or.inl (hs_hd (by omega))⟩

open Classical in
/-- Locks lie below earlier results. -/
theorem locks_low {v s} {X : Pl} (h : X ∈ two.mayBind G v s) : X ≤ pick s := by
  obtain ⟨-, rest, -⟩ := holds_each G.toCount (fun _ => (Today.locks (ncards N4) com 2 2).within (lim record Kn)) G.ballot two 2 (fun _ _ => True) (fun _ _ _ => trivial)
    ptree (fun _ => (locks_ok (f := record) (K := Kn)).1) fun _ => (locks_ok (f := record) (K := Kn)).2.1
  rcases rest v s X h with rfl | ⟨j, hj, u, Y, hY, hX⟩
  · exact bot_le
  · obtain rfl : pick j = Y := by change (if u ∈ half then some (pick j) else none) = some Y at hY; split at hY; exacts [Option.some.inj hY, by cases hY]
    exact hX.trans (pick_mono hj.le)

/-- No voter goes on with a payload. -/
theorem not_settled (v) {s t : Nat} (hs : s ≤ 1) (ht : s = 1 → t = 4 * s + 5) (S : Look N4 Pl) (e : S.time = t) : ¬ Settles id id (ready two mail) v s S s := by
  rintro ⟨h, -⟩
  have h1 : ready two mail v s S.time s := h rfl
  rw [e] at h1
  unfold ready at h1
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · split at h1
    · rcases h1.1 with ⟨-, Q, h2, h3⟩ | h2
      · have h2 : Q ∈ two.received (0 + 1) v := by rw [h2]; rfl
        obtain ⟨-, -, rfl⟩ := h2
        exact absurd ((has_below (t := 5) _ (has_top (s := 1) (by omega)) _ h3).2 rfl).1 (by decide)
      · exact absurd (h2.1.2 rfl).1 (by decide)
    · exact absurd (h1.1.1.2 rfl).1 (by decide)
  · rw [ite_eq_left (ht rfl)] at h1
    have nb : ¬ bound two mail v 1 1 := fun h => absurd (show 4 * 1 + 5 < 9 from h.1) (by omega)
    rw [eq_false nb] at h1
    exact not_said (v := v) came_one h1.2

/-! ## The head -/

theorem head (v s) {t : Nat} (h4 : 4 * s + 4 ≤ t) (h5 : s ≠ 0 → t = 4 * s + 5) : two.Head G v s (full (Vt s) t) (hd s) := by
  set g := Go id id record Kn two mail v s (full (Vt s) t) with hg
  have cr : g.cross = (forHead (lim record Kn) (domain two) v s t).cross := rfl
  have sD : hd s ∈ Hs t := hs_hd (by omega)
  have ft : ∀ (x : N4) X, (x, X) ∈ Vt s → X.Fits id s := fun x X hX => by rw [show X = pick s from hX.2]; exact fits s
  have fin : ∀ D ∈ g.cross, ({Y | Y ≤ D} : Set Pl).Finite := fun D hD => (hs_finite t).subset fun Y hY => hs_below D (cross_in (cr ▸ hD)) Y hY
  have low : ∀ X ∈ insert (forHead (lim record Kn) (domain two) v s t).root (G.binds two v s (full (Vt s) t)), X ≤ pick s := by
    rintro X (rfl | hX)
    · rw [forHead_root]; exact bot_le
    · exact locks_low (Or.inr (Or.inl ⟨_, hX⟩))
  obtain ⟨X, hX⟩ := greatest ((((hs_finite (4 * s + 1)).subset fun Y (hY : Y ≤ pick s) => hs_below _ (hs_pick le_rfl) Y hY)).subset low) ⟨_, Or.inl rfl⟩ fun X hX Y hY => ptree X Y _ (low X hX) (low Y hY)
  have fcross : g.cross.Finite := (hs_finite t).subset fun D hD => cross_in (cr ▸ hD)
  obtain ⟨H, h1, h2⟩ := ends (g := g) fcross (tells (fun _ _ h => h) fin) X
  obtain ⟨h3, -⟩ := passes_all (S := full (Vt s) t) (le_refl _) (fun a b _ _ _ => le_total a b) (fun _ _ h => h) ft fin (low X hX.1) ((maj_iff s _).2 le_rfl) (fun D _ hD => crosses sD (hd_domain v s) (hD.trans (pick_hd s))) h1 h2
  have hp : (hd s).payload = .missed := by unfold hd; split <;> rfl
  refine ⟨X, hX, ?_, ?_⟩
  · by_cases hs : s ≤ 1
    · have e : hd s = ⟨s, .missed⟩ := by obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
                                         all_goals rfl
      rw [pick_low hs] at h3
      refine h3.tail ⟨⟨by rw [e]; exact open_cover (by decide), crosses sD (hd_domain v s) le_rfl, fun _ => (side_counts (by rw [hp]; decide)).2 (by rw [e]; exact Nat.lt_succ_self s)⟩, fun D hD hne => Or.inl ?_⟩
      obtain ⟨h6, h7⟩ := from_open' hD.1 rfl (fin D hD.2.1)
      have ns : ¬ Settles id id (ready two mail) v s (full (Vt s) t) s := not_settled v hs (fun h => h5 (by omega)) _ rfl
      have hb : (hd s).block = s := by rw [e]
      exact other_side (by rw [hp]; decide) h6 (h7.trans hb.symm) hne (by rw [hp, hb]; exact ⟨fun h => (by cases h), fun h => absurd h ns⟩)
    · rwa [hd_high (by omega), ← pick_high (s := s) (by omega)]
  · refine Set.eq_empty_iff_forall_notMem.2 fun D ⟨h6, h7, h8⟩ => ?_
    have h8 := h8 (stops sD (hd_domain v s))
    have hp : D.payload = .open := by
      by_contra h; have := (is_open (from_open h6 h)).2; rw [hp] at this; cases this
    have h8 := (open_counts hp).1 h8
    have hle : ¬ D ≤ pick s := fun h => absurd ((pick_hd s).trans_lt h6.1) h.not_gt
    change (heard (Vt s)).ncard < 2 * (votedTwice (Vt s) ∪ support (Vt s) (Vt s) D).ncard at h8
    rw [twice_none, support_eq] at h8
    simp [hle] at h8

theorem open_mem (v) : offer 0 ∈ two.open G v 0 :=
  ⟨⟨le_rfl, by omega, rfl⟩, crosses (hs_top (by omega) (by omega)) (Or.inl ⟨hs_top (by omega) (by omega), Or.inr ⟨offer 0, ⟨le_rfl, by omega, rfl⟩, le_rfl⟩⟩) le_rfl⟩

open Classical in
theorem follows : two.Follows G where
  tree := ptree
  start _ _ := rfl
  genuine _ _ _ _ _ h := ⟨Or.inl h.1, fun _ => h.2⟩
  before _ _ _ _ := le_rfl
  keeps _ _ _ _ _ _ _ := le_rfl
  stores _ _ _ h := hs_mono h
  roots _ _ := rfl
  climbs _ _ _ _ := le_rfl
  joined _ := le_rfl
  results s v hv C := by
    rw [look_eq v s 2 _ (by omega)]
    change (∃ D, C ≤ D ∧ _ ∧ Majority (ncards N4) s (Vt s) (Vt s) D) ↔ ∃ R, (if v ∈ half then some (pick s) else none) = some R ∧ C ≤ R
    rw [ite_eq_left (show v ∈ half from hv)]
    simp only [maj_iff]
    exact ⟨fun ⟨D, h1, _, h2⟩ => ⟨_, rfl, h1.trans h2⟩, fun ⟨R, h1, h2⟩ => ⟨pick s, (Option.some.inj h1) ▸ h2, bot_le, le_rfl⟩⟩
  asleep _ _ h := ite_eq_right h
  onParent s v Q hQ := by
    obtain ⟨h1, h2, rfl⟩ := hQ
    refine ⟨side_top _, ?_⟩
    rw [show (offer (s - 1)).block = top s from congrArg top (by omega : s - 1 + 1 = s)]
    exact hs_top (by omega) h2
  votes s v _ := by
    refine ⟨hd s, ?_, ?_, fun h => h.elim⟩
    · rw [show two.view G.ballot v s = two.view (taking mail.lone) v s from rfl, view_eq]
      exact head v s (by omega) fun _ => rfl
    · rcases Nat.eq_zero_or_pos s with rfl | hs
      · exact Or.inl ⟨offer 0, open_mem v, rfl, rfl⟩
      · refine Or.inr ⟨fun Q hQ => ?_, hd s, ⟨rfl, fun _ h => h.le⟩, ?_⟩
        · obtain ⟨⟨h1, h2, rfl⟩, -⟩ := hQ
          obtain rfl : s = 1 := by omega
          change side 1 ≠ hd 1
          rw [side_one, hd_high le_rfl]
          exact fun h => by cases congrArg Place.payload h
        · change ReflTransGen _ _ (pick (s + 1)) ∧ _
          rw [pick_high (by omega), hd_high hs]
          refine ⟨.refl, Set.eq_empty_iff_forall_notMem.2 fun D ⟨h6, h7, _⟩ => ?_⟩
          exact absurd (is_open (from_open h6 h7.2)).2 (by change ¬ (pick (s + 1)).payload = _; rw [pick_high (by omega)]; decide)
  proposes s p Q h := by
    obtain ⟨h1, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain rfl : s = 0 := by omega
    exact ⟨fair_split.zero, side_top 0, (look_eq _ _ _ _ (by omega)).symm, hd 0, head _ 0 le_rfl fun h => absurd rfl h, rfl⟩

theorem good (s) : two.Good G.toCount s where
  arrive _ hx _ _ := ⟨hx, rfl⟩
  blocks _ _ _ _ _ := hs_pick (by omega)
  majority := by change (∅ : Set N4).ncard < half.ncard; rw [Set.ncard_empty]; exact size_pos fair_split.zero
  relay _ _ _ _ _ _ _ _ := ⟨backed_of le_rfl, fun _ h _ => hs_mono (by omega) h⟩
  earlier i _ _ _ _ _ _ := hs_pick (by omega)
  proposal x hx _ _ _ _ := by
    obtain ⟨h1, rfl⟩ := hx
    obtain rfl : s = 0 := by omega
    exact ⟨le_rfl, by omega, rfl⟩

theorem runs : Runs 2 2 com id id two mail record (fun _ => none) Kn half where
  ranks := fun _ _ h => h
  chain := follows
  placed := {
    genesis := rfl
    later := fun _ _ h => h
    proposal := fun s v Q hQ => by obtain ⟨h1, -, rfl⟩ := hQ; exact ⟨by change s - 1 + 1 = s; omega, rfl⟩
    start := fun _ _ X hX => hX.1.1
    missed := fun _ _ b hb => ⟨⟨hb.1.1, fun h => by cases h⟩, hb.2⟩
    fits := fun _ s _ _ X hX => by rw [show X = pick s from hX.2]; exact fits s
    listed := fun s _ Q hQ _ X hX => by obtain ⟨-, -, rfl⟩ := hQ; rw [show X = pick s from hX.2]; exact fits s
    height := fun _ => rfl
    justified := fun _ _ _ h => by cases h
    leaving := fun _ _ _ _ h => h.elim }
  keeps s d' _ v _ d hd := fair_split.keeps v s d d' hd
  finality := ⟨ptree, fun _ _ h1 h2 => absurd h2 (by change ¬ _ < 0; omega), fun _ _ _ h => by cases h⟩
  tied := {
    grows := fun _ _ _ => le_rfl
    justifies := fun _ _ _ h => by cases h
    same := fun _ _ => rfl
    knows := ⟨fun _ t => hs_finite t, fun _ _ => hs_below⟩
    genesis := fun _ _ => hs_top (s := 0) (Or.inl rfl) (by omega)
    root := fun _ _ => Or.inl rfl
    pair := fun _ _ _ h => by cases h
    signed := fun _ _ _ _ _ _ _ _ h => h.elim }
  enough := by rw [show Nat.card N4 = 4 by simp]; exact fair_split.most

theorem loneActs : LoneActs := by
  have h0 : (0 : N4) ∈ half := fair_split.zero
  refine ⟨N4, Nat, inferInstance, inferInstance, inferInstance, onP, com, id, id, two, mail, record, fun _ => none, Kn, half, runs, good,
    1, offer 1, 1, 0, h0, rfl, side_one, ?_, fun h => absurd (show 4 * 1 + 5 < 9 from h) (by omega), hs_paid (by omega), fair_split.voter 0 1 came_one, not_said (v := 0) came_one,
    pick_high le_rfl, ⟨_, Or.inl (ite_eq_left h0), (pick_high le_rfl).ge⟩, fun X hX => ?_⟩
  · exact Set.ext fun _ => ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
  · exact Or.inr ((locks_low (Or.inr (Or.inr hX))).trans (pick_high le_rfl).le)

end Consensus.Layers.TodayEpbs.Second
end
