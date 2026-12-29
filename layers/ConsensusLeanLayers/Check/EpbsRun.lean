module
public import ConsensusLeanLayers.Check.EpbsMembers
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Card

public section

/-! # Runs of today's ePBS in which some payloads come and others do not

Not part of the design and not measured. Block `s` is proposed in slot `s`, and all nodes of `A`
vote for it. The payloads of the odd blocks come 2 delays after the start of the slot, and the
others never. What the payload committees say differs between the two runs at the end. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayEpbs.Turns
open Chain Epbs Finality Framed Run Relation TodayEpbs

abbrev N4 := Fin 4
/-- The payload of block `b` comes. -/
@[expose] def Came (b : Nat) : Prop := b % 2 = 1
instance (b) : Decidable (Came b) := inferInstanceAs (Decidable (_ = _))
@[expose] def onP (b : Nat) : Prop := Came (b - 1)
abbrev Pl := Place onP
abbrev top (s : Nat) : Pl := ⟨s, .open⟩
/-- How the chain goes on after block `s`. -/
@[expose] def side (s : Nat) : Pl := ⟨s, if Came s then .paid else .missed⟩
@[expose] def votes (A : Set N4) (s : Nat) : Votes N4 Pl := {x | x.1 ∈ A ∧ x.2 = top s}
@[expose] def Has (t : Nat) : Set Pl := {X | (X.block = 0 ∨ 4 * X.block < t) ∧ (X.payload = .paid → Came X.block ∧ 4 * X.block + 2 ≤ t)}
@[expose] def makes (A : Set N4) (s : Nat) : Proposal N4 Pl := ⟨top (s + 1), side s, full (votes A s) (4 * s + 4)⟩

open Classical in
@[expose] noncomputable def run (A : Set N4) : Run N4 Pl where
  voters _ := A
  others _ := ∅
  up _ _ := A
  vote s _ := top s
  seen _ s _ := votes A s
  has _ t := Has t
  root _ _ := ⊥
  early _ := ∅
  result v s := if v ∈ A then some (top s) else none
  received s _ := {Q | 1 ≤ s ∧ Q = makes A (s - 1)}
  leaders s := {x | 1 ≤ s ∧ x = (0, makes A (s - 1))}
@[expose] def record : Record N4 Pl := ⟨fun _ => 0, fun _ => none, fun _ => ∅, fun _ => ∅⟩
@[expose] def K (_ : N4) (t : Nat) : Known Pl := ⟨Has t, ⊥, none⟩
abbrev com (_ : Nat) : Set N4 := Set.univ
noncomputable abbrev P (A : Set N4) (W : Mail N4 Nat) : Parts N4 Pl := lev id id 2 2 com record K (run A) W

/-- What is asked of the nodes and of the committees. -/
structure Fair (A : Set N4) (W : Mail N4 Nat) : Prop where
  zero : 0 ∈ A
  lone : ∀ v t, W.lone v t
  most : 3 * Aᶜ.ncard < 8
  keeps : ∀ v s d d', d ≤ d' → W v s d ⊆ W v s d'
  same : ∀ v w s d, W v s d = W w s d
  proposer : ∀ v s, Came s → Says False (W v s 4) (W v s 4) s
  voter : ∀ v s, Came s → Says True (W v s 3) (W v s 5) s

variable {A : Set N4} {W : Mail N4 Nat}

/-! ## Blocks and votes -/

theorem side_payload (s) : (side s).payload ≠ .open := by unfold side; dsimp only; split <;> decide
theorem side_paid (s) : (side s).payload = .paid ↔ Came s := by unfold side; dsimp only; split <;> simp_all
theorem side_top (s) : side s < top (s + 1) := by
  refine lt_of_le_of_ne (Or.inr ⟨Nat.lt_succ_self s, Or.inr ⟨s + 1, Order.covBy_add_one s, le_rfl, ?_⟩⟩) fun h => side_payload s (is_open h).2
  exact (side_paid s).symm
theorem top_side (s) : top s ≤ side s := open_le.2 le_rfl
theorem top_mono {i j : Nat} (h : i ≤ j) : top i ≤ top j := open_le.2 h
theorem ptree : Chain.Tree Pl := tree fun a b _ _ _ => le_total a b
theorem side_low {i s} (h : i < s) : side i ≤ top s := (side_top i).le.trans (top_mono h)

theorem card4 : (Set.univ : Set N4).ncard = 4 := by rw [Set.ncard_univ]; simp
theorem heard_all (s) : heard (votes A s) = A := Set.ext fun _ => ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨top s, h, rfl⟩⟩
theorem twice_none (s) : votedTwice (votes A s) = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h1, h2, h3⟩ => h3 (h1.2.trans h2.2.symm)
theorem support_eq (s) (C : Pl) : support (votes A s) (votes A s) C = {v | v ∈ A ∧ C ≤ top s} :=
  Set.ext fun _ => ⟨fun ⟨⟨_, h1, h2⟩, _⟩ => ⟨h1.1, h2.trans (le_of_eq h1.2)⟩, fun h => ⟨⟨top s, ⟨h.1, rfl⟩, h.2⟩, fun _ _ h1 h2 => h1.2.trans h2.2.symm⟩⟩
theorem size_pos (h : 0 ∈ A) : 0 < A.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨0, h⟩
theorem maj_iff (h0 : 0 ∈ A) (s) (C : Pl) : Majority (ncards N4) s (votes A s) (votes A s) C ↔ C ≤ top s := by
  have := size_pos h0
  unfold Majority ncards
  rw [heard_all, support_eq]
  by_cases h : C ≤ top s
  · simp only [h, and_true, Set.ofPred_mem_eq, iff_true]; omega
  · simp [h]
theorem has_top {s t : Nat} (h : s = 0 ∨ 4 * s < t) : top s ∈ Has t := ⟨h, fun h => by cases h⟩
theorem has_mono {t t' : Nat} (h : t ≤ t') : Has t ⊆ Has t' := fun _ ⟨h1, h2⟩ => ⟨by omega, fun h3 => ⟨(h2 h3).1, by have := (h2 h3).2; omega⟩⟩
theorem has_side {s t : Nat} (h : 4 * s + 2 ≤ t) : side s ∈ Has t := ⟨Or.inr (by change 4 * s < t; omega), fun h1 => ⟨(side_paid s).1 h1, h⟩⟩
theorem has_below {t : Nat} : ∀ b ∈ Has t, ∀ a ≤ b, a ∈ Has t := by
  rintro b ⟨h1, h2⟩ a hab
  have hb := block_le hab
  refine ⟨by omega, fun h => ?_⟩
  rcases hab with ⟨e, h3 | h3⟩ | ⟨h3, h4 | ⟨d, h4, h5, h6⟩⟩
  · rw [h] at h3; cases h3
  · rw [e]; exact h2 (h3 ▸ h)
  · rw [h] at h4; cases h4
  · have : d = a.block + 1 := (Nat.covBy_iff_add_one_eq.1 h4).symm
    have h7 : onP d := h6.2 h
    unfold onP at h7
    rw [this, Nat.add_sub_cancel] at h7
    exact ⟨h7, by omega⟩
theorem has_finite (t : Nat) : (Has t).Finite := by
  have : (Set.image2 (fun b p => (⟨b, p⟩ : Pl)) (Set.Iic t) {.open, .paid, .missed}).Finite := Set.Finite.image2 _ (Set.finite_Iic t) (Set.toFinite _)
  refine this.subset fun X hX => ⟨X.block, ?_, X.payload, ?_, rfl⟩
  · have := hX.1; change X.block ≤ t; omega
  · cases X.payload <;> simp
theorem knows : Knows (run A).has := ⟨fun _ t => has_finite t, fun _ _ => has_below⟩

theorem look_eq (v s d t) (hd : 1 ≤ d) : (run A).look v s d t = full (votes A s) t :=
  congrArg (fun S => (⟨votes A s, S, t⟩ : Look N4 Pl)) (Set.ext fun x => ⟨fun h => h.1, fun hx => ⟨hx, by rw [show x.2 = top s from hx.2]; exact has_top (by omega), bot_le⟩⟩)
theorem view_eq (v s) : (run A).view (taking W.lone) v s = full (votes A s) (4 * s + 5) := by
  have sub : Prod.snd '' (run A).taken (taking W.lone) v s ⊆ votes A s := by
    rintro _ ⟨x, ⟨-, -, h⟩, rfl⟩
    exact h.elim id fun h => absurd h (by rw [show (run A).seen v s 5 = votes A s from rfl, twice_none]; exact id)
  unfold Run.view
  rw [look_eq v s _ _ (by omega)]
  exact congrArg₂ (fun S S' => (⟨S, S', 4 * s + 5⟩ : Look N4 Pl)) (Set.union_eq_self_of_subset_right sub)
    (Set.union_eq_self_of_subset_right ((Set.image_mono fun _ h => h.1).trans sub))

/-! ## Limits, locks and the payload committee -/

theorem stop_eq (v t) : (lim record K v t).stop = Has t :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, bot_le, Or.inl fun _ _ => le_rfl⟩⟩
theorem stops {v s} {X : Pl} {t : Nat} (h : X ∈ Has t) (hd : X ∈ domain (run A) v s) : X ∈ (forHead (lim record K) (domain (run A)) v s t).stop := by
  unfold forHead
  split
  · exact ⟨stop_eq v t ▸ h, fun _ => hd⟩
  · exact stop_eq v t ▸ h
theorem crosses {v s} {X Y : Pl} {t : Nat} (h : X ∈ Has t) (hd : X ∈ domain (run A) v s) (hY : Y ≤ X) : Y ∈ (forHead (lim record K) (domain (run A)) v s t).cross :=
  ⟨by rw [forHead_root]; exact bot_le, X, stops h hd, hY⟩
theorem cross_in {v s} {X : Pl} {t : Nat} (h : X ∈ (forHead (lim record K) (domain (run A)) v s t).cross) : X ∈ Has t :=
  have ⟨_, Y, hY, hX⟩ := forHead_sub h
  has_below Y hY.1 X hX
theorem side_domain (v s) : side s ∈ domain (run A) v s := Or.inl ⟨has_side (by omega), Or.inl (has_side (by omega))⟩

open Classical in
/-- Locks lie below earlier results. -/
theorem locks_low {v s} {X : Pl} (h : X ∈ (run A).mayBind (P A W) v s) : X ≤ top s := by
  obtain ⟨-, rest, -⟩ := holds_each (P A W).toCount (fun _ => (Today.locks (ncards N4) com 2 2).within (lim record K)) (P A W).ballot (run A) 2 (fun _ _ => True) (fun _ _ _ => trivial)
    ptree (fun _ => (locks_ok (f := record) (K := K)).1) fun _ => (locks_ok (f := record) (K := K)).2.1
  rcases rest v s X h with rfl | ⟨j, hj, u, Y, hY, hX⟩
  · exact bot_le
  · obtain rfl : top j = Y := by change (if u ∈ A then some (top j) else none) = some Y at hY; split at hY; exacts [Option.some.inj hY, by cases hY]
    exact hX.trans (top_mono hj.le)

theorem bound_side (F : Fair A W) (v) {s} (h : Came s) : bound (run A) W v s s := by
  refine ⟨F.lone _ _, makes A s, Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩, ?_⟩
  have : side s = ⟨s, .paid⟩ := Place.ext rfl ((side_paid s).2 h)
  exact this ▸ (side_top s).le
theorem settles (F : Fair A W) (v s) {t : Nat} : Settles id id (ready (run A) W) v s (full (votes A s) t) s ↔ (side s).payload = .paid := by
  rw [side_paid]
  constructor
  · rintro ⟨h, -⟩
    have h1 : ready (run A) W v s t s := h rfl
    unfold ready at h1
    split at h1
    · rcases h1.1 with ⟨-, Q, h2, h3⟩ | h2
      · have h2 : Q ∈ (run A).received (s + 1) v := by rw [h2]; rfl
        obtain ⟨-, rfl⟩ := h2
        exact (has_below (t := 4 * (s + 1) + 1) _ (has_top (s := s + 1) (by omega)) _ h3).2 rfl |>.1
      · exact (h2.2 rfl).1
    · exact (h1.1.2 rfl).1
  · intro h
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hp : ∀ {t}, 4 * s + 2 ≤ t → (⟨s, .paid⟩ : Pl) ∈ Has t := fun ht => ⟨Or.inr (by change 4 * s < _; omega), fun _ => ⟨h, ht⟩⟩
    change ready (run A) W v s t s
    unfold ready
    split
    · exact ⟨Or.inr (hp (by omega)), eq_true (bound_side F v h) ▸ F.voter v s h⟩
    · exact ⟨hp (by omega), F.proposer v s h⟩

/-! ## The head -/

/-- The levels in which nodes hold any locks. -/
noncomputable abbrev Any (A : Set N4) (W : Mail N4 Nat) (binds : Run N4 Pl → N4 → Nat → Look N4 Pl → Set Pl) (vetoes holds : Run N4 Pl → N4 → Nat → Set Pl) : Parts N4 Pl := On id id record K (run A) W binds vetoes holds

theorem head (F : Fair A W) (v s) {t : Nat} (h4 : 4 * s + 4 ≤ t) (h5 : t ≤ 4 * s + 5) {L : Set Pl} (hL : ∀ X ∈ L, X ≤ top s) : side s ∈ (Ct id id record K (run A) W).heads v s L (full (votes A s) t) := by
  set g := Go id id record K (run A) W v s (full (votes A s) t) with hg
  have cr : g.cross = (forHead (lim record K) (domain (run A)) v s t).cross := rfl
  have sD : side s ∈ Has t := has_side (by omega)
  have fits : ∀ (x : N4) X, (x, X) ∈ votes A s → X.Fits id s := fun x X hX => by rw [show X = top s from hX.2]; exact ⟨le_rfl, by simp⟩
  have fin : ∀ D ∈ g.cross, ({Y | Y ≤ D} : Set Pl).Finite := fun D hD => (has_finite t).subset fun Y hY => has_below D (cross_in (cr ▸ hD)) Y hY
  have low : ∀ X ∈ insert (forHead (lim record K) (domain (run A)) v s t).root L, X ≤ top s := by
    rintro X (rfl | hX)
    · rw [forHead_root]; exact bot_le
    · exact hL X hX
  obtain ⟨X, hX⟩ := greatest ((((has_finite (4 * s + 1)).subset fun Y (hY : Y ≤ top s) => has_below _ (has_top (by omega)) Y hY)).subset low) ⟨_, Or.inl rfl⟩ fun X hX Y hY => ptree X Y _ (low X hX) (low Y hY)
  have fcross : g.cross.Finite := (has_finite t).subset fun D hD => cross_in (cr ▸ hD)
  obtain ⟨H, h1, h2⟩ := ends (g := g) fcross (tells (fun _ _ h => h) fin) X
  obtain ⟨h3, -⟩ := passes_all (S := full (votes A s) t) (le_refl _) (tree fun a b _ _ _ => le_total a b) (fun _ _ h => h) fits fin (low X hX.1) ((maj_iff F.zero s _).2 le_rfl).wins (fun D _ hD => crosses sD (side_domain v s) (hD.trans (top_side s))) h1 h2
  refine ⟨X, hX, h3.tail ⟨⟨open_cover (side_payload s), crosses sD (side_domain v s) le_rfl, fun _ => (side_counts (side_payload s)).2 (Nat.lt_succ_self s)⟩, fun D hD hne => Or.inl ?_⟩, ?_⟩
  · obtain ⟨h6, h7⟩ := from_open' hD.1 rfl (fin D hD.2.1)
    exact other_side (side_payload s) h6 h7 hne (settles F v s).symm
  · refine Set.eq_empty_iff_forall_notMem.2 fun D ⟨h6, h7, h8⟩ => ?_
    have h8 := h8 (stops sD (side_domain v s))
    have hp : D.payload = .open := by
      by_contra h; exact side_payload s (is_open (from_open h6 h)).2
    have h8 := (open_counts hp).1 h8
    have hle : ¬ D ≤ top s := fun h => absurd ((top_side s).trans_lt h6.1) h.not_gt
    change (heard (votes A s)).ncard < 2 * (votedTwice (votes A s) ∪ support (votes A s) (votes A s) D).ncard at h8
    rw [twice_none, support_eq] at h8
    simp [hle] at h8

section
variable {binds : Run N4 Pl → N4 → Nat → Look N4 Pl → Set Pl} {vetoes holds : Run N4 Pl → N4 → Nat → Set Pl}

theorem open_mem (v s) : makes A s ∈ (run A).open (Any A W binds vetoes holds) v s := by
  refine ⟨⟨by omega, rfl⟩, ?_⟩
  exact crosses (has_top (by omega)) (Or.inl ⟨has_top (by omega), Or.inr ⟨makes A s, ⟨by omega, rfl⟩, le_rfl⟩⟩) le_rfl

open Classical in
/-- The run follows the rules, if no lock is beyond the block of the slot. -/
theorem follows (F : Fair A W) (low : ∀ v s S, ∀ X ∈ binds (run A) v s S, X ≤ top s) : (run A).Follows (Any A W binds vetoes holds) where
  tree := ptree
  start _ _ := rfl
  genuine _ _ _ _ _ h := ⟨Or.inl h.1, fun _ => h.2⟩
  before _ _ _ _ := le_rfl
  keeps _ _ _ _ _ _ _ := le_rfl
  stores _ _ _ h := has_mono h
  roots _ _ := rfl
  climbs _ _ _ _ := le_rfl
  joined _ := le_rfl
  results s v hv C := by
    rw [look_eq v s 2 _ (by omega)]
    change (∃ D, C ≤ D ∧ _ ∧ Majority (ncards N4) s (votes A s) (votes A s) D) ↔ ∃ R, (if v ∈ A then some (top s) else none) = some R ∧ C ≤ R
    rw [ite_eq_left (show v ∈ A from hv)]
    simp only [maj_iff F.zero]
    exact ⟨fun ⟨D, h1, _, h2⟩ => ⟨_, rfl, h1.trans h2⟩, fun ⟨R, h1, h2⟩ => ⟨top s, (Option.some.inj h1) ▸ h2, bot_le, le_rfl⟩⟩
  asleep _ _ h := ite_eq_right h
  onParent s v Q hQ := by
    obtain ⟨h1, rfl⟩ := hQ
    refine ⟨side_top _, ?_⟩
    rw [show (makes A (s - 1)).block = top s from congrArg top (by omega : s - 1 + 1 = s)]
    exact has_top (by omega)
  votes s v _ := by
    refine ⟨side s, ?_, Or.inl ⟨makes A s, open_mem v s, rfl, rfl⟩, fun h => h.elim⟩
    rw [show (run A).view (Any A W binds vetoes holds).ballot v s = (run A).view (taking W.lone) v s from rfl, view_eq]
    exact head F v s (by omega) le_rfl (low v s _)
  proposes s p Q h := by
    obtain ⟨-, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨F.zero, side_top s, (look_eq _ _ _ _ (by omega)).symm, side s, head F _ s le_rfl (by omega) (low _ s _), rfl⟩

theorem good (F : Fair A W) (s) : (run A).Good (Ct id id record K (run A) W) s where
  arrive _ hx _ _ := ⟨hx, rfl⟩
  blocks _ _ _ _ _ := has_top (by omega)
  majority := by change (∅ : Set N4).ncard < A.ncard; rw [Set.ncard_empty]; exact size_pos F.zero
  relay _ _ _ _ _ _ _ _ := ⟨backed_of le_rfl, fun _ h _ => has_mono (by omega) h⟩
  earlier i _ _ _ _ _ _ := has_top (by omega)
  proposal x hx _ _ _ _ := ⟨hx.1, congrArg Prod.snd hx.2⟩

theorem runs_any (F : Fair A W) (low : ∀ v s S, ∀ X ∈ binds (run A) v s S, X ≤ top s) {locked : N4 → Nat → Pl → Prop} : RunsOf (Any A W binds vetoes holds) locked id id (run A) W record (fun _ => none) K A where
  ranks := fun _ _ h => h
  chain := follows F low
  placed := {
    genesis := rfl
    later := fun _ _ h => h
    proposal := fun s v Q hQ => by obtain ⟨h1, rfl⟩ := hQ; exact ⟨by change s - 1 + 1 = s; omega, rfl⟩
    start := fun _ _ X hX => hX.1
    missed := fun _ _ b hb => ⟨hb.1, fun h => by cases h⟩
    fits := fun _ s _ _ X hX _ => by rw [show X = top s from hX.2]; exact ⟨le_rfl, by simp⟩
    listed := fun s _ Q hQ _ X hX _ => by obtain ⟨-, rfl⟩ := hQ; rw [show X = top s from hX.2]; exact ⟨le_rfl, by simp⟩
    height := fun _ => rfl
    justified := fun _ _ _ h => by cases h
    leaving := fun _ _ _ _ h => h.elim }
  keeps s d' _ v _ d hd := F.keeps v s d d' hd
  finality := ⟨ptree, fun _ _ h1 h2 => absurd h2 (by change ¬ _ < 0; omega), fun _ _ _ h => by cases h⟩
  tied := {
    grows := fun _ _ _ => le_rfl
    justifies := fun _ _ _ h => by cases h
    same := fun _ _ => rfl
    knows := knows
    genesis := fun _ _ => has_top (Or.inl rfl)
    root := fun _ _ => Or.inl rfl
    pair := fun _ _ _ h => by cases h
    signed := fun _ _ _ _ _ _ _ _ h => h.elim }
  enough := by rw [show Nat.card N4 = 4 by simp]; exact F.most
end

theorem runs (F : Fair A W) : Runs 2 2 com id id (run A) W record (fun _ => none) K A := runs_any F fun _ _ _ _ hX => locks_low (Or.inr (Or.inl ⟨_, hX⟩))

theorem leads (F : Fair A W) (s) : (outcome (P A W) (run A) W).onlyLeader s 0 (makes A s) :=
  ⟨⟨Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩, fun _ _ _ h => h.2⟩, fun d _ _ v _ w _ _ => backed_of ((F.keeps v s d (d + 1) (by omega)).trans (F.same v w s (d + 1)).le), fun v _ => F.lone v _⟩
theorem confirms (F : Fair A W) {v} (hv : v ∈ A) (s) : (run A).Confirms (P A W) v (s + 1) (top (s + 1)) :=
  (starts (runs F)).2 s 0 (makes A s) ⟨fun i _ _ => good F i, Nat.zero_le _, Or.inl rfl⟩ (leads F s) trivial (s + 1) (by omega) (fun i _ _ => good F i) v hv

/-! ## All members say what is so -/

@[expose] def said : Mail N4 Nat := ⟨fun _ s _ => {x | x.2 = (s, decide (Came s))}, fun _ _ => True⟩

theorem it_came {s} (h : Came s) (β : Prop) (v d d') : Says β (said v s d) (said v s d') s := by
  have e : said v s d' = {x | x.2 = (s, true)} := by change {x : N4 × Nat × Bool | x.2 = (s, decide (Came s))} = _; rw [decide_eq_true h]
  have e' : said v s d = {x | x.2 = (s, true)} := by change {x : N4 × Nat × Bool | x.2 = (s, decide (Came s))} = _; rw [decide_eq_true h]
  have tw : votedTwice {x : N4 × Nat × Bool | x.2 = (s, true)} = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h1, h2, h3⟩ => h3 (h1.trans h2.symm)
  have hd : heard {x : N4 × Nat × Bool | x.2 = (s, true)} = Set.univ := Set.eq_univ_of_forall fun _ => ⟨_, rfl⟩
  unfold Says
  rw [e, e', hd]
  by_cases hb : β
  · have : favoured {x : N4 × Nat × Bool | x.2 = (s, true)} {y | y = (s, true) ↔ β} = Set.univ := Set.eq_univ_of_forall fun x => Or.inl ⟨_, by simp [hb], rfl⟩
    rw [this]; simp [hb]
  · have : favoured {x : N4 × Nat × Bool | x.2 = (s, true)} {y | y = (s, true) ↔ β} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
      rcases hx with ⟨y, h1, h2⟩ | h1
      · exact hb ((h1 : y = (s, true) ↔ β).1 h2)
      · rw [tw] at h1; exact h1
    rw [this]; simp [hb]
theorem fair : Fair Set.univ said where
  zero := trivial
  lone _ _ := trivial
  most := by simp
  keeps _ _ _ _ _ := le_rfl
  same _ _ _ _ := rfl
  proposer _ _ h := it_came h _ _ _ _
  voter _ _ h := it_came h _ _ _ _

theorem bothOccur : BothOccur := by
  have conf : ∀ v {C : Pl}, C ≤ top 3 → (run Set.univ).Confirms (P Set.univ said) v 3 C := fun v C hC => by
    obtain ⟨⟨R, h1, h2⟩, h3⟩ := confirms fair (Set.mem_univ v) 2
    exact ⟨⟨R, h1, hC.trans h2⟩, fun X hX => one_down ptree (h3 X hX) hC le_rfl⟩
  exact ⟨N4, Nat, inferInstance, inferInstance, inferInstance, onP, com, id, id, run Set.univ, said, record, fun _ => none, K, runs fair, fun s => ⟨good fair s, rfl, 0, makes Set.univ s, leads fair s⟩, 1, 2,
    fun _ => ⟨has_top (by change _ ∨ 4 * 1 < 4 * 1 + 1; omega), fun h => absurd (h.2 rfl).2 (by change ¬ 4 * 1 + 2 ≤ 4 * 1 + 1; omega)⟩, fun _ _ h => absurd (h.2 rfl).1 (by decide), 3,
    fun v => ⟨conf v (side_low (i := 1) (by omega)), conf v (side_low (i := 2) (by omega))⟩⟩

/-! ## A member that votes twice, and one that votes late

Nodes 0 and 1 are honest. After 3 delays there are votes of 0, 1 and 2, all for the payload if it
came. Then 2 and 3 say that it did not. -/

@[expose] def half : Set N4 := {v | v.1 < 2}
@[expose] def split : Mail N4 Nat := ⟨fun _ s d => {x | 3 ≤ d ∧ (x.1.1 ≤ 2 ∧ x.2 = (s, decide (Came s)) ∨ 5 ≤ d ∧ 2 ≤ x.1.1 ∧ x.2 = (s, false))}, fun _ _ => True⟩

theorem ncard_eq (p : N4 → Prop) [DecidablePred p] : ({x | p x} : Set N4).ncard = (Finset.univ.filter p).card := by
  rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp

theorem early_eq {v s d} (h : Came s) (h3 : 3 ≤ d) (h5 : d < 5) : split v s d = {x | x.1.1 ≤ 2 ∧ x.2 = (s, true)} := by
  ext x; unfold split; simp only [decide_eq_true h, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, h | h⟩; exacts [h, by omega]
  · exact fun h => ⟨h3, Or.inl h⟩
theorem late_eq {v s} (h : Came s) : split v s 5 = {x | x.1.1 ≤ 2 ∧ x.2 = (s, true) ∨ 2 ≤ x.1.1 ∧ x.2 = (s, false)} := by
  ext x; unfold split; simp [decide_eq_true h]
theorem early_heard {s : Nat} : heard {x : N4 × Nat × Bool | x.1.1 ≤ 2 ∧ x.2 = (s, true)} = {v | v.1 ≤ 2} :=
  Set.ext fun _ => ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨_, h, rfl⟩⟩
theorem early_twice {s : Nat} : votedTwice {x : N4 × Nat × Bool | x.1.1 ≤ 2 ∧ x.2 = (s, true)} = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h1, h2, h3⟩ => h3 (h1.2.trans h2.2.symm)
theorem late_twice {s : Nat} : votedTwice {x : N4 × Nat × Bool | x.1.1 ≤ 2 ∧ x.2 = (s, true) ∨ 2 ≤ x.1.1 ∧ x.2 = (s, false)} = {v | v.1 = 2} := by
  ext v
  constructor
  · rintro ⟨y, z, h1, h2, h3⟩
    change v.1 = 2
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩
    · exact absurd (b.trans d.symm) h3
    · simp only at a c; omega
    · simp only at a c; omega
    · exact absurd (b.trans d.symm) h3
  · intro h
    have h : v.1 = 2 := h
    exact ⟨(s, true), (s, false), Or.inl ⟨by simp only; omega, rfl⟩, Or.inr ⟨by simp only; omega, rfl⟩, by simp⟩

theorem fair_split : Fair half split where
  zero := by change 0 < 2; omega
  lone _ _ := trivial
  most := by
    rw [show halfᶜ = {v : N4 | ¬ v.1 < 2} from rfl, ncard_eq]; decide
  keeps _ _ _ _ h _ hx := ⟨hx.1.trans h, hx.2.imp_right fun h1 => ⟨h1.1.trans h, h1.2⟩⟩
  same _ _ _ _ := rfl
  proposer v s h := by
    rw [early_eq h (by omega) (by omega)]
    have e : favoured {x : N4 × Nat × Bool | x.1.1 ≤ 2 ∧ x.2 = (s, true)} {y | y = (s, true) ↔ False} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      rcases hx with ⟨y, h1, h2⟩ | h1
      · exact h1.1 h2.2
      · rw [early_twice] at h1; exact h1
    refine ⟨fun h => h.elim, fun _ => ?_⟩
    rw [e, early_heard, Set.sdiff_empty, Set.ncard_empty, ncard_eq]; decide
  voter v s h := by
    rw [early_eq h (by omega) (by omega), late_eq h]
    have e : favoured {x : N4 × Nat × Bool | x.1.1 ≤ 2 ∧ x.2 = (s, true) ∨ 2 ≤ x.1.1 ∧ x.2 = (s, false)} {y | y = (s, true) ↔ True} = {v | v.1 ≤ 2} := by
      ext x
      constructor
      · rintro (⟨y, h1, h2⟩ | h1)
        · obtain rfl : y = (s, true) := h1.2 trivial
          exact h2.elim (fun h => h.1) fun h => by simp at h
        · rw [late_twice] at h1; exact le_of_eq h1
      · exact fun h => Or.inl ⟨_, ⟨fun _ => trivial, fun _ => rfl⟩, Or.inl ⟨h, rfl⟩⟩
    refine ⟨fun _ => ?_, fun h => absurd trivial h⟩
    rw [e, early_heard, Set.sdiff_self, Set.ncard_empty, ncard_eq]; decide

/-- Without the rule the voter would go on without the payload. -/
theorem not_said {v s} (h : Came s) : ¬ Says False (split v s 3) (split v s 5) s := by
  rw [early_eq h (by omega) (by omega), late_eq h]
  have e : favoured {x : N4 × Nat × Bool | x.1.1 ≤ 2 ∧ x.2 = (s, true) ∨ 2 ≤ x.1.1 ∧ x.2 = (s, false)} {y | y = (s, true) ↔ False} = {v | 2 ≤ v.1} := by
    ext x
    constructor
    · rintro (⟨y, h1, h2⟩ | h1)
      · exact h2.elim (fun h => absurd h.2 h1.1) fun h => h.1
      · rw [late_twice] at h1; exact ge_of_eq h1
    · exact fun h => Or.inl ⟨(s, false), ⟨fun h => by simp at h, fun h => h.elim⟩, Or.inr ⟨h, rfl⟩⟩
  intro ⟨_, h2⟩
  have h2 := h2 not_false
  rw [e, early_heard, show ({v : N4 | v.1 ≤ 2} \ {v | 2 ≤ v.1}) = {v : N4 | v.1 ≤ 2 ∧ ¬ 2 ≤ v.1} from rfl, ncard_eq, ncard_eq] at h2
  exact absurd h2 (by decide)

@[expose] def members : Members N4 Nat where
  honest _ := half
  others _ := {v | 2 ≤ v.1}
  tells s _ := (s, decide (Came s))

/-- The head of a member is the block of its slot. -/
theorem finds (F : Fair A W) (v s) : Finds id id (lim record K) (run A) W (memberLocks 2 2 com (lim record K) (P A W).ballot (run A)) v (s + 1) (top (s + 1)) := by
  classical
  unfold Finds
  rw [look_eq v (s + 1) 2 _ (by omega)]
  set S := full (votes A (s + 1)) (4 * (s + 1) + 2)
  have fits : ∀ (x : N4) X, (x, X) ∈ S.all → X.Fits id (s + 1) := fun x X hX => by rw [show X = top (s + 1) from hX.2]; exact ⟨le_rfl, by simp⟩
  have here : top (s + 1) ∈ (lim record K v (4 * (s + 1) + 2)).stop := stop_eq v _ ▸ has_top (by omega)
  have crs : ∀ {Y : Pl}, Y ≤ top (s + 1) → Y ∈ (lim record K v (4 * (s + 1) + 2)).cross := fun hY => ⟨bot_le, _, here, hY⟩
  have crs' : ∀ {Y : Pl}, Y ∈ (lim record K v (4 * (s + 1) + 2)).cross → Y ∈ Has (4 * (s + 1) + 2) := fun ⟨_, Z, hZ, hY⟩ => has_below Z hZ.1 _ hY
  have fin : ∀ D ∈ (lim record K v (4 * (s + 1) + 2)).cross, ({Y | Y ≤ D} : Set Pl).Finite := fun D hD => (has_finite _).subset fun Y hY => has_below D (crs' hD) Y hY
  have low : ∀ X ∈ insert (lim record K v (4 * (s + 1) + 2)).root (memberLocks 2 2 com (lim record K) (P A W).ballot (run A) v (s + 1) S), X ≤ top (s + 1) := by
    rintro X (rfl | hX)
    · exact bot_le
    · rcases member_from hX with ⟨Y, hY, h1⟩ | ⟨u, Y, hY, h1⟩
      · exact h1.trans ((locks_low (W := W) (Or.inl hY)).trans (top_mono (Nat.le_succ s)))
      · obtain rfl : top s = Y := by change (if u ∈ A then some (top s) else none) = some Y at hY; split at hY; exacts [Option.some.inj hY, by cases hY]
        exact h1.trans (top_mono (Nat.le_succ s))
  obtain ⟨X, hX⟩ := greatest ((((has_finite (4 * (s + 1) + 1)).subset fun Y (hY : Y ≤ top (s + 1)) => has_below _ (has_top (by omega)) Y hY)).subset low) ⟨_, Or.inl rfl⟩ fun X hX Y hY => ptree X Y _ (low X hX) (low Y hY)
  have lin : Chain.Tree Nat := fun a b _ _ _ => le_total a b
  obtain ⟨H, h1, h2⟩ := ends (g := entering id (s + 1) (settling id id (s + 1) (Weighs id id (run A) W v (s + 1) S) (lim record K v (4 * (s + 1) + 2)).cross (lim record K v (4 * (s + 1) + 2)).stop (s + 1) S))
    ((has_finite _).subset fun D hD => crs' hD) (tells_more (fun _ _ h => h) fin _) X
  obtain ⟨h3, -⟩ := passes_more (S := S) (le_refl _) (tree lin) (fun _ _ h => h) fits _ (fun _ h => Or.inl h) le_rfl (fun D hp hm => weighs_side (le_refl _) (tree lin) hp hm) fin (low X hX.1) ((maj_iff F.zero (s + 1) _).2 le_rfl).wins (fun D _ hD => crs hD) h1 h2
  refine ⟨X, hX, h3, Set.eq_empty_iff_forall_notMem.2 fun D hD => ?_⟩
  obtain ⟨hp, hb⟩ := from_open' hD.1 rfl (fin D hD.2.1)
  have h4 := (hD.2.2 here).elim (side_counts hp).1 fun h => absurd h.2 hp
  rw [show D.block = s + 1 from hb] at h4
  exact absurd h4 (lt_irrefl _)

theorem reports : Reports id id (lim record K) (run half) split (memberLocks 2 2 com (lim record K) (P half split).ballot (run half)) members where
  awake _ _ h := ⟨h, h⟩
  votes s v _ := by
    refine ⟨top (s + 1), finds fair_split v s, rfl, ?_⟩
    change decide (Came (s + 1)) = true ↔ _
    rw [decide_eq_true_iff]
    exact ⟨fun h => ⟨Or.inr (by change 4 * (s + 1) < _; omega), fun _ => ⟨h, le_rfl⟩⟩, fun h => (h.2 rfl).1⟩
  genuine v s d x y h := by
    rcases h.2 with h | ⟨-, h1, h2⟩
    · exact ⟨(Nat.lt_or_ge x.1 2).imp id id, fun _ => h.2⟩
    · exact ⟨Or.inr h1, fun h3 => absurd (show x.1 < 2 from h3) (by simp only at h1; omega)⟩

theorem ruleActs : RuleActs := by
  have c1 : Came 1 := by decide
  have h0 : (0 : N4) ∈ half := fair_split.zero
  refine ⟨N4, Nat, inferInstance, inferInstance, inferInstance, onP, com, id, id, run half, split, record, fun _ => none, K, half, members, runs fair_split, reports,
    fun s => ⟨good fair_split s, 0, makes half s, leads fair_split s⟩, 1, 0, makes half 1, 1, 0, h0, leads fair_split 1, rfl, Place.ext rfl ((side_paid 1).2 c1), ⟨2, ?_, ?_⟩, ⟨3, ?_, ?_⟩, not_said c1,
    eq_true (bound_side fair_split 0 c1) ▸ fair_split.voter 0 1 c1, rfl, confirms fair_split h0 1⟩
  · rw [late_eq c1, late_twice]; rfl
  · rw [early_eq c1 (by omega) (by omega), early_twice]; exact id
  · rw [early_eq c1 (by omega) (by omega), early_heard]; exact fun h => absurd (show (3 : Nat) ≤ 2 from h) (by omega)
  · rw [late_eq c1]; exact Or.inr ⟨by decide, rfl⟩

end Consensus.Layers.TodayEpbs.Turns
end
