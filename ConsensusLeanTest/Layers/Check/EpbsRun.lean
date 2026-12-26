module
public import ConsensusLeanTest.Layers.Check.EpbsClaims
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Card

public section

/-! # A run of today's ePBS in which some payloads come and others do not

Not part of the design and not measured. Block `s` is proposed in slot `s`, and all vote for it. The
payloads of the odd blocks come 2 delays after the start of the slot, and the others never. -/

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
@[expose] def votes (s : Nat) : Votes N4 Pl := {x | x.2 = top s}
@[expose] def Has (t : Nat) : Set Pl := {X | (X.block = 0 ∨ 4 * X.block < t) ∧ (X.payload = .paid → Came X.block ∧ 4 * X.block + 2 ≤ t)}
@[expose] def makes (s : Nat) : Proposal N4 Pl := ⟨top (s + 1), side s, full (votes s) (4 * s + 4)⟩

@[expose] def run : Run N4 Pl where
  voters _ := Set.univ
  others _ := ∅
  up _ _ := Set.univ
  vote s _ := top s
  seen _ s _ := votes s
  has _ t := Has t
  root _ _ := ⊥
  early _ := ∅
  result _ s := some (top s)
  received s _ := {Q | 1 ≤ s ∧ Q = makes (s - 1)}
  leaders s := {x | 1 ≤ s ∧ x = (0, makes (s - 1))}
@[expose] def said (_ : N4) (s _ : Nat) : PayloadVotes N4 Nat := {x | x.2 = (s, decide (Came s))}
@[expose] def record : Record N4 Pl := ⟨fun _ => 0, fun _ => none, fun _ => ∅, fun _ => ∅⟩
@[expose] def K (_ : N4) (t : Nat) : Known Pl := ⟨Has t, ⊥, none⟩
abbrev com (_ : Nat) : Set N4 := Set.univ
noncomputable abbrev P : Parts N4 Pl := lev id id 2 2 com record K run said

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
theorem heard_all (s) : heard (votes s) = Set.univ := Set.eq_univ_of_forall fun _ => ⟨top s, rfl⟩
theorem twice_none (s) : votedTwice (votes s) = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h1, h2, h3⟩ => h3 (h1.trans h2.symm)
theorem support_eq (s) (C : Pl) : support (votes s) (votes s) C = {_v | C ≤ top s} :=
  Set.ext fun _ => ⟨fun ⟨⟨_, h1, h2⟩, _⟩ => h2.trans (le_of_eq h1), fun h => ⟨⟨top s, rfl, h⟩, fun _ _ h1 h2 => h1.trans h2.symm⟩⟩
theorem maj_iff (s) (C : Pl) : Majority (ncards N4) s (votes s) (votes s) C ↔ C ≤ top s := by
  unfold Majority ncards
  rw [heard_all, support_eq, card4]
  by_cases h : C ≤ top s <;> simp [h]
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
theorem knows : Knows run.has := ⟨fun _ t => has_finite t, fun _ _ => has_below⟩

theorem look_eq (v s d t) (hd : 1 ≤ d) : run.look v s d t = full (votes s) t :=
  congrArg (fun S => (⟨votes s, S, t⟩ : Look N4 Pl)) (Set.ext fun x => ⟨fun h => h.1, fun hx => ⟨hx, by rw [show x.2 = top s from hx]; exact has_top (by omega), bot_le⟩⟩)
theorem view_eq (v s) : run.view twoProposals v s = full (votes s) (4 * s + 5) := by
  have sub : Prod.snd '' run.taken twoProposals v s ⊆ votes s := by
    rintro _ ⟨x, ⟨-, -, h⟩, rfl⟩
    exact h.elim id fun h => absurd h (by rw [show run.seen v s 5 = votes s from rfl, twice_none]; exact id)
  unfold Run.view
  rw [look_eq v s _ _ (by omega)]
  exact congrArg₂ (fun S S' => (⟨S, S', 4 * s + 5⟩ : Look N4 Pl)) (Set.union_eq_self_of_subset_right sub)
    (Set.union_eq_self_of_subset_right ((Set.image_mono fun _ h => h.1).trans sub))

/-! ## Limits, locks and the payload committee -/

theorem stop_eq (v t) : (lim record K v t).stop = Has t :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, bot_le, Or.inl fun _ _ => le_rfl⟩⟩
theorem stops {v s} {X : Pl} {t : Nat} (h : X ∈ Has t) (hd : X ∈ domain run v s) : X ∈ (forHead (lim record K) (domain run) v s t).stop := by
  unfold forHead
  split
  · exact ⟨stop_eq v t ▸ h, fun _ => hd⟩
  · exact stop_eq v t ▸ h
theorem crosses {v s} {X Y : Pl} {t : Nat} (h : X ∈ Has t) (hd : X ∈ domain run v s) (hY : Y ≤ X) : Y ∈ (forHead (lim record K) (domain run) v s t).cross :=
  ⟨by rw [forHead_root]; exact bot_le, X, stops h hd, hY⟩
theorem cross_in {v s} {X : Pl} {t : Nat} (h : X ∈ (forHead (lim record K) (domain run) v s t).cross) : X ∈ Has t :=
  have ⟨_, Y, hY, hX⟩ := forHead_sub h
  has_below Y hY.1 X hX
theorem side_domain (v s) : side s ∈ domain run v s := Or.inl ⟨has_side (by omega), Or.inl (has_side (by omega))⟩

/-- Locks lie below earlier results. -/
theorem locks_low {v s} {X : Pl} (h : X ∈ run.mayBind P v s) : X ≤ top s := by
  obtain ⟨-, rest, -⟩ := holds_each P.toCount (fun _ => (Today.locks (ncards N4) com 2 2).within (lim record K)) P.ballot run 2 (fun _ _ => True) (fun _ _ _ => trivial)
    ptree (fun _ => (locks_ok (f := record) (K := K)).1) fun _ => (locks_ok (f := record) (K := K)).2.1
  rcases rest v s X h with rfl | ⟨j, hj, u, Y, hY, hX⟩
  · exact bot_le
  · obtain rfl := Option.some.inj hY
    exact hX.trans (top_mono hj.le)

theorem it_came {s} (h : Came s) (β : Prop) (v d d') : Says β (said v s d) (said v s d') s := by
  have e : said v s d' = {x | x.2 = (s, true)} := by unfold said; rw [decide_eq_true h]
  have e' : said v s d = {x | x.2 = (s, true)} := by unfold said; rw [decide_eq_true h]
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
theorem settles (v s) {t : Nat} : Settles id id (ready run said) v s (full (votes s) t) s ↔ (side s).payload = .paid := by
  rw [side_paid]
  constructor
  · rintro ⟨h, -⟩
    have h1 : ready run said v s t s := h rfl
    unfold ready at h1
    split at h1
    · rcases h1.1 with ⟨Q, h2, h3⟩ | h2
      · have h2 : Q ∈ run.received (s + 1) v := by rw [h2]; rfl
        obtain ⟨-, rfl⟩ := h2
        exact (has_below (t := 4 * (s + 1) + 1) _ (has_top (s := s + 1) (by omega)) _ h3).2 rfl |>.1
      · exact (h2.2 rfl).1
    · exact (h1.1.2 rfl).1
  · intro h
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hp : ∀ {t}, 4 * s + 2 ≤ t → (⟨s, .paid⟩ : Pl) ∈ Has t := fun ht => ⟨Or.inr (by change 4 * s < _; omega), fun _ => ⟨h, ht⟩⟩
    change ready run said v s t s
    unfold ready
    split
    · exact ⟨Or.inr (hp (by omega)), it_came h _ _ _ _⟩
    · exact ⟨hp (by omega), it_came h _ _ _ _⟩

/-! ## The head -/

theorem head (v s) {t : Nat} (h4 : 4 * s + 4 ≤ t) (h5 : t ≤ 4 * s + 5) : run.Head P v s (full (votes s) t) (side s) := by
  set g := Go id id record K run said v s (full (votes s) t) with hg
  have cr : g.cross = (forHead (lim record K) (domain run) v s t).cross := rfl
  have sD : side s ∈ Has t := has_side (by omega)
  have fits : ∀ (x : N4) X, (x, X) ∈ votes s → X.Fits id s := fun x X hX => by rw [show X = top s from hX]; exact ⟨le_rfl, by simp⟩
  have fin : ∀ D ∈ g.cross, ({Y | Y ≤ D} : Set Pl).Finite := fun D hD => (has_finite t).subset fun Y hY => has_below D (cross_in (cr ▸ hD)) Y hY
  have low : ∀ X ∈ insert (forHead (lim record K) (domain run) v s t).root (P.binds run v s (full (votes s) t)), X ≤ top s := by
    rintro X (rfl | hX)
    · rw [forHead_root]; exact bot_le
    · exact locks_low (Or.inr (Or.inl ⟨_, hX⟩))
  obtain ⟨X, hX⟩ := greatest ((((has_finite (4 * s + 1)).subset fun Y (hY : Y ≤ top s) => has_below _ (has_top (by omega)) Y hY)).subset low) ⟨_, Or.inl rfl⟩ fun X hX Y hY => ptree X Y _ (low X hX) (low Y hY)
  have fcross : g.cross.Finite := (has_finite t).subset fun D hD => cross_in (cr ▸ hD)
  obtain ⟨H, h1, h2⟩ := ends (g := g) fcross (tells (fun _ _ h => h) fin) X
  obtain ⟨h3, -⟩ := passes_all (S := full (votes s) t) (le_refl _) (fun a b _ _ _ => le_total a b) (fun _ _ h => h) fits fin (low X hX.1) ((maj_iff s _).2 le_rfl) (fun D _ hD => crosses sD (side_domain v s) (hD.trans (top_side s))) h1 h2
  refine ⟨X, hX, h3.tail ⟨⟨open_cover (side_payload s), crosses sD (side_domain v s) le_rfl, fun _ => (side_counts (side_payload s)).2 le_rfl⟩, fun D hD hne => Or.inl ?_⟩, ?_⟩
  · obtain ⟨h6, h7⟩ := from_open' hD.1 rfl (fin D hD.2.1)
    exact other_side (side_payload s) h6 h7 hne (settles v s).symm
  · refine Set.eq_empty_iff_forall_notMem.2 fun D ⟨h6, h7, h8⟩ => ?_
    have h8 := h8 (stops sD (side_domain v s))
    have hp : D.payload = .open := by
      by_contra h; exact side_payload s (is_open (from_open h6 h)).2
    have h8 := (open_counts hp).1 h8
    have hle : ¬ D ≤ top s := fun h => absurd ((top_side s).trans_lt h6.1) h.not_gt
    change (heard (votes s)).ncard < 2 * (votedTwice (votes s) ∪ support (votes s) (votes s) D).ncard at h8
    rw [twice_none, support_eq] at h8
    simp [hle] at h8

theorem open_mem (v s) : makes s ∈ run.open P v s := by
  refine ⟨⟨by omega, rfl⟩, ?_⟩
  exact crosses (has_top (by omega)) (Or.inl ⟨has_top (by omega), Or.inr ⟨makes s, ⟨by omega, rfl⟩, le_rfl⟩⟩) le_rfl

theorem follows : run.Follows P where
  tree := ptree
  start _ _ := rfl
  genuine _ _ _ _ _ h := ⟨Or.inl trivial, fun _ => h⟩
  before _ _ _ _ := le_rfl
  keeps _ _ _ _ _ _ _ := le_rfl
  stores _ _ _ h := has_mono h
  roots _ _ := rfl
  climbs _ _ _ _ := le_rfl
  joined _ := le_rfl
  results s v _ C := by
    rw [look_eq v s 2 _ (by omega)]
    change (∃ D, C ≤ D ∧ _ ∧ Majority (ncards N4) s (votes s) (votes s) D) ↔ ∃ R, some (top s) = some R ∧ C ≤ R
    simp only [maj_iff]
    exact ⟨fun ⟨D, h1, _, h2⟩ => ⟨_, rfl, h1.trans h2⟩, fun ⟨R, h1, h2⟩ => ⟨top s, (Option.some.inj h1) ▸ h2, bot_le, le_rfl⟩⟩
  asleep _ _ h := absurd trivial h
  onParent s v Q hQ := by
    obtain ⟨h1, rfl⟩ := hQ
    refine ⟨side_top _, ?_⟩
    rw [show (makes (s - 1)).block = top s from congrArg top (by omega : s - 1 + 1 = s)]
    exact has_top (by omega)
  votes s v _ := by
    refine ⟨side s, ?_, Or.inl ⟨makes s, open_mem v s, rfl, rfl⟩, fun h => h.elim⟩
    rw [show run.view P.ballot v s = run.view twoProposals v s from rfl, view_eq]
    exact head v s (by omega) le_rfl
  proposes s p Q h := by
    obtain ⟨-, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨trivial, side_top s, (look_eq _ _ _ _ (by omega)).symm, side s, head _ s le_rfl (by omega), rfl⟩

theorem good (s) : run.Good P.toCount s where
  arrive _ _ _ _ := rfl
  blocks _ _ _ _ _ := has_top (by omega)
  majority := by change (∅ : Set N4).ncard < (Set.univ : Set N4).ncard; rw [card4, Set.ncard_empty]; omega
  relay _ _ _ _ _ _ _ _ := ⟨backed_of le_rfl, fun _ h _ => has_mono (by omega) h⟩
  earlier i _ _ _ _ _ _ := has_top (by omega)
  proposal x hx _ _ _ _ := ⟨hx.1, congrArg Prod.snd hx.2⟩

theorem runs : Runs 2 2 com id id run said record (fun _ => none) K Set.univ where
  ranks := fun _ _ h => h
  chain := follows
  placed := {
    genesis := rfl
    later := fun _ _ h => h
    proposal := fun s v Q hQ => by obtain ⟨h1, rfl⟩ := hQ; exact ⟨by change s - 1 + 1 = s; omega, rfl⟩
    start := fun _ _ X hX => hX.1
    missed := fun _ _ b hb => ⟨hb.1, fun h => by cases h⟩
    fits := fun _ s _ _ X hX => by rw [show X = top s from hX]; exact ⟨le_rfl, by simp⟩
    listed := fun s _ Q hQ _ X hX => by obtain ⟨-, rfl⟩ := hQ; rw [show X = top s from hX]; exact ⟨le_rfl, by simp⟩
    height := fun _ => rfl
    justified := fun _ _ _ h => by cases h
    leaving := fun _ _ _ _ h => h.elim }
  keeps _ _ _ _ _ _ _ := le_rfl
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
  enough := by rw [Set.compl_univ, Set.ncard_empty]; simp

theorem leads (s) : (outcome P run said).onlyLeader s 0 (makes s) :=
  ⟨⟨Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩, fun _ _ _ h => h.2⟩, fun _ _ _ _ _ _ _ _ => backed_of le_rfl⟩

theorem bothOccur : BothOccur := by
  have conf : ∀ v {C : Pl}, C ≤ top 3 → run.Confirms P v 3 C := fun v C hC => by
    obtain ⟨⟨R, h1, h2⟩, h3⟩ := (starts runs).2 2 0 (makes 2) ⟨fun i _ _ => good i, Nat.zero_le _, Or.inl rfl⟩ (leads 2) trivial 3 (by omega) (fun i _ _ => good i) v trivial
    exact ⟨⟨R, h1, hC.trans h2⟩, fun X hX => one_down ptree (h3 X hX) hC le_rfl⟩
  exact ⟨N4, Nat, inferInstance, inferInstance, inferInstance, onP, com, id, id, run, said, record, fun _ => none, K, runs, fun s => ⟨good s, rfl, 0, makes s, leads s⟩, 1, 2,
    fun _ => ⟨has_top (by change _ ∨ 4 * 1 < 4 * 1 + 1; omega), fun h => absurd (h.2 rfl).2 (by change ¬ 4 * 1 + 2 ≤ 4 * 1 + 1; omega)⟩, fun _ _ h => absurd (h.2 rfl).1 (by decide), 3,
    fun v => ⟨conf v (side_low (i := 1) (by omega)), conf v (side_low (i := 2) (by omega))⟩⟩

end Consensus.Layers.TodayEpbs.Turns
end
