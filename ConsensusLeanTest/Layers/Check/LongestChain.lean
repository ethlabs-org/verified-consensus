module
public import ConsensusLeanTest.Layers.Neutral.LongestChain
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

public section

/-! # A check of the claim about a longest-chain protocol

`safe` and `live` hold for all types and every depth, `occurs` for one choice of the types, and
`claim` is all of it.

**Safety.** Take the first slot in which a tip has lost a confirmed block, and the last honest block
below the fork. From there on every lone block has the height of a block of the others on one of the
two chains. A right serves each chain at most once, so the lone slots are at most twice the rights.

**Progress.** If no honest block since the offer is `depth` deep, the lone slots are at most `depth`
more than the rights.

Not part of the design and not measured. -/

namespace Consensus.Layers.LongestChain

variable {V B Tx : Type} [PartialOrder B] [OrderBot B] {r : Run V B}

/-! ## Heights on a chain -/

namespace Follows

theorem height_lt (h : Follows r) {a b : B} (hab : a < b) : r.height a < r.height b := by
  rw [(h.height a).1, (h.height b).1]
  exact Set.ncard_lt_ncard ⟨fun _ hx => lt_trans hx hab, fun hs => lt_irrefl a (hs hab)⟩
    (h.height b).2

theorem height_le (h : Follows r) {a b : B} (hab : a ≤ b) : r.height a ≤ r.height b :=
  hab.lt_or_eq.elim (fun hl => (h.height_lt hl).le) fun he => he ▸ le_rfl

/-- On one chain the lower block is below. -/
theorem lt_of_height (h : Follows r) {a b c : B} (ha : a ≤ c) (hb : b ≤ c)
    (hh : r.height a < r.height b) : a < b :=
  (h.tree a b c ha hb).elim
    (fun hab => hab.lt_of_ne fun he => absurd hh (he ▸ lt_irrefl _))
    fun hba => absurd (h.height_le hba) (not_le.mpr hh)

theorem eq_of_height (h : Follows r) {a b c : B} (ha : a ≤ c) (hb : b ≤ c)
    (hh : r.height a = r.height b) : a = b :=
  (h.tree a b c ha hb).elim
    (fun hab => hab.eq_of_not_lt fun hl => (h.height_lt hl).ne hh)
    fun hba => (hba.eq_of_not_lt fun hl => (h.height_lt hl).ne' hh).symm

theorem eq_of_slot (h : Follows r) {a b c : B} (ha : a ≤ c) (hb : b ≤ c)
    (hs : r.slot a = r.slot b) : a = b :=
  (h.tree a b c ha hb).elim
    (fun hab => hab.eq_of_not_lt fun hl => (h.slots _ _ hl).ne hs)
    fun hba => (hba.eq_of_not_lt fun hl => (h.slots _ _ hl).ne' hs).symm

theorem height_covBy (h : Follows r) {a b : B} (hab : a ⋖ b) : r.height b = r.height a + 1 := by
  have he : {x | x < b} = insert a {x | x < a} := by
    ext x
    refine ⟨fun hx => ?_, fun hx => hx.elim (fun e => e ▸ hab.lt) fun hl => lt_trans hl hab.lt⟩
    rcases h.tree x a b (le_of_lt hx) hab.le with hl | hl
    · exact hl.lt_or_eq.symm
    · exact .inl (hl.eq_of_not_lt fun hl => hab.2 hl hx).symm
  rw [(h.height b).1, (h.height a).1, he,
    Set.ncard_insert_of_notMem (s := {x | x < a}) (fun ha => lt_irrefl a ha) (h.height a).2]

/-- A chain has a block at every height. -/
theorem exists_height (h : Follows r) (b : B) {n : Nat} (hn : n ≤ r.height b) :
    ∃ a ≤ b, r.height a = n := by
  induction hm : r.height b generalizing b with
  | zero => exact ⟨b, le_rfl, by omega⟩
  | succ m ih =>
    rcases hn.eq_or_lt with rfl | hlt
    · exact ⟨b, le_rfl, rfl⟩
    have hne : {x | x < b}.Nonempty := by
      by_contra hc
      have := (h.height b).1
      rw [Set.not_nonempty_iff_eq_empty.mp hc, Set.ncard_empty] at this
      omega
    obtain ⟨a, ha⟩ := (h.height b).2.exists_maximal hne
    have hc : a ⋖ b := ⟨ha.prop, fun x hx hb => hx.not_ge (ha.le_of_ge hb hx.le)⟩
    have := h.height_covBy hc
    obtain ⟨x, hx, hh⟩ := ih a (by omega) (by omega)
    exact ⟨x, hx.trans hc.le, hh⟩

/-- The highest block with a property on a chain. -/
theorem exists_highest (h : Follows r) (T : B) {p : B → Prop} (hp : p ⊥) :
    ∃ a, (a ≤ T ∧ p a) ∧ ∀ x ≤ T, p x → r.height x ≤ r.height a := by
  have hf : {a | a ≤ T ∧ p a}.Finite :=
    ((h.height T).2.insert T).subset fun _ ha => ha.1.lt_or_eq.symm
  obtain ⟨a, ha, hm⟩ := hf.toFinset.exists_max_image r.height
    ⟨⊥, hf.mem_toFinset.mpr ⟨bot_le, hp⟩⟩
  exact ⟨a, hf.mem_toFinset.mp ha, fun x hx hpx => hm x (hf.mem_toFinset.mpr ⟨hx, hpx⟩)⟩

/-- Below a tip all blocks but genesis are of earlier slots. -/
theorem slot_lt (h : Follows r) {s : Nat} {v : V} (hv : v ∈ r.awake s) {x : B}
    (hx : x ≤ r.tip v s) (h0 : x ≠ ⊥) : r.slot x < s := by
  rcases h.past s v _ (h.longest s v hv).1 with he | hl
  · exact absurd (le_bot_iff.mp (he ▸ hx)) h0
  · exact (hx.lt_or_eq.elim (fun hl => (h.slots _ _ hl).le) fun he => he ▸ le_rfl).trans_lt hl

end Follows

/-! ## Honest blocks -/

/-- An honest validator made the block. -/
@[expose] def Honest (r : Run V B) (b : B) : Prop := ∃ v, (v, b) ∈ r.made (r.slot b)

/-- What the first half of `Sleepy` says. -/
@[expose] def Heard (r : Run V B) : Prop :=
  ∀ s t, s < t → ∀ v ∈ r.awake s, ∀ u ∈ r.awake t,
    r.known v s ⊆ r.known u t ∧ ∀ b, (v, b) ∈ r.made s → b ∈ r.known u t

namespace Follows

theorem honest_of_made (h : Follows r) {s : Nat} {v : V} {b : B} (hb : (v, b) ∈ r.made s) :
    r.slot b = s ∧ Honest r b := by
  have hs := (h.builds s v b hb).2.1
  exact ⟨hs, v, hs.symm ▸ hb⟩

theorem honest_ne_bot (h : Follows r) {b : B} (hb : Honest r b) : b ≠ ⊥ := by
  obtain ⟨v, hv⟩ := hb
  exact fun he => not_lt_bot (he ▸ (h.builds _ v b hv).2.2.lt)

theorem honest_or_other (h : Follows r) {b : B} (hb : b ≠ ⊥) :
    Honest r b ∨ 0 < r.others (r.slot b) :=
  h.rights _ b rfl (Nat.one_le_of_lt (h.slots _ _ (bot_lt_iff_ne_bot.mpr hb)))

theorem tip_mono (h : Follows r) (hd : Heard r) {s t : Nat} (hst : s < t) {v u : V}
    (hv : v ∈ r.awake s) (hu : u ∈ r.awake t) : r.height (r.tip v s) ≤ r.height (r.tip u t) :=
  (h.longest t u hu).2 _ ((hd s t hst v hv u hu).1 (h.longest s v hv).1)

theorem honest_le_tip (h : Follows r) (hd : Heard r) {b : B} (hb : Honest r b) {t : Nat}
    (hst : r.slot b < t) {u : V} (hu : u ∈ r.awake t) : r.height b ≤ r.height (r.tip u t) := by
  obtain ⟨v, hv⟩ := hb
  exact (h.longest t u hu).2 _
    ((hd _ t hst v (h.makes _ v (h.builds _ v b hv).1).1 u hu).2 b hv)

/-- Honest blocks of later slots are higher. -/
theorem honest_lt (h : Follows r) (hd : Heard r) {a b : B} (ha : Honest r a) (hb : Honest r b)
    (hs : r.slot a < r.slot b) : r.height a < r.height b := by
  obtain ⟨v, hv⟩ := hb
  obtain ⟨hm, -, hc⟩ := h.builds _ v b hv
  rw [h.height_covBy hc]
  exact Nat.lt_succ_of_le (h.honest_le_tip hd ha hs (h.makes _ v hm).1)

/-- A slot with one maker has one honest block. -/
theorem lone_block (h : Follows r) {s : Nat} (hs : (r.makers s).ncard = 1) :
    ∃ b, r.slot b = s ∧ Honest r b ∧ ∀ b', r.slot b' = s → Honest r b' → b' = b := by
  obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hs
  obtain ⟨-, b, hb⟩ := h.makes s v (hv ▸ rfl)
  obtain ⟨hbs, hbh⟩ := h.honest_of_made ((hb b).mpr rfl)
  refine ⟨b, hbs, hbh, fun b' hs' ⟨v', hv'⟩ => ?_⟩
  rw [hs'] at hv'
  have hm := (h.builds s v' b' hv').1
  rw [hv] at hm
  exact (hb b').mp (Set.mem_singleton_iff.mp hm ▸ hv')

/-- **Where to start counting**: `c` is slot 0 for genesis and the slot after an honest
block `a`. -/
theorem base (h : Follows r) (hd : Heard r) {a : B} (ha : a = ⊥ ∨ Honest r a) :
    ∃ c, (a = ⊥ ∧ c = 0 ∨ a ≠ ⊥ ∧ c = r.slot a + 1) ∧ (∀ x, a < x → c ≤ r.slot x) ∧
      ∀ x, Honest r x → c ≤ r.slot x → r.height a < r.height x := by
  rcases ha with rfl | ha
  · exact ⟨0, .inl ⟨rfl, rfl⟩, fun _ _ => Nat.zero_le _,
      fun x hx _ => h.height_lt (bot_lt_iff_ne_bot.mpr (h.honest_ne_bot hx))⟩
  · exact ⟨_, .inr ⟨h.honest_ne_bot ha, rfl⟩, fun x hx => h.slots _ _ hx,
      fun x hx hs => h.honest_lt hd ha hx hs⟩

end Follows

/-! ## Counting slots -/

theorem finite_slots {a b : Nat} {p : Nat → Prop} : {s | a ≤ s ∧ s ≤ b ∧ p s}.Finite :=
  (Set.finite_Icc a b).subset fun _ h => ⟨h.1, h.2.1⟩

/-- The slots in which others have a right are at most their rights. -/
theorem ncard_others_le (d : Drawn V) (a b : Nat) :
    {s | a ≤ s ∧ s ≤ b ∧ 0 < d.others s}.ncard ≤ rights d a b := by
  have he : {s | a ≤ s ∧ s ≤ b ∧ 0 < d.others s} =
      ((Finset.Icc a b).filter fun s => 0 < d.others s : Finset Nat) := by
    ext s; simp [and_assoc]
  rw [he, Set.ncard_coe_finset, Finset.card_eq_sum_ones]
  exact (Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

theorem lone_mono (d : Drawn V) {a b a' b' : Nat} (ha : a' ≤ a) (hb : b ≤ b') :
    lone d a b ≤ lone d a' b' :=
  Set.ncard_le_ncard (fun _ h => ⟨ha.trans h.1, h.2.1.trans hb, h.2.2⟩) finite_slots

theorem lone_le_makers (d : Drawn V) (a b : Nat) :
    lone d a b ≤ {s | a ≤ s ∧ s ≤ b ∧ (d.makers s).Nonempty}.ncard :=
  Set.ncard_le_ncard
    (fun _ h => ⟨h.1, h.2.1, Set.nonempty_of_ncard_ne_zero (by rw [h.2.2.1]; exact one_ne_zero)⟩)
    finite_slots

namespace Follows

/-- Blocks of one chain at the heights from `m + 1` to `n` have different slots. -/
theorem heights_le_slots (h : Follows r) {T : B} {m n : Nat} {S : Set Nat} (hS : S.Finite)
    (hT : ∀ x ≤ T, m < r.height x → r.height x ≤ n → r.slot x ∈ S) (hn : n ≤ r.height T) :
    n - m ≤ S.ncard := by
  have hex (k : Nat) : ∃ x, k ≤ n → x ≤ T ∧ r.height x = k := by
    by_cases hk : k ≤ n
    · obtain ⟨x, hx⟩ := h.exists_height T (hk.trans hn)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨⊥, fun hc => absurd hc hk⟩
  choose f hf using hex
  have := Set.ncard_le_ncard_of_injOn (s := (Finset.Ioc m n : Set Nat)) (t := S)
    (fun k => r.slot (f k)) (fun k hk => by
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp (Finset.mem_coe.mp hk)
      obtain ⟨hx, he⟩ := hf k h₂
      exact hT _ hx (he.symm ▸ h₁) (he.symm ▸ h₂))
    (fun k hk l hl he => by
      obtain ⟨hx, hk'⟩ := hf k (Finset.mem_Ioc.mp (Finset.mem_coe.mp hk)).2
      obtain ⟨hy, hl'⟩ := hf l (Finset.mem_Ioc.mp (Finset.mem_coe.mp hl)).2
      rw [← hk', ← hl', h.eq_of_slot hx hy he]) hS
  rwa [Set.ncard_coe_finset, Nat.card_Ioc] at this

/-- Lone blocks have different heights. -/
theorem lone_le_heights (h : Follows r) (hd : Heard r) {a b m n : Nat}
    (hh : ∀ x, Honest r x → a ≤ r.slot x → r.slot x ≤ b → m < r.height x ∧ r.height x ≤ n) :
    lone r.toDrawn a b ≤ n - m := by
  have hex (s : Nat) : ∃ x, (r.makers s).ncard = 1 → r.slot x = s ∧ Honest r x := by
    by_cases hs : (r.makers s).ncard = 1
    · obtain ⟨x, h₁, h₂, -⟩ := h.lone_block hs
      exact ⟨x, fun _ => ⟨h₁, h₂⟩⟩
    · exact ⟨⊥, fun hc => absurd hc hs⟩
  choose f hf using hex
  have := Set.ncard_le_ncard_of_injOn (t := (Finset.Ioc m n : Set Nat)) (fun s => r.height (f s))
    (s := {s | a ≤ s ∧ s ≤ b ∧ (r.makers s).ncard = 1 ∧ r.others s = 0})
    (fun s hs => by
      obtain ⟨h₁, h₂⟩ := hf s hs.2.2.1
      exact Finset.mem_coe.mpr (Finset.mem_Ioc.mpr (hh _ h₂ (h₁.symm ▸ hs.1) (h₁.symm ▸ hs.2.1))))
    (fun s hs t ht he => by
      obtain ⟨h₁, h₂⟩ := hf s hs.2.2.1
      obtain ⟨h₃, h₄⟩ := hf t ht.2.2.1
      rcases lt_trichotomy (r.slot (f s)) (r.slot (f t)) with hl | hl | hl
      · exact absurd he (h.honest_lt hd h₂ h₄ hl).ne
      · rw [← h₁, ← h₃, hl]
      · exact absurd he (h.honest_lt hd h₄ h₂ hl).ne') (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, Nat.card_Ioc] at this

/-- **One right can serve two chains, and no more.** If every lone block has the height of a block
of the others on one of two chains, the lone slots are at most twice the rights. -/
theorem lone_le_two (h : Follows r) (hd : Heard r) {a b : Nat} {T : Bool → B}
    (hT : ∀ x, Honest r x → a ≤ r.slot x → r.slot x ≤ b → (∀ y, r.slot y = r.slot x → Honest r y →
      y = x) → ∃ j, ∃ y ≤ T j, r.height y = r.height x ∧
        (a ≤ r.slot y ∧ r.slot y ≤ b ∧ 0 < r.others (r.slot y))) :
    lone r.toDrawn a b ≤ 2 * LongestChain.rights r.toDrawn a b := by
  have hex (s : Nat) : ∃ x, ∃ j, ∃ y, (a ≤ s ∧ s ≤ b ∧ (r.makers s).ncard = 1) →
      (r.slot x = s ∧ Honest r x) ∧ y ≤ T j ∧ r.height y = r.height x ∧
        (a ≤ r.slot y ∧ r.slot y ≤ b ∧ 0 < r.others (r.slot y)) := by
    by_cases hs : a ≤ s ∧ s ≤ b ∧ (r.makers s).ncard = 1
    · obtain ⟨x, rfl, h₂, hu⟩ := h.lone_block hs.2.2
      obtain ⟨j, y, hy⟩ := hT x h₂ hs.1 hs.2.1 hu
      exact ⟨x, j, y, fun _ => ⟨⟨rfl, h₂⟩, hy⟩⟩
    · exact ⟨⊥, true, ⊥, fun hc => absurd hc hs⟩
  choose f j g hf using hex
  let O : Set Nat := {s | a ≤ s ∧ s ≤ b ∧ 0 < r.others s}
  have := Set.ncard_le_ncard_of_injOn (t := (Set.univ : Set Bool) ×ˢ O)
    (s := {s | a ≤ s ∧ s ≤ b ∧ (r.makers s).ncard = 1 ∧ r.others s = 0})
    (fun s => (j s, r.slot (g s)))
    (fun s hs => ⟨trivial, (hf s ⟨hs.1, hs.2.1, hs.2.2.1⟩).2.2.2⟩)
    (fun s hs t ht he => by
      obtain ⟨⟨h₁, h₂⟩, hy, hh, -⟩ := hf s ⟨hs.1, hs.2.1, hs.2.2.1⟩
      obtain ⟨⟨h₃, h₄⟩, hz, hk, -⟩ := hf t ⟨ht.1, ht.2.1, ht.2.2.1⟩
      obtain ⟨hj, hs'⟩ := Prod.mk.inj he
      rw [← hj] at hz
      rw [h.eq_of_slot hy hz hs', hk] at hh
      rcases lt_trichotomy (r.slot (f s)) (r.slot (f t)) with hl | hl | hl
      · exact absurd hh.symm (h.honest_lt hd h₂ h₄ hl).ne
      · rw [← h₁, ← h₃, hl]
      · exact absurd hh (h.honest_lt hd h₄ h₂ hl).ne)
    (Set.finite_univ.prod finite_slots)
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool] at this
  exact this.trans (Nat.mul_le_mul_left 2 (ncard_others_le _ a b))

/-! ## Safety -/

/-- The fork: two chains of blocks of slots before `t`, both at least as high as every honest block
before `t` that is alone in its slot. A block that is `depth` deep in the first is on the second. -/
theorem no_fork (h : Follows r) {depth t : Nat} (hs : Sleepy depth r) {T₁ T₂ b : B}
    (hslot₁ : ∀ x ≤ T₁, x ≠ ⊥ → r.slot x < t) (hslot₂ : ∀ x ≤ T₂, x ≠ ⊥ → r.slot x < t)
    (htop₁ : ∀ x, Honest r x → r.slot x < t → (∀ y, r.slot y = r.slot x → Honest r y → y = x) →
      r.height x ≤ r.height T₁)
    (htop₂ : ∀ x, Honest r x → r.slot x < t → (∀ y, r.slot y = r.slot x → Honest r y → y = x) →
      r.height x ≤ r.height T₂)
    (hb : b ≤ T₁) (hdeep : r.height b + depth ≤ r.height T₁) : b ≤ T₂ := by
  by_contra hn
  have hd : Heard r := hs.1
  have hbt := hslot₁ b hb fun he => hn (he ▸ bot_le)
  -- the last honest block below the fork, or genesis
  obtain ⟨a, ⟨ha₁, ha₂, hah⟩, hmax⟩ :=
    h.exists_highest T₁ (p := fun x => x ≤ T₂ ∧ (x = ⊥ ∨ Honest r x)) ⟨bot_le, .inl rfl⟩
  have hab : r.height a < r.height b := by
    by_contra hc
    rcases h.tree a b T₁ ha₁ hb with hl | hl
    · exact hn (hl.lt_or_eq.elim (fun hl => absurd (h.height_lt hl) hc) (fun he => he ▸ ha₂))
    · exact hn (hl.trans ha₂)
  obtain ⟨c, -, hc₁, hc₂⟩ := h.base hd hah
  have hrange {T x : B} (haT : a ≤ T) (hT : ∀ x ≤ T, x ≠ ⊥ → r.slot x < t) (hx : x ≤ T)
      (hh : r.height a < r.height x) : x ≠ ⊥ ∧ c ≤ r.slot x ∧ r.slot x ≤ t - 1 := by
    have hl := h.lt_of_height haT hx hh
    have h0 : x ≠ ⊥ := (bot_le.trans_lt hl).ne'
    exact ⟨h0, hc₁ x hl, Nat.le_sub_one_of_lt (hT x hx h0)⟩
  -- the rights are too few for the fork
  have hlone : lone r.toDrawn c (t - 1) ≤ 2 * LongestChain.rights r.toDrawn c (t - 1) := by
    refine h.lone_le_two hd (T := fun j => bif j then T₁ else T₂) fun x hx hcx hxt hu => ?_
    have hxt' : r.slot x < t := by omega
    have hax := hc₂ x hx hcx
    obtain ⟨y, hy, hyh⟩ := h.exists_height T₁ (htop₁ x hx hxt' hu)
    obtain ⟨z, hz, hzh⟩ := h.exists_height T₂ (htop₂ x hx hxt' hu)
    have hy' := hrange ha₁ hslot₁ hy (hyh.symm ▸ hax)
    have hz' := hrange ha₂ hslot₂ hz (hzh.symm ▸ hax)
    -- an honest block of this height is the lone block itself
    have same {w : B} (hw : Honest r w) (hwh : r.height w = r.height x) : w = x := by
      rcases lt_trichotomy (r.slot w) (r.slot x) with hl | hl | hl
      · exact absurd hwh (h.honest_lt hd hw hx hl).ne
      · exact hu w hl hw
      · exact absurd hwh (h.honest_lt hd hx hw hl).ne'
    rcases h.honest_or_other hy'.1 with hyo | hyo
    · rcases h.honest_or_other hz'.1 with hzo | hzo
      · have := hmax x (same hyo hyh ▸ hy) ⟨same hzo hzh ▸ hz, .inr hx⟩
        omega
      · exact ⟨false, z, hz, hzh, hz'.2.1, hz'.2.2, hzo⟩
    · exact ⟨true, y, hy, hyh, hy'.2.1, hy'.2.2, hyo⟩
  -- the chain above the fork is long enough for `Sleepy`
  have hlong := h.heights_le_slots (T := T₁) (m := r.height a) (n := r.height T₁)
    (S := {s | c ≤ s ∧ s ≤ t - 1 ∧ (r.makers s).Nonempty} ∪
      {s | c ≤ s ∧ s ≤ t - 1 ∧ 0 < r.others s})
    (finite_slots.union finite_slots) (fun x hx hh _ => by
      obtain ⟨h0, h₁, h₂⟩ := hrange ha₁ hslot₁ hx hh
      exact (h.honest_or_other h0).imp
        (fun ⟨v, hv⟩ => ⟨h₁, h₂, v, (h.builds _ v x hv).1⟩) fun ho => ⟨h₁, h₂, ho⟩) le_rfl
  have hunion := hlong.trans (Set.ncard_union_le _ _)
  have hoth := ncard_others_le r.toDrawn c (t - 1)
  have := hs.2 c (t - 1) (by omega)
  omega

/-- **A confirmed block stays on every tip.** -/
theorem stays_confirmed (h : Follows r) {depth s : Nat} (hs : Sleepy depth r) {v : V}
    (hv : v ∈ r.awake s) {b : B} (hb : b ≤ r.tip v s)
    (hdeep : r.height b + depth ≤ r.height (r.tip v s)) {t : Nat} (hst : s ≤ t) {u : V}
    (hu : u ∈ r.awake t) : b ≤ r.tip u t := by
  classical
  have hd : Heard r := hs.1
  induction t using Nat.strong_induction_on generalizing u with
  | _ t ih =>
    have htop : ∀ x, Honest r x → r.slot x < t → (∀ y, r.slot y = r.slot x → Honest r y → y = x) →
        r.height x ≤ r.height (r.tip u t) := fun x hx hl _ => h.honest_le_tip hd hx hl hu
    have hslot : ∀ x ≤ r.tip u t, x ≠ ⊥ → r.slot x < t := fun x hx h0 => h.slot_lt hu hx h0
    by_cases hm : ∃ y, Honest r y ∧ s ≤ r.slot y ∧ r.slot y < t
    · -- the last honest block before `t` is on the confirmed block
      let P (n : Nat) : Prop := ∃ y, Honest r y ∧ s ≤ n ∧ n < t ∧ r.slot y = n
      obtain ⟨y₀, h₀, hs₀, ht₀⟩ := hm
      have hP := Nat.findGreatest_spec (P := P) ht₀.le ⟨y₀, h₀, hs₀, ht₀, rfl⟩
      have hG := fun n => Nat.findGreatest_is_greatest (P := P) (n := t) (k := n)
      obtain ⟨y, hy, hsy, hyt, hye⟩ := hP
      rw [← hye] at hsy hyt hG
      obtain ⟨w, hw⟩ := id hy
      obtain ⟨hwm, -, hc⟩ := h.builds _ w y hw
      have hwa := (h.makes _ w hwm).1
      have hble := ih _ hyt hsy hwa
      have hlast : ∀ x, Honest r x → r.slot x < t →
          (∀ y, r.slot y = r.slot x → Honest r y → y = x) → r.height x ≤ r.height y := by
        intro x hx hxt hu
        rcases lt_trichotomy (r.slot x) (r.slot y) with hl | hl | hl
        · exact (h.honest_lt hd hx hy hl).le
        · rw [hu y hl.symm hy]
        · exact absurd ⟨x, hx, hsy.trans hl.le, hxt, rfl⟩ (hG _ hl hxt.le)
      -- of this block and the tip that confirmed `b`, take the higher one
      by_cases hle : r.height (r.tip v s) ≤ r.height y
      · refine h.no_fork hs ?_ hslot hlast htop (hble.trans hc.le) (hdeep.trans hle)
        intro x hx _
        exact (hx.lt_or_eq.elim (fun hl => (h.slots _ _ hl).le) fun he => he ▸ le_rfl).trans_lt hyt
      · exact h.no_fork hs (fun x hx h0 => (h.slot_lt hv hx h0).trans_le hst) hslot
          (fun x hx hxt hu => (hlast x hx hxt hu).trans (not_le.mp hle).le) htop hb hdeep
    · refine h.no_fork hs (fun x hx h0 => (h.slot_lt hv hx h0).trans_le hst) hslot
        (fun x hx hl _ => h.honest_le_tip hd hx ?_ hv) htop hb hdeep
      by_contra hc
      exact hm ⟨x, hx, not_lt.mp hc, hl⟩

/-! ## Progress -/

/-- **Every item gets in**: in a lucky stretch from slot `a` on, an honest block becomes `depth`
deep. -/
theorem exists_deep (h : Follows r) {depth i a t : Nat} (hs : Sleepy depth r)
    (hl : 2 * LongestChain.rights r.toDrawn a (a + i) + 2 * depth < lone r.toDrawn a (a + i))
    (hat : a + i < t) {v : V} (hv : v ∈ r.awake t) :
    ∃ b ≤ r.tip v t, Honest r b ∧ a ≤ r.slot b ∧ r.height b + depth ≤ r.height (r.tip v t) := by
  by_contra hn
  have hd : Heard r := hs.1
  -- the last honest block on the chain before slot `a`, or genesis
  obtain ⟨m, ⟨hm, hmh⟩, hmax⟩ :=
    h.exists_highest (r.tip v t) (p := fun x => x = ⊥ ∨ Honest r x ∧ r.slot x < a) (.inl rfl)
  obtain ⟨c, hc, hc₁, hc₂⟩ := h.base hd (hmh.imp_right And.left)
  have hca : c ≤ a := by
    rcases hc with ⟨-, rfl⟩ | ⟨h0, rfl⟩
    · exact Nat.zero_le _
    · exact (hmh.resolve_left h0).2
  have hup : lone r.toDrawn c (t - 1) ≤ r.height (r.tip v t) - r.height m :=
    h.lone_le_heights hd fun x hx h₁ h₂ => ⟨hc₂ x hx h₁, h.honest_le_tip hd hx (by omega) hv⟩
  have hdown := h.heights_le_slots (T := r.tip v t) (m := r.height m)
    (n := r.height (r.tip v t) - depth) (S := {s | c ≤ s ∧ s ≤ t - 1 ∧ 0 < r.others s})
    finite_slots (fun x hx h₁ h₂ => by
      have hlt := h.lt_of_height hm hx h₁
      have h0 : x ≠ ⊥ := (bot_le.trans_lt hlt).ne'
      have hxt := h.slot_lt hv hx h0
      refine ⟨hc₁ x hlt, by omega, (h.honest_or_other h0).resolve_left fun hh => ?_⟩
      by_cases hxa : r.slot x < a
      · exact absurd (hmax x hx (.inr ⟨hh, hxa⟩)) (not_le.mpr h₁)
      · exact hn ⟨x, hx, hh, not_lt.mp hxa, by omega⟩) (Nat.sub_le _ _)
  have hoth := ncard_others_le r.toDrawn c (t - 1)
  have hmono := lone_mono r.toDrawn hca (Nat.le_sub_one_of_lt hat)
  have := lone_le_makers r.toDrawn c (t - 1)
  have := hs.2 c (t - 1) (by omega)
  omega

end Follows

/-- **Safety**, for all types and every depth. -/
theorem safe {txs : B → Set Tx} {depth : Nat} (r : (system V B Tx txs depth).Run)
    (h : Follows r.1.1) (hs : Sleepy depth r.1.1) (f : V → Nat → Set B)
    (hf : f = fun v s => {b | b ≤ r.1.1.tip v s ∧
      r.1.1.height b + depth ≤ r.1.1.height (r.1.1.tip v s)}) :
    ((system V B Tx txs depth).shown r).Safe f 0 := by
  subst hf
  -- a later tip that is as high confirms at least as much
  have key {i j : Nat} (hij : i ≤ j) {u v : V} (hu : u ∈ r.1.1.awake i) (hv : v ∈ r.1.1.awake j)
      (hh : r.1.1.height (r.1.1.tip u i) ≤ r.1.1.height (r.1.1.tip v j)) :
      {b | b ≤ r.1.1.tip u i ∧ r.1.1.height b + depth ≤ r.1.1.height (r.1.1.tip u i)} ⊆
        {b | b ≤ r.1.1.tip v j ∧ r.1.1.height b + depth ≤ r.1.1.height (r.1.1.tip v j)} :=
    fun b hb => ⟨h.stays_confirmed hs hu hb.1 hb.2 hij hv, hb.2.trans hh⟩
  refine ⟨fun u v i j _ _ _ _ hu hv => ?_, fun v i j _ _ hij _ _ hi hj => ?_⟩
  · change u ∈ r.1.1.awake i at hu
    change v ∈ r.1.1.awake j at hv
    rcases lt_trichotomy i j with hl | rfl | hl
    · exact .inl (key hl.le hu hv (h.tip_mono hs.1 hl hu hv))
    · exact (le_total _ _).imp (key le_rfl hu hv) (key le_rfl hv hu)
    · exact .inr (key hl.le hv hu (h.tip_mono hs.1 hl hv hu))
  · rcases hij.eq_or_lt with rfl | hl
    · exact subset_rfl
    · exact key hij hi hj (h.tip_mono hs.1 hl hi hj)

/-- **Progress**, for all types and every depth. -/
theorem live {txs : B → Set Tx} {depth i : Nat} (r : (system V B Tx txs depth).Run)
    (h : Follows r.1.1) (hs : Sleepy depth r.1.1)
    (hl : Lucky (txs := txs) depth r.1.1.toDrawn i 0 none) (f : V → Nat → Set B)
    (hf : f = fun v s => {b | b ≤ r.1.1.tip v s ∧
      r.1.1.height b + depth ≤ r.1.1.height (r.1.1.tip v s)}) :
    ((system V B Tx txs depth).shown r).Live f 0
      ((system V B Tx txs depth).delays r (pace.latency i + 1)) := by
  subst hf
  intro x t t' hx ht _ v hv
  obtain ⟨ht0, hx⟩ := hx
  have hdelay : (system V B Tx txs depth).delays r (pace.latency i + 1) =
      ((i + 1 + 1 : Nat) : Int) := mul_one _
  rw [hdelay] at ht
  obtain ⟨b, hb, ⟨w, hw⟩, hab, hdeep⟩ := h.exists_deep hs (hl t.toNat) (t := t'.toNat) (by omega) hv
  obtain ⟨a, ha, hxa⟩ := r.2 _ w b hw x (hx _ hab w (h.makes _ w (h.builds _ w b hw).1).1)
  exact ⟨a, ⟨ha.trans hb, (Nat.add_le_add_right (h.height_le ha) _).trans hdeep⟩, hxa⟩

/-- **The guarantee**, for all types and every depth. -/
theorem goesOn (txs : B → Set Tx) (depth : Nat) : (system V B Tx txs depth).Promises .available
    (GoesOn (fun r => Sleepy depth r.1.1) (Lucky depth) pace) := by
  rintro f hf r hr
  obtain rfl := Option.some.inj hf
  exact .inr ⟨fun hs => safe r hr hs _ rfl, fun i hs hl => live r hr hs hl _ rfl⟩

/-! ## No run is lucky at a small pace -/

theorem Follows.makers_zero {r : Run V B} (h : Follows r) : r.makers 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun v hv => ?_
  obtain ⟨ha, b, hb⟩ := h.makes 0 v hv
  obtain ⟨-, hs, hc⟩ := h.builds 0 v b ((hb b).mpr rfl)
  have := h.slots _ _ hc.lt
  omega

/-- Slot 0 is never lone, so a stretch of `i + 1` slots from 0 has at most `i` lone slots. -/
theorem Follows.lone_le {r : Run V B} (h : Follows r) (i : Nat) : lone r.toDrawn 0 i ≤ i := by
  have hs : {s | 0 ≤ s ∧ s ≤ i ∧ (r.makers s).ncard = 1 ∧ r.others s = 0} ⊆
      (Finset.Icc 1 i : Set Nat) := by
    rintro s ⟨-, hi, hm, -⟩
    rcases Nat.eq_zero_or_pos s with rfl | hp
    · rw [h.makers_zero, Set.ncard_empty] at hm; omega
    · exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hp, hi⟩)
  have := Set.ncard_le_ncard hs (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel] at this

/-- **The situation occurs at no pace up to `2 * depth`.** -/
theorem not_occurs (txs : B → Set Tx) {depth i : Nat} (hi : i ≤ 2 * depth) :
    ¬ GoesOn.Occurs (system V B Tx txs depth) (fun r => Sleepy depth r.1.1) (Lucky depth)
      pace i := by
  rintro ⟨r, ⟨hr, -⟩, -, hl, -⟩
  have h₁ := Follows.lone_le hr i
  have h₂ : 2 * rights r.1.1.toDrawn 0 (0 + i) + 2 * depth < lone r.1.1.toDrawn 0 (0 + i) := hl 0
  rw [Nat.zero_add] at h₂
  omega

/-! ## One chain, one node, always awake -/

/-- Every slot from 1 on has a block of the one node, on the block of the slot before. -/
@[expose] def steady : Run Unit Nat where
  makers s := {_v | 1 ≤ s}
  others _ := 0
  height b := b
  awake _ := Set.univ
  made s := {p | p.2 = s ∧ 1 ≤ s}
  slot b := b
  known _ s := {b | b = 0 ∨ b < s}
  tip _ s := s - 1

theorem steady_follows : Follows steady where
  tree a b _ _ _ := le_total a b
  height b := by
    have h : {a : Nat | a < b} = (Finset.range b : Set Nat) := by ext; simp
    refine ⟨?_, h ▸ Finset.finite_toSet _⟩
    rw [h, Set.ncard_coe_finset, Finset.card_range]; rfl
  slots _ _ h := h
  past _ _ _ h := h
  longest s v _ := by
    refine ⟨?_, fun b hb => ?_⟩
    · change s - 1 = 0 ∨ s - 1 < s; omega
    · change b = 0 ∨ b < s at hb; change b ≤ s - 1; omega
  keeps s v _ _ b hb := by
    change b = 0 ∨ b < s at hb; change b = 0 ∨ b < s + 1; omega
  stays s v _ _ h := h
  makes s v hv := ⟨trivial, s, fun b' => ⟨fun h => h.1, fun h => ⟨h, hv⟩⟩⟩
  builds s v b h := by
    obtain ⟨rfl, hs⟩ : b = s ∧ 1 ≤ s := h
    exact ⟨hs, rfl, Nat.covBy_iff_add_one_eq.mpr (Nat.sub_add_cancel hs)⟩
  rights s b h hs := .inl ⟨(), h, hs⟩

theorem ncard_unit {p : Prop} (h : p) : {_v : Unit | p}.ncard = 1 := by
  rw [show {_v : Unit | p} = {()} by ext; simp [h], Set.ncard_singleton]

/-- The transaction is in every block but genesis. -/
@[expose] def everywhere (b : Nat) : Set Unit := {_x | 1 ≤ b}

/-- **The situation occurs at every pace above `2 * depth`**, for `depth ≥ 1`. -/
theorem occurs {depth i : Nat} (hd : 1 ≤ depth) (hi : 2 * depth < i) :
    GoesOn.Occurs (system Unit Nat Unit everywhere depth) (fun r => Sleepy depth r.1.1)
      (Lucky depth) pace i := by
  have hr (a b : Nat) : rights steady.toDrawn a b = 0 := Finset.sum_eq_zero fun _ _ => rfl
  refine ⟨⟨(steady, fun _ _ => Set.univ), ?_⟩, ⟨steady_follows, not_false⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s v b h x _
    obtain ⟨rfl, hs⟩ : b = s ∧ 1 ≤ s := h
    exact ⟨b, le_rfl, hs⟩
  · intro s t hst v _ u _
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · change b = 0 ∨ b < s at hb; change b = 0 ∨ b < t; omega
    · obtain ⟨rfl, -⟩ : b = s ∧ 1 ≤ s := hb
      exact .inr hst
  · intro a b h
    change depth ≤ _ + rights steady.toDrawn a b at h
    change 2 * rights steady.toDrawn a b < lone steady.toDrawn a b
    rw [hr] at h ⊢
    have he : {s | a ≤ s ∧ s ≤ b ∧ (steady.makers s).Nonempty} ⊆
        {s | a ≤ s ∧ s ≤ b ∧ (steady.makers s).ncard = 1 ∧ steady.others s = 0} :=
      fun s ⟨h₁, h₂, _, h₃⟩ => ⟨h₁, h₂, ncard_unit h₃, rfl⟩
    have := Set.ncard_le_ncard he ((Set.finite_Icc a b).subset fun s h => ⟨h.1, h.2.1⟩)
    unfold lone
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hd h) this
  · intro a
    change 2 * rights steady.toDrawn a (a + i) + 2 * depth < lone steady.toDrawn a (a + i)
    rw [hr]
    have hs : (Finset.Icc (a + 1) (a + i) : Set Nat) ⊆
        {s | a ≤ s ∧ s ≤ a + i ∧ (steady.makers s).ncard = 1 ∧ steady.others s = 0} := by
      intro s h
      rw [Finset.mem_coe, Finset.mem_Icc] at h
      exact ⟨by omega, h.2, ncard_unit (show 1 ≤ s by omega), rfl⟩
    have := Set.ncard_le_ncard hs ((Set.finite_Icc a (a + i)).subset fun s h => ⟨h.1, h.2.1⟩)
    rw [Set.ncard_coe_finset, Nat.card_Icc] at this
    unfold lone
    omega
  · exact ⟨(), 0, _, (), ⟨le_rfl, fun _ _ _ _ => trivial⟩, le_rfl, trivial, trivial⟩

/-- **The claim**, for one choice of the types and every depth. -/
theorem claim (depth : Nat) : Claim Unit Nat Unit everywhere depth :=
  fun hd => ⟨goesOn _ _, fun _ hi => occurs hd hi⟩

end Consensus.Layers.LongestChain
end
