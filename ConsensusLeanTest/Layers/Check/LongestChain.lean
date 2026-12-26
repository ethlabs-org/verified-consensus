module
public import ConsensusLeanTest.Layers.Neutral.LongestChain
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

public section

/-! # A check of the claim about a longest-chain protocol

The guarantees hold for all types, `goesOn` and `lasts` at every depth, and `safeAgain` and
`liveAgain` at every depth of at least 1. The situations occur (`occurs`, `occurs_again`,
`occurs_outage`) if there are two nodes and the blocks form a tree with an infinite chain that has a
transaction in it. `claim_iff` shows that the claim holds for these types and for no others.
`contest_occurs` is a run in which a block of the others displaces an honest one.

**Safety.** Take the first slot in which a tip has lost a confirmed block, and the last honest block
below the fork. From there on every lone block has the height of a block of the others on one of the
two chains. A right serves each chain at most once, so the lone slots are at most twice the rights.

**Progress.** If no honest block since the offer is `depth` deep, the lone slots are at most `depth`
more than the rights.

**Recovery and outages.** The count is the same if it takes only the lone slots in which the network
works (`loneIn`, `Few`). After a disturbance they have to make up for all rights from before
(`Healthy.few`), and in an outage for the rights in it.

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

/-- What `Delivers` says about blocks. -/
@[expose] def Heard (calm : Nat → Prop) (r : Run V B) : Prop :=
  ∀ s t, s < t → calm s ∨ calm t → ∀ v ∈ r.awake s, ∀ u ∈ r.awake t,
    r.known v s ⊆ r.known u t ∧ ∀ b, (v, b) ∈ r.made s → b ∈ r.known u t

/-- Every block up to `T` but genesis is honest or uses a right of the others. -/
@[expose] def Seen (r : Run V B) (T : B) : Prop :=
  ∀ b ≤ T, b ≠ ⊥ → Honest r b ∨ 0 < r.others (r.slot b)

/-- The lone slots from `a` to `b` in which the network works. -/
noncomputable def loneIn (calm : Nat → Prop) (d : Drawn V) (a b : Nat) : Nat :=
  {s | a ≤ s ∧ s ≤ b ∧ calm s ∧ (d.makers s).ncard = 1 ∧ d.others s = 0}.ncard

/-- What is confirmed in slot `m` is not lost: in every long stretch around it the lone slots in
which the network works are more than twice the others' rights. -/
@[expose] def Few (calm : Nat → Prop) (depth : Nat) (d : Drawn V) (m : Nat) : Prop :=
  ∀ a b, a < m → m ≤ b + 1 → Long depth d a b → 2 * rights d a b < loneIn calm d a b

omit [PartialOrder B] [OrderBot B] in
theorem Delivers.heard {calm : Nat → Prop} {I : Intake V Tx} (hs : Delivers calm r I) :
    Heard calm r :=
  fun s t hst hc v hv u hu => ⟨(hs s t hst hc v hv u hu).1, (hs s t hst hc v hv u hu).2.1⟩

variable {calm : Nat → Prop}

namespace Follows

theorem honest_of_made (h : Follows r) {s : Nat} {v : V} {b : B} (hb : (v, b) ∈ r.made s) :
    r.slot b = s ∧ Honest r b := by
  have hs := (h.builds s v b hb).2.1
  exact ⟨hs, v, hs.symm ▸ hb⟩

theorem honest_ne_bot (h : Follows r) {b : B} (hb : Honest r b) : b ≠ ⊥ := by
  obtain ⟨v, hv⟩ := hb
  exact fun he => not_lt_bot (he ▸ (h.builds _ v b hv).2.2.lt)

theorem tip_seen (h : Follows r) {s : Nat} {v : V} (hv : v ∈ r.awake s) : Seen r (r.tip v s) :=
  h.rights v s _ (h.longest s v hv).1

theorem honest_seen (h : Follows r) {y : B} (hy : Honest r y) : Seen r y := by
  intro b hb h0
  rcases hb.lt_or_eq with hl | rfl
  · obtain ⟨w, hw⟩ := id hy
    obtain ⟨hm, -, hc⟩ := h.builds _ w y hw
    refine h.tip_seen (h.makes _ w hm).1 b ?_ h0
    exact (h.tree b _ y hb hc.le).elim id fun h' =>
      h'.lt_or_eq.elim (fun h' => absurd hl (hc.2 h')) fun e => e.ge
  · exact .inl hy

theorem tip_mono (h : Follows r) (hd : Heard calm r) {s t : Nat} (hst : s < t)
    (hc : calm s ∨ calm t) {v u : V}
    (hv : v ∈ r.awake s) (hu : u ∈ r.awake t) : r.height (r.tip v s) ≤ r.height (r.tip u t) :=
  (h.longest t u hu).2 _ ((hd s t hst hc v hv u hu).1 (h.longest s v hv).1)

theorem honest_le_tip (h : Follows r) (hd : Heard calm r) {b : B} (hb : Honest r b) {t : Nat}
    (hst : r.slot b < t) (hc : calm (r.slot b) ∨ calm t) {u : V} (hu : u ∈ r.awake t) :
    r.height b ≤ r.height (r.tip u t) := by
  obtain ⟨v, hv⟩ := hb
  exact (h.longest t u hu).2 _
    ((hd _ t hst hc v (h.makes _ v (h.builds _ v b hv).1).1 u hu).2 b hv)

/-- Honest blocks of later slots are higher. -/
theorem honest_lt (h : Follows r) (hd : Heard calm r) {a b : B} (ha : Honest r a)
    (hb : Honest r b) (hs : r.slot a < r.slot b) (hc : calm (r.slot a) ∨ calm (r.slot b)) :
    r.height a < r.height b := by
  obtain ⟨v, hv⟩ := hb
  obtain ⟨hm, -, hv⟩ := h.builds _ v b hv
  rw [h.height_covBy hv]
  exact Nat.lt_succ_of_le (h.honest_le_tip hd ha hs hc (h.makes _ v hm).1)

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
theorem base (h : Follows r) (hd : Heard calm r) {a : B} (ha : a = ⊥ ∨ Honest r a) :
    ∃ c, (a = ⊥ ∧ c = 0 ∨ a ≠ ⊥ ∧ c = r.slot a + 1) ∧ (∀ x, a < x → c ≤ r.slot x) ∧
      ∀ x, Honest r x → calm (r.slot x) → c ≤ r.slot x → r.height a < r.height x := by
  rcases ha with rfl | ha
  · exact ⟨0, .inl ⟨rfl, rfl⟩, fun _ _ => Nat.zero_le _,
      fun x hx _ _ => h.height_lt (bot_lt_iff_ne_bot.mpr (h.honest_ne_bot hx))⟩
  · exact ⟨_, .inr ⟨h.honest_ne_bot ha, rfl⟩, fun x hx => h.slots _ _ hx,
      fun x hx hc hs => h.honest_lt hd ha hx hs (.inr hc)⟩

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
theorem lone_le_heights (h : Follows r) (hd : Heard calm r) {a b m n : Nat}
    (hh : ∀ x, Honest r x → calm (r.slot x) → a ≤ r.slot x → r.slot x ≤ b →
      m < r.height x ∧ r.height x ≤ n) :
    loneIn calm r.toDrawn a b ≤ n - m := by
  have hex (s : Nat) : ∃ x, (r.makers s).ncard = 1 → r.slot x = s ∧ Honest r x := by
    by_cases hs : (r.makers s).ncard = 1
    · obtain ⟨x, h₁, h₂, -⟩ := h.lone_block hs
      exact ⟨x, fun _ => ⟨h₁, h₂⟩⟩
    · exact ⟨⊥, fun hc => absurd hc hs⟩
  choose f hf using hex
  have := Set.ncard_le_ncard_of_injOn (t := (Finset.Ioc m n : Set Nat)) (fun s => r.height (f s))
    (s := {s | a ≤ s ∧ s ≤ b ∧ calm s ∧ (r.makers s).ncard = 1 ∧ r.others s = 0})
    (fun s hs => by
      obtain ⟨h₁, h₂⟩ := hf s hs.2.2.2.1
      exact Finset.mem_coe.mpr (Finset.mem_Ioc.mpr
        (hh _ h₂ (h₁.symm ▸ hs.2.2.1) (h₁.symm ▸ hs.1) (h₁.symm ▸ hs.2.1))))
    (fun s hs t ht he => by
      obtain ⟨h₁, h₂⟩ := hf s hs.2.2.2.1
      obtain ⟨h₃, h₄⟩ := hf t ht.2.2.2.1
      rcases lt_trichotomy (r.slot (f s)) (r.slot (f t)) with hl | hl | hl
      · exact absurd he (h.honest_lt hd h₂ h₄ hl (.inl (h₁.symm ▸ hs.2.2.1))).ne
      · rw [← h₁, ← h₃, hl]
      · exact absurd he (h.honest_lt hd h₄ h₂ hl (.inl (h₃.symm ▸ ht.2.2.1))).ne')
    (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, Nat.card_Ioc] at this

/-- **One right can serve two chains, and no more.** If every lone block has the height of a block
of the others on one of two chains, the lone slots are at most twice the rights. -/
theorem lone_le_two (h : Follows r) (hd : Heard calm r) {a b : Nat} {T : Bool → B}
    (hT : ∀ x, Honest r x → calm (r.slot x) → a ≤ r.slot x → r.slot x ≤ b →
      (∀ y, r.slot y = r.slot x → Honest r y → y = x) → ∃ j, ∃ y ≤ T j, r.height y = r.height x ∧
        (a ≤ r.slot y ∧ r.slot y ≤ b ∧ 0 < r.others (r.slot y))) :
    loneIn calm r.toDrawn a b ≤ 2 * LongestChain.rights r.toDrawn a b := by
  have hex (s : Nat) : ∃ x, ∃ j, ∃ y, (a ≤ s ∧ s ≤ b ∧ calm s ∧ (r.makers s).ncard = 1) →
      (r.slot x = s ∧ Honest r x) ∧ y ≤ T j ∧ r.height y = r.height x ∧
        (a ≤ r.slot y ∧ r.slot y ≤ b ∧ 0 < r.others (r.slot y)) := by
    by_cases hs : a ≤ s ∧ s ≤ b ∧ calm s ∧ (r.makers s).ncard = 1
    · obtain ⟨x, rfl, h₂, hu⟩ := h.lone_block hs.2.2.2
      obtain ⟨j, y, hy⟩ := hT x h₂ hs.2.2.1 hs.1 hs.2.1 hu
      exact ⟨x, j, y, fun _ => ⟨⟨rfl, h₂⟩, hy⟩⟩
    · exact ⟨⊥, true, ⊥, fun hc => absurd hc hs⟩
  choose f j g hf using hex
  let O : Set Nat := {s | a ≤ s ∧ s ≤ b ∧ 0 < r.others s}
  have := Set.ncard_le_ncard_of_injOn (t := (Set.univ : Set Bool) ×ˢ O)
    (s := {s | a ≤ s ∧ s ≤ b ∧ calm s ∧ (r.makers s).ncard = 1 ∧ r.others s = 0})
    (fun s => (j s, r.slot (g s)))
    (fun s hs => ⟨trivial, (hf s ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩).2.2.2⟩)
    (fun s hs t ht he => by
      obtain ⟨⟨h₁, h₂⟩, hy, hh, -⟩ := hf s ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
      obtain ⟨⟨h₃, h₄⟩, hz, hk, -⟩ := hf t ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
      obtain ⟨hj, hs'⟩ := Prod.mk.inj he
      rw [← hj] at hz
      rw [h.eq_of_slot hy hz hs', hk] at hh
      rcases lt_trichotomy (r.slot (f s)) (r.slot (f t)) with hl | hl | hl
      · exact absurd hh.symm (h.honest_lt hd h₂ h₄ hl (.inl (h₁.symm ▸ hs.2.2.1))).ne
      · rw [← h₁, ← h₃, hl]
      · exact absurd hh (h.honest_lt hd h₄ h₂ hl (.inl (h₃.symm ▸ ht.2.2.1))).ne)
    (Set.finite_univ.prod finite_slots)
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool] at this
  exact this.trans (Nat.mul_le_mul_left 2 (ncard_others_le _ a b))

/-! ## Safety -/

/-- The fork: two chains of blocks of slots before `t`, both at least as high as every honest block
before `t` that is alone in its slot. A block that is `depth` deep in the first is on the second. -/
theorem no_fork (h : Follows r) {depth m t : Nat} (hd : Heard calm r)
    (hs : Few calm depth r.toDrawn m) (hmt : m ≤ t)
    {T₁ T₂ b : B} (hT₁ : Seen r T₁) (hT₂ : Seen r T₂)
    (hslot₁ : ∀ x ≤ T₁, x ≠ ⊥ → r.slot x < t) (hslot₂ : ∀ x ≤ T₂, x ≠ ⊥ → r.slot x < t)
    (htop₁ : ∀ x, Honest r x → calm (r.slot x) → r.slot x < t →
      (∀ y, r.slot y = r.slot x → Honest r y → y = x) → r.height x ≤ r.height T₁)
    (htop₂ : ∀ x, Honest r x → calm (r.slot x) → r.slot x < t →
      (∀ y, r.slot y = r.slot x → Honest r y → y = x) → r.height x ≤ r.height T₂)
    (hb : b ≤ T₁) (hbm : b ≠ ⊥ → r.slot b < m) (hdeep : r.height b + depth ≤ r.height T₁) :
    b ≤ T₂ := by
  by_contra hn
  have hbt := hslot₁ b hb fun he => hn (he ▸ bot_le)
  have hbm := hbm fun he => hn (he ▸ bot_le)
  -- the last honest block below the fork, or genesis
  obtain ⟨a, ⟨ha₁, ha₂, hah⟩, hmax⟩ :=
    h.exists_highest T₁ (p := fun x => x ≤ T₂ ∧ (x = ⊥ ∨ Honest r x)) ⟨bot_le, .inl rfl⟩
  have hab : r.height a < r.height b := by
    by_contra hc
    rcases h.tree a b T₁ ha₁ hb with hl | hl
    · exact hn (hl.lt_or_eq.elim (fun hl => absurd (h.height_lt hl) hc) (fun he => he ▸ ha₂))
    · exact hn (hl.trans ha₂)
  obtain ⟨c, -, hc₁, hc₂⟩ := h.base hd hah
  have hcm := hc₁ b (h.lt_of_height ha₁ hb hab)
  have hrange {T x : B} (haT : a ≤ T) (hT : ∀ x ≤ T, x ≠ ⊥ → r.slot x < t) (hx : x ≤ T)
      (hh : r.height a < r.height x) : x ≠ ⊥ ∧ c ≤ r.slot x ∧ r.slot x ≤ t - 1 := by
    have hl := h.lt_of_height haT hx hh
    have h0 : x ≠ ⊥ := (bot_le.trans_lt hl).ne'
    exact ⟨h0, hc₁ x hl, Nat.le_sub_one_of_lt (hT x hx h0)⟩
  -- the rights are too few for the fork
  have hlone : loneIn calm r.toDrawn c (t - 1) ≤ 2 * LongestChain.rights r.toDrawn c (t - 1) := by
    refine h.lone_le_two hd (T := fun j => bif j then T₁ else T₂) fun x hx hxc hcx hxt hu => ?_
    have hxt' : r.slot x < t := by omega
    have hax := hc₂ x hx hxc hcx
    obtain ⟨y, hy, hyh⟩ := h.exists_height T₁ (htop₁ x hx hxc hxt' hu)
    obtain ⟨z, hz, hzh⟩ := h.exists_height T₂ (htop₂ x hx hxc hxt' hu)
    have hy' := hrange ha₁ hslot₁ hy (hyh.symm ▸ hax)
    have hz' := hrange ha₂ hslot₂ hz (hzh.symm ▸ hax)
    -- an honest block of this height is the lone block itself
    have same {w : B} (hw : Honest r w) (hwh : r.height w = r.height x) : w = x := by
      rcases lt_trichotomy (r.slot w) (r.slot x) with hl | hl | hl
      · exact absurd hwh (h.honest_lt hd hw hx hl (.inr hxc)).ne
      · exact hu w hl hw
      · exact absurd hwh (h.honest_lt hd hx hw hl (.inl hxc)).ne'
    rcases hT₁ y hy hy'.1 with hyo | hyo
    · rcases hT₂ z hz hz'.1 with hzo | hzo
      · have := hmax x (same hyo hyh ▸ hy) ⟨same hzo hzh ▸ hz, .inr hx⟩
        omega
      · exact ⟨false, z, hz, hzh, hz'.2.1, hz'.2.2, hzo⟩
    · exact ⟨true, y, hy, hyh, hy'.2.1, hy'.2.2, hyo⟩
  -- the chain above the fork is long enough for `Few`
  have hlong := h.heights_le_slots (T := T₁) (m := r.height a) (n := r.height T₁)
    (S := {s | c ≤ s ∧ s ≤ t - 1 ∧ (r.makers s).Nonempty} ∪
      {s | c ≤ s ∧ s ≤ t - 1 ∧ 0 < r.others s})
    (finite_slots.union finite_slots) (fun x hx hh _ => by
      obtain ⟨h0, h₁, h₂⟩ := hrange ha₁ hslot₁ hx hh
      exact (hT₁ x hx h0).imp
        (fun ⟨v, hv⟩ => ⟨h₁, h₂, v, (h.builds _ v x hv).1⟩) fun ho => ⟨h₁, h₂, ho⟩) le_rfl
  have hunion := hlong.trans (Set.ncard_union_le _ _)
  have hoth := ncard_others_le r.toDrawn c (t - 1)
  have := hs c (t - 1) (by omega) (by omega) (show depth ≤ _ + _ by omega)
  omega

/-- **A confirmed block stays on every tip.** -/
theorem stays_confirmed (h : Follows r) {depth s : Nat} (hd : Heard calm r)
    (hs : Few calm depth r.toDrawn s)
    {v : V}
    (hv : v ∈ r.awake s) {b : B} (hb : b ≤ r.tip v s)
    (hdeep : r.height b + depth ≤ r.height (r.tip v s)) {t : Nat} (hst : s ≤ t) {u : V}
    (hu : u ∈ r.awake t) : b ≤ r.tip u t := by
  classical
  induction t using Nat.strong_induction_on generalizing u with
  | _ t ih =>
    have htop : ∀ x, Honest r x → calm (r.slot x) → r.slot x < t →
        (∀ y, r.slot y = r.slot x → Honest r y → y = x) → r.height x ≤ r.height (r.tip u t) :=
      fun x hx hc hl _ => h.honest_le_tip hd hx hl (.inl hc) hu
    have hbs : b ≠ ⊥ → r.slot b < s := h.slot_lt hv hb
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
      have hlast : ∀ x, Honest r x → calm (r.slot x) → r.slot x < t →
          (∀ y, r.slot y = r.slot x → Honest r y → y = x) → r.height x ≤ r.height y := by
        intro x hx hxc hxt hu
        rcases lt_trichotomy (r.slot x) (r.slot y) with hl | hl | hl
        · exact (h.honest_lt hd hx hy hl (.inl hxc)).le
        · rw [hu y hl.symm hy]
        · exact absurd ⟨x, hx, hsy.trans hl.le, hxt, rfl⟩ (hG _ hl hxt.le)
      -- of this block and the tip that confirmed `b`, take the higher one
      by_cases hle : r.height (r.tip v s) ≤ r.height y
      · refine h.no_fork hd hs hst (h.honest_seen hy) (h.tip_seen hu) ?_ hslot hlast htop
          (hble.trans hc.le) hbs (hdeep.trans hle)
        intro x hx _
        exact (hx.lt_or_eq.elim (fun hl => (h.slots _ _ hl).le) fun he => he ▸ le_rfl).trans_lt hyt
      · exact h.no_fork hd hs hst (h.tip_seen hv) (h.tip_seen hu)
          (fun x hx h0 => (h.slot_lt hv hx h0).trans_le hst) hslot
          (fun x hx hc hxt hu => (hlast x hx hc hxt hu).trans (not_le.mp hle).le) htop hb hbs hdeep
    · refine h.no_fork hd hs hst (h.tip_seen hv) (h.tip_seen hu)
        (fun x hx h0 => (h.slot_lt hv hx h0).trans_le hst) hslot
        (fun x hx hc hl _ => h.honest_le_tip hd hx ?_ (.inl hc) hv) htop hb hbs hdeep
      by_contra hc
      exact hm ⟨x, hx, not_lt.mp hc, hl⟩

/-! ## Progress -/

/-- **Every item gets in**: in a lucky stretch from slot `a` on, an honest block becomes `depth`
deep. -/
theorem exists_deep (h : Follows r) {depth i a t : Nat} (hd : Heard calm r)
    (hs : Few calm depth r.toDrawn t) (hc : ∀ s ≥ a, calm s)
    (hl : 2 * LongestChain.rights r.toDrawn a (a + i) + 2 * depth < lone r.toDrawn a (a + i))
    (hat : a + i < t) {v : V} (hv : v ∈ r.awake t) :
    ∃ b ≤ r.tip v t, Honest r b ∧ a ≤ r.slot b ∧ r.height b + depth ≤ r.height (r.tip v t) := by
  by_contra hn
  -- the last honest block on the chain before slot `a`, or genesis
  obtain ⟨m, ⟨hm, hmh⟩, hmax⟩ :=
    h.exists_highest (r.tip v t) (p := fun x => x = ⊥ ∨ Honest r x ∧ r.slot x < a) (.inl rfl)
  obtain ⟨c, hc', hc₁, hc₂⟩ := h.base hd (hmh.imp_right And.left)
  have hca : c ≤ a := by
    rcases hc' with ⟨-, rfl⟩ | ⟨h0, rfl⟩
    · exact Nat.zero_le _
    · exact (hmh.resolve_left h0).2
  have hup : loneIn calm r.toDrawn c (t - 1) ≤ r.height (r.tip v t) - r.height m :=
    h.lone_le_heights hd fun x hx h₀ h₁ h₂ =>
      ⟨hc₂ x hx h₀ h₁, h.honest_le_tip hd hx (by omega) (.inl h₀) hv⟩
  have hdown := h.heights_le_slots (T := r.tip v t) (m := r.height m)
    (n := r.height (r.tip v t) - depth) (S := {s | c ≤ s ∧ s ≤ t - 1 ∧ 0 < r.others s})
    finite_slots (fun x hx h₁ h₂ => by
      have hlt := h.lt_of_height hm hx h₁
      have h0 : x ≠ ⊥ := (bot_le.trans_lt hlt).ne'
      have hxt := h.slot_lt hv hx h0
      refine ⟨hc₁ x hlt, by omega,
        (h.tip_seen hv x hx h0).resolve_left fun hh => ?_⟩
      by_cases hxa : r.slot x < a
      · exact absurd (hmax x hx (.inr ⟨hh, hxa⟩)) (not_le.mpr h₁)
      · exact hn ⟨x, hx, hh, not_lt.mp hxa, by omega⟩) (Nat.sub_le _ _)
  have hoth := ncard_others_le r.toDrawn c (t - 1)
  have hin : lone r.toDrawn a (a + i) ≤ loneIn calm r.toDrawn c (t - 1) := Set.ncard_le_ncard
    (fun s hs => ⟨hca.trans hs.1, by have := hs.2.1; omega, hc s hs.1, hs.2.2⟩) finite_slots
  have hmake : loneIn calm r.toDrawn c (t - 1) ≤
      {s | c ≤ s ∧ s ≤ t - 1 ∧ (r.makers s).Nonempty}.ncard := Set.ncard_le_ncard
    (fun _ h => ⟨h.1, h.2.1,
      Set.nonempty_of_ncard_ne_zero (by rw [h.2.2.2.1]; exact one_ne_zero)⟩) finite_slots
  have := hs c (t - 1) (by omega) (by omega) (show depth ≤ _ + _ by omega)
  omega

end Follows

section Guarantees
variable {txs : B → Set Tx} {depth i : Nat} {r : (system V B Tx txs depth).Run} {t₀ : Int}

/-- What a node reads. -/
abbrev reads (r : (system V B Tx txs depth).Run) (v : V) (s : Nat) : Set B :=
  {b | b ≤ r.1.tip v s ∧ r.1.height b + depth ≤ r.1.height (r.1.tip v s)}

/-- What is confirmed in slot `s` is confirmed in every later slot. -/
theorem lasting (h : Follows r.1) (hd : Heard calm r.1) {s t : Nat}
    (hs : Few calm depth r.1.toDrawn s) (hst : s < t) (hc : calm s ∨ calm t) {v u : V}
    (hv : v ∈ r.1.awake s) (hu : u ∈ r.1.awake t) : reads r v s ⊆ reads r u t := fun _ hb =>
  ⟨h.stays_confirmed hd hs hv hb.1 hb.2 hst.le hu, hb.2.trans (h.tip_mono hd hst hc hv hu)⟩

/-- **Safety from `t₀` on**, if the network works and the others are few from then on. -/
theorem safe (h : Follows r.1) (hd : Heard calm r.1)
    (hs : ∀ m : Nat, t₀ ≤ m → calm m ∧ Few calm depth r.1.toDrawn m) :
    ((system V B Tx txs depth).shown r).Safe (reads r) t₀ := by
  have key {i j : Nat} (hi : t₀ ≤ i) (hij : i < j) {u v : V} (hu : u ∈ r.1.awake i)
      (hv : v ∈ r.1.awake j) : reads r u i ⊆ reads r v j :=
    lasting h hd (hs i hi).2 hij (.inl (hs i hi).1) hu hv
  refine ⟨fun u v i j _ hi _ hj hu hv => ?_, fun v i j _ hi' hij _ _ hi hj => ?_⟩
  · change t₀ ≤ (i : Int) at hi
    change t₀ ≤ (j : Int) at hj
    rcases lt_trichotomy i j with hl | rfl | hl
    · exact .inl (key hi hl hu hv)
    · -- the higher one of two tips of one slot confirms at least as much
      have same {u v : V} (hu : u ∈ r.1.awake i) (hv : v ∈ r.1.awake i)
          (hh : r.1.height (r.1.tip u i) ≤ r.1.height (r.1.tip v i)) :
          reads r u i ⊆ reads r v i := fun b hb =>
        ⟨h.stays_confirmed hd (hs i hi).2 hu hb.1 hb.2 le_rfl hv, hb.2.trans hh⟩
      exact (le_total _ _).imp (same hu hv) (same hv hu)
    · exact .inr (key hj hl hv hu)
  · rcases hij.eq_or_lt with rfl | hl
    · exact subset_rfl
    · exact key hi' hl hi hj

/-- **Progress from `t₀` on**, if also every stretch is lucky from then on. -/
theorem live (h : Follows r.1) (hi : Includes txs r.1 r.2) (hd : Delivers calm r.1 r.2)
    (h0 : 0 ≤ t₀) (hs : ∀ m : Nat, t₀ ≤ m → calm m ∧ Few calm depth r.1.toDrawn m)
    (hl : ∀ a : Nat, t₀ ≤ a → 2 * rights r.1.toDrawn a (a + i) + 2 * depth <
      lone r.1.toDrawn a (a + i)) :
    ((system V B Tx txs depth).shown r).Live (reads r) t₀
      ((system V B Tx txs depth).delays r (pace.latency i + 1)) := by
  intro x t t' hx ht _ v hv
  obtain ⟨s, u, hst, hu, hx⟩ := hx
  have hdelay : (system V B Tx txs depth).delays r (pace.latency i + 1) =
      ((i + 1 + 1 : Nat) : Int) := mul_one _
  rw [hdelay] at ht
  -- from the next slot on every maker has the transaction
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (h0.trans (le_max_right t t₀))
  obtain ⟨b, hb, ⟨w, hw⟩, hsb, hdeep⟩ :=
    h.exists_deep (a := a + 1) hd.heard (hs t'.toNat (by omega)).2
      (fun s hs' => (hs s (by omega)).1)
      (hl (a + 1) (by omega)) (t := t'.toNat) (by omega) hv
  have hwa := (h.makes _ w (h.builds _ w b hw).1).1
  obtain ⟨c, hc, hxc⟩ := hi.2 _ w b hw x
    ((hd s _ (by omega) (.inr (hs _ (by omega)).1) u hu w hwa).2.2 hx)
  exact ⟨c, ⟨hc.trans hb, (Nat.add_le_add_right (h.height_le hc) _).trans hdeep⟩, hxc⟩

omit [PartialOrder B] [OrderBot B] in
theorem Sleepy.few {r : Run V B} {I : Intake V Tx} (hs : Sleepy depth r I) (m : Nat) :
    Few (fun _ => True) depth r.toDrawn m := fun a b _ _ hab =>
  (hs.2 a b (Nat.zero_le _) hab).trans_le
    (Set.ncard_le_ncard (fun _ h => ⟨h.1, h.2.1, trivial, h.2.2⟩) finite_slots)

/-- **It goes on with whoever is awake**, for all types and every depth. -/
theorem goesOn (txs : B → Set Tx) (depth : Nat) : (system V B Tx txs depth).Promises .available
    (GoesOn (fun r => Sleepy depth r.1 r.2) (Lucky depth) pace) := by
  rintro f hf r hr
  obtain rfl := Option.some.inj hf
  exact .inr ⟨fun hs => safe hr.1 hs.1.heard fun m _ => ⟨trivial, hs.few m⟩,
    fun i hs hl => live hr.1 hr.2 hs.1 le_rfl (fun m _ => ⟨trivial, hs.few m⟩)
      fun a ha => hl a ha nofun⟩

/-! ## Recovery: the honest blocks outrun what the others hold back -/

theorem rights_split (d : Drawn V) (a m b : Nat) :
    rights d a b ≤ rights d a m + rights d (m + 1) b := by
  have hsub : Finset.Icc a b ⊆ Finset.Icc a m ∪ Finset.Icc (m + 1) b := fun s hs => by
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    rw [Finset.mem_Icc] at hs
    omega
  have := Finset.sum_union_inter (s₁ := Finset.Icc a m) (s₂ := Finset.Icc (m + 1) b) (f := d.others)
  exact (Finset.sum_le_sum_of_subset hsub).trans ((Nat.le_add_right _ _).trans this.le)

theorem lone_split (d : Drawn V) {a m b : Nat} (ha : a ≤ m + 1) (hb : m ≤ b) :
    lone d a m + lone d (m + 1) b ≤ lone d a b := by
  unfold lone
  rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun s h₁ h₂ => by
    have := h₁.2.1; have := h₂.1; omega) finite_slots finite_slots]
  refine Set.ncard_le_ncard (fun s hs => ?_) finite_slots
  rcases hs with h | h
  · exact ⟨h.1, h.2.1.trans hb, h.2.2⟩
  · exact ⟨ha.trans h.1, h.2⟩

/-- Lucky stretches one after the other add up. -/
theorem surplus {d : Drawn V} {G : Nat} (n : Nat) (hl : ∀ s : Nat, G + 1 ≤ s →
    s + i ≤ G + n * (i + 1) → 2 * rights d s (s + i) + 2 * depth < lone d s (s + i)) :
    2 * rights d (G + 1) (G + n * (i + 1)) + n * (2 * depth + 1) ≤
      lone d (G + 1) (G + n * (i + 1)) := by
  induction n with
  | zero => simp [rights]
  | succ n ih =>
    have e : (n + 1) * (i + 1) = n * (i + 1) + (i + 1) := Nat.succ_mul _ _
    have e' : (n + 1) * (2 * depth + 1) = n * (2 * depth + 1) + (2 * depth + 1) := Nat.succ_mul _ _
    have h₁ := ih fun s h₁ h₂ => hl s h₁ (by omega)
    have h₂ := hl (G + n * (i + 1) + 1) (by omega) (by omega)
    rw [show G + n * (i + 1) + 1 + i = G + (n + 1) * (i + 1) by omega] at h₂
    have h₃ := rights_split d (G + 1) (G + n * (i + 1)) (G + (n + 1) * (i + 1))
    have h₄ := lone_split d (a := G + 1) (m := G + n * (i + 1)) (b := G + (n + 1) * (i + 1))
      (by omega) (by omega)
    omega

omit [PartialOrder B] [OrderBot B] in
/-- After the time that `pace` gives, the lone blocks since `g` are more than twice all rights that
the others ever had. -/
theorem Healthy.few {r : Run V B} {I : Intake V Tx} {g : Int} (hs : Healthy depth r I g)
    (h1 : 1 ≤ depth) (hl : ∀ s : Nat, g.toNat + 1 ≤ s →
      s + i ≤ g.toNat + (g.toNat + 1) * (i + 1) →
        2 * rights r.toDrawn s (s + i) + 2 * depth < lone r.toDrawn s (s + i)) {m : Nat}
    (hm : g.toNat + (g.toNat + 1) * (i + 1) < m) : Few (fun s => g < s) depth r.toDrawn m := by
  intro a b _ hb hab
  set G := g.toNat
  have hin : lone r.toDrawn (max a (G + 1)) b ≤ loneIn (fun s => g < s) r.toDrawn a b :=
    Set.ncard_le_ncard (fun s h => ⟨(le_max_left _ _).trans h.1, h.2.1, by
      have := (le_max_right _ _).trans h.1; omega, h.2.2⟩) finite_slots
  refine lt_of_lt_of_le ?_ hin
  by_cases ha : G + 1 ≤ a
  · rw [max_eq_left ha]
    exact hs.2.1 a b ha hab
  rw [max_eq_right (by omega)]
  -- before `g` the others have at most one right to each slot
  have h₁ : rights r.toDrawn a G ≤ G + 1 := by
    refine (Finset.sum_le_sum fun s h => hs.2.2 s (Finset.mem_Icc.mp h).2).trans ?_
    rw [← Finset.card_eq_sum_ones, Nat.card_Icc]
    omega
  have h₂ := surplus (G + 1) hl
  -- the rest of the stretch costs less than `2 * depth`
  have h₃ : 2 * rights r.toDrawn (G + (G + 1) * (i + 1) + 1) b + 2 ≤
      lone r.toDrawn (G + (G + 1) * (i + 1) + 1) b + 2 * depth := by
    by_cases h : Long depth r.toDrawn (G + (G + 1) * (i + 1) + 1) b
    · have := hs.2.1 _ b (by omega) h
      omega
    · unfold Long at h
      omega
  have h₄ := rights_split r.toDrawn a G b
  have h₅ := rights_split r.toDrawn (G + 1) (G + (G + 1) * (i + 1)) b
  have h₆ := lone_split r.toDrawn (a := G + 1) (m := G + (G + 1) * (i + 1)) (b := b) (by omega)
    (by omega)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have h₇ : (G + 1) * (2 * (e + 1) + 1) = 3 * (G + 1) + 2 * (G * e) + 2 * e := by ring
  omega

theorem healed_eq (g : Int) : pace.healed (system V B Tx txs depth) r i g =
    ((g.toNat + ((g.toNat + 1) * (i + 1) + 1) : Nat) : Int) := by
  change max g 0 + (((g.toNat + 1) * (i + 1) + 1 : Nat) : Int) * 1 = _
  rw [mul_one, Nat.cast_add g.toNat]
  omega

theorem started_eq (g : Int) : pace.started (system V B Tx txs depth) r g = max g 0 + 1 := by
  change max g 0 + ((0 : Nat) : Int) * 1 + 1 = _
  omega

/-- What `Healthy` gives once the run has recovered. -/
theorem recovered {g : Int} (h1 : 1 ≤ depth) (hs : Healthy depth r.1 r.2 g)
    (hl : Lucky depth r.1.toDrawn i (pace.started (system V B Tx txs depth) r g)
      (some (pace.healed (system V B Tx txs depth) r i g))) (m : Nat)
    (hm : pace.healed (system V B Tx txs depth) r i g ≤ m) :
    g < m ∧ Few (fun s => g < s) depth r.1.toDrawn m := by
  rw [healed_eq] at hm hl
  rw [started_eq] at hl
  refine ⟨by omega, hs.few (i := i) h1 (fun s h₁ h₂ => hl s (by omega) fun e he => ?_) (by omega)⟩
  obtain rfl := Option.some.inj he
  omega

/-- **It is safe again**, for all types and every depth of at least 1. -/
theorem safeAgain (txs : B → Set Tx) (h1 : 1 ≤ depth) : (system V B Tx txs depth).Promises
    .available (SafeAgain (fun r => Healthy depth r.1 r.2) (Lucky depth) pace) := by
  rintro f hf r hr
  obtain rfl := Option.some.inj hf
  exact .inr fun i g hs hl => safe hr.1 hs.1.heard (recovered h1 hs hl)

/-- **It is live again**, for all types and every depth of at least 1. -/
theorem liveAgain (txs : B → Set Tx) (h1 : 1 ≤ depth) : (system V B Tx txs depth).Promises
    .available (LiveAgain (fun r => Healthy depth r.1 r.2) (Lucky depth) pace) := by
  rintro f hf r hr
  obtain rfl := Option.some.inj hf
  refine .inr fun i g hs hl => live hr.1 hr.2 hs.1 (by rw [healed_eq]; exact Int.natCast_nonneg _)
    (recovered h1 hs ((Lucky depth).later hl le_rfl)) fun a ha => hl a ?_ nofun
  change pace.started (system V B Tx txs depth) r g ≤ _
  rw [healed_eq] at ha
  rw [started_eq]
  omega

/-- **It lasts through an outage**, for all types and every depth. -/
theorem lasts (txs : B → Set Tx) (depth : Nat) : (system V B Tx txs depth).Promises .available
    (Lasts .available (fun r => Outage depth r.1 r.2) 0) := by
  rintro f hf r hr
  obtain rfl := Option.some.inj hf
  refine .inr fun T b₀ b₁ ⟨h0, h₁, h₂, hd, hs⟩ v hv t ht _ u hu => ?_
  have e : (system V B Tx txs depth).delays r 0 = 0 := Int.zero_mul _
  rw [e] at ht
  refine lasting (calm := fun s => s < b₀ ∨ b₁ < s) hr.1 hd.heard (fun a b ha hb hab => ?_)
    (show T.toNat < t.toNat by omega) (.inl (.inl (by omega))) hv hu
  refine (hs a b (by omega) (by omega) hab).trans_le ?_
  unfold lone loneIn
  rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun s h₁ h₂ => by
    have := h₁.2.1; have := h₂.1; omega) finite_slots finite_slots]
  refine Set.ncard_le_ncard (fun s hs => ?_) finite_slots
  rcases hs with h | h
  · have := h.2.1
    exact ⟨h.1, by omega, .inl (by omega), h.2.2⟩
  · have := h.1
    exact ⟨by omega, h.2.1, .inr (by omega), h.2.2⟩

end Guarantees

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
    ¬ GoesOn.Occurs (system V B Tx txs depth) (fun r => Sleepy depth r.1 r.2) (Lucky depth)
      pace i := by
  rintro ⟨r, ⟨⟨hr, -⟩, -⟩, -, hl, -⟩
  have h₁ := Follows.lone_le hr i
  have h₂ : 2 * rights r.1.toDrawn 0 (0 + i) + 2 * depth < lone r.1.toDrawn 0 (0 + i) :=
    hl 0 le_rfl nofun
  rw [Nat.zero_add] at h₂
  omega

/-! ## On which blocks the situation occurs

`f` is an infinite chain of blocks from genesis on. One honest node makes them, one in every slot
from 1 on. The others have no rights. No other block is made, and nobody knows one. All nodes are
awake all the time. -/

/-- Below a block there are finitely many blocks, and they are on one chain. -/
structure Tree (B : Type) [PartialOrder B] : Prop where
  chain : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a
  finite : ∀ b : B, {a | a < b}.Finite

/-- An infinite chain of blocks from genesis on. -/
@[expose] def Endless (f : Nat → B) : Prop := f 0 = ⊥ ∧ ∀ n, f n ⋖ f (n + 1)

namespace Endless
variable {f : Nat → B}

theorem strictMono (hf : Endless f) : StrictMono f :=
  strictMono_nat_of_lt_succ fun n => (hf.2 n).lt

/-- What is below a block of the chain is on the chain. -/
theorem of_le (ht : Tree B) (hf : Endless f) : ∀ n, ∀ b ≤ f n, ∃ m, f m = b
  | 0, _, hb => ⟨0, (le_bot_iff.mp (hf.1 ▸ hb)).symm ▸ hf.1⟩
  | n + 1, b, hb => (ht.chain b (f n) _ hb (hf.2 n).le).elim (hf.of_le ht n b) fun h =>
      h.lt_or_eq.elim (fun h => ⟨n + 1, (hb.eq_of_not_lt fun h' => (hf.2 n).2 h h').symm⟩)
        fun h => ⟨n, h⟩

theorem ncard (ht : Tree B) (hf : Endless f) (n : Nat) : {a | a < f n}.ncard = n := by
  have : {a | a < f n} = f '' (Finset.range n : Set Nat) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro h
      obtain ⟨m, rfl⟩ := hf.of_le ht n a h.le
      exact ⟨m, hf.strictMono.lt_iff_lt.mp h, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact hf.strictMono hm
  rw [this, Set.ncard_image_of_injective _ hf.strictMono.injective, Set.ncard_coe_finset,
    Finset.card_range]

/-- If the chain has all blocks, they form a tree. -/
theorem tree (hf : Endless f) (hs : Function.Surjective f) : Tree B where
  chain a b _ _ _ := by
    obtain ⟨m, rfl⟩ := hs a
    obtain ⟨n, rfl⟩ := hs b
    exact (le_total m n).imp (hf.strictMono.monotone ·) (hf.strictMono.monotone ·)
  finite b := by
    obtain ⟨n, rfl⟩ := hs b
    refine ((Set.finite_Iio n).image f).subset fun a ha => ?_
    obtain ⟨m, rfl⟩ := hs a
    exact ⟨m, hf.strictMono.lt_iff_lt.mp ha, rfl⟩

end Endless

/-- The run. -/
@[expose] noncomputable def steady (f : Nat → B) (v₀ : V) : Run V B where
  makers s := {v | v = v₀ ∧ 1 ≤ s}
  others _ := 0
  height b := {a | a < b}.ncard
  awake _ := Set.univ
  made s := {q | q.1 = v₀ ∧ 1 ≤ s ∧ q.2 = f s}
  slot b := {a | a < b}.ncard
  known _ s := {b | ∃ n ≤ s - 1, f n = b}
  tip _ s := f (s - 1)

theorem steady_follows (ht : Tree B) {f : Nat → B} (hf : Endless f) (v₀ : V) :
    Follows (steady f v₀) where
  tree := ht.chain
  height b := ⟨rfl, ht.finite b⟩
  slots a b hab :=
    Set.ncard_lt_ncard ⟨fun _ hx => lt_trans hx hab, fun hs => lt_irrefl a (hs hab)⟩ (ht.finite b)
  past s v b hb := by
    obtain ⟨n, hn, rfl⟩ := hb
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact .inl hf.1
    · exact .inr ((hf.ncard ht n).trans_lt (by omega))
  longest s v _ := by
    refine ⟨⟨_, le_rfl, rfl⟩, fun b ⟨n, hn, hb⟩ => ?_⟩
    change {a | a < b}.ncard ≤ {a | a < f (s - 1)}.ncard
    rwa [← hb, hf.ncard ht, hf.ncard ht]
  keeps s v _ _ b hb := by
    obtain ⟨n, hn, rfl⟩ := hb
    exact ⟨n, by omega, rfl⟩
  stays s v _ _ h := by
    change {a | a < f _}.ncard = {a | a < f _}.ncard at h
    rw [hf.ncard ht, hf.ncard ht] at h
    exact congrArg f h
  makes s v hv := ⟨trivial, f s, fun b => ⟨fun h => h.2.2, fun h => ⟨hv.1, hv.2, h⟩⟩⟩
  builds s v b hb := by
    obtain ⟨rfl, hs, rfl⟩ := hb
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
    exact ⟨⟨rfl, hs⟩, hf.ncard ht _, hf.2 n⟩
  rights v s c hc b hbc h0 := by
    obtain ⟨n, -, rfl⟩ := hc
    obtain ⟨m, rfl⟩ := hf.of_le ht n b hbc
    have hm : (steady f v₀).slot (f m) = m := hf.ncard ht m
    exact .inl ⟨v₀, rfl, Nat.pos_of_ne_zero fun h => h0 (by rw [← hm, h, hf.1]),
      congrArg f hm.symm⟩

/-- Users give everybody the transaction `x` by slot `n₀`, and nothing else. -/
@[expose] def order (x : Tx) (n₀ : Nat) : Intake V Tx :=
  ⟨fun _ s => {y | y = x ∧ n₀ ≤ s}, fun _ s => {y | y = x ∧ n₀ ≤ s}⟩

section Steady
variable {txs : B → Set Tx} {depth i : Nat} {f : Nat → B} {v₀ : V} {n₀ : Nat} {x : Tx}

/-- Only the transaction `x` is offered. So if genesis does not have it, the run gets a new one
in. -/
theorem steady_only {y : Tx} {t : Int}
    (h : ((system V B Tx txs depth).shown (steady f v₀, order x n₀)).offered y t) : y = x :=
  let ⟨_, _, _, _, h⟩ := h
  h.1

theorem steady_clean (ht : Tree B) (hf : Endless f) (hx : x ∈ txs (f n₀)) :
    (system V B Tx txs depth).Clean (steady f v₀, order x n₀) := by
  refine ⟨⟨steady_follows ht hf v₀, fun _ _ _ => subset_rfl, fun s v b hb y hy => ?_⟩, not_false⟩
  obtain ⟨-, -, rfl⟩ := hb
  obtain ⟨rfl, hy⟩ := hy
  exact ⟨f n₀, hf.strictMono.monotone hy, hx⟩

omit [OrderBot B] in
theorem steady_delivers (calm : Nat → Prop) : Delivers calm (steady f v₀) (order x n₀) := by
  intro s t hst _ v _ u _
  refine ⟨fun b ⟨n, hn, hb⟩ => ⟨n, by omega, hb⟩, fun b hb => ?_,
    fun y hy => ⟨hy.1, hy.2.trans hst.le⟩⟩
  obtain ⟨-, -, hb⟩ := hb
  exact ⟨s, by omega, hb.symm⟩

omit [OrderBot B] in
theorem steady_rights (a b : Nat) : rights (steady f v₀).toDrawn a b = 0 :=
  Finset.sum_eq_zero fun _ _ => rfl

omit [OrderBot B] in
theorem steady_lone {s : Nat} (h : 1 ≤ s) : ((steady f v₀).makers s).ncard = 1 := by
  rw [show (steady f v₀).makers s = {v₀} by ext u; simp [steady, h], Set.ncard_singleton]

omit [OrderBot B] in
theorem steady_few (hd : 1 ≤ depth) (k : Nat) : FewOthers depth (steady f v₀).toDrawn k := by
  intro a b _ h
  unfold Long at h
  rw [steady_rights] at h ⊢
  exact hd.trans (h.trans (Set.ncard_le_ncard
    (fun s ⟨h₁, h₂, _, h₃⟩ => ⟨h₁, h₂, steady_lone h₃.2, rfl⟩) finite_slots))

omit [OrderBot B] in
theorem steady_lucky (hi : 2 * depth < i) (a : Int) (b : Option Int) :
    Lucky depth (steady f v₀).toDrawn i a b := by
  intro a _ _
  have hs : (Finset.Icc (a + 1) (a + i) : Set Nat) ⊆ {s | a ≤ s ∧ s ≤ a + i ∧
      ((steady f v₀).makers s).ncard = 1 ∧ (steady f v₀).others s = 0} := by
    intro s h
    rw [Finset.mem_coe, Finset.mem_Icc] at h
    exact ⟨by omega, h.2, steady_lone (by omega), rfl⟩
  have := Set.ncard_le_ncard hs finite_slots
  rw [Set.ncard_coe_finset, Nat.card_Icc] at this
  rw [steady_rights]
  unfold lone
  omega

variable (ht : Tree B) (hf : Endless f) (hx : ∃ n, (txs (f n)).Nonempty) (hd : 1 ≤ depth)
include ht hf hx hd

/-- **A sleepy run occurs** at every pace above `2 * depth`, for a tree of blocks with an infinite
chain that has a transaction in it. -/
theorem occurs [Nonempty V] (hi : 2 * depth < i) : GoesOn.Occurs (system V B Tx txs depth)
    (fun r => Sleepy depth r.1 r.2) (Lucky depth) pace i := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨n₀, x, hx⟩ := hx
  exact ⟨(steady f v₀, order x n₀), steady_clean ht hf hx,
    ⟨steady_delivers _, steady_few (f := f) (v₀ := v₀) hd 0⟩,
    steady_lucky (f := f) (v₀ := v₀) hi _ _, x, n₀, _, v₀,
    ⟨n₀, v₀, le_rfl, trivial, rfl, le_rfl⟩, le_rfl, trivial, trivial⟩

/-- **A run that recovers occurs** at every such pace and from every time, if there are two
nodes. -/
theorem occurs_again [Nontrivial V] (hi : 2 * depth < i) (g : Int) :
    LiveAgain.Occurs (system V B Tx txs depth) (fun r => Healthy depth r.1 r.2) (Lucky depth)
      pace i g := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨n₀, x, hx⟩ := hx
  exact ⟨(steady f u, order x n₀), steady_clean ht hf hx,
    ⟨steady_delivers _, steady_few (f := f) (v₀ := u) hd _, fun _ _ => Nat.zero_le 1⟩,
    steady_lucky (f := f) (v₀ := u) hi _ _,
    ⟨x, n₀, _, u, ⟨n₀, u, le_rfl, trivial, rfl, le_rfl⟩, le_rfl, trivial, trivial⟩,
    u, v, _, _, huv, lt_add_one _, lt_add_one _, trivial, trivial, trivial, trivial⟩

/-- **An outage occurs**, after a read that has a block in it. -/
theorem occurs_outage [Nonempty V] : Lasts.Occurs (system V B Tx txs depth)
    (fun r => Outage depth r.1 r.2) 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨n₀, x, hx⟩ := hx
  refine ⟨(steady f v₀, order x n₀), (depth + 2 : Nat), (depth + 3 : Nat), (depth + 4 : Nat),
    steady_clean ht hf hx, ⟨by omega, by omega, by omega, steady_delivers _, fun a b h₁ h₂ _ => ?_⟩,
    by omega, ⟨v₀, trivial⟩, _, v₀, le_rfl, trivial, trivial⟩
  rw [steady_rights]
  refine Nat.add_pos_left ?_ _
  exact (Set.ncard_pos finite_slots).mpr ⟨max a 1, by omega, by omega, steady_lone (by omega), rfl⟩

end Steady

/-! ## No other blocks will do -/

namespace Follows

/-- The confirmed blocks of a lucky run are the blocks of an infinite chain. -/
theorem exists_endless (h : Follows r) {depth i : Nat} (hd : Heard (fun _ => True) r)
    (hs : ∀ m, Few (fun _ => True) depth r.toDrawn m)
    (hl : ∀ a, 2 * LongestChain.rights r.toDrawn a (a + i) + 2 * depth <
      lone r.toDrawn a (a + i)) :
    ∃ f : Nat → B, Endless f ∧ ∀ s, ∀ v ∈ r.awake s, ∀ b ≤ r.tip v s,
      r.height b + depth ≤ r.height (r.tip v s) → ∃ n, f n = b := by
  -- somebody is awake later
  have late (t : Nat) : ∃ s > t, ∃ v, v ∈ r.awake s := by
    obtain ⟨s, h₁, -, h₂, -⟩ := Set.nonempty_of_ncard_ne_zero
      (Nat.ne_of_gt ((Nat.zero_le _).trans_lt (hl (t + 1))))
    obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (h₂.symm ▸ one_ne_zero)
    exact ⟨s, h₁, v, (h.makes s v hv).1⟩
  let C := {b : B // ∃ s, ∃ v ∈ r.awake s, b ≤ r.tip v s ∧
    r.height b + depth ≤ r.height (r.tip v s)}
  have comparable (a b : C) : a.1 ≤ b.1 ∨ b.1 ≤ a.1 := by
    obtain ⟨a, s, v, hv, h₁, h₂⟩ := a
    obtain ⟨b, t, u, hu, h₃, h₄⟩ := b
    obtain ⟨m, hm, w, hw⟩ := late (max s t)
    exact h.tree a b _ (h.stays_confirmed hd (hs _) hv h₁ h₂ (by omega) hw)
      (h.stays_confirmed hd (hs _) hu h₃ h₄ (by omega) hw)
  have step (a : C) : ∃ c : C, a.1 ⋖ c.1 := by
    obtain ⟨m, hm, w, hw⟩ := late (r.slot a.1 + 1 + i)
    obtain ⟨b, hb, -, hsb, hdeep⟩ :=
      h.exists_deep hd (hs _) (fun _ _ => trivial) (hl (r.slot a.1 + 1)) hm hw
    have hab : a.1 < b := by
      have hab : a.1 ≤ b ∨ b ≤ a.1 := comparable a ⟨b, m, w, hw, hb, hdeep⟩
      refine (hab.resolve_right fun hba => ?_).lt_of_ne ?_
      · have := hba.lt_or_eq.elim (fun hl => (h.slots _ _ hl).le) fun he => (congrArg r.slot he).le
        omega
      · intro he
        rw [← he] at hsb
        omega
    obtain ⟨c, hc⟩ := (((h.height b).2.insert b).subset
      fun x (hx : a.1 < x ∧ x ≤ b) => hx.2.lt_or_eq.symm).exists_minimal ⟨b, hab, le_rfl⟩
    exact ⟨⟨c, m, w, hw, hc.prop.2.trans hb,
      (Nat.add_le_add_right (h.height_le hc.prop.2) _).trans hdeep⟩, hc.prop.1,
      fun x hx hl => hl.not_ge (hc.le_of_le ⟨hx, hl.le.trans hc.prop.2⟩ hl.le)⟩
  choose next hnext using step
  obtain ⟨m, hm, w, hw⟩ := late i
  obtain ⟨b, hb, -, -, hdeep⟩ :=
    h.exists_deep hd (hs _) (fun _ _ => trivial) (hl 0) (by omega) hw
  let g (n : Nat) : C := next^[n] ⟨⊥, m, w, hw, bot_le,
    (Nat.add_le_add_right (h.height_le bot_le) _).trans hdeep⟩
  have hg (n : Nat) : (g n).1 ⋖ (g (n + 1)).1 := by
    have : g (n + 1) = next (g n) := Function.iterate_succ_apply' ..
    rw [this]
    exact hnext _
  have hh (n : Nat) : r.height (g n).1 = n := by
    induction n with
    | zero =>
      change r.height ⊥ = 0
      rw [(h.height ⊥).1]
      simp
    | succ n ih => rw [h.height_covBy (hg n), ih]
  refine ⟨fun n => (g n).1, ⟨rfl, hg⟩, fun s v hv b hb hdeep => ⟨r.height b, ?_⟩⟩
  exact (comparable (g (r.height b)) ⟨b, s, v, hv, hb, hdeep⟩).elim
    (fun hl => h.eq_of_height hl le_rfl (hh _))
    fun hl => (h.eq_of_height hl le_rfl (hh _).symm).symm

end Follows

section Types
variable {txs : B → Set Tx} {depth i : Nat}

/-- **What a run needs**, at every depth and pace. -/
theorem needs (h : GoesOn.Occurs (system V B Tx txs depth) (fun r => Sleepy depth r.1 r.2)
    (Lucky depth) pace i) :
    Nonempty V ∧ Tree B ∧ ∃ f : Nat → B, Endless f ∧ ∃ n, (txs (f n)).Nonempty := by
  obtain ⟨r, ⟨⟨hr, hi⟩, -⟩, hs, hl, x, t, t', v, hx, ht, hlast, hv⟩ := h
  have hl (a : Nat) := hl a (Int.natCast_nonneg a) nofun
  obtain ⟨f, hf, hC⟩ := hr.exists_endless hs.1.heard hs.few hl
  obtain ⟨b, ⟨hb, hdeep⟩, hxb⟩ := live hr hi hs.1 le_rfl (fun m _ => ⟨trivial, hs.few m⟩)
    (fun a _ => hl a) x t t' hx ht hlast v hv
  obtain ⟨n, rfl⟩ := hC _ v hv b hb hdeep
  exact ⟨⟨v⟩, ⟨hr.tree, fun b => (hr.height b).2⟩, f, hf, n, x, hxb⟩

/-- **For which types the claim holds**: there are two nodes, and the blocks form a tree with an
infinite chain that has a transaction in it. -/
theorem claim_iff (hd : 1 ≤ depth) : Claim V B Tx txs depth ↔
    Nontrivial V ∧ Tree B ∧ ∃ f : Nat → B, Endless f ∧ ∃ n, (txs (f n)).Nonempty := by
  constructor
  · intro h
    obtain ⟨-, -, -, -, -, h₁, h₂, -⟩ := h hd
    obtain ⟨_, _, _, _, _, u, v, _, _, huv, -⟩ := h₂ (2 * depth + 1) 0 (Nat.lt_succ_self _) le_rfl
    exact ⟨⟨u, v, huv⟩, (needs (h₁ (2 * depth + 1) (Nat.lt_succ_self _))).2⟩
  · rintro ⟨_, ht, f, hf, hx⟩ _
    exact ⟨rfl, goesOn _ _, safeAgain _ hd, liveAgain _ hd, lasts _ _,
      fun _ hi => occurs ht hf hx hd hi, fun _ g hi _ => occurs_again ht hf hx hd hi g,
      occurs_outage ht hf hx hd⟩

/-- At the two smallest paces of the claim the others have no rights at all. -/
theorem no_others {d : Drawn V} (hi : i ≤ 2 * depth + 2)
    (hl : ∀ a, 2 * rights d a (a + i) + 2 * depth < lone d a (a + i)) (s : Nat) :
    d.others s = 0 := by
  by_contra h
  have h₁ : d.others s ≤ rights d s (s + i) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hsub : {x | s ≤ x ∧ x ≤ s + i ∧ (d.makers x).ncard = 1 ∧ d.others x = 0} ⊆
      (Finset.Icc (s + 1) (s + i) : Set Nat) := by
    rintro x ⟨h₂, h₃, -, h₄⟩
    refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h₂.lt_of_ne ?_, h₃⟩)
    rintro rfl
    exact h h₄
  have h₂ := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Nat.card_Icc] at h₂
  have h₃ : 2 * rights d s (s + i) + 2 * depth < Set.ncard _ := hl s
  omega

end Types

/-! ## A block of the others competes

Alice and Bob are honest. The others have one right, to slot 2.

- Slot 1: a user gives Alice a transaction, and she makes a block with it on genesis.
- Slot 2: Bob sleeps. The others make a block on genesis, without the transaction, and show it to
  Bob only. It is as high as Alice's.
- Slot 3: Bob wakes up and follows the block of the others, while Alice follows her own. Bob builds
  on the one that he follows and puts the transaction into his block.
- From slot 4 on both follow Bob's chain, on which he makes a block in every slot. Alice's block is
  on no tip any more. -/

/-- `(n, 0)` is the `n`-th block of the chain that wins: `(1, 0)` is the one of the others, and the
later ones are Bob's. `(0, 1)` is Alice's block. -/
@[expose] def Fork : Type := {x : Nat × Nat // (x.1 = 0 ∨ x.2 = 0) ∧ x.2 ≤ 1}

instance : PartialOrder Fork := inferInstanceAs (PartialOrder (Subtype _))

instance : OrderBot Fork where
  bot := ⟨(0, 0), by simp⟩
  bot_le _ := ⟨Nat.zero_le _, Nat.zero_le _⟩

namespace Fork

theorem le_iff {a b : Fork} : a ≤ b ↔ a.1.1 ≤ b.1.1 ∧ a.1.2 ≤ b.1.2 := Iff.rfl

theorem lt_iff {a b : Fork} :
    a < b ↔ a.1.1 ≤ b.1.1 ∧ a.1.2 ≤ b.1.2 ∧ a.1.1 + a.1.2 < b.1.1 + b.1.2 := by
  rw [lt_iff_le_not_ge, le_iff, le_iff]; omega

theorem ext {a b : Fork} (h₁ : a.1.1 = b.1.1) (h₂ : a.1.2 = b.1.2) : a = b :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The `n`-th block of the chain that wins. -/
@[expose] def main (n : Nat) : Fork := ⟨(n, 0), by simp⟩

/-- Alice's block. -/
@[expose] def alice : Fork := ⟨(0, 1), by simp⟩

@[expose] def slot (b : Fork) : Nat := if b.1.1 = 0 then b.1.2 else b.1.1 + 1

theorem slot_eq (b : Fork) : b.1.1 = 0 ∧ b.slot = b.1.2 ∨ b.1.1 ≠ 0 ∧ b.slot = b.1.1 + 1 := by
  unfold slot; split <;> omega

theorem ncard_below (b : Fork) : b.1.1 + b.1.2 = {a | a < b}.ncard ∧ {a | a < b}.Finite := by
  have hb := b.2
  have hf : {a | a < b} = main '' (Finset.range (b.1.1 + b.1.2) : Set Nat) := by
    ext a
    have ha := a.2
    simp only [Set.mem_ofPred_eq, lt_iff, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro h
      exact ⟨a.1.1, by omega, ext rfl (show 0 = a.1.2 by omega)⟩
    · rintro ⟨n, hn, rfl⟩
      simp only [main]; omega
  have hi : Function.Injective main := fun m n h => congrArg (fun x : Fork => x.1.1) h
  rw [hf]
  exact ⟨by rw [Set.ncard_image_of_injective _ hi, Set.ncard_coe_finset, Finset.card_range],
    (Finset.finite_toSet _).image _⟩

/-- The tip of a node: `true` is Alice and `false` is Bob. -/
@[expose] def tip (v : Bool) (s : Nat) : Fork :=
  if s ≤ 1 then main 0 else if s = 2 ∨ s = 3 ∧ v = true then alice else main (s - 2)

/-- The run. -/
@[expose] def contest : Run Bool Fork where
  makers s := {v | 1 ≤ s ∧ s ≠ 2 ∧ (v = true ↔ s = 1)}
  others s := if s = 2 then 1 else 0
  height b := b.1.1 + b.1.2
  awake s := {v | v = true ∨ s ≠ 2}
  made s := {p | p.2.slot = s ∧ 1 ≤ s ∧ s ≠ 2 ∧ (p.1 = true ↔ s = 1)}
  slot := slot
  known v s := {b | b.1.1 + b.1.2 = 0 ∨ b.slot < s ∧ (b.1.1 = 1 → s = 3 → v = false)}
  tip := tip

/-- A user gives the transaction to Alice only, by the start of slot 1. -/
@[expose] def order : Intake Bool Unit where
  asked v s := {_x | v = true ∧ s = 1}
  has v s := {_x | v = true ∧ s = 1 ∨ 2 ≤ s}

/-- Alice's block and Bob's first one hold the transaction. -/
@[expose] def txs (b : Fork) : Set Unit := {_x | b.1.2 = 1 ∨ b.1.1 = 2}

theorem tip_eq (v : Bool) (s : Nat) :
    s ≤ 1 ∧ (tip v s).1.1 = 0 ∧ (tip v s).1.2 = 0 ∨
    (s = 2 ∨ s = 3 ∧ v = true) ∧ (tip v s).1.1 = 0 ∧ (tip v s).1.2 = 1 ∨
    (3 < s ∨ s = 3 ∧ v = false) ∧ (tip v s).1.1 = s - 2 ∧ (tip v s).1.2 = 0 := by
  cases v <;> unfold tip <;> split_ifs <;> simp_all [main, alice] <;> omega

theorem mem_known {v : Bool} {s : Nat} {b : Fork} : b ∈ contest.known v s ↔
    b.1.1 + b.1.2 = 0 ∨ b.slot < s ∧ (b.1.1 = 1 → s = 3 → v = false) := Iff.rfl

theorem mem_made {v : Bool} {s : Nat} {b : Fork} : (v, b) ∈ contest.made s ↔
    b.slot = s ∧ 1 ≤ s ∧ s ≠ 2 ∧ (v = true ↔ s = 1) := Iff.rfl

theorem follows : Follows contest where
  tree a b c ha hb := by
    have := a.2; have := b.2; have := c.2
    rw [le_iff] at *
    rw [le_iff]; omega
  height := ncard_below
  slots a b h := by
    have := a.2; have := b.2; have := slot_eq a; have := slot_eq b
    rw [lt_iff] at h
    change a.slot < b.slot; omega
  past s v b hb := by
    rcases mem_known.mp hb with h | h
    · exact .inl (ext (show b.1.1 = 0 by omega) (show b.1.2 = 0 by omega))
    · exact .inr h.1
  longest s v hv := by
    change v = true ∨ s ≠ 2 at hv
    have ht := tip_eq v s
    have hs := slot_eq (tip v s)
    refine ⟨mem_known.mpr ?_, fun b hb => ?_⟩
    · change (tip v s).1.1 + (tip v s).1.2 = 0 ∨
        (tip v s).slot < s ∧ ((tip v s).1.1 = 1 → s = 3 → v = false)
      cases v <;> simp only [reduceCtorEq, and_true, and_false, or_false, true_or, false_or,
        implies_true, imp_false, ne_eq] at * <;> omega
    · have := mem_known.mp hb; have := slot_eq b; have := b.2
      change b.1.1 + b.1.2 ≤ (tip v s).1.1 + (tip v s).1.2
      cases v <;> simp only [reduceCtorEq, and_true, and_false, or_false, true_or, false_or,
        implies_true, imp_false, ne_eq] at * <;> omega
  keeps s v _ hv b hb := by
    change v = true ∨ s ≠ 2 at hv
    have := mem_known.mp hb; have := slot_eq b
    refine mem_known.mpr ?_
    omega
  stays s v hv _ h := by
    change v = true ∨ s ≠ 2 at hv
    change (tip v (s + 1)).1.1 + (tip v (s + 1)).1.2 = (tip v s).1.1 + (tip v s).1.2 at h
    have := tip_eq v s; have := tip_eq v (s + 1)
    change tip v (s + 1) = tip v s
    cases v <;> simp only [reduceCtorEq, and_true, and_false, or_false, true_or, false_or] at * <;>
      apply ext <;> omega
  makes s v hv := by
    obtain ⟨h₁, h₂, h₃⟩ : 1 ≤ s ∧ s ≠ 2 ∧ (v = true ↔ s = 1) := hv
    refine ⟨.inr h₂, if s = 1 then alice else main (s - 1), fun b => ?_⟩
    have := slot_eq b; have := b.2
    rw [mem_made]
    split
    · refine ⟨fun h => ext (show b.1.1 = 0 by omega) (show b.1.2 = 1 by omega), ?_⟩
      rintro rfl
      exact ⟨by simp only [alice] at *; omega, h₁, h₂, h₃⟩
    · refine ⟨fun h => ext (show b.1.1 = s - 1 by omega) (show b.1.2 = 0 by omega), ?_⟩
      rintro rfl
      exact ⟨by simp only [main] at *; omega, h₁, h₂, h₃⟩
  builds s v b h := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := mem_made.mp h
    have := slot_eq b; have := b.2; have := tip_eq v s
    refine ⟨⟨h₁, h₂, h₃⟩, h₀, ?_⟩
    change tip v s ⋖ b
    have he : (tip v s).1.1 + (tip v s).1.2 + 1 = b.1.1 + b.1.2 ∧
        (tip v s).1.1 ≤ b.1.1 ∧ (tip v s).1.2 ≤ b.1.2 := by
      cases v <;> simp only [reduceCtorEq, and_true, and_false, or_false, true_iff, false_iff]
        at * <;> omega
    refine ⟨lt_iff.mpr (by omega), fun c h₄ h₅ => ?_⟩
    rw [lt_iff] at h₄ h₅
    omega
  rights _ _ _ _ b _ h0 := by
    have hs : 1 ≤ b.slot := by
      by_contra h
      have := slot_eq b
      exact h0 (ext (show b.1.1 = 0 by omega) (show b.1.2 = 0 by omega))
    change (∃ v, (v, b) ∈ contest.made b.slot) ∨ 0 < if b.slot = 2 then 1 else 0
    by_cases h2 : b.slot = 2
    · exact .inr (by rw [ite_eq_left h2]; exact Nat.one_pos)
    · exact .inl ⟨decide (b.slot = 1), rfl, hs, h2, by simp⟩

theorem includes : Includes txs contest order := by
  refine ⟨fun s v _ x h => Or.inl h, fun s v b h x _ => ?_⟩
  obtain ⟨h₀, h₁, h₂, h₃⟩ := mem_made.mp h
  have := slot_eq b; have := b.2
  by_cases h1 : s = 1
  · exact ⟨b, le_rfl, .inl (by omega)⟩
  · exact ⟨main 2, le_iff.mpr (by simp only [main]; omega), .inr rfl⟩

/-- How many lone slots and rights of others a stretch has. -/
theorem count (a b : Nat) :
    (a ≤ 2 ∧ 2 ≤ b ∧ LongestChain.rights contest.toDrawn a b = 1 ∨
      ¬ (a ≤ 2 ∧ 2 ≤ b) ∧ LongestChain.rights contest.toDrawn a b = 0) ∧
    lone contest.toDrawn a b = {s | a ≤ s ∧ s ≤ b ∧ (contest.makers s).Nonempty}.ncard ∧
    b + 1 ≤ lone contest.toDrawn a b + LongestChain.rights contest.toDrawn a b + max a 1 := by
  have hr : LongestChain.rights contest.toDrawn a b = if a ≤ 2 ∧ 2 ≤ b then 1 else 0 := by
    change ∑ s ∈ Finset.Icc a b, (if s = 2 then 1 else 0) = _
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_Icc]
  have hm (s : Nat) (h₁ : 1 ≤ s) (h₂ : s ≠ 2) : (contest.makers s).ncard = 1 := by
    rw [show contest.makers s = {decide (s = 1)} by
      ext v; cases v <;> simp [contest, h₁, h₂], Set.ncard_singleton]
  have ho (s : Nat) (h₂ : s ≠ 2) : contest.others s = 0 := by
    simp only [contest, h₂, ite_false]
  have hl : {s | a ≤ s ∧ s ≤ b ∧ (contest.makers s).ncard = 1 ∧ contest.others s = 0} =
      {s | a ≤ s ∧ s ≤ b ∧ (contest.makers s).Nonempty} := by
    ext s
    refine ⟨fun h => ⟨h.1, h.2.1,
        Set.nonempty_of_ncard_ne_zero (by rw [h.2.2.1]; exact one_ne_zero)⟩,
      fun ⟨h₁, h₂, v, h₃⟩ => ⟨h₁, h₂, hm s h₃.1 h₃.2.1, ho s h₃.2.1⟩⟩
  have hc : ((Finset.Icc (max a 1) b).erase 2 : Set Nat) ⊆
      {s | a ≤ s ∧ s ≤ b ∧ (contest.makers s).ncard = 1 ∧ contest.others s = 0} := by
    intro s h
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at h
    exact ⟨by omega, h.2.2, hm s (by omega) h.1, ho s h.1⟩
  have hn := Set.ncard_le_ncard hc finite_slots
  rw [Set.ncard_coe_finset, Finset.card_erase_eq_ite, Nat.card_Icc] at hn
  simp only [Finset.mem_Icc] at hn
  refine ⟨?_, congrArg Set.ncard hl, ?_⟩
  · rw [hr]; split_ifs with h <;> omega
  · rw [hr]
    unfold lone
    split_ifs at hn ⊢ <;> omega

theorem sleepy {depth : Nat} (hd : 4 ≤ depth) : Sleepy depth contest order := by
  refine ⟨fun s t hst _ v hv u hu => ⟨fun b hb => ?_, fun b hb => ?_, fun x hx => ?_⟩,
    fun a b _ h => ?_⟩
  · have := mem_known.mp hb; have := slot_eq b
    change v = true ∨ s ≠ 2 at hv
    exact mem_known.mpr (by omega)
  · have := mem_made.mp hb; have := slot_eq b
    exact mem_known.mpr (by omega)
  · obtain ⟨-, rfl⟩ : v = true ∧ s = 1 := hx
    exact .inr hst
  · obtain ⟨h₁, h₂, -⟩ := count a b
    unfold Long at h
    omega

/-- **The situation occurs in this run**, at every pace that leaves room for the others' right. -/
theorem contest_occurs {depth i : Nat} (hd : 4 ≤ depth) (hi : 2 * depth + 4 ≤ i) :
    GoesOn.Occurs (system Bool Fork Unit txs depth) (fun r => Sleepy depth r.1 r.2) (Lucky depth)
      pace i := by
  refine ⟨(contest, order), ⟨⟨follows, includes⟩, not_false⟩, sleepy hd, fun a _ _ => ?_,
    (), 1, _, true, ⟨1, true, le_rfl, .inl rfl, rfl, rfl⟩, le_rfl, trivial, .inl rfl⟩
  have := count a (a + i)
  change 2 * LongestChain.rights contest.toDrawn a (a + i) + 2 * depth <
    lone contest.toDrawn a (a + i)
  omega

/-- **The block of the others wins.** No honest node made it. In slot 3 Alice follows her own block
and Bob that of the others, which is as high. From slot 4 on every tip is on the others' block, and
Alice's is on none. -/
theorem contest_competes :
    (∀ s v, (v, main 1) ∉ contest.made s) ∧ (true, alice) ∈ contest.made 1 ∧
      contest.tip true 3 = alice ∧ contest.tip false 3 = main 1 ∧
      contest.height alice = contest.height (main 1) ∧
      ∀ s ≥ 4, ∀ v, main 1 ≤ contest.tip v s ∧ ¬ alice ≤ contest.tip v s := by
  refine ⟨fun s v h => ?_, ⟨rfl, le_rfl, by omega, by simp⟩, rfl, rfl, rfl, fun s hs v => ?_⟩
  · have h := mem_made.mp h
    exact h.2.2.1 h.1.symm
  · have := tip_eq v s
    change main 1 ≤ tip v s ∧ ¬ alice ≤ tip v s
    refine ⟨le_iff.mpr ?_, fun h => ?_⟩
    · simp only [main]; omega
    · have := (le_iff.mp h).2
      simp only [alice] at this; omega

/-- The transaction is neither in genesis nor in the others' block. -/
theorem not_in_genesis : () ∉ txs ⊥ ∧ () ∉ txs (main 1) :=
  ⟨fun h => h.elim (nomatch ·) (nomatch ·), fun h => h.elim (nomatch ·) (nomatch ·)⟩

end Fork

end Consensus.Layers.LongestChain

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.LongestChain.goesOn' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.LongestChain.goesOn

/-- info: 'Consensus.Layers.LongestChain.claim_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.LongestChain.claim_iff
end
