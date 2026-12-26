module
public import ConsensusLeanTest.Layers.LongestChain.Level
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

public section

/-! # The claim about the longest chain holds

The guarantees hold for all types, `goesOn` and `lasts` at every depth, and `safeAgain` and
`liveAgain` at every depth of at least 1. The situations occur (`occurs`, `occurs_again`,
`occurs_outage`) if there are two nodes and the blocks form a tree with an infinite chain that has a
transaction in it. `claim_iff` shows that the claim holds for these types and for no others.
`contest_occurs` is a run in which a block of the others displaces an honest one.

**Safety.** Take the first slot in which a tip has lost a confirmed block, and the last honest block
below the fork. From there on every lone block has the height of a block of the others on one of the
two chains. A slot serves each chain at most once, so the lone slots are at most twice those of the
others.

**Progress.** If no honest block since the offer is `depth` deep, the lone slots are at most `depth`
more than the slots of the others.

**Recovery and outages.** The count is the same if it takes only the lone slots in which the network
works (`loneIn`, `Few`). After a disturbance they have to make up for all slots before it
(`Healthy.few`), and in an outage for the slots of the others in it. -/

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
  ∀ s t, s < t → t ≤ r.stop → calm s ∨ calm t → ∀ v ∈ r.awake s, ∀ u ∈ r.awake t,
    r.known v s ⊆ r.known u t ∧ ∀ b, (v, b) ∈ r.made s → b ∈ r.known u t

/-- Every block up to `T` but genesis is honest or of a slot of the others. -/
@[expose] def Seen (r : Run V B) (T : B) : Prop :=
  ∀ b ≤ T, b ≠ ⊥ → Honest r b ∨ r.slot b ∈ r.others

/-- The lone slots from `a` to `b` in which the network works. -/
noncomputable def loneIn (calm : Nat → Prop) (d : Drawn V) (a b : Nat) : Nat :=
  {s | a ≤ s ∧ s ≤ b ∧ calm s ∧ (d.makers s).ncard = 1 ∧ s ∉ d.others}.ncard

/-- What is confirmed in slot `m` is not lost until slot `e`: in every long stretch around `m` that
ends by then the lone slots in which the network works are more than twice the slots of the
others. -/
@[expose] def Few (calm : Nat → Prop) (depth : Nat) (d : Drawn V) (m e : Nat) : Prop :=
  ∀ a b, a < m → m ≤ b + 1 → b ≤ e → Long depth d a b → 2 * theirs d a b < loneIn calm d a b

omit [PartialOrder B] [OrderBot B] in
theorem Delivers.heard {calm : Nat → Prop} {I : Intake V B Tx} (hs : Delivers calm r I) :
    Heard calm r := fun s t hst ht hc v hv u hu =>
  ⟨(hs s t hst ht hc v hv u hu).1, (hs s t hst ht hc v hv u hu).2.1⟩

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

theorem tip_mono (h : Follows r) (hd : Heard calm r) {s t : Nat} (hst : s < t) (ht : t ≤ r.stop)
    (hc : calm s ∨ calm t) {v u : V}
    (hv : v ∈ r.awake s) (hu : u ∈ r.awake t) : r.height (r.tip v s) ≤ r.height (r.tip u t) :=
  (h.longest t u hu).2 _ ((hd s t hst ht hc v hv u hu).1 (h.longest s v hv).1)

theorem honest_le_tip (h : Follows r) (hd : Heard calm r) {b : B} (hb : Honest r b) {t : Nat}
    (hst : r.slot b < t) (ht : t ≤ r.stop) (hc : calm (r.slot b) ∨ calm t) {u : V}
    (hu : u ∈ r.awake t) : r.height b ≤ r.height (r.tip u t) := by
  obtain ⟨v, hv⟩ := hb
  exact (h.longest t u hu).2 _
    ((hd _ t hst ht hc v (h.makes _ v (h.builds _ v b hv).1).1 u hu).2 b hv)

/-- Honest blocks of later slots are higher. -/
theorem honest_lt (h : Follows r) (hd : Heard calm r) {a b : B} (ha : Honest r a)
    (hb : Honest r b) (hs : r.slot a < r.slot b) (ht : r.slot b ≤ r.stop)
    (hc : calm (r.slot a) ∨ calm (r.slot b)) :
    r.height a < r.height b := by
  obtain ⟨v, hv⟩ := hb
  obtain ⟨hm, -, hv⟩ := h.builds _ v b hv
  rw [h.height_covBy hv]
  exact Nat.lt_succ_of_le (h.honest_le_tip hd ha hs ht hc (h.makes _ v hm).1)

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
      ∀ x, Honest r x → calm (r.slot x) → c ≤ r.slot x → r.slot x ≤ r.stop →
        r.height a < r.height x := by
  rcases ha with rfl | ha
  · exact ⟨0, .inl ⟨rfl, rfl⟩, fun _ _ => Nat.zero_le _,
      fun x hx _ _ _ => h.height_lt (bot_lt_iff_ne_bot.mpr (h.honest_ne_bot hx))⟩
  · exact ⟨_, .inr ⟨h.honest_ne_bot ha, rfl⟩, fun x hx => h.slots _ _ hx,
      fun x hx hc hs ht => h.honest_lt hd ha hx hs ht (.inr hc)⟩

end Follows

/-! ## Counting slots -/

theorem finite_slots {a b : Nat} {p : Nat → Prop} : {s | a ≤ s ∧ s ≤ b ∧ p s}.Finite :=
  (Set.finite_Icc a b).subset fun _ h => ⟨h.1, h.2.1⟩

theorem theirs_empty (d : Drawn V) {a b : Nat} (h : b < a) : theirs d a b = 0 := by
  have : {s | a ≤ s ∧ s ≤ b ∧ s ∈ d.others} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun s hs => (hs.1.trans hs.2.1).not_gt h
  rw [theirs, this, Set.ncard_empty]

theorem lone_mono (d : Drawn V) {a b a' b' : Nat} (ha : a' ≤ a) (hb : b ≤ b') :
    lone d a b ≤ lone d a' b' :=
  Set.ncard_le_ncard (fun _ h => ⟨ha.trans h.1, h.2.1.trans hb, h.2.2⟩) finite_slots

/-- A long stretch has at least `depth` honest slots and slots of the others, if those that are both
count twice. -/
theorem Long.le {d : Drawn V} {depth a b : Nat} (h : Long depth d a b) :
    depth ≤ {s | a ≤ s ∧ s ≤ b ∧ (d.makers s).Nonempty}.ncard + theirs d a b :=
  h.trans ((Set.ncard_le_ncard (fun _ h => h.2.2.imp (⟨h.1, h.2.1, ·⟩) (⟨h.1, h.2.1, ·⟩))
    (finite_slots.union finite_slots)).trans (Set.ncard_union_le _ _))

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
theorem lone_le_heights (h : Follows r) (hd : Heard calm r) {a b m n : Nat} (hb : b ≤ r.stop)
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
    (s := {s | a ≤ s ∧ s ≤ b ∧ calm s ∧ (r.makers s).ncard = 1 ∧ s ∉ r.others})
    (fun s hs => by
      obtain ⟨h₁, h₂⟩ := hf s hs.2.2.2.1
      exact Finset.mem_coe.mpr (Finset.mem_Ioc.mpr
        (hh _ h₂ (h₁.symm ▸ hs.2.2.1) (h₁.symm ▸ hs.1) (h₁.symm ▸ hs.2.1))))
    (fun s hs t ht he => by
      obtain ⟨h₁, h₂⟩ := hf s hs.2.2.2.1
      obtain ⟨h₃, h₄⟩ := hf t ht.2.2.2.1
      rcases lt_trichotomy (r.slot (f s)) (r.slot (f t)) with hl | hl | hl
      · exact absurd he (h.honest_lt hd h₂ h₄ hl (h₃.symm ▸ ht.2.1.trans hb)
          (.inl (h₁.symm ▸ hs.2.2.1))).ne
      · rw [← h₁, ← h₃, hl]
      · exact absurd he (h.honest_lt hd h₄ h₂ hl (h₁.symm ▸ hs.2.1.trans hb)
          (.inl (h₃.symm ▸ ht.2.2.1))).ne')
    (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, Nat.card_Ioc] at this

/-- **One slot can serve two chains, and no more.** If every lone block has the height of a block
of the others on one of two chains, the lone slots are at most twice those of the others. -/
theorem lone_le_two (h : Follows r) (hd : Heard calm r) {a b : Nat} (hb : b ≤ r.stop) {T : Bool → B}
    (hT : ∀ x, Honest r x → calm (r.slot x) → a ≤ r.slot x → r.slot x ≤ b →
      (∀ y, r.slot y = r.slot x → Honest r y → y = x) → ∃ j, ∃ y ≤ T j, r.height y = r.height x ∧
        (a ≤ r.slot y ∧ r.slot y ≤ b ∧ r.slot y ∈ r.others)) :
    loneIn calm r.toDrawn a b ≤ 2 * LongestChain.theirs r.toDrawn a b := by
  have hex (s : Nat) : ∃ x, ∃ j, ∃ y, (a ≤ s ∧ s ≤ b ∧ calm s ∧ (r.makers s).ncard = 1) →
      (r.slot x = s ∧ Honest r x) ∧ y ≤ T j ∧ r.height y = r.height x ∧
        (a ≤ r.slot y ∧ r.slot y ≤ b ∧ r.slot y ∈ r.others) := by
    by_cases hs : a ≤ s ∧ s ≤ b ∧ calm s ∧ (r.makers s).ncard = 1
    · obtain ⟨x, rfl, h₂, hu⟩ := h.lone_block hs.2.2.2
      obtain ⟨j, y, hy⟩ := hT x h₂ hs.2.2.1 hs.1 hs.2.1 hu
      exact ⟨x, j, y, fun _ => ⟨⟨rfl, h₂⟩, hy⟩⟩
    · exact ⟨⊥, true, ⊥, fun hc => absurd hc hs⟩
  choose f j g hf using hex
  let O : Set Nat := {s | a ≤ s ∧ s ≤ b ∧ s ∈ r.others}
  have := Set.ncard_le_ncard_of_injOn (t := (Set.univ : Set Bool) ×ˢ O)
    (s := {s | a ≤ s ∧ s ≤ b ∧ calm s ∧ (r.makers s).ncard = 1 ∧ s ∉ r.others})
    (fun s => (j s, r.slot (g s)))
    (fun s hs => ⟨trivial, (hf s ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩).2.2.2⟩)
    (fun s hs t ht he => by
      obtain ⟨⟨h₁, h₂⟩, hy, hh, -⟩ := hf s ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
      obtain ⟨⟨h₃, h₄⟩, hz, hk, -⟩ := hf t ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
      obtain ⟨hj, hs'⟩ := Prod.mk.inj he
      rw [← hj] at hz
      rw [h.eq_of_slot hy hz hs', hk] at hh
      rcases lt_trichotomy (r.slot (f s)) (r.slot (f t)) with hl | hl | hl
      · exact absurd hh.symm (h.honest_lt hd h₂ h₄ hl (h₃.symm ▸ ht.2.1.trans hb)
          (.inl (h₁.symm ▸ hs.2.2.1))).ne
      · rw [← h₁, ← h₃, hl]
      · exact absurd hh (h.honest_lt hd h₄ h₂ hl (h₁.symm ▸ hs.2.1.trans hb)
          (.inl (h₃.symm ▸ ht.2.2.1))).ne)
    (Set.finite_univ.prod finite_slots)
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool] at this
  exact this

/-! ## Safety -/

/-- The fork: two chains of blocks of slots before `t`, both at least as high as every honest block
before `t` that is alone in its slot. A block that is `depth` deep in the first is on the second. -/
theorem no_fork (h : Follows r) {depth m t : Nat} (hd : Heard calm r)
    (hs : Few calm depth r.toDrawn m r.stop) (hmt : m ≤ t) (ht : t ≤ r.stop)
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
  -- the others have too few slots for the fork
  have hlone : loneIn calm r.toDrawn c (t - 1) ≤ 2 * LongestChain.theirs r.toDrawn c (t - 1) := by
    refine h.lone_le_two hd (by omega) (T := fun j => bif j then T₁ else T₂)
      fun x hx hxc hcx hxt hu => ?_
    have hxt' : r.slot x < t := by omega
    have hax := hc₂ x hx hxc hcx (by omega)
    obtain ⟨y, hy, hyh⟩ := h.exists_height T₁ (htop₁ x hx hxc hxt' hu)
    obtain ⟨z, hz, hzh⟩ := h.exists_height T₂ (htop₂ x hx hxc hxt' hu)
    have hy' := hrange ha₁ hslot₁ hy (hyh.symm ▸ hax)
    have hz' := hrange ha₂ hslot₂ hz (hzh.symm ▸ hax)
    -- an honest block of this height is the lone block itself
    have same {w : B} (hw : Honest r w) (hwt : r.slot w ≤ t - 1)
        (hwh : r.height w = r.height x) : w = x := by
      rcases lt_trichotomy (r.slot w) (r.slot x) with hl | hl | hl
      · exact absurd hwh (h.honest_lt hd hw hx hl (by omega) (.inr hxc)).ne
      · exact hu w hl hw
      · exact absurd hwh (h.honest_lt hd hx hw hl (by omega) (.inl hxc)).ne'
    rcases hT₁ y hy hy'.1 with hyo | hyo
    · rcases hT₂ z hz hz'.1 with hzo | hzo
      · have := hmax x (same hyo hy'.2.2 hyh ▸ hy) ⟨same hzo hz'.2.2 hzh ▸ hz, .inr hx⟩
        omega
      · exact ⟨false, z, hz, hzh, hz'.2.1, hz'.2.2, hzo⟩
    · exact ⟨true, y, hy, hyh, hy'.2.1, hy'.2.2, hyo⟩
  -- the chain above the fork is long enough for `Few`
  have hlong := h.heights_le_slots (T := T₁) (m := r.height a) (n := r.height T₁)
    (S := {s | c ≤ s ∧ s ≤ t - 1 ∧ ((r.makers s).Nonempty ∨ s ∈ r.others)}) finite_slots
    (fun x hx hh _ => by
      obtain ⟨h0, h₁, h₂⟩ := hrange ha₁ hslot₁ hx hh
      exact ⟨h₁, h₂, (hT₁ x hx h0).imp_left fun ⟨v, hv⟩ => ⟨v, (h.builds _ v x hv).1⟩⟩) le_rfl
  have := hs c (t - 1) (by omega) (by omega) (by omega) (show depth ≤ _ by omega)
  omega

/-- **A confirmed block stays on every tip.** -/
theorem stays_confirmed (h : Follows r) {depth s : Nat} (hd : Heard calm r)
    (hs : Few calm depth r.toDrawn s r.stop) {v : V}
    (hv : v ∈ r.awake s) {b : B} (hb : b ≤ r.tip v s)
    (hdeep : r.height b + depth ≤ r.height (r.tip v s)) {t : Nat} (hst : s ≤ t)
    (ht : t ≤ r.stop) {u : V} (hu : u ∈ r.awake t) : b ≤ r.tip u t := by
  classical
  induction t using Nat.strong_induction_on generalizing u with
  | _ t ih =>
    have htop : ∀ x, Honest r x → calm (r.slot x) → r.slot x < t →
        (∀ y, r.slot y = r.slot x → Honest r y → y = x) → r.height x ≤ r.height (r.tip u t) :=
      fun x hx hc hl _ => h.honest_le_tip hd hx hl ht (.inl hc) hu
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
      have hble := ih _ hyt hsy (by omega) hwa
      have hlast : ∀ x, Honest r x → calm (r.slot x) → r.slot x < t →
          (∀ y, r.slot y = r.slot x → Honest r y → y = x) → r.height x ≤ r.height y := by
        intro x hx hxc hxt hu
        rcases lt_trichotomy (r.slot x) (r.slot y) with hl | hl | hl
        · exact (h.honest_lt hd hx hy hl (by omega) (.inl hxc)).le
        · rw [hu y hl.symm hy]
        · exact absurd ⟨x, hx, hsy.trans hl.le, hxt, rfl⟩ (hG _ hl hxt.le)
      -- of this block and the tip that confirmed `b`, take the higher one
      by_cases hle : r.height (r.tip v s) ≤ r.height y
      · refine h.no_fork hd hs hst ht (h.honest_seen hy) (h.tip_seen hu) ?_ hslot hlast htop
          (hble.trans hc.le) hbs (hdeep.trans hle)
        intro x hx _
        exact (hx.lt_or_eq.elim (fun hl => (h.slots _ _ hl).le) fun he => he ▸ le_rfl).trans_lt hyt
      · exact h.no_fork hd hs hst ht (h.tip_seen hv) (h.tip_seen hu)
          (fun x hx h0 => (h.slot_lt hv hx h0).trans_le hst) hslot
          (fun x hx hc hxt hu => (hlast x hx hc hxt hu).trans (not_le.mp hle).le) htop hb hbs hdeep
    · refine h.no_fork hd hs hst ht (h.tip_seen hv) (h.tip_seen hu)
        (fun x hx h0 => (h.slot_lt hv hx h0).trans_le hst) hslot
        (fun x hx hc hl _ => h.honest_le_tip hd hx ?_ (by omega) (.inl hc) hv) htop hb hbs hdeep
      by_contra hc
      exact hm ⟨x, hx, not_lt.mp hc, hl⟩

/-! ## Progress -/

/-- **Every item gets in**: in a lucky stretch from slot `a` on, an honest block becomes `depth`
deep. -/
theorem exists_deep (h : Follows r) {depth i a t : Nat} (hd : Heard calm r)
    (ht : t ≤ r.stop)
    (hs : Few calm depth r.toDrawn t r.stop) (hc : ∀ s ≥ a, calm s)
    (hl : 2 * LongestChain.theirs r.toDrawn a (a + i) + 2 * depth < lone r.toDrawn a (a + i))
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
    h.lone_le_heights hd (by omega) fun x hx h₀ h₁ h₂ =>
      ⟨hc₂ x hx h₀ h₁ (by omega), h.honest_le_tip hd hx (by omega) ht (.inl h₀) hv⟩
  have hdown := h.heights_le_slots (T := r.tip v t) (m := r.height m)
    (n := r.height (r.tip v t) - depth) (S := {s | c ≤ s ∧ s ≤ t - 1 ∧ s ∈ r.others})
    finite_slots (fun x hx h₁ h₂ => by
      have hlt := h.lt_of_height hm hx h₁
      have h0 : x ≠ ⊥ := (bot_le.trans_lt hlt).ne'
      have hxt := h.slot_lt hv hx h0
      refine ⟨hc₁ x hlt, by omega,
        (h.tip_seen hv x hx h0).resolve_left fun hh => ?_⟩
      by_cases hxa : r.slot x < a
      · exact absurd (hmax x hx (.inr ⟨hh, hxa⟩)) (not_le.mpr h₁)
      · exact hn ⟨x, hx, hh, not_lt.mp hxa, by omega⟩) (Nat.sub_le _ _)
  have hoth : {s | c ≤ s ∧ s ≤ t - 1 ∧ s ∈ r.others}.ncard =
    LongestChain.theirs r.toDrawn c (t - 1) := rfl
  have hin : lone r.toDrawn a (a + i) ≤ loneIn calm r.toDrawn c (t - 1) := Set.ncard_le_ncard
    (fun s hs => ⟨hca.trans hs.1, by have := hs.2.1; omega, hc s hs.1, hs.2.2⟩) finite_slots
  have huse : loneIn calm r.toDrawn c (t - 1) ≤
      {s | c ≤ s ∧ s ≤ t - 1 ∧ ((r.makers s).Nonempty ∨ s ∈ r.others)}.ncard :=
    Set.ncard_le_ncard (fun _ h => ⟨h.1, h.2.1, .inl
      (Set.nonempty_of_ncard_ne_zero (by rw [h.2.2.2.1]; exact one_ne_zero))⟩) finite_slots
  have := hs c (t - 1) (by omega) (by omega) (by omega) (show depth ≤ _ by omega)
  omega

end Follows

section Guarantees
variable {depth i : Nat} {r : (system V B Tx depth).Run} {t₀ : Int}

/-- What a node reads. -/
abbrev reads (r : (system V B Tx depth).Run) (v : V) (s : Nat) : Set B :=
  {b | b ≤ r.1.tip v s ∧ r.1.height b + depth ≤ r.1.height (r.1.tip v s)}

/-- What is confirmed in slot `s` is confirmed in every later slot. -/
theorem lasting (h : Follows r.1) (hd : Heard calm r.1) {s t : Nat}
    (hs : Few calm depth r.1.toDrawn s r.1.stop) (hst : s < t) (ht : t ≤ r.1.stop)
    (hc : calm s ∨ calm t) {v u : V} (hv : v ∈ r.1.awake s) (hu : u ∈ r.1.awake t) :
    reads r v s ⊆ reads r u t := fun _ hb =>
  ⟨h.stays_confirmed hd hs hv hb.1 hb.2 hst.le ht hu,
    hb.2.trans (h.tip_mono hd hst ht hc hv hu)⟩

/-- **Safety from `t₀` on**, if the network works and the others are few from then on. -/
theorem safe (h : Follows r.1) (hd : Heard calm r.1)
    (hs : ∀ m : Nat, t₀ ≤ m → calm m ∧ Few calm depth r.1.toDrawn m r.1.stop) :
    ((system V B Tx depth).shown r).Safe (reads r) t₀ := by
  have key {i j : Nat} (hi : t₀ ≤ i) (hij : i < j) (hj : j ≤ r.1.stop) {u v : V}
      (hu : u ∈ r.1.awake i) (hv : v ∈ r.1.awake j) : reads r u i ⊆ reads r v j :=
    lasting h hd (hs i hi).2 hij hj (.inl (hs i hi).1) hu hv
  refine ⟨fun u v i j hi' hi hj' hj hu hv => ?_, fun v i j _ hi' hij hj' _ hi hj => ?_,
    fun v i _ _ _ a ha b hb => h.tree a b _ ha.1 hb.1⟩
  · change t₀ ≤ (i : Int) at hi
    change t₀ ≤ (j : Int) at hj
    rcases lt_trichotomy i j with hl | rfl | hl
    · exact .inl (key hi hl hj' hu hv)
    · -- the higher one of two tips of one slot confirms at least as much
      have same {u v : V} (hu : u ∈ r.1.awake i) (hv : v ∈ r.1.awake i)
          (hh : r.1.height (r.1.tip u i) ≤ r.1.height (r.1.tip v i)) :
          reads r u i ⊆ reads r v i := fun b hb =>
        ⟨h.stays_confirmed hd (hs i hi).2 hu hb.1 hb.2 le_rfl hi' hv, hb.2.trans hh⟩
      exact (le_total _ _).imp (same hu hv) (same hv hu)
    · exact .inr (key hj hl hi' hv hu)
  · rcases hij.eq_or_lt with rfl | hl
    · exact subset_rfl
    · exact key hi' hl hj' hi hj

/-- **Progress from `t₀` on**, if also every stretch from then on is lucky until the item is due. -/
theorem live (h : Follows r.1) (hi : Includes r.1 r.2) (hd : Delivers calm r.1 r.2)
    (h0 : 0 ≤ t₀) (hs : ∀ m : Nat, t₀ ≤ m → calm m ∧ Few calm depth r.1.toDrawn m r.1.stop)
    {a : Int} (ha : a ≤ t₀) : ((system V B Tx depth).shown r).Live (reads r) t₀
      ((system V B Tx depth).delays r (pace.latency i + 1))
      fun t' => Lucky depth r.1.toDrawn i a t' := by
  intro x t t' hx ht hstop hl v hv
  have hstop : t'.toNat ≤ r.1.stop := Int.toNat_le.2 hstop
  obtain ⟨s, u, hst, hu, hx⟩ := hx
  have hdelay : (system V B Tx depth).delays r (pace.latency i + 1) =
      ((i + 1 + 1 : Nat) : Int) := mul_one _
  rw [hdelay] at ht
  -- from the next slot on every maker has the transaction
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (h0.trans (le_max_right t t₀))
  obtain ⟨b, hb, ⟨w, hw⟩, hsb, hdeep⟩ :=
    h.exists_deep (a := c + 1) hd.heard hstop (hs t'.toNat (by omega)).2
      (fun s hs' => (hs s (by omega)).1)
      (hl (c + 1) (by omega) (by omega)) (by omega) hv
  have hwa := (h.makes _ w (h.builds _ w b hw).1).1
  have hbt := h.slot_lt hv hb (h.honest_ne_bot ⟨w, hw⟩)
  obtain ⟨c, hc, hxc⟩ := hi.all _ w b hw x
    ((hd s _ (by omega) (by omega) (.inr (hs _ (by omega)).1) u hu w hwa).2.2 hx)
  exact ⟨c, ⟨hc.trans hb, (Nat.add_le_add_right (h.height_le hc) _).trans hdeep⟩, hxc⟩

omit [PartialOrder B] [OrderBot B] in
theorem Sleepy.few {r : Run V B} {I : Intake V B Tx} (hs : Sleepy depth r I) (m : Nat) :
    Few (fun _ => True) depth r.toDrawn m r.stop := fun a b _ _ hb hab =>
  (hs.2 a b (Nat.zero_le _) hb hab).trans_le
    (Set.ncard_le_ncard (fun _ h => ⟨h.1, h.2.1, trivial, h.2.2⟩) finite_slots)

/-- **It goes on with whoever is awake**, for all types and every depth. -/
theorem goesOn (depth : Nat) : (system V B Tx depth).Promises .available
    (GoesOn (fun r => Sleepy depth r.1 r.2) (Lucky depth) pace) := by
  rintro f hf r hr
  obtain rfl := Option.some.inj hf
  exact .inr ⟨fun hs => safe hr.1 hs.1.heard fun m _ => ⟨trivial, hs.few m⟩,
    fun i hs => live hr.1 hr.2 hs.1 le_rfl (fun m _ => ⟨trivial, hs.few m⟩) le_rfl⟩

/-! ## Recovery: the honest blocks outrun what the others hold back -/

theorem theirs_split (d : Drawn V) (a m b : Nat) :
    theirs d a b ≤ theirs d a m + theirs d (m + 1) b :=
  (Set.ncard_le_ncard (fun s h => (le_or_gt s m).imp (fun hs => ⟨h.1, hs, h.2.2⟩)
    fun hs => ⟨hs, h.2⟩) (finite_slots.union finite_slots)).trans (Set.ncard_union_le _ _)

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
    s + i ≤ G + n * (i + 1) → 2 * theirs d s (s + i) + 2 * depth < lone d s (s + i)) :
    2 * theirs d (G + 1) (G + n * (i + 1)) + n * (2 * depth + 1) ≤
      lone d (G + 1) (G + n * (i + 1)) := by
  induction n with
  | zero => rw [theirs_empty d (by omega)]; simp
  | succ n ih =>
    have e : (n + 1) * (i + 1) = n * (i + 1) + (i + 1) := Nat.succ_mul _ _
    have e' : (n + 1) * (2 * depth + 1) = n * (2 * depth + 1) + (2 * depth + 1) := Nat.succ_mul _ _
    have h₁ := ih fun s h₁ h₂ => hl s h₁ (by omega)
    have h₂ := hl (G + n * (i + 1) + 1) (by omega) (by omega)
    rw [show G + n * (i + 1) + 1 + i = G + (n + 1) * (i + 1) by omega] at h₂
    have h₃ := theirs_split d (G + 1) (G + n * (i + 1)) (G + (n + 1) * (i + 1))
    have h₄ := lone_split d (a := G + 1) (m := G + n * (i + 1)) (b := G + (n + 1) * (i + 1))
      (by omega) (by omega)
    omega

omit [PartialOrder B] [OrderBot B] in
/-- After the time that `pace` gives, the lone blocks since `g` are more than twice all slots that
the others ever had. -/
theorem Healthy.few {r : Run V B} {I : Intake V B Tx} {g : Int} (hs : Healthy depth r I g)
    (h1 : 1 ≤ depth) (hl : ∀ s : Nat, g.toNat + 1 ≤ s →
      s + i ≤ g.toNat + (g.toNat + 1) * (i + 1) →
        2 * theirs r.toDrawn s (s + i) + 2 * depth < lone r.toDrawn s (s + i)) {m : Nat}
    (hm : g.toNat + (g.toNat + 1) * (i + 1) < m) :
    Few (fun s => g < s) depth r.toDrawn m r.stop := by
  intro a b _ hb he hab
  set G := g.toNat
  have hin : lone r.toDrawn (max a (G + 1)) b ≤ loneIn (fun s => g < s) r.toDrawn a b :=
    Set.ncard_le_ncard (fun s h => ⟨(le_max_left _ _).trans h.1, h.2.1, by
      have := (le_max_right _ _).trans h.1; omega, h.2.2⟩) finite_slots
  refine lt_of_lt_of_le ?_ hin
  by_cases ha : G + 1 ≤ a
  · rw [max_eq_left ha]
    exact hs.2 a b ha he hab
  rw [max_eq_right (by omega)]
  have h₁ : theirs r.toDrawn a G ≤ G + 1 := by
    have := Set.ncard_le_ncard (t := (Finset.range (G + 1) : Set Nat))
      (fun s (h : a ≤ s ∧ s ≤ G ∧ s ∈ r.others) =>
        Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (Finset.finite_toSet _)
    rwa [Set.ncard_coe_finset, Finset.card_range] at this
  have h₂ := surplus (G + 1) hl
  -- the rest of the stretch costs less than `2 * depth`
  have h₃ : 2 * theirs r.toDrawn (G + (G + 1) * (i + 1) + 1) b + 2 ≤
      lone r.toDrawn (G + (G + 1) * (i + 1) + 1) b + 2 * depth := by
    by_cases h : Long depth r.toDrawn (G + (G + 1) * (i + 1) + 1) b
    · have := hs.2 _ b (by omega) he h
      omega
    · have : theirs r.toDrawn (G + (G + 1) * (i + 1) + 1) b < depth := by
        refine not_le.mp fun hc => h (le_trans hc ?_)
        exact Set.ncard_le_ncard (fun _ h => ⟨h.1, h.2.1, .inr h.2.2⟩) finite_slots
      omega
  have h₄ := theirs_split r.toDrawn a G b
  have h₅ := theirs_split r.toDrawn (G + 1) (G + (G + 1) * (i + 1)) b
  have h₆ := lone_split r.toDrawn (a := G + 1) (m := G + (G + 1) * (i + 1)) (b := b) (by omega)
    (by omega)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have h₇ : (G + 1) * (2 * (e + 1) + 1) = 3 * (G + 1) + 2 * (G * e) + 2 * e := by ring
  omega

theorem healed_eq (g : Int) : pace.healed (system V B Tx depth) r i g =
    ((g.toNat + ((g.toNat + 1) * (i + 1) + 1) : Nat) : Int) := by
  change max g 0 + (((g.toNat + 1) * (i + 1) + 1 : Nat) : Int) * 1 = _
  rw [mul_one, Nat.cast_add g.toNat]
  omega

theorem started_eq (g : Int) : pace.started (system V B Tx depth) r g = max g 0 + 1 := by
  change max g 0 + ((0 : Nat) : Int) * 1 + 1 = _
  omega

/-- What `Healthy` gives once the run has recovered. -/
theorem recovered {g : Int} (h1 : 1 ≤ depth) (hs : Healthy depth r.1 r.2 g)
    (hl : Lucky depth r.1.toDrawn i (pace.started (system V B Tx depth) r g)
      (pace.healed (system V B Tx depth) r i g)) (m : Nat)
    (hm : pace.healed (system V B Tx depth) r i g ≤ m) :
    g < m ∧ Few (fun s => g < s) depth r.1.toDrawn m r.1.stop := by
  rw [healed_eq] at hm hl
  rw [started_eq] at hl
  refine ⟨by omega, hs.few (i := i) h1 (fun s h₁ h₂ => hl s (by omega) (by omega)) (by omega)⟩

/-- **It is safe again**, for all types and every depth of at least 1. -/
theorem safeAgain (h1 : 1 ≤ depth) : (system V B Tx depth).Promises
    .available (SafeAgain (fun r => Healthy depth r.1 r.2) (Lucky depth) pace) := by
  rintro f hf r hr
  obtain rfl := Option.some.inj hf
  exact .inr fun i g hs hl => safe hr.1 hs.1.heard (recovered h1 hs hl)

/-- **It is live again**, for all types and every depth of at least 1. -/
theorem liveAgain (h1 : 1 ≤ depth) : (system V B Tx depth).Promises
    .available (LiveAgain (fun r => Healthy depth r.1 r.2) (Lucky depth) pace) := by
  rintro f hf r hr
  obtain rfl := Option.some.inj hf
  refine .inr fun i g hs x t t' hx ht hend hl => ?_
  have hlate : pace.healed (system V B Tx depth) r i g ≤ t' := by
    have : (system V B Tx depth).delays r (pace.latency i + 1) = ((i + 1 + 1 : Nat) : Int) :=
      mul_one _
    rw [this] at ht
    omega
  refine live hr.1 hr.2 hs.1 (by rw [healed_eq]; exact Int.natCast_nonneg _)
    (recovered h1 hs ((Lucky depth).part hl le_rfl hlate)) ?_ x t t' hx ht hend hl
  change pace.started (system V B Tx depth) r g ≤ _
  rw [healed_eq, started_eq]
  omega

/-- **It lasts through an outage**, for all types and every depth. -/
theorem lasts (depth : Nat) : (system V B Tx depth).Promises .available
    (Lasts .available (fun r => Outage depth r.1 r.2) 0) := by
  rintro f hf r hr
  obtain rfl := Option.some.inj hf
  refine .inr fun T b₀ b₁ ⟨h0, h₁, h₂, hd, hs⟩ v hv t ht hend u hu => ?_
  have e : (system V B Tx depth).delays r 0 = 0 := Int.zero_mul _
  rw [e] at ht
  refine lasting (calm := fun s => s < b₀ ∨ b₁ < s) hr.1 hd.heard (fun a b ha hb he hab => ?_)
    (show T.toNat < t.toNat by omega) (Int.toNat_le.2 hend) (.inl (.inl (by omega))) hv hu
  refine (hs a b (by omega) (by omega) he hab).trans_le ?_
  unfold lone loneIn
  rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun s h₁ h₂ => by
    have := h₁.2.1; have := h₂.1; omega) finite_slots finite_slots]
  refine Set.ncard_le_ncard (fun s hs => ?_) finite_slots
  rcases hs with h | h
  · have := h.2.1
    exact ⟨h.1, by omega, .inl (by omega), h.2.2⟩
  · have := h.1
    exact ⟨by omega, h.2.1, .inr (by omega), h.2.2⟩

/-- **What a node reads users gave to a node before**, or the others put it in. -/
theorem noneInvented : (system V B Tx depth).Always .available
    fun r f => ((system V B Tx depth).shown r).NoneInvented (Planted r.1 r.2) f := by
  rintro f hf r hr
  obtain rfl := Option.some.inj hf
  rintro v s - - x ⟨b, ⟨hb, -⟩, hx⟩
  by_cases h : ∃ t ≤ s, ∃ u, (u, b) ∈ r.1.made t
  · obtain ⟨t, ht, u, hu⟩ := h
    have hw := (hr.1.makes t u (hr.1.builds t u b hu).1).1
    obtain ⟨s', hs', w, hw, hx⟩ := (hr.2.given t u hw).2 x (hr.2.only.2 t u b hu hx)
    exact .inl ⟨s', w, Int.ofNat_le.2 (hs'.trans ht), hw, hx⟩
  · push Not at h
    exact .inr ⟨b, hb, hx, h⟩

theorem cutShort : (system V B Tx depth).CutShort := by
  intro r hr b h0 _
  refine ⟨({ r.1 with stop := b.toNat }, r.2), ⟨{ hr.1 with }, { hr.2 with }⟩, fun t => ?_,
    fun s f hf v t _ => ?_⟩
  · change t ≤ (b.toNat : Int) ↔ t ≤ b
    rw [Int.toNat_of_nonneg h0]
  · cases s <;> cases hf
    rfl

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
  have hs : {s | 0 ≤ s ∧ s ≤ i ∧ (r.makers s).ncard = 1 ∧ s ∉ r.others} ⊆
      (Finset.Icc 1 i : Set Nat) := by
    rintro s ⟨-, hi, hm, -⟩
    rcases Nat.eq_zero_or_pos s with rfl | hp
    · rw [h.makers_zero, Set.ncard_empty] at hm; omega
    · exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hp, hi⟩)
  have := Set.ncard_le_ncard hs (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel] at this

/-- **The situation occurs at no pace up to `2 * depth`.** -/
theorem not_occurs {depth i : Nat} (hi : i ≤ 2 * depth) :
    ¬ GoesOn.Occurs (system V B Tx depth) (fun r => Sleepy depth r.1 r.2) (Lucky depth)
      pace .available i := by
  rintro ⟨f, r, t', -, ⟨⟨⟨hr, -⟩, -⟩, -, hl, x, t, v, h0, -, -, ht, -⟩⟩
  have h₁ := Follows.lone_le hr i
  change t + ((i + 1 + 1 : Nat) : Int) * 1 ≤ t' at ht
  have h₂ : 2 * theirs r.1.toDrawn 0 (0 + i) + 2 * depth < lone r.1.toDrawn 0 (0 + i) :=
    hl 0 le_rfl (show ((0 : Nat) + i : Int) ≤ t' by omega)
  rw [Nat.zero_add] at h₂
  omega

/-! ## On which blocks the situations occur

`f` is an infinite chain of blocks from genesis on. One honest node `u` makes them, one in every
slot from 1 on except slot `p`, to which the others have a right that they do not use. Until slot
`g` nobody else hears of a block. No other block is made. All nodes are awake all the time. Users
give everybody all transactions at the start of slot `t₀`. So no block of an earlier slot has
one. -/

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

/-- The slot of a block, by its place in the chain. -/
def slotAt (p n : Nat) : Nat := if n < p then n else n + 1

/-- How many blocks were made before a slot. -/
def upTo (p s : Nat) : Nat := if s ≤ p then s - 1 else s - 2

open Classical in
/-- How many of them a node knows at the start of a slot. -/
noncomputable def heardOf (u : V) (g p : Nat) (v : V) (s : Nat) : Nat :=
  if v = u ∨ g < s then upTo p s else 0

/-- The run. -/
noncomputable def oneMissed (f : Nat → B) (u : V) (g p stop : Nat) : Run V B where
  makers s := {v | v = u ∧ 1 ≤ s ∧ s ≠ p}
  others := {p}
  height b := {a | a < b}.ncard
  awake _ := Set.univ
  made s := {q | q.1 = u ∧ ∃ n, 1 ≤ n ∧ slotAt p n = s ∧ q.2 = f n}
  slot b := slotAt p {a | a < b}.ncard
  known v s := {b | ∃ n ≤ heardOf u g p v s, f n = b}
  tip v s := f (heardOf u g p v s)
  stop := stop

/-- Users give everybody all transactions at the start of slot `t₀`. Every block from then on has
them all. -/
noncomputable def order (Tx : Type) (p t₀ : Nat) : Intake V B Tx where
  txs b := {_x | t₀ ≤ slotAt p {a | a < b}.ncard}
  asked _ s := {_x | t₀ ≤ s}
  has _ s := {_x | t₀ ≤ s}

section OneMissed
variable {depth i : Nat} {f : Nat → B} {u v w : V} {g p stop t₀ : Nat}

omit [PartialOrder B] [OrderBot B] in
private theorem heardOf_of {s : Nat} (h : v = u ∨ g < s) : heardOf u g p v s = upTo p s :=
  ite_eq_left h

omit [PartialOrder B] [OrderBot B] in
private theorem heardOf_le (s : Nat) : heardOf u g p v s ≤ upTo p s := by
  unfold heardOf
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

private theorem upTo_mono {s t : Nat} (h : s ≤ t) : upTo p s ≤ upTo p t := by
  unfold upTo
  split_ifs <;> omega

omit [PartialOrder B] [OrderBot B] in
private theorem heardOf_lt (hp : 1 ≤ p) {n s : Nat} (hn : n ≤ heardOf u g p v s) (h0 : n ≠ 0) :
    slotAt p n < s := by
  have := hn.trans (heardOf_le s)
  unfold slotAt upTo at *
  split_ifs at * <;> omega

theorem missed_follows (ht : Tree B) (hf : Endless f) (hp : 1 ≤ p) :
    Follows (oneMissed f u g p stop) where
  tree := ht.chain
  height b := ⟨rfl, ht.finite b⟩
  slots a b hab := by
    have := Set.ncard_lt_ncard (s := {x | x < a}) (t := {x | x < b})
      ⟨fun _ hx => lt_trans hx hab, fun hs => lt_irrefl a (hs hab)⟩ (ht.finite b)
    change slotAt p _ < slotAt p _
    unfold slotAt
    split_ifs <;> omega
  past s v b hb := by
    obtain ⟨n, hn, rfl⟩ := hb
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact .inl hf.1
    · refine .inr ?_
      change slotAt p {a | a < f n}.ncard < s
      rw [hf.ncard ht]
      exact heardOf_lt hp hn (by omega)
  longest s v _ := by
    refine ⟨⟨_, le_rfl, rfl⟩, fun b ⟨n, hn, hb⟩ => ?_⟩
    change {a | a < b}.ncard ≤ {a | a < f (heardOf u g p v s)}.ncard
    rwa [← hb, hf.ncard ht, hf.ncard ht]
  keeps s v _ _ b hb := by
    obtain ⟨n, hn, rfl⟩ := hb
    refine ⟨n, hn.trans ?_, rfl⟩
    by_cases h : v = u ∨ g < s
    · rw [heardOf_of h, heardOf_of (h.imp_right (Nat.lt_succ_of_lt ·))]
      exact upTo_mono (Nat.le_succ s)
    · exact (ite_eq_right h).trans_le (Nat.zero_le _)
  stays s v _ _ h := by
    change {a | a < f _}.ncard = {a | a < f _}.ncard at h
    rw [hf.ncard ht, hf.ncard ht] at h
    exact congrArg f h
  makes s v hv := by
    obtain ⟨rfl, h1, h2⟩ := hv
    refine ⟨trivial, f (if s < p then s else s - 1), fun b => ⟨?_, ?_⟩⟩
    · rintro ⟨-, n, hn, hs, hb⟩
      refine Eq.trans hb (congrArg f ?_)
      unfold slotAt at hs
      split_ifs at * <;> omega
    · rintro rfl
      refine ⟨rfl, _, ?_, ?_, rfl⟩
      · split_ifs <;> omega
      · unfold slotAt
        split_ifs <;> omega
  builds s v b hb := by
    obtain ⟨rfl, n, hn, hs, rfl⟩ := hb
    refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
    · unfold slotAt at hs; split_ifs at hs <;> omega
    · unfold slotAt at hs; split_ifs at hs <;> omega
    · change slotAt p {a | a < f n}.ncard = s
      rw [hf.ncard ht, hs]
    · have : n = heardOf v g p v s + 1 := by
        rw [heardOf_of (.inl rfl)]
        unfold slotAt upTo at *
        split_ifs at * <;> omega
      rw [this]
      exact hf.2 _
  rights v s c hc b hbc h0 := by
    obtain ⟨n, -, rfl⟩ := hc
    obtain ⟨m, rfl⟩ := hf.of_le ht n b hbc
    refine .inl ⟨u, rfl, m, Nat.pos_of_ne_zero fun h => h0 (by rw [h, hf.1]), ?_, rfl⟩
    exact congrArg (slotAt p) (hf.ncard ht m).symm

theorem missed_includes (ht : Tree B) (hf : Endless f) (hp : 1 ≤ p) (h0 : 1 ≤ t₀) :
    Includes (oneMissed f u g p stop) (order Tx p t₀ : Intake V B Tx) := by
  have slot {s v b} (h : (v, b) ∈ (oneMissed f u g p stop).made s) :
      slotAt p {a | a < b}.ncard = s := ((missed_follows ht hf hp).builds s v b h).2.1
  refine ⟨fun s v _ => ⟨subset_rfl, fun x hx => ⟨s, le_rfl, v, trivial, hx⟩⟩,
    fun s v b hb x hx => ⟨b, le_rfl, ?_⟩, ?_, fun s v b hb x hx => ?_⟩
  · change t₀ ≤ slotAt p _
    rw [slot hb]
    exact hx
  · ext x
    change t₀ ≤ slotAt p {a : B | a < ⊥}.ncard ↔ False
    rw [← hf.1, hf.ncard ht, slotAt, ite_eq_left (by omega)]
    exact iff_of_false (by omega) id
  · change t₀ ≤ slotAt p _ at hx
    rwa [slot hb] at hx

omit [OrderBot B] in
/-- The network works in the slots after `g`, and in those of an outage that stops nothing. -/
theorem missed_delivers {calm : Nat → Prop} (hc : ∀ s t, s < t → calm s ∨ calm t → g < t) :
    Delivers calm (oneMissed f u g p stop) (order Tx p t₀ : Intake V B Tx) := by
  intro s t hst _ h v _ w _
  have hg := hc s t hst h
  have hw : heardOf u g p w t = upTo p t := heardOf_of (.inr hg)
  refine ⟨fun b ⟨n, hn, hb⟩ => ⟨n, ?_, hb⟩, fun b hb => ?_, fun y hy => le_trans hy hst.le⟩
  · rw [hw]
    exact hn.trans ((heardOf_le s).trans (upTo_mono hst.le))
  · obtain ⟨-, n, hn, hs, hb⟩ := hb
    refine ⟨n, ?_, hb.symm⟩
    rw [hw]
    unfold upTo slotAt at *
    split_ifs at * <;> omega

/-- The network does not work before `g`: only `u` knows the first block then. -/
theorem missed_disturbed (hf : Endless f) (hw : w ≠ u) (hp : 2 ≤ p) {g' : Int} (h0 : 0 ≤ g')
    (hg : g' + 1 < g) (hs : g ≤ stop) :
    ¬ Healthy depth (oneMissed f u g p stop) (order Tx p t₀ : Intake V B Tx) g' := by
  intro h
  obtain ⟨n, hn, he⟩ := (h.1 1 g (by omega) hs (.inr (by omega)) u trivial w trivial).2.1 (f 1)
    ⟨rfl, 1, le_rfl, ite_eq_left (by omega), rfl⟩
  obtain rfl := hf.strictMono.injective he
  rw [show heardOf u g p w g = 0 from ite_eq_right (not_or.2 ⟨hw, lt_irrefl g⟩)] at hn
  omega

omit [OrderBot B] in
private theorem missed_theirs (a b : Nat) : a ≤ p ∧ p ≤ b ∧
    theirs (oneMissed f u g p stop).toDrawn a b = 1 ∨
      ¬ (a ≤ p ∧ p ≤ b) ∧ theirs (oneMissed f u g p stop).toDrawn a b = 0 := by
  by_cases h : a ≤ p ∧ p ≤ b
  · refine .inl ⟨h.1, h.2, (congrArg Set.ncard (?_ : _ = ({p} : Set Nat))).trans
      (Set.ncard_singleton p)⟩
    exact Set.ext fun s => ⟨fun h => h.2.2, by rintro rfl; exact ⟨h.1, h.2, rfl⟩⟩
  · refine .inr ⟨h, (congrArg Set.ncard (?_ : _ = (∅ : Set Nat))).trans (Set.ncard_empty _)⟩
    exact Set.eq_empty_iff_forall_notMem.mpr fun s ⟨h₁, h₂, (h₃ : s = p)⟩ => h (h₃ ▸ ⟨h₁, h₂⟩)

omit [OrderBot B] in
private theorem missed_maker {s : Nat} (h1 : 1 ≤ s) (h2 : s ≠ p) :
    ((oneMissed f u g p stop).makers s).ncard = 1 := by
  rw [show (oneMissed f u g p stop).makers s = {u} by
    ext v; exact ⟨fun h => h.1, fun h => ⟨h, h1, h2⟩⟩, Set.ncard_singleton]

omit [OrderBot B] in
/-- All slots but slot 0 and slot `p` are lone. -/
private theorem missed_lone (a b : Nat) : b + 1 ≤ lone (oneMissed f u g p stop).toDrawn a b +
    theirs (oneMissed f u g p stop).toDrawn a b + max a 1 := by
  have hc : ((Finset.Icc (max a 1) b).erase p : Set Nat) ⊆ {s | a ≤ s ∧ s ≤ b ∧
      ((oneMissed f u g p stop).makers s).ncard = 1 ∧ s ∉ (oneMissed f u g p stop).others} := by
    intro s h
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at h
    exact ⟨by omega, h.2.2, missed_maker (by omega) h.1, h.1⟩
  have hn := Set.ncard_le_ncard hc finite_slots
  rw [Set.ncard_coe_finset, Finset.card_erase_eq_ite, Nat.card_Icc] at hn
  simp only [Finset.mem_Icc] at hn
  have := missed_theirs (f := f) (u := u) (g := g) (p := p) (stop := stop) a b
  unfold lone
  split_ifs at hn <;> omega

omit [OrderBot B] in
/-- The others are few, if slot `p` does not count or the depth leaves room for it. -/
theorem missed_few (hd : 1 ≤ depth) {k : Nat} (h : p < k ∨ stop < p ∨ 4 ≤ depth) :
    FewOthers depth (oneMissed f u g p stop).toDrawn k stop := by
  intro a b ha hb hl
  have h₁ := missed_theirs (f := f) (u := u) (g := g) (p := p) (stop := stop) a b
  have h₂ : {s | a ≤ s ∧ s ≤ b ∧ ((oneMissed f u g p stop).makers s).Nonempty}.ncard ≤
      lone (oneMissed f u g p stop).toDrawn a b := Set.ncard_le_ncard
    (fun s ⟨h₁, h₂, v, h₃⟩ => ⟨h₁, h₂, missed_maker h₃.2.1 h₃.2.2, h₃.2.2⟩) finite_slots
  have := hl.le
  omega

omit [OrderBot B] in
/-- Every stretch is lucky that has not both slot 0 and slot `p` in it, if the pace leaves room for
one of the two. -/
theorem missed_lucky (hi : 2 * depth < i) {a b : Int}
    (h : ∀ s : Nat, a ≤ s → (s + i : Int) ≤ b → s ≤ p → p ≤ s + i →
      1 ≤ s ∧ 2 * depth + 3 ≤ i) :
    Lucky depth (oneMissed f u g p stop).toDrawn i a b := by
  intro s h₁ h₂
  have h₃ := missed_theirs (f := f) (u := u) (g := g) (p := p) (stop := stop) s (s + i)
  have h₄ := missed_lone (f := f) (u := u) (g := g) (p := p) (stop := stop) s (s + i)
  have h₅ := h s h₁ h₂
  omega

/-- Before slot `t₀` nobody reads a transaction. -/
private theorem missed_unread (ht : Tree B) (hf : Endless f) (hp : 1 ≤ p) (h0 : 1 ≤ t₀) {s : Nat}
    (hs : s ≤ t₀) (x : Tx) : ¬ ∃ b, (b ≤ (oneMissed f u g p stop).tip v s ∧
      (oneMissed f u g p stop).height b + depth ≤
        (oneMissed f u g p stop).height ((oneMissed f u g p stop).tip v s)) ∧
      x ∈ (order Tx p t₀ : Intake V B Tx).txs b := by
  rintro ⟨b, ⟨hb, -⟩, hx⟩
  obtain ⟨n, rfl⟩ := hf.of_le ht _ b hb
  change t₀ ≤ slotAt p {a | a < f n}.ncard at hx
  rw [hf.ncard ht] at hx
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rw [slotAt, ite_eq_left (by omega)] at hx
    omega
  · have := heardOf_lt hp (hf.strictMono.le_iff_le.1 hb) h.ne'
    omega

/-- The transactions of slot `t₀` are owed when the run ends, `i + 2` slots later. -/
private theorem missed_owed [Nonempty Tx] (ht : Tree B) (hf : Endless f) (hp : 1 ≤ p)
    (h0 : 1 ≤ t₀) {t : Int} (h : t ≤ t₀) :
    ((system V B Tx depth).shown (oneMissed f u g p (t₀ + i + 2), order Tx p t₀)).Owed
      (reads (depth := depth) (oneMissed f u g p (t₀ + i + 2), order Tx p t₀)) t
      ((system V B Tx depth).delays (oneMissed f u g p (t₀ + i + 2), order Tx p t₀)
        (pace.latency i + 1)) ((t₀ + i + 2 : Nat) : Int) := by
  obtain ⟨x⟩ := ‹Nonempty Tx›
  refine ⟨x, t₀, u, h, ⟨t₀, u, le_rfl, trivial, le_refl t₀⟩, fun v s _ hs _ =>
    missed_unread ht hf hp h0 (Int.ofNat_le.1 hs) x, ?_, le_rfl, trivial⟩
  change (t₀ : Int) + ((i + 1 + 1 : Nat) : Int) * 1 ≤ _
  omega

variable [Nonempty Tx] (ht : Tree B) (hf : Endless f) (hd : 1 ≤ depth) (hi : 2 * depth < i)
include ht hf hd hi

private theorem missed_goes (u : V) (hp : i < p) (h : i + 3 < p ∨ 4 ≤ depth ∧ 2 * depth + 3 ≤ i) :
    GoesOn.Shows (system V B Tx depth) (fun r => Sleepy depth r.1 r.2) (Lucky depth) pace reads i
      (oneMissed f u 0 p (1 + i + 2), order Tx p 1) ((1 + i + 2 : Nat) : Int) where
  clean := ⟨⟨missed_follows ht hf (by omega), missed_includes ht hf (by omega) le_rfl⟩, not_false⟩
  isSleepy := ⟨missed_delivers fun _ _ h _ => by omega, missed_few (f := f) (u := u) hd (by omega)⟩
  isLucky := missed_lucky (f := f) (u := u) (g := 0) (stop := 1 + i + 2) hi fun s _ hs _ _ => by
    change (s + i : Int) ≤ ((1 + i + 2 : Nat) : Int) at hs
    omega
  owed := missed_owed (V := V) ht hf (by omega) le_rfl (by omega)

private theorem missed_recovers (hw : w ≠ u) (h2 : 2 ≤ p) (ht₀ : t₀ = g +
    ((g + 1) * (i + 1) + 1)) (h : t₀ + i + 2 < p ∨ 4 ≤ depth ∧ 2 * depth + 3 ≤ i) :
    LiveAgain.Shows (system V B Tx depth) (fun r => Healthy depth r.1 r.2) (Lucky depth) pace
      reads i g (oneMissed f u g p (t₀ + i + 2), order Tx p t₀) ((t₀ + i + 2 : Nat) : Int) := by
  have healed : pace.healed (system V B Tx depth)
      (oneMissed f u g p (t₀ + i + 2), order Tx p t₀) i g = (t₀ : Int) :=
    (healed_eq _).trans (by rw [ht₀]; rfl)
  refine ⟨⟨⟨missed_follows ht hf (by omega), missed_includes ht hf (by omega) (by omega)⟩,
    not_false⟩, ⟨missed_delivers fun s t _ h => by omega, ?_⟩, fun g' h0 hg => ?_,
    missed_lucky (f := f) (u := u) (g := g) (stop := t₀ + i + 2) hi fun s hs₁ hs₂ _ _ => ?_, ?_,
    ?_⟩
  · refine missed_few (f := f) (u := u) hd ?_
    omega
  · replace hg : max g' 0 + ((0 : Nat) : Int) * 1 + 1 < g := hg
    exact missed_disturbed hf hw h2 h0 (by omega) (by omega)
  · replace hs₁ : max (g : Int) 0 + ((0 : Nat) : Int) * 1 + 1 ≤ s := hs₁
    change (s + i : Int) ≤ ((t₀ + i + 2 : Nat) : Int) at hs₂
    omega
  · rw [healed]
    exact missed_owed ht hf (by omega) (by omega) le_rfl
  · rw [healed]
    refine ⟨w, u, (t₀ + 1 : Nat), (t₀ + 2 : Nat), hw, by omega, by omega, ?_, trivial, trivial,
      trivial⟩
    change ((t₀ + 2 : Nat) : Int) ≤ ((t₀ + i + 2 : Nat) : Int)
    omega

/-- **A sleepy run occurs** at every pace above `2 * depth`. -/
theorem occurs [Nonempty V] : GoesOn.Occurs (system V B Tx depth)
    (fun r => Sleepy depth r.1 r.2) (Lucky depth) pace .available i :=
  ⟨_, _, _, rfl, missed_goes (p := i + 4) ht hf hd hi (Classical.arbitrary V) (by omega)
    (.inl (by omega))⟩

/-- **It occurs also in a run in which the others have a slot**, at every pace that leaves room for
it. -/
theorem occurs_past [Nonempty V] (hd' : 4 ≤ depth) (hi' : 2 * depth + 3 ≤ i) :
    GoesOn.OccursPast (system V B Tx depth) (fun r => Sleepy depth r.1 r.2) (Lucky depth) pace
      Missed .available i :=
  ⟨_, _, _, rfl, missed_goes (p := i + 1) ht hf hd hi (Classical.arbitrary V) (by omega)
    (.inr ⟨hd', hi'⟩), (i + 1 : Nat), Int.natCast_nonneg _,
    Int.ofNat_lt.2 (by omega : i + 1 < 1 + i + 2), i + 1, rfl, rfl⟩

/-- **A run that recovers occurs** at every such pace and from every time, if there are two
nodes. -/
theorem occurs_again [Nontrivial V] (g : Int) (hg : 0 ≤ g) :
    LiveAgain.Occurs (system V B Tx depth) (fun r => Healthy depth r.1 r.2) (Lucky depth) pace
      .available i g := by
  obtain ⟨g, rfl⟩ := Int.eq_ofNat_of_zero_le hg
  obtain ⟨w, u, hw⟩ := exists_pair_ne V
  exact ⟨_, _, _, rfl, missed_recovers (p := g + ((g + 1) * (i + 1) + 1) + i + 3) ht hf hd hi hw
    (by omega) rfl (.inl (by omega))⟩

theorem occurs_again_past [Nontrivial V] (g : Int) (hg : 0 ≤ g) (hd' : 4 ≤ depth)
    (hi' : 2 * depth + 3 ≤ i) : LiveAgain.OccursPast (system V B Tx depth)
      (fun r => Healthy depth r.1 r.2) (Lucky depth) pace Missed .available i g := by
  obtain ⟨g, rfl⟩ := Int.eq_ofNat_of_zero_le hg
  obtain ⟨w, u, hw⟩ := exists_pair_ne V
  refine ⟨_, _, _, rfl, missed_recovers (p := g + 2) ht hf hd hi hw (by omega) rfl
    (.inr ⟨hd', hi'⟩), (g + 2 : Nat), ?_, ?_, g + 2, rfl, rfl⟩
  · change max (g : Int) 0 + ((0 : Nat) : Int) * 1 + 1 ≤ ((g + 2 : Nat) : Int)
    omega
  · exact Int.ofNat_lt.2 (by omega : g + 2 < g + ((g + 1) * (i + 1) + 1) + i + 2)

omit hi in
/-- **An outage occurs**, after a read that has a transaction in it. In this run no message is lost
in the outage. `Cut.cut_outage` is a run in which some are. -/
theorem occurs_outage [Nonempty V] : Lasts.Occurs (system V B Tx depth)
    (fun r => Outage depth r.1 r.2) 0 .available := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨x⟩ := ‹Nonempty Tx›
  refine ⟨_, (oneMissed f u 0 (depth + 6) (depth + 5), order Tx (depth + 6) 1), (depth + 2 : Nat),
    (depth + 3 : Nat), (depth + 4 : Nat), rfl,
    ⟨⟨missed_follows ht hf (by omega), missed_includes ht hf (by omega) le_rfl⟩, not_false⟩,
    ⟨by omega, by omega, by omega, missed_delivers fun _ _ h _ => by omega,
      fun a b h₁ h₂ h₃ _ => ?_⟩, by omega, ⟨u, x, trivial, ⟨f 1, ⟨?_, ?_⟩, ?_⟩, u, 0,
      Nat.zero_le _, ?_, trivial,
      missed_unread ht hf (by omega) le_rfl (Nat.zero_le _) x⟩, (depth + 5 : Nat), u, ?_, le_rfl,
      trivial⟩
  · change b ≤ depth + 5 at h₃
    have h₄ := missed_theirs (f := f) (u := u) (g := 0) (p := depth + 6) (stop := depth + 5) a b
    have h₅ : 0 < lone (oneMissed f u 0 (depth + 6) (depth + 5)).toDrawn a (min b (depth + 2)) :=
      (Set.ncard_pos finite_slots).mpr ⟨max a 1, by omega, by omega,
        missed_maker (by omega) (by omega), show max a 1 ≠ depth + 6 by omega⟩
    change 2 * theirs (oneMissed f u 0 (depth + 6) (depth + 5)).toDrawn a b <
      lone (oneMissed f u 0 (depth + 6) (depth + 5)).toDrawn a (min b (depth + 2)) + _
    omega
  · refine hf.strictMono.monotone ?_
    change 1 ≤ heardOf u 0 (depth + 6) u (depth + 2)
    rw [heardOf_of (.inl rfl), upTo, ite_eq_left (by omega)]
    omega
  · change {a | a < f 1}.ncard + depth ≤ {a | a < f (heardOf u 0 (depth + 6) u (depth + 2))}.ncard
    rw [hf.ncard ht, hf.ncard ht, heardOf_of (.inl rfl), upTo, ite_eq_left (by omega)]
    omega
  · change 1 ≤ slotAt (depth + 6) {a | a < f 1}.ncard
    rw [hf.ncard ht, slotAt, ite_eq_left (by omega)]
  · exact Int.natCast_pos.2 (by omega)
  · change ((depth + 4 : Nat) : Int) + ((0 : Nat) : Int) * 1 ≤ ((depth + 5 : Nat) : Int)
    omega

end OneMissed

/-- **The claim holds** for all blocks that form a tree with an infinite chain from genesis on, any
two or more nodes and every kind of transaction. -/
theorem claim {depth : Nat} [Nontrivial V] [Nonempty Tx] (ht : Tree B) {f : Nat → B}
    (hf : Endless f) : Claim V B Tx depth := fun hd =>
  ⟨rfl, cutShort, goesOn _, safeAgain hd, liveAgain hd, lasts _, noneInvented,
    fun _ hi => occurs ht hf hd hi, fun _ g hi hg => occurs_again ht hf hd hi g hg,
    fun _ hd' hi => occurs_past ht hf hd (by omega) hd' hi,
    fun _ g hd' hi hg => occurs_again_past ht hf hd (by omega) g hg hd' hi,
    occurs_outage ht hf hd⟩

/-- **In a lucky stretch at one of the two smallest paces the others have no slot.** -/
theorem no_others {d : Drawn V} {depth i s : Nat} (hi : i ≤ 2 * depth + 2)
    (hl : 2 * theirs d s (s + i) + 2 * depth < lone d s (s + i)) {t : Nat} (h₁ : s ≤ t)
    (h₂ : t ≤ s + i) : t ∉ d.others := by
  intro h
  have h₃ : 0 < theirs d s (s + i) := (Set.ncard_pos finite_slots).mpr ⟨t, h₁, h₂, h⟩
  have h₄ := Set.ncard_le_ncard (s := {x | s ≤ x ∧ x ≤ s + i ∧ (d.makers x).ncard = 1 ∧
      x ∉ d.others}) (t := ((Finset.Icc s (s + i)).erase t : Set Nat))
    (fun x ⟨h₂, h₃, _, h₄⟩ => Finset.mem_coe.mpr (Finset.mem_erase.mpr
      ⟨fun e => h₄ (e ▸ h), Finset.mem_Icc.mpr ⟨h₂, h₃⟩⟩)) (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨h₁, h₂⟩),
    Nat.card_Icc] at h₄
  unfold lone at hl
  omega

/-! ## A block of the others competes

Alice and Bob are honest. The others have a right to slot 2 only.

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
variable {e : Nat}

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
@[expose] def contest (e : Nat) : Run Bool Fork where
  makers s := {v | 1 ≤ s ∧ s ≠ 2 ∧ (v = true ↔ s = 1)}
  others := {2}
  height b := b.1.1 + b.1.2
  awake s := {v | v = true ∨ s ≠ 2}
  made s := {p | p.2.slot = s ∧ 1 ≤ s ∧ s ≠ 2 ∧ (p.1 = true ↔ s = 1)}
  slot := slot
  known v s := {b | b.1.1 + b.1.2 = 0 ∨ b.slot < s ∧ (b.1.1 = 1 → s = 3 → v = false)}
  tip := tip
  stop := e

/-- A user gives the transaction to Alice only, by the start of slot 1. Alice's block and Bob's
first one hold it. -/
@[expose] def order : Intake Bool Fork Unit where
  txs b := {_x | b.1.2 = 1 ∨ b.1.1 = 2}
  asked v s := {_x | v = true ∧ s = 1}
  has v s := {_x | v = true ∧ s = 1 ∨ 2 ≤ s}

theorem tip_eq (v : Bool) (s : Nat) :
    s ≤ 1 ∧ (tip v s).1.1 = 0 ∧ (tip v s).1.2 = 0 ∨
    (s = 2 ∨ s = 3 ∧ v = true) ∧ (tip v s).1.1 = 0 ∧ (tip v s).1.2 = 1 ∨
    (3 < s ∨ s = 3 ∧ v = false) ∧ (tip v s).1.1 = s - 2 ∧ (tip v s).1.2 = 0 := by
  cases v <;> unfold tip <;> split_ifs <;> simp_all [main, alice] <;> omega

theorem mem_known {v : Bool} {s : Nat} {b : Fork} : b ∈ (contest e).known v s ↔
    b.1.1 + b.1.2 = 0 ∨ b.slot < s ∧ (b.1.1 = 1 → s = 3 → v = false) := Iff.rfl

theorem mem_made {v : Bool} {s : Nat} {b : Fork} : (v, b) ∈ (contest e).made s ↔
    b.slot = s ∧ 1 ≤ s ∧ s ≠ 2 ∧ (v = true ↔ s = 1) := Iff.rfl

theorem follows : Follows (contest e) where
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
    by_cases h2 : b.slot = 2
    · exact .inr h2
    · exact .inl ⟨decide (b.slot = 1), rfl, hs, h2, decide_eq_true_iff⟩

theorem includes : Includes (contest e) order := by
  refine ⟨fun s v _ => ⟨fun x h => Or.inl h, fun x h => ⟨1, ?_, true, .inl rfl, rfl, rfl⟩⟩,
    fun s v b h x _ => ?_, ?_, fun s v b h x hx => ?_⟩
  · have h : v = true ∧ s = 1 ∨ 2 ≤ s := h
    omega
  rotate_left
  · exact Set.eq_empty_iff_forall_notMem.mpr fun x h => h.elim (nomatch ·) (nomatch ·)
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := mem_made.mp h
    by_cases h1 : s = 1
    · exact .inl ⟨h₃.2 h1, h1⟩
    · exact .inr (show 2 ≤ s by omega)
  obtain ⟨h₀, h₁, h₂, h₃⟩ := mem_made.mp h
  have := slot_eq b; have := b.2
  by_cases h1 : s = 1
  · exact ⟨b, le_rfl, .inl (by omega)⟩
  · exact ⟨main 2, le_iff.mpr (by simp only [main]; omega), .inr rfl⟩

/-- How many lone slots and slots of the others a stretch has. -/
theorem count (a b : Nat) :
    (a ≤ 2 ∧ 2 ≤ b ∧ LongestChain.theirs (contest e).toDrawn a b = 1 ∨
      ¬ (a ≤ 2 ∧ 2 ≤ b) ∧ LongestChain.theirs (contest e).toDrawn a b = 0) ∧
    lone (contest e).toDrawn a b = {s | a ≤ s ∧ s ≤ b ∧ ((contest e).makers s).Nonempty}.ncard ∧
    b + 1 ≤ lone (contest e).toDrawn a b + LongestChain.theirs (contest e).toDrawn a b +
      max a 1 := by
  have hr : LongestChain.theirs (contest e).toDrawn a b = if a ≤ 2 ∧ 2 ≤ b then 1 else 0 := by
    split_ifs with h
    · refine (congrArg Set.ncard (?_ : _ = ({2} : Set Nat))).trans (Set.ncard_singleton 2)
      exact Set.ext fun s => ⟨fun h => h.2.2, by rintro rfl; exact ⟨h.1, h.2, rfl⟩⟩
    · refine (congrArg Set.ncard (?_ : _ = (∅ : Set Nat))).trans (Set.ncard_empty _)
      exact Set.eq_empty_iff_forall_notMem.mpr fun s ⟨h₁, h₂, (h₃ : s = 2)⟩ => h (h₃ ▸ ⟨h₁, h₂⟩)
  have hm (s : Nat) (h₁ : 1 ≤ s) (h₂ : s ≠ 2) : ((contest e).makers s).ncard = 1 := by
    rw [show (contest e).makers s = {decide (s = 1)} by
      ext v; cases v <;> simp [contest, h₁, h₂], Set.ncard_singleton]
  have ho (s : Nat) (h₂ : s ≠ 2) : s ∉ (contest e).others := h₂
  have hl : {s | a ≤ s ∧ s ≤ b ∧ ((contest e).makers s).ncard = 1 ∧ s ∉ (contest e).others} =
      {s | a ≤ s ∧ s ≤ b ∧ ((contest e).makers s).Nonempty} := by
    ext s
    refine ⟨fun h => ⟨h.1, h.2.1,
        Set.nonempty_of_ncard_ne_zero (by rw [h.2.2.1]; exact one_ne_zero)⟩,
      fun ⟨h₁, h₂, v, h₃⟩ => ⟨h₁, h₂, hm s h₃.1 h₃.2.1, ho s h₃.2.1⟩⟩
  have hc : ((Finset.Icc (max a 1) b).erase 2 : Set Nat) ⊆
      {s | a ≤ s ∧ s ≤ b ∧ ((contest e).makers s).ncard = 1 ∧ s ∉ (contest e).others} := by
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

theorem sleepy {depth : Nat} (hd : 4 ≤ depth) : Sleepy depth (contest e) order := by
  refine ⟨fun s t hst _ _ v hv u hu => ⟨fun b hb => ?_, fun b hb => ?_, fun x hx => ?_⟩,
    fun a b _ _ h => ?_⟩
  · have := mem_known.mp hb; have := slot_eq b
    change v = true ∨ s ≠ 2 at hv
    exact mem_known.mpr (by omega)
  · have := mem_made.mp hb; have := slot_eq b
    exact mem_known.mpr (by omega)
  · obtain ⟨-, rfl⟩ : v = true ∧ s = 1 := hx
    exact .inr hst
  · obtain ⟨h₁, h₂, -⟩ := count (e := e) a b
    have := h.le
    omega

/-- **The situation occurs in this run**, at every pace that leaves room for the others' right. -/
theorem contest_occurs {depth i : Nat} (hd : 4 ≤ depth) (hi : 2 * depth + 4 ≤ i) :
    GoesOn.Shows (system Bool Fork Unit depth) (fun r => Sleepy depth r.1 r.2) (Lucky depth) pace
      reads i (contest (i + 3), order) ((i + 3 : Nat) : Int) := by
  refine ⟨⟨⟨follows, includes⟩, not_false⟩, sleepy hd, fun a _ _ => ?_,
    (), 1, true, by omega, ⟨1, true, le_rfl, .inl rfl, rfl, rfl⟩, ?_, ?_, le_rfl, .inl rfl⟩
  · have := count (e := i + 3) a (a + i)
    change 2 * LongestChain.theirs (contest (i + 3)).toDrawn a (a + i) + 2 * depth <
      lone (contest (i + 3)).toDrawn a (a + i)
    omega
  · rintro v s - hs - ⟨b, ⟨hb, -⟩, hx⟩
    have hx : b.1.2 = 1 ∨ b.1.1 = 2 := hx
    have hs : s ≤ 1 := Int.ofNat_le.1 hs
    have := le_iff.mp (show b ≤ tip v s from hb)
    have := tip_eq v s
    omega
  · change (1 : Int) + ((i + 1 + 1 : Nat) : Int) * 1 ≤ _
    omega

/-- **The block of the others wins.** No honest node made it. In slot 3 Alice follows her own block
and Bob that of the others, which is as high. From slot 4 on every tip is on the others' block, and
Alice's is on none. -/
theorem contest_competes :
    (∀ s v, (v, main 1) ∉ (contest e).made s) ∧ (true, alice) ∈ (contest e).made 1 ∧
      (contest e).tip true 3 = alice ∧ (contest e).tip false 3 = main 1 ∧
      (contest e).height alice = (contest e).height (main 1) ∧
      ∀ s ≥ 4, ∀ v, main 1 ≤ (contest e).tip v s ∧ ¬ alice ≤ (contest e).tip v s := by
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
theorem not_in_genesis : () ∉ order.txs ⊥ ∧ () ∉ order.txs (main 1) :=
  ⟨fun h => h.elim (nomatch ·) (nomatch ·), fun h => h.elim (nomatch ·) (nomatch ·)⟩

end Fork

end Consensus.Layers.LongestChain

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.LongestChain.goesOn' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.LongestChain.goesOn

/-- info: 'Consensus.Layers.LongestChain.claim' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.LongestChain.claim
end
