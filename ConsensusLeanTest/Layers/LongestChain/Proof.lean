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
`liveAgain` at every depth of at least 1. `Runs` shows that the situations occur, and has the whole
claim.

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
@[expose] def Heard (calm : Nat → Prop) (r : Run V B) (e : Nat) : Prop :=
  ∀ s t, s < t → t ≤ e → calm s ∨ calm t → ∀ v ∈ r.awake s, ∀ u ∈ r.awake t,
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
theorem Delivers.heard {calm : Nat → Prop} {I : Intake V B Tx} {e : Nat}
    (hs : Delivers calm r I e) : Heard calm r e := fun s t hst ht hc v hv u hu =>
  ⟨(hs s t hst ht hc v hv u hu).1, (hs s t hst ht hc v hv u hu).2.1⟩

variable {calm : Nat → Prop} {e : Nat}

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

theorem tip_mono (h : Follows r) (hd : Heard calm r e) {s t : Nat} (hst : s < t) (ht : t ≤ e)
    (hc : calm s ∨ calm t) {v u : V}
    (hv : v ∈ r.awake s) (hu : u ∈ r.awake t) : r.height (r.tip v s) ≤ r.height (r.tip u t) :=
  (h.longest t u hu).2 _ ((hd s t hst ht hc v hv u hu).1 (h.longest s v hv).1)

theorem honest_le_tip (h : Follows r) (hd : Heard calm r e) {b : B} (hb : Honest r b) {t : Nat}
    (hst : r.slot b < t) (ht : t ≤ e) (hc : calm (r.slot b) ∨ calm t) {u : V}
    (hu : u ∈ r.awake t) : r.height b ≤ r.height (r.tip u t) := by
  obtain ⟨v, hv⟩ := hb
  exact (h.longest t u hu).2 _
    ((hd _ t hst ht hc v (h.makes _ v (h.builds _ v b hv).1).1 u hu).2 b hv)

/-- Honest blocks of later slots are higher. -/
theorem honest_lt (h : Follows r) (hd : Heard calm r e) {a b : B} (ha : Honest r a)
    (hb : Honest r b) (hs : r.slot a < r.slot b) (ht : r.slot b ≤ e)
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
theorem base (h : Follows r) (hd : Heard calm r e) {a : B} (ha : a = ⊥ ∨ Honest r a) :
    ∃ c, (a = ⊥ ∧ c = 0 ∨ a ≠ ⊥ ∧ c = r.slot a + 1) ∧ (∀ x, a < x → c ≤ r.slot x) ∧
      ∀ x, Honest r x → calm (r.slot x) → c ≤ r.slot x → r.slot x ≤ e →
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
theorem lone_le_heights (h : Follows r) (hd : Heard calm r e) {a b m n : Nat} (hb : b ≤ e)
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
theorem lone_le_two (h : Follows r) (hd : Heard calm r e) {a b : Nat} (hb : b ≤ e) {T : Bool → B}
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
theorem no_fork (h : Follows r) {depth m t : Nat} (hd : Heard calm r e)
    (hs : Few calm depth r.toDrawn m e) (hmt : m ≤ t) (ht : t ≤ e)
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
theorem stays_confirmed (h : Follows r) {depth s : Nat} (hd : Heard calm r e)
    (hs : Few calm depth r.toDrawn s e) {v : V}
    (hv : v ∈ r.awake s) {b : B} (hb : b ≤ r.tip v s)
    (hdeep : r.height b + depth ≤ r.height (r.tip v s)) {t : Nat} (hst : s ≤ t)
    (ht : t ≤ e) {u : V} (hu : u ∈ r.awake t) : b ≤ r.tip u t := by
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
theorem exists_deep (h : Follows r) {depth i a t : Nat} (hd : Heard calm r e)
    (ht : t ≤ e)
    (hs : Few calm depth r.toDrawn t e) (hc : ∀ s ≥ a, calm s)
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
variable {depth i e : Nat} {r : (system V B Tx depth).Run} {t₀ t : Int}

/-- What a node reads. -/
abbrev reads (r : (system V B Tx depth).Run) (v : V) (s : Nat) : Set B :=
  {b | b ≤ r.1.tip v s ∧ r.1.height b + depth ≤ r.1.height (r.1.tip v s)}

/-- What is confirmed in slot `s` is confirmed in every later slot. -/
theorem lasting (h : Follows r.1) (hd : Heard calm r.1 e) {s t : Nat}
    (hs : Few calm depth r.1.toDrawn s e) (hst : s < t) (ht : t ≤ e)
    (hc : calm s ∨ calm t) {v u : V} (hv : v ∈ r.1.awake s) (hu : u ∈ r.1.awake t) :
    reads r v s ⊆ reads r u t := fun _ hb =>
  ⟨h.stays_confirmed hd hs hv hb.1 hb.2 hst.le ht hu,
    hb.2.trans (h.tip_mono hd hst ht hc hv hu)⟩

/-- **Safety from `t₀` until `t`**, if the network works and the others are few in between. -/
theorem safe (h : Follows r.1) (hd : Heard calm r.1 t.toNat)
    (hs : ∀ m : Nat, t₀ ≤ m → calm m ∧ Few calm depth r.1.toDrawn m t.toNat) :
    ((system V B Tx depth).shown r).Safe (reads r) t₀ t := by
  have key {i j : Nat} (hi : t₀ ≤ i) (hij : i < j) (hj : j ≤ t.toNat) {u v : V}
      (hu : u ∈ r.1.awake i) (hv : v ∈ r.1.awake j) : reads r u i ⊆ reads r v j :=
    lasting h hd (hs i hi).2 hij hj (.inl (hs i hi).1) hu hv
  have early {i : Nat} (hi : ((system V B Tx depth).shown r).Within t₀ t i) :
      t₀ ≤ (i : Int) ∧ i ≤ t.toNat := ⟨hi.2.1, by have : (i : Int) ≤ t := hi.2.2; omega⟩
  refine ⟨fun u v i j hi hj hu hv => ?_, fun v i j hi hij hj hu hv => ?_,
    fun v i _ _ a ha b hb => h.tree a b _ ha.1 hb.1⟩ <;>
    obtain ⟨hi, hi'⟩ := early hi <;> obtain ⟨hj, hj'⟩ := early hj
  · rcases lt_trichotomy i j with hl | rfl | hl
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
    · exact key hi hl hj' hu hv

/-- **Progress from `t₀` until `t`**, if also every stretch from then on is lucky until the item is
due. -/
theorem live (h : Follows r.1) (hi : Includes r.1 r.2) (hd : Delivers calm r.1 r.2 t.toNat)
    (h0 : 0 ≤ t₀) (hs : ∀ m : Nat, t₀ ≤ m → calm m ∧ Few calm depth r.1.toDrawn m t.toNat)
    {a : Int} (ha : a ≤ t₀) : ((system V B Tx depth).shown r).Live (reads r) t₀ t
      ((system V B Tx depth).delays r (pace.latency i + 1))
      fun t' => Lucky depth r.1.toDrawn i a t' := by
  intro x b t' hx ht hstop hl v hv
  replace hstop : t'.toNat ≤ t.toNat := Int.toNat_le_toNat hstop
  obtain ⟨s, u, hst, hu, hx⟩ := hx
  have hdelay : (system V B Tx depth).delays r (pace.latency i + 1) =
      ((i + 1 + 1 : Nat) : Int) := mul_one _
  rw [hdelay] at ht
  -- from the next slot on every maker has the transaction
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (h0.trans (le_max_right b t₀))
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
theorem Sleepy.few {r : Run V B} {I : Intake V B Tx} {t : Int} (hs : Sleepy depth r I t)
    (m : Nat) : Few (fun _ => True) depth r.toDrawn m t.toNat := fun a b _ _ hb hab =>
  (hs.2 a b (Nat.zero_le _) hb hab).trans_le
    (Set.ncard_le_ncard (fun _ h => ⟨h.1, h.2.1, trivial, h.2.2⟩) finite_slots)

/-- **It goes on with whoever is awake**, for all types and every depth. -/
theorem goesOn (depth : Nat) : (system V B Tx depth).Always .available
    (GoesOn (fun r => Sleepy depth r.1 r.2) (Lucky depth) pace) := by
  rintro f hf r hr
  obtain rfl := Option.some.inj hf
  exact fun t ⟨hs, _⟩ => ⟨safe hr.1 hs.1.heard fun m _ => ⟨trivial, hs.few m⟩,
    fun i => live hr.1 hr.2 hs.1 le_rfl (fun m _ => ⟨trivial, hs.few m⟩) le_rfl⟩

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
theorem Healthy.few {r : Run V B} {I : Intake V B Tx} {g t : Int} (hs : Healthy depth r I g t)
    (h1 : 1 ≤ depth) (hl : ∀ s : Nat, g.toNat + 1 ≤ s →
      s + i ≤ g.toNat + (g.toNat + 1) * (i + 1) →
        2 * theirs r.toDrawn s (s + i) + 2 * depth < lone r.toDrawn s (s + i)) {m : Nat}
    (hm : g.toNat + (g.toNat + 1) * (i + 1) < m) :
    Few (fun s => g < s) depth r.toDrawn m t.toNat := by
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
  change max g 0 + ((((((max g 0 + 1 - 1) / 1).toNat + 1) * (i + 1) + 1 : Nat)) : Int) * 1 = _
  rw [show ((max g 0 + 1 - 1) / 1).toNat = g.toNat by omega]
  rw [mul_one, Nat.cast_add g.toNat]
  omega

theorem started_eq (g : Int) : pace.started (system V B Tx depth) r g = max g 0 + 1 := by
  change max g 0 + ((0 : Nat) : Int) * 1 + 1 = _
  omega

/-- What `Healthy` gives once the run has recovered. -/
theorem recovered {g : Int} (h1 : 1 ≤ depth) (hs : Healthy depth r.1 r.2 g t)
    (hl : Lucky depth r.1.toDrawn i (pace.started (system V B Tx depth) r g)
      (pace.healed (system V B Tx depth) r i g)) (m : Nat)
    (hm : pace.healed (system V B Tx depth) r i g ≤ m) :
    g < m ∧ Few (fun s => g < s) depth r.1.toDrawn m t.toNat := by
  rw [healed_eq] at hm hl
  rw [started_eq] at hl
  refine ⟨by omega, hs.few (i := i) h1 (fun s h₁ h₂ => hl s (by omega) (by omega)) (by omega)⟩

/-- **It is safe again**, for all types and every depth of at least 1. -/
theorem safeAgain (h1 : 1 ≤ depth) : (system V B Tx depth).Always
    .available (SafeAgain (fun r => Healthy depth r.1 r.2) (Lucky depth) pace) := by
  rintro f hf r hr
  obtain rfl := Option.some.inj hf
  exact fun i g t ⟨hs, _⟩ hl => safe hr.1 hs.1.heard (recovered h1 hs hl)

/-- **It is live again**, for all types and every depth of at least 1. -/
theorem liveAgain (h1 : 1 ≤ depth) : (system V B Tx depth).Always
    .available (LiveAgain (fun r => Healthy depth r.1 r.2) (Lucky depth) pace) := by
  rintro f hf r hr
  obtain rfl := Option.some.inj hf
  refine fun i g e ⟨hs, _⟩ x t t' hx ht hend hl => ?_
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
theorem lasts (depth : Nat) : (system V B Tx depth).Always .available
    (Lasts .available (fun r => Outage depth r.1 r.2) 0) := by
  rintro f hf r hr
  obtain rfl := Option.some.inj hf
  rintro T b₀ b₁ e ⟨⟨h0, h₁, h₂, hd, hs⟩, -⟩ v hv t ht hend u hu
  rw [show (system V B Tx depth).delays r 0 = 0 from Int.zero_mul _] at ht
  refine lasting (calm := fun s => s < b₀ ∨ b₁ < s) hr.1 hd.heard (fun a b ha hb he hab => ?_)
    (show T.toNat < t.toNat by omega) (Int.toNat_le_toNat hend) (.inl (.inl (by omega))) hv hu
  refine (hs a b (by omega) (by omega) (by omega) hab).trans_le ?_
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
    fun r f => ((system V B Tx depth).shown r).NoneInvented (Planted depth r.1 r.2) f := by
  rintro f hf r hr
  obtain rfl := Option.some.inj hf
  rintro v s - - x ⟨b, ⟨hb, hdeep⟩, hx⟩
  by_cases h : ∃ t ≤ s, ∃ u, (u, b) ∈ r.1.made t
  · obtain ⟨t, ht, u, hu⟩ := h
    have hw := (hr.1.makes t u (hr.1.builds t u b hu).1).1
    obtain ⟨s', hs', w, hw, hx⟩ := (hr.2.given t u hw).2 x (hr.2.only.2 t u b hu hx)
    exact .inl ⟨s', w, Int.ofNat_le.2 (hs'.trans ht), hw, hx⟩
  · push Not at h
    exact .inr ⟨b, hb, hdeep, hx, h⟩

theorem sound (r : (system V B Tx depth).Run) : ((system V B Tx depth).shown r).Sound :=
  ⟨fun _ _ h => h, fun _ _ h0 _ => ⟨trivial, (Int.toNat_of_nonneg h0).le,
    fun _ _ h => (Int.le_toNat h0).2 h⟩⟩

omit [PartialOrder B] [OrderBot B] in
theorem Delivers.mono {calm calm' : Nat → Prop} {r : Run V B} {I : Intake V B Tx} {e e' : Nat}
    (h : Delivers calm r I e) (hc : ∀ s, calm' s → calm s) (he : e' ≤ e) : Delivers calm' r I e' :=
  fun s t hst ht hs => h s t hst (ht.trans he) (hs.imp (hc s) (hc t))

theorem sleepy_earlier : (system V B Tx depth).EndsEarlier fun r => Sleepy depth r.1 r.2 :=
  fun _ _ _ _ h ht => ⟨h.1.mono (fun _ h => h) (Int.toNat_le_toNat ht),
    fun a b ha hb => h.2 a b ha (hb.trans (Int.toNat_le_toNat ht))⟩

theorem healthy_later : (system V B Tx depth).StartsLater fun r => Healthy depth r.1 r.2 :=
  fun _ _ _ _ _ h hg => ⟨h.1.mono (fun _ h => hg.trans_lt h) le_rfl,
    fun a b ha hb => h.2 a b ((Nat.succ_le_succ (Int.toNat_le_toNat hg)).trans ha) hb⟩

theorem healthy_earlier (g : Int) :
    (system V B Tx depth).EndsEarlier fun r => Healthy depth r.1 r.2 g :=
  fun _ _ _ _ h ht => ⟨h.1.mono (fun _ h => h) (Int.toNat_le_toNat ht),
    fun a b ha hb => h.2 a b ha (hb.trans (Int.toNat_le_toNat ht))⟩

theorem outage_earlier (T b₀ b₁ : Int) :
    (system V B Tx depth).EndsEarlier fun r => Outage depth r.1 r.2 T b₀ b₁ :=
  fun _ _ _ _ ⟨h0, h1, h2, h3, h4⟩ ht => ⟨h0, h1, h2,
    h3.mono (fun _ h => h) (Int.toNat_le_toNat ht), fun a b ha hb he => h4 a b ha hb (he.trans ht)⟩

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
  rintro ⟨f, r, t, t', -, ⟨⟨hr, -⟩, -, hl, h0, x, v, -, -, -, ht, -⟩⟩
  have h₁ := Follows.lone_le hr i
  change t + ((i + 1 + 1 : Nat) : Int) * 1 ≤ t' at ht
  have h₂ : 2 * theirs r.1.toDrawn 0 (0 + i) + 2 * depth < lone r.1.toDrawn 0 (0 + i) :=
    hl 0 le_rfl (show ((0 : Nat) + i : Int) ≤ t' by omega)
  rw [Nat.zero_add] at h₂
  omega

end Consensus.Layers.LongestChain

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.LongestChain.goesOn' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.LongestChain.goesOn
end
