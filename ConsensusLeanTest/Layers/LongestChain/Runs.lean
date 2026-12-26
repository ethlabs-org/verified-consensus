module
public import ConsensusLeanTest.Layers.LongestChain.Proof
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

public section

/-! # The situations of the longest chain occur

`oneMissed` is a run in which the network does not work until slot `g`, and in which the others have
a right to one slot. It shows all situations (`occurs`, `occurs_past`, `occurs_again`,
`occurs_again_past`, `occurs_outage`), for two or more nodes, a transaction, and blocks that form a
tree with an infinite chain. With the guarantees of `Proof` this gives the whole claim (`claim`).
`contest_occurs` is a run in which a block of the others displaces an honest one. -/

namespace Consensus.Layers.LongestChain

variable {V B Tx : Type} [PartialOrder B] [OrderBot B]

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
  ⟨rfl, cutShort, fun r _ => sound r, goesOn _, safeAgain hd, liveAgain hd, lasts _, noneInvented,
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

/-- info: 'Consensus.Layers.LongestChain.claim' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.LongestChain.claim
end
