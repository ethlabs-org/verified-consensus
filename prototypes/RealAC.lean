import ConsensusLean.Instances.Goldilocks.Spec.AC.Instance
import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
/-!
# Prototype 2, against the real definitions

The repository's own stock and ePBS definitions, unchanged, satisfy the kernel's interface.
-/
open Relation Consensus
open scoped Classical

namespace Proto.Stock
open Consensus.Goldilocks Consensus.Goldilocks.AC Proto.Kernel
variable {FGP : Type} {sp : ACParams} {Φ : Frm sp.n FGP}

/-- What the kernel needs of a frame. The FG store gives it (`FrameOK`). -/
structure Good (Φ : Frm sp.n FGP) : Prop where
  fin : Φ.tree.Finite
  inj : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, B.root = C.root → B = C
  slot : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, C.parent = some B.root → B.slot < C.slot
  F_mem : Φ.F ∈ Φ.tree
  F_le : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B

def tree (g : Good Φ) : Kernel.Tree (Blk sp.n FGP) where
  edge := ParentIn Φ.tree
  uniq := fun ⟨ha, _, h1⟩ ⟨hb, _, h2⟩ => g.inj _ ha _ hb (Option.some.inj (h1.symm.trans h2))
  rank := fun B => B.slot
  rank_lt := fun ⟨ha, hb, h⟩ => g.slot _ ha _ hb h

noncomputable def tally (g : Good Φ) (W : View sp.n) (hW : W.support ⊆ W.votes) (s : Int) :
    Tally (Fin sp.n) (tree g) where
  voters := (voters W.votes).toFinset
  equiv := (equivocators W.votes).toFinset
  supp B := (supporters Φ W s B).toFinset
  supp_voters B := by
    intro i hi
    simp only [Set.mem_toFinset, Finset.mem_sdiff] at hi ⊢
    obtain ⟨h1, x, hx, hi, _⟩ := hi
    exact ⟨⟨x, hW hx, hi⟩, h1⟩
  equiv_voters := by
    intro i hi
    simp only [Set.mem_toFinset] at hi ⊢
    obtain ⟨x, hx, _, _, _, hi, _⟩ := hi
    exact ⟨x, hx, hi⟩
  mono {a b} hab := by
    intro i hi
    simp only [Set.mem_toFinset] at hi ⊢
    obtain ⟨h1, x, hx, hi, hs, R, hR, hr, hb⟩ := hi
    exact ⟨h1, x, hx, hi, hs, R, hR, hr, ReflTransGen.trans hab hb⟩
  disj {p a b} ha hb hne := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Set.mem_toFinset] at h1 h2
    obtain ⟨hq, x, hx, hxi, _, R, hR, hr, hR'⟩ := h1
    obtain ⟨_, y, hy, hyi, _, Q, hQ, hq', hQ'⟩ := h2
    have hxy : x = y := by
      by_contra hn; exact hq ⟨x, hW hx, y, hW hy, hn, hxi, hyi⟩
    subst hxy
    obtain rfl := g.inj _ hR _ hQ (hr.trans hq'.symm)
    exact Tree.siblings (T := tree g) ha hb hne (Tree.line (T := tree g) hR' hQ')

theorem score_eq (g : Good Φ) (W : View sp.n) (hW) (s : Int) (B : Blk sp.n FGP) :
    headScore sp Φ W s B = (tally g W hW s).score B := by
  simp only [headScore, Tally.score, tally, Set.ncard_eq_toFinset_card']

def children (Φ : Frm sp.n FGP) (t : Time) (dom : Set (Blk sp.n FGP)) (W : View sp.n) (s : Int)
    (H : Blk sp.n FGP) : Set (Blk sp.n FGP) :=
  {B | B ∈ dom ∧ B.parent = some H.root ∧ headEligible sp Φ t W s B}

/-- The stock fork choice is a policy. -/
noncomputable def policy (g : Good Φ) (t : Time) (dom : Set (Blk sp.n FGP)) (hd : dom ⊆ Φ.tree)
    (W : View sp.n) (hW : W.support ⊆ W.votes) (s : Int) : Policy (Fin sp.n) (tree g) where
  dom c := c ∈ dom
  tally := tally g W hW s
  Picks p x := p ∈ Φ.tree ∧ IsBest sp (headScore sp Φ W s) (children Φ t dom W s p) x
  Stops p := p ∈ Φ.tree ∧ ¬ ∃ x, IsBest sp (headScore sp Φ W s) (children Φ t dom W s p) x
  picks_edge := fun ⟨hp, hx, _⟩ => ⟨hp, hd hx.1, hx.2.1⟩
  sound {p x} he hx hs := by
    have mem : x ∈ children Φ t dom W s p := by
      refine ⟨hx, he.2.2, Or.inr (Or.inr ?_)⟩
      have := hs; unfold Tally.Strong at this
      rw [score_eq g W hW]; unfold Tally.score
      simp only [tally, Set.ncard_eq_toFinset_card'] at this ⊢; omega
    have lt : ∀ y ∈ children Φ t dom W s p, y ≠ x →
        headScore sp Φ W s y < headScore sp Φ W s x := by
      intro y hy hne
      rw [score_eq g W hW, score_eq g W hW]
      exact (hs.beats he (y := y) ⟨he.1, hd hy.1, hy.2.1⟩ (Ne.symm hne)).2
    refine ⟨fun y ⟨_, hy, hb⟩ => ?_, fun ⟨_, h⟩ => h ⟨x, mem, fun y hy hne => Or.inl (lt y hy hne)⟩⟩
    by_contra hne
    have h1 := lt y hy hne
    rcases hb x mem (Ne.symm hne) with h | ⟨h, _⟩ <;> omega

/-- The real `ghost` is a walk of the policy. -/
theorem ghost_head (g : Good Φ) (t : Time) (dom : Set (Blk sp.n FGP)) (hd : dom ⊆ Φ.tree)
    (W : View sp.n) (hW : W.support ⊆ W.votes) (s : Int) :
    ∀ (fuel : Nat) (H : Blk sp.n FGP), H ∈ Φ.tree → {B ∈ Φ.tree | H.slot < B.slot}.ncard ≤ fuel →
      (policy g t dom hd W hW s).Head H
        (ghost sp dom (headScore sp Φ W s) (headEligible sp Φ t W s) fuel H) := by
  have hfin : ∀ H : Blk sp.n FGP, {B ∈ Φ.tree | H.slot < B.slot}.Finite :=
    fun H => g.fin.subset fun _ h => h.1
  intro fuel
  induction fuel with
  | zero =>
      intro H hH hf
      refine .stop ⟨hH, ?_⟩
      rintro ⟨C, ⟨hC, hp, _⟩, _⟩
      have := (Set.ncard_eq_zero (hfin H)).1 (by omega)
      exact (this ▸ (⟨hd hC, g.slot _ hH _ (hd hC) hp⟩ : C ∈ {B ∈ Φ.tree | H.slot < B.slot}) :
        C ∈ (∅ : Set _))
  | succ k ih =>
      intro H hH hf
      by_cases h : ∃ C, IsBest sp (headScore sp Φ W s) (children Φ t dom W s H) C
      · have hC := h.choose_spec
        have hCt := hd hC.1.1
        have hlt := g.slot _ hH _ hCt hC.1.2.1
        have e : ghost sp dom (headScore sp Φ W s) (headEligible sp Φ t W s) (k + 1) H =
            ghost sp dom (headScore sp Φ W s) (headEligible sp Φ t W s) k h.choose := by
          rw [ghost]; exact dif_pos h
        rw [e]
        refine .step ⟨hH, hC⟩ (ih _ hCt ?_)
        have : {B ∈ Φ.tree | h.choose.slot < B.slot}.ncard <
            {B ∈ Φ.tree | H.slot < B.slot}.ncard := by
          refine Set.ncard_lt_ncard ⟨fun B hB => ⟨hB.1, hlt.trans hB.2⟩, fun hs => ?_⟩ (hfin H)
          exact lt_irrefl _ (hs ⟨hCt, hlt⟩).2
        omega
      · have e : ghost sp dom (headScore sp Φ W s) (headEligible sp Φ t W s) (k + 1) H = H := by
          rw [ghost]; exact dif_neg h
        rw [e]; exact .stop ⟨hH, h⟩

/-! ### Locks -/

/-- The stored locks as kernel locks: the block with the stored root. -/
def abs (Φ : Frm sp.n FGP) (L : Set AC.Lock) : Locks (Blk sp.n FGP) :=
  {a | ∃ l ∈ L, ∃ B ∈ Φ.tree, B.root = l.block ∧ a = ⟨B, l.slot, l.fast, l.expiry⟩}

theorem deepest_mem {S : Set (Blk sp.n FGP)} {B : Blk sp.n FGP} (h : deepest Φ S = some B) :
    B ∈ S := by
  unfold deepest at h; split at h
  · rename_i hh; exact Option.some.inj h ▸ hh.choose_spec.1
  · cases h

theorem viableAncestor_le (B : Blk sp.n FGP) : Φ.Anc (Φ.viableAncestor B) B := by
  unfold Frame.viableAncestor; split
  · rename_i h; exact h.choose_spec.1
  · exact .refl

theorem anc_mem {a b : Blk sp.n FGP} (h : Φ.Anc a b) (hb : b ∈ Φ.tree) : a ∈ Φ.tree := by
  rcases ReflTransGen.cases_head h with rfl | ⟨_, h, _⟩
  · exact hb
  · exact h.1

/-- Reading the live locks only drops locks or moves them back. -/
theorem live_retreats (g : Good Φ) (L : Set AC.Lock) (t : Time) :
    Retreats (tree g) (abs Φ L) (abs Φ (liveLocks sp L Φ t)) := by
  rintro _ ⟨l', ⟨l, hl, B, hB, hr, _, rfl⟩, C, hC, hc, rfl⟩
  have hle := viableAncestor_le (Φ := Φ) B
  obtain rfl := g.inj _ hC _ (anc_mem hle hB) hc
  exact ⟨_, ⟨l, hl, B, hB, hr, rfl⟩, hle, rfl, rfl, rfl⟩

noncomputable def opp (Φ : Frm sp.n FGP) (W : View sp.n) (s : Int) (B : Blk sp.n FGP) :
    Finset (Fin sp.n) := (opponents sp Φ W s B).toFinset

/-- The real `unlock` retreats every lock and leaves the older ones unlocked. -/
theorem unlock_ok (g : Good Φ) (L : Set AC.Lock) (t : Time) (s : Nat) (W : View sp.n) :
    Retreats (tree g) (abs Φ L) (abs Φ (unlock sp L Φ t s W)) ∧
      Unlocked (opp Φ W s) sp.committeeSize Φ.F s (abs Φ (unlock sp L Φ t s W)) := by
  have tgt : ∀ B ∈ Φ.tree, unlockTarget sp Φ W s B ∈ Φ.tree ∧ Φ.Anc (unlockTarget sp Φ W s B) B ∧
      (2 * (opp Φ W s (unlockTarget sp Φ W s B)).card < sp.committeeSize ∨
        unlockTarget sp Φ W s B = Φ.F) := by
    intro B hB
    unfold unlockTarget
    cases h : deepest Φ {B' | B' ∈ Φ.tree ∧ Φ.Anc B' B ∧
        2 * (opponents sp Φ W s B').ncard < sp.committeeSize} with
    | none => exact ⟨g.F_mem, g.F_le B hB, Or.inr rfl⟩
    | some C =>
        obtain ⟨h1, h2, h3⟩ := deepest_mem h
        refine ⟨h1, h2, Or.inl ?_⟩
        change 2 * (opponents sp Φ W s C).toFinset.card < _
        rwa [← Set.ncard_eq_toFinset_card']
  constructor
  · refine (live_retreats g L t).trans ?_
    rintro _ ⟨l', ⟨l, hl, B, hB, hr, rfl⟩, C, hC, hc, rfl⟩
    refine ⟨_, ⟨l, hl, B, hB, hr, rfl⟩, ?_, ?_⟩
    · split at hc
      · obtain rfl := g.inj _ hC _ (tgt B hB).1 hc; exact (tgt B hB).2.1
      · obtain rfl := g.inj _ hC _ hB (hc.trans hr.symm); exact .refl
    · split <;> exact ⟨rfl, rfl, rfl⟩
  · rintro _ ⟨l', ⟨l, hl, B, hB, hr, rfl⟩, C, hC, hc, rfl⟩ hs
    split at hc
    · obtain rfl := g.inj _ hC _ (tgt B hB).1 hc; exact (tgt B hB).2.2
    · rename_i hn; rw [if_neg hn] at hs
      exact absurd (by exact_mod_cast hs) hn

/-- **The real stock vote.** After the real `unlock`, the real `getHead` extends `B`. -/
theorem next_vote (g : Good Φ) {A : ACState sp.n} {L : Set AC.Lock} {t : Time} {s : Nat}
    {W : View sp.n} (hW : W.support ⊆ W.votes) (hA : A.locks = unlock sp L Φ t s W)
    {dom : Set (Blk sp.n FGP)} (hd : dom ⊆ Φ.tree) {B : Blk sp.n FGP} (S : Finset (Fin sp.n))
    (hS : ∀ v ∈ S, ∀ x, (tree g).Conflict B x → v ∈ opp Φ W s x)
    (half : sp.committeeSize ≤ 2 * S.card) (hF : (tree g).Compat Φ.F B)
    (hnew : ∀ a ∈ abs Φ A.locks, s ≤ a.slot → (tree g).Compat a.node B)
    (hdom : ∀ c, Φ.Anc c B → c ≠ Φ.F → c ∈ dom ∨ Φ.Anc c (getAnchor sp A Φ t))
    (hB : (tally g W hW s).Strong B) : Φ.Anc B (getHead sp A Φ t dom W s) := by
  have hanchor : (∃ a ∈ abs Φ (liveLocks sp A.locks Φ t), a.node = getAnchor sp A Φ t) ∨
      getAnchor sp A Φ t = Φ.F := by
    unfold getAnchor highestLiveLock
    cases h : deepest Φ (liveLockBlocks sp A.locks Φ t) with
    | none => exact Or.inr rfl
    | some C =>
        obtain ⟨hC, l, hl, he⟩ := deepest_mem h
        exact Or.inl ⟨_, ⟨l, hl, C, hC, he.symm, rfl⟩, rfl⟩
  have hmem : getAnchor sp A Φ t ∈ Φ.tree := by
    rcases hanchor with ⟨_, ⟨l, _, C, hC, _, rfl⟩, h⟩ | h
    · exact h ▸ hC
    · exact h ▸ g.F_mem
  refine next_vote_extends (policy g t dom hd W hW s) (K' := abs Φ A.locks) ?_ S hS half hF hnew
    (live_retreats g A.locks t) hanchor ?_ hB
    (ghost_head g t dom hd W hW s _ _ hmem (Set.ncard_le_ncard (fun _ h => h.1) g.fin))
  · rw [hA]; exact (unlock_ok g L t s W).2
  · intro c h1 h2 hne
    have hcF : c ≠ Φ.F := by
      intro he; rw [he] at h1 hne
      exact hne (Tree.le_antisymm (T := tree g) (g.F_le _ hmem) h1)
    rcases hdom c h2 hcF with h | h
    · exact h
    · exact absurd (Tree.le_antisymm (T := tree g) h h1) hne

end Proto.Stock

namespace Proto.Epbs
open Consensus.EpbsGoldilocks Proto.Kernel
open Consensus.Goldilocks.AC (ACParams)
variable {n : Nat} {Φ : Frame n}

/-- The kernel's tree of refined nodes. It needs only injective roots. -/
def Inj (Φ : Frame n) : Prop := ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, B.root = C.root → B = C

noncomputable def slotOf (Φ : Frame n) (r : Nat) : Nat :=
  if h : ∃ B ∈ Φ.tree, B.root = r then h.choose.slot else 0

theorem slotOf_eq (g : Inj Φ) {B : Beacon n} (hB : B ∈ Φ.tree) : slotOf Φ B.root = B.slot := by
  have h : ∃ C ∈ Φ.tree, C.root = B.root := ⟨B, hB, rfl⟩
  unfold slotOf; rw [dif_pos h, g _ h.choose_spec.1 _ hB h.choose_spec.2]

theorem binds_unique {B C : Beacon n} {a b : Status} (h : ChildBinds B C a)
    (h' : ChildBinds B C b) : a = b := by
  obtain ⟨_, _, h⟩ := h; obtain ⟨_, _, h'⟩ := h'
  cases a <;> cases b <;> simp_all

noncomputable def tree (g : Inj Φ) : Kernel.Tree Node where
  edge := RefinedEdge Φ
  uniq {a b c} h h' := by
    obtain ⟨B, hB, hr, h⟩ := h
    obtain ⟨C, hC, hr', h'⟩ := h'
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, D, hD, h2, h3⟩ <;>
      rcases h' with ⟨k1, k2, k3⟩ | ⟨k1, E, hE, k2, k3⟩
    · cases a; cases b; simp_all
    · exact absurd k1 h3
    · exact absurd h1 k3
    · obtain rfl := g _ hD _ hE (h2.trans k2.symm)
      have : B.root = C.root := Option.some.inj (h3.1.symm.trans k3.1)
      obtain rfl := g _ hB _ hC this
      have := binds_unique h3 k3
      cases a; cases b; simp_all
  rank x := 2 * slotOf Φ x.root + if x.status = .pending then 0 else 1
  rank_lt {a b} h := by
    obtain ⟨B, hB, hr, ⟨h1, h2, h3⟩ | ⟨h1, D, hD, h2, h3⟩⟩ := h
    · simp [h1, h3, h2, ← hr]
    · have := h3.2.1
      rw [← hr, ← h2, slotOf_eq g hB, slotOf_eq g hD, if_pos h1]; split <;> omega

/-- A non-equivocator whose one resolved vote names a descendant of `x`. -/
def Backs (Φ : Frame n) (W : Declaration n Node) (x : Node) (i : Fin n) : Prop :=
  ¬ 1 < (W.held.filter fun v => v.signer = i).card ∧
    ∃ v ∈ W.held.filter (fun v => v.signer = i), v ∈ W.support ∧ Extends Φ x v.target

noncomputable def tally (g : Inj Φ) (W : Declaration n Node) : Tally (Fin n) (tree g) where
  voters := W.participants
  equiv := W.participants.filter fun i => 1 < (W.held.filter fun v => v.signer = i).card
  supp x := W.participants.filter fun i => Backs Φ W x i
  supp_voters x := by
    intro i hi; simp only [Finset.mem_filter, Finset.mem_sdiff] at hi ⊢
    exact ⟨hi.1, fun h => hi.2.1 h.2⟩
  equiv_voters := Finset.filter_subset _ _
  mono {a b} hab := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    obtain ⟨h1, h2, v, hv, hs, he⟩ := hi
    exact ⟨h1, h2, v, hv, hs, ReflTransGen.trans hab he⟩
  disj {p x y} hx hy hne := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [Finset.mem_filter] at h1 h2
    obtain ⟨_, hq, v, hv, _, hv'⟩ := h1
    obtain ⟨_, _, w, hw, _, hw'⟩ := h2
    obtain rfl := Finset.card_le_one.1 (Nat.le_of_not_lt hq) v hv w hw
    exact Tree.siblings (T := tree g) hx hy hne (Tree.line (T := tree g) hv' hw')

theorem score_eq (g : Inj Φ) (W : Declaration n Node) (x : Node) :
    W.score (Extends Φ x) true = (tally g W).score x := by
  unfold Declaration.score Tally.score tally
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_union, Backs]
    split <;> rename_i h <;> simp [h]
  · rw [Finset.disjoint_left]; intro i h1 h2
    rw [Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2

section Walk
variable (a₀ : Node) (slot : Nat) (H W : Declaration n Node) (ptc : Beacon n → PtcCount n)
  (domain : Node → Prop) (signed : Envelope n → Prop) (digest : Nat → Nat)

noncomputable def status (Φ : Frame n) (B : Beacon n) : Status :=
  chooseStatus Φ a₀ slot B H (ptc B) domain signed digest W

def Best (Φ : Frame n) (B : Beacon n) (st : Status) (C : Beacon n) : Prop :=
  let score (C : Beacon n) := W.score (Extends Φ ⟨C.root, .pending⟩) true
  let eligible (C : Beacon n) := C ∈ Φ.tree ∧ domain ⟨C.root, .pending⟩ ∧
    ChildBinds B C st ∧ (B ∉ Φ.viableHeads ∨ C.slot = slot ∨ W.participants.card < 2 * score C)
  eligible C ∧ ∀ D, eligible D → score D < score C ∨ (score D = score C ∧ C.root ≤ D.root)

/-- What the kernel's domain is for ePBS: the walk's own, where a status also needs a beacon of an
earlier slot, and FULL the envelope. -/
def Dom (Φ : Frame n) (x : Node) : Prop := domain x ∧ ∀ B ∈ Φ.tree, B.root = x.root →
  x.status ≠ .pending → B.slot < slot ∧ (x.status = .full → FullHeld signed digest B)

/-- The real status choice takes a strong status child. -/
theorem status_sound (g : Inj Φ) {B : Beacon n} (hB : B ∈ Φ.tree) {st : Status} (hst : st ≠ .pending)
    (hd : Dom slot domain signed digest Φ ⟨B.root, st⟩) (hs : (tally g W).Strong ⟨B.root, st⟩) :
    status a₀ slot H W ptc domain signed digest Φ B = st := by
  obtain ⟨hdom, hd⟩ := hd
  obtain ⟨hlt, hfull⟩ := hd B hB rfl hst
  have ed : ∀ s, s ≠ Status.pending → (tree g).edge ⟨B.root, .pending⟩ ⟨B.root, s⟩ :=
    fun s h => ⟨B, hB, rfl, Or.inl ⟨rfl, rfl, h⟩⟩
  have hn : ¬ slot ≤ B.slot := by omega
  unfold status chooseStatus ForkChoice.olderStatus
  simp only [hn, if_false, score_eq g]
  change (tally g W).voters.card < _ at hs
  have hv : W.participants = (tally g W).voters := rfl
  cases st with
  | pending => exact absurd rfl hst
  | full =>
      have h := Tally.Strong.beats (ed .full (by simp)) (ed .empty (by simp)) (by simp) hs
      have hf := hfull rfl
      by_cases h1 : slot = B.slot + 1
      · simp only [h1, if_true, hdom, hf, and_self, h.2, true_or, or_true]
      · simp only [h1, if_false, hdom, hv, h.1, h.2.le, or_true, and_self, if_true]
  | empty =>
      have h := Tally.Strong.beats (ed .empty (by simp)) (ed .full (by simp)) (by simp) hs
      have h2 : ¬ (tally g W).score ⟨B.root, .empty⟩ < (tally g W).score ⟨B.root, .full⟩ := by omega
      have h3 : ¬ (tally g W).score ⟨B.root, .empty⟩ = (tally g W).score ⟨B.root, .full⟩ := by omega
      have h4 : ¬ (tally g W).score ⟨B.root, .empty⟩ ≤ (tally g W).score ⟨B.root, .full⟩ := by omega
      by_cases h1 : slot = B.slot + 1
      · simp only [h1, if_true, hdom, h2, h3, not_true, false_or, false_and, if_false, ite_self]
      · simp only [h1, if_false, hdom, not_true, false_or, h4, and_false, if_false, if_true]

/-- The real ePBS fork choice is a policy. -/
noncomputable def policy (g : Inj Φ) : Policy (Fin n) (tree g) where
  dom := Dom slot domain signed digest Φ
  tally := tally g W
  Picks p x := ∃ B ∈ Φ.tree, B.root = p.root ∧
    ((p.status = .pending ∧ x.root = B.root ∧ x.status ≠ .pending ∧
        x.status = status a₀ slot H W ptc domain signed digest Φ B) ∨
      (p.status ≠ .pending ∧ x.status = .pending ∧
        ∃ C, C.root = x.root ∧ Best slot W domain Φ B p.status C))
  Stops p := ∃ B ∈ Φ.tree, B.root = p.root ∧
    ((p.status = .pending ∧ status a₀ slot H W ptc domain signed digest Φ B = .pending) ∨
      (p.status ≠ .pending ∧ ¬ ∃ C, Best slot W domain Φ B p.status C))
  picks_edge := by
    rintro p x ⟨B, hB, hr, ⟨h1, h2, h3, _⟩ | ⟨h1, h2, C, hC, hb⟩⟩
    · exact ⟨B, hB, hr, Or.inl ⟨h1, h2, h3⟩⟩
    · exact ⟨B, hB, hr, Or.inr ⟨h2, C, hb.1.1, hC, hb.1.2.2.1⟩⟩
  sound {p x} he hd hs := by
    obtain ⟨B, hB, hr, ⟨h1, h2, h3⟩ | ⟨h1, C, hC, h2, h3⟩⟩ := he
    · obtain ⟨xr, xs⟩ := x; dsimp only at h2 h3; subst h2
      have key := status_sound a₀ slot H W ptc domain signed digest g hB h3 hd hs
      constructor
      · rintro ⟨yr, ys⟩ ⟨B', hB', hr', ⟨_, k2, _, k4⟩ | ⟨k1, _⟩⟩
        · obtain rfl := g _ hB' _ hB (hr'.trans hr.symm)
          dsimp only at k2 k4; rw [k2, k4, key]
        · exact absurd h1 k1
      · rintro ⟨B', hB', hr', ⟨_, k⟩ | ⟨k, _⟩⟩
        · obtain rfl := g _ hB' _ hB (hr'.trans hr.symm)
          exact h3 (key.symm.trans k)
        · exact k h1
    · obtain ⟨xr, xs⟩ := x; dsimp only at h1 h2; subst h1; subst h2
      have hp : p.status ≠ .pending := by
        intro h; have := h3.2.2; rw [h] at this; exact this
      have hed : ∀ D ∈ Φ.tree, ChildBinds B D p.status → (tree g).edge p ⟨D.root, .pending⟩ :=
        fun D hD h => ⟨B, hB, hr, Or.inr ⟨rfl, D, hD, rfl, h⟩⟩
      have lt : ∀ D ∈ Φ.tree, ChildBinds B D p.status → D ≠ C →
          W.score (Extends Φ ⟨D.root, .pending⟩) true <
            W.score (Extends Φ ⟨C.root, .pending⟩) true := by
        intro D hD hb hne
        rw [score_eq g, score_eq g]
        refine (hs.beats (hed C hC h3) (hed D hD hb) ?_).2
        intro h; exact hne (g _ hD _ hC (by injection h with h _; exact h.symm))
      have maj : W.participants.card < 2 * W.score (Extends Φ ⟨C.root, .pending⟩) true := by
        have := hs; unfold Tally.Strong at this
        rw [score_eq g]; unfold Tally.score
        change (tally g W).voters.card < _; omega
      have best : Best slot W domain Φ B p.status C := by
        refine ⟨⟨hC, hd.1, h3, Or.inr (Or.inr maj)⟩, fun D hD => ?_⟩
        by_cases h : D = C
        · subst h; exact Or.inr ⟨rfl, le_rfl⟩
        · exact Or.inl (lt D hD.1 hD.2.2.1 h)
      constructor
      · rintro ⟨yr, ys⟩ ⟨B', hB', hr', ⟨k, _⟩ | ⟨_, k2, D, hD, hb⟩⟩
        · exact absurd k hp
        · obtain rfl := g _ hB' _ hB (hr'.trans hr.symm)
          dsimp only at k2 hD; subst k2; subst hD
          by_cases h : D = C
          · rw [h]
          · have h1 := lt D hb.1.1 hb.1.2.2.1 h
            rcases hb.2 C best.1 with h2 | ⟨h2, _⟩ <;> dsimp only at h2 <;> omega
      · rintro ⟨B', hB', hr', ⟨k, _⟩ | ⟨_, k⟩⟩
        · exact hp k
        · obtain rfl := g _ hB' _ hB (hr'.trans hr.symm)
          exact k ⟨C, best⟩

/-- The real `headWalk` is a walk of the policy. -/
theorem headWalk_head (g : Inj Φ) (hfin : Φ.tree.Finite) :
    ∀ (fuel : Nat) (B : Beacon n) (st : Status), B ∈ Φ.tree →
      {C ∈ Φ.tree | B.slot < C.slot}.ncard ≤ fuel →
      (policy a₀ slot H W ptc domain signed digest g).Head ⟨B.root, st⟩
        (headWalk Φ a₀ slot H ptc W domain signed digest fuel B st) := by
  have fin : ∀ B : Beacon n, {C ∈ Φ.tree | B.slot < C.slot}.Finite :=
    fun B => hfin.subset fun _ h => h.1
  -- the walk after the status choice
  have after : ∀ (fuel : Nat), (∀ m, fuel = m + 1 → ∀ (B : Beacon n) (st : Status), B ∈ Φ.tree →
        {C ∈ Φ.tree | B.slot < C.slot}.ncard ≤ m →
        (policy a₀ slot H W ptc domain signed digest g).Head ⟨B.root, st⟩
          (headWalk Φ a₀ slot H ptc W domain signed digest m B st)) →
      ∀ (B : Beacon n) (st : Status), B ∈ Φ.tree → st ≠ .pending →
      {C ∈ Φ.tree | B.slot < C.slot}.ncard ≤ fuel →
      (policy a₀ slot H W ptc domain signed digest g).Head ⟨B.root, st⟩
        (headWalk Φ a₀ slot H ptc W domain signed digest fuel B st) := by
    intro fuel ih B st hB hst hf
    cases fuel with
    | zero =>
        have e : headWalk Φ a₀ slot H ptc W domain signed digest 0 B st = ⟨B.root, st⟩ := by
          rw [headWalk]; simp only [hst, if_false]
        rw [e]
        refine .stop ⟨B, hB, rfl, Or.inr ⟨hst, ?_⟩⟩
        rintro ⟨C, hC, _⟩
        have := (Set.ncard_eq_zero (fin B)).1 (by omega)
        exact (this ▸ (⟨hC.1, hC.2.2.1.2.1⟩ : C ∈ {C ∈ Φ.tree | B.slot < C.slot}) : C ∈ (∅ : Set _))
    | succ m =>
        by_cases h : ∃ C, Best slot W domain Φ B st C
        · have e : headWalk Φ a₀ slot H ptc W domain signed digest (m + 1) B st =
              headWalk Φ a₀ slot H ptc W domain signed digest m h.choose .pending := by
            rw [headWalk]; simp only [hst, if_false]; exact dif_pos h
          have hC := h.choose_spec
          have hlt := hC.1.2.2.1.2.1
          rw [e]
          refine .step ⟨B, hB, rfl, Or.inr ⟨hst, rfl, _, rfl, hC⟩⟩ (ih m rfl _ _ hC.1.1 ?_)
          have : {D ∈ Φ.tree | h.choose.slot < D.slot}.ncard <
              {D ∈ Φ.tree | B.slot < D.slot}.ncard := by
            refine Set.ncard_lt_ncard ⟨fun D hD => ⟨hD.1, hlt.trans hD.2⟩, fun hs => ?_⟩ (fin B)
            exact lt_irrefl _ (hs ⟨hC.1.1, hlt⟩).2
          omega
        · have e : headWalk Φ a₀ slot H ptc W domain signed digest (m + 1) B st = ⟨B.root, st⟩ := by
            rw [headWalk]; simp only [hst, if_false]; exact dif_neg h
          rw [e]; exact .stop ⟨B, hB, rfl, Or.inr ⟨hst, h⟩⟩
  intro fuel
  induction fuel with
  | zero =>
      intro B st hB hf
      by_cases hst : st = .pending
      · subst hst
        by_cases hs : status a₀ slot H W ptc domain signed digest Φ B = .pending
        · have e : headWalk Φ a₀ slot H ptc W domain signed digest 0 B .pending =
              ⟨B.root, .pending⟩ := by
            rw [headWalk]; simp only [if_true]; exact congrArg _ hs
          rw [e]; exact .stop ⟨B, hB, rfl, Or.inl ⟨rfl, hs⟩⟩
        · have e : headWalk Φ a₀ slot H ptc W domain signed digest 0 B .pending =
              headWalk Φ a₀ slot H ptc W domain signed digest 0 B
                (status a₀ slot H W ptc domain signed digest Φ B) := by
            rw [headWalk, headWalk]; simp only [if_true, hs, if_false]; rfl
          rw [e]
          exact .step ⟨B, hB, rfl, Or.inl ⟨rfl, rfl, hs, rfl⟩⟩
            (after 0 (fun _ h => by omega) B _ hB hs hf)
      · exact after 0 (fun _ h => by omega) B st hB hst hf
  | succ k ih =>
      have ih' := fun m (hm : k + 1 = m + 1) => (Nat.succ.inj hm) ▸ ih
      intro B st hB hf
      by_cases hst : st = .pending
      · subst hst
        by_cases hs : status a₀ slot H W ptc domain signed digest Φ B = .pending
        · have e : headWalk Φ a₀ slot H ptc W domain signed digest (k + 1) B .pending =
              ⟨B.root, .pending⟩ := by
            have no : ¬ ∃ C, Best slot W domain Φ B .pending C := by
              rintro ⟨C, hC, _⟩; exact hC.2.2.1.2.2
            rw [headWalk]
            have hs' : chooseStatus Φ a₀ slot B H (ptc B) domain signed digest W = .pending := hs
            simp only [if_true, hs']; exact dif_neg no
          rw [e]; exact .stop ⟨B, hB, rfl, Or.inl ⟨rfl, hs⟩⟩
        · have e : headWalk Φ a₀ slot H ptc W domain signed digest (k + 1) B .pending =
              headWalk Φ a₀ slot H ptc W domain signed digest (k + 1) B
                (status a₀ slot H W ptc domain signed digest Φ B) := by
            rw [headWalk, headWalk]; simp only [if_true, hs, if_false]; rfl
          rw [e]
          exact .step ⟨B, hB, rfl, Or.inl ⟨rfl, rfl, hs, rfl⟩⟩ (after (k + 1) ih' B _ hB hs hf)
      · exact after (k + 1) ih' B st hB hst hf
end Walk

/-! ### Locks -/
section Locks
variable {sp : ACParams} {Φ : Frame sp.n}

def abs (A : State sp.n) : Locks Node :=
  {a | ∃ l ∈ A.locks, a = ⟨l.target, l.slot, l.fast, l.expiry⟩}

def absLive (sp : ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time) : Locks Node :=
  {a | ∃ l ∈ AC.live sp A Φ t, a = ⟨l.target, l.slot, l.fast, l.expiry⟩}

theorem deepest_mem {p : Node → Prop} {x : Node} (h : Confirmation.deepest Φ p = some x) : p x := by
  unfold Confirmation.deepest at h; split at h
  · rename_i hh; exact Option.some.inj h ▸ hh.choose_spec.1
  · cases h

theorem live_spec {A : State sp.n} {t : Time} {l' : EpbsGoldilocks.Lock}
    (h : l' ∈ AC.live sp A Φ t) : ∃ l ∈ A.locks, Extends Φ l'.target l.target ∧
      AC.domain sp A Φ Φ.tree l'.target ∧
      l'.slot = l.slot ∧ l'.fast = l.fast ∧ l'.expiry = l.expiry := by
  unfold AC.live at h
  obtain ⟨l, hl, h⟩ := List.mem_filterMap.1 h
  split at h
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := deepest_mem hx
    exact ⟨l, hl, h2, h1, rfl, rfl, rfl⟩
  · cases h

theorem live_retreats (g : Inj Φ) (A : State sp.n) (t : Time) :
    Retreats (tree g) (abs A) (absLive sp A Φ t) := by
  rintro _ ⟨l', hl', rfl⟩
  obtain ⟨l, hl, h, _, h1, h2, h3⟩ := live_spec hl'
  exact ⟨_, ⟨l, hl, rfl⟩, h, h1, h2, h3⟩

noncomputable def opp (Φ : Frame n) (W : Declaration n Node) (x : Node) : Finset (Fin n) :=
  W.participants.filter fun i => 1 < (W.held.filter fun v => v.signer = i).card ∨
    ∃ v ∈ W.support, v.signer = i ∧ ¬Extends Φ x v.target ∧ ¬Extends Φ v.target x

/-- The real ePBS `unlock` retreats every lock and leaves the older ones unlocked. -/
theorem unlock_ok (g : Inj Φ) (hF : ∀ B ∈ Φ.tree, ∀ s, Extends Φ ⟨Φ.F.root, .pending⟩ ⟨B.root, s⟩)
    (A : State sp.n) (t : Time) (W : Declaration sp.n Node) (s : Nat) :
    Retreats (tree g) (abs A) (abs (AC.unlock sp A Φ t W s)) ∧
      Unlocked (opp Φ W) sp.committeeSize ⟨Φ.F.root, .pending⟩ s
        (abs (AC.unlock sp A Φ t W s)) := by
  constructor
  · refine (live_retreats g A t).trans ?_
    rintro _ ⟨l', hl', rfl⟩
    unfold AC.unlock at hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    refine ⟨_, ⟨l, hl, rfl⟩, ?_⟩
    split
    · refine ⟨?_, rfl, rfl, rfl⟩
      dsimp only
      cases h : Confirmation.deepest Φ _ with
      | none =>
          obtain ⟨_, _, _, ⟨B, hB, hr, _⟩, _⟩ := live_spec hl
          have := hF B hB.1 l.target.status
          rw [hr] at this; exact this
      | some x => exact (deepest_mem h).2.1
    · exact ⟨.refl, rfl, rfl, rfl⟩
  · rintro _ ⟨l', hl', rfl⟩ hs
    unfold AC.unlock at hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    by_cases hn : l.slot < s
    · simp only [if_pos hn]
      cases h : Confirmation.deepest Φ _ with
      | none => exact Or.inr rfl
      | some x => exact Or.inl (deepest_mem h).2.2
    · rw [if_neg hn] at hs; exact absurd hs hn

/-- **The real ePBS vote.** After the real `unlock`, the real `headWalk` from the real `anchor`
extends `B`. The proof is the kernel theorem that proves the stock vote. -/
theorem next_vote (g : Inj Φ) (hfin : Φ.tree.Finite) (hFm : Φ.F ∈ Φ.tree)
    (hF : ∀ B ∈ Φ.tree, ∀ s, Extends Φ ⟨Φ.F.root, .pending⟩ ⟨B.root, s⟩)
    (A : State sp.n) (t : Time) (W : Declaration sp.n Node) (s : Nat)
    (slot : Nat) (H : Declaration sp.n Node) (ptc : Beacon sp.n → PtcCount sp.n)
    (domain : Node → Prop) (signed : Envelope sp.n → Prop) (digest : Nat → Nat)
    {B : Node} (S : Finset (Fin sp.n))
    (hS : ∀ v ∈ S, ∀ x, (tree g).Conflict B x → v ∈ opp Φ W x)
    (half : sp.committeeSize ≤ 2 * S.card) (hFB : (tree g).Compat ⟨Φ.F.root, .pending⟩ B)
    (hnew : ∀ a ∈ abs (AC.unlock sp A Φ t W s), s ≤ a.slot → (tree g).Compat a.node B)
    (hB : (tally g W).Strong B) :
    let a := AC.anchor sp (AC.unlock sp A Φ t W s) Φ t
    (∀ c, Extends Φ a c → Extends Φ c B → c ≠ a → Dom slot domain signed digest Φ c) →
    Extends Φ B (headWalk Φ a slot H ptc W domain signed digest Φ.tree.ncard
      (AC.beacon sp Φ a) a.status) := by
  intro a hdom
  have hanchor : (∃ b ∈ absLive sp (AC.unlock sp A Φ t W s) Φ t, b.node = a) ∨
      a = ⟨Φ.F.root, .pending⟩ := by
    change (∃ b ∈ absLive sp (AC.unlock sp A Φ t W s) Φ t, b.node = (Confirmation.deepest Φ
      (fun x => ∃ l ∈ AC.live sp (AC.unlock sp A Φ t W s) Φ t, l.target = x)).getD _) ∨
      (Confirmation.deepest Φ _).getD _ = _
    cases h : Confirmation.deepest Φ (fun x => ∃ l ∈ AC.live sp (AC.unlock sp A Φ t W s) Φ t,
        l.target = x) with
    | none => exact Or.inr rfl
    | some x =>
        obtain ⟨l, hl, he⟩ := deepest_mem h
        exact Or.inl ⟨_, ⟨l, hl, rfl⟩, he⟩
  have hroot : ∃ C ∈ Φ.tree, C.root = a.root := by
    rcases hanchor with ⟨_, ⟨l, hl, rfl⟩, h⟩ | h
    · obtain ⟨_, _, _, ⟨C, hC, hr, _⟩, _⟩ := live_spec hl
      exact ⟨C, hC.1, hr.trans (congrArg Node.root h)⟩
    · exact ⟨Φ.F, hFm, by rw [h]⟩
  have hbe : AC.beacon sp Φ a ∈ Φ.tree ∧ (AC.beacon sp Φ a).root = a.root := by
    unfold AC.beacon; rw [dif_pos hroot]; exact hroot.choose_spec
  have w := headWalk_head a slot H W ptc domain signed digest g hfin Φ.tree.ncard
    (AC.beacon sp Φ a) a.status hbe.1 (Set.ncard_le_ncard (fun _ h => h.1) hfin)
  rw [hbe.2] at w
  exact next_vote_extends (policy a slot H W ptc domain signed digest g)
    (unlock_ok g hF A t W s).2 S hS half hFB hnew
    (live_retreats g (AC.unlock sp A Φ t W s) t) hanchor hdom hB w
end Locks
end Proto.Epbs
