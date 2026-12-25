module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.ForkChoice
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Core
import all ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.ProtocolBlocks.Lemmas.Frame
public import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Confirmations
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.CountedSupporters
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Writer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! # Vote weights that differ between nodes

An experiment, not used by any other module. Each node weighs votes with its own weighting `w`. The
question is how closely two nodes must agree so that a block confirmed by one is extended by the
next vote of the other, and so that two confirmations of one slot agree.

* `weightedHead_extends`, and `run_head_extends` in a run of the Goldilocks node: what the voter
  needs is a majority under *its own* weighting. How the confirming node weighed the votes does not
  occur in it.
* `Follows`: so it suffices that whatever is a majority for one node is one for the other.
  `follows_iff` states this as a condition on the two weightings, and `not_follows` what happens
  when it fails: some split of the voters is won by one side at one node and not at the other.
* `robust_follows`, `robust_meet`: a node can ensure this alone, by confirming only what is a
  majority under every weighting that another node may be using.
* `robust_live`: this costs nothing when all honest voters vote for the block.
* `later_slot`: after that first step no agreement is needed, only that the honest voters outweigh
  the faulty ones under each voter's own weighting. -/

namespace Consensus.Goldilocks.Test.Weights
open AC

/-! ## Weight of a set of validators -/

section Weight
variable {V : Type*} [Finite V] (w : V → ℕ)

/-- The weight of a set of validators. -/
noncomputable def wt (S : Set V) : ℕ := ∑ v ∈ S.toFinite.toFinset, w v

theorem wt_mono {A B : Set V} (h : A ⊆ B) : wt w A ≤ wt w B :=
  Finset.sum_le_sum_of_subset (by simpa using h)

theorem wt_union_add_inter (A B : Set V) : wt w (A ∪ B) + wt w (A ∩ B) = wt w A + wt w B := by
  classical
  unfold wt
  rw [Set.Finite.toFinset_union A.toFinite B.toFinite, Set.Finite.toFinset_inter A.toFinite
    B.toFinite]
  exact Finset.sum_union_inter

theorem wt_union_le (A B : Set V) : wt w (A ∪ B) ≤ wt w A + wt w B := by
  have := wt_union_add_inter w A B; omega

theorem wt_empty : wt w (∅ : Set V) = 0 := by simp [wt]

theorem wt_disjoint {A B : Set V} (h : Disjoint A B) : wt w (A ∪ B) = wt w A + wt w B := by
  have := wt_union_add_inter w A B
  rw [Set.disjoint_iff_inter_eq_empty.1 h, wt_empty] at this
  omega

theorem wt_sdiff_add {A B : Set V} (h : A ⊆ B) : wt w (B \ A) + wt w A = wt w B := by
  rw [← wt_disjoint w Set.disjoint_sdiff_left, Set.sdiff_union_of_subset h]

theorem wt_one (A : Set V) : wt (fun _ => 1) A = A.ncard := by
  simp [wt, Set.ncard_eq_toFinset_card A A.toFinite]

/-- `T` is a strict majority of the voters `P`. -/
def Majority (P T : Set V) : Prop := T ⊆ P ∧ wt w P < 2 * wt w T

end Weight

/-! ## The weighted head -/

section Head
variable {FGP : Type} {sp : ACParams} (w : Fin sp.n → ℕ)

/-- `headScore` by weight. -/
noncomputable def score (Φ : Frm sp.n FGP) (V : View sp.n) (s : Int) (B : Blk sp.n FGP) : ℕ :=
  wt w (equivocators V.votes) + wt w (supporters Φ V s B)

/-- `headEligible` by weight. -/
def Eligible (Φ : Frm sp.n FGP) (t : Time) (V : View sp.n) (s : Int) (B : Blk sp.n FGP) : Prop :=
  (¬ ∃ W ∈ Φ.viableHeads, B.parent = some W.root) ∨ B.slot = sp.slot t ∨
    wt w (voters V.votes) < 2 * score w Φ V s B

/-- `getHead` by weight. -/
noncomputable def head (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)
    (tree : Set (Blk sp.n FGP)) (V : View sp.n) (s : Int) : Blk sp.n FGP :=
  ghost sp tree (score w Φ V s) (Eligible w Φ t V s) Φ.tree.ncard (getAnchor sp A Φ t)

/-- With weight one, this is the protocol's head. -/
theorem head_one (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) (tree : Set (Blk sp.n FGP))
    (V : View sp.n) (s : Int) : head (fun _ => 1) A Φ t tree V s = getHead sp A Φ t tree V s := by
  have h1 : score (fun _ => 1) Φ V s = headScore sp Φ V s := by
    funext B; simp only [score, wt_one, headScore]
  have h2 : Eligible (fun _ => 1) Φ t V s = headEligible sp Φ t V s := by
    funext B; simp only [Eligible, wt_one, headEligible, h1]
  unfold head getHead
  rw [h1, h2]

variable {w}

/-- `isBest_of_cover` by weight, with the same proof. -/
theorem isBest_of_cover {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {V : View sp.n}
    (hsupp : V.support ⊆ V.votes) {σ : Int} {t : Time} {T : Set (Blk sp.n FGP)}
    (hT : T ⊆ Φ.tree) {C : Blk sp.n FGP} {SX : Set (Fin sp.n)}
    (h1 : SX ⊆ supporters Φ V σ C ∪ equivocators V.votes)
    (h3 : wt w (voters V.votes \ (SX ∪ equivocators V.votes)) <
      wt w (SX \ equivocators V.votes))
    {X Cx : Blk sp.n FGP} (hCx : Cx ∈ T) (hp : Cx.parent = some X.root) (hCxC : Φ.Anc Cx C) :
    IsBest sp (score w Φ V σ)
      {B | B ∈ T ∧ B.parent = some X.root ∧ Eligible w Φ t V σ B} Cx := by
  have hsC : SX ⊆ supporters Φ V σ Cx ∪ equivocators V.votes :=
    h1.trans (Set.union_subset_union_left _ ((supporters_antitone sp) FGP Φ V σ Cx C hCxC))
  have hscore : wt w (SX \ equivocators V.votes) ≤ wt w (supporters Φ V σ Cx) :=
    wt_mono w fun i hi => (hsC hi.1).resolve_right hi.2
  have hvoters : wt w (voters V.votes) ≤ wt w (supporters Φ V σ Cx) +
      wt w (equivocators V.votes) + wt w (voters V.votes \ (SX ∪ equivocators V.votes)) := by
    refine (wt_mono w (B := supporters Φ V σ Cx ∪ equivocators V.votes ∪
      (voters V.votes \ (SX ∪ equivocators V.votes))) fun i hi => ?_).trans
      ((wt_union_le w _ _).trans (Nat.add_le_add_right (wt_union_le w _ _) _))
    by_cases hiE : i ∈ equivocators V.votes
    · exact Or.inl (Or.inr hiE)
    by_cases hiS : i ∈ SX
    · exact Or.inl (Or.inl ((hsC hiS).resolve_right hiE))
    · exact Or.inr ⟨hi, fun h => h.elim hiS hiE⟩
  refine ⟨⟨hCx, hp, Or.inr (Or.inr ?_)⟩, fun D hD hne => Or.inl ?_⟩
  · simp only [score]
    omega
  have hdisj := supporters_disjoint (σ := σ) hΦ hsupp (hT hD.1) (hT hCx) hD.2.1 hp hne
  have hDs : supporters Φ V σ D ⊆ voters V.votes \ (SX ∪ equivocators V.votes) :=
    fun i hi => ⟨let ⟨_, x, hx, hval, _⟩ := hi; ⟨x, hsupp hx, hval⟩,
      Or.rec (fun hiS => (hsC hiS).elim (Set.disjoint_left.1 hdisj hi) hi.1) hi.1⟩
  have := wt_mono w hDs
  simp only [score]
  omega
/-- The walk of `anc_getHead`, by weight: the head extends `C` if the child towards `C` is the best
one at every block on the way. -/
theorem anc_head {U : Set (Blk sp.n FGP)} (hU : Coherent U) {Φ : Frm sp.n FGP}
    (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ U) (A : ACState sp.n) (t : Time)
    (V : View sp.n) (σ : Int) {dom : Set (Blk sp.n FGP)} (hdom : dom ⊆ Φ.tree)
    (hdomA : ∀ B ∈ dom, ∀ X, Φ.Anc X B → X ∈ dom) {C : Blk sp.n FGP}
    (hviab : C ∈ Φ.viableTree dom ∨ Φ.Anc C Φ.F)
    (hlocks : ∀ L ∈ liveLockBlocks sp A.locks Φ t, Compatible U L C)
    (hbest : ∀ X Cx : Blk sp.n FGP, Cx ∈ Φ.viableTree dom → Cx.parent = some X.root →
      Φ.Anc Cx C →
      IsBest sp (score w Φ V σ)
        {B | B ∈ Φ.viableTree dom ∧ B.parent = some X.root ∧ Eligible w Φ t V σ B} Cx) :
    Φ.Anc C (head w A Φ t (Φ.viableTree dom) V σ) := by
  have hT : Φ.viableTree dom ⊆ Φ.tree := Frame.viableTree_subset.trans hdom
  have hCt : C ∈ Φ.tree := hviab.elim (fun h => hT h) fun h => mem_of_anc h hΦ.rooted.1
  unfold head
  set a := getAnchor sp A Φ t
  have hr := hΦ.rooted.1
  have haS : a ∈ liveLockBlocks sp A.locks Φ t ∪ {Φ.F} := getAnchor_mem_union A t
  have hat : a ∈ Φ.tree := getAnchor_mem hr A t
  have hroot : Φ.Anc a Φ.F → a = Φ.F := fun h =>
    Anc.antisymm hΦ.coherent h (finalized_anc_getAnchor hΦ A t)
  have key : Φ.Anc C a → Φ.Anc C (ghost sp (Φ.viableTree dom) (score w Φ V σ)
      (Eligible w Φ t V σ) Φ.tree.ncard a) := fun h => h.trans (anc_ghost hT _ hat)
  have hcomp : Compatible Φ.tree a C := by
    rcases haS with h | h
    · exact (hlocks a h).imp (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU h.1 · hCt)
        (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hCt · h.1)
    · rw [Set.mem_singleton_iff.1 h]
      exact hviab.imp (fun h => (Frame.mem_viableTree_iff.mp h).2.1) id
  rcases hcomp with haC | hCa
  swap; · exact key hCa
  rcases hviab with hCv | hCf
  swap; · exact key (hroot (haC.trans hCf) ▸ hCf)
  obtain ⟨hCdom, -, W, hWdom, hW, hCW⟩ := Frame.mem_viableTree_iff.mp hCv
  have hfa : Φ.Anc Φ.F a := finalized_anc_getAnchor hΦ A t
  refine anc_ghost_of_best hΦ.coherent hT (hΦ.finite.subset hT) hCt _ haC
    (Set.ncard_le_ncard (fun X hX => hT hX.1) hΦ.finite) fun X haX hXC hne => ?_
  obtain rfl | ⟨Cx, e, hCxC⟩ := Relation.ReflTransGen.cases_head_iff.1 hXC
  · exact absurd rfl hne
  have hCx : Cx ∈ Φ.viableTree dom :=
    Frame.mem_viableTree_iff.mpr
      ⟨hdomA C hCdom Cx hCxC, (hfa.trans haX).tail e, W, hWdom, hW, hCxC.trans hCW⟩
  exact ⟨Cx, hbest X Cx hCx e.2.2 hCxC, hCxC⟩

/-- **The best child carries over to a node with other weights, if it wins by enough.** This is
`AC.isBest_transfer` for two weightings. That lemma asks for equal scores; here a score may differ
by `a` between the two nodes and the total by `b`. Then `C` must lead every eligible rival by more
than `2a` and hold more than half of the total by a margin of `4a + b`. With `a = b = 0` nothing
more is asked than there. -/
theorem isBest_transfer {w' : Fin sp.n → ℕ} {Φp Φy : Frm sp.n FGP} {Tp Ty : Set (Blk sp.n FGP)}
    {Vp Vy : View sp.n} {σ : Int} {tp ty : Time} {X C : Blk sp.n FGP} {a b : ℕ}
    (hsc : ∀ B ∈ Tp, B ∈ Ty → score w' Φy Vy σ B ≤ score w Φp Vp σ B + a ∧
      score w Φp Vp σ B ≤ score w' Φy Vy σ B + a)
    (hvot : wt w' (voters Vy.votes) ≤ wt w (voters Vp.votes) + b)
    (hCy : C ∈ Ty) (hrefl : ∀ B ∈ Ty, B.parent = some X.root → B ∈ Tp)
    (hC : IsBest sp (score w Φp Vp σ)
      {B | B ∈ Tp ∧ B.parent = some X.root ∧ Eligible w Φp tp Vp σ B} C)
    (half : wt w (voters Vp.votes) + 4 * a + b < 2 * score w Φp Vp σ C)
    (lead : a = 0 ∨ ∀ B ∈ Tp, B.parent = some X.root → Eligible w Φp tp Vp σ B → B ≠ C →
      score w Φp Vp σ B + 2 * a < score w Φp Vp σ C) :
    IsBest sp (score w' Φy Vy σ)
      {B | B ∈ Ty ∧ B.parent = some X.root ∧ Eligible w' Φy ty Vy σ B} C := by
  obtain ⟨⟨hCp, hCX, -⟩, hbest⟩ := hC
  have hCs := hsc C hCp hCy
  refine ⟨⟨hCy, hCX, Or.inr (Or.inr (by omega))⟩, fun B hB hBC => ?_⟩
  have hBp := hrefl B hB.1 hB.2.1
  have hBs := hsc B hBp hB.1
  by_cases hel : Eligible w Φp tp Vp σ B
  · rcases lead with rfl | lead
    · have h1 : score w' Φy Vy σ B = score w Φp Vp σ B := by omega
      have h2 : score w' Φy Vy σ C = score w Φp Vp σ C := by omega
      rw [h1, h2]
      exact hbest B ⟨hBp, hB.2.1, hel⟩ hBC
    · exact Or.inl (by have := lead B hBp hB.2.1 hel hBC; omega)
  · have : ¬ wt w (voters Vp.votes) < 2 * score w Φp Vp σ B :=
      fun h => hel (Or.inr (Or.inr h))
    exact Or.inl (by omega)
end Head

/-! ## One slot: a confirmation at one node, the next vote at another -/

section Slot
variable {FGP : Type} {sp : ACParams} {w w' : Fin sp.n → ℕ}

/-- **What the voter needs.** The confirming node counted the votes `CV` from its pool `P`. The
voter's view `V` has every vote of `CV` as support or knows that its signer voted twice (`carry`),
and the confirming node's pool holds every vote of the view, or two of its signer (`held`): this
is delivery within the slot. If the signers of `CV` are a majority of the pool under the *voter's*
weighting, the voter's head extends the confirmed block `C`. -/
theorem weightedHead_extends {U : Set (Blk sp.n FGP)} (hU : Coherent U) {Φ : Frm sp.n FGP}
    (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ U) (A : ACState sp.n) (t : Time) {V : View sp.n} {σ : Int}
    (hsupp : V.support ⊆ V.votes) {dom : Set (Blk sp.n FGP)} (hdom : dom ⊆ Φ.tree)
    (hdomA : ∀ B ∈ dom, ∀ X, Φ.Anc X B → X ∈ dom) {C : Blk sp.n FGP}
    (hviab : C ∈ Φ.viableTree dom ∨ Φ.Anc C Φ.F)
    (hlocks : ∀ L ∈ liveLockBlocks sp A.locks Φ t, Compatible U L C)
    {P CV : Set (Vote sp.n)}
    (once : ∀ v ∈ CV, v ∈ P ∧ ∀ a ∈ P, a.val = v.val → a = v)
    (carry : ∀ v ∈ CV, v.val ∈ supporters Φ V σ C ∪ equivocators V.votes)
    (held : ∀ v ∈ V.votes, ProtocolBlocks.AC.Held Vote.val P v)
    (maj : wt w' (Vote.val '' P) < 2 * wt w' (Vote.val '' CV)) :
    Φ.Anc C (head w' A Φ t (Φ.viableTree dom) V σ) := by
  have hE : Disjoint (Vote.val '' CV) (equivocators V.votes) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨x, hx, y, hy, hxy, hxv, hyv⟩
    obtain ⟨-, hu⟩ := once v hv
    have key : ∀ z ∈ V.votes, z.val = v.val → z = v := fun z hz hzv => by
      rcases held z hz with h | ⟨a, ha, b, hb, hne, h1, h2⟩
      · exact hu z h hzv
      · exact absurd ((hu a ha (h1.trans hzv)).trans (hu b hb (h2.trans hzv)).symm) hne
    exact hxy ((key x hx hxv).trans (key y hy hyv).symm)
  have hP : voters V.votes ⊆ Vote.val '' P := by
    rintro _ ⟨v, hv, rfl⟩
    exact (held v hv).elim (⟨v, ·, rfl⟩) fun ⟨a, ha, _, _, _, h, _⟩ => ⟨a, ha, h⟩
  have hCP : Vote.val '' CV ⊆ Vote.val '' P := Set.image_mono fun v hv => (once v hv).1
  refine anc_head hU hΦ hΦU A t V σ hdom hdomA hviab hlocks fun X Cx hCx hp hCxC =>
    isBest_of_cover hΦ hsupp (Frame.viableTree_subset.trans hdom)
      (SX := Vote.val '' CV) (fun _ ⟨v, hv, e⟩ => e ▸ carry v hv) ?_ hCx hp hCxC
  rw [hE.sdiff_eq_left]
  have h1 := wt_mono w' (Set.sdiff_subset_sdiff hP
    (Set.subset_union_left (s := Vote.val '' CV) (t := equivocators V.votes)))
  have h2 := wt_sdiff_add w' hCP
  omega
/-- **The same in a run.** `x` updates its confirmation of slot `s` at cut `i₀`, and `y` casts its
vote of slot `s + 1` at cut `i`, each honest at its own cut, in a run of the Goldilocks node. `CV`
are the votes that `x` counts for the block `C`. The premises are those of `result_transfer`: the
votes reached `y` (`hcarry`), `C` is viable at the vote, `y`'s live locks are compatible with it,
and the network is synchronous from the slot's start to the vote (`hsync`). For today's node the
run proofs derive `hcarry` from the network rule too (`writer_carry_at`). If `CV` is a majority of
`x`'s pool under `y`'s weighting `w'`, then the head that `y` computes with `w'` extends `C`. -/
theorem run_head_extends {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {proposer : Nat → Fin sp.n} {ini}
    (hrun : AC.Growing.ACRun proposer tr H U ini) {s : Nat} {x y : Fin sp.n} {i₀ i : Nat}
    {C : Blk sp.n FGP} {ℓX ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hx : x ∈ H (tr.time i₀)) (hupd : UpdateAt tr x i₀ s ℓX)
    (hy : y ∈ H (tr.time i)) (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hcarry : CarryAt tr U y i e s (fastCounted sp (tr.state x i₀) ℓX.frame s C))
    (hviab : ViableAtVote ℓ e (s + 1) C)
    (hlocks : ∀ L ∈ liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i), Compatible U L C)
    (hsync : SyncACAt (goldilocksAC sp FGP) H U (sp.ts s) (tr.time i) tr)
    (maj : wt w' (voters {v | v ∈ (tr.state x i₀).pool s}) <
      2 * wt w' {u | ∃ v ∈ fastCounted sp (tr.state x i₀) ℓX.frame s C, v.val = u}) :
    ℓ.frame.Anc C (head w' e.readPoint ℓ.frame (tr.time i)
      (ℓ.frame.viableTree (voteDomain sp e.readPoint ℓ.frame (s + 1)))
      (mergedVoteView sp e.readPoint ℓ.frame (s + 1)) s) := by
  have hd := AC.Growing.writer_merged hrun hx hupd hy hc hs hsync
  have hry := hrun.upTo (hrun.localRun.time_nonneg i)
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hr := hry.localRun
  obtain ⟨hΦ, hΦU⟩ := frameIn_of_call hr hy hc'.1
  have hdomA := voteDomain_anc hr hry.vstart hy hc'
  rw [hs] at hdomA
  have hdom := voteDomain_subset_tree (sp := sp) (A := e.readPoint) (Φ := ℓ.frame) (s := s + 1)
  have hS := AC.Growing.carried_counted_supporters hrun hx hy hupd.1 hc hs .refl hcarry hviab hd
  have hW := merged_voters_subset hr hrun.vstart hy hc' hd
  refine anc_head hr.coherent hΦ hΦU e.readPoint (tr.time i) _ _ hdom hdomA hviab.voteDomain hlocks
    fun X Cx hCx hp hCxC => isBest_of_cover hΦ merged_support_subset (fun _ hB => hdom hB.1)
      (hS.trans Set.subset_union_left) ?_ hCx hp hCxC
  rw [sdiff_eq_left.2 (Set.disjoint_left.2 fun u hu hE => (hS hu).1 hE)]
  set CS := {u | ∃ v ∈ fastCounted sp (tr.state x i₀) ℓX.frame s C, v.val = u}
  set V := mergedVoteView sp e.readPoint ℓ.frame (s + 1)
  have hSV : CS ⊆ voters V.votes := fun u hu =>
    let ⟨_, v, hv, hval, _⟩ := hS hu
    ⟨v, merged_support_subset hv, hval⟩
  have h1 : wt w' (voters V.votes \ (CS ∪ equivocators V.votes)) ≤ wt w' (voters V.votes \ CS) :=
    wt_mono w' (Set.sdiff_subset_sdiff_right Set.subset_union_left)
  have h2 := wt_sdiff_add w' hSV
  have h3 := wt_mono w' hW
  omega
end Slot

/-! ## How closely two weightings must agree -/

section Agreement
variable {V : Type*} [Finite V] {w w' : V → ℕ} {P T : Set V}

/-- Whatever is a majority of the voters `P` under `w` is one under `w'`. -/
def Follows (w w' : V → ℕ) (P : Set V) : Prop := ∀ T, Majority w P T → Majority w' P T

/-- **The condition on weightings.** `w'` follows `w` exactly if no split of the voters is won by
one side under `w` and not won by it under `w'`. -/
theorem follows_iff : Follows w w' P ↔
    ∀ T ⊆ P, wt w (P \ T) < wt w T → wt w' (P \ T) < wt w' T := by
  refine forall_congr' fun T => ⟨fun h hT hw => ?_, fun h ⟨hT, hw⟩ => ⟨hT, ?_⟩⟩
  · have := (h ⟨hT, by have := wt_sdiff_add w hT; omega⟩).2
    have := wt_sdiff_add w' hT
    omega
  · have := h hT (by have := wt_sdiff_add w hT; omega)
    have := wt_sdiff_add w' hT
    omega

/-- **When it fails.** If `w'` does not follow `w`, there is a set of voters that wins
under `w` while the others hold at least as much weight under `w'`. This is arithmetic on one set
of voters. It does not say that a run of a protocol reaches such a split. -/
theorem not_follows (h : ¬ Follows w w' P) :
    ∃ T ⊆ P, wt w (P \ T) < wt w T ∧ wt w' T ≤ wt w' (P \ T) := by
  rw [follows_iff] at h
  push Not at h
  exact h

/-- **Two confirmations need less.** They count a common vote for all pools they may share exactly
if no split is won by opposite sides. -/
theorem meet_iff : (∀ T T', Majority w P T → Majority w' P T' → (T ∩ T').Nonempty) ↔
    ∀ T ⊆ P, wt w (P \ T) < wt w T → wt w' (P \ T) ≤ wt w' T := by
  constructor
  · intro h T hT hw
    by_contra! hw'
    have h1 := wt_sdiff_add w hT
    have h2 := wt_sdiff_add w' hT
    obtain ⟨v, hv, hv'⟩ := h T (P \ T) ⟨hT, by omega⟩ ⟨Set.sdiff_subset, by omega⟩
    exact hv'.2 hv
  · rintro h T T' ⟨hT, hm⟩ ⟨hT', hm'⟩
    by_contra hn
    have hd : T' ⊆ P \ T := fun v hv => ⟨hT' hv, fun hvT => hn ⟨v, hvT, hv⟩⟩
    have h1 := h T hT (by have := wt_sdiff_add w hT; omega)
    have h2 := wt_mono w' hd
    have h3 := wt_sdiff_add w' hT
    omega

/-- A margin is enough, but more than needed: the confirming node's majority wins by more than the
total difference of the two weightings on the voters. The voter needs no margin. -/
theorem margin_follows (hT : T ⊆ P) {a b : ℕ} (up : wt w T ≤ wt w' T + a)
    (down : wt w' (P \ T) ≤ wt w (P \ T) + b) (h : wt w P + (a + b) < 2 * wt w T) :
    Majority w' P T := by
  have h1 := wt_sdiff_add w hT
  have h2 := wt_sdiff_add w' hT
  exact ⟨hT, by omega⟩

/-! ## A rule that one node can follow alone -/

/-- A majority under every weighting in `S`. -/
def Robust (S : Set (V → ℕ)) (P T : Set V) : Prop := ∀ w ∈ S, Majority w P T

/-- What is confirmed under every weighting in `S` is a majority for each voter whose weighting is
in `S`. -/
theorem robust_follows {S : Set (V → ℕ)} (h : Robust S P T) (hw : w' ∈ S) : Majority w' P T :=
  h w' hw

/-- Two nodes that check sets with one weighting in common never confirm disjoint sets of
voters. -/
theorem robust_meet {S S' : Set (V → ℕ)} {T' : Set V} (h : Robust S P T) (h' : Robust S' P T')
    (common : (S ∩ S').Nonempty) : (T ∩ T').Nonempty := by
  obtain ⟨u, hu, hu'⟩ := common
  obtain ⟨hT, hm⟩ := h u hu
  exact meet_iff.2 (fun _ _ h => h.le) T T' ⟨hT, hm⟩ (h' u hu')

/-- If every honest voter `J` votes for the block and outweighs the faulty voters `F` under every
weighting in `S`, the stricter rule still confirms it. -/
theorem robust_live {S : Set (V → ℕ)} {J F : Set V} (hJ : J ⊆ T) (hT : T ⊆ P) (hP : P ⊆ J ∪ F)
    (h : ∀ w ∈ S, wt w F < wt w J) : Robust S P T := fun w hw => by
  have h1 := wt_mono w hP
  have h2 := wt_union_le w J F
  have h3 := wt_mono w hJ
  have := h w hw
  exact ⟨hT, by omega⟩

/-- **From the next slot on, no agreement is needed.** Once all honest voters `J` vote above the
block, they are a majority for each node under whose own weighting they outweigh the faulty. -/
theorem later_slot {J F : Set V} (hJ : J ⊆ P) (hP : P ⊆ J ∪ F) (h : wt w' F < wt w' J) :
    Majority w' P J :=
  robust_live (S := {w'}) subset_rfl hJ hP (by simpa using h) w' rfl
end Agreement

/-! ## The case of two weightings one step apart -/

/-- A node that counts slot votes with step `d` checks the steps `d` and `d - 1`. A voter that is
at the same step or one behind is covered, and two confirming nodes at most one step apart check
one step in common. -/
def lastTwo {V : Type*} (W : ℕ → V → ℕ) (d : ℕ) : Set (V → ℕ) := {W d, W (d - 1)}

theorem lastTwo_covers {V : Type*} {W : ℕ → V → ℕ} {d e : ℕ} (h1 : e ≤ d) (h2 : d ≤ e + 1) :
    W e ∈ lastTwo W d := by
  obtain rfl | rfl : e = d ∨ d = e + 1 := by omega
  · exact .inl rfl
  · exact .inr rfl

theorem lastTwo_common {V : Type*} {W : ℕ → V → ℕ} {d e : ℕ} (h1 : e ≤ d) (h2 : d ≤ e + 1) :
    (lastTwo W d ∩ lastTwo W e).Nonempty :=
  ⟨W e, lastTwo_covers h1 h2, .inl rfl⟩

/-- Checking one weighting, as a plain majority does, is not enough: the same votes, no faulty
voter, and one seat of difference at two validators. -/
theorem plain_conflict : ∃ w w' : Fin 4 → ℕ, ∃ A B : Finset (Fin 4), Disjoint A B ∧
    (∑ v, w v) < 2 * ∑ v ∈ A, w v ∧ (∑ v, w' v) < 2 * ∑ v ∈ B, w' v :=
  ⟨![2, 1, 1, 1], ![1, 1, 2, 1], {0, 1}, {2, 3}, by decide, by decide, by decide⟩

end Consensus.Goldilocks.Test.Weights
end
