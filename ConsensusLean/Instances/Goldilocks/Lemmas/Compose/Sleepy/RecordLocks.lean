module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Goldilocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Joint provenance of the AC record and locks

`call_steps` lists the changes that one AC call makes to the record and the locks (`RecordStep`):
`unlock`, an optimistic check that selects, the update. A property of the record and of each lock
(`Good`) that holds of each selection passes through a call (`Good.steps`). The cut induction
(`good_state`) uses the selected execution law and explicit frame geometry. It needs no cache
budget, sleepy invariant or arming conclusion. -/

namespace Consensus.Goldilocks.Compose.RecordLocks

open AC (ACParams Vote Payload)

variable {sp : ACParams}

/-- The record satisfies `R` and every stored lock `G`. -/
def Good (R : Nat → Prop) (G : AC.Lock → Prop) (A : AC.ACState sp.n) : Prop :=
  R A.latestConfirmed ∧ ∀ l ∈ A.locks, G l

theorem good_iff {R : Nat → Prop} {G : AC.Lock → Prop} {A : AC.ACState sp.n} :
    Good R G A ↔ R A.latestConfirmed ∧ ∀ l ∈ A.locks, G l := by rfl

/-- `G` is closed under moving a lock back in the frame, keeping its slot. -/
def Down {FGP : Type} (Φ : AC.Frm sp.n FGP) (G : AC.Lock → Prop) : Prop :=
  ∀ l l' : AC.Lock, l'.slot = l.slot → ∀ B ∈ Φ.tree, B.root = l.block → ∀ B' ∈ Φ.tree,
    B'.root = l'.block → Φ.Anc B' B → G l → G l'

theorem down_iff {FGP : Type} {Φ : AC.Frm sp.n FGP} {G : AC.Lock → Prop} :
    Down Φ G ↔ ∀ l l' : AC.Lock, l'.slot = l.slot →
      ∀ B ∈ Φ.tree, B.root = l.block → ∀ B' ∈ Φ.tree,
        B'.root = l'.block → Φ.Anc B' B → G l → G l' := by rfl

section Handlers

variable {FGP : Type} {R : Nat → Prop} {G : AC.Lock → Prop} {Φ : AC.Frm sp.n FGP} {t : Time}
  {Res Opt : AC.Blk sp.n FGP → Prop} {A A' : AC.ACState sp.n}

/-- One change that a call at the frame `Φ` and time `t` makes to the record and the locks: none, or
of the locks by `unlock` only; an optimistic check that selects `B`, with `Opt B`; the update of the
previous slot with the result `C`, with `Res C`. -/
inductive RecordStep (Φ : AC.Frm sp.n FGP) (t : Time) (Res Opt : AC.Blk sp.n FGP → Prop) :
    AC.ACState sp.n → AC.ACState sp.n → Prop
  | keep {A A' : AC.ACState sp.n} (hr : A'.latestConfirmed = A.latestConfirmed)
      (hl : A'.locks = A.locks ∨
        ∃ V, A'.locks = AC.unlock sp A.locks Φ t ((sp.slot t : Int) - 1) V) :
      RecordStep Φ t Res Opt A A'
  | optimistic {A : AC.ACState sp.n} {B : AC.Blk sp.n FGP}
      (hs : AC.optimisticSelect sp A Φ t = some B) (hB : Opt B) :
      RecordStep Φ t Res Opt A (AC.optimisticConfirmation sp A Φ t)
  | update {A : AC.ACState sp.n} {C : AC.Blk sp.n FGP}
      (hC : AC.getConfirmation sp A Φ (sp.slot t - 1) = some C) (hR : Res C) :
      RecordStep Φ t Res Opt A (AC.updateConfirmation sp A Φ t (sp.slot t - 1))

/-- An optimistic check after a receipt that keeps the record and the locks. -/
private theorem optimistic_steps {A₁ : AC.ACState sp.n}
    (hr : A₁.latestConfirmed = A.latestConfirmed) (hl : A₁.locks = A.locks)
    (h : ∀ B, AC.optimisticSelect sp A₁ Φ t = some B → Opt B) :
    Relation.ReflTransGen (RecordStep Φ t Res Opt) A (AC.optimisticConfirmation sp A₁ Φ t) := by
  rcases hs : AC.optimisticSelect sp A₁ Φ t with _ | B
  · exact .single (.keep ((AC.optimisticConfirmation_latestConfirmed_of_none hs).trans hr)
      (.inl ((AC.optimisticConfirmation_locks_of_none hs).trans hl)))
  · exact (Relation.ReflTransGen.single (.keep hr (.inl hl))).tail (.optimistic hs (h B hs))

private theorem admitVote_latestConfirmed (A : AC.ACState sp.n) (t : Time) (v : Vote sp.n) :
    (AC.admitVote sp A t v).latestConfirmed = A.latestConfirmed := by
  rw [AC.admitVote_state]

/-- `try_vote` changes the record and the locks by `unlock` and by its votes' optimistic checks. -/
theorem tryVote_steps (x : Fin sp.n)
    (h : ∀ e ∈ (AC.tryVote sp x A Φ t).2, ∀ B,
      AC.optimisticSelect sp (AC.admitVote sp e.readPoint t e.msg) Φ t = some B → Opt B) :
    Relation.ReflTransGen (RecordStep Φ t Res Opt) A (AC.tryVote sp x A Φ t).1 := by
  have hp {L} (hL : L = AC.unlock sp A.locks Φ t ((sp.slot t : Int) - 1)
      (AC.mergedVoteView sp A Φ (sp.slot t))) :
      RecordStep Φ t Res Opt A (AC.votePoint sp L A (sp.slot t)) := by
    refine .keep (AC.votePoint_latestConfirmed _ _ _) ?_
    rw [AC.votePoint_locks]
    split
    exacts [.inr ⟨_, hL⟩, .inl rfl]
  revert h
  refine AC.tryVote_ind (P := fun r => (∀ e ∈ r.2, ∀ B,
    AC.optimisticSelect sp (AC.admitVote sp e.readPoint t e.msg) Φ t = some B → Opt B) →
      Relation.ReflTransGen (RecordStep Φ t Res Opt) A r.1) (fun _ => .refl)
    (fun _ hL _ _ _ => .single (hp hL)) fun _ hL _ _ h => ?_
  simp only [List.mem_singleton, forall_eq, AC.ownVote_readPoint] at h
  exact .head (hp hL) (optimistic_steps (admitVote_latestConfirmed _ _ _)
    (AC.admitVote_locks_eq _ _ _) h)

/-- **The record and lock changes of a call**: `RecordStep`s whose optimistic selections and
result are those of the call's events. -/
theorem call_steps {tr : AC.GTrace sp FGP} {x : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (AC.goldilocksAC sp FGP)} (hc : tr.CallAt x i ℓ) (hΦ : FrameOK ℓ.frame)
    (ht : 0 ≤ tr.time i) (hstep : (AC.goldilocksAC sp FGP).step x (tr.state x i) ℓ.frame
      (tr.time i) ℓ.call = (tr.post i, ℓ.emits)) :
    Relation.ReflTransGen (RecordStep ℓ.frame (tr.time i)
        (fun C => ∃ CV, AC.ResultAt tr x i (sp.slot (tr.time i) - 1) C CV)
        (fun C => ∃ CV, AC.OptimisticLockAt tr x i (sp.slot (tr.time i)) C CV))
      (tr.state x i) (tr.post i) := by
  have opt : ∀ A₀, AC.OptimisticPoint tr x i ℓ A₀ → ∀ B,
      AC.optimisticSelect sp A₀ ℓ.frame (tr.time i) = some B →
      ∃ CV, AC.OptimisticLockAt tr x i (sp.slot (tr.time i)) B CV :=
    fun A₀ hpt B hs => ⟨_, ℓ, A₀, hpt, rfl, hs, rfl⟩
  have hpost := congrArg Prod.fst hstep
  have hem := congrArg Prod.snd hstep
  dsimp only at hpost hem
  have emit := fun e he => opt _ ⟨hc, Or.inr (Or.inr ⟨e, he, rfl⟩)⟩
  rw [← hem] at emit
  rw [← hpost]
  cases hcall : ℓ.call with
  | tick =>
    rw [hcall] at emit
    change ∀ e ∈ (AC.acOnTick sp x _ _ _).2, _ at emit
    change Relation.ReflTransGen _ _ (AC.acOnTick sp x _ _ _).1
    unfold AC.acOnTick at emit ⊢
    dsimp only at emit ⊢
    split_ifs at emit ⊢ with hj hu hv hv
    · linarith [hu.1.symm.trans hv, sp.toParams.hΔ]
    · rcases hC : AC.getConfirmation sp (tr.state x i) ℓ.frame (sp.slot (tr.time i) - 1) with _ | C
      · exact .single (.keep (AC.updateConfirmation_latestConfirmed_of_none hC)
          (.inl (AC.updateConfirmation_locks_of_none hC)))
      · refine .single (.update hC ⟨_, ℓ, ⟨hc, hcall, ?_, hj⟩, hC, rfl⟩)
        conv_lhs => rw [hu.1]
        simp only [ACParams.ts]
        push_cast [Nat.cast_sub hu.2]
        ring
    · exact tryVote_steps x emit
    · exact .refl
    · exact .refl
  | proposal => exact .single (.keep (congrArg _ (AC.acProposal_state sp _ _ _))
      (.inl (congrArg _ (AC.acProposal_state sp _ _ _))))
  | toFG => exact .single (.keep (congrArg _ (AC.acToFG_state _ _ _))
      (.inl (congrArg _ (AC.acToFG_state _ _ _))))
  | message m =>
    rw [hcall] at emit
    exact (optimistic_steps (admitVote_latestConfirmed _ _ _) (AC.admitVote_locks_eq _ _ _)
      (opt _ ⟨hc, Or.inl ⟨m, hcall, rfl⟩⟩)).trans (tryVote_steps x emit)
  | block B =>
    rw [hcall] at emit
    exact (optimistic_steps (A := tr.state x i) (A₁ := AC.blockReceipt sp _ _ B) rfl
      (AC.blockReceipt_locks _ _ _)
      (opt _ ⟨hc, Or.inr (Or.inl ⟨B, hcall, rfl⟩)⟩)).trans (tryVote_steps x emit)
  | restart =>
    obtain ⟨-, hl, hr, -⟩ := AC.restart_state sp _ x (tr.state x i) ℓ.frame (tr.time i) hΦ ht
    exact .single (.keep hr (.inl hl))

/-- `Good` is kept by the changes of a call when each selection satisfies `R` and its locks `G`. -/
theorem Good.steps (hΦ : FrameOK Φ) (hD : Down Φ G) (h : Good R G A)
    (hs : Relation.ReflTransGen (RecordStep Φ t Res Opt) A A')
    (hopt : ∀ B ∈ Φ.tree, Opt B → R B.root ∧ ∀ e, G ⟨B.root, sp.slot t, true, e⟩)
    (hres : ∀ C ∈ Φ.tree, Res C →
      R C.root ∧ ∀ D ∈ Φ.tree, Φ.Anc D C → ∀ f e, G ⟨D.root, sp.slot t - 1, f, e⟩) :
    Good R G A' := by
  have back {L L' : Set AC.Lock} (hm : AC.MovesBack sp Φ L L') (h : ∀ l ∈ L, G l) :
      ∀ l ∈ L', G l := fun l' hl' =>
    have ⟨l, hl, hs, _, _, B, hB, hBr, B', hB', hB'r, hA⟩ := hm l' hl'
    down_iff.1 hD l l' hs B hB hBr B' hB' hB'r hA (h l hl)
  have add {L : Set AC.Lock} {s : Nat} {N : Set (Nat × Bool × Nat)} (h : ∀ l ∈ L, G l)
      (hN : ∀ p ∈ N, G ⟨p.1, s, p.2.1, p.2.2⟩) : ∀ l ∈ AC.addLocks sp L Φ t s N, G l :=
    back ((AC.locks_move_back sp FGP Φ L t hΦ).2.1 s N) (by
      rintro l (hl | ⟨p, hp, rfl⟩)
      exacts [h l hl, hN p hp])
  induction hs with
  | refl => exact h
  | @tail A₁ _ _ hstep ih =>
    rw [good_iff] at ih ⊢
    cases hstep with
    | keep hr hl =>
      refine ⟨hr ▸ ih.1, ?_⟩
      rcases hl with hl | ⟨V, hl⟩ <;> rw [hl]
      exacts [ih.2, back ((AC.locks_move_back sp FGP Φ _ t hΦ).2.2 _ V) ih.2]
    | @optimistic B hs hB =>
      obtain ⟨hR, hG⟩ := hopt B (AC.optimisticSelect_mem_tree hs) hB
      rw [AC.optimisticConfirmation_latestConfirmed_of_some hs,
        AC.optimisticConfirmation_locks_of_some hs]
      refine ⟨?_, add ih.2 (by rintro p rfl; exact hG _)⟩
      rcases AC.updateLatestConfirmed_mem (sp := sp) A₁ Φ B with hr | hr <;> rw [hr]
      exacts [ih.1, hR]
    | @update C hC hRes =>
      obtain ⟨hR, hG⟩ := hres C (AC.deepest_mem hC).1.1 hRes
      rw [AC.updateConfirmation_locks_of_some hC]
      refine ⟨?_, add ih.2 ?_⟩
      · by_cases hv : AC.conflictsWithLock sp A₁.locks Φ t C
        · rw [AC.updateConfirmation_latestConfirmed_of_veto hC hv]; exact ih.1
        rw [AC.updateConfirmation_latestConfirmed_of_some hC hv]
        rcases AC.updateLatestConfirmed_mem (sp := sp) A₁ Φ C with hr | hr <;> rw [hr]
        exacts [ih.1, hR]
      · intro p hp
        rcases AC.mem_newLocks.1 hp with ⟨D, hd, rfl⟩ | ⟨D, hd, rfl⟩ <;>
          exact hG D (AC.deepest_mem hd).1.1.1.1 (AC.deepest_mem hd).1.1.1.2.2 _ _

end Handlers

variable {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- The record names genesis or an origin strictly before the current cut. -/
def RecOK (tr : GoldilocksTrace sp) (H : Set (Fin sp.n))
    (T : Set (AC.Blk sp.n (List (FG.Att sp.n)))) (i : Nat) (r : Nat) : Prop :=
  ∃ C ∈ T, C.root = r ∧ (C.root = sp.genesisRoot ∨ ∃ s, OriginBefore tr H C s i)

theorem recOK_iff {T : Set (AC.Blk sp.n (List (FG.Att sp.n)))} {i r : Nat} :
    RecOK tr H T i r ↔
      ∃ C ∈ T, C.root = r ∧ (C.root = sp.genesisRoot ∨ ∃ s, OriginBefore tr H C s i) := by rfl

/-- Each stored lock is below an origin of its slot strictly before the current cut. -/
def LockOK (tr : GoldilocksTrace sp) (H : Set (Fin sp.n))
    (T : Set (AC.Blk sp.n (List (FG.Att sp.n)))) (i : Nat) (l : AC.Lock) : Prop :=
  ∃ L ∈ T, L.root = l.block ∧ ∃ C, OriginBefore tr H C l.slot i ∧ Anc (tr.HonestBlocks H) L C

theorem lockOK_iff {T : Set (AC.Blk sp.n (List (FG.Att sp.n)))} {i : Nat} {l : AC.Lock} :
    LockOK tr H T i l ↔ ∃ L ∈ T, L.root = l.block ∧
      ∃ C, OriginBefore tr H C l.slot i ∧ Anc (tr.HonestBlocks H) L C := by rfl

private theorem good_mono {T T' : Set (AC.Blk sp.n (List (FG.Att sp.n)))} {i i' : Nat}
    {A : AC.ACState sp.n} (h : Good (RecOK tr H T i) (LockOK tr H T i) A) (hT : T ⊆ T')
    (hi : i ≤ i') : Good (RecOK tr H T' i') (LockOK tr H T' i') A := by
  rw [good_iff, recOK_iff] at h
  obtain ⟨⟨C, hC, h1, h2⟩, hl⟩ := h
  have hmono : ∀ {C s}, OriginBefore tr H C s i → OriginBefore tr H C s i' := fun hs => by
    obtain ⟨x, hx, k, hk, CV, hO⟩ := originBefore_iff.1 hs
    exact originBefore_iff.2 ⟨x, hx, k, hk.trans_le hi, CV, hO⟩
  refine good_iff.2 ⟨recOK_iff.2
    ⟨C, hT hC, h1, h2.imp_right fun ⟨s, hs⟩ => ⟨s, hmono hs⟩⟩, fun l hl' => ?_⟩
  obtain ⟨L, hL, hLr, C, hC, hLC⟩ := lockOK_iff.1 (hl l hl')
  exact lockOK_iff.2 ⟨L, hT hL, hLr, C, hmono hC, hLC⟩

private theorem down_lockOK {T : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    {Φ : AC.Frm sp.n (List (FG.Att sp.n))} (hU : Coherent (tr.HonestBlocks H))
    (hTU : T ⊆ tr.HonestBlocks H) (hΦT : Φ.tree ⊆ T) (i : Nat) : Down Φ (LockOK tr H T i) := by
  rw [down_iff]
  intro l l' hs B hB hBr B' hB' hB'r hA hl
  obtain ⟨L, hL, hLr, C, hC, hLC⟩ := lockOK_iff.1 hl
  obtain rfl : B = L := hU.1 (hTU (hΦT hB)) (hTU hL) (hBr.trans hLr.symm)
  exact lockOK_iff.2 ⟨B', hΦT hB', hB'r, C, hs ▸ hC, (hA.mono (hΦT.trans hTU)).trans hLC⟩

variable {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}

private theorem good_acCall
    (hrun : GoldilocksRunWith law labels proposer dg H tr ini ownOrigin)
    (hU : Coherent (tr.HonestBlocks H)) {y : Fin sp.n} (hy : y ∈ H)
    {i : Nat} {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.CallAt y i (.ac ℓ))
    (hΦ : FrameOK ℓ.frame)
    (h : Good (RecOK tr H (tr.state y i).fg.tree (i + 1))
      (LockOK tr H (tr.state y i).fg.tree (i + 1)) (tr.state y i).ac) :
    Good (RecOK tr H (tr.state y i).fg.tree (i + 1))
      (LockOK tr H (tr.state y i).fg.tree (i + 1)) (tr.post i).ac := by
  obtain ⟨hfr, hstep, -, -⟩ := hrun.cutLaw y hy i _ hc
  have hΦT : ℓ.frame.tree ⊆ (tr.state y i).fg.tree := by
    rw [hfr]
    exact fun X hX => hX.1
  have hTU : (tr.state y i).fg.tree ⊆ tr.HonestBlocks H := fun X hX => ⟨y, hy, i, hX⟩
  have hD := down_lockOK hU hTU hΦT (i + 1)
  have hps : tr.projAC.state y i = (tr.state y i).ac :=
    projAC_stateWith hrun.toLocalRun hy i
  have hs := call_steps (projAC_callAt.2 hc) hΦ (hrun.time_nonneg i) (hps.symm ▸ hstep)
  rw [hps] at hs
  have origin : ∀ C s CV, AC.ResultAt tr.projAC y i s C CV ∨
      AC.OptimisticLockAt tr.projAC y i s C CV → OriginBefore tr H C s (i + 1) :=
    fun C s CV h => originBefore_iff.2 ⟨y, hy, i, Nat.lt_succ_self i, CV, h⟩
  refine h.steps hΦ hD hs (fun B hB ⟨CV, hO⟩ => ?_) fun C hC ⟨CV, hR⟩ => ?_
  · have hOb := origin B _ CV (Or.inr hO)
    exact ⟨recOK_iff.2 ⟨B, hΦT hB, rfl, Or.inr ⟨_, hOb⟩⟩,
      fun _ => lockOK_iff.2 ⟨B, hΦT hB, rfl, B, hOb, .refl⟩⟩
  · have hOb := origin C _ CV (Or.inl hR)
    exact ⟨recOK_iff.2 ⟨C, hΦT hC, rfl, Or.inr ⟨_, hOb⟩⟩, fun D hD hDC _ _ =>
      lockOK_iff.2 ⟨D, hΦT hD, rfl, C, hOb, hDC.mono (hΦT.trans hTU)⟩⟩

/-- FG calls preserve the AC component for every selected block handler. -/
theorem ac_of_fg (hrun : GoldilocksRunWith law labels proposer dg H tr ini ownOrigin)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : FGLabel sp.toParams (Payload sp.n)} (hc : tr.CallAt y i (.fg ℓ)) :
    (tr.post i).ac = (tr.state y i).ac := by
  have hlaw := hrun.cutLaw y hy i _ hc
  cases ℓ with
  | block B acc =>
    cases acc
    · rw [hlaw.2]
    · exact hlaw.2.2.1
  | attestation a => exact hlaw.2.1
  | attest C s =>
    cases s
    · rw [hlaw.2]
    · exact hlaw.2.2

/-- One shared cut induction produces the record and lock provenance together.
Only frames before `bound` and genesis at initialization are required. -/
theorem good_state (hrun : GoldilocksRunWith law labels proposer dg H tr ini ownOrigin)
    (hU : Coherent (tr.HonestBlocks H)) {bound : Nat}
    (hframe : ∀ y ∈ H, ∀ k < bound, FrameOK (Node.frame (tr.state y k)))
    (hgen : ∀ y ∈ H,
      sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈ (tr.state y 0).fg.tree)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} (hi : i ≤ bound) :
    Good (RecOK tr H (tr.state y i).fg.tree i) (LockOK tr H (tr.state y i).fg.tree i)
      (tr.state y i).ac := by
  induction i with
  | zero =>
    have h0 : tr.state y 0 = Node.initWith _ (ini y) := hrun.init y hy
    obtain ⟨m, hm⟩ := AC.voteStart_iff.1 (hrun.vstart y)
    refine good_iff.2 ⟨recOK_iff.2 ⟨_, hgen y hy, ?_, Or.inl rfl⟩, ?_⟩
    · rw [h0, hm]
      rfl
    · rw [h0, hm]
      exact fun l hl => absurd hl (Set.notMem_empty l)
  | succ i ih =>
    have ih' := good_mono (ih (by omega))
      (tree_monoWith hrun.toLocalRun hy (Nat.le_succ i)) (Nat.le_succ i)
    by_cases hc : ∃ c, tr.CallAt y i c
    · obtain ⟨c, hc⟩ := hc
      rw [tr.state_succ_of_call hc] at ih' ⊢
      cases c with
      | ac ℓ =>
        have hfg := (hrun.cutLaw y hy i _ hc).2.2.1
        rw [hfg] at ih' ⊢
        exact good_acCall hrun hU hy hc
          ((hrun.cutLaw y hy i _ hc).1 ▸ hframe y hy i (by omega)) ih'
      | fg ℓ =>
        rw [ac_of_fg hrun hy hc]
        exact ih'
    · rw [tr.state_succ_of_not fun c hc' => hc ⟨c, hc'⟩] at ih' ⊢
      exact ih'

end Consensus.Goldilocks.Compose.RecordLocks
end
