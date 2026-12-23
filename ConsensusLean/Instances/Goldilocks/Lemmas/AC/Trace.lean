module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Invariant
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Locks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Events
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.VoteBranch
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Restart

public section

/-! # Goldilocks AC traces: reachability and one node's life (F.1 (c), A0.7, A0.8)

The AC trace contract gives reachable states; and, over an AC trace, a joined node has been
awake with no restart since the previous slot, erased no recent vote at its restarts, and casts
one vote per slot. -/

namespace Consensus.Goldilocks

/-- AC service from an inclusive source-time lower bound through a recipient-deadline cutoff. -/
structure SyncACWindowBefore {P : Params} {FGP : Type} {A : ACInterface P FGP}
    (H : Set (Fin P.n)) (U : Set A.Blk) (a b : Time) (ac : ACTrace A) : Prop where
  /-- Message processing keeps the source lower bound and strict service deadline. -/
  message : ∀ x ∈ H, ∀ i m, ac.SendOrAdmit x i m → a ≤ ac.time i →
    ∀ y ∈ H, ∀ j ℓ, ac.CallAt y j ℓ → ac.deadline y j (ac.time i) ≤ b →
      ac.deadline y j (ac.time i) ≤ ac.time j →
      ∃ k ≤ j, ac.time i ≤ ac.time k ∧ ac.ProcessAt y k m ∧
        ac.time k < ac.deadline y k (ac.time i)
  /-- Acceptance relay retains the receiver's finalized-ancestor condition. -/
  relay : ∀ x ∈ H, ∀ i B, ac.AcceptAt x i B → a ≤ ac.time i →
    ∀ y ∈ H, ∀ j ℓ, ac.CallAt y j ℓ → ac.deadline y j (ac.time i) ≤ b →
      ac.deadline y j (ac.time i) ≤ ac.time j → Anc U ℓ.frame.F B →
      ∃ k ≤ j, ac.AcceptAt y k B ∧ ac.time k < ac.deadline y k (ac.time i)

/-- Old honest acceptances are caught up strictly before `a + κ`, as observed at calls
from that endpoint through `b`. This does not assert acceptance after the observation cutoff. -/
structure CatchACWindowBefore {P : Params} {FGP : Type} {A : ACInterface P FGP}
    (ac : ACTrace A) (H : Set (Fin P.n)) (U : Set A.Blk) (a κ b : Time) : Prop where
  /-- The receiver must extend its finalized block; the returned acceptance is an actual cut. -/
  relay : ∀ x ∈ H, ∀ i B, ac.AcceptAt x i B → ac.time i < a →
    ∀ y ∈ H, ∀ j ℓ, ac.CallAt y j ℓ → a + κ ≤ ac.time j → ac.time j ≤ b →
      Anc U ℓ.frame.F B → ∃ k ≤ j, ac.AcceptAt y k B ∧ ac.time k < a + κ

namespace ACTrace

variable {P : Params} {FGP : Type} {A : ACInterface P FGP} (tr : ACTrace A)

/-- After a call of `y`, its state is the call's post-state. -/
private theorem state_succ_of_call {y : Fin P.n} {i : Nat} {ℓ : ACLabel A}
    (hc : tr.CallAt y i ℓ) : tr.state y (i + 1) = tr.post i := by
  simp [Trace.state, hc.1, hc.2]

/-- A cut that is no call of `y` keeps the state of `y`. -/
private theorem state_succ_of_not {y : Fin P.n} {i : Nat} (h : ∀ ℓ, ¬ tr.CallAt y i ℓ) :
    tr.state y (i + 1) = tr.state y i := by
  rw [Trace.state, ite_eq_right fun hc =>
    (Option.ne_none_iff_exists'.1 hc.2).elim fun ℓ hℓ => h ℓ ⟨hc.1, hℓ⟩]

/-- Before any call of `y`, its state is its initial state. -/
theorem state_of_noCall {y : Fin P.n} {i : Nat} (h : tr.NoCallBetween y 0 i) :
    tr.state y i = tr.init y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [tr.state_succ_of_not (h i (Nat.zero_le _) (Nat.lt_succ_self _))]
    exact ih fun k h0 hk => h k h0 (Nat.lt_succ_of_lt hk)

/-- After a call of `y` at `j` and no call of `y` in `(j, i)`, its state is that call's
post-state. -/
theorem state_of_lastCall {y : Fin P.n} {j i : Nat} {ℓ : ACLabel A} (hc : tr.CallAt y j ℓ)
    (hji : j < i) (h : tr.NoCallBetween y (j + 1) i) : tr.state y i = tr.post j := by
  induction i, Nat.succ_le_of_lt hji using Nat.le_induction with
  | base => exact tr.state_succ_of_call hc
  | succ i hi ih =>
    rw [tr.state_succ_of_not (h i hi (Nat.lt_succ_self _))]
    exact ih hi fun k hk hk' => h k hk (Nat.lt_succ_of_lt hk')

/-- Before cut `i`, `y` made no call, or a last call at some `j < i`. -/
theorem noCall_or_lastCall (y : Fin P.n) (i : Nat) :
    tr.NoCallBetween y 0 i ∨
      ∃ j < i, ∃ ℓ, tr.CallAt y j ℓ ∧ tr.NoCallBetween y (j + 1) i := by
  induction i with
  | zero => exact Or.inl fun k _ hk => absurd hk (Nat.not_lt_zero k)
  | succ i ih =>
    by_cases hc : ∃ ℓ, tr.CallAt y i ℓ
    · obtain ⟨ℓ, hℓ⟩ := hc
      exact Or.inr ⟨i, Nat.lt_succ_self _, ℓ, hℓ, fun k hk hk' => absurd hk' (by omega)⟩
    have ext (a : Nat) (ha : tr.NoCallBetween y a i) : tr.NoCallBetween y a (i + 1) :=
      fun k hak hk => (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (ha k hak) fun h => h ▸ not_exists.1 hc
    exact ih.imp (ext 0) fun ⟨j, hj, ℓ, hℓ, h⟩ =>
      ⟨j, Nat.lt_succ_of_lt hj, ℓ, hℓ, ext (j + 1) h⟩

end ACTrace

section LocalRun

variable {P : Params} {FGP : Type} {A : ACInterface P FGP} {H : Set (Fin P.n)} {U : Set A.Blk}
  {tr : ACTrace A} {ini : Fin P.n → A.State}

/-- An honest node's call runs the AC on the node's state before the cut. -/
private theorem exec_of_callAt (h : ACLocalRun A H U tr ini) {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel A} (hc : tr.CallAt y i ℓ) :
    A.step y (tr.state y i) ℓ.frame (tr.time i) ℓ.call = (tr.post i, ℓ.emits) := by
  obtain ⟨rfl, hℓ⟩ := hc
  exact h.exec i ℓ hℓ hy

/-- An honest node's call obeys the call law from some frame. -/
private theorem callOK_of_callAt (h : ACLocalRun A H U tr ini) {y : Fin P.n} (hy : y ∈ H)
    {i : Nat} {ℓ : ACLabel A} (hc : tr.CallAt y i ℓ) :
    ∃ Φ, A.CallOK U Φ (tr.time i) ℓ.call ℓ.frame := by
  rcases h.frameLaw y hy i ℓ hc with ⟨-, Φ, -, -, hok⟩ | ⟨j, ℓ', -, -, -, hok⟩ <;> exact ⟨_, hok⟩

end LocalRun

/-- The AC trace contract from the starts `ini` gives the states reachable from each start. -/
theorem localRun_reachable {P : Params} {FGP : Type} {A : ACInterface P FGP}
    {H : Set (Fin P.n)} {U : Set A.Blk} {tr : ACTrace A} {ini : Fin P.n → A.State}
    (h : ACLocalRun A H U tr ini) :
    ∀ y ∈ H, ∀ i ℓ, tr.CallAt y i ℓ → A.ReachableAtFrom (ini y) y U (tr.post i) ℓ.frame
      (tr.time i) := by
  intro y hy i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro ℓ hc
    rw [show tr.post i = _ from (congrArg Prod.fst (exec_of_callAt h hy hc)).symm]
    rcases h.frameLaw y hy i ℓ hc with ⟨hnone, Φ₀, hinit, hin, hok⟩ | ⟨j, ℓ', hj, hc', hnb, hok⟩
    · rw [tr.state_of_noCall hnone, h.init y hy]
      exact .step ℓ.call (.init Φ₀ hinit hin) (h.time_nonneg i) hok
    · rw [tr.state_of_lastCall hc' hj hnb]
      exact .step ℓ.call (ih j hj ℓ' hc') (h.time_mono hj.le) hok

end Consensus.Goldilocks

namespace Consensus.Goldilocks.AC

variable (sp : ACParams) {FGP : Type}
variable {ini : Fin sp.n → ACState sp.n}

/-- An empty pair of declared vote lists satisfies the payload checks. -/
theorem validPayload_of_nil {n : Nat} {FGP : Type} {B : Blk n FGP} (h : B.acPayload = ([], [])) :
    validPayload B := by
  simp [validPayload, declaredHeadVotes, declaredSupportVotes, h]

/-- A frame step puts its block in the tree. -/
private theorem frameStep_mem {n : Nat} {Φ Φ' : Frm n FGP} {B : Blk n FGP}
    (hs : FrameStep Φ B Φ') : B ∈ Φ'.tree := by
  rw [hs.tree_eq]
  exact ⟨Set.mem_insert _ _, hs.F'_anc_B⟩

/-- A block of the frame of a lawful call is the block the call accepts or was in the frame
before it. -/
private theorem callOK_tree {sp : ACParams} {U : Set (Blk sp.n FGP)} {Φ Φ' : Frm sp.n FGP}
    {t : Time} {c : (goldilocksAC sp FGP).Call} (hok : (goldilocksAC sp FGP).CallOK U Φ t c Φ')
    {X : Blk sp.n FGP} (hX : X ∈ Φ'.tree) : c = .block X ∨ X ∈ Φ.tree := by
  obtain ⟨-, hc⟩ := hok
  cases c with
  | block B =>
    rw [hc.1.tree_eq] at hX
    exact (Set.mem_insert_iff.1 hX.1).imp_left fun h => congrArg _ h.symm
  | message m => exact Or.inr (hc.1 ▸ hX)
  | _ => exact Or.inr (hc ▸ hX)

/-- An accepting call of an honest node is a frame step by the block, which is in the call's
frame inside `U`, passes `ac_valid_payload` and is not of a future slot. -/
private theorem acceptAt_spec {H : Set (Fin sp.n)} {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {B : Blk sp.n FGP} {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt y i ℓ)
    (hcall : ℓ.call = .block B) :
    B ∈ ℓ.frame.tree ∧ B ∈ U ∧ (∃ P : Blk sp.n FGP, B.parent = some P.root) ∧ validPayload B ∧
      B.slot ≤ sp.slot (tr.time i) := by
  obtain ⟨Φ, hin, hok⟩ := callOK_of_callAt h hy hc
  rw [hcall] at hok
  have hB := frameStep_mem hok.1
  exact ⟨hB, hin.2 hB, hok.1.parent_mem.imp fun _ h => h.2, hok.2⟩

/-- A block of an honest node's frame at a call is the genesis block of an initial frame, or the
node accepted it at that call or an earlier one. -/
private theorem frame_initial_or_accepted {H : Set (Fin sp.n)} {U : Set (Blk sp.n FGP)}
    {tr : GTrace sp FGP} (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt y i ℓ) :
    ∀ B ∈ ℓ.frame.tree, (∃ Φ, (goldilocksAC sp FGP).InitialFrame Φ ∧ B = Φ.F) ∨
      ∃ k ≤ i, tr.AcceptAt y k B := by
  induction i using Nat.strong_induction_on generalizing ℓ with
  | _ i ih =>
    intro B hB
    rcases h.frameLaw y hy i ℓ hc with ⟨-, Φ₀, hi, -, hok⟩ | ⟨j, ℓ', hj, hc', -, hok⟩ <;>
      rcases callOK_tree hok hB with hb | hB
    · exact Or.inr ⟨i, le_rfl, ℓ, hc, hb⟩
    · rw [hi.1] at hB
      exact Or.inl ⟨Φ₀, hi, hB⟩
    · exact Or.inr ⟨i, le_rfl, ℓ, hc, hb⟩
    · exact (ih j hj hc' B hB).imp_right fun ⟨k, hk, h⟩ => ⟨k, hk.trans hj.le, h⟩

/-- Every block of an honest node's frame passes `ac_valid_payload`: the initial frame holds
genesis, whose payload is empty, and a frame step adds only the block of an `on_block` call, which
passed the check (the input contract). -/
theorem frame_validPayload
    {FGP : Type} {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt y i ℓ) :
    ∀ B ∈ ℓ.frame.tree, validPayload B := by
  intro B hB
  rcases frame_initial_or_accepted sp h hy hc B hB with ⟨Φ, hi, rfl⟩ | ⟨k, -, ℓk, hck, hcall⟩
  · exact validPayload_of_nil hi.2.2.2.2
  · exact (acceptAt_spec sp h hy hck hcall).2.2.2.1

/-- A block between `Φ.F` and a block of a well-formed frame tree (ancestry inside a coherent `U`
containing the tree) is in the tree. -/
theorem frame_mem_of_between {U : Set (Blk sp.n FGP)} (hU : Coherent U) {Φ : Frm sp.n FGP}
    (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ U) {A X : Blk sp.n FGP} (hX : X ∈ Φ.tree)
    (hAX : Anc U A X) (hFA : Anc U Φ.F A) : A ∈ Φ.tree := by
  induction hAX with
  | refl => exact hX
  | @tail c d hAc e ih =>
    by_cases hdF : d = Φ.F
    · subst hdF
      have := Anc.antisymm hU (hAc.tail e) hFA
      exact this ▸ hX
    obtain rfl | ⟨p, -, hp⟩ :=
      (Relation.ReflTransGen.cases_tail_iff _ _ _).1 (hΦ.rooted.2 d hX)
    · exact absurd rfl hdF
    have hpc : p = c := hU.1 (hΦU hp.1) e.1 (Option.some_injective _ (hp.2.2.symm.trans e.2.2))
    subst hpc
    exact ih hp.1

/-- Across one lawful call, the finalized tip moves only forward (inside `U`) and a block of the
old tree that extends the new tip is in the new tree. -/
theorem callOK_retains {U : Set (Blk sp.n FGP)} (hU : Coherent U)
    {Φ Φ' : Frm sp.n FGP} {t : Time} {c : (goldilocksAC sp FGP).Call}
    (hΦ : (goldilocksAC sp FGP).FrameIn U Φ)
    (hok : (goldilocksAC sp FGP).CallOK U Φ t c Φ') :
    Anc U Φ.F Φ'.F ∧ ∀ X ∈ Φ.tree, Anc U Φ'.F X → X ∈ Φ'.tree := by
  obtain ⟨hΦ', hc⟩ := hok
  cases c with
  | block B =>
    obtain ⟨hs, -, -⟩ := hc
    have hins : insert B Φ.tree ⊆ U := Set.insert_subset (hΦ'.2 (frameStep_mem hs)) hΦ.2
    have hF := hs.F_anc_F'.mono hins
    refine ⟨hF, fun X hX hFX => ?_⟩
    have hF' := hΦ'.1.rooted.1
    rw [hs.tree_eq] at hF' ⊢
    refine ⟨Set.mem_insert_of_mem _ hX, ?_⟩
    rcases hF'.1 with hF'B | hF'
    · rw [hF'B] at hFX hF
      exact absurd (frame_mem_of_between sp hU hΦ.1 hΦ.2 hX hFX hF) hs.new
    · exact (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ.1 hΦ.2 hF' hFX hX).mono
        (Set.subset_insert _ _)
  | message m => obtain ⟨rfl, -⟩ := hc; exact ⟨.refl, fun X hX _ => hX⟩
  | _ => subst hc; exact ⟨.refl, fun X hX _ => hX⟩

/-- **Retention between two calls of one node**. For calls of an honest
node at `j ≤ i`, the finalized tip moves forward, and a block of the frame at `j` that extends the
tip at `i` is in the frame at `i`. -/
theorem retain_between
    {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n} (hy : y ∈ H) {j : Nat}
    {ℓj : ACLabel (goldilocksAC sp FGP)} (hcj : tr.CallAt y j ℓj) :
    ∀ i (ℓ : ACLabel (goldilocksAC sp FGP)), tr.CallAt y i ℓ → j ≤ i →
      Anc U ℓj.frame.F ℓ.frame.F ∧ ∀ X ∈ ℓj.frame.tree, Anc U ℓ.frame.F X → X ∈ ℓ.frame.tree := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro ℓ hc hji
    rcases Nat.eq_or_lt_of_le hji with rfl | hji
    · obtain rfl : ℓ = ℓj := Option.some.inj (hc.2.symm.trans hcj.2)
      exact ⟨.refl, fun X hX _ => hX⟩
    rcases h.frameLaw y hy i ℓ hc with ⟨hnone, -⟩ | ⟨j', ℓ', hj', hc', hnb, hok⟩
    · exact absurd hcj (hnone j (Nat.zero_le _) hji ℓj)
    obtain ⟨ihF, ihX⟩ := ih j' hj' ℓ' hc' (Nat.le_of_not_lt fun hlt => hnb j hlt hji ℓj hcj)
    obtain ⟨Φ, hin, -⟩ := callOK_of_callAt h hy hc'
    obtain ⟨hF, hX⟩ := callOK_retains sp h.coherent hin hok
    exact ⟨ihF.trans hF, fun X hXj hFX => hX X (ihX X hXj (hF.trans hFX)) hFX⟩

/-- **Retention at one node.** A block that an honest node accepted is in the frame of each of its
later calls whose finalized tip it extends (inside `U`): the node's frames evolve by frame steps
inside `U` (G0.3 (frame)), so a block leaves only when `Φ.F` moves past it, and never returns. -/
theorem mem_tree_of_acceptAt
    {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n} (hy : y ∈ H) {k i : Nat}
    {B : Blk sp.n FGP} {ℓ : ACLabel (goldilocksAC sp FGP)} (hk : tr.AcceptAt y k B)
    (hki : k ≤ i) (hc : tr.CallAt y i ℓ) (hF : Anc U ℓ.frame.F B) : B ∈ ℓ.frame.tree := by
  obtain ⟨ℓk, hck, hcall⟩ := hk
  exact (retain_between sp h hy hck i ℓ hc hki).2 B (acceptAt_spec sp h hy hck hcall).1 hF

/-- The coherent set of an honest node's frames holds a genesis block (root `genesisRoot`, no
parent): its first call follows an initial frame. -/
theorem genesis_mem_of_call
    {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n} (hy : y ∈ H) :
    ∀ i (ℓ : ACLabel (goldilocksAC sp FGP)), tr.CallAt y i ℓ →
      ∃ G ∈ U, G.root = sp.genesisRoot ∧ G.parent = none := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro ℓ hc
    rcases h.frameLaw y hy i ℓ hc with ⟨-, Φ₀, ⟨htree, hroot, -, hpar, -⟩, hin, -⟩ |
      ⟨j, ℓ', hj, hc', -⟩
    · exact ⟨Φ₀.F, hin.2 (htree ▸ rfl), hroot, hpar⟩
    · exact ih j hj ℓ' hc'

/-- A block that an honest node accepts is in the frame of that call and in no earlier one. -/
theorem accept_new
    {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {B : Blk sp.n FGP} (ha : tr.AcceptAt y i B) :
    (∀ ℓ, tr.CallAt y i ℓ → B ∈ ℓ.frame.tree) ∧
      ∀ k < i, ∀ ℓk, tr.CallAt y k ℓk → B ∉ ℓk.frame.tree := by
  obtain ⟨ℓ, hc, hcall⟩ := ha
  have hB := (acceptAt_spec sp h hy hc hcall).1
  refine ⟨fun ℓ' hc' => Option.some.inj (hc'.2.symm.trans hc.2) ▸ hB, fun k hk ℓk hck hBk => ?_⟩
  rcases h.frameLaw y hy i ℓ hc with ⟨hn, -⟩ | ⟨j, ℓj, hj, hcj, hnb, hok⟩
  · exact hn k (Nat.zero_le _) hk ℓk hck
  have hkj : k ≤ j := Nat.le_of_not_lt fun hlt => hnb k hlt hk ℓk hck
  obtain ⟨Φ, hinj, -⟩ := callOK_of_callAt h hy hcj
  have hFF := (callOK_retains sp h.coherent hinj hok).1
  have hFB : Anc U ℓ.frame.F B := (hok.1.1.rooted.2 B hB).mono hok.1.2
  have hs := hok.2
  rw [hcall] at hs
  exact hs.1.new ((retain_between sp h hy hck j ℓj hcj hkj).2 B hBk (hFF.trans hFB))

/-- An honest node accepts a block at most once. -/
theorem accept_unique
    {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n} (hy : y ∈ H) {k k' : Nat}
    {B : Blk sp.n FGP} (hk : tr.AcceptAt y k B) (hk' : tr.AcceptAt y k' B) : k = k' := by
  have key {a b : Nat} (ha : tr.AcceptAt y a B) (hb : tr.AcceptAt y b B) : a ≤ b :=
    Nat.le_of_not_lt fun hlt =>
      let ⟨ℓ, hc, _⟩ := hb
      (accept_new sp h hy ha).2 b hlt ℓ hc ((accept_new sp h hy hb).1 ℓ hc)
  exact (key hk hk').antisymm (key hk' hk)

/-- An honest node never accepts a block with the genesis root. -/
theorem accept_ne_genesis
    {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n} (hy : y ∈ H) {k : Nat}
    {B : Blk sp.n FGP} (hk : tr.AcceptAt y k B) : B.root ≠ sp.genesisRoot := by
  intro hg
  obtain ⟨ℓ, hc, hcall⟩ := hk
  obtain ⟨G, hGU, hGr, hGp⟩ := genesis_mem_of_call sp h hy k ℓ hc
  obtain ⟨-, hBU, ⟨P, hP⟩, -⟩ := acceptAt_spec sp h hy hc hcall
  rw [h.coherent.1 hBU hGU (hg.trans hGr.symm), hGp] at hP
  cases hP

/-- Every block of an honest node's frame at a call is of slot `0` (genesis), or the node accepted
it at that call or an earlier one. -/
theorem frame_genesis_or_accepted
    {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt y i ℓ) :
    ∀ B ∈ ℓ.frame.tree, B.slot = 0 ∨ ∃ k ≤ i, tr.AcceptAt y k B :=
  fun B hB => (frame_initial_or_accepted sp hr hy hc B hB).imp_left
    fun ⟨_, hi, he⟩ => he ▸ hi.2.2.1

/-- `τ` is `−∞`, or the time of an acceptance of `X` or of a restart by `y` at a cut `≤ i`. -/
private def StampFrom (tr : GTrace sp FGP) (y : Fin sp.n) (i : Nat) (X : Blk sp.n FGP)
    (τ : ETime) : Prop :=
  τ = ⊥ ∨ (∃ k ≤ i, tr.AcceptAt y k X ∧ τ = ETime.of (tr.time k)) ∨
    ∃ r ≤ i, tr.RestartAt y r ∧ τ = ETime.of (tr.time r)

/-- The stamp, before an honest call, of a block of its frame that the call does not accept, when
the stamps after the earlier calls satisfy `StampFrom`. -/
private theorem stampFrom_state {H : Set (Fin sp.n)} {U : Set (Blk sp.n FGP)}
    {tr : GTrace sp FGP} (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    (hprev : ∀ j < i, ∀ ℓ, tr.CallAt y j ℓ → ∀ X ∈ ℓ.frame.tree,
      StampFrom sp tr y j X ((tr.post j).blockStamp X.root))
    {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt y i ℓ) {X : Blk sp.n FGP}
    (hX : X ∈ ℓ.frame.tree) (hne : ℓ.call ≠ .block X) :
    StampFrom sp tr y i X ((tr.state y i).blockStamp X.root) := by
  rcases h.frameLaw y hy i ℓ hc with ⟨hn, Φ₀, ⟨htree, hroot, -⟩, -, hok⟩ |
    ⟨j, ℓ', hj, hc', hnb, hok⟩ <;> have hX := (callOK_tree hok hX).resolve_left hne
  · rw [htree, Set.mem_singleton_iff] at hX
    obtain ⟨m, hm⟩ := voteStart_iff.1 (hini y)
    left
    rw [tr.state_of_noCall hn, h.init y hy, hm, hX, hroot]
    simp [ACState.initial]
  · rw [tr.state_of_lastCall hc' hj hnb]
    exact (hprev j hj ℓ' hc' X hX).imp_right (Or.imp (fun ⟨k, hk, h⟩ => ⟨k, hk.trans hj.le, h⟩)
      fun ⟨r, hr, h⟩ => ⟨r, hr.trans hj.le, h⟩)

/-- The stamp of a block of an honest node's frame after a call: `−∞` (genesis), the time of the
node's acceptance of the block, or the time of one of its restarts, at or before the call, from
starts up to the vote permission. -/
theorem stamp_cases
    {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) (hini : ∀ y, VoteStart sp.genesisRoot (ini y))
    {y : Fin sp.n} (hy : y ∈ H) :
    ∀ i (ℓ : ACLabel (goldilocksAC sp FGP)), tr.CallAt y i ℓ → ∀ X ∈ ℓ.frame.tree,
      (tr.post i).blockStamp X.root = ⊥ ∨
        (∃ k ≤ i, tr.AcceptAt y k X ∧ (tr.post i).blockStamp X.root = ETime.of (tr.time k)) ∨
        (∃ r ≤ i, tr.RestartAt y r ∧ (tr.post i).blockStamp X.root = ETime.of (tr.time r)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro ℓ hc X hX
    change StampFrom sp tr y i X _
    have hpre := stampFrom_state sp h hini hy ih hc hX
    obtain ⟨Φ, hin, -⟩ := callOK_of_callAt h hy hc
    obtain ⟨hblk, hrst, hoth⟩ := step_blockStamp_eq y (tr.state y i) hin.1 (h.time_nonneg i)
      ℓ.call
    rw [exec_of_callAt h hy hc] at hblk hrst hoth
    by_cases hr : ℓ.call = .restart
    · rw [hrst hr X hX]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨i, le_rfl, ⟨ℓ, hc, hr⟩, rfl⟩)
    by_cases hb : ∃ B, ℓ.call = .block B
    · obtain ⟨B, hB⟩ := hb
      rw [hblk B hB, Function.update_apply]
      split_ifs with hXB
      · obtain rfl := hin.1.coherent.1 hX (acceptAt_spec sp h hy hc hB).1 hXB
        exact Or.inr (Or.inl ⟨i, le_rfl, ⟨ℓ, hc, hB⟩, rfl⟩)
      · exact hpre fun hX => hXB (by cases hB.symm.trans hX; rfl)
    · rw [hoth (fun B hB => hb ⟨B, hB⟩) hr]
      exact hpre fun hX => hb ⟨X, hX⟩

/-- **Stamps of accepted blocks.** At an honest node's call, a block of the call's frame that the
node accepted before `T` (or genesis) has a stamp below `T` in the state before the call, when every
restart of the node up to the call was before `T` and the call does not itself accept the block (it
is at or after `T`, or not `on_block(B)`): the stamp of a block is written only when the node
accepts it (once) and by a restart's replay (A0.7). From starts up to the vote permission. -/
theorem blockStamp_lt_of_acceptedBefore
    {H : Set (Fin sp.n)} {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) (hini : ∀ y, VoteStart sp.genesisRoot (ini y))
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt y i ℓ) {B : Blk sp.n FGP}
    (hB : B ∈ ℓ.frame.tree) {T : Time} (hacc : AcceptedBefore tr y B T)
    (hrs : ∀ k ≤ i, tr.RestartAt y k → tr.time k < T)
    (hi : T ≤ tr.time i ∨ ℓ.call ≠ .block B) :
    (tr.state y i).blockStamp B.root < ETime.of T := by
  have hlt {t : Time} (ht : t < T) : ETime.of t < ETime.of T :=
    WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr ht)
  -- the call does not accept `B`
  have hnot : ℓ.call ≠ .block B := by
    intro hcall
    have hai : tr.AcceptAt y i B := ⟨ℓ, hc, hcall⟩
    rcases hacc with hg | ⟨k, hk, hkT⟩
    · exact accept_ne_genesis sp h hy hai hg
    · obtain rfl := accept_unique sp h hy hk hai
      exact hi.elim (fun hTi => hTi.not_gt hkT) fun hne => hne hcall
  rcases stampFrom_state sp h hini hy (fun j _ => stamp_cases sp h hini hy j) hc hB hnot with
    h0 | ⟨k, -, hk, h1⟩ | ⟨r, hr, hrr, h1⟩
  · rw [h0]
    exact WithBot.bot_lt_coe _
  · rw [h1]
    rcases hacc with hg | ⟨k', hk', hkT⟩
    · exact absurd hg (accept_ne_genesis sp h hy hk)
    · exact hlt (accept_unique sp h hy hk hk' ▸ hkT)
  · rw [h1]
    exact hlt (hrs r hr hrr)

/-- An honest state before a cut is the start, or reachable from it at an earlier time. -/
theorem state_reachable {FGP : Type} {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    tr.state y i = ini y ∨
      ∃ Φ t, (goldilocksAC sp FGP).ReachableAtFrom (ini y) y U (tr.state y i) Φ t ∧
        t ≤ tr.time i := by
  rcases tr.noCall_or_lastCall y i with hnone | ⟨j, hj, ℓ, hc, hnb⟩
  · exact Or.inl ((tr.state_of_noCall hnone).trans (h.init y hy))
  · rw [tr.state_of_lastCall hc hj hnb]
    exact Or.inr ⟨ℓ.frame, tr.time j, localRun_reachable h y hy j ℓ hc,
      h.time_mono (Nat.le_of_lt hj)⟩

/-- The slot-`σ` pool of an honest node's state before any cut holds only slot-`σ` votes, from
starts up to the vote permission. -/
theorem state_pool_slot
    {FGP : Type} {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) (hini : ∀ y, VoteStart sp.genesisRoot (ini y))
    {y : Fin sp.n} (hy : y ∈ H) (i σ : Nat) :
    ∀ v ∈ (tr.state y i).pool σ, v.slot = σ := by
  rcases state_reachable sp h hy i with h0 | ⟨Φ, t, hr, -⟩
  · rw [h0, (hini y).pool]; intro v hv; simp at hv
  · exact (pool_cap sp FGP y U h.coherent (hini y) _ Φ t hr σ).1

/-- The blocks of an honest call's frame are not of a future slot: the initial frame holds genesis,
of slot `0`, and a frame step adds only the block of an `on_block` call, which is not of a future
slot (the input contract); calls are at nondecreasing times from `0`. -/
theorem frame_slot_le
    {FGP : Type} {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt y i ℓ) :
    ∀ B ∈ ℓ.frame.tree, B.slot ≤ sp.slot (tr.time i) := by
  intro B hB
  rcases frame_initial_or_accepted sp h hy hc B hB with ⟨Φ, hi, rfl⟩ | ⟨k, hk, ℓk, hck, hcall⟩
  · exact hi.2.2.1 ▸ Nat.zero_le _
  · exact (acceptAt_spec sp h hy hck hcall).2.2.2.2.trans
      (slot_mono sp (h.time_nonneg k) (h.time_mono hk))

/-! ### One vote per slot (A0.8)

Only `try_vote` emits, at most one vote, of slot `slot(t)`, from a joined state with
`voted_slot ≠ slot(t)`, and it writes `voted_slot ← slot(t)`; every other call keeps `voted_slot`
and `restart_time`, except the restart, which emits nothing and writes `restart_time ← t`. -/

section OneVote

variable {sp}

/-- A call from `A` at `t` that is not a restart, to `A'` with the emissions `es`: it keeps
`restart_time`, keeps `voted_slot` or sets it to `slot(t)`, and emits only votes of slot
`slot(t)`, only from a joined `A` with `voted_slot ≠ slot(t)`, after which `voted_slot = slot(t)`.
-/
private def VoteStep (A A' : ACState sp.n) (es : List (Em sp FGP)) (t : Time) : Prop :=
  A'.restartTime = A.restartTime ∧ (A'.votedSlot = A.votedSlot ∨ A'.votedSlot = sp.slot t) ∧
    ∀ e ∈ es, e.msg.slot = sp.slot t ∧ joined sp A t ∧ A.votedSlot ≠ sp.slot t ∧
      A'.votedSlot = sp.slot t

private theorem VoteStep.refl (A : ACState sp.n) (t : Time) :
    VoteStep (FGP := FGP) A A [] t :=
  ⟨rfl, Or.inl rfl, by simp⟩

private theorem VoteStep.pre {A B A' : ACState sp.n} {es : List (Em sp FGP)} {t : Time}
    (h : VoteStep B A' es t)
    (hB : B.votedSlot = A.votedSlot ∧ B.restartTime = A.restartTime) : VoteStep A A' es t := by
  simpa only [VoteStep, joined, hB.1, hB.2] using h

private theorem VoteStep.post {A A' A'' : ACState sp.n} {es : List (Em sp FGP)} {t : Time}
    (h : VoteStep A A' es t)
    (hA : A''.votedSlot = A'.votedSlot ∧ A''.restartTime = A'.restartTime) :
    VoteStep A A'' es t := by
  simpa only [VoteStep, hA.1, hA.2] using h

private theorem tryVote_voteStep (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : VoteStep A (tryVote sp self A Φ t).1 (tryVote sp self A Φ t).2 t := by
  refine tryVote_ind (P := fun r => VoteStep A r.1 r.2 t) (VoteStep.refl A t)
    (fun _ _ _ _ => ⟨votePoint_restartTime _ _ _, Or.inr (votePoint_votedSlot _ _ _), by simp⟩)
    fun L _ h _ => ?_
  refine VoteStep.post (A' := votePoint sp L A (sp.slot t)) ⟨votePoint_restartTime _ _ _,
    Or.inr (votePoint_votedSlot _ _ _), fun e he => ?_⟩ ?_
  · obtain rfl := List.mem_singleton.1 he
    exact ⟨by simp, h.joined, h.not_voted, votePoint_votedSlot _ _ _⟩
  · rw [(optimistic_keeps _ _ _).1, (optimistic_keeps _ _ _).2]
    exact admitVote_keeps _ _ _

/-- One call from `A` at `t` that is not a restart is a `VoteStep`. -/
private theorem step_voteStep (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)
    {c : (goldilocksAC sp FGP).Call} (hc : c ≠ .restart) :
    VoteStep A ((goldilocksAC sp FGP).step self A Φ t c).1
      ((goldilocksAC sp FGP).step self A Φ t c).2 t := by
  cases c with
  | tick =>
    change VoteStep A (acOnTick sp self A Φ t).1 (acOnTick sp self A Φ t).2 t
    have hv := tryVote_voteStep self A Φ t
    unfold acOnTick
    dsimp only
    split_ifs
    · exact hv.post (updateConfirmation_keeps _ _ _ _)
    · exact (VoteStep.refl A t).post (updateConfirmation_keeps _ _ _ _)
    · exact hv
    · exact VoteStep.refl A t
    · exact VoteStep.refl A t
  | proposal => exact (VoteStep.refl A t).post (acProposal_vote_fields sp A Φ t)
  | toFG => exact (VoteStep.refl A t).post (acToFG_keeps A Φ t)
  | message m =>
    refine (tryVote_voteStep self _ Φ t).pre ?_
    rw [(optimistic_keeps _ _ _).1, (optimistic_keeps _ _ _).2]
    exact admitVote_keeps A t m
  | block B => exact (tryVote_voteStep self _ Φ t).pre (optimistic_keeps _ Φ t)
  | restart => exact absurd rfl hc

/-- A restart at `t` emits nothing and writes `restart_time ← t`. -/
private theorem restart_spec (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    ((goldilocksAC sp FGP).step self A Φ t .restart).2 = [] ∧
      ((goldilocksAC sp FGP).step self A Φ t .restart).1.restartTime = (t : WithBot Time) :=
  ⟨acRestart_emissions_eq self A Φ t, congrArg ACState.restartTime (acRestart_state self A Φ t)⟩

variable {H : Set (Fin sp.n)} {U : Set (Blk sp.n FGP)}
  {tr : GTrace sp FGP}

set_option linter.unusedVariables false in
/-- One vote per slot needs only chronological execution and well-formed individual
frames, not a globally coherent block universe or collision freedom. -/
theorem vote_slot_ne_of_exec (htime : ∀ i, 0 ≤ tr.time i) (hmono : Monotone tr.time)
    (hexec : ∀ y ∈ H, ∀ i ℓ, tr.CallAt y i ℓ →
      (goldilocksAC sp FGP).step y (tr.state y i) ℓ.frame (tr.time i) ℓ.call =
        (tr.post i, ℓ.emits))
    (hframes : ∀ y ∈ H, ∀ i ℓ, tr.CallAt y i ℓ → FrameOK ℓ.frame)
    {y : Fin sp.n} (hy : y ∈ H) {k i : Nat} (hki : k < i)
    {e e' : Em sp FGP} (hv : VoteAt tr y k e) (hv' : VoteAt tr y i e') :
    e.msg.slot ≠ e'.msg.slot := by
  have hcall (n : Nat) (ℓ) (hc : tr.CallAt y n ℓ) :
      (ℓ.emits = [] ∧ (tr.post n).restartTime = (tr.time n : WithBot Time)) ∨
        VoteStep (tr.state y n) (tr.post n) ℓ.emits (tr.time n) := by
    by_cases hr : ℓ.call = .restart
    · have := restart_spec y (tr.state y n) ℓ.frame (tr.time n)
      rw [← hr, hexec y hy n ℓ hc] at this
      exact Or.inl this
    · have := step_voteStep y (tr.state y n) ℓ.frame (tr.time n) hr
      rw [hexec y hy n ℓ hc] at this
      exact Or.inr this
  have hvote {n : Nat} {e : Em sp FGP} : VoteAt tr y n e → e.msg.slot = sp.slot (tr.time n) ∧
      joined sp (tr.state y n) (tr.time n) ∧ (tr.state y n).votedSlot ≠ sp.slot (tr.time n) ∧
      (tr.post n).votedSlot = sp.slot (tr.time n) := fun ⟨ℓ, hc, he⟩ =>
    (hcall n ℓ hc).elim (fun h => absurd (h.1 ▸ he) List.not_mem_nil) fun h => h.2.2 e he
  -- after the vote at `k`, `voted_slot` keeps its slot, unless a later slot or a restart came
  have hafter (n : Nat) (hn : k + 1 ≤ n) : (tr.state y n).votedSlot = sp.slot (tr.time k) ∨
      sp.slot (tr.time k) < sp.slot (tr.time n) ∨
      (tr.time k : WithBot Time) ≤ (tr.state y n).restartTime := by
    induction n, hn using Nat.le_induction with
    | base =>
      obtain ⟨ℓ, hc, he⟩ := hv
      rw [tr.state_succ_of_call hc]
      exact Or.inl (hvote ⟨ℓ, hc, he⟩).2.2.2
    | succ n hn ih =>
      have hsn : sp.slot (tr.time n) ≤ sp.slot (tr.time (n + 1)) :=
        slot_mono sp (htime n) (hmono n.le_succ)
      by_cases hc : ∃ ℓ, tr.CallAt y n ℓ
      swap
      · rw [tr.state_succ_of_not (not_exists.1 hc)]
        exact ih.imp_right (Or.imp_left fun h => h.trans_le hsn)
      obtain ⟨ℓ, hc⟩ := hc
      rw [tr.state_succ_of_call hc]
      have hkn := hmono (Nat.le_of_succ_le hn)
      rcases hcall n ℓ hc with ⟨-, hr⟩ | ⟨hr, hs, -⟩
      · exact Or.inr (Or.inr (hr ▸ WithBot.coe_le_coe.2 hkn))
      rcases ih with h | h | h
      · rcases hs with hs | hs
        · exact Or.inl (hs.trans h)
        · have := slot_mono sp (htime k) hkn
          omega
      · exact Or.inr (Or.inl (h.trans_le hsn))
      · exact Or.inr (Or.inr (hr ▸ h))
  obtain ⟨hs', hj', hne', -⟩ := hvote hv'
  have hs := (hvote hv).1
  rcases hafter i hki with h | h | h
  · omega
  · omega
  · have := (ts_le_iff sp).1 (((ts_le_iff_le_slot sp (htime k) _).2 le_rfl).trans
      (WithBot.coe_le_coe.1 (h.trans hj')))
    omega

/-- A call that is not a restart keeps `restart_time`. -/
theorem step_restartTime (self : Fin sp.n) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) (c : (goldilocksAC sp FGP).Call) (hc : c ≠ .restart) :
    ((goldilocksAC sp FGP).step self A Φ t c).1.restartTime = A.restartTime :=
  (step_voteStep self A Φ t hc).1

/-- After a restart of an honest node at cut `j`, its `restart_time` is at least that cut's
time. -/
private theorem restartTime_ge
    {ini : Fin sp.n → ACState sp.n} (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat} (hj : tr.RestartAt y j) (n : Nat) (hn : j + 1 ≤ n) :
    (tr.time j : WithBot Time) ≤ (tr.state y n).restartTime := by
  have hrestart {m : Nat} {ℓ} (hc : tr.CallAt y m ℓ) (hr : ℓ.call = .restart) :
      (tr.state y (m + 1)).restartTime = (tr.time m : WithBot Time) := by
    rw [tr.state_succ_of_call hc]
    have := (restart_spec y (tr.state y m) ℓ.frame (tr.time m)).2
    rwa [← hr, exec_of_callAt h hy hc] at this
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨ℓ, hc, hr⟩ := hj
    exact (hrestart hc hr).ge
  | succ n hn ih =>
    by_cases hc : ∃ ℓ, tr.CallAt y n ℓ
    swap
    · rwa [tr.state_succ_of_not (not_exists.1 hc)]
    obtain ⟨ℓ, hc⟩ := hc
    by_cases hr : ℓ.call = .restart
    · exact hrestart hc hr ▸ WithBot.coe_le_coe.2 (h.time_mono (Nat.le_of_succ_le hn))
    · have := step_restartTime y (tr.state y n) ℓ.frame (tr.time n) ℓ.call hr
      rw [exec_of_callAt h hy hc] at this
      rw [tr.state_succ_of_call hc]
      exact ih.trans_eq this.symm

/-! ### Where `voted_slot` comes from (`Lemmas/AC/VoteBranch`) -/

/-- **`voted_slot` names a cast vote.** When an honest node's state before cut `i` has `voted_slot =
σ ≥ 0`, the node cast a vote of slot `σ` at an earlier cut, or `σ` is a slot the node may not vote
in (a non-member's `voted_slot` moves without a cast). From starts up to the vote permission. -/
theorem cast_of_votedSlot
    (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) (i σ : Nat) (hv : (tr.state y i).votedSlot = σ) :
    (∃ j < i, ∃ e, VoteAt tr y j e ∧ e.msg.slot = σ) ∨ (tr.state y i).mayVote σ = false := by
  obtain ⟨j, hj, ℓ, R, hb, rfl⟩ := voteBranchAt_of_votedSlot h hini hy i σ hv
  cases hm : (tr.state y j).mayVote (sp.slot (tr.time j)) with
  | true =>
    obtain ⟨e, hc, -, -, hsl⟩ := castAt_of_voteBranchAt h hy hb hm
    exact Or.inl ⟨j, hj, e, ⟨ℓ, hc⟩, hsl⟩
  | false => exact Or.inr ((trace_mayVote h hy i).trans (trace_mayVote h hy j).symm ▸ hm)

/-- **A cast is at a slot the node may vote in** (the emission gate at the cast's call). -/
theorem mayVote_of_castAt {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {ini : Fin sp.n → ACState sp.n}
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP} (hc : CastAt tr y i ℓ e) :
    (tr.state y i).mayVote e.msg.slot = true := by
  exact emits_mayVote y _ ℓ.frame _ ℓ.call e (by rw [exec_of_callAt hr hy hc.1]; exact hc.2)

end OneVote

/-- **F.1 (c), a joined node**, over a trace. -/
theorem joined_awake (FGP : Type) (H : Set (Fin sp.n))
    (U : Set (Blk sp.n FGP)) (tr : GTrace sp FGP)
    {ini : Fin sp.n → ACState sp.n} (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) :
    ∀ y ∈ H, ∀ i ℓ, tr.CallAt y i ℓ →
      joined sp (tr.post i) (tr.time i) →
      (∀ u : Time, max 0 (sp.ts ((sp.slot (tr.time i) : Int) - 1)) ≤ u → u ≤ tr.time i →
        tr.awake y u) ∧
      ∀ j ≤ i, tr.RestartAt y j → tr.time j ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) := by
  intro y hy i ℓ hc hj
  have hle (j : Nat) (hji : j ≤ i) (hr : tr.RestartAt y j) :
      tr.time j ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) := by
    have := restartTime_ge h hy hr (i + 1) (Nat.succ_le_succ hji)
    rw [tr.state_succ_of_call hc] at this
    exact WithBot.coe_le_coe.mp (this.trans hj)
  refine ⟨fun u hu₁ hu₂ => ?_, hle⟩
  obtain ⟨hu₀, hu₁⟩ := max_le_iff.1 hu₁
  by_contra hna
  have haw := h.awake_of_call y hy i ℓ hc
  obtain ⟨k, hk, hku, hki⟩ := h.restart_at_wake y hy u (tr.time i) hu₀
    (lt_of_le_of_ne hu₂ fun he => hna (he ▸ haw)) hna haw
  refine absurd (hu₁.trans_lt hku) (hle k (Nat.le_of_not_lt fun hik => ?_) hk).not_gt
  obtain ⟨ℓk, hck, hrk⟩ := hk
  obtain ⟨u', -, hu'k, -, hbefore⟩ := h.sleep_of_restart y hy k ℓk hck hrk
  exact absurd ((hbefore i hik ℓ hc).trans hu'k) hki.not_gt

/-- **A0.8**, over a trace. -/
theorem one_vote_per_slot (FGP : Type) (H : Set (Fin sp.n))
    (U : Set (Blk sp.n FGP)) (tr : GTrace sp FGP)
    (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) : ∀ y ∈ H, ∀ i j e e',
      VoteAt tr y i e → VoteAt tr y j e' → e.msg.slot = e'.msg.slot → i = j ∧ e = e' := by
  intro y hy i j e e' hv hv' hσ
  have hne {k i : Nat} (hki : k < i) {e e' : Em sp FGP} (hv : VoteAt tr y k e)
      (hv' : VoteAt tr y i e') : e.msg.slot ≠ e'.msg.slot :=
    vote_slot_ne_of_exec h.time_nonneg h.time_mono (fun _ hy _ _ hc => exec_of_callAt h hy hc)
      (fun _ hy _ _ hc => (callOK_of_callAt h hy hc).elim fun _ hok => hok.1.1) hy hki hv hv'
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd hσ (hne hij hv hv')
  · obtain ⟨ℓ, hc, he⟩ := hv
    obtain ⟨ℓ', hc', he'⟩ := hv'
    obtain rfl : ℓ' = ℓ := Option.some.inj (hc'.2.symm.trans hc.2)
    rcases post_of_voteBranchAt h hy (voteBranchAt_of_castAt h hy ⟨hc, he⟩) with
      ⟨-, hn, -⟩ | ⟨-, e₀, hem, -⟩
    · exact absurd (hn ▸ he) List.not_mem_nil
    · rw [hem, List.mem_singleton] at he he'
      exact ⟨rfl, he.trans he'.symm⟩
  · exact absurd hσ.symm (hne hji hv' hv)

end Consensus.Goldilocks.AC

end
