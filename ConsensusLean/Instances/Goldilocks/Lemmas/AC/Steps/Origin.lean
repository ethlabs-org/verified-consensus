module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.CommitteeRun
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Writer
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote

public section

/-! # Goldilocks AC: the locks at a vote's read point

The read point of a vote branch of slot `s > 0`, and so of an honest slot-`s` vote, is the state
after `try_vote`'s unlocking against the merged view (`readPoint_locks_branch`). A lock there of
slot `s − 1` or later sits below (inside `U`) a block that an optimistic confirmation of the voter
selected, at a cut no later than the vote's, with three quarters of the committee as optimistic
voters, every honest one of which voted at an earlier cut (`lock_origin_readPoint`): locks only
move back (A0.4 (c)), a restart keeps them (A0.7), the updates that write locks of slot `s − 1` or
later run after the vote (`t_s + 2Δ`), and the pool's honest votes were emitted before (the
honest-object facts). A1.3's lock analysis reads both.-/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → ACState sp.n}

/-! ## The AC functions -/

theorem admit_pool_mem {A : ACState sp.n} {t : Time} {m v : Vote sp.n} {σ : Nat}
    (h : v ∈ (admitVote sp A t m).pool σ) : v ∈ A.pool σ ∨ v = m ∧ m.slot = σ := by
  unfold admitVote at h
  split_ifs at h
  · exact Or.inl h
  · exact Or.inl h
  · simp only [AC.pool_append, Function.update_apply] at h
    split_ifs at h with hs
    · subst hs
      rcases List.mem_append.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨List.mem_singleton.1 h, rfl⟩
    · exact Or.inl h

/-! ## Over an AC trace -/

/-- **The unlock input of a call** is the state itself, or the optimistic check after the receipt
of a message or a block, which keeps the state's locks. -/
theorem callInput_cases (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)
    (c : (goldilocksAC sp FGP).Call) :
    callInput sp A Φ t c = A ∨
      ∃ A', ((∃ m, c = .message m ∧ A' = admitVote sp A t m) ∨
          ∃ B, c = .block B ∧ A' = blockReceipt sp A t B) ∧
        callInput sp A Φ t c = optimisticConfirmation sp A' Φ t ∧ A'.locks = A.locks := by
  cases c with
  | message m => exact Or.inr ⟨_, Or.inl ⟨m, rfl, rfl⟩, rfl, admitVote_locks_eq _ _ _⟩
  | block B => exact Or.inr ⟨_, Or.inr ⟨B, rfl, rfl⟩, rfl, blockReceipt_locks _ _ _⟩
  | tick => exact Or.inl rfl
  | proposal => exact Or.inl rfl
  | toFG => exact Or.inl rfl
  | restart => exact Or.inl rfl

/-- **The locks at the read point of a vote branch of slot `s > 0`** are the locks of the branch's
unlock input, unlocked at slot `s − 1` against the merged view. -/
theorem readPoint_locks_branch
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {R : ACState sp.n}
    (hb : VoteBranchAt tr y i ℓ R) (hs : 0 < sp.slot (tr.time i)) :
    ∃ L, R.locks = unlock sp L ℓ.frame (tr.time i) ((sp.slot (tr.time i) : Int) - 1)
      (mergedVoteView sp R ℓ.frame (sp.slot (tr.time i))) := by
  obtain ⟨rfl, -⟩ := voteBranchAt_input hr hy hb
  rw [votePoint_locks, ite_eq_left hs, votePoint_view]
  exact ⟨_, rfl⟩

/-- **The locks at the read point of a vote of slot `s > 0`** are the locks of the input of the
vote's `try_vote`, unlocked at slot `s − 1` against the merged view (`readPoint_locks_branch`). -/
theorem readPoint_locks
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) (hs : 0 < e.msg.slot) :
    ∃ L, e.readPoint.locks = unlock sp L ℓ.frame (tr.time i) ((e.msg.slot : Int) - 1)
      (mergedVoteView sp e.readPoint ℓ.frame e.msg.slot) := by
  rw [(castAt_spec hr hy hc).2.1] at hs ⊢
  exact readPoint_locks_branch hr hy (voteBranchAt_of_castAt hr hy hc) hs

/-- The state the call leaves after an own vote's optimistic check holds that check's pools. -/
private theorem point_post
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {x : Fin sp.n}
    (hx : x ∈ H) {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt x j ℓ)
    {e : Em sp FGP} (he : e ∈ ℓ.emits) :
    (tr.state x (j + 1)).pool = (admitVote sp e.readPoint (tr.time j) e.msg).pool := by
  rw [state_succ_of_call hc, post_of_castAt hr hx ⟨hc, he⟩, optimistic_pool]

/-- **The slots at an optimistic point.** The slot-`σ` pool of a state at which an honest node runs
the optimistic check holds only slot-`σ` votes. From starts up to the vote permission. -/
theorem optimisticPoint_pool_slot
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y))
    {x : Fin sp.n} (hx : x ∈ H) {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {A : ACState sp.n} (hp : OptimisticPoint tr x j ℓ A) {σ : Nat} {v : Vote sp.n}
    (hv : v ∈ A.pool σ) : v.slot = σ := by
  obtain ⟨hc, ⟨m, -, rfl⟩ | ⟨B, -, rfl⟩ | ⟨e, he, rfl⟩⟩ := hp
  · rcases admit_pool_mem hv with hv | ⟨rfl, hs⟩
    · exact state_pool_slot sp hr hini hx j σ v hv
    · exact hs
  · exact state_pool_slot sp hr hini hx j σ v hv
  · rw [← point_post hr hx hc he] at hv
    exact state_pool_slot sp hr hini hx _ σ v hv

/-- **The honest votes at a receipt's optimistic point** (after an `on_message` admission or an
`on_block` receipt, before any own vote of the call) were emitted at earlier cuts. -/
theorem receipt_pool_vote (hrun : ACRun proposer tr H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt y j ℓ) {A : ACState sp.n}
    (h : (∃ m, ℓ.call = .message m ∧ A = admitVote sp (tr.state y j) (tr.time j) m) ∨
      ∃ B, ℓ.call = .block B ∧ A = blockReceipt sp (tr.state y j) (tr.time j) B)
    {σ : Nat} {v : Vote sp.n} (hv : v ∈ A.pool σ) (hvH : v.val ∈ H) :
    ∃ j' < j, ∃ e', VoteAt tr v.val j' e' ∧ e'.msg = v := by
  rcases h with ⟨m, hm, rfl⟩ | ⟨B, hB, rfl⟩
  · rcases admit_pool_mem hv with hv | ⟨rfl, -⟩
    · exact hrun.honest.pool_vote y hy j σ v hv hvH
    · exact hrun.honest.message_vote y hy j ℓ _ hc hm hvH
  · exact hrun.honest.pool_vote y hy j σ v hv hvH

/-- **The honest votes at an optimistic point.** A vote of an honest validator in a pool of a state
at which an honest node runs the optimistic check at cut `j` has its pool's slot and was emitted at
a cut no later than `j` (at `j`: the node's own vote). From starts up to the vote permission. -/
theorem optimisticPoint_pool_vote
    (hrun : ACRun proposer tr H U ini)
    {x : Fin sp.n} (hx : x ∈ H) {j : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {A : ACState sp.n} (hp : OptimisticPoint tr x j ℓ A)
    {σ : Nat} {v : Vote sp.n} (hv : v ∈ A.pool σ) (hvH : v.val ∈ H) :
    v.slot = σ ∧ ∃ j' ≤ j, ∃ e', VoteAt tr v.val j' e' ∧ e'.msg = v := by
  refine ⟨optimisticPoint_pool_slot hrun.localRun hrun.vstart hx hp hv, ?_⟩
  obtain ⟨hc, h⟩ := hp
  rcases or_assoc.2 h with h | ⟨e', he', rfl⟩
  · obtain ⟨j', hj', h⟩ := receipt_pool_vote hrun hx hc h hv hvH
    exact ⟨j', hj'.le, h⟩
  · rw [← point_post hrun.localRun hx hc he'] at hv
    obtain ⟨j', hj', h⟩ := hrun.honest.pool_vote x hx _ _ v hv hvH
    exact ⟨j', Nat.lt_succ_iff.1 hj', h⟩

/-- **The locks at the read point of an honest vote** sit below the stored locks before its call,
or below the block that the optimistic check of the call's receipt selects, with its slot:
`try_vote` only unlocks its input. -/
private theorem readPoint_fromP (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) :
    FromP U (tr.state y i).locks e.readPoint.locks fun s _ D => s = sp.slot (tr.time i) ∧
      ∃ A, ((∃ m, ℓ.call = .message m ∧ A = admitVote sp (tr.state y i) (tr.time i) m) ∨
          ∃ B, ℓ.call = .block B ∧ A = blockReceipt sp (tr.state y i) (tr.time i) B) ∧
        optimisticSelect sp A ℓ.frame (tr.time i) = some D := by
  obtain ⟨hΦ, hΦU⟩ := frameIn_of_callAt hr hy hc.1
  have hU := hr.coherent
  rw [(voteBranchAt_input hr hy (voteBranchAt_of_castAt hr hy hc)).1, votePoint_locks]
  refine FromP.trans hU
    (L₂ := (callInput sp (tr.state y i) ℓ.frame (tr.time i) ℓ.call).locks) ?_ ?_
  · rcases callInput_cases (tr.state y i) ℓ.frame (tr.time i) ℓ.call with h | ⟨A, hA, h, hAl⟩
    · exact FromP.of_eq (congrArg ACState.locks h)
    rw [h, ← hAl, fromP_iff]
    intro l hl
    refine (fromP_iff.1 (FromP.of_optimistic hU hΦ hΦU A (tr.time i)) l hl).imp_right ?_
    rintro ⟨_, ⟨D, hD, rfl, -, hs, hsel⟩, hb⟩
    obtain ⟨L, hL, hLr, hLD⟩ := below_iff.1 hb
    exact ⟨D, ⟨hs, A, hA, hsel⟩, below_iff.2 ⟨L, hL, hLr,
      hLD.trans ((viableAncestor_anc hΦ hD).2.mono hΦU)⟩⟩
  · split_ifs
    · exact FromP.of_movesBack hΦU (((locks_move_back sp) FGP _ _ _ hΦ).2.2 _ _)
    · exact FromP.of_eq rfl

/-- Every read-point lock lies below the block of a genuine write of its slot by the node: the
update of its slot, or an optimistic check at an earlier cut or on the receipt of the vote's own
call. From starts up to the vote permission. -/
private theorem readPoint_lock_write (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP} (hc : CastAt tr y i ℓ e)
    {l : Lock} (hl : l ∈ e.readPoint.locks) :
    ∃ a ≤ i, ∃ D, (∃ L ∈ U, L.root = l.block ∧ Anc U L D) ∧
      ((∃ ℓ', UpdateAt tr y a l.slot ℓ') ∨ ∃ ℓ' A, OptimisticPoint tr y a ℓ' A ∧
        sp.slot (tr.time a) = l.slot ∧ optimisticSelect sp A ℓ'.frame (tr.time a) = some D ∧
        (a < i ∨ (∃ m, ℓ'.call = .message m ∧ A = admitVote sp (tr.state y a) (tr.time a) m) ∨
          ∃ B, ℓ'.call = .block B ∧ A = blockReceipt sp (tr.state y a) (tr.time a) B)) := by
  rcases fromP_iff.1 (readPoint_fromP hr hy hc) l hl with
    ⟨l₀, hl₀, -, hs, hb⟩ | ⟨D, ⟨hs, A, hA, hsel⟩, hb⟩
  · obtain ⟨a, ha, D, ho, hD⟩ := lock_provenance hr hini hy i l₀ hl₀
    refine ⟨a, ha.le, D, below_iff.1 (Below.of_sitsBelow hr.coherent hb (below_iff.2 hD)), ?_⟩
    rw [hs]
    rcases ho with ⟨CV, ℓ', A, hp, hs', hsel, -⟩ | hu
    · exact Or.inr ⟨ℓ', A, hp, hs', hsel, Or.inl ha⟩
    · exact Or.inl hu
  · exact ⟨i, le_rfl, D, below_iff.1 hb,
      Or.inr ⟨ℓ, A, ⟨hc.1, hA.imp_right Or.inl⟩, hs.symm, hsel, Or.inr hA⟩⟩

/-- An update no later than an honest vote is of a slot before the vote's previous slot: the
update of slot `s` runs at `t_s + 6Δ`, and the vote is cast by `t + Δ` of its slot's start `t`. -/
private theorem update_slot_lt (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {i a s : Nat} {ℓ ℓ' : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) (hai : a ≤ i) (hu : UpdateAt tr y a s ℓ') :
    s + 1 < sp.slot (tr.time i) := by
  by_contra hn
  have hts := (ts_le_iff sp).mpr (show (sp.slot (tr.time i) : Int) ≤ (s : Int) + 1 by omega)
  have ht := vote_time_le hr hy ⟨ℓ, hc⟩
  have hupdate := hu.2.2.1
  simp only [ACParams.ts] at ht hts hupdate
  linarith [hr.time_mono hai, sp.toParams.hΔ]

set_option linter.unusedVariables false in
/-- A read-point lock not older than the vote is current-slot optimistic. Its
write may be the receipt before the vote in the very same call. From starts up to the vote
permission. -/
theorem current_lock_write_readPoint (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ell : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ell e) (hpos : 0 < e.msg.slot)
    {l : Lock} (hl : l ∈ e.readPoint.locks) (hs : e.msg.slot ≤ l.slot) :
    l.slot = e.msg.slot ∧ ∃ a ≤ i, ∃ D CV,
      OptimisticLockAt tr y a e.msg.slot D CV ∧
      sp.ts e.msg.slot ≤ tr.time a ∧
      (∃ L ∈ U, L.root = l.block ∧ Anc U L D) := by
  have hslot := (castAt_spec hr hy hc).2.1
  obtain ⟨a, hai, D, hb, ⟨ℓ', hu⟩ | ⟨ℓ', A, hp, hs₀, hsel, -⟩⟩ :=
    readPoint_lock_write hr hini hy hc hl
  · have := update_slot_lt hr hy hc hai hu
    omega
  · have hle := slot_mono sp (hr.time_nonneg a) (hr.time_mono hai)
    have hsame : l.slot = e.msg.slot := by omega
    rw [hsame] at hs₀
    exact ⟨hsame, a, hai, D, _, ⟨ℓ', A, hp, hs₀, hsel, rfl⟩,
      (ts_le_iff_le_slot sp (hr.time_nonneg a) _).mpr (by rw [hs₀]), hb⟩

/-- The optimistic write's actual counted pool, threshold, timing and honest-vote
provenance, and the committee membership of its counted voters when the post-state of the
writer's call (`OptimisticPoint`'s pool is kept there) holds only committee signatures. This
retains the consumer content of `OptimisticLockAt`. From starts up to the vote permission. -/
theorem optimisticLockAt_spec (hrun : ACRun proposer tr H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {i s : Nat} {D : Blk sp.n FGP} {CV : Set (Vote sp.n)}
    (ho : OptimisticLockAt tr y i s D CV) (K : CommitteeDict sp.n)
    (hPc : ∀ σ, ∀ v ∈ (tr.state y (i + 1)).pool σ, v.val ∈ K.committee σ) :
    tr.time i < sp.ts s + 2 * sp.Δ ∧ 3 * sp.committeeSize ≤ 4 * (voters CV).ncard ∧
      ∃ ell A, OptimisticPoint tr y i ell A ∧ D ∈ ell.frame.tree ∧
        (∀ v ∈ CV, v ∈ A.pool s ∧ v.slot = s ∧ AncR ell.frame D v.head) ∧
        (∀ v ∈ CV, v.val ∈ H → ∃ a ≤ i, ∃ e, VoteAt tr v.val a e ∧ e.msg = v) ∧
        voters CV ⊆ K.committee s := by
  obtain ⟨ell, A, hp, rfl, hsel, rfl⟩ := ho
  have hv : voters {v | v ∈ A.pool (sp.slot (tr.time i)) ∧ AncR ell.frame D v.head} =
      optimisticVoters sp A ell.frame (sp.slot (tr.time i)) D := by
    ext x
    exact ⟨fun ⟨v, ⟨hv, ha⟩, he⟩ => ⟨v, hv, he, ha⟩, fun ⟨v, hv, he, ha⟩ => ⟨v, ⟨hv, ha⟩, he⟩⟩
  refine ⟨optimisticSelect_time_lt hsel, hv ▸ optimisticSelect_pass hsel, ell, A, hp,
    optimisticSelect_mem_tree hsel, fun v hv => ⟨hv.1,
      optimisticPoint_pool_slot hrun.localRun hrun.vstart hy hp hv.1, hv.2⟩,
    fun v hv hh => (optimisticPoint_pool_vote hrun hy hp hv.1 hh).2, ?_⟩
  rintro x ⟨v, hv, rfl⟩
  exact hPc _ v (optimisticPoint_pool_post hrun.localRun hy hp _ hv.1)

/-- `lock_origin_readPoint`. From starts up to the vote permission. -/
theorem lock_origin_readPoint
    (hrun : ACRun proposer tr H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP} (hc : CastAt tr y i ℓ e) :
    ∀ l ∈ e.readPoint.locks, (e.msg.slot : Int) - 1 ≤ l.slot →
      ∃ (Φ : Frm sp.n FGP) (A : ACState sp.n) (D : Blk sp.n FGP), FrameOK Φ ∧ Φ.tree ⊆ U ∧
        D ∈ Φ.tree ∧ 3 * sp.committeeSize ≤ 4 * (optimisticVoters sp A Φ l.slot D).ncard ∧
        (∀ v ∈ A.pool l.slot, v.val ∈ H → v.slot = l.slot ∧
          ∃ j < i, ∃ e', VoteAt tr v.val j e' ∧ e'.msg = v) ∧
        (∃ k ≤ i, A.pool l.slot ⊆ (tr.state y (k + 1)).pool l.slot) ∧
        ∃ L ∈ U, L.root = l.block ∧ Anc U L D := by
  have hr := hrun.localRun
  intro l hl hsl
  have hslot := (castAt_spec hr hy hc).2.1
  obtain ⟨a, hai, D, hb, ⟨ℓ', hu⟩ | ⟨ℓ', A, hp, hs, hsel, hrcpt⟩⟩ :=
    readPoint_lock_write hr hrun.vstart hy hc hl
  · -- an update of its slot runs later
    have := update_slot_lt hr hy hc hai hu
    omega
  have hΦ := frameIn_of_callAt hr hy hp.1
  refine ⟨ℓ'.frame, A, D, hΦ.1, hΦ.2, optimisticSelect_mem_tree hsel,
    hs ▸ optimisticSelect_pass hsel, fun v hv hvH =>
      ⟨optimisticPoint_pool_slot hr hrun.vstart hy hp hv, ?_⟩,
    ⟨a, hai, optimisticPoint_pool_post hr hy hp _⟩, hb⟩
  rcases hrcpt with ha | h
  · obtain ⟨-, j, hj, h⟩ := optimisticPoint_pool_vote hrun hy hp hv hvH
    exact ⟨j, hj.trans_lt ha, h⟩
  · obtain ⟨j, hj, h⟩ := receipt_pool_vote hrun hy hp.1 h hv hvH
    exact ⟨j, hj.trans_le hai, h⟩

/-- **Read-point lock slots.** Every lock at the read point of an honest vote at cut `i` is of a
slot no later than the cut's: a stored lock was written at an earlier cut, by an optimistic check
of that cut's slot or by an update at `t_s + 6Δ`; the receipt's optimistic check writes the
cut's slot; unlocking keeps slots. -/
theorem readPoint_lock_slot_le
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP} (hc : CastAt tr y i ℓ e) :
    ∀ l ∈ e.readPoint.locks, l.slot ≤ sp.slot (tr.time i) := by
  intro l hl
  obtain ⟨a, hai, D, -, ⟨ℓ', hu⟩ | ⟨ℓ', A, -, hs, -⟩⟩ := readPoint_lock_write hr hini hy hc hl
  · have := update_slot_lt hr hy hc hai hu
    omega
  · exact hs ▸ slot_mono sp (hr.time_nonneg a) (hr.time_mono hai)

/-- A current-label read lock is below the common head of the strictly earlier
honest casts. The strict cut comes from the read point, not from an arbitrary
optimistic write (which may include its own post-cast admission). This is the
local causal step; it does not assume future unanimity or close the induction. -/
theorem current_read_lock_below_of_earlier_heads (hrun : ACRun proposer tr H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ell : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ell e) {l : Lock} (hl : l ∈ e.readPoint.locks)
    (hs : l.slot = e.msg.slot) (K : CommitteeDict sp.n) (hPK : CommitteeP K tr H)
    (hf : 4 * (K.committee e.msg.slot ∩ Hᶜ).ncard < 3 * sp.committeeSize)
    {P : Blk sp.n FGP} (hP : P ∈ U)
    (hIH : ∀ x ∈ H, ∀ k < i, ∀ e', VoteAt tr x k e' →
      e'.msg.slot = e.msg.slot → e'.msg.head = P.root)
    {B : Blk sp.n FGP} (hB : B ∈ U) (hBr : B.root = l.block) : Anc U B P := by
  obtain ⟨Φ, A, D, -, hΦU, -, hcnt, hpool, ⟨k₀, -, hsub⟩, L, hL, hLr, hLD⟩ :=
    lock_origin_readPoint hrun hy hc l hl (by omega)
  obtain rfl : L = B := hrun.localRun.coherent.1 hL hB (hLr.trans hBr.symm)
  obtain ⟨z, ⟨v, hv, rfl, R, hR, hRr, hDR⟩, hz⟩ :
      ∃ z ∈ optimisticVoters sp A Φ l.slot D, z ∈ H := by
    by_contra! hn
    have hle := Set.ncard_le_ncard (t := K.committee e.msg.slot ∩ Hᶜ) (fun z hz => ⟨by
      obtain ⟨v, hv, rfl, -⟩ := hz
      exact hs ▸ hPK.1 y hy (k₀ + 1) l.slot v (hsub hv), hn z hz⟩) (Set.toFinite _)
    omega
  obtain ⟨hvs, k, hki, e', he', hmsg⟩ := hpool v hv hz
  have hhead := hIH v.val hz k hki e' he' (by rw [hmsg, hvs, hs])
  obtain rfl : R = P := hrun.localRun.coherent.1 (hΦU hR) hP
    (hRr.trans ((congrArg Vote.head hmsg).symm.trans hhead))
  exact hLD.trans (hDR.mono hΦU)

end Consensus.Goldilocks.AC

end
