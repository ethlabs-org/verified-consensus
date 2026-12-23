module
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Kernel.SuffixRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy`: the anchor facts of a proposal

The run facts the growing-fault pivot of an honest proposal builds on: walks and anchors of a frame,
the restarts of a proposer (`proposal_call_restarts`), the tick of an `ac_proposal` call
(`proposal_call_in_tick`), the honest votes cast at a slot start (`vote_at_slot_start`), no honest
optimistic check of slot `s` before the proposal (`proposal_no_optimistic_of`), and the slots of the
proposer's stored locks (`proposal_locks_slot_of`).
-/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Payload)

variable {sp : ACParams}

/-! ### Blocks and walks -/

section Walk

variable {FGP : Type}

/-- A descendant inside the tree of a block of the tree is in the tree. -/
theorem mem_of_anc_left {Φ : AC.Frm sp.n FGP} {A B : AC.Blk sp.n FGP} (h : Φ.Anc A B)
    (hA : A ∈ Φ.tree) : B ∈ Φ.tree := by
  by_cases hAB : A = B
  · exact hAB ▸ hA
  · exact (Anc.mem h hAB).2

/-- A block between two blocks of a well-formed frame's tree (ancestry in a coherent `U` holding
the tree) is in the tree. -/
theorem mem_between {U : Set (AC.Blk sp.n FGP)} (hU : Coherent U) {Φ : AC.Frm sp.n FGP}
    (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ U) {A B C : AC.Blk sp.n FGP} (hA : A ∈ Φ.tree)
    (hC : C ∈ Φ.tree) (hAB : Anc U A B) (hBC : Anc U B C) : B ∈ Φ.tree :=
  AC.frame_mem_of_between sp hU hΦ hΦU hC hBC (((hΦ.rooted.2 A hA).mono hΦU).trans hAB)

/-- A proper ancestor of a block is an ancestor of its parent. -/
theorem anc_parent {U : Set (AC.Blk sp.n FGP)} (hU : Coherent U)
    {A B Q : AC.Blk sp.n FGP} (h : Anc U A B) (hne : A ≠ B) (hBQ : B.parent = some Q.root)
    (hQ : Q ∈ U) : Anc U A Q := by
  rcases Relation.ReflTransGen.cases_tail h with heq | ⟨Y, hAY, hY⟩
  · exact absurd heq.symm hne
  obtain rfl : Y = Q := hU.1 hY.1 hQ (Option.some_injective _ (hY.2.2.symm.trans hBQ))
  exact hAY

/-- The anchor is a live lock block or `fc_root`. -/
theorem anchor_mem (Φ : AC.Frm sp.n FGP) (A : AC.ACState sp.n) (t : Time) :
    AC.getAnchor sp A Φ t ∈ AC.liveLockBlocks sp A.locks Φ t ∪ {Φ.F} := by
  exact AC.getAnchor_mem_liveLockBlocks_union_finalized A t

/-- The anchor of a well-formed frame is in its tree. -/
theorem anchor_tree {Φ : AC.Frm sp.n FGP} (hΦ : FrameOK Φ) (A : AC.ACState sp.n)
    (t : Time) : AC.getAnchor sp A Φ t ∈ Φ.tree := by
  exact AC.getAnchor_mem hΦ.rooted.1 A t

/-- The duty head of a proposal is the walk of the full viable tree from its start, the anchor
after the proposal's unlocking. -/
theorem acProposal_walk {A : AC.ACState sp.n} {Φ : AC.Frm sp.n FGP} {t : Time}
    {d : DutyHead sp.n FGP (Payload sp.n)} {pay : Payload sp.n}
    (h : (AC.acProposal sp A Φ t).2 = some (d, pay)) :
    ∃ A₁ : AC.ACState sp.n,
      A₁.locks = AC.unlock sp A.locks Φ t ((sp.slot t : Int) - 1) (AC.View.ofLists pay) ∧
      d.start = AC.getAnchor sp A₁ Φ t ∧
      d.head = AC.getHead sp A₁ Φ t (Φ.viableTree Φ.tree) (AC.View.ofLists pay)
        ((sp.slot t : Int) - 1) := by
  obtain ⟨rfl, rfl⟩ := AC.acProposal_data h
  exact ⟨_, rfl, rfl, rfl⟩

/-- The proposal walk goes from its start, in the tree, to the duty head. -/
theorem acProposal_start_anc_head {A : AC.ACState sp.n} {Φ : AC.Frm sp.n FGP} (hΦ : FrameOK Φ)
    {t : Time} {d : DutyHead sp.n FGP (Payload sp.n)} {pay : Payload sp.n}
    (h : (AC.acProposal sp A Φ t).2 = some (d, pay)) : d.start ∈ Φ.tree ∧ Φ.Anc d.start d.head := by
  exact AC.acProposal_ancestry hΦ h

/-- Two vote times: a regular origin of label `m` (written at `t_m + 6Δ`) before a slot-`s` vote
(at most `t_s + Δ`) has `m + 2 ≤ s`. -/
theorem ts_add_two_le {m s : Nat}
    (h : sp.ts (m : Int) + 6 * sp.Δ ≤ sp.ts (s : Int) + sp.Δ) : m + 2 ≤ s := by
  have hΔ := sp.toParams.hΔ
  simp only [ACParams.ts] at h
  by_contra hc
  have h1 : (s : Int) ≤ m + 1 := by omega
  linarith only [h, sp.toParams.hΔ, mul_le_mul_of_nonneg_left h1 sp.toParams.hΔ.le]

end Walk

/-! ### Over a run -/

variable {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- The proposer's restarts up to its proposal are at or before `t_{s−1}`: `ac_proposal` runs
joined, and keeps the restart time. -/
theorem proposal_call_restarts {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {p : Fin sp.n} (hp : p ∈ H) {i : Nat} {ℓp : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay)) :
    ∀ c ≤ i, tr.projAC.RestartAt p c →
      tr.projAC.time c ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) := by
  exact ServiceKernel.proposal_call_restarts
    (goldilocks_ac_projection_from hrun hnc).localRun hp hc hcall hd

/-- **The AC cuts of a tick by position** (C0.4): `ac_on_tick`, `ac_to_fg`, and for the slot's
proposer `ac_proposal` second and its own block's `ac_on_block` later. -/
private theorem tick_ac_positions {y : Fin sp.n} {st : NodeState (goldilocksNode sp)}
    {t : Time} {x c : Nat} {fgDue : Bool} {ℓ : ACLabel (goldilocksNode sp)}
    (h : (Node.exec proposer dg y st t (.tick x fgDue)).2[c]? = some (Cut.ac ℓ)) :
    ℓ.call = .tick ∨ ℓ.call = .toFG ∨
      (Node.Proposes proposer y t ∧
        ((ℓ.call = .proposal ∧ c = 1) ∨ (ℓ.call ≠ .proposal ∧ 2 ≤ c))) := by
  have hm := List.mem_of_getElem? h
  obtain ⟨hidx, hblk⟩ := onTick_ac_index y st t x fgDue h
  by_cases hpr : Node.Proposes proposer y t
  · have he := event_of_mem_exec (A := goldilocksNode sp) proposer dg y st t _ hm
    cases hcall : ℓ.call with
    | tick => exact Or.inl rfl
    | toFG => exact Or.inr (Or.inl rfl)
    | proposal => exact Or.inr (Or.inr ⟨hpr, Or.inl ⟨rfl, hidx hcall⟩⟩)
    | block B => exact Or.inr (Or.inr ⟨hpr, Or.inr ⟨by simp, not_lt.1 fun hc =>
        hblk (Nat.le_of_lt_succ hc) B hcall⟩⟩)
    | _ => simp [hcall] at he
  · -- without a proposal duty the tick has no other cuts than `ac_on_tick` and the update's
    obtain ⟨ℓt, pc, uc, hlt, hcs, hpc, hupdate⟩ :=
      @tick_order sp.toParams (goldilocksNode sp) proposer dg y st t x fgDue
    obtain ⟨-, rfl⟩ := hpc.resolve_right fun h => hpr h.1
    change Cut.ac ℓ ∈ (Node.onTick (A := goldilocksNode sp) proposer dg y st t x fgDue).2 at hm
    rw [hcs] at hm
    cases fgDue <;> simp only [Bool.false_eq_true, ↓reduceIte] at hupdate
    · subst hupdate
      simp only [List.append_nil, List.mem_singleton, Cut.ac.injEq] at hm
      exact Or.inl (hm ▸ hlt)
    · obtain ⟨ℓu, hlu, rfl | ⟨C, rfl⟩ | ⟨C, a, rfl⟩⟩ := hupdate <;>
        simp only [List.nil_append, List.mem_cons, List.not_mem_nil, Cut.ac.injEq, reduceCtorEq,
          or_false] at hm <;>
        rcases hm with rfl | rfl <;> simp only [hlt, hlu, true_or, or_true]

/-- An honest `ac_proposal` call is the second cut of its node's tick at its time, in which the node
proposes (C0.4). -/
theorem proposal_call_in_tick {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    {p : Fin sp.n} (hp : p ∈ H) {i : Nat} {ℓp : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal) :
    ∃ g x fgDue, tr.GroupAt proposer dg p g (tr.time i) (.tick x fgDue) ∧
      Node.Proposes proposer p (tr.time i) ∧ i = g + 1 ∧
      1 < (Node.exec proposer dg p (tr.state p g) (tr.time i) (.tick x fgDue)).2.length := by
  obtain ⟨g, e, k, hg, hi, hk⟩ := call_in_group hrun.toLocalRun hp (projAC_callAt.1 hc)
  obtain ⟨x, fgDue, rfl⟩ :=
    exec_ac_proposal _ _ _ _ (List.mem_of_getElem? hk) hcall
  have hlen := (List.getElem?_eq_some_iff.1 hk).1
  rcases tick_ac_positions hk with h | h | ⟨hpr, ⟨-, rfl⟩ | ⟨h, -⟩⟩
  · simp [hcall] at h
  · simp [hcall] at h
  · exact ⟨g, x, fgDue, hg, hpr, hi, hlen⟩
  · exact absurd hcall h

/-- **An honest vote cast at `t_s`, no later than the last cut of an honest tick at `t_s`, is the
slot proposer's**, in its own tick after `ac_proposal`: the vote's call is in a group that precedes
that tick or is it (phase order), so in a tick, where at `t_s` only the slot's proposer's own block
casts a vote (C0.4). -/
theorem vote_at_slot_start {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {s : Nat} {y : Fin sp.n} (hy : y ∈ H) {g x : Nat} {fgDue : Bool}
    (hgy : tr.GroupAt proposer dg y g (sp.ts s) (.tick x fgDue)) {u : Fin sp.n} (hu : u ∈ H)
    {j : Nat} {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC u j ℓ e) (htj : tr.time j = sp.ts s)
    (hjg : j < g + (Node.exec proposer dg y (tr.state y g) (sp.ts s) (.tick x fgDue)).2.length) :
    Node.Proposes proposer u (sp.ts s) ∧
      ∃ g' x' fgDue', tr.GroupAt proposer dg u g' (sp.ts s) (.tick x' fgDue') ∧ g' + 2 ≤ j := by
  have hl := hrun.toLocalRun
  obtain ⟨g', eu, k, hg, hjeq, hk⟩ := call_in_group hl hu (projAC_callAt.1 hc.1)
  rw [htj] at hg hk
  obtain ⟨htick, hnp, hnt, hnr⟩ := honest_vote_call hrun hnc hu hc
  have hph : eu.phase ≤ 1 := by
    rcases lt_trichotomy g' g with h | rfl | h
    · have := hl.phase_order _ hu _ hy g' g (sp.ts s) eu _ hg hgy h
        (.inr (not_ownPublicationAt_of_ac_cut hg hk))
      simpa [Node.Event.phase] using this
    · obtain ⟨_, hn₁⟩ := (group_call hg).1
      obtain ⟨_, hn₂⟩ := (group_call hgy).1
      obtain rfl : u = y := hn₁.1.symm.trans hn₂.1
      rw [group_phase hg hgy]
      simp [Node.Event.phase]
    · exact absurd (group_start hgy hg h.le (by omega)) h.ne'
  cases eu with
  | tick xu fgDueu =>
    rcases tick_ac_positions hk with h | h | ⟨hpu, ⟨h, -⟩ | ⟨-, hk2⟩⟩
    · have h5 := htick h
      rw [htj, show sp.slot (sp.ts s) = s by simpa using (AC.slot_arithmetic sp s).1 0 (by omega)]
        at h5
      linarith only [h5, sp.toParams.hΔ]
    · exact absurd h hnt
    · exact absurd h hnp
    · exact ⟨hpu, g', xu, fgDueu, hg, by omega⟩
  | restart =>
    have hmem := List.mem_of_getElem? hk
    simp only [Node.exec, Node.restart, Node.acCall, List.mem_singleton, Cut.ac.injEq] at hmem
    exact absurd (by rw [hmem]) hnr
  | _ => simp [Node.Event.phase] at hph

/-- **No honest optimistic check of slot `s` selects a block before the proposal**: its at least
`3n/4` voters include an honest one (`2f < n`), whose slot-`s` vote is in the checker's pool, cast
at a cut no later (`AC.optimisticPoint_pool_vote`), at `t_s`. Such a vote is the slot proposer's,
cast in its tick after `ac_proposal` (`vote_at_slot_start`), so after cut `i`. -/
theorem proposal_no_optimistic_of {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {s : Nat} {K : AC.CommitteeDict sp.n} (hP : AC.CommitteeP K tr.projAC H)
    (hfK : 2 * (K.committee s ∩ Hᶜ).ncard < sp.committeeSize)
    {p : Fin sp.n} (hp : p ∈ H) {i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt p i ℓp)
    (hcall : ℓp.call = .proposal) (hti : tr.time i = sp.ts s) :
    ∀ x ∈ H, ∀ k' < i, ∀ C CV, ¬ AC.OptimisticLockAt tr.projAC x k' s C CV := by
  intro z hz c hci C CV hO
  have hr' := goldilocks_ac_projection_from hrun hnc
  have hr := hr'.localRun
  obtain ⟨gi, xi, fgDuei, hgi, hpr, hig, hlen⟩ := proposal_call_in_tick hrun hp hc hcall
  rw [hti] at hgi hpr hlen
  obtain ⟨ℓO, AO, hpt, hslc, hsel, -⟩ := hO
  have h34 := AC.optimisticSelect_pass hsel
  rw [hslc] at h34
  -- no honest validator is among its voters
  have hsub : AC.optimisticVoters sp AO ℓO.frame s C ⊆ K.committee s ∩ Hᶜ := by
    rintro u ⟨v, hv, rfl, -⟩
    refine ⟨hP.2 z hz c ℓO AO hpt s v hv, fun huH => ?_⟩
    obtain ⟨hvs, j', hj', e', ⟨ℓ', hcv⟩, rfl⟩ := AC.optimisticPoint_pool_vote hr' hz hpt hv huH
    have hsl' : sp.slot (tr.projAC.time j') = s := (AC.castAt_spec hr huH hcv).2.1.symm.trans hvs
    have htj : tr.time j' = sp.ts s :=
      le_antisymm (hti ▸ hrun.time_mono (hj'.trans hci.le))
        ((AC.ts_le_iff_le_slot sp (hr.time_nonneg j') (s : Int)).2 (by rw [hsl']))
    obtain ⟨hpu, g, xu, fgDueu, hg, hgj⟩ :=
      vote_at_slot_start hrun hnc hp hgi huH hcv htj (by omega)
    rw [show e'.msg.val = p from hpu.2.2.symm.trans hpr.2.2] at hg
    have := hrun.tick_unique p hp g gi (sp.ts s) ⟨xu, fgDueu, hg⟩ ⟨xi, fgDuei, hgi⟩
    omega
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

set_option linter.unusedVariables false in
/-- **The proposer has no stored lock of slot `s` or later**: a stored lock sits below an origin
of its slot before the proposal (`lock_origin`); a regular one of label at least `s` is written
after `t_s`, an optimistic one has the slot of its time, at most `s`, and not `s`
(`proposal_no_optimistic_of`). -/
theorem proposal_locks_slot_of {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {p : Fin sp.n} (hp : p ∈ H) {s i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) {K : AC.CommitteeDict sp.n}
    (hP : AC.CommitteeP K tr.projAC H)
    (hfK : 2 * (K.committee s ∩ Hᶜ).ncard < sp.committeeSize) :
    ∀ l ∈ (tr.state p i).ac.locks, l.slot < s := by
  have hr := (goldilocks_ac_projection_from hrun hnc).localRun
  intro l hl
  obtain ⟨-, -, -, O, hO, -⟩ := lock_origin hrun hnc hp i l hl
  obtain ⟨x, hx, k', hki, CV, hR | hOp⟩ := originBefore_iff.1 hO
  · obtain ⟨-, ⟨-, -, htk, -⟩, -⟩ := hR
    have : tr.projAC.time k' ≤ sp.ts s := hti ▸ hrun.time_mono hki.le
    have := ts_add_two_le (sp := sp) (m := l.slot) (s := s)
      (by linarith only [htk, this, sp.toParams.hΔ])
    omega
  · obtain ⟨-, -, -, hsk, -⟩ := id hOp
    have hle := AC.slot_mono sp (hr.time_nonneg k') (hti ▸ hrun.time_mono hki.le)
    rw [hsk, show sp.slot (sp.ts s) = s by simpa using (AC.slot_arithmetic sp s).1 0 (by omega)]
      at hle
    refine hle.lt_of_ne fun hls => ?_
    exact proposal_no_optimistic_of hrun hnc hP hfK hp hc hcall hti x hx k' hki O CV (hls ▸ hOp)

end Consensus.Goldilocks.Compose

end
