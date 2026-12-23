module
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Reach
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick

public section

/-! # Goldilocks Healing: run facts for the AC projection (H.2 (run))

The facts of a run (`Node.LocalRun`) that H.2 (run) reads on the AC projection `projAC`, beyond
those of `Compose/Run/{Groups,Handlers,Trees,Projection}`:

* `Σ.F` of an honest node moves only to descendants (`run_F_mono`);
* an FG acceptance is followed at the next cut by the `ac_on_block` of the block, which is not a
  restart, and every `ac_on_block` follows its FG acceptance, read on `projAC`
  (`ac_block_after`, `fg_accept_before`; C0.5 (b), `Compose.accept_next`,
  `Compose.acBlock_prev`);
* an `ac_on_tick` cut is a tick's and an `ac_on_message` cut a delivery's (`exec_ac_call`);
* a tick's first cut is its `ac_on_tick`, and for a proposer its second is `ac_proposal`, from
  the AC state the tick left (`tick_first_cut`, `tick_proposal_call`);
* C0.3 in a run: the own block of a proposal is accepted at once (`own_block_accepted`, from
  `Compose.group_step` and `Compose.honest_block_accepted`). -/

namespace Consensus.Goldilocks.Healing

open Node

variable {P : Params} {A : NodeAC P} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {H : Set (Fin P.n)} {sg : A.Msg → Fin P.n} {tr : RunTrace A}
  {proposer : Nat → Fin P.n} {ini : Fin P.n → A.State}

/-- `Σ.F` of an honest node moves only to descendants, inside the honest blocks. -/
theorem run_F_mono (h : Node.LocalRun proposer dg H sg tr ini)
    {y : Fin P.n} (hy : y ∈ H) {i i' : Nat}
    (hii : i ≤ i') : Anc (tr.HonestBlocks H) (tr.state y i).fg.F (tr.state y i').fg.F := by
  induction i', hii using Nat.le_induction with
  | base => exact .refl
  | succ i' _ ih =>
    refine ih.trans ?_
    by_cases hc : ∃ c, tr.CallAt y i' c
    · obtain ⟨c, hc⟩ := hc
      have hF := (Compose.chain_fg y (.cons (h.cutLaw y hy i' c hc) (.nil _))
        (Compose.fg_reachable h hy i')).2.2
      rw [← tr.state_succ_of_call hc] at hF
      exact Anc.mono (fun X hX => ⟨y, hy, i' + 1, hX⟩) hF
    · rw [tr.state_succ_of_not fun c hc' => hc ⟨c, hc'⟩]

/-- **An FG acceptance is followed by its `ac_on_block`** at the next cut, at the same time;
that cut is not a restart. -/
theorem ac_block_after (h : Node.LocalRun proposer dg H sg tr ini)
    {y : Fin P.n} (hy : y ∈ H) {k : Nat}
    {B : A.Blk} (ha : tr.AcceptAt y k B) :
    tr.projAC.AcceptAt y (k + 1) B ∧ tr.time (k + 1) = tr.time k ∧
      ¬ tr.RestartAt y (k + 1) := by
  obtain ⟨ℓ, hcall, hc, ht⟩ := Compose.accept_next h hy ha
  refine ⟨⟨ℓ, Compose.projAC_callAt.2 hcall, hc⟩, ht, ?_⟩
  rintro ⟨ℓ', hc', hr⟩
  have := hc'.2.symm.trans hcall.2
  simp only [Option.some.injEq, Cut.ac.injEq] at this
  rw [this, hc] at hr
  cases hr

/-- **An `ac_on_block` follows its FG acceptance** at the previous cut, at the same time. -/
theorem fg_accept_before (h : Node.LocalRun proposer dg H sg tr ini)
    {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {B : A.Blk} (ha : tr.projAC.AcceptAt y i B) :
    ∃ k, i = k + 1 ∧ tr.AcceptAt y k B ∧ tr.time k = tr.time i := by
  obtain ⟨ℓ, hc, hcall⟩ := ha
  exact Compose.acBlock_prev h hy (Compose.projAC_callAt.1 hc) hcall

/-! ### The cuts of ticks and deliveries -/

/-- The cuts of a tick: the AC's tick, the proposal step's cuts, the FG update's cuts. -/
theorem onTick_eq (y : Fin P.n) (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool) :
    (onTick proposer dg y st t x fgDue).2 = (tickStep proposer dg y st t x .acTick).2 ++
      (tickStep proposer dg y (tickStep proposer dg y st t x .acTick).1 t x .proposal).2 ++
      (if fgDue then (tickStep proposer dg y
        (tickStep proposer dg y (tickStep proposer dg y st t x .acTick).1 t x .proposal).1 t x
        .fgUpdate).2 else []) := by
  exact Compose.onTick_cuts proposer dg y st t x fgDue

/-- In the cuts of an event, an `ac_on_tick` cut is a tick's and an `ac_on_message(m)` cut is the
delivery of `m`'s. -/
theorem exec_ac_call (y : Fin P.n) (st : NodeState A) (t : Time) (e : Event A) {ℓ : ACLabel A}
    (hm : Cut.ac ℓ ∈ (exec proposer dg y st t e).2) :
    (ℓ.call = .tick → ∃ x fgDue, e = .tick x fgDue) ∧
      ∀ m, ℓ.call = .message m → e = .message m := by
  have he := Compose.event_of_mem_exec proposer dg y st t e hm
  exact ⟨fun hc => by simpa only [hc] using he,
    fun m hc => by simpa only [hc] using he⟩

/-- The first cut of a tick is its `ac_on_tick`. -/
theorem tick_first_cut {y : Fin P.n} {j : Nat} {t : Time} {x : Nat} {fgDue : Bool}
    (hg : tr.GroupAt proposer dg y j t (.tick x fgDue)) :
    tr.CallAt y j (acCall y (tr.state y j) t .tick).2 ∧ tr.time j = t :=
  Compose.group_cut hg (Compose.onTick_getElem_zero proposer dg y (tr.state y j) t x fgDue)

/-- The proposal step's cuts, when `ac_proposal` returns a proposal: its cut, then the own
block's `on_block`. -/
theorem proposal_cuts_some {y : Fin P.n} {st : NodeState A} {t : Time} {x : Nat}
    (hP : Proposes proposer y t)
    {d : DutyHead P.n (List (FG.Att P.n)) A.Payload} {pay : A.Payload}
    (hr : (Node.acProposal st t).2.2 = some (d, pay)) :
    (tickStep proposer dg y st t x .proposal).2 = (Node.acProposal st t).2.1 ::
      (onBlock y (Node.acProposal st t).1 t
        (mkBlock dg y (Node.acProposal st t).1.fg t x d.head pay)).2 := by
  simp only [Node.tickStep, hP, ↓reduceIte, hr, Node.proposeBlock]

/-- The cut after a tick's `ac_on_tick`, for a proposer: `ac_proposal`, from the AC state the
tick left. -/
theorem tick_proposal_call (h : Node.LocalRun proposer dg H sg tr ini)
    {y : Fin P.n} (hy : y ∈ H) {j : Nat}
    {t : Time} {x : Nat} {fgDue : Bool}
    (hg : tr.GroupAt proposer dg y j t (.tick x fgDue))
    (hP : Proposes proposer y t) :
    tr.CallAt y (j + 1)
        (Node.acProposal (tickStep proposer dg y (tr.state y j) t x .acTick).1 t).2.1 ∧
      tr.time (j + 1) = t ∧
      (tr.state y (j + 1)).ac = (tickStep proposer dg y (tr.state y j) t x .acTick).1.ac := by
  obtain ⟨hc, ht⟩ := Compose.group_cut hg
    (Compose.onTick_getElem_one_of_proposes proposer dg y (tr.state y j) t x fgDue hP)
  obtain ⟨hc0, ht0⟩ := tick_first_cut hg
  refine ⟨hc, ht, ?_⟩
  rw [tr.state_succ_of_call hc0]
  have hl := h.cutLaw y hy j _ hc0
  rw [ht0] at hl
  obtain ⟨-, hstep, -, -⟩ := hl
  exact (congrArg Prod.fst hstep).symm

/-- **C0.3 in a run: the own block of a proposal is accepted** at once, at the cut after the
`ac_proposal` cut, from the node's AC start `ini y` at which the AC meets the requirements
(`{A with initial := ini y}`; at the initial starts, the requirements themselves). -/
theorem own_block_accepted (h : Node.LocalRun proposer dg H sg tr ini) {y : Fin P.n}
    (hq : ({ A with initial := ini y } : NodeAC P).Requirements)
    (hroot : (P.genesisBlock A.genesisPayload).RootOk dg) (hnc : Compose.NoCollRun dg tr)
    (hy : y ∈ H) {j : Nat} {t : Time} {x : Nat} {fgDue : Bool}
    (hg : tr.GroupAt proposer dg y j t (.tick x fgDue)) (hP : Proposes proposer y t)
    {d : DutyHead P.n (List (FG.Att P.n)) A.Payload} {pay : A.Payload}
    (hr : (Node.acProposal (tickStep proposer dg y (tr.state y j) t x .acTick).1 t).2.2 =
      some (d, pay)) :
    tr.AcceptAt y (j + 2) (mkBlock dg y
      (Node.acProposal (tickStep proposer dg y (tr.state y j) t x .acTick).1 t).1.fg
        t x d.head pay) ∧
      tr.time (j + 2) = t := by
  set st₁ := (tickStep proposer dg y (tr.state y j) t x .acTick).1 with hst₁
  set B := mkBlock dg y (Node.acProposal st₁ t).1.fg t x d.head pay with hB
  -- the third cut of the tick is the `on_block` of the own block
  obtain ⟨acc, h2, hacc⟩ : ∃ acc, (exec proposer dg y (tr.state y j) t (.tick x fgDue)).2[2]? =
      some (.fg (.block B acc)) ∧
      ((∃ fg', (Node.acProposal st₁ t).1.fg.onBlock B = some fg') → acc = true) := by
    have hs : ¬ P.slotOf t < B.slot := lt_irrefl _
    have h0 : (tickStep proposer dg y (tr.state y j) t x .acTick).2 =
        [(acCall y (tr.state y j) t .tick).2] := rfl
    change ∃ acc, (onTick proposer dg y (tr.state y j) t x fgDue).2[2]? = _ ∧ _
    rw [onTick_eq, proposal_cuts_some hP hr, h0, ← hst₁, ← hB]
    cases hb : (Node.acProposal st₁ t).1.fg.onBlock B <;> simp [Node.onBlock, hs, hb]
  obtain ⟨hc, ht⟩ := Compose.group_cut hg h2
  obtain ⟨⟨st, τ, ph⟩, hR, rfl, hS⟩ := Compose.group_step h hy hg
  obtain ⟨-, -, -, -, -, -, hok⟩ :=
    Compose.honest_block_accepted_from proposer dg y hq hroot _ _ t x fgDue hR hS hP d pay hr
  have hsub : insert B (tr.state y j).fg.tree ⊆
      insert (P.genesisBlock A.genesisPayload) {B | tr.Occurs B} :=
    Set.insert_subset (Set.mem_insert_of_mem _ ⟨y, j + 2, acc, hc⟩) (Compose.tree_subset_run h hy j)
  obtain rfl := hacc (hok (Compose.NoCollOn.mono hnc hsub)).2
  exact ⟨hc, ht⟩

end Consensus.Goldilocks.Healing

end
