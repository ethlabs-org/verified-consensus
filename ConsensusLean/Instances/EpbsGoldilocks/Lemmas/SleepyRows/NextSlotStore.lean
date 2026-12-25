module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ServiceStamps
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # A line held honestly before a voting deadline is stored before the next freeze

The service (`ACService.relay`) analogue of `line_stored_before_freeze_call`: a block in an honest
store by the cutoff of the slot before reaches a next-slot caster before its freeze
(`cast_line_stored_svc`). Every FULL ancestor of such a block was then sampled before the voting
deadline, in the state the cast reads, and the recorded cast walk's domain covers the line, given a
viable head of the whole frame above the block. Composed with the majority and the anchor
comparability, the emitted HEAD is at or above the block (`nextSlot_cast_above`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An honestly held earlier block is stored by a later caster before the freeze**: a block in an
honest store by the cutoff of the slot before the cast's reaches the caster, which has not restarted
since that slot's start, before the freeze, when it is above the caster's finalized block. -/
theorem cast_line_stored_svc (hv : (epbsSystem ep V).Valid r) {g stop : Time}
    (svc : ACService r g stop) {v : V} {j : Nat} (hy : r.2.point.HonestAt v (evtTime r j))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) (hs : 0 < a.slot)
    (hjb : evtTime r j ≤ stop) (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    {w : V} {i : Nat} (hil : i ≤ r.2.events.length) (hw : r.2.point.HonestAt w (r.2.cutTime i))
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r w i).node.fg.tree)
    (hi : r.2.cutTime i ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC)
    (hF : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F B) :
    ∃ k ≤ j, B ∈ (Reads.atCut r v k).node.fg.tree ∧
      r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
        ((Family.params (Reads.atCut r v j)).slot q.time) := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨⟨-, -, e, he, -⟩, -, hj, -⟩ := head_cast_sends hv hq ha
  rw [(cast_times hv hq ha hs).2.1]
  rw [show (a.slot : Time) = ((a.slot - 1 : Nat) : Time) + 1 by
    exact_mod_cast (by omega : a.slot = a.slot - 1 + 1), mul_add, mul_one] at hj
  have hd : max (r.2.cutTime i) (4 * r.1.ΔAC * (a.slot - 1 : Nat)) + r.1.ΔAC ≤
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC := by
    linarith [max_le hi (by linarith : 4 * r.1.ΔAC * ((a.slot - 1 : Nat) : Time) ≤ _)]
  obtain ⟨k, hk, hBk, hlt⟩ := early_cut_of_service hv svc hil hw hB hy (List.length_pos_of_mem he)
    (head_cast_restarts hv hq ha) (hg.trans (le_max_right _ _))
    (hd.trans ((by linarith : _ ≤ evtTime r j).trans hjb)) (hd.trans (by linarith)) hF
  exact ⟨k, hk, hBk, hlt.trans_le hd⟩

/-- **The cast frame's routine facts** for `nextSlot_cast_above`: every frame block is above the
frame root, frame ancestry raises slots, and a frame block below the copy of a block stored at an
earlier cut `k ≤ j` has a stored copy at `k`. -/
theorem castFrame_line (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) :
    (∀ B ∈ q.frame.tree, q.frame.Anc q.frame.F B) ∧
    (∀ X Y, q.frame.Anc X Y → X = Y ∨ X.slot < Y.slot) ∧
    ∀ {k : Nat}, k ≤ j → ∀ {B₀ Bx : Beacon (Fintype.card V)},
      B₀ ∈ (Reads.atCut r v k).node.fg.tree → Bx ∈ q.frame.tree → Bx.root = B₀.root →
      ∀ B' ∈ q.frame.tree, q.frame.Anc B' Bx →
        ∃ D ∈ (Reads.atCut r v k).node.fg.tree, D.root = B'.root := by
  obtain ⟨st, hr, hbt, hf, hlo, -, -, -, -⟩ := Family.castStore_in_cut hq ha
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) st.tree :=
    (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1.1
  have hbound : BoundTree q.frame.tree := by
    rw [hf]
    exact boundTree_erase (boundTree_iff.mpr fun C hC P hP hp =>
      boundTree_iff.mp hbt C hC.1 P hP.1 hp)
  refine ⟨?_, ?_, ?_⟩
  · rw [hf]
    rintro _ ⟨X, ⟨-, hFX⟩, rfl⟩
    exact anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict .refl hFX)
  · intro X Y h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ he ih =>
      obtain ⟨st', hbind⟩ := boundTree_iff.mp hbound _ he.2.1 _ he.1 he.2.2
      rcases ih with rfl | h
      · exact Or.inr hbind.2.1
      · exact Or.inr (h.trans hbind.2.1)
  · intro k hkj B₀ Bx hB₀ hBx hBxr B' hB' hB'x
    have hRk := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v k)).1
    have hsub : (Reads.atCut r v k).node.fg.tree ⊆ st.tree :=
      fun D hD => hlo (Family.fg_blocks_mono hv v hkj hD)
    -- walk down the frame path from `Bx`, one stored parent at a time
    suffices key : ∀ {Y}, q.frame.Anc B' Y → (∃ D ∈ (Reads.atCut r v k).node.fg.tree,
        D.root = Y.root) → ∃ D ∈ (Reads.atCut r v k).node.fg.tree, D.root = B'.root from
      key hB'x ⟨B₀, hB₀, hBxr.symm⟩
    intro Y h
    induction h with
    | refl => exact id
    | @tail Z Y _ he ih =>
      rintro ⟨D, hD, hDr⟩
      obtain ⟨-, hY, hpar⟩ := he
      rw [hf] at hY
      obtain ⟨E, hE, rfl⟩ := hY
      obtain rfl : D = E := hinj (hsub hD) hE.1 hDr
      obtain ⟨Q, hQ, hQr⟩ := Store.parent_held hRk hD hpar
      exact ih ⟨Q, hQ, hQr⟩

/-- **An honest next-slot HEAD cast is at or above an early-stored previous-slot block**
(pieces (4) and (5) composed). Inputs beyond the cast: the block `B₀` stored by the caster at a
cut before the freeze with its frame copy `Bx`; the recorded anchor comparable with
`⟨B₀, PENDING⟩`; the majority interface of `walk_through_of_majority` for `⟨B₀, PENDING⟩`; a
viable head of the whole cast frame above `Bx`. That head puts the line to `Bx` in the viable tree
of the voter's restricted domain set, so the recorded walk's domain holds every node below `B₀`
(`dq_on_line`), as the majority walk needs. -/
theorem nextSlot_cast_above (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {aq : Node} {dq : Node → Prop} (hqd : q.walkDomain = some (aq, dq))
    {k : Nat} (hkj : k ≤ j) {B₀ : Beacon (Fintype.card V)}
    (hB₀k : B₀ ∈ (Reads.atCut r v k).node.fg.tree)
    (hkf : r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
      ((Family.params (Reads.atCut r v j)).slot q.time))
    {Bx : Beacon (Fintype.card V)} (hBx : Bx ∈ q.frame.tree) (hBxr : Bx.root = B₀.root)
    (hBs : Bx.slot + 1 = a.slot) (hB₀s : B₀.slot < a.slot)
    (hcmp : Extends q.frame aq ⟨B₀.root, .pending⟩ ∨ Extends q.frame ⟨B₀.root, .pending⟩ aq)
    (H K : Finset (Fin (Fintype.card V))) (hHK : H ⊆ K) (hPK : q.heads.participants ⊆ K)
    (hMaj : K.card < 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
      Extends q.frame ⟨B₀.root, .pending⟩ c.target ∧ ∀ c' ∈ q.heads.held, c'.signer = k → c' = c)
    {W : Beacon (Fintype.card V)} (hW : W ∈ q.frame.tree) (hWv : W ∈ q.frame.viableHeads)
    (hBW : q.frame.Anc Bx W) :
    Extends q.frame ⟨B₀.root, .pending⟩ a.target := by
  obtain ⟨A, ⟨-, hKeep, hEnv, hObs⟩, -, -, -, -, hinj, hWI, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq ha
  obtain ⟨st, hr, hbt, hf, -, -, -, -, -⟩ := Family.castStore_in_cut hq ha
  have hTree : q.frame.tree.Finite := hf ▸ AC.erase_finite hr
  have hF : q.frame.F ∈ q.frame.tree := hf ▸ AC.erase_F_mem hr
  have hx : (⟨B₀.root, .pending⟩ : Node) = ⟨Bx.root, .pending⟩ := by rw [hBxr]
  have hFx : Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨Bx.root, .pending⟩ := by
    rw [hf]
    exact AC.erase_anchored hbt _ (hf ▸ ⟨Bx, hBx, rfl⟩)
  let sp := Family.params (Reads.atCut r v j)
  have hjl := (head_cast_sends hv hq ha).1.2.1
  obtain ⟨hst, -, hdl⟩ := cast_times hv hq ha (by omega)
  obtain ⟨hFrame, hAncSlot, hlineK⟩ := castFrame_line hv hq ha
  have hline := hlineK hkj hB₀k hBx hBxr
  have hchecks := cast_full_checks_of_early_cut hv hq ha (by omega) hkj hB₀k hB₀s hKeep hEnv
    hObs hkf hinj
  have hrooted : ∃ B ∈ q.frame.tree, B.root = (⟨B₀.root, .pending⟩ : Node).root := ⟨Bx, hBx, hBxr⟩
  -- a block below `B₀` is below its frame copy
  have copy : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .pending⟩ ⟨B₀.root, .pending⟩ →
      q.frame.Anc B Bx := by
    intro B hB hBp
    obtain ⟨D, hD, hDr, hBD⟩ := anc_of_extends hinj hB hBp
    obtain rfl : D = Bx := hinj hD hBx (hDr.trans hBxr.symm)
    exact hBD
  -- the line below the block is in the viable tree of the restricted domain set
  have hViable : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .pending⟩ ⟨B₀.root, .pending⟩ →
      B ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time) := by
    intro B hB hBp
    refine viable_voterDomainSet_of_witness hAncSlot
      (fun X hX => hst ▸ cast_frame_slot_le hv hq ha X hX) (by rw [hst]; exact hBs)
      (fun B' hB' hB'B => ?_) hW hWv hBW B hB (hFrame B hB) (copy B hB hBp)
    obtain ⟨E, hE, hEr⟩ := hline B' hB' hB'B
    rw [← hEr]
    exact cast_pending_stamp_of_early_cut hv hjl hkj hE hkf hKeep
  -- a FULL node of the line is that of a frame block
  have full {y : Node} (hy : Extends q.frame y ⟨B₀.root, .pending⟩) (hyf : y.status = .full) :
      ∃ B ∈ q.frame.tree, y = ⟨B.root, .full⟩ := by
    obtain ⟨B, hB, hBr⟩ := root_of_extends_left hrooted hy
    exact ⟨B, hB, by rw [hBr, ← hyf]⟩
  have hdq : ∀ y, Extends q.frame y ⟨B₀.root, .pending⟩ → dq y := by
    refine dq_on_line hWI hqd hinj hrooted hViable (fun B hB hp => (hchecks B hB hp).1)
      (fun h => (h rfl).elim) (fun y hy hyf => ?_) (fun y hy => ?_)
    · obtain ⟨B, hB, rfl⟩ := full hy hyf
      exact Or.inr (Or.inl (hchecks B hB hy).2.1)
    · by_cases hyf : y.status = .full
      · obtain ⟨B, hB, rfl⟩ := full hy hyf
        exact (hchecks B hB hy).2.2
      · intro B _ _ hyB
        exact (hyf (by rw [hyB])).elim
  have hDom : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨B₀.root, .pending⟩ →
      dq ⟨C.root, .pending⟩ ∧ dq ⟨B.root, st⟩ ∧ B.slot + 2 ≤ sp.slot q.time := by
    intro B C st hB hC hbind _ hCx
    refine ⟨hdq _ hCx, hdq _ (Relation.ReflTransGen.head
      ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩ hCx), ?_⟩
    have hBC := hbind.2.1
    rw [hst]
    rcases hAncSlot C Bx (copy C hC hCx) with rfl | h <;> omega
  have hH := walk_extends_of_comparable hWI hqd hTree hinj hF hBx hBxr.symm hcmp H K hHK hPK
    hMaj hVotes hDom (fun h => (h rfl).elim)
  -- every FULL ancestor of the block was sampled before the deadline
  have hReady : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Bx.root, .pending⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < (Family.params (Reads.atCut r v j)).ts
        ((Family.params (Reads.atCut r v j)).slot q.time) + (Family.params (Reads.atCut r v j)).Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id := by
    intro C hC hp
    rw [← hx] at hp
    obtain ⟨-, -, P, u, τ, hP, hu, -, hτ, hτle⟩ :=
      full_line_observations hv hjl hkj hq hB₀k hEnv hObs hC hp
    exact ⟨P, ⟨u, hu⟩, hP, τ, hτle.trans_lt (hkf.trans hdl), hτ⟩
  rw [hx] at hH ⊢
  exact AC.tryHead_target_of_walk hTree hinj hF hBx hFx hH hReady self e he a hem

/-- **The run form of `nextSlot_cast_above`**: for a caster honest after its event, the emitted
HEAD's target is at or above `⟨B₀, PENDING⟩` in the honest refined tree. -/
theorem nextSlot_cast_above_run (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {x : Node}
    (hx : ∃ X ∈ q.frame.tree, X.root = x.root) (h : Extends q.frame x a.target) :
    RunExtends r x a.target := by
  obtain ⟨st, -, -, hf, -, hhi, -, -, -⟩ := Family.castStore_in_cut hq ha
  have hsub := store_subset_honestBlocks hv (by omega : j + 1 ≤ r.2.events.length) hvh
  rw [hf] at h hx
  obtain ⟨-, ⟨X, hX, rfl⟩, -⟩ := hx
  have hloc : LocalExtends (Reads.atCut r v (j + 1)) x a.target :=
    localExtends_iff.mpr (extends_of_erase (Ψ := st.toFrame)
      (Φ := ⟨(Reads.atCut r v (j + 1)).node.fg.tree, (Reads.atCut r v (j + 1)).node.fg.F, ∅⟩)
      (fun Y hY => hhi hY.1) h)
  exact runExtends_of_local hsub (hsub (hhi hX.1)) hloc

end Consensus.EpbsGoldilocks

end
