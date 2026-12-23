module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FinalizedCases

/-! # Rows and viability at a next-slot cast of a Sleepy run

Every certificate that an honest node holds has a row that its signer signed while honest
(`certRows_inEvent`). Every FG row above the start's height that its signer released while honest,
before an honest cut at which every node confirmed from the start on is compatible with a node `b`,
names a block comparable with `b` (`released_row_comparable`, `attestation_source_from`). So the
finalized block of an honest store is at or below a node confirmed from the start on
(`SleepyFrom.finalized_from`), and a block of the store above the start, above the finalized block
and compatible with these nodes has a viable head above it (`SleepyFrom.viable_from`,
`ProtocolBlocks.mem_viableTree_of_line` at the start's height). `cast_proposal_viable` is the case
of a block stored early by a next-slot caster. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

open Goldilocks in
/-- **A block at or above the start is above its height** in every honest store. -/
theorem StartsAt.height_lt (start : StartsAt r s₀) (clean : CleanRun r) {v : V} {j : Nat}
    (hcut : HonestCut r v j)
    {st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload)
    (hsub : st.tree ⊆ (Reads.atCut r v j).node.fg.tree) {P : Beacon (Fintype.card V)}
    (hP : P ∈ st.tree) {x : Node} (hPx : P.root = x.root) (hbx : RunExtends r s₀.node x) :
    s₀.height < (st.σ P.root).h := by
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hR).2.1.1
  have he := extends_store_of_run_valid clean.1 clean.2 hcut hbx ⟨P, hsub hP, hPx⟩
  obtain ⟨X, hX, hXr⟩ := root_of_extends_left ⟨P, hsub hP, hPx⟩ he
  have hb : s₀.node = ⟨X.root, .pending⟩ := by rw [hXr]
  rw [hb] at he
  obtain ⟨D, hD, hDr, hXD⟩ := anc_of_extends hinj hX he
  obtain rfl : D = P := hinj hD (hsub hP) (hDr.trans hPx.symm)
  rw [Store.σ_of_sub hr hR hsub hP]
  exact (start.high _ _ hcut X hX hXr).trans_le (Healing.h_le_of_store_anc hR hXD)

open Goldilocks in
/-- **An FG row above the start's height that its signer released while honest, at an event before
`N`, names a block comparable with `b`**, when every node confirmed from the start on before `N` is
compatible with `b`. The signer may be faulty later. -/
theorem released_row_comparable (clean : CleanRun r) (start : StartsAt r s₀) {b : Node} {N : Nat}
    (hP : ∀ x, EventFrom r s₀ N x → CompatibleNodes r x b)
    {w : V} {j : Nat} {t : Time} {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hs : r.2.SendsAt w j t) (ho : o ∈ r.2.releasesAt j) {a : FG.Att (Fintype.card V)}
    (hom : o.msg = .data (.fg a)) (hah : s₀.height < a.h) (hjN : j < N)
    (hh : r.2.point.HonestAt w (evtTime r j))
    {E : Beacon (Fintype.card V)} (hEr : E.root = a.T) :
    NodesComparable r ⟨E.root, .pending⟩ b := by
  rw [hEr, nodesComparable_iff]
  exact (compatible_of_attestation_before_cast clean start (fun x hx => (hP x hx).symm)
    hs ho hom hah hjN hh).symm

/-- Run ancestry between PENDING nodes of honest blocks is honest beacon ancestry. -/
theorem honest_anc_of_runExtends' (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Y Z : Beacon (Fintype.card V)}
    (hY : Y ∈ HonestBlocks r) (hZ : Z ∈ HonestBlocks r)
    (h : RunExtends r ⟨Y.root, .pending⟩ ⟨Z.root, .pending⟩) :
    Goldilocks.Anc (HonestBlocks r) Y Z := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨G, -, hext⟩ := runExtends_iff.mp h
  obtain ⟨C, hC, hCr, hYC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hinj hY hext
  obtain rfl : C = Z := hinj hC hZ hCr
  exact hYC

open Goldilocks in
/-- Run ancestry between nodes of blocks of an honest store is store ancestry. -/
theorem store_anc_of_run (clean : CleanRun r) {v : V} {i j : Nat} (hcut : HonestCut r v j)
    {st : Goldilocks.Store (Family.params (Reads.atCut r v i)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v i))).genesisPayload)
    (hsub : st.tree ⊆ (Reads.atCut r v j).node.fg.tree) {X Y : Beacon (Fintype.card V)}
    {a b : Status} (hX : X ∈ st.tree) (hY : Y ∈ st.tree)
    (h : RunExtends r ⟨X.root, a⟩ ⟨Y.root, b⟩) : st.Anc X Y := by
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hR).2.1.1
  obtain ⟨C, hC, hCr, hXC⟩ := anc_of_extends hinj (hsub hX)
    (extends_store_of_run_valid clean.1 clean.2 hcut h ⟨Y, hsub hY, rfl⟩)
  obtain rfl : C = Y := hinj hC (hsub hY) hCr
  exact Store.anc_of_sub hr hR hsub hY hXC

open Goldilocks in
/-- **The finalized block of an honest store is at or below a node confirmed from the start on.** A
justified block above the start's height is named by an honest vote, whose source is below a node
confirmed before; a lower one finalizes at or below the block of the start. -/
theorem SleepyFrom.finalized_from (sleepy : SleepyFrom r s₀) {v : V} {i j N : Nat}
    (hcut : HonestCut r v j)
    {st : Goldilocks.Store (Family.params (Reads.atCut r v i)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v i))).genesisPayload)
    (hsub : st.tree ⊆ (Reads.atCut r v j).node.fg.tree) (rows : st.CertRows (HonestRow r N)) :
    ∃ c, EventFrom r s₀ N c ∧ RunExtends r ⟨st.F.root, .pending⟩ c := by
  have hv := sleepy.clean.1
  obtain ⟨hFm, hJm, hFJ, -⟩ := Goldilocks.Store.cache_invariants _ _ _ st hr
  rcases Nat.lt_or_ge s₀.height st.hj with hh | hh
  · obtain ⟨-, -, a, -, hon, hah, haJ⟩ := ProtocolBlocks.J_honest_att hr rows hh
    obtain ⟨k, hk, hsign, hhon⟩ := honestRow_iff.1 hon
    obtain ⟨t, o, hs, ho, hm⟩ := signAt_released hsign
    obtain ⟨c, hc, hJc⟩ := attestation_source_from sleepy.clean sleepy.start hs ho hm hah hhon
    have hstH : st.tree ⊆ HonestBlocks r := fun _ h => honestBlocks_of_cut hv hcut (hsub h)
    exact ⟨c, hc.mono hk, (runExtends_pending_of_anc
      (honestChildBinds_iff.mpr (honestChildBinds_of_run hv sleepy.clean.2)) (hstH hFm)
      (hFJ.mono hstH) .pending).trans (haJ ▸ hJc)⟩
  · exact ⟨_, .start, sleepy.start.low (Fintype.card_pos_iff.mpr ⟨v⟩) st
      (hcut.honestStore_of_subset hv hr hsub) hh⟩

open Goldilocks in
/-- **A block of an honest store has a viable head above it**, if it is above the finalized block
and names a node `x` above the start that is compatible with every node confirmed from the start
on. -/
theorem SleepyFrom.viable_from (sleepy : SleepyFrom r s₀) {v : V} {i j N : Nat}
    (hcut : HonestCut r v j)
    {st : Goldilocks.Store (Family.params (Reads.atCut r v i)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v i))).genesisPayload)
    (hsub : st.tree ⊆ (Reads.atCut r v j).node.fg.tree) (rows : st.CertRows (HonestRow r N))
    {B : Beacon (Fintype.card V)} (hB : B ∈ st.tree) (hFB : st.Anc st.F B) {x : Node}
    (hBx : B.root = x.root) (hP : ∀ c, EventFrom r s₀ N c → CompatibleNodes r c x)
    (hbx : RunExtends r s₀.node x) : B ∈ st.toFrame.viableTree st.toFrame.tree := by
  obtain ⟨_, hFB', W, hW, hWv, hBW⟩ := ProtocolBlocks.mem_viableTree_of_line hr rows s₀.height
    (fun Y _ a _ haH hah E hE hEr => by
      obtain ⟨k, hk, hsign, hon⟩ := honestRow_iff.1 haH
      obtain ⟨t, o, hs, ho, hom⟩ := signAt_released hsign
      have h := nodesComparable_iff.mp (released_row_comparable sleepy.clean sleepy.start hP hs ho
        hom hah hk hon hEr)
      rw [show x = ⟨B.root, x.status⟩ by rw [hBx]] at h
      exact h.imp (store_anc_of_run sleepy.clean hcut hr hsub hE hB)
        (store_anc_of_run sleepy.clean hcut hr hsub hB hE))
    hB hFB .refl (sleepy.start.height_lt sleepy.clean hcut hr hsub hB hBx hbx)
  exact ⟨⟨hB, hFB⟩, hFB', W, ⟨hWv.1, hWv.2.1⟩, hWv, hBW⟩

/-- `SleepyFrom.finalized_from` at an honest cut. -/
theorem SleepyFrom.finalized_atCut (sleepy : SleepyFrom r s₀) {v : V} {j : Nat}
    (hcut : HonestCut r v j) :
    ∃ c, EventFrom r s₀ j c ∧ RunExtends r ⟨(Reads.atCut r v j).node.fg.F.root, .pending⟩ c :=
  sleepy.finalized_from hcut (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1
    (fun _ h => h) (certRows_atCut sleepy.1 sleepy.fail hcut)

/-- `SleepyFrom.viable_from` at an honest cut. -/
theorem SleepyFrom.viable_atCut (sleepy : SleepyFrom r s₀) {v : V} {j : Nat}
    (hcut : HonestCut r v j) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Goldilocks.Node.frame (Reads.atCut r v j).node).tree) {x : Node}
    (hBx : B.root = x.root) (hP : ∀ c, EventFrom r s₀ j c → CompatibleNodes r c x)
    (hbx : RunExtends r s₀.node x) :
    B ∈ (Goldilocks.Node.frame (Reads.atCut r v j).node).viableTree
      (Goldilocks.Node.frame (Reads.atCut r v j).node).tree :=
  sleepy.viable_from hcut (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1
    (fun _ h => h) (certRows_atCut sleepy.1 sleepy.fail hcut) hB.1 hB.2 hBx hP hbx

/-- **The viable-head witness at a next-slot cast** (premise (i) of `nextSlot_walkDomain`). Let
`B₀` be stored by the caster at a cut `k ≤ j`, above the start and the cast frame's root, and every
node confirmed from the start on before the cast's event `j` be compatible with
`⟨B₀, PENDING⟩`. Then the cast frame holds `B₀`'s copy and a viable head of the whole
frame above it. -/
theorem cast_proposal_viable (hrun : SleepyFrom r s₀) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {B₀ : Beacon (Fintype.card V)}
    (hP : ∀ x, EventFrom r s₀ j x → CompatibleNodes r x ⟨B₀.root, .pending⟩)
    (hbB : RunExtends r s₀.node ⟨B₀.root, .pending⟩)
    {k : Nat} (hkj : k ≤ j) (hB₀k : B₀ ∈ (Reads.atCut r v k).node.fg.tree)
    (hFB₀ : RunExtends r ⟨q.frame.F.root, .pending⟩ ⟨B₀.root, .pending⟩) :
    eraseBlock B₀ ∈ q.frame.tree ∧ ∃ W ∈ q.frame.tree, W ∈ q.frame.viableHeads ∧
      q.frame.Anc (eraseBlock B₀) W := by
  have hv := hrun.clean.1
  obtain ⟨st, hr, -, hf, hlo, hhi, -, -, -⟩ := Family.castStore_in_cut hq ha
  have hcut1 : HonestCut r v (j + 1) := ⟨hjl, hvh⟩
  have hB₀st : B₀ ∈ st.tree := hlo (Family.fg_blocks_mono hv v hkj hB₀k)
  have hFst : st.Anc st.F B₀ := by
    rw [hf] at hFB₀
    exact store_anc_of_run hrun.clean hcut1 hr hhi
      (Goldilocks.Store.cache_invariants _ _ _ _ hr).1 hB₀st hFB₀
  obtain ⟨-, -, W, hW, hWv, hBW⟩ := hrun.viable_from hcut1 hr hhi
    (certRows_inEvent hrun.1 hrun.fail hcut1 hr hhi) hB₀st hFst rfl hP hbB
  rw [hf]
  exact ⟨⟨B₀, ⟨hB₀st, hFst⟩, rfl⟩, eraseBlock W, ⟨W, ⟨hWv.1, hWv.2.1⟩, rfl⟩,
    ⟨W, hWv, rfl⟩, anc_erase (Φ := st.toFrame) hBW⟩

/-- **Run ancestry between nodes of a cast frame is cast-frame ancestry**: the cast store is
root-keyed and parent-closed (`extends_of_run_in_store`), and a store path from a block above the
frame root stays above it. -/
theorem castFrame_extends_of_run (clean : CleanRun r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {x y : Node}
    (hx : ∃ X ∈ q.frame.tree, X.root = x.root) (hy : ∃ Y ∈ q.frame.tree, Y.root = y.root)
    (h : RunExtends r x y) : Extends q.frame x y := by
  have hv := clean.1
  obtain ⟨st, hr, -, hf, -, hhi, -, -, -⟩ := Family.castStore_in_cut hq ha
  have hsub : st.tree ⊆ HonestBlocks r := fun _ hB =>
    honestBlocks_of_cut hv ⟨hjl, hvh⟩ (hhi hB)
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have hok : Compat.StoreOk st := by
    refine Compat.storeOk_iff.mpr ⟨fun ρ X hX => Goldilocks.Store.Reachable.blocks_root hr hX,
      fun C hC pr hp => ?_⟩
    rcases (hacc.2.2.2 C hC).cases_tail with hg | ⟨P, _, hP⟩
    · subst hg
      simp [Goldilocks.Params.genesisBlock] at hp
    · exact ⟨P, hP.1, Option.some.inj (hP.2.2.symm.trans hp)⟩
  rw [hf] at hx hy ⊢
  obtain ⟨-, ⟨X, hX, rfl⟩, hXr⟩ := hx
  obtain ⟨-, ⟨Y, hY, rfl⟩, hYr⟩ := hy
  have hst := extends_of_run_in_store hv clean.2 hok hsub h ⟨Y, hY.1, hYr⟩
  refine extends_erase_map (extends_transport (Ψ := st.toFrame) ?_ ?_ ⟨X, hX, hXr⟩ hst).1
  · intro B hB C hC he
    exact hacc.2.1.1 hB hC.1 he
  · intro B hB C hC hp
    exact ⟨hC, hB.2.tail ⟨hB.1, hC, hp⟩⟩

end Consensus.EpbsGoldilocks

end
