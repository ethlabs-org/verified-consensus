module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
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

/-! # Rows and viability at a next-slot cast of a Sleepy run

Every certificate that an honest node holds has a row that its signer signed while honest
(`certRows_inEvent`). Every FG row above the start's height that its signer released while honest,
before an honest cut at which every node confirmed from the start on is compatible with a node `b`,
names a block comparable with `b` (`released_row_comparable`, `attestation_source_from`). Then a
block stored early by a next-slot caster, above the start and above its cast frame's root, has a
viable head of the whole cast frame above it (`cast_proposal_viable`,
`ProtocolBlocks.mem_viableTree_of_line` at the start's height). -/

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

open Goldilocks in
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
  have hnc := hrun.clean.2
  obtain ⟨st, hr, -, hf, hlo, hhi, -, hanc, -⟩ := Family.castStore_in_cut hq ha
  have hcut1 : HonestCut r v (j + 1) := ⟨hjl, hvh⟩
  have hR1 := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1
  have hinj1 : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root)
      (Reads.atCut r v (j + 1)).node.fg.tree := (Goldilocks.Store.accepted_tree _ _ _ _ hR1).2.1.1
  -- run ancestry between PENDING nodes of cast-store blocks is cast-store ancestry
  have conv : ∀ {X Y : Beacon (Fintype.card V)}, X ∈ st.tree → Y ∈ st.tree →
      RunExtends r ⟨X.root, .pending⟩ ⟨Y.root, .pending⟩ → st.Anc X Y := by
    intro X Y hX hY h
    have he := extends_store_of_run_valid hv hnc hcut1 h ⟨Y, hhi hY, rfl⟩
    obtain ⟨C, hC, hCr, hXC⟩ := anc_of_extends hinj1 (hhi hX) he
    obtain rfl : C = Y := hinj1 hC (hhi hY) hCr
    exact hanc X hX C hY hXC
  have hB₀st : B₀ ∈ st.tree := hlo (Family.fg_blocks_mono hv v hkj hB₀k)
  have hFm : st.F ∈ st.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hFst : st.Anc st.F B₀ := by
    rw [hf] at hFB₀
    exact conv hFm hB₀st hFB₀
  have hV := ProtocolBlocks.mem_viableTree_of_line hr
      (certRows_inEvent hrun.1 hrun.fail hcut1 hr hhi) s₀.height (Pb := B₀)
    (fun Y hY a ha haH hah E hE hEr => by
      obtain ⟨j', hj', hsign, hon⟩ := honestRow_iff.1 haH
      obtain ⟨t, o, hs, ho, hom⟩ := signAt_released hsign
      rcases nodesComparable_iff.mp (released_row_comparable hrun.1 hrun.start hP
        hs ho hom hah hj' hon hEr) with h | h
      · exact Or.inl (conv hE hB₀st h)
      · exact Or.inr (conv hB₀st hE h))
    hB₀st hFst .refl (hrun.start.height_lt hrun.1 hcut1 hr hhi hB₀st rfl hbB)
  obtain ⟨-, -, W, hW, hWv, hBW⟩ := hV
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
