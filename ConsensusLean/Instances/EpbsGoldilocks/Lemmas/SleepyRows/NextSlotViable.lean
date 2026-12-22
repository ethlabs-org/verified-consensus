module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGBudgetCount
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGBudget

/-! # The FG fault bound of a Sleepy run

In a Sleepy run fewer than half the validators are faulty at the horizon, hence fewer than an FG
quorum `⌈2n/3⌉`. Every FG row that its signer released while honest, before an honest cut whose
events are all compatible with a node `b` above genesis, names a block comparable with `b`
(`released_row_comparable`): the row's entry is genesis or below an earlier event
(`attestation_source_at_honest_release`). Then a block stored early by a next-slot
caster and above its cast frame's root has a viable head of the whole cast frame above it
(`cast_proposal_viable`, `ProtocolBlocks.mem_viableTree_of_line` at height `0`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks in
/-- **An FG row that its signer released while honest, at an event before `N`, names a block
comparable with `b`**, when every event before `N` is compatible with `b`. The signer may be faulty
later. -/
theorem released_row_comparable (clean : CleanRun r) {b : Node} {N : Nat}
    (hP : ∀ x, EventWithin r N x → CompatibleNodes r x b)
    (hgb : RunExtends r ⟨ep.genesisRoot, .pending⟩ b)
    {w : V} {j : Nat} {t : Time} {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hs : r.2.SendsAt w j t) (ho : o ∈ r.2.releasesAt j) {a : FG.Att (Fintype.card V)}
    (hom : o.msg = .data (.fg a)) (hjN : j < N) (hh : r.2.point.HonestAt w (evtTime r j))
    {E : Beacon (Fintype.card V)} (hEr : E.root = a.T) :
    NodesComparable r ⟨E.root, .pending⟩ b := by
  rw [hEr, nodesComparable_iff]
  exact (compatible_of_attestation_before_cast clean (fun x hx => (hP x hx).symm) hgb
    hs ho hom hjN hh).symm

open Goldilocks in
/-- **The viable-head witness at a next-slot cast** (premise (i) of `nextSlot_walkDomain`). Let
`B₀` be stored by the caster at a cut `k ≤ j`, above the cast frame's root, every event before
the cast's event `j` be compatible with `⟨B₀, PENDING⟩`. Then the cast frame holds `B₀`'s copy
and a viable head of the whole frame above it. -/
theorem cast_proposal_viable [ep.Stock] (hrun : SleepyRun r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {B₀ : Beacon (Fintype.card V)}
    (hP : ∀ x, EventWithin r j x → CompatibleNodes r x ⟨B₀.root, .pending⟩)
    (hgb : RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨B₀.root, .pending⟩)
    {k : Nat} (hkj : k ≤ j) (hB₀k : B₀ ∈ (Reads.atCut r v k).node.fg.tree)
    (hFB₀ : RunExtends r ⟨q.frame.F.root, .pending⟩ ⟨B₀.root, .pending⟩) :
    eraseBlock B₀ ∈ q.frame.tree ∧ ∃ W ∈ q.frame.tree, W ∈ q.frame.viableHeads ∧
      q.frame.Anc (eraseBlock B₀) W := by
  have hv := hrun.1.1
  have hnc := hrun.1.2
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
  -- fewer than an FG quorum are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {x | r.2.point.HonestAt (r.2.key x) r.2.horizon}
  have hq' : Hsᶜ.ncard < (Family.params (Reads.atCut r v (j + 1))).toParams.fg.q := by
    have h0 : 0 ≤ r.2.horizon := by
      have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
      have h1 : r.2.cutTime 0 ≤ r.2.cutTime (j + 1) := hlaws.cutTime_mono 0 (j + 1) (by omega) hjl
      have h2 : r.2.cutTime (j + 1) ≤ r.2.horizon := hlaws.cutTime_le_horizon (j + 1) hjl
      exact (show (0 : Time) ≤ r.2.cutTime 0 from le_refl 0).trans (h1.trans h2)
    exact (sleepy_fgMeetBudget hrun h0).honestKeys
  have hV := ProtocolBlocks.mem_viableTree_of_line hr
      (ProtocolBlocks.certRows_of_card hr hq') 0 (Pb := B₀)
    (fun Y hY a ha haH _ E hE hEr => by
      obtain ⟨j', hj', t, o, hs, ho, hom⟩ := held_att_released_before hv
        (Fintype.card_pos_iff.mpr ⟨v⟩) (hhi hY) ha haH
      rcases nodesComparable_iff.mp (released_row_comparable hrun.1 hP hgb
        hs ho hom hj'
        (fun hf => haH (r.2.faultyAt_mono (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r
          hv).cutTime_le_horizon (j' + 1) (hj'.trans hjl)) hf)) hEr) with h | h
      · exact Or.inl (conv hE hB₀st h)
      · exact Or.inr (conv hB₀st hE h))
    hB₀st hFst .refl (by have := ProtocolBlocks.hj_lt_h hr hB₀st; omega)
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
  refine extends_erase (extends_transport (Ψ := st.toFrame) ?_ ?_ ⟨X, hX, hXr⟩ hst).1
  · intro B hB C hC he
    exact hacc.2.1.1 hB hC.1 he
  · intro B hB C hC hp
    exact ⟨hC, hB.2.tail ⟨hB.1, hC, hp⟩⟩

end Consensus.EpbsGoldilocks

end
