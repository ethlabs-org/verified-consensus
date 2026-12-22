module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore

/-! # The call-time finalized block of a Sleepy cast is comparable with the proposal

At an honest HEAD cast in a Sleepy run, the finalized block of the cast's frame (the cast store's
`F`, not a cut's) is comparable with a held proposal `B₀` compatible with every event up to the
cast. The store's `F` is below its justified block `J` (`cache_invariants`); `J` is genesis or a
high entry, and an entry incompatible with `B₀` carries no row signed while its signer was honest
(every such row, released before the cast, names a block comparable with `B₀`,
`released_row_comparable`), so `entry_kept` would keep its height above `J`'s witness, against
`h_j < h` (`J_compatible_of_rows`' argument, with no height floor). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks in
/-- **The cast frame's finalized block is comparable with the proposal.** Under the premises of
`cast_proposal_viable` without the storage facts: an honest cast of `a` at event `j` (tally `q`),
an honest block `B₀` above genesis, and every event before the cast's event `j` compatible with
`⟨B₀, PENDING⟩` (the rows of the cast store are released before `j`,
`held_att_released_before`). -/
theorem castRoot_comparable [ep.Stock] (hrun : RunSleepy r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {B₀ : Beacon (Fintype.card V)} (hB₀ : B₀ ∈ HonestBlocks r)
    (hP : ∀ x, EventWithin r j x → CompatibleNodes r x ⟨B₀.root, .pending⟩)
    (hgb : RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨B₀.root, .pending⟩) :
    NodesComparable r ⟨q.frame.F.root, .pending⟩ ⟨B₀.root, .pending⟩ := by
  have hv := hrun.clean.1
  have hnc := hrun.clean.2
  obtain ⟨st, hr, -, hf, -, hhi, -, -, -⟩ := Family.castStore_in_cut hq ha
  have hsub : st.tree ⊆ HonestBlocks r :=
    hhi.trans (store_subset_honestBlocks hv (Nat.succ_le_of_lt hjl) hvh)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hCB := honestChildBinds_iff.mpr (honestChildBinds_of_run hv hnc)
  -- run ancestry between PENDING nodes of honest blocks is honest-tree ancestry
  have conv : ∀ {X Y : Beacon (Fintype.card V)}, X ∈ HonestBlocks r →
      RunExtends r ⟨X.root, .pending⟩ ⟨Y.root, .pending⟩ → Y ∈ HonestBlocks r →
      Anc (HonestBlocks r) X Y := by
    intro X Y hX h hY
    obtain ⟨F, -, hE⟩ := h
    obtain ⟨C, hC, hCr, hXC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hinj hX hE
    obtain rfl : C = Y := hinj hC hY hCr
    exact hXC
  have back : ∀ {X Y : Beacon (Fintype.card V)}, X ∈ HonestBlocks r →
      Anc (HonestBlocks r) X Y → RunExtends r ⟨X.root, .pending⟩ ⟨Y.root, .pending⟩ :=
    fun hX h => runExtends_pending_of_anc hCB hX h .pending
  have hG := certRows_inEvent hrun.1 hrun.fail ⟨hjl, hvh⟩ hr hhi
  -- the justified block is comparable with `B₀`
  obtain ⟨hFm, hJm, hFJ, ⟨Bj, hBj, hBjJ, hBjhj⟩, -⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ st hr
  have hstinj := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1
  obtain ⟨E, hE, hEr, hEBj, hcase⟩ := ProtocolBlocks.J_entry_of_reachable hr hBj
  obtain rfl : E = st.J := hstinj hE hJm (hEr.trans hBjJ)
  have hJB : Anc (HonestBlocks r) st.J B₀ ∨ Anc (HonestBlocks r) B₀ st.J := by
    rcases hcase with hg | ⟨hEh, hETh⟩
    · left
      obtain ⟨Fh, -, hE'⟩ := hgb
      have hJr : st.J.root = ep.genesisRoot := by rw [hg]; rfl
      have h := anc_of_extends (Φ := ⟨HonestBlocks r, Fh, ∅⟩) hinj (hsub hJm)
        (i := .pending) (y := ⟨B₀.root, .pending⟩) (by rw [hJr]; exact hE')
      obtain ⟨C, hC, hCr, hJC⟩ := h
      obtain rfl : C = B₀ := hinj hC hB₀ hCr
      exact hJC
    · by_contra hc
      have hrow : ∀ W ∈ st.tree, ∀ a ∈ W.fgPayload, a.T = st.J.root → ¬ HonestRow r j a := by
        intro W hW a haW haT haH
        obtain ⟨j', hj', hsign, hon⟩ := honestRow_iff.1 haH
        obtain ⟨t, o, hs, ho, hom⟩ := signAt_released hsign
        have hcmp := released_row_comparable hrun.1 hP hgb hs ho hom hj' hon haT.symm
        rcases nodesComparable_iff.mp hcmp with h | h
        · exact hc (Or.inl (conv (hsub hJm) h hB₀))
        · exact hc (Or.inr (conv hB₀ h (hsub hJm)))
      have h₁ := (ProtocolBlocks.entry_kept hr
          hG hrow hEBj hETh).1
      have h₂ := ProtocolBlocks.hj_lt_h hr hBj
      omega
  -- so is the finalized block below it
  have hFJ' : Anc (HonestBlocks r) st.F st.J := Goldilocks.Anc.mono hsub hFJ
  have hFB : Anc (HonestBlocks r) st.F B₀ ∨ Anc (HonestBlocks r) B₀ st.F := by
    rcases hJB with h | h
    · exact Or.inl (hFJ'.trans h)
    · exact anc_comparable_of_common hinj hFJ' h
  have hFr : q.frame.F.root = st.F.root := by rw [hf]; rfl
  rw [hFr, nodesComparable_iff]
  rcases hFB with h | h
  · exact Or.inl (back (hsub hFm) h)
  · exact Or.inr (back hB₀ h)

end Consensus.EpbsGoldilocks

end
