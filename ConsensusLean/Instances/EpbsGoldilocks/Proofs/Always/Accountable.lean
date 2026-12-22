module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Trace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.FinalAnc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Accountable.Results
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety

public section

/-! # Conflicting final reads convict a third, whatever is forged

The two readers' finality stores are reachable, their trees lie in one coherent set unless nodes saw
a hash collision, and the attestations on their finalized chains are in their views. Whether those
attestations are genuine does not matter: conviction counts what is in the views. -/

namespace Consensus.EpbsGoldilocks
open Goldilocks Model FGProjection FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- The finality store of every node is reachable. -/
theorem epbs_reachable (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n) (v : V) {i : Nat}
    (hi : i ≤ rho.events.length) :
    (rho.stateBefore i v).st.node.fg.Reachable (epbsAC (sp ep E hn)).genesisPayload := by
  have hr := fg_reachable rho hn (rho.ownKey v) (offs rho hn i)
  rwa [store_offs rho hn v hi] at hr

/-- The blocks that some node holds at the end of the run. -/
def epbsHeld (rho : Model.Run (epbsFamily ep) E) : Set (Beacon (Fintype.card V)) :=
  {B | ∃ v, B ∈ (rho.stateBefore rho.events.length v).st.node.fg.tree}

/-- **Without a hash collision, the blocks that nodes hold form one tree**, whatever is forged. -/
theorem epbs_held_coherent (rho : Model.Run (epbsFamily ep) E) (hs : rho.StructuralValid)
    (hc : ¬ rho.HashCollision) : Goldilocks.Coherent (epbsHeld rho) := final_coherent ⟨E, rho⟩ hs hc

/-- Every tree lies in the set of all blocks held at the end. -/
theorem epbs_tree_subset (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n) (v : V)
    {i : Nat} (hi : i ≤ rho.events.length) :
    (rho.stateBefore i v).st.node.fg.tree ⊆ epbsHeld rho := by
  intro B hB
  have h := fg_tree_final rho hn (rho.ownKey v) (offs rho hn i)
  rw [store_offs rho hn v hi] at h
  exact ⟨_, h hB⟩

/-- Ancestry in a coherent set restricts to a tree inside it that has the parents of its blocks. -/
private theorem restrict_anc {n : Nat} {S : Set (Beacon n)} (hS : Coherent S)
    {T : Set (Beacon n)} (hT : T ⊆ S)
    (parent : ∀ C ∈ T, ∀ {p}, C.parent = some p → ∃ B ∈ T, B.root = p)
    {A B : Beacon n} (h : Anc S A B) (hB : B ∈ T) : A ∈ T ∧ Anc T A B := by
  induction h with
  | refl => exact ⟨hB, .refl⟩
  | @tail C D _ he ih =>
    obtain ⟨Q, hQ, hr⟩ := parent D hB he.2.2
    obtain rfl : Q = C := hS.1 (hT hQ) he.1 hr
    obtain ⟨hA, ha⟩ := ih hQ
    exact ⟨hA, ha.tail ⟨hQ, hB, he.2.2⟩⟩

/-- Final reads whose finalized blocks are on one line are prefix-related. -/
theorem epbs_final_prefix (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n)
    (hU : Goldilocks.Coherent (epbsHeld rho)) {x y : V} {a b : Nat} (ha : a ≤ rho.events.length)
    (hb : b ≤ rho.events.length)
    (h : Goldilocks.Anc (epbsHeld rho) (rho.stateBefore a x).st.node.fg.F
      (rho.stateBefore b y).st.node.fg.F) :
    rho.readIdx (O := epbsSchema) .finalized x a <+: rho.readIdx .finalized y b := by
  have hx := epbs_tree_subset rho hn x ha
  have hy := epbs_tree_subset rho hn y hb
  have parents := (Store.accepted_tree _ _ _ _ (epbs_reachable rho hn y hb)).2.2.2
  obtain ⟨hheld, hlocal⟩ := restrict_anc hU hy (fun C hC p hp => by
    rcases (parents C hC).cases_tail with hgen | ⟨Q, _, hQ, _, hQC⟩
    · rw [hgen] at hp
      cases hp
    · exact ⟨Q, hQ, Option.some.inj (hQC.symm.trans hp)⟩) h (F_mem_stateBefore rho hn hb y)
  exact finalized_ledger_prefix ⟨E, rho⟩ x y a b hU hx hy hheld hlocal

/-- **Two conflicting final reads convict a third of the validators**
(`AlwaysRun.finalAccountable`), with the stock quorum rule. -/
theorem epbs_finalAccountable [ep.Stock] (rho : Model.Run (epbsFamily ep) E)
    (hs : rho.StructuralValid) :
    ∀ g, epbsSchema.output .final = some g → Accountable (1 / 3) rho g ∨ rho.HashCollision := by
  classical
  intro g hg
  change some Output.finalized = some g at hg
  obtain rfl := Option.some.inj hg
  by_cases hc : rho.HashCollision
  · exact .inr hc
  refine .inl fun u v i j hi hj _ _ => ?_
  have hn : 0 < (pubOf E).n := Fintype.card_pos_iff.mpr ⟨u⟩
  have hU := epbs_held_coherent rho hs hc
  have hi : i ≤ rho.events.length := hi.1
  have hj : j ≤ rho.events.length := hj.1
  by_cases hcomp : Goldilocks.Compatible (epbsHeld rho) (rho.stateBefore i u).st.node.fg.F
      (rho.stateBefore j v).st.node.fg.F
  · exact .inl (hcomp.imp (epbs_final_prefix rho hn hU hi hj) (epbs_final_prefix rho hn hU hj hi))
  right
  obtain ⟨c₁, σ₁, h₁, hF₁, hU₁, hcompat₁, X₁, -, hb₁⟩ := Store.finalized_chain_of_reachable
    (epbs_reachable rho hn u hi) hU (epbs_tree_subset rho hn u hi)
  obtain ⟨c₂, σ₂, h₂, hF₂, hU₂, hcompat₂, X₂, -, hb₂⟩ := Store.finalized_chain_of_reachable
    (epbs_reachable rho hn v hj) hU (epbs_tree_subset rho hn v hj)
  obtain ⟨S, hS, hSv⟩ := FG.accountable_safety _ c₁ c₂ σ₁ σ₂ h₁ h₂
    (fun h => hcomp (hcompat₂ _ hU₁ (hF₁ ▸ h)))
    (fun h => hcomp (hcompat₁ _ hU₂ (hF₂ ▸ h)).symm)
  let P := (sp ep E hn).toParams
  let A := rho.ViewIdx u i ∪ rho.ViewIdx v j
  have evidence {a : FG.Att P.n} (ha : a ∈ P.fg.chainAtts c₁ ++ P.fg.chainAtts c₂) :
      ∃ x ∈ A, rho.signerOf x = some (rho.key a.val) ∧ x.msg = .data (.fg a) := by
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨Y, hY, -, haY⟩ := hb₁ a ha
      exact (attestation_in_view rho hn u i hY haY).imp fun _ h => ⟨.inl h.1, h.2⟩
    · obtain ⟨Y, hY, -, haY⟩ := hb₂ a ha
      exact (attestation_in_view rho hn v j hY haY).imp fun _ h => ⟨.inr h.1, h.2⟩
  have hsub : S.map rho.key.toEmbedding ⊆ Consensus.convicted rho.Slashable A := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨a, ha, b, hb, rfl, hab⟩ := hSv k hk
    obtain ⟨x, hx, hxs, hxm⟩ := evidence ha
    obtain ⟨y, hy, hys, hym⟩ := evidence hb
    unfold Consensus.convicted
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx, y, hy, hxs, ?_, ?_⟩⟩
    · rw [← hab.1] at hys
      exact hys
    · simp only [protoOf, epbsFamily]
      erw [hxm, hym]
      exact @decide_eq_true _ (FG.instDecidableSlashable a b) hab
  have hcard : S.card ≤ (Consensus.convicted rho.Slashable A).card :=
    (Finset.card_map _).ge.trans (Finset.card_le_card hsub)
  have hN : (clock ep (pubOf E) hn).toParams.fg.n = Fintype.card V := rfl
  have hthird : Fintype.card V ≤ 3 * S.card := by
    unfold FG.FGParams.q at hS
    omega
  let count := (Consensus.convicted rho.Slashable A).card
  change (Fintype.card V : ℚ) * (1 / 3) ≤ (count : ℚ)
  have hcount : S.card ≤ count := hcard
  have hq : (Fintype.card V : ℚ) ≤ 3 * (count : ℚ) := by
    exact_mod_cast (show Fintype.card V ≤ 3 * count from
      hthird.trans (Nat.mul_le_mul_left 3 hcount))
  rw [← div_eq_mul_one_div]
  exact (div_le_iff₀ (by decide : (0 : ℚ) < 3)).mpr (by simpa only [mul_comm] using hq)

end Consensus.EpbsGoldilocks
end
