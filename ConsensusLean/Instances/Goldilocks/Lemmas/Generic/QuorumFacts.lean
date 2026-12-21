module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates

public section

/-! # Relations between the quorum facts, and the stock rule -/

namespace Consensus.Goldilocks

variable {P : Params} {A : NodeAC P}

open Classical in
/-- The healthy supply implies the sleepy fact, by the law `meet`. -/
theorem HonestPass.faultyFail
    {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
    (anti : Antitone H) (h : HonestPass tr H b) : FaultyFail tr H b := by
  intro y i X Y hy hi hX hY hp hF
  obtain ⟨v, hv⟩ := P.quorum.meet hF (h y i X Y hy hi hX hY hp)
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact hv.1 (anti hi hv.2)

/-- How `FaultyFail` is used: a passed quorum has a signer outside the faulty set. -/
theorem exists_honest_of_not_on {n : Nat} {Q : FG.QuorumRule n} {c : List (FG.FGBlock n)}
    {S F : Finset (Fin n)} (hF : ¬ Q.On c F) (hS : Q.On c S) : ∃ v ∈ S, v ∉ F := by
  by_contra h
  push Not at h
  exact hF (Q.mono h hS)

open Classical in
/-- Stock: `FaultyFail` is today's premise `Fᶜ.ncard < q`, at each cut. -/
theorem faultyFail_of_card [P.fg.StockRule] {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
    (h0 : ∀ i, 0 ≤ tr.time i) (hf : ∀ t, 0 ≤ t → t ≤ b → (H t)ᶜ.ncard < P.fg.q) :
    FaultyFail tr H b := by
  intro y i X Y _ hi _ _ _ hF
  have h := (FG.FGParams.on_iff (gp := P.fg)).1 hF
  have h2 := hf _ (h0 i) hi
  have e : (Finset.univ.filter (· ∉ H (tr.time i)) : Finset (Fin P.n)).card =
      (H (tr.time i))ᶜ.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  exact absurd (e ▸ h) (Nat.not_le.2 h2)

/-- The stock rule reads no chain. -/
theorem sameEntry_stock [P.fg.StockRule] (tr : RunTrace A) (H : Time → Set (Fin P.n)) (b : Time) :
    SameEntry tr H b := by
  intro y i X z k W _ _ _ _ S hS
  exact (FG.FGParams.on_iff (gp := P.fg)).2 ((FG.FGParams.on_iff (gp := P.fg)).1 hS)

/-- The use of `SameEntry` at one store: every held block on the entry of `W` tests like `W`. -/
theorem SameEntry.sameEntryAs {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
    (h : SameEntry tr H b) {y : Fin P.n} {i : Nat}
    (hh : ∀ X ∈ (tr.state y i).fg.tree, tr.HoldsBy H b y i X) {W : A.Blk}
    (hW : W ∈ (tr.state y i).fg.tree) : (tr.state y i).fg.SameEntryAs W :=
  Store.sameEntryAs_iff.2 fun X hX he hT S hS => h (hh X hX) (hh W hW) he hT S hS

/-- At one store of the stock rule, every block tests like `W`. -/
theorem sameEntryAs_stock [P.fg.StockRule] (st : Store P A.Payload) (W : A.Blk) :
    st.SameEntryAs W :=
  Store.sameEntryAs_iff.2 fun _ _ _ _ _ h => P.fg.on_iff.2 (P.fg.on_iff.1 h)

open Classical in
/-- Stock: at a third of faults at most, the honest validators are a quorum for every block. -/
theorem honest_on_of_faults [P.fg.StockRule] {H : Set (Fin P.n)} (hf : 3 * Hᶜ.ncard ≤ P.n - 1)
    (c : List (FG.FGBlock P.n)) : P.quorum.On c (Finset.univ.filter (· ∈ H)) := by
  refine P.fg.on_iff.2 ?_
  have hcard : (Finset.univ.filter (· ∈ H) : Finset (Fin P.n)).card = H.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  change (2 * P.n + 2) / 3 ≤ (Finset.univ.filter (· ∈ H) : Finset (Fin P.n)).card
  rw [hcard]
  have hn : H.ncard + Hᶜ.ncard = P.n := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hp : 1 ≤ P.n := P.hn
  omega

open Classical in
/-- The use of `HonestPass`: the validators honest at the acceptance of `X` are a quorum for it. -/
theorem HonestPass.on_parent {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
    (h : HonestPass tr H b) (anti : Antitone H) {y : Fin P.n} {i : Nat} {X Y : A.Blk}
    (hy : y ∈ H (tr.time i)) (hi : tr.time i ≤ b) (hX : tr.AcceptAt y i X)
    (hY : Y ∈ (tr.state y i).fg.tree) (hp : X.parent = some Y.root) :
    P.quorum.On ((tr.state y i).fg.σ Y.root).chain
      (Finset.univ.filter (· ∈ H (tr.time i))) :=
  P.quorum.on_mono (fun v hv => by simpa using anti hi (by simpa using hv))
    (h y i X Y hy hi hX hY hp)

/-! ### What `CertsAgree` gives about held blocks -/

/-- **Equal justified heights agree**, for any rule whose certificates agree. -/
theorem CertsAgree.J_eq {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
    (h : CertsAgree tr H b) {y z : Fin P.n} {i k : Nat} {B B' : A.Blk}
    (hB : tr.HoldsBy H b y i B) (hB' : tr.HoldsBy H b z k B')
    (hR : (tr.state y i).fg.Reachable A.genesisPayload)
    (hR' : (tr.state z k).fg.Reachable A.genesisPayload)
    (he : ((tr.state y i).fg.σ B.root).hj = ((tr.state z k).fg.σ B'.root).hj) :
    ((tr.state y i).fg.σ B.root).J = ((tr.state z k).fg.σ B'.root).J := by
  obtain ⟨c, hc, -⟩ := ProtocolBlocks.held_chain hR hB.choose_spec.2.2.2.2
  obtain ⟨c', hc', -⟩ := ProtocolBlocks.held_chain hR' hB'.choose_spec.2.2.2.2
  obtain ⟨-, -, -, hJ, -⟩ := FG.chain_invariants _ _ _ hc
  obtain ⟨-, -, -, hJ', -⟩ := FG.chain_invariants _ _ _ hc'
  rcases Nat.eq_zero_or_pos ((tr.state y i).fg.σ B.root).hj with h0 | h0
  · exact (hJ h0).trans (hJ' (he ▸ h0)).symm
  · obtain ⟨d, D, S, hd, hS, -⟩ :=
      (ProtocolBlocks.held_certified hR hB.choose_spec.2.2.2.2).2.justified h0
    obtain ⟨d', D', S', hd', hS', -⟩ :=
      (ProtocolBlocks.held_certified hR' hB'.choose_spec.2.2.2.2).2.justified (he ▸ h0)
    exact h.justified hB hB' hd hd' hS (he ▸ hS')

/-- **A finalized block is below every held block of a greater height**, for any rule whose
certificates agree. -/
theorem CertsAgree.finalized_anc {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
    (h : CertsAgree tr H b) {y z : Fin P.n} {i k : Nat} {X F W : A.Blk}
    (hX : tr.HoldsBy H b y i X) (hW : tr.HoldsBy H b z k W)
    (hR : (tr.state y i).fg.Reachable A.genesisPayload)
    (hR' : (tr.state z k).fg.Reachable A.genesisPayload)
    {U : Set A.Blk} (hU : Coherent U) (hsub : (tr.state y i).fg.tree ⊆ U)
    (hsub' : (tr.state z k).fg.tree ⊆ U) (hF : F ∈ (tr.state y i).fg.tree)
    (hFr : F.root = ((tr.state y i).fg.σ X.root).F)
    (hlt : ((tr.state y i).fg.σ X.root).hF < ((tr.state z k).fg.σ W.root).h) :
    (tr.state z k).fg.Anc F W := by
  obtain ⟨c, hc, -⟩ := ProtocolBlocks.held_chain hR hX.choose_spec.2.2.2.2
  obtain ⟨c', hc', hmem, -⟩ := ProtocolBlocks.held_chain hR' hW.choose_spec.2.2.2.2
  obtain ⟨-, -, -, -, hF0, -⟩ := FG.chain_invariants _ _ _ hc
  have hC' := P.fg.certified hc'
  have hroot : ((tr.state y i).fg.σ X.root).F ∈ P.fg.roots (c'.map Block.fgView) := by
    rcases Nat.eq_zero_or_pos ((tr.state y i).fg.σ X.root).hF with h0 | h0
    · rw [hF0 h0]; exact List.mem_cons_self
    · obtain ⟨d, D, S, hd, hS, -⟩ :=
      (ProtocolBlocks.held_certified hR hX.choose_spec.2.2.2.2).2.final h0
      obtain ⟨d', D', x, S', hd', hS', hx, -⟩ := hC'.leaves _ h0 hlt
      rw [← hC'.chain_eq] at hd'
      exact h.final hX hW hd hd' hS hS' ▸ hx
  obtain ⟨Y, hY, hYr⟩ : ∃ Y ∈ P.genesisBlock A.genesisPayload :: c', Y.root = F.root := by
    simp only [FG.FGParams.roots, List.mem_cons, List.mem_map] at hroot
    rcases hroot with h0 | ⟨Y', hY', hYr⟩
    · exact ⟨_, List.mem_cons_self, (hFr.trans h0).symm⟩
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hY'
    exact ⟨Y, List.mem_cons_of_mem _ hY, hYr.trans hFr.symm⟩
  obtain ⟨hYm, hYW⟩ := hmem Y hY
  exact hU.1 (hsub' hYm) (hsub hF) hYr ▸ hYW

end Consensus.Goldilocks

end
