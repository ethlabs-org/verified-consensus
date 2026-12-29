module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates

public section

/-! # Relations between the quorum facts, and the stock rule -/

namespace Consensus.Goldilocks

variable {P : Params} {A : NodeAC P}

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
  intro y i X Y _ hi _ _ hF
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

/-- **Stock**: with at most a third of the validators faulty through `b`, `HonestPass` holds. -/
theorem honestPass_stock [P.fg.StockRule] {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
    (h0 : ∀ i, 0 ≤ tr.time i) (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ P.n - 1) :
    HonestPass tr H b :=
  fun _ k _ _ _ hk _ _ _ => honest_on_of_faults (hf _ (h0 k) hk) _

/-! ### What `CertsAgree` gives about held blocks -/

end Consensus.Goldilocks

end
