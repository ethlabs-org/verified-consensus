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

/-- How `FaultyFail` is used: a passed quorum has a signer outside the faulty set. -/
theorem exists_honest_of_not_on {n : Nat} {Q : FG.QuorumRule n} {c : List (FG.FGBlock n)}
    {S F : Finset (Fin n)} (hF : ¬ Q.On c F) (hS : Q.On c S) : ∃ v ∈ S, v ∉ F := by
  by_contra h
  push Not at h
  exact hF (Q.mono h hS)

/-- `FaultyFail` through `b` holds through every earlier time. -/
theorem FaultyFail.mono {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b c : Time}
    (h : FaultyFail tr H b) (hc : c ≤ b) : FaultyFail tr H c :=
  fun y k X Y hX hk => h y k X Y hX (hk.trans hc)

/-- `CertsAgree` through `b` holds through every earlier time. -/
theorem CertsAgree.mono {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b c : Time}
    (h : CertsAgree tr H b) (hc : c ≤ b) : CertsAgree tr H c :=
  have hb : ∀ {y i X}, tr.HoldsBy H c y i X → tr.HoldsBy H b y i X :=
    fun ⟨t, h0, ht, hX⟩ => ⟨t, h0, ht.trans hc, hX⟩
  ⟨fun hX hW => h.final (hb hX) (hb hW), fun hX hW => h.justified (hb hX) (hb hW)⟩

/-- `SameEntry` through `b` holds through every earlier time. -/
theorem SameEntry.mono {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b c : Time}
    (h : SameEntry tr H b) (hc : c ≤ b) : SameEntry tr H c :=
  have hb : ∀ {y i X}, tr.HoldsBy H c y i X → tr.HoldsBy H b y i X :=
    fun ⟨t, h0, ht, hX⟩ => ⟨t, h0, ht.trans hc, hX⟩
  fun hX hW => h (hb hX) (hb hW)

/-- `QuorumFacts` through `b` hold through every earlier time. -/
theorem QuorumFacts.mono {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b c : Time}
    (h : QuorumFacts tr H b) (hc : c ≤ b) : QuorumFacts tr H c :=
  ⟨h.faulty.mono hc, fun y k X Y hy hk => h.pass y k X Y hy (hk.trans hc), h.agree.mono hc,
    SameEntry.mono h.entry hc⟩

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

/-- **Stock**: with at most a third of the validators faulty through `b`, `HonestPass` holds. -/
theorem honestPass_stock [P.fg.StockRule] {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
    (h0 : ∀ i, 0 ≤ tr.time i) (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ P.n - 1) :
    HonestPass tr H b :=
  fun _ k _ _ _ hk _ _ _ => honest_on_of_faults (hf _ (h0 k) hk) _

/-! ### What `CertsAgree` gives about held blocks -/

/-- The certificates of two stores that hold blocks by `b` agree. So the store proofs over
`Store.CertsAgreeWith` apply. -/
theorem CertsAgree.agreeWith {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
    (h : CertsAgree tr H b) {y z : Fin P.n} {i k : Nat} {B B' : A.Blk}
    (hB : tr.HoldsBy H b y i B) (hB' : tr.HoldsBy H b z k B') :
    (tr.state y i).fg.CertsAgreeWith (tr.state z k).fg := by
  obtain ⟨t, h0, h1, h2, h3, -⟩ := hB
  obtain ⟨u, h0', h1', h2', h3', -⟩ := hB'
  exact ⟨fun hX hW => h.final ⟨t, h0, h1, h2, h3, hX⟩ ⟨u, h0', h1', h2', h3', hW⟩,
    fun hX hW => h.justified ⟨t, h0, h1, h2, h3, hX⟩ ⟨u, h0', h1', h2', h3', hW⟩⟩

/-- **Equal justified heights agree**, for any rule whose certificates agree. -/
theorem CertsAgree.J_eq {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
    (h : CertsAgree tr H b) {y z : Fin P.n} {i k : Nat} {B B' : A.Blk}
    (hB : tr.HoldsBy H b y i B) (hB' : tr.HoldsBy H b z k B')
    (hR : (tr.state y i).fg.Reachable A.genesisPayload)
    (hR' : (tr.state z k).fg.Reachable A.genesisPayload)
    (he : ((tr.state y i).fg.σ B.root).hj = ((tr.state z k).fg.σ B'.root).hj) :
    ((tr.state y i).fg.σ B.root).J = ((tr.state z k).fg.σ B'.root).J :=
  ProtocolBlocks.J_eq_of_hj_eq_of_safe hR hR' (h.agreeWith hB hB') hB.choose_spec.2.2.2.2
    hB'.choose_spec.2.2.2.2 he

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
    (tr.state z k).fg.Anc F W :=
  ProtocolBlocks.finalized_anc_of_safe hR hR' hU hsub hsub' (h.agreeWith hX hW)
    hX.choose_spec.2.2.2.2 hF hFr hW.choose_spec.2.2.2.2 hlt

/-- **The cached finalized block is below every held block of height at least `h_max`**, for any
rule whose certificates agree. -/
theorem CertsAgree.F_anc_of_hmax_le {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
    (h : CertsAgree tr H b) {y z : Fin P.n} {i k : Nat} {X W : A.Blk}
    (hX : tr.HoldsBy H b y i X) (hW : tr.HoldsBy H b z k W)
    (hR : (tr.state y i).fg.Reachable A.genesisPayload)
    (hR' : (tr.state z k).fg.Reachable A.genesisPayload)
    {U : Set A.Blk} (hU : Coherent U) (hsub : (tr.state y i).fg.tree ⊆ U)
    (hsub' : (tr.state z k).fg.tree ⊆ U)
    (hle : (tr.state y i).fg.hmax ≤ ((tr.state z k).fg.σ W.root).h) :
    (tr.state z k).fg.Anc (tr.state y i).fg.F W :=
  ProtocolBlocks.F_anc_of_hmax_le_of_safe hR hR' hU hsub hsub' (h.agreeWith hX hW)
    hW.choose_spec.2.2.2.2 hle

/-- **Equal cached justified heights give equal cached justifications**, for any rule whose
certificates agree. -/
theorem CertsAgree.J_eq_of_cache_hj_eq {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
    (h : CertsAgree tr H b) {y z : Fin P.n} {i k : Nat} {X W : A.Blk}
    (hX : tr.HoldsBy H b y i X) (hW : tr.HoldsBy H b z k W)
    (hR : (tr.state y i).fg.Reachable A.genesisPayload)
    (hR' : (tr.state z k).fg.Reachable A.genesisPayload)
    {U : Set A.Blk} (hU : Coherent U) (hsub : (tr.state y i).fg.tree ⊆ U)
    (hsub' : (tr.state z k).fg.tree ⊆ U)
    (he : (tr.state y i).fg.hj = (tr.state z k).fg.hj) :
    (tr.state y i).fg.J = (tr.state z k).fg.J :=
  ProtocolBlocks.J_eq_of_cache_hj_eq_of_safe hR hR' hU hsub hsub' (h.agreeWith hX hW) he

end Consensus.Goldilocks

end
