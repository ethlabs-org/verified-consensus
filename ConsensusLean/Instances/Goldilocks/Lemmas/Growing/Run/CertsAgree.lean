module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.QuorumFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Accountable
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Replay

public section

/-! # Certificates that agree on a run

* `CertsAgree.F_anc_of_hj_lt`: the finalized tip of one honest observation is below every block of
  another whose height exceeds the first observation's justified height;
* `certsAgree_of_margin`: the stock rule gives `CertsAgree` when the faulty validators are fewer
  than two quorums share;
* `quorumFacts_of_third`: below a third of faults it gives the four `QuorumFacts`. -/

namespace Consensus.Goldilocks

variable {P : Params} {A : NodeAC P} {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
  {proposer : Nat → Fin P.n} {dg : Digest (List (FG.Att P.n)) A.Payload} {sg : A.Msg → Fin P.n}
  {ini : Fin P.n → A.State}

/-- `CertsAgree.F_anc_of_hj_lt` in the store of the second reader. -/
theorem CertsAgree.F_storeAnc_of_hj_lt (h : CertsAgree tr H b)
    (hrun : Growing.LocalRun proposer dg H sg tr ini) (hU : Coherent (tr.HonestBlocksAt H))
    {y z : Fin P.n} {i k : Nat} {t u : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t) (hu : 0 ≤ u) (hub : u ≤ b)
    (hk : ∀ q < k, tr.time q ≤ u) (hz : z ∈ H u) {W : A.Blk}
    (hW : W ∈ (tr.state z k).fg.tree)
    (hlt : (tr.state y i).fg.hj < ((tr.state z k).fg.σ W.root).h) :
    (tr.state z k).fg.Anc (tr.state y i).fg.F W := by
  have hR := hrun.reachable_at ht hi hy
  have hR' := hrun.reachable_at hu hk hz
  have hsub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ hB => ⟨y, i, t, ht, hi, hy, hB⟩
  have hsub' : (tr.state z k).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ hB => ⟨z, k, u, hu, hk, hz, hB⟩
  have hcoh := hU.mono hsub
  obtain ⟨-, -, hg, hgen⟩ := Store.accepted_tree _ _ _ _ hR
  obtain ⟨hFm, -, hFJ, -, -, -, X, hX, hXF⟩ := Store.cache_invariants _ _ _ _ hR
  have hgen' : (tr.state y i).fg.F.root = P.genesisRoot →
      (tr.state z k).fg.Anc (tr.state y i).fg.F W := fun he => by
    rw [hcoh.1 hFm hg he]
    exact (Store.accepted_tree _ _ _ _ hR').2.2.2 W hW
  rcases ProtocolBlocks.fin_pair_self_entry hR hX with ⟨he, -⟩ | ⟨E, hE, hEr, hEh, -⟩
  · exact hgen' (hXF.symm.trans he)
  obtain rfl : E = (tr.state y i).fg.F := hcoh.1 hE hFm (hEr.trans hXF)
  rcases ProtocolBlocks.J_self_entry hR with ⟨hJg, -⟩ | ⟨hJh, -⟩
  · rw [hJg] at hFJ
    exact hgen' (congrArg Block.root (Anc.antisymm hcoh hFJ (hgen _ hFm)))
  have := Healing.h_le_of_store_anc hR hFJ
  exact h.finalized_anc ⟨t, ht, htb, hi, hy, hX⟩ ⟨u, hu, hub, hk, hz, hW⟩ hR hR' hU hsub hsub'
    hFm hXF.symm (by omega)

/-- **`Σ.F` is below every held block above `Σ.h_j`**, for any rule whose certificates agree.
Each reader is honest at its own time, with all its cuts before that time. -/
theorem CertsAgree.F_anc_of_hj_lt (h : CertsAgree tr H b)
    (hrun : Growing.LocalRun proposer dg H sg tr ini) (hU : Coherent (tr.HonestBlocksAt H))
    {y z : Fin P.n} {i k : Nat} {t u : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t) (hu : 0 ≤ u) (hub : u ≤ b)
    (hk : ∀ q < k, tr.time q ≤ u) (hz : z ∈ H u) {W : A.Blk}
    (hW : W ∈ (tr.state z k).fg.tree)
    (hlt : (tr.state y i).fg.hj < ((tr.state z k).fg.σ W.root).h) :
    Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F W :=
  (h.F_storeAnc_of_hj_lt hrun hU ht htb hi hy hu hub hk hz hW hlt).mono
    fun _ hB => ⟨z, k, u, hu, hk, hz, hB⟩

/-- **Stock**: two quorums share more validators than the faulty ones, so an honest signer of both
certificates would have signed a slashable pair. -/
theorem certsAgree_of_margin [P.fg.StockRule]
    (hrun : Growing.LocalRun proposer dg H sg tr ini)
    (hf : ∀ t, 0 ≤ t → t ≤ b → (H t)ᶜ.ncard < 2 * P.fg.q - P.n) : CertsAgree tr H b := by
  -- two certificates with slashable common signers cannot both be held
  have key : ∀ {y i X z k W c B d D} {S T : Finset (Fin P.n)},
      tr.HoldsBy H b y i X → tr.HoldsBy H b z k W →
      c ++ [B] <+: ((tr.state y i).fg.σ X.root).chain →
      d ++ [D] <+: ((tr.state z k).fg.σ W.root).chain →
      P.fg.quorum.On (c ++ [B]) S → P.fg.quorum.On (d ++ [D]) T →
      ¬ ∀ v ∈ S ∩ T, ∃ a ∈ P.fg.chainAtts (c ++ [B]), ∃ e ∈ P.fg.chainAtts (d ++ [D]),
        a.val = v ∧ FG.slashable a e := by
    rintro y i X z k W c B d D S T ⟨t, ht, htb, hi, hy, hX⟩ ⟨u, hu, hub, hk, hz, hW⟩ hc hd
      hS hT hs
    have hcard : 2 * P.fg.q - P.n ≤ (S ∩ T).card :=
      (FG.quorum_intersection P.fg S T (P.fg.on_iff.1 hS) (P.fg.on_iff.1 hT)).1
    have hm := hf (max t u) (le_max_of_le_left ht) (max_le htb hub)
    obtain ⟨v, hv, hvH⟩ : ∃ v ∈ S ∩ T, v ∈ H (max t u) := by
      by_contra! h
      have := Set.ncard_le_ncard (s := ((S ∩ T : Finset (Fin P.n)) : Set (Fin P.n)))
        (t := (H (max t u))ᶜ) h
      rw [Set.ncard_coe_finset] at this
      exact absurd (hcard.trans this) (Nat.not_le.2 hm)
    obtain ⟨a, ha, e, he, rfl, hsl⟩ := hs v hv
    obtain ⟨Y, hY, -, haY⟩ := ProtocolBlocks.held_chainAtts (hrun.reachable_at ht hi hy) hX
      ((hc.sublist.flatMap _).subset ha)
    obtain ⟨Z, hZ, -, heZ⟩ := ProtocolBlocks.held_chainAtts (hrun.reachable_at hu hk hz) hW
      ((hd.sublist.flatMap _).subset he)
    exact hrun.held_atts_safe_at ht hi hy hu hk hz (le_max_left _ _) (le_max_right _ _) a e
      ⟨Y, hY, haY⟩ ⟨Z, hZ, heZ⟩ hvH hsl
  constructor
  · intro y i X z k W c B d D j x x' S T hX hW hc hd hS hT
    by_contra hne
    have hT' : P.fg.quorum.On (d ++ [D]) T := by
      rcases hT with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> exact h
    exact key hX hW hc hd hS.choose_spec.choose_spec.2.2.1 hT' (hS.slashable_of_leavesBy hT hne)
  · intro y i X z k W c B d D j x x' S T hX hW hc hd hS hT
    by_contra hne
    exact key hX hW hc hd hS.choose_spec.choose_spec.2.2.1 hT.choose_spec.choose_spec.2.2.1
      (hS.slashable_of_justifiesBy hT hne)

/-- **Stock**: below a third of faults, the four quorum facts hold. -/
theorem quorumFacts_of_third [P.fg.StockRule]
    (hrun : Growing.LocalRun proposer dg H sg tr ini)
    (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ P.n - 1) :
    QuorumFacts tr H b := by
  have hq : P.fg.q = (2 * P.n + 2) / 3 := rfl
  have hn := P.hn
  exact ⟨faultyFail_of_card hrun.time_nonneg fun t h0 ht => by have := hf t h0 ht; omega,
    honestPass_stock hrun.time_nonneg hf,
    certsAgree_of_margin hrun fun t h0 ht => by have := hf t h0 ht; omega,
    sameEntry_stock tr H b⟩

end Consensus.Goldilocks

end
