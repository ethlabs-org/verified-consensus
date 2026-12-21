module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.QuorumFacts
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Store

public section

/-! # A passed quorum has a row that its signer released while honest

The one use of `FaultyFail`. The holder of a block accepted every block of its chain itself, while
it was honest. At the acceptance of the block that completed a certificate the faulty were not a
quorum, so one signer was honest then, and so was honest when it signed. The signer may have turned
faulty since. -/

namespace Consensus.Goldilocks

variable {P : Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
  {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Time → Set (Fin P.n)}
  {sg : A.Msg → Fin P.n} {tr : RunTrace A} {ini : Fin P.n → A.State}

/-- An attestation with `R`, in a block below `W` in the tree of `y` at cut `i`, that its signer
signed while honest. -/
def RunTrace.SignedRow (tr : RunTrace A) (H : Time → Set (Fin P.n)) (y : Fin P.n) (i : Nat)
    (W : A.Blk) (R : FG.Att P.n → Prop) : Prop :=
  ∃ Z ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc Z W ∧ ∃ a ∈ Z.fgPayload, R a ∧
    ∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j)

theorem RunTrace.signedRow_iff {y : Fin P.n} {i : Nat} {W : A.Blk} {R : FG.Att P.n → Prop} :
    tr.SignedRow H y i W R ↔
      ∃ Z ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc Z W ∧ ∃ a ∈ Z.fgPayload, R a ∧
        ∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j) := by rfl

namespace FaultyFail

variable {b : Time}

private theorem reachable (hrun : Growing.LocalRun proposer dg H sg tr ini) {y : Fin P.n}
    {k : Nat} {u : Time} (hu : 0 ≤ u) (hk : ∀ q < k, tr.time q ≤ u) (hy : y ∈ H u) :
    (tr.state y k).fg.Reachable A.genesisPayload := by
  have h := Compose.fg_reachable (hrun.upTo hu) hy k
  rwa [Trace.upTo_state tr y hk] at h

/-- **A certificate on a held chain has a row signed while honest.** -/
theorem signedRow (h : FaultyFail tr H b) (hrun : Growing.LocalRun proposer dg H sg tr ini)
    {y : Fin P.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b) (hi : ∀ q < i, tr.time q ≤ t)
    (hy : y ∈ H t) {W : A.Blk} (hW : W ∈ (tr.state y i).fg.tree)
    {d : List (FG.FGBlock P.n)} {D : FG.FGBlock P.n} {S : Finset (Fin P.n)}
    (hd : d ++ [D] <+: ((tr.state y i).fg.σ W.root).chain) (hQ : P.quorum.On d S)
    {R : FG.Att P.n → Prop}
    (hS : ∀ v ∈ S, ∃ a ∈ P.fg.chainAtts (d ++ [D]), a.val = v ∧ R a) :
    tr.SignedRow H y i W R := by
  classical
  have cases_ : ∀ {k : Nat} {X : A.Blk}, k ≤ i → X ∈ (tr.state y k).fg.tree →
      X = P.genesisBlock A.genesisPayload ∨ ∃ m < k, tr.AcceptAt y m X := fun {k X} hk hX => by
    have hX' : X ∈ ((tr.upTo t).state y k).fg.tree := by
      rwa [Trace.upTo_state tr y fun q hq => hi q (by omega)]
    exact (Compose.tree_cases (hrun.upTo ht) hy hX').imp_right
      fun ⟨m, hm, hX⟩ => ⟨m, hm, ((RunTrace.upTo_acceptAt tr).mp hX).2⟩
  have mono : ∀ {k : Nat}, k ≤ i → (tr.state y k).fg.tree ⊆ (tr.state y i).fg.tree := by
    intro k hk
    have h := Compose.tree_mono (hrun.upTo ht) hy hk
    rwa [Trace.upTo_state tr y hi, Trace.upTo_state tr y fun q hq => hi q (by omega)] at h
  have hR := reachable hrun ht hi hy
  have hcoh := (Store.accepted_tree _ _ _ _ hR).2.1
  obtain ⟨Y, hY, C, hC, hp, hCD, hCW, rfl⟩ := ProtocolBlocks.held_prefix hR hW hd
  rcases cases_ le_rfl hC with rfl | ⟨k, hk, hacc⟩
  · cases hp
  have hyk := hrun.antitone (hi k hk) hy
  have hk0 := hrun.time_nonneg k
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => hrun.time_mono hq.le
  have hle1 : ∀ q < k + 1, tr.time q ≤ tr.time k := fun q hq => hrun.time_mono (by omega)
  have hRk := reachable hrun hk0 hle hyk
  have hRk1 := reachable hrun hk0 hle1 hyk
  -- the parent is held at the acceptance, and the test read its chain
  obtain ⟨pr, σ', -, hs, hp', -, hb, -⟩ :=
    Store.onBlock_fields (hrun.cutLaw y k _ hacc hyk).2.1
  obtain rfl : Y.root = pr := Option.some.inj (hp.symm.trans hp')
  obtain ⟨Y', hY'⟩ := Option.isSome_iff_exists.1 hs
  have hY'r := hRk.blocks_root hY'
  have hYk : Y ∈ (tr.state y k).fg.tree := by
    have hY't : Y' ∈ (tr.state y k).fg.tree := by change _ = _; rw [hY'r, hY']
    exact hcoh.1 (mono hk.le hY't) hY hY'r ▸ hY't
  have hσ := Healing.Store.σ_eq_of_mem hRk hR hcoh.1 (mono hk.le) subset_rfl hYk hY
  have hF := h y k C Y hyk ((hi k hk).trans htb) hacc hYk hp
  rw [hσ] at hF
  obtain ⟨v, hvS, hv⟩ := exists_honest_of_not_on hF hQ
  have hvk : v ∈ H (tr.time k) := by simpa using hv
  -- after that acceptance the holder has the signer's row
  have hC1 : C ∈ (tr.state y (k + 1)).fg.tree := by
    change _ = _
    rw [tr.state_succ_of_call hacc, hb, Function.update_self]
  have hσC := Healing.Store.σ_eq_of_mem hRk1 hR hcoh.1 (mono hk) subset_rfl hC1 hC
  obtain ⟨a, ha, rfl, hRa⟩ := hS v hvS
  subst hCD
  rw [← ProtocolBlocks.held_chain_step hR hY hC hp, ← hσC] at ha
  obtain ⟨Z, hZ, hZC, haZ⟩ := ProtocolBlocks.held_chainAtts hRk1 hC1 ha
  refine ⟨Z, mono hk hZ, (Anc.mono (mono hk) hZC).trans hCW, a, haZ, hRa, ?_⟩
  rcases cases_ hk hZ with rfl | ⟨m, hm, hZm⟩
  · cases haZ
  have hmk := hrun.time_mono (Nat.lt_succ_iff.1 hm)
  obtain ⟨j, hj, hs⟩ := hrun.att_unforgeable y m a (hrun.antitone hmk hyk)
    (Or.inr ⟨Z, ⟨true, hZm⟩, haZ⟩) (hrun.antitone hmk hvk)
  exact ⟨j, by omega, hs, hrun.antitone ((hrun.time_mono hj.le).trans hmk) hvk⟩

variable {y : Fin P.n} {i : Nat} {t : Time}

/-- A held chain has left the height of `E` with a row on the entry of `E`. -/
theorem left_row (h : FaultyFail tr H b) (hrun : Growing.LocalRun proposer dg H sg tr ini)
    (ht : 0 ≤ t) (htb : t ≤ b) (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    {E W : A.Blk} (hE : E ∈ (tr.state y i).fg.tree) (hW : W ∈ (tr.state y i).fg.tree)
    (hEW : (tr.state y i).fg.Anc E W)
    (hlt : ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ W.root).h) :
    tr.SignedRow H y i W fun a =>
      a.h = ((tr.state y i).fg.σ E.root).h ∧ a.T = ((tr.state y i).fg.σ E.root).Th := by
  have hR := reachable hrun ht hi hy
  have hE1 := (FG.chain_invariants P.fg _ _ (ProtocolBlocks.held_certified hR hE).1).1
  obtain ⟨d, D, x, S, hd, hS, -, hv⟩ :=
    (ProtocolBlocks.held_certified hR hW).2.leaves _ hE1 hlt
  obtain ⟨τ, hτ, hQ, eh, eT⟩ : ∃ τ, P.fg.chainState d = some τ ∧ P.quorum.On d S ∧
      τ.h = ((tr.state y i).fg.σ E.root).h ∧ τ.Th = x := by
    rcases hS with ⟨τ, _, h, _, hQ, e₁, e₂, _⟩ | ⟨τ, _, h, _, hQ, e₁, e₂, _⟩ <;>
      exact ⟨τ, h, hQ, e₁, e₂⟩
  obtain ⟨Y, hY, C, hC, hp, -, hCW, rfl⟩ := ProtocolBlocks.held_prefix hR hW hd
  obtain rfl := Option.some.inj ((ProtocolBlocks.held_certified hR hY).1.symm.trans hτ)
  have hYW : (tr.state y i).fg.Anc Y W := .head ⟨hY, hC, hp⟩ hCW
  have hx : x = ((tr.state y i).fg.σ E.root).Th := by
    rcases Anc.total (Store.accepted_tree _ _ _ _ hR).2.1 hEW hYW with h | h
    · exact eT.symm.trans (Healing.Th_eq_of_anc hR h eh)
    · exact eT.symm.trans (Healing.Th_eq_of_anc hR h eh.symm).symm
  exact h.signedRow hrun ht htb hi hy hW hd hQ (hx ▸ hv)

/-- The cached justified and finalized blocks are genesis or have a target vote. -/
theorem cache_row (h : FaultyFail tr H b) (hrun : Growing.LocalRun proposer dg H sg tr ini)
    (ht : 0 ≤ t) (htb : t ≤ b) (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t) :
    ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set A.Blk), X.root = P.genesisRoot ∨
      ∃ W ∈ (tr.state y i).fg.tree,
        tr.SignedRow H y i W fun a => a.T = X.root ∧ a.timeout = false := by
  have hR := reachable hrun ht hi hy
  obtain ⟨-, -, -, ⟨BJ, hBJ, hJ, -⟩, -, -, BF, hBF, hF⟩ := Store.cache_invariants _ _ _ _ hR
  rintro X (rfl | rfl)
  · obtain ⟨hc, hC⟩ := ProtocolBlocks.held_certified hR hBJ
    rcases Nat.eq_zero_or_pos ((tr.state y i).fg.σ BJ.root).hj with h0 | h0
    · exact .inl (hJ ▸ (FG.chain_invariants P.fg _ _ hc).2.2.2.1 h0)
    · obtain ⟨d, D, S, hd, ⟨_, _, _, _, hQ, _⟩, hv⟩ := hC.justified h0
      exact .inr ⟨BJ, hBJ, h.signedRow hrun ht htb hi hy hBJ hd hQ fun v hvS =>
        (hv v hvS).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2.1.trans hJ, h.2.2.2.2⟩⟩
  · obtain ⟨hc, hC⟩ := ProtocolBlocks.held_certified hR hBF
    rcases Nat.eq_zero_or_pos ((tr.state y i).fg.σ BF.root).hF with h0 | h0
    · exact .inl (hF ▸ (FG.chain_invariants P.fg _ _ hc).2.2.2.2.1 h0)
    · obtain ⟨d, D, S, hd, ⟨_, _, _, _, hQ, _⟩, hv⟩ := hC.final_justified h0
      exact .inr ⟨BF, hBF, h.signedRow hrun ht htb hi hy hBF hd hQ fun v hvS =>
        (hv v hvS).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2.1.trans hF, h.2.2.2.2⟩⟩

end FaultyFail

end Consensus.Goldilocks

end
