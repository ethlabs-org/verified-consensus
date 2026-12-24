module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Certificates
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Trace
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Honest
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # Finalized safety (G1.4)

The finalized blocks of two nodes, each honest when it is read, are compatible if few enough
validators are faulty by the later reading. -/

/-! ## FG finalized safety under growing faults

Each reader is honest at its own cut. Certificate intersection is charged at the later
observation, and only the intersecting signer's execution is retained through that time. -/

namespace Consensus.Goldilocks.Growing

variable {P : Params} {ACP : Type} {acp₀ : ACP} {H : Time → Set (Fin P.n)}
  {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}

/-- An honest store supplies a finalized chain and genuine signatures for signers still
honest at its observation. Its reader need not remain honest after that observation. -/
theorem FGLocalRun.finalized_chain_upTo (hr : FGLocalRun acp₀ H U tr)
    {y : Fin P.n} {i : Nat} {t : Time} (ht : 0 ≤ t)
    (hle : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    ∃ c σ, P.fg.chainState c = some σ ∧ σ.F = (tr.store y i).F.root ∧
      (tr.store y i).F ∈ U ∧ (∀ X ∈ U, X.root ∈ P.fg.roots c → Compatible U X (tr.store y i).F) ∧
      (∀ a ∈ P.fg.chainAtts c, a.val ∈ H t → ∃ k < i, tr.SignAt a.val k a) ∧
      ∃ B ∈ (tr.store y i).tree, ∀ a ∈ P.fg.chainAtts c,
        ∃ Y ∈ (tr.store y i).tree, (tr.store y i).Anc Y B ∧ a ∈ Y.fgPayload := by
  have hs := Trace.upTo_state tr y hle
  obtain ⟨c, σ, hc, hF, hU, hcompat, hsign, hchain⟩ :=
    Store.finalized_chain (hr.upTo ht) hy i
  simp only [FGTrace.store, hs] at hF hU hcompat hchain
  refine ⟨c, σ, hc, hF, hU, hcompat, fun a ha hv => ?_, hchain⟩
  obtain ⟨k, hk, src, hcall⟩ := hsign a ha hv
  exact ⟨k, hk, src, ((Trace.upTo_callAt tr).mp hcall).2⟩

/-- Cut-time specialization of the read-point finalized chain. -/
theorem FGLocalRun.finalized_chain (hr : FGLocalRun acp₀ H U tr)
    {y : Fin P.n} {i : Nat} (hy : y ∈ H (tr.time i)) :
    ∃ c σ, P.fg.chainState c = some σ ∧ σ.F = (tr.store y i).F.root ∧
      (tr.store y i).F ∈ U ∧ (∀ X ∈ U, X.root ∈ P.fg.roots c → Compatible U X (tr.store y i).F) ∧
      (∀ a ∈ P.fg.chainAtts c, a.val ∈ H (tr.time i) → ∃ k < i, tr.SignAt a.val k a) ∧
      ∃ B ∈ (tr.store y i).tree, ∀ a ∈ P.fg.chainAtts c,
        ∃ Y ∈ (tr.store y i).tree, (tr.store y i).Anc Y B ∧ a ∈ Y.fgPayload :=
  hr.finalized_chain_upTo (hr.time_nonneg i) (fun _ hk => hr.time_mono hk.le) hy

/-- The store of a node honest at an observation is reachable. -/
theorem FGLocalRun.store_reachable_at (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} {i : Nat}
    {t : Time} (ht : 0 ≤ t) (hle : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    (tr.store y i).Reachable acp₀ := by
  simpa only [FGTrace.store, Trace.upTo_state tr y hle] using
    Store.store_reachable_of_exec (hr.exec_upTo ht) hy i

/-- An attestation that a node honest at `t` holds, of a signer honest at `t`, was signed before. -/
private theorem FGLocalRun.held_signed (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} {i : Nat}
    {t : Time} (ht : 0 ≤ t) (hle : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) {a : FG.Att P.n}
    (ha : ∃ Y ∈ (tr.store y i).tree, a ∈ Y.fgPayload) (hv : a.val ∈ H t) :
    ∃ k, tr.time k ≤ t ∧ tr.SignAt a.val k a := by
  obtain ⟨Y, hY, ha⟩ := ha
  rw [FGTrace.store, ← Trace.upTo_state tr y hle] at hY
  rcases Store.tree_accepted (hr.upTo ht) hy hY with rfl | ⟨k, hk, hacc⟩
  · cases ha
  · have hkt := hle k hk
    obtain ⟨l, hl, hs⟩ := hr.unforgeable y k a (hr.antitone hkt hy)
      ⟨_, ((Trace.upTo_callAt tr).mp hacc).2, ha⟩ (hr.antitone hkt hv)
    exact ⟨l, (hr.time_mono hl.le).trans hkt, hs⟩

/-- Stock: the certificates of two stores agree when fewer than `2q − n` validators are faulty at
the later of the two observations. Each reader is honest at its own. -/
theorem FGLocalRun.certsAgreeWith [P.fg.StockRule] (hr : FGLocalRun acp₀ H U tr)
    {x y : Fin P.n} {i j : Nat} {s t : Time} (hs : 0 ≤ s) (hlx : ∀ k < i, tr.time k ≤ s)
    (hx : x ∈ H s) (ht : 0 ≤ t) (hle : ∀ k < j, tr.time k ≤ t) (hy : y ∈ H t)
    (hf : (H (max s t))ᶜ.ncard < 2 * P.fg.q - P.n) :
    (tr.store x i).CertsAgreeWith (tr.store y j) := by
  refine ProtocolBlocks.certsAgreeWith_of_safe (hr.store_reachable_at hs hlx hx)
    (hr.store_reachable_at ht hle hy) hf fun a b ha hb hv hab => ?_
  obtain ⟨k, hk, hka⟩ := hr.held_signed hs hlx hx ha (hr.antitone (le_max_left _ _) hv)
  obtain ⟨l, hl, hlb⟩ := hr.held_signed ht hle hy hb (hab.1 ▸ hr.antitone (le_max_right _ _) hv)
  exact hr.non_framing hka (hab.1 ▸ hlb) (hr.antitone (max_le_max hk hl) hv) hab

/-- The finalized target obtained by replaying a carrier held by a node honest at an observation
time `s` is compatible with the cache of a reader honest at a read time `t`, when the certificates
of the two stores agree. -/
theorem FGLocalRun.replay_finalized_safety_upTo_at (hr : FGLocalRun acp₀ H U tr)
    {x y : Fin P.n} {i j : Nat} {s t : Time} (hs : 0 ≤ s) (hlx : ∀ k < i, tr.time k ≤ s)
    (hx : x ∈ H s) (ht : 0 ≤ t) (hle : ∀ k < j, tr.time k ≤ t) (hy : y ∈ H t)
    (hA : (tr.store x i).CertsAgreeWith (tr.store y j))
    (hA' : (tr.store y j).CertsAgreeWith (tr.store x i))
    {B X : NodeBlock P ACP} (hB : B ∈ (tr.store x i).tree) (hX : X ∈ (tr.store x i).tree)
    (hXr : X.root = ((tr.store x i).σ B.root).F) : Compatible U X (tr.store y j).F :=
  ProtocolBlocks.finalized_compatible (hr.store_reachable_at hs hlx hx)
    (hr.store_reachable_at ht hle hy) hr.coherent (hr.tree_subset x i s hs hlx hx)
    (hr.tree_subset y j t ht hle hy) hA hA' hB hX hXr

/-- Two finalized tips agree when fewer than `2q − n` validators are faulty at the later
observation. The readers are required honest only at their respective observations. -/
theorem FGLocalRun.finalized_safety [P.fg.StockRule] (hr : FGLocalRun acp₀ H U tr)
    {y z : Fin P.n} {i j : Nat} (hy : y ∈ H (tr.time i)) (hz : z ∈ H (tr.time j))
    (hf : (H (max (tr.time i) (tr.time j)))ᶜ.ncard < 2 * P.fg.q - P.n) :
    Compatible U (tr.store y i).F (tr.store z j).F := by
  have hi := hr.time_nonneg i
  have hj := hr.time_nonneg j
  have li : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => hr.time_mono hk.le
  have lj : ∀ k < j, tr.time k ≤ tr.time j := fun _ hk => hr.time_mono hk.le
  obtain ⟨hF, -, -, -, -, -, B, hB, hBF⟩ :=
    Store.cache_invariants _ _ _ _ (hr.store_reachable_at hi li hy)
  exact hr.replay_finalized_safety_upTo_at hi li hy hj lj hz
    (hr.certsAgreeWith hi li hy hj lj hz hf)
    (hr.certsAgreeWith hj lj hz hi li hy (by rwa [max_comm])) hB hF hBF.symm

end Consensus.Goldilocks.Growing

end
