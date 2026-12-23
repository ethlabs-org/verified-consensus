module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Events
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance

public section

/-! # Goldilocks AC: the live locks at a vote's read point lie on one chain

At every honest vote the read point has the lock invariant
(`castAt_readPoint_lockInv`): the state before the call has it (`lockInv_of_reachable`, moved
to the call's frame by `LockInv.callOK`), and the receipt's optimistic check and `try_vote`'s
unlocking keep it (`LockInv.step_readPoint`). So the live lock blocks of the read point lie on
one chain (`castAt_liveLockBlocks_chain`), and every live lock block of the read point or
`F` is compatible with every live lock block (`castAt_compatible_of_live`). No regime is
assumed: the invariant holds at every reachable state. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {ini : Fin sp.n → ACState sp.n}

/-- **The read point of an honest vote has the lock invariant** at the call's frame, from starts
up to the vote permission. -/
private theorem castAt_readPoint_lockInv (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y))
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {e : Em sp FGP} (hc : CastAt tr y i ℓ e) : LockInv U e.readPoint ℓ.frame := by
  have hU := hr.coherent
  obtain ⟨hcall, he⟩ := hc
  obtain ⟨hΦ, hΦU⟩ := frameIn_of_callAt hr hy hcall
  have hinv : LockInv U (tr.state y i) ℓ.frame := by
    rcases hr.frameLaw y hy i ℓ hcall with ⟨hn, Φ₀, hi, hf, hok⟩ | ⟨j, ℓ', hj, hc', hnb, hok⟩
    · rw [tr.state_of_noCall hn, hr.init y hy]
      exact (lockInv_of_reachable (x := y) hU (hini y) (.init Φ₀ hi hf)).2.2.callOK hU hf hok
    · rw [tr.state_of_lastCall hc' hj hnb]
      have h := lockInv_of_reachable hU (hini y) (localRun_reachable hr y hy j ℓ' hc')
      exact h.2.2.callOK hU h.1 hok
  have hx := hr.exec i ℓ hcall.2 (hcall.1 ▸ hy)
  rw [hcall.1] at hx
  have h := hinv.step_readPoint hU hΦ hΦU y _ (hr.time_nonneg i) ℓ.call
  rw [hx] at h
  exact h e he

/-- **The live lock blocks of an honest vote's read point lie on one chain**, at every time,
from starts up to the vote permission. -/
theorem castAt_liveLockBlocks_chain (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y))
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {e : Em sp FGP} (hc : CastAt tr y i ℓ e) (t : Time) :
    ∀ L ∈ liveLockBlocks sp e.readPoint.locks ℓ.frame t,
      ∀ D ∈ liveLockBlocks sp e.readPoint.locks ℓ.frame t, Compatible ℓ.frame.tree L D := by
  obtain ⟨hΦ, hΦU⟩ := frameIn_of_callAt hr hy hc.1
  exact (castAt_readPoint_lockInv hr hini hy hc).liveBlocks_chain hr.coherent hΦ hΦU

/-- **A read live lock is compatible with every live lock.** At an honest vote, a live lock
block of the read point, or `F`, is compatible with every live lock block of the read
point; from starts up to the vote permission. -/
theorem castAt_compatible_of_live (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y))
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {e : Em sp FGP} (hc : CastAt tr y i ℓ e) {t : Time} {C : Blk sp.n FGP}
    (hC : C ∈ liveLockBlocks sp e.readPoint.locks ℓ.frame t ∪ {ℓ.frame.F}) :
    ∀ L ∈ liveLockBlocks sp e.readPoint.locks ℓ.frame t, Compatible ℓ.frame.tree L C := by
  have hΦ := (frameIn_of_callAt hr hy hc.1).1
  obtain ⟨-, hanc⟩ := anc_getAnchor hΦ (castAt_liveLockBlocks_chain hr hini hy hc t)
  intro L hL
  exact anc_total hΦ.coherent (hanc L (Or.inl hL)) (hanc C hC)

end Consensus.Goldilocks.AC

end
