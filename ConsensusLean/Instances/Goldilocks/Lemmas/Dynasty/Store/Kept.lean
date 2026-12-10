module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Handlers

public section

/-! # Dynasty stores leave `K` unchanged

The dynasty store extends the shared FG store, which carries the dependency store `K` of the
witnessed timeout. The native dynasty handler copies `K` and never writes it. -/

namespace Consensus.Goldilocks.Dynasty.Store

variable {P : Params} {ACP : Type} {R : Registry P.n}

/-- **Dynasty admission leaves `K` unchanged.** The shared store carries the dependency store `K`
(`kept`, `keptσ`); the native dynasty handler copies both fields and never writes them. -/
theorem onBlock_kept {encode : ACP → Nat} {st st' : Store P ACP R}
    {B : NodeBlock P ACP} (h : onBlock encode st B = some st') :
    st'.kept = st.kept ∧ st'.keptσ = st.keptσ := by
  have hadd : ∀ (s : Goldilocks.Store P ACP) (l : List (FG.Att P.n)),
      (s.addAtts l).kept = s.kept ∧ (s.addAtts l).keptσ = s.keptσ := by
    intro s l
    induction l generalizing s with
    | nil => exact ⟨rfl, rfl⟩
    | cons a l ih =>
      obtain ⟨atts, he⟩ := s.onAttestation_eq a
      obtain ⟨h1, h2⟩ := ih (s.onAttestation a)
      exact ⟨h1.trans (by rw [he]), h2.trans (by rw [he])⟩
  obtain ⟨pr, next, -, -, -, -, -, rfl⟩ := onBlock_eq_some h
  have hf := Goldilocks.Store.updateFinality_kept
    { st.toStore with
      blocks := Function.update st.blocks B.root (some B)
      σ := Function.update st.σ B.root next.toChainState } next.toChainState
  exact ⟨(hadd _ _).1.trans hf.1, (hadd _ _).2.trans hf.2⟩

end Consensus.Goldilocks.Dynasty.Store

end
