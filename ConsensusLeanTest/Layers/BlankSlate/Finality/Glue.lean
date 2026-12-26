module
public import ConsensusLeanTest.Layers.BlankSlate.Finality.Rules

public section

/-! # Accountable safety from the law of the quorums

Proved once, for every choice of quorums. -/

namespace Consensus.Slate.Finality

open Consensus.Slate.Carry

variable {V B : Type} [PartialOrder B] {q : Quorums V B} {f : Record V B}

/-- The lower of two finalized heights decides: the other chain left it, with the same block or
with enough votes that cross the votes to finalize. -/
theorem crossing (hq : QuorumLaws q f) (hf : f.Rules q) {b b' : B} {h h' : Nat} {T T' : B}
    (hb : f.final b = some (h, T)) (hb' : f.final b' = some (h', T')) (hle : h ≤ h')
    (hne : ¬ OneChain T T') : q.third b b' {v | f.Offends v} := by
  obtain ⟨h1, -, -, -, hF⟩ := hf.finalize b h T hb
  obtain ⟨-, h2, hT', -, -⟩ := hf.finalize b' h' T' hb'
  obtain ⟨T'', hT'', hL⟩ := hf.leave b' h h1 (by omega)
  have hTT : T ≠ T'' := fun e => hne (hf.tree T T' b' (e ▸ hT'') hT')
  exact hq.mono b b' _ _ (fun v hv => ⟨b, b', h, T, T'', hTT, hv.1, hv.2⟩)
    (hq.cross b b' h T hb (by omega) _ _ hF hL)

/-- **Accountable safety.** -/
theorem accountable (hq : QuorumLaws q f) (hf : f.Rules q) : f.Accountable q := by
  rintro b b' ⟨h, T⟩ ⟨h', T'⟩ hb hb' hne
  rcases le_total h h' with hle | hle
  · exact crossing hq hf hb hb' hle hne
  · exact hq.symm b' b _ (crossing hq hf hb' hb hle fun e => hne e.symm)

end Consensus.Slate.Finality

end
