module
public import ConsensusLeanTest.Layers.Modules.Generic.Transfer

@[expose] public section

/-! # Two steps of refinement are one -/

namespace Consensus.Layers.Modules

variable {V T T' T'' P P' P'' X X' X'' : Type} [Preorder P] [Preorder P'] [LE P'']
  {C : System V T P X} {A : Terms C} {S : System V T' P' X'} {A' : Terms S}
  {S' : System V T'' P'' X''} {A'' : Terms S'}

/-- If `C` refines `S` and `S` refines `S'`, then `C` refines `S'`. -/
def Refines.comp (h : Refines C A S A') (h' : Refines S A' S' A'') : Refines C A S' A'' where
  run r := h'.run (h.run r)
  time r v t := h'.time (h.run r) v (h.time r v t)
  content r y := h.content r (h'.content (h.run r) y)
  mono r x y hxy := h.mono r _ _ (h'.mono _ x y hxy)
  outputs c o ho := by
    obtain ⟨p, hp, e⟩ := h.outputs c o ho
    obtain ⟨q, hq, e'⟩ := h'.outputs c p hp
    refine ⟨q, hq, fun r v t x => (e r v t x).trans ⟨fun ⟨y, hy, hxy⟩ => ?_, fun ⟨z, hz, hxz⟩ =>
      ⟨_, (e' _ v _ _).2 ⟨z, hz, le_rfl⟩, hxz⟩⟩⟩
    obtain ⟨z, hz, hyz⟩ := (e' _ v _ y).1 hy
    exact ⟨z, hz, le_trans hxy (h.mono r _ _ hyz)⟩
  missing c hc := h'.missing c (h.missing c hc)
  honest r v t hr := h'.honest _ _ _ (h.honest r v t hr)
  agree c r v t w u hr := h'.agree c _ _ _ _ _ (h.agree c r v t w u hr)
  keep c r v t w u hr := h'.keep c _ _ _ _ _ (h.keep c r v t w u hr)
  survive r v t w u hr := h'.survive _ _ _ _ _ (h.survive r v t w u hr)
  due c r i v t hr :=
    let ⟨_, h1, h2⟩ := h.due c r i v t hr
    let ⟨i'', h3, h4⟩ := h'.due c _ _ _ _ h1
    ⟨i'', h3, fun y hy => h2 _ (h4 y hy)⟩

end Consensus.Layers.Modules
end
